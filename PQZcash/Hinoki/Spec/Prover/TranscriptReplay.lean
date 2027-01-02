module

public import PQZcash.Hinoki.Spec.Keygen.Preprocess

@[expose] public section

/-!
# Replaying the transcript through the BEEP opening

The recording begins with the Step 1 witness binding. The prover and verifier then
record their circuit, reduction, ring-switch and opening transcripts. Replay compares
the two recordings and reproduces the challenges from absorbed bytes. Step 7 also
replays the binding in a separate transcript state. The resulting opening frames
locate both sets of sampled rows. The wire supplies the first Merkle path and the
terminal capture supplies the second.
-/

namespace PQZcash.Hinoki.Spec
namespace TranscriptReplay

def absorbTag : UInt8 := 0
def sampleTag : UInt8 := 1
def domainTag : UInt8 := 2
/-- Recorder-only disclosure of terminal opening bytes after the last query draw. -/
def captureTag : UInt8 := 3
/-- Empty recorder event after the nested binding, outside both transcript hashes. -/
def resumeTag : UInt8 := 4
def lengthBytes : Nat := 8
def headerBytes : Nat := 1 + lengthBytes
def fieldBytes : Nat := 16

/-- A tagged event with byte offsets into the recording. The payload ends just before `stop`. -/
structure Frame where
  tag : UInt8
  offset : Nat
  payload : Nat
  stop : Nat
  deriving Inhabited

def Frame.size (frame : Frame) : Nat := frame.stop - frame.payload

def readLength (input : @& ByteArray) (offset : Nat) : Nat := Id.run do
  let mut result : UInt64 := 0
  for i in [:lengthBytes] do
    result := result ||| (input[offset + i]!.toUInt64 <<< (8 * i).toUInt64)
  return result.toNat

def readFrame (input : @& ByteArray) (offset limit : Nat) : Except String Frame := do
  let payload := offset + headerBytes
  if limit > input.size || payload > limit then
    throw s!"truncated event header at byte {offset}"
  let tag := input[offset]!
  if tag > resumeTag then
    throw s!"unknown event tag {tag} at byte {offset}"
  let len := readLength input (offset + 1)
  if len > limit - payload then
    throw s!"truncated event payload at byte {offset}"
  return ⟨tag, offset, payload, payload + len⟩

/-- Decode whole events covering exactly the interval from `start` up to `limit`. -/
def readFrames (input : @& ByteArray) (start limit : Nat) : Except String (Array Frame) := do
  let mut frames := #[]
  let mut offset := start
  for _ in [:(limit - start) / headerBytes + 1] do
    if offset == limit then
      break
    let frame ← readFrame input offset limit
    frames := frames.push frame
    offset := frame.stop
  return frames

structure State where
  chain : Array UInt32
  compressedBytes : Nat
  pending : ByteArray
  deriving Inhabited

def initialState : State :=
  ⟨({ personalization := "HinokiS1".toUTF8 } : Blake2s.Params).chain 0, 0, ByteArray.empty⟩

/-- Leave the last block pending so a squeeze can finalize a copy of this state. -/
def State.update (state : State) (input : ByteArray) : State := Id.run do
  let input := state.pending ++ input
  let blocks := (input.size - 1) / Blake2s.blockBytes
  let mut chain := state.chain
  let mut compressed := state.compressedBytes
  for block in [:blocks] do
    compressed := compressed + Blake2s.blockBytes
    chain := Blake2s.compress chain (Blake2s.blockWords input (block * Blake2s.blockBytes))
      compressed.toUInt64 false
  return ⟨chain, compressed, input.extract (blocks * Blake2s.blockBytes) input.size⟩

def State.digest (state : State) : ByteArray :=
  let bytes := state.compressedBytes + state.pending.size
  let words := Blake2s.compress state.chain (Blake2s.blockWords state.pending 0) bytes.toUInt64 true
  Blake2s.appendDigest ByteArray.empty words Blake2s.digestBytes

/-- Check the domain label before initializing its transcript state. -/
def startDomain (input : @& ByteArray) (frame : Frame) (name : String) : Except String State := do
  unless frame.tag == domainTag && input.extract frame.payload frame.stop == name.toUTF8 do
    throw s!"expected transcript domain {name} at byte {frame.offset}"
  return initialState.update (input.extract (frame.offset + 1) frame.stop)

/-- Reproduce each sampled byte string from the transcript state at the corresponding frame. -/
def replay (input : @& ByteArray) (initial : State) (frames : Array Frame) :
    Except String State := do
  let mut state := initial
  for frame in frames do
    if frame.tag == absorbTag then
      state := state.update (input.extract frame.offset frame.stop)
    else if frame.tag == sampleTag then
      unless #[8, fieldBytes, 2 * fieldBytes, 4 * fieldBytes].contains frame.size do
        throw s!"unsupported sample width {frame.size} at byte {frame.offset}"
      state := state.update (input.extract frame.offset frame.payload)
      let expected := expand state.digest frame.size
      unless expected == input.extract frame.payload frame.stop do
        throw s!"transcript sample mismatch at byte {frame.offset}"
      state := state.update expected
    else
      throw s!"unexpected non-transcript event at byte {frame.offset}"
  return state

def bitzReductionDomain : String := "Halo2 BitZ reduction v2"

def dktPolicyLabel : ByteArray := "beep-dkt26-v1".toUTF8

def bindingDomain : String := "Halo2 BEEP witness binding v2"

/-- Read the binding prefix and return its end offset, active word count and first root. -/
def readBinding (input : @& ByteArray) : Except String (Nat × Nat × ByteArray) := do
  let domain ← readFrame input 0 input.size
  let state ← startDomain input domain bindingDomain
  let shape := #[
    (absorbTag, Blake2s.digestBytes), (absorbTag, 6), (absorbTag, lengthBytes),
    (absorbTag, dktPolicyLabel.size), (sampleTag, fieldBytes), (sampleTag, fieldBytes)
  ]
  let mut frames := #[]
  let mut offset := domain.stop
  for (tag, size) in shape do
    let frame ← readFrame input offset input.size
    unless frame.tag == tag && frame.size == size do
      throw s!"invalid witness binding frame at byte {offset}"
    frames := frames.push frame
    offset := frame.stop
  let policy := frames[3]!
  unless input.extract policy.payload policy.stop == dktPolicyLabel do
    throw "incorrect BEEP witness binding policy"
  let _ ← replay input state frames
  let root := frames[0]!
  return (offset, readLength input frames[2]!.payload, input.extract root.payload root.stop)

structure LevelProfile where
  queries : Nat
  positionLog : Nat
  foldSamples : Array Nat

structure OpeningProfile where
  packedLog : Nat
  secondPins : Nat
  first : LevelProfile
  second : LevelProfile
  terminalWords : Nat

/-- Opening schedules at the pinned keys, identified by their active data words.
    Positions are powers of two, so the profile stores their logarithms. -/
def openingProfile (dataWords : Nat) : Except String OpeningProfile := do
  let some p := [profile .js2, profile .ks].find? (fun p => (layout p p.fieldBits).active == dataWords)
    | throw s!"unsupported BEEP profile with {dataWords} active words"
  let log := (layout p p.fieldBits).packed
  let used := messageEnd dataWords 128
  let first := KeyPolicy.level log 4 p.rate p.slack (used / 16) p.work
  let second := KeyPolicy.level (log - 4) 3 p.rate' 10 (used / 128) p.work
  let levelProfile := fun (level : KeyPolicy.Level) =>
    LevelProfile.mk level.queries level.positions.log2 level.foldSamples.toArray
  return ⟨log, second.bindingSamples, levelProfile first, levelProfile second, used / 128⟩

/-- At each Merkle level, each active parent needs two children. -/
def siblingCount (positions : Std.TreeSet Nat) (height : Nat) : Nat := Id.run do
  let mut active := positions
  let mut siblings := 0
  for _ in [:height] do
    let mut parents : Std.TreeSet Nat := {}
    for position in active do
      parents := parents.insert (position / 2)
    siblings := siblings + (2 * parents.size - active.size)
    active := parents
  return siblings

def expect (frames : @& Array Frame) (start : Nat) (tag : UInt8) (size count : Nat) :
    Except String Nat := do
  let stop := start + count
  if stop > frames.size then
    throw s!"truncated opening transcript at frame {start}"
  for i in [start:stop] do
    let frame := frames[i]!
    unless frame.tag == tag && frame.size == size do
      throw s!"unexpected opening frame at byte {frame.offset}, expected tag {tag} and size {size}"
  return stop

/-- The opening binds the root, frame, occupied data words, binding values, context,
    the compact weight descriptor and the target before it runs its nested binding. -/
def checkOpeningPrefix (input : @& ByteArray) (frames : @& Array Frame) :
    Except String Unit := do
  let mut next := 0
  for size in #[Blake2s.digestBytes, 6, lengthBytes, dktPolicyLabel.size, Blake2s.digestBytes,
      Blake2s.digestBytes, lengthBytes] do
    next ← expect frames next absorbTag size 1
  let policy := frames[3]!
  unless input.extract policy.payload policy.stop == dktPolicyLabel do
    throw "incorrect BEEP opening policy"
  -- The weight descriptor gives the number of coordinates, map entries and masks.
  for _ in [:3] do
    let lengthFrame := next
    next ← expect frames next absorbTag lengthBytes 1
    let count := readLength input frames[lengthFrame]!.payload
    next ← expect frames next absorbTag (count * fieldBytes) 1
  next ← expect frames next absorbTag fieldBytes 1
  unless next == frames.size do
    throw "surplus opening frames before nested witness binding"

structure QueryOpening where
  positions : Array Nat
  /-- Index of the frame holding all rows in position order. -/
  rowsIndex : Nat
  rowWidth : Nat
  height : Nat
  pathBytes : Nat
  /-- First frame after this query's recorded data. -/
  stop : Nat

/-- Extract a fixed-width element from a vector frame checked by the opening schedule. -/
def elementBytes (input : @& ByteArray) (frame : Frame) (width index : Nat) : ByteArray :=
  let start := frame.payload + width * index
  input.extract start (start + width)

def checkQuery (input : @& ByteArray) (frames : @& Array Frame) (start : Nat)
    (profile : LevelProfile) (salted : Bool) : Except String QueryOpening := do
  let queryStart ← expect frames start absorbTag lengthBytes 1
  let mut distinct : Std.TreeSet Nat := {}
  let mut rowStart := queryStart
  for i in [queryStart:frames.size] do
    if distinct.size == profile.queries then
      break
    let _ ← expect frames i sampleTag fieldBytes 1
    let sample := frames[i]!
    let position := readLength input sample.payload % (2 ^ profile.positionLog)
    distinct := distinct.insert position
    rowStart := i + 1
  unless distinct.size == profile.queries do
    throw "truncated opening query samples"
  let rowWidth := 2 ^ profile.foldSamples.size
  let tag := if salted then captureTag else absorbTag
  let next ← expect frames rowStart tag (profile.queries * rowWidth * fieldBytes) 1
  let pathBytes := siblingCount distinct profile.positionLog * Blake2s.digestBytes
  let stop ← if salted then do
      let salts ← expect frames next captureTag pathBytes 1
      expect frames salts captureTag (profile.queries * Blake2s.digestBytes) 1
    else pure next
  return ⟨distinct.toArray, rowStart, rowWidth, profile.positionLog, pathBytes, stop⟩

/-- Verify the breadth-first Merkle multiproof for the sampled leaves. The
    recorder supplies full rows in both levels, including the lane that the
    second-level wire encoding omits. -/
def checkMerkle (input : @& ByteArray) (frames : @& Array Frame) (query : QueryOpening)
    (path root : ByteArray) (salted : Bool) : Except String Unit := do
  let mut active := #[]
  let rows := frames[query.rowsIndex]!
  unless path.size == query.pathBytes do throw "BEEP Merkle path length"
  let siblingCount := path.size / Blake2s.digestBytes
  for i in [:query.positions.size] do
    let row := elementBytes input rows (query.rowWidth * fieldBytes) i
    let leaf := if salted then
        elementBytes input frames[query.rowsIndex + 2]! Blake2s.digestBytes i ++ row
      else row
    let personalization := if salted then "HinokiA1" else "HinokiL1"
    active := active.push (query.positions[i]!, personalizedHash personalization.toUTF8 leaf)
  let mut siblingIndex := 0
  for _ in [:query.height] do
    let mut parents := #[]
    let mut i := 0
    for _ in [:active.size] do
      let some (position, child) := active[i]? | break
      let left := position % 2 == 0
      let sibling :=
        match active[i + 1]? with
        | some (neighbor, digest) =>
          if left && neighbor == position + 1 then some digest else none
        | none => none
      let mut children := ByteArray.empty
      if let some sibling := sibling then
        children := child ++ sibling
        i := i + 2
      else
        if siblingIndex ≥ siblingCount then
          throw "truncated BEEP Merkle path"
        let offset := siblingIndex * Blake2s.digestBytes
        let sibling := path.extract offset (offset + Blake2s.digestBytes)
        children := if left then child ++ sibling else sibling ++ child
        siblingIndex := siblingIndex + 1
        i := i + 1
      parents := parents.push (position / 2, personalizedHash "HinokiN1".toUTF8 children)
    active := parents
  unless siblingIndex == siblingCount do
    throw "surplus siblings in BEEP Merkle path"
  unless active.size == 1 && active[0]! == (0, root) do
    let tree := if salted then "second" else "first"
    throw s!"BEEP {tree} Merkle root mismatch"

def fieldEqualsSmall (input : @& ByteArray) (frame : Frame) (value : Nat) : Bool :=
  readLength input frame.payload == value &&
    readLength input (frame.payload + lengthBytes) == 0

/-- The first nonzero coefficient of the fold basis has bit i set exactly when
    its i-th fold challenge equals one. In that case the zero-bit factor 1+x
    vanishes. The zero-bit factor is nonzero in every other case. -/
def checkFolds (input : @& ByteArray) (frames : @& Array Frame) (start : Nat)
    (profile : LevelProfile) (firstLevel : Bool) : Except String (Nat × Nat) := do
  let mut next := start
  let mut omittedLane := 0
  for i in [:profile.foldSamples.size] do
    let deepSamples := profile.foldSamples[i]!
    next ← expect frames next sampleTag fieldBytes deepSamples
    next ← expect frames next absorbTag (2 * deepSamples * fieldBytes) 1
    next ← expect frames next absorbTag (2 * fieldBytes) 1
    let sampleIndex ← expect frames next absorbTag lengthBytes 1
    next ← expect frames sampleIndex sampleTag fieldBytes 1
    let challenge := frames[sampleIndex]!
    if firstLevel && fieldEqualsSmall input challenge 0 then
      throw s!"zero first-level BEEP fold challenge at byte {challenge.offset}"
    if fieldEqualsSmall input challenge 1 then
      omittedLane := omittedLane + 2 ^ i
    next ← expect frames next absorbTag lengthBytes 1
    next ← expect frames next sampleTag fieldBytes (deepSamples + 1)
  return (omittedLane, next)

structure OpeningWire where
  rootIndex : Nat
  firstQuery : QueryOpening
  finalQuery : QueryOpening
  omittedLane : Nat

def checkOpening (input : @& ByteArray) (frames : @& Array Frame) (p : OpeningProfile) :
    Except String OpeningWire := do
  let bindingSamples := 2
  let next ← expect frames 0 absorbTag lengthBytes 1
  let next ← expect frames next sampleTag fieldBytes (bindingSamples + 1)
  let (_, next) ← checkFolds input frames next p.first true
  -- Commit the second oracle and sample and evaluate its binding points.
  let rootIndex := next
  let next ← expect frames next absorbTag Blake2s.digestBytes 1
  let secondRoot := frames[rootIndex]!
  let next ← expect frames next sampleTag fieldBytes p.secondPins
  let next ← expect frames next absorbTag (p.secondPins * fieldBytes) 1
  let firstQuery ← checkQuery input frames next p.first false
  let next ← expect frames firstQuery.stop absorbTag lengthBytes 1
  let next ← expect frames next sampleTag fieldBytes (1 + p.secondPins + p.first.queries)
  let (omittedLane, next) ← checkFolds input frames next p.second false
  let next ← expect frames next absorbTag (p.terminalWords * fieldBytes) 1
  let finalQuery ← checkQuery input frames next p.second true
  unless finalQuery.stop == frames.size do
    throw s!"surplus opening frames after frame {finalQuery.stop}"
  let path := frames[finalQuery.rowsIndex+1]!
  checkMerkle input frames finalQuery (input.extract path.payload path.stop)
    (input.extract secondRoot.payload secondRoot.stop) true
  return ⟨rootIndex, firstQuery, finalQuery, omittedLane⟩

/-- Replay the recording and return the opening frames with the indices of its validated queries. -/
def checkedOpening (events : ByteArray) : Except String (Array Frame × OpeningWire) := do
  let (bindingEnd, dataWords, _) ← readBinding events
  let profile ← openingProfile dataWords
  let remaining := events.size - bindingEnd
  unless remaining > 0 && remaining % 2 == 0 do
    throw "missing or unequal prover and verifier transcripts"
  let midpoint := bindingEnd + remaining / 2
  unless events.extract bindingEnd midpoint == events.extract midpoint events.size do
    throw "prover and verifier transcripts differ"
  let frames ← readFrames events bindingEnd midpoint
  let mut domains := #[]
  for i in [:frames.size] do
    if frames[i]!.tag == domainTag then
      domains := domains.push i
  let domainNames := #[
    "Halo2 BitZ circuit proof v1", bitzReductionDomain,
    "Halo2 BitZ ring switch v2", "Halo2 BEEP opening v2", bindingDomain
  ]
  unless domains.size == domainNames.size && domains[0]! == 0 do
    throw "incorrect number or placement of transcript domains"
  for i in [:3] do
    let start := domains[i]!
    let stop := domains[i + 1]!
    let state ← startDomain events frames[start]! domainNames[i]!
    let phase := frames.extract (start + 1) stop
    unless phase.any (·.tag == sampleTag) do
      throw s!"missing samples in transcript {domainNames[i]!}"
    let _ ← replay events state phase
  let openingStart := domains[3]!
  let nestedStart := domains[4]!
  let openingState ← startDomain events frames[openingStart]! domainNames[3]!
  let openingPrefix := frames.extract (openingStart + 1) nestedStart
  checkOpeningPrefix events openingPrefix
  let bindingDomainFrame ← readFrame events 0 bindingEnd
  let policyEnd := openingPrefix[3]!.stop
  let policy := events.extract openingPrefix[0]!.offset policyEnd
  unless events.extract bindingDomainFrame.stop (bindingDomainFrame.stop + policy.size) == policy do
    throw "BEEP opening policy or root differs from the witness binding"
  let openingState ← replay events openingState openingPrefix
  let nestedOffset := frames[nestedStart]!.offset
  let nestedEnd := nestedOffset + bindingEnd
  unless nestedEnd ≤ midpoint && events.extract nestedOffset nestedEnd == events.extract 0 bindingEnd do
    throw s!"nested witness binding differs at byte {nestedOffset}"
  let resume ← readFrame events nestedEnd midpoint
  unless resume.tag == resumeTag && resume.size == 0 do
    throw s!"expected BEEP opening resume at byte {nestedEnd}"
  let suffix := (frames.extract nestedStart frames.size).filter (·.offset ≥ resume.stop)
  let wire ← checkOpening events suffix profile
  let _ ← replay events openingState (suffix.extract 0 wire.finalQuery.rowsIndex)
  return (suffix, wire)

end TranscriptReplay

open TranscriptReplay

/-- Replay both directions of the transcript and verify the recorded terminal multiproof.
    Publication checks the first multiproof from the wire. -/
def checkEvents (events : ByteArray) : Except String Unit := do
  let _ ← checkedOpening events
  return ()

/-- Split off the ring-switch prefix and authenticate the first BEEP path, which
    Common writes only to the wire. The replay fixes both surrounding byte strings
    and the exact number of sibling digests from the sampled leaf positions. -/
def splitOpeningWire (events opening : ByteArray) (frames : Array Frame) (wire : OpeningWire) :
    Except String (ByteArray × ByteArray) := do
  let first := wire.firstQuery
  let last := wire.finalQuery
  let absorbed := fun (a b : Nat) =>
    (frames.extract a b).foldl (fun out f =>
      if f.tag == absorbTag then out ++ events.extract f.payload f.stop else out) ByteArray.empty
  let before := absorbed 0 first.stop
  let mut after := absorbed first.stop last.rowsIndex
  let rows := frames[last.rowsIndex]!
  for i in [:last.positions.size] do
    for lane in [:last.rowWidth] do
      if lane != wire.omittedLane then
        after := after ++ elementBytes events rows fieldBytes (i * last.rowWidth + lane)
  for frame in frames.extract (last.rowsIndex+1) last.stop do
    after := after ++ events.extract frame.payload frame.stop
  let size := before.size + first.pathBytes + after.size
  unless size ≤ opening.size do throw "truncated ring switch or BEEP messages"
  let start := opening.size - size
  let pathStart := start + before.size
  let pathEnd := pathStart + first.pathBytes
  unless opening.extract start pathStart == before && opening.extract pathEnd opening.size == after do
    throw "ring switch or BEEP messages differ from the captured rows or messages"
  let path := opening.extract pathStart pathEnd
  let (_,_,root) ← readBinding events
  checkMerkle events frames first path root false
  return (opening.extract 0 start, path)

/-- Check each second-tree salt at its sampled row index using the final 32-byte seed. -/
def checkSalts (events seed : ByteArray) : Except String Unit := do
  unless seed.size == Blake2s.digestBytes do
    throw "BEEP salt seed must be exactly 32 bytes"
  let (frames, wire) ← checkedOpening events
  let root := Blake2s.digestWords { xofLength := Blake2s.unknownXofLength }
    "Hinoki/S1/row-salts".toUTF8 seed
  let rootBlock := root ++ Array.replicate root.size 0
  let query := wire.finalQuery
  for i in [:query.positions.size] do
    let position := query.positions[i]!
    let words := Blake2s.xofBlock rootBlock position.toUInt32
    let salt := Blake2s.appendDigest ByteArray.empty words Blake2s.digestBytes
    unless salt == elementBytes events frames[query.rowsIndex + 2]! Blake2s.digestBytes i do
      throw s!"BEEP second-tree salt mismatch at row {position}"

end PQZcash.Hinoki.Spec

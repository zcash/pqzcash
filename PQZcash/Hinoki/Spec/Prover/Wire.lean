module
public import PQZcash.Hinoki.Spec.Prover.WitnessPacking
public import PQZcash.Hinoki.Spec.Prover.OpeningWork

/-!
# From transcript events to the published proof

A transcript includes challenges and repeated context that the verifier can
reconstruct. To recover the proof, follow the schedule and keep the messages
that actually go on the wire. The trace stores each component with an eight-byte
length. Publication instead prefixes only the variable streams, using four bytes
for each length.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec
open TranscriptReplay

/-- Proof components in publication order, before adding the wire length prefixes. -/
structure Proof where
  root : ByteArray
  binding : ByteArray
  nonce : ByteArray
  pallas : ByteArray
  bits : ByteArray
  reduction : ByteArray
  opening : ByteArray

def Proof.parts (w : Proof) := [w.root,w.binding,w.nonce,w.pallas,w.bits,w.reduction,w.opening]
/-- Encode all seven components with the capture format’s uniform length prefixes. -/
def Proof.record (w : Proof) := w.parts.foldl (fun a b => a ++ le b.size ++ b) ByteArray.empty
def stream (b : ByteArray) := le b.size 4 ++ b
/-- Assemble the exact proof bytes sent to the verifier. -/
def publish (w : Proof) :=
  w.root ++ w.binding ++ w.nonce ++ stream w.pallas ++ w.bits ++ stream w.reduction ++ stream w.opening

def absorb (b : ByteArray) := bytes [0] ++ le b.size ++ b

/-- Bind the key, public inputs and opening protocol version to the commitment. -/
def circuitHeader (p : Profile) (k : KeyImage) (x : ByteArray) (w : Proof) := Id.run do
  let mut h := absorb k.domain ++ absorb k.relation ++ absorb (le p.rowLog)
  let mut offset := 0
  for col in p.shape do
    h := h ++ absorb (le col.length)
    for _ in col do
      h := h ++ absorb (x.extract offset (offset+32))
      offset := offset + 32
  return h ++ absorb w.root ++ absorb k.frame ++ absorb "masked binary reduction v1".toUTF8 ++
    absorb w.binding ++ absorb transcriptTag

def circuitWorkBits : Nat := 10

def validSC (seed : ByteArray) (nonce : Nat) : Bool :=
  nonce < 2 ^ 64 &&
    readLE (domainHash "zcash/halo2-blake2s-bitz/work/v1" (seed ++ le nonce)) 0 4 <
      2 ^ (32 - circuitWorkBits)

def checkGrind (seed nonce : ByteArray) : Except String Unit := do
  unless seed.size == Blake2s.digestBytes && nonce.size == lengthBytes do
    throw "invalid circuit work seed or nonce width"
  let n := readLE nonce 0 lengthBytes
  unless validSC seed n do throw "invalid sumcheck nonce"
  for j in [:n] do
    if validSC seed j then throw "sumcheck nonce skipped an earlier solution"

namespace CircuitWire

abbrev pallasTag := pallasReductionTag
def pallasChallengeBytes : Nat := 2 * Blake2s.digestBytes
def fp64Columns : Nat := 25
def fp64Modulus : Nat := 2 ^ 64 - 59

/-- The initial grind and both circuit sumchecks use 64-bit wire nonces,
regardless of the compact encoding used by the later reductions. -/
def grind (input : @& ByteArray) (frames : @& Array Frame) (start : Nat) :
    Except String Nat := do
  let nonceIndex ← expect frames start sampleTag Blake2s.digestBytes 1
  let next ← expect frames nonceIndex absorbTag lengthBytes 1
  let seed := frames[start]!
  let nonce := frames[nonceIndex]!
  match checkGrind (input.extract seed.payload seed.stop) (input.extract nonce.payload nonce.stop) with
  | .error message => throw s!"{message} at circuit byte {nonce.offset}"
  | .ok () => return next

def pallasGrind (input : @& ByteArray) (frames : @& Array Frame) (start : Nat)
    (width : Nat := pallasChallengeBytes) :
    Except String Nat := do
  let next ← grind input frames start
  expect frames next sampleTag width 1

def sacrifice (input : @& ByteArray) (frames : @& Array Frame) (start : Nat) :
    Except String Nat := do
  let next ← expect frames start sampleTag pallasChallengeBytes 1
  let tau := frames[start]!
  if readLE input tau.payload pallasChallengeBytes % FieldRelation.modulus == 0 then
    throw s!"zero Pallas sacrifice challenge at byte {tau.offset}"
  expect frames next absorbTag Blake2s.digestBytes 2

/-- Only noncanonical fp64 pairs trigger another squeeze. -/
def fp64Sample (input : @& ByteArray) (frames : @& Array Frame) (start : Nat) :
    Except String Nat := do
  for i in [start:frames.size] do
    let next ← expect frames i sampleTag fieldBytes 1
    let f := frames[i]!
    if readLength input f.payload < fp64Modulus &&
        readLength input (f.payload + lengthBytes) < fp64Modulus then
      return next
  throw s!"missing canonical fp64 sample at circuit frame {start}"

/-- Parse the fp64 suffix and return the canonical samples consumed by the field
arithmetic. Rejected candidates may occur only at an fp64 sampling site. -/
def fp64Frames (input : @& ByteArray) (frames : @& Array Frame) (start rounds : Nat) :
    Except String (Array Frame) := do
  let mut next ← expect frames start absorbTag lengthBytes fp64Columns
  let mut selected := frames.extract start next
  for _ in [:fp64Columns] do
    next ← fp64Sample input frames next
    selected := selected.push frames[next-1]!
  for _ in [:rounds] do
    let coefficients ← expect frames next absorbTag fieldBytes 2
    let nonce ← expect frames coefficients sampleTag Blake2s.digestBytes 1
    let challenge ← expect frames nonce absorbTag lengthBytes 1
    selected := selected ++ frames.extract next challenge
    next ← fp64Sample input frames challenge
    selected := selected.push frames[next-1]!
  let stop ← expect frames next sampleTag Blake2s.digestBytes 1
  if let some extra := frames[stop]? then
    throw s!"surplus circuit transcript frame at byte {extra.offset}"
  return selected.push frames[next]!

/-- Consume the circuit schedule from its initial grind through the single
context squeeze passed to the opening reductions. For the pinned profiles
the equation batching arity, like the gate sumcheck height, is `p.rounds`. -/
def checkSchedule (input : @& ByteArray) (frames : @& Array Frame) (start : Nat)
    (p : Profile) (l : Layout) : Except String Unit := do
  let mut next ← grind input frames start
  next ← expect frames next sampleTag pallasChallengeBytes p.rounds
  next ← expect frames next absorbTag pallasTag.size 1
  next ← expect frames next absorbTag Blake2s.digestBytes 1
  for _ in [:p.rounds] do
    next ← expect frames next absorbTag Blake2s.digestBytes p.degree
    next ← pallasGrind input frames next (if p.degree ≤ 256 then fieldBytes else pallasChallengeBytes)
  let batched := decide (p.products ≥ 2)
  for degree in p.groups do
    next ← expect frames next absorbTag Blake2s.digestBytes 1
    for _ in [1:degree] do
      next ← expect frames next absorbTag Blake2s.digestBytes 3
      if !batched then
        next ← sacrifice input frames next
  next ← pallasGrind input frames next
  if batched then
    next ← expect frames next sampleTag pallasChallengeBytes 1
    next ← expect frames next absorbTag Blake2s.digestBytes 2
  next ← pallasGrind input frames next
  let suffix ← fp64Frames input frames next l.logBits
  for round in [:l.logBits] do
    let _ ← grind input suffix (2*fp64Columns + 5*round + 2)

end CircuitWire

/-- Encode the reduction messages, narrowing eight-byte work nonces for compact JS2 proofs. -/
def packedWire (fs : Array ByteArray) (compact : Bool) : Except String ByteArray := do
  let mut out := ByteArray.empty
  for b in fs do
    if b.size == 8 && compact then
      unless readLE b 2 6 == 0 do throw "oversized compact nonce"
      out := out ++ b.extract 0 2
    else out := out ++ b
  return out

/-- Match the proof to the statement, transcript schedule and reconstructed opening bytes. -/
def checkWire (p : Profile) (l : Layout) (k : KeyImage) (x events : ByteArray) (w : Proof) :
    Except String Unit := do
  let (openingFrames, openingWire) ← checkedOpening events
  let (ringWire,_) ← splitOpeningWire events w.opening openingFrames openingWire
  let (start,active,_) ← readBinding events
  let first ← readFrame events 0 start
  unless active == l.active && events.extract first.stop (first.stop+56) ==
    absorb w.root ++ absorb k.frame do throw "binding header"
  let fs ← readFrames events start (start+(events.size-start)/2)
  let mut domains := #[]
  for i in [:fs.size] do
    if fs[i]!.tag == domainTag then domains := domains.push i
  unless domains.size == 5 do throw "domain count"
  let phase := fun i => fs.extract (domains[i]!+1) domains[i+1]!
  let payload := fun (f : Frame) => events.extract f.payload f.stop
  let sends := fun i => ((phase i).filter (·.tag == absorbTag)).map payload
  let context := fun i => ((phase i).back?.map payload).getD .empty
  let header := circuitHeader p k x w
  let startHeader := fs[0]!.stop
  unless events.extract startHeader (startHeader+header.size) == header do throw "statement header"
  let circuit := phase 0
  let nonceIndex := 8 + p.shape.length + (p.shape.map List.length).sum
  CircuitWire.checkSchedule events circuit nonceIndex p l
  unless payload circuit[nonceIndex+1]! == w.nonce do throw "initial nonce"
  let raw := (circuit.extract (nonceIndex + 2) circuit.size).foldl
    (fun out f => if f.tag == absorbTag then out ++ payload f else out) ByteArray.empty
  let checks := if p.products < 2 then 2*p.products else 2
  unless w.pallas.size == 32*(p.messages+2*p.products+checks)+8*(p.rounds+2) &&
    w.bits.size == CircuitWire.fp64Columns*lengthBytes + (2*fieldBytes + lengthBytes)*l.logBits &&
    raw == CircuitWire.pallasTag ++ w.pallas ++ w.bits do throw "circuit messages"
  let compact := p.rowLog == 16
  let _ ← OpeningWork.bitzSites events (phase 1) p compact
  let _ ← OpeningWork.ringSites events (phase 2) p compact (OpeningWork.ringGateLog p)
  let hdr := #[context 0,w.root,w.binding,bytes [p.rowLog,l.logBits-p.rowLog],k.frame] ++
    (if compact then #["compact opening work v1".toUTF8] else #[]) ++
    #["masked binary reduction v1".toUTF8,"masked GKR products v2".toUTF8]
  let reduction := sends 1
  let ring := sends 2
  let reductionDigest := domainHash bitzReductionDomain
    (events.extract fs[domains[1]!]!.stop fs[domains[2]!]!.offset)
  unless reduction.extract 0 hdr.size == hdr && ring.extract 0 hdr.size == hdr &&
    ring[hdr.size]? == some reductionDigest do throw "reduction context"
  -- The grouped column folds and the quotient each occupy one frame before the primes.
  let prime := hdr.size + 2
  unless reduction.size ≥ prime+3 && (reduction.extract prime (prime+3)).all (·.size == 8)
    do throw "fingerprint primes"
  let red ← packedWire (reduction.extract hdr.size prime ++ reduction.extract (prime+3) reduction.size) compact
  unless red == w.reduction do throw "reduction messages"
  let bind := hdr.size + 2 + (1+2*p.productLog+4) + (p.productLog+4)
  unless ring[hdr.size+1]? == some "masked binary gate sumcheck v1".toUTF8 &&
    ring[bind]? == some "Halo2 BitZ binary cell bindings v1".toUTF8 &&
    ring.size ≥ bind+3 && ring[bind+1]!.size == 16 && ring[bind+2]!.size == 16 do
    throw s!"ring switch binding at {bind}"
  let rw ← packedWire (ring.extract (hdr.size+2) bind ++ ring.extract (bind+3) ring.size) compact
  unless rw == ringWire do throw "ring switch or BEEP messages differ at the ring-switch prefix"
  unless (sends 3).extract 0 6 == #[w.root,k.frame,le active,dktPolicyLabel,w.binding,context 2] do
    throw "BEEP context"

end PQZcash.Hinoki.Spec

module

public import PQZcash.Hinoki.Spec.Prover.PackedWeights
public import PQZcash.Hinoki.Spec.Prover.BeepFolds

@[expose] public section

/-!
# Step 6. From bit weights to a packed opening

BEEP opens a linear claim on words of 128 bits. Extracting a bit is linear over
the two-element field alone. After sumcheck reduces the bit claim to one point,
the first seven coordinates select a bit within each word. A dual basis writes
each bit as a field trace. Batching the resulting trace rows gives one linear
claim on packed words, including the masks inherited from the earlier steps.
-/

namespace PQZcash.Hinoki.Spec
namespace RingSwitch

open TranscriptReplay

def laneLog : Nat := 7
def lanes : Nat := 2 ^ laneLog
def traceMaskWords : Nat := lanes + 2

structure TraceBasis where
  traceMask : Nat
  dual : Array Nat
  rho : Nat

def fieldTrace (a : Nat) : Nat := Id.run do
  let mut traceValue := a
  let mut power := a
  for _ in [1:lanes] do
    power := gfMul power power
    traceValue := traceValue ^^^ power
  return traceValue

def traceParity (mask value : Nat) : Bool := Id.run do
  let mut odd := false
  for i in [:lanes] do
    if mask.testBit i && value.testBit i then
      odd := !odd
  return odd

/-- Derive both bases from the field polynomial. The (i,j) Gram entry is
    the trace of x^(i+j), and each inverse row gives one trace-dual basis element. -/
def traceBasis : Except String TraceBasis := do
  let mut traceMask := 0
  for i in [:lanes] do
    let bit := fieldTrace (1 <<< i)
    if bit > 1 then
      throw "ring-switch field trace is outside GF(2)"
    traceMask := traceMask ||| (bit <<< i)
  let some rho := (List.range lanes).find? traceMask.testBit
    | throw "ring-switch trace map is zero"
  let mut power := 1
  let mut traces := #[]
  for _ in [:2 * lanes - 1] do
    traces := traces.push (traceParity traceMask power)
    power := HonestRows.doubleField power
  let mut gram := #[]
  let mut inverse := #[]
  for i in [:lanes] do
    let mut row := 0
    for j in [:lanes] do
      if traces[i + j]! then
        row := row ||| (1 <<< j)
    gram := gram.push row
    inverse := inverse.push (1 <<< i)
  for i in [:lanes] do
    let mut pivot := i
    for j in [i:lanes] do
      if gram[j]!.testBit i then
        pivot := j
        break
    unless gram[pivot]!.testBit i do
      throw s!"degenerate ring-switch trace pairing at column {i}"
    gram := gram.swapIfInBounds i pivot
    inverse := inverse.swapIfInBounds i pivot
    for j in [:lanes] do
      if i != j && gram[j]!.testBit i then
        gram := gram.set! j (gram[j]! ^^^ gram[i]!)
        inverse := inverse.set! j (inverse[j]! ^^^ inverse[i]!)
  return ⟨traceMask, inverse, 1 <<< rho⟩

def dot (left right : @& Array Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [:left.size] do
    acc := acc ^^^ gfMul left[i]! right[i]!
  return acc

/-- The bit coefficients of the packed witness's equality-weighted rows. -/
def tensorSlices (data : @& ByteArray) (weights : @& Array Nat) : Array Nat := Id.run do
  let mut slices := Array.replicate lanes 0
  for i in [:weights.size] do
    let word := word128 data i
    for bit in [:lanes] do
      if weights[i]!.testBit bit then
        slices := slices.set! bit (slices[bit]! ^^^ word)
  return slices

/-- The two outgoing coefficients for each masked round, in transcript order. -/
def roundMaskWeights (point : @& Array Nat) : Array Nat := Id.run do
  let mut weights := Array.replicate (2 * point.size) 0
  let mut tail := 1
  for i in [:point.size] do
    let round := point.size - 1 - i
    let x := point[round]!
    weights := weights.set! (2 * round) tail
    weights := weights.set! (2 * round + 1) (gfMul tail (gfMul x x ^^^ x))
    tail := gfMul tail x
  return weights

structure TerminalFrames where
  arithmeticTarget : Nat
  binaryTarget : Nat
  batchChallenge : Nat
  point : Array Nat
  coefficients : Array (Nat × Nat)
  target : Nat
  values : Array Nat
  delta : Array Nat
  announced : Nat
  eta : Nat

def field (input : @& ByteArray) (frame : Frame) : Nat :=
  readLE input frame.payload fieldBytes

/-- Decode the ring-switch portion from the two absorbed incoming targets
    through the final context squeeze, and replay the target recurrence. -/
def readTerminal (events : @& ByteArray) (logBits : Nat) : Except String TerminalFrames := do
  let (start, _, _) ← readBinding events
  let midpoint := start + (events.size - start) / 2
  let frames ← readFrames events start midpoint
  let domains := frames.filter (·.tag == domainTag)
  unless domains.size == 5 do
    throw "ring-switch transcript domains"
  let frames ← readFrames events domains[2]!.stop domains[3]!.offset
  -- Two targets and their challenge, four frames per round, then the trace
  -- rows, both challenges and nonces, the announced field and the context.
  let needed := 3 + 4 * logBits + lanes + 6
  unless needed ≤ frames.size do
    throw "truncated ring-switch terminal frames"
  let initial := frames.size - needed
  let challenge ← expect frames initial absorbTag fieldBytes 2
  let mut next ← expect frames challenge sampleTag fieldBytes 1
  let arithmeticTarget := field events frames[initial]!
  let binaryTarget := field events frames[initial + 1]!
  let batchChallenge := field events frames[challenge]!
  let mut target := arithmeticTarget ^^^ gfMul batchChallenge binaryTarget
  let mut point := #[]
  let mut messages := #[]
  for _ in [:logBits] do
    let coefficients := next
    let nonce ← expect frames coefficients absorbTag fieldBytes 2
    let challenge ← expect frames nonce absorbTag lengthBytes 1
    next ← expect frames challenge sampleTag fieldBytes 1
    let x := field events frames[challenge]!
    let c0 := field events frames[coefficients]!
    let c2 := field events frames[coefficients + 1]!
    point := point.push x
    messages := messages.push (c0, c2)
    target := c0 ^^^ gfMul x (target ^^^ gfMul (x ^^^ 1) c2)
  let nonce ← expect frames next absorbTag (fieldBytes * lanes) 1
  let samples ← expect frames nonce absorbTag lengthBytes 1
  let announcement ← expect frames samples sampleTag fieldBytes lanes
  let etaNonce ← expect frames announcement absorbTag fieldBytes 1
  let eta ← expect frames etaNonce absorbTag lengthBytes 1
  let context ← expect frames eta sampleTag fieldBytes 1
  let stop ← expect frames context sampleTag Blake2s.digestBytes 1
  unless stop == frames.size do
    throw "surplus ring-switch terminal frames"
  let values := (Array.range lanes).map fun i => readLE events (frames[next]!.payload + fieldBytes*i) fieldBytes
  let delta := (frames.extract samples announcement).map (field events)
  return ⟨arithmeticTarget, binaryTarget, batchChallenge, point, messages, target, values, delta,
    field events frames[announcement]!, field events frames[eta]!⟩

/-- Combine the tensor-slice contributions to the honest trace rows and to
    the linear map in the BEEP weight descriptor. -/
def traceContributions (dual laneWeights slices gamma values : Array Nat) :
    Array Nat × Array Nat := Id.run do
  let mut values := values
  let mut images := Array.replicate lanes 0
  for j in [:lanes] do
    let mut shifted := laneWeights[j]!
    for i in [:lanes] do
      let contribution := gfMul dual[j]! slices[i]!
      let mut image := 0
      for bit in [:lanes] do
        if shifted.testBit bit then
          values := values.set! bit (values[bit]! ^^^ contribution)
          image := image ^^^ gamma[bit]!
      images := images.set! i (images[i]! ^^^ gfMul dual[j]! image)
      shifted := HonestRows.doubleField shifted
  return (values, images)

def blockLog : Nat := 4
def blockWidth : Nat := 2 ^ blockLog
def bitsPerByte : Nat := 8
def bytePatterns : Nat := 2 ^ bitsPerByte

structure EarlyRounds where
  products : Array Nat
  witness : Array Nat
  weights : Array Nat

/-- Sum the bit/weight pairs in each initial block and fold both polynomials
    over the first four challenges in the same pass. The matrix entry (b,a)
    sums the public weights at lane a whose block's witness bit b is set. -/
def earlyRounds (data weights : @& ByteArray) (occupied logBits : Nat) (point : Array Nat) :
    EarlyRounds := Id.run do
  let folds := PackedWeights.equalityPrefix (point.extract 0 blockLog) blockWidth
  let tables := folds.map HonestRows.byteProducts
  let groups := 2 ^ (logBits - blockLog)
  let witnessBytes := occupied * fieldBytes
  let mut witness := Array.emptyWithCapacity groups
  let mut folded := Array.emptyWithCapacity groups
  let mut low := Array.replicate (blockWidth * bytePatterns) 0
  let mut high := Array.replicate (blockWidth * bytePatterns) 0
  for group in [:groups] do
    let start := group * blockWidth
    let byte := start / bitsPerByte
    let lo := if byte < witnessBytes then data[byte]!.toNat else 0
    let hi := if byte < witnessBytes then data[byte + 1]!.toNat else 0
    let pattern := lo ||| (hi <<< bitsPerByte)
    let mut groupWitness := 0
    let mut groupWeight := 0
    for a in [:blockWidth] do
      let offset := (start + a) * fieldBytes
      let value := readLength weights offset |||
        (readLength weights (offset + lengthBytes) <<< 64)
      if pattern.testBit a then
        groupWitness := groupWitness ^^^ folds[a]!
      if value != 0 then
        groupWeight := groupWeight ^^^ HonestRows.product tables[a]! value
        if lo != 0 then
          let index := a * bytePatterns + lo
          low := low.set! index (low[index]! ^^^ value)
        if hi != 0 then
          let index := a * bytePatterns + hi
          high := high.set! index (high[index]! ^^^ value)
    witness := witness.push groupWitness
    folded := folded.push groupWeight
  let mut products := Array.replicate (blockWidth * blockWidth) 0
  for a in [:blockWidth] do
    for pattern in [1:bytePatterns] do
      let index := a * bytePatterns + pattern
      for bit in [:bitsPerByte] do
        if pattern.testBit bit then
          let lo := bit * blockWidth + a
          let hi := (bit + bitsPerByte) * blockWidth + a
          products := products.set! lo (products[lo]! ^^^ low[index]!)
          products := products.set! hi (products[hi]! ^^^ high[index]!)
  return ⟨products, witness, folded⟩

/-- Compute the constant and quadratic coefficients for an early round from
    its Boolean lane pairs. Indices above this round must agree. -/
def earlyCoefficients (products : @& Array Nat) (point : Array Nat) (round : Nat) :
    Nat × Nat := Id.run do
  let stride := 2 ^ round
  let folds := PackedWeights.equalityPrefix (point.extract 0 round) stride
  let mut constant := 0
  let mut quadratic := 0
  for b in [:blockWidth] do
    for a in [:blockWidth] do
      if a / (2 * stride) == b / (2 * stride) then
        let entry := products[b * blockWidth + a]!
        let term := gfMul entry (gfMul folds[a % stride]! folds[b % stride]!)
        quadratic := quadratic ^^^ term
        if !a.testBit round && !b.testBit round then
          constant := constant ^^^ term
  return (constant, quadratic)

def checkRound (data : @& ByteArray) (claim : @& TerminalFrames) (padStart round : Nat)
    (clear : Nat × Nat) : Except String Unit := do
  let (c0, c2) := clear
  let mask := padStart + 2 * round
  let expected := (c0 ^^^ word128 data mask, c2 ^^^ word128 data (mask + 1))
  unless claim.coefficients[round]! == expected do
    throw s!"incorrect honest ring sumcheck coefficients at round {round}"

end RingSwitch

open RingSwitch

/-- Check trace packing relative to the supplied terminal weight and inherited masks.
    Both boundary inputs contain consecutive prover and verifier copies. -/
def checkRingSwitch (layout : Layout) (events data terminal inherited : ByteArray) :
    Except String Unit := do
  checkEvents events
  let (active, descriptor) ← PackedWeights.openingPrefix events
  let occupied := TranscriptReplay.readLength events descriptor[6]!.payload
  let inheritedWords := layout.active - layout.witness - 2 * layout.logBits - traceMaskWords
  let inheritedBytes := inheritedWords * TranscriptReplay.fieldBytes
  unless active == layout.active && occupied == layout.witness &&
      data.size == active * TranscriptReplay.fieldBytes && layout.logBits ≥ laneLog &&
      active == occupied + inheritedWords + 2 * layout.logBits + traceMaskWords do
    throw "ring-switch layout differs from the opening descriptor"
  unless terminal.size == 2 * TranscriptReplay.fieldBytes &&
      word128 terminal 0 == word128 terminal 1 do
    throw "ring-switch terminal weights differ"
  unless inherited.size == 2 * inheritedBytes &&
      inherited.extract 0 inheritedBytes == inherited.extract inheritedBytes inherited.size do
    throw "ring-switch inherited masks differ"
  let claim ← readTerminal events layout.logBits
  let basis ← traceBasis
  let (point, mapAt) := PackedWeights.readFields events descriptor 7
  let (images, masksAt) := PackedWeights.readFields events descriptor mapAt
  let (masks, targetAt) := PackedWeights.readFields events descriptor masksAt
  let packedPoint := claim.point.extract laneLog claim.point.size
  unless point == packedPoint do
    throw "ring-switch packed point differs from the sumcheck coordinates"
  let equality := PackedWeights.equalityPrefix packedPoint occupied
  let laneEquality := PackedWeights.equalityPrefix (claim.point.extract 0 laneLog) lanes
  unless equality.size == occupied && laneEquality.size == lanes do
    throw "ring-switch equality table dimensions differ"
  let slices := tensorSlices data equality
  let inheritedWeights := (Array.range inheritedWords).map (word128 inherited)
  let scale := claim.point.foldl gfMul 1
  let weights := inheritedWeights.map (gfMul scale) ++ roundMaskWeights claim.point
  let pads := (Array.range weights.size).map fun i => word128 data (occupied + i)
  let maskEval := dot weights pads
  let terminalWeight := word128 terminal 0
  let mut witnessEval := 0
  for i in [:lanes] do
    let slice := PackedWeights.linear laneEquality slices[i]!
    witnessEval := witnessEval ^^^ gfMul (1 <<< i) slice
  unless claim.target == gfMul terminalWeight witnessEval ^^^ maskEval do
    throw "ring-switch terminal claim differs from the witness evaluation"
  let traceStart := occupied + weights.size
  let seeds := (Array.range lanes).map fun i => word128 data (traceStart + i)
  let blind := word128 data (traceStart + lanes)
  let mut rows := #[]
  for i in [:lanes] do
    let seed := seeds[i]!
    let targetBit := if claim.target.testBit i then basis.rho else 0
    rows := rows.push (gfMul seed seed ^^^ seed ^^^ gfMul basis.dual[i]! maskEval ^^^ targetBit)
  let gamma := claim.delta.map fun d => gfMul d d
  let (expectedRows, expectedMap) := traceContributions basis.dual
    (laneEquality.map (gfMul terminalWeight)) slices gamma rows
  for i in [:lanes] do
    unless expectedRows[i]! == claim.values[i]! do
      throw s!"incorrect honest trace-packing row {i}"
    if traceParity basis.traceMask expectedRows[i]! then
      throw s!"nonzero trace in trace-packing row {i}"
  let announced := blind ^^^ dot seeds claim.delta
  unless announced == claim.announced do
    throw "incorrect honest trace-packing announcement"
  unless images == expectedMap do
    throw "ring-switch packed linear map differs"
  let multiplier := dot basis.dual gamma
  let expectedMasks := weights.map (gfMul multiplier) ++
    (gamma.zipWith (fun g d => g ^^^ gfMul claim.eta d) claim.delta) ++ #[claim.eta, 1]
  unless masks == expectedMasks do
    throw "ring-switch packed mask weights differ"
  let target := dot gamma expectedRows ^^^ gfMul basis.rho (PackedWeights.linear gamma claim.target) ^^^
    gfMul announced announced ^^^ gfMul claim.eta announced
  unless target == field events descriptor[targetAt]! do
    throw "ring-switch packed target differs"

/-- Recompute every honest ring round relative to the supplied initial dense
    weight polynomial. Its entries follow the witness grid's column-major
    bit indices. The folded weight must agree with the supplied terminal. -/
def checkRingSwitchWeights (layout : Layout) (events data terminal weights : ByteArray) :
    Except String Unit := do
  checkEvents events
  let rounds := layout.logBits
  let fieldBytes := TranscriptReplay.fieldBytes
  unless rounds ≥ blockLog && data.size == fieldBytes * layout.active &&
      weights.size == fieldBytes * (2 ^ rounds) &&
      layout.witness + 2 * rounds + traceMaskWords ≤ layout.active do
    throw "ring sumcheck weight or witness dimensions"
  unless terminal.size == 2 * fieldBytes && word128 terminal 0 == word128 terminal 1 do
    throw "ring-switch terminal weights differ"
  let claim ← readTerminal events rounds
  let padStart := layout.active - traceMaskWords - 2 * rounds
  let early := earlyRounds data weights layout.witness rounds claim.point
  for round in [:blockLog] do
    checkRound data claim padStart round (earlyCoefficients early.products claim.point round)
  let mut witness := early.witness
  let mut weights := early.weights
  for round in [blockLog:rounds] do
    checkRound data claim padStart round (HonestRows.polynomial witness weights)
    let x := claim.point[round]!
    witness := HonestRows.foldLow witness x
    weights := HonestRows.foldLow weights x
  unless weights.size == 1 && weights[0]! == word128 terminal 0 do
    throw "folded ring sumcheck weights differ from the terminal weight"

end PQZcash.Hinoki.Spec

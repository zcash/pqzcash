module

public import PQZcash.Hinoki.Spec.Prover.TranscriptReplay
public import PQZcash.Hinoki.Spec.Prover.WitnessPacking

@[expose] public section

/-!
# Checking the values disclosed by BEEP

Step 7 opens an inner product against the masked message committed in Step 1.
The checker evaluates that message in the normalized novel basis at the recorded
binding points and queried rows. Each fold substitutes its transcript challenge for
the low coordinate, yielding the message for the next round. This lets the checker
follow the DEEP evaluations through to the padded terminal message. Supplying the
physical weights also lets it check the sumcheck coefficients against the same folds.
-/

namespace PQZcash.Hinoki.Spec
namespace HonestRows

open TranscriptReplay

/-- Multiplication by the polynomial indeterminate in the field encoding of `gfMul`. -/
def doubleField (x : Nat) : Nat := ((x <<< 1) % (2 ^ 128)) ^^^ ((x >>> 127) * 135)

/-- The contribution of each possible byte in each position of a field word multiplied by
a fixed scalar. Row evaluation reuses this table across coefficients. -/
def byteProducts (scalar : Nat) : Array Nat := Id.run do
  let mut table := Array.emptyWithCapacity 4096
  let mut x := scalar
  for byte in [:16] do
    let start := 256 * byte
    table := table.push 0
    for bit in [:8] do
      for j in [:2 ^ bit] do table := table.push (table[start + j]! ^^^ x)
      x := doubleField x
  return table

/-- Multiply a field word by the scalar used to build the `byteProducts` table. -/
@[inline] def product (table : @& Array Nat) (word : Nat) : Nat := Id.run do
  if word == 0 then return 0
  let mut lo := word.toUInt64
  let mut hi := (word >>> 64).toUInt64
  let mut result := 0
  for i in [:8] do
    result := result ^^^ table[256 * i + (lo &&& 255).toNat]!
    result := result ^^^ table[256 * (8+i) + (hi &&& 255).toNat]!
    lo := lo >>> 8
    hi := hi >>> 8
  return result

structure Basis where
  normalizers : Array Nat
  inverses : Array Nat

/-- Compute the subspace polynomial normalizers shared by the additive FFT and row evaluations. -/
def basis (log : Nat) : Basis := Id.run do
  let mut norms := #[]
  let mut invs := #[]
  for i in [:log] do
    let mut x := 2 ^ i
    for n in norms do x := gfMul x (x ^^^ n)
    norms := norms.push x
    invs := invs.push (inverse x)
  return ⟨norms, invs⟩

/-- Evaluate the normalized basis factors at one field point. -/
def factors (b : Basis) (log point : Nat) : Array Nat := Id.run do
  let mut norms := #[]
  let mut x := point
  for i in [:log] do
    norms := norms.push (gfMul x b.inverses[i]!)
    x := gfMul x (x ^^^ b.normalizers[i]!)
  return norms

/-- Evaluate the outer tensor basis from its highest coordinate down, retaining all
interleaved lanes. The high half contributes the current factor times its coefficients. -/
def evalFactors (values : Array Nat) (xs : Array Nat) : Array Nat := Id.run do
  let mut v := values
  for step in [:xs.size] do
    let x := xs[xs.size - 1 - step]!
    let n := v.size / 2
    let mut out := Array.emptyWithCapacity n
    if n ≥ 128 && x > 1 then
      let table := byteProducts x
      for i in [:n] do out := out.push (v[i]! ^^^ product table v[n+i]!)
    else
      for i in [:n] do
        let y := v[n+i]!
        let p := if x == 0 || y == 0 then 0 else if x == 1 then y else gfMul x y
        out := out.push (v[i]! ^^^ p)
    v := out
  return v

/-- The low `laneLog` factors are powers of z. The outer basis is evaluated at z^lanes.
Additional dimensions in `values` are independent accumulators retained in the result. -/
def evaluationFactors (b : Basis) (outerLog laneLog z : Nat) : Array Nat := Id.run do
  let mut p := z
  let mut xs := #[]
  for _ in [:laneLog] do
    xs := xs.push p
    p := gfMul p p
  return xs ++ factors b outerLog p

/-- Evaluate the interleaved message at a binding or DEEP point. -/
def interleaved (b : Basis) (values : Array Nat) (outerLog laneLog z : Nat) : Array Nat :=
  evalFactors values (evaluationFactors b outerLog laneLog z)

/-- Interpolate each adjacent pair at the challenge to eliminate the low message coordinate. -/
def foldLow (message : Array Nat) (point : Nat) : Array Nat := Id.run do
  let table := byteProducts point
  let mut out := Array.emptyWithCapacity (message.size / 2)
  for i in [:message.size / 2] do
    let lo := message[2*i]!
    out := out.push (lo ^^^ product table (lo ^^^ message[2*i+1]!))
  return out

def fieldAt (events : @& ByteArray) (frame : Frame) (index : Nat := 0) : Nat :=
  readLE events (frame.payload + index * fieldBytes) fieldBytes

/-- A dense row of the novel basis with its batching scalar, in coefficient order. -/
def scaledRow (xs : Array Nat) (scalar : Nat) : Array Nat := Id.run do
  let mut out := (Array.emptyWithCapacity (2 ^ xs.size)).push scalar
  for x in xs do
    let half := out.size
    if half ≥ 128 && x > 1 then
      let table := byteProducts x
      for i in [:half] do out := out.push (product table out[i]!)
    else
      for i in [:half] do
        out := out.push (if x == 0 then 0 else if x == 1 then out[i]! else gfMul x out[i]!)
  return out

structure WeightState where
  weights : Array Nat
  claim : Nat

def dot (a b : Array Nat) : Nat := Id.run do
  let mut value := 0
  for i in [:a.size] do
    if a[i]! != 0 && b[i]! != 0 then value := value ^^^ gfMul a[i]! b[i]!
  return value

/-- The coefficients of t^0 and t^2 in the sum of the products of paired affine lines. -/
def polynomial (message weights : Array Nat) : Nat × Nat := Id.run do
  let mut constant := 0
  let mut quadratic := 0
  for i in [:message.size/2] do
    let m := message[2*i]!
    let w := weights[2*i]!
    if m != 0 && w != 0 then constant := constant ^^^ gfMul m w
    let dm := m ^^^ message[2*i+1]!
    let dw := w ^^^ weights[2*i+1]!
    if dm != 0 && dw != 0 then quadratic := quadratic ^^^ gfMul dm dw
  return (constant, quadratic)

def interp (lo hi x : Nat) := lo ^^^ gfMul x (lo ^^^ hi)

/-- Fold the public claim and weights, then mix the sampled evaluation claims into them. -/
def batch (b : Basis) (state : WeightState) (log laneLog : Nat)
    (gamma points claims : Array Nat) : WeightState := Id.run do
  let table := byteProducts gamma[0]!
  let mut weights := state.weights.map (product table ·)
  let mut claim := gfMul gamma[0]! state.claim
  for i in [:points.size] do
    let scale := gamma[i+1]!
    let row := scaledRow (evaluationFactors b (log-laneLog) laneLog points[i]!) scale
    for j in [:weights.size] do weights := weights.set! j (weights[j]! ^^^ row[j]!)
    claim := claim ^^^ gfMul scale claims[i]!
  return ⟨weights, claim⟩

def frameValues (events : @& ByteArray) (frames : @& Array Frame) (start count : Nat) : Array Nat :=
  Array.ofFn (n := count) fun i => fieldAt events frames[start+i.val]!

structure Folds where
  message : Array Nat
  state : Option WeightState
  challenges : Array Nat
  stop : Nat

def checkLevelFolds (events : @& ByteArray) (frames : @& Array Frame) (b : Basis)
    (profile : LevelProfile) (start log : Nat) (first : Bool) (initial : Array Nat)
    (initialWeights : Option WeightState) : Except String Folds := do
  let mut offset := start
  let mut message := initial
  let mut weights := initialWeights
  let mut challenges := #[]
  for i in [:profile.foldSamples.size] do
    let n := profile.foldSamples[i]!
    let lanes := if first && i == 0 then 3 else 0
    -- The point draws are individual. The DEEP pairs and the polynomial each occupy one frame.
    let deep := frames[offset + n]!
    let polynomialFrame := frames[offset + n + 1]!
    let challenge := offset + n + 3
    let x := fieldAt events frames[challenge]!
    challenges := challenges.push x
    let points := frameValues events frames offset n
    let mut claims := #[]
    for j in [:n] do
      let pair := interleaved b message (log-i-1-lanes) lanes points[j]!
      for side in [:2] do
        let index := 2*j + side
        unless pair[side]! == fieldAt events deep index do
          throw s!"BEEP DEEP sample mismatch at byte {deep.payload + index * fieldBytes}"
      claims := claims.push (interp pair[0]! pair[1]! x)
    if let some state := weights then
      let (p₀, p₂) := polynomial message state.weights
      unless p₀ == fieldAt events polynomialFrame 0 && p₂ == fieldAt events polynomialFrame 1 do
        throw s!"BEEP sumcheck polynomial mismatch at byte {polynomialFrame.offset}"
      let foldedClaim := p₀ ^^^ gfMul x (state.claim ^^^ gfMul (x ^^^ 1) p₂)
      let folded := ⟨foldLow state.weights x, foldedClaim⟩
      let gamma := frameValues events frames (challenge+2) (n+1)
      weights := some (batch b folded (log-i-1) lanes gamma points claims)
    message := foldLow message x
    -- After x come the batch nonce and n+1 mixing samples.
    offset := challenge + n + 3
  return ⟨message, weights, challenges, offset⟩

def checkQueryRows (events : @& ByteArray) (frames : @& Array Frame) (b : Basis)
    (message : Array Nat) (rowLog : Nat) (query : QueryOpening) : Except String Unit := do
  for i in [:query.positions.size] do
    let position := query.positions[i]!
    let row := evalFactors message (factors b rowLog position)
    for lane in [:query.rowWidth] do
      let frame := frames[query.rowsIndex]!
      let index := i * query.rowWidth + lane
      unless row[lane]! == fieldAt events frame index do
        throw s!"BEEP message disagrees with queried row {position} lane {lane} at byte {frame.payload + index * fieldBytes}"

/-- First binding values and the inner-product target preceding the nested binding domain. -/
def openingValues (events : @& ByteArray) (start : Nat) : Except String (Frame × Frame) := do
  let frames ← readFrames events start (start + (events.size - start) / 2)
  let mut pins := none
  for i in [:frames.size] do
    let f := frames[i]!
    if f.tag == domainTag then
      let name := events.extract f.payload f.stop
      if name == "Halo2 BEEP opening v2".toUTF8 then
        let some pinFrame := frames[i + 5]? | throw "missing BEEP binding values"
        unless pinFrame.tag == absorbTag && pinFrame.size == 32 do throw "malformed BEEP binding values"
        pins := some pinFrame
      else if name == bindingDomain.toUTF8 then
        let some pinFrame := pins | throw "missing BEEP opening prefix"
        return (pinFrame, frames[i-1]!)
  throw "missing BEEP opening domain"

def bindingValues (events : @& ByteArray) (start : Nat) : Except String Frame := do
  return (← openingValues events start).1

def foldedQuery (row xs : Array Nat) : Nat := Id.run do
  let mut values := row
  for x in xs do
    let n := values.size / 2
    values := Array.ofFn (n := n) fun i => interp values[2*i.val]! values[2*i.val+1]! x
  return values[0]!

def check (events masked : ByteArray) (physical : Option ByteArray) : Except String Unit := do
  let (frames, wire) ← checkedOpening events
  let (bindingEnd, active, _) ← readBinding events
  let p ← openingProfile active
  let pins ← readFrames events 0 bindingEnd
  let (values, target) ← openingValues events bindingEnd
  let log := p.packedLog
  unless masked.size == 16 * 2 ^ log do throw "BEEP masked message length"
  let message := Array.ofFn (n := 2 ^ log) fun i => word128 masked i.val
  let b := basis log
  let pinPoints := frameValues events pins 5 2
  let mut pinClaims := #[]
  for i in [:2] do
    let value := (interleaved b message (log-4) 4 pinPoints[i]!)[0]!
    unless value == readLE events (values.payload + 16*i) 16 do throw s!"BEEP first binding {i}"
    pinClaims := pinClaims.push value
  let mut weights := none
  if let some data := physical then
    unless data.size == 2 * masked.size && data.extract 0 masked.size == data.extract masked.size data.size do
      throw "BEEP physical weights must contain equal prover and verifier vectors"
    let w := Array.ofFn (n := 2 ^ log) fun i => word128 data i.val
    let t := fieldAt events target
    unless dot message w == t do throw "BEEP opening target differs from the physical inner product"
    weights := some (batch b ⟨w, t⟩ log 4 (frameValues events frames 1 3) pinPoints pinClaims)
  let first ← checkLevelFolds events frames b p.first 4 log true message weights
  let rootFrame := first.stop
  let mut nextPoints := frameValues events frames (rootFrame+1) p.secondPins
  let mut nextClaims := #[]
  for i in [:p.secondPins] do
    let value := (evalFactors first.message (factors b (log-4) nextPoints[i]!))[0]!
    unless value == fieldAt events frames[rootFrame + 1 + p.secondPins]! i do throw s!"BEEP second binding {i}"
    nextClaims := nextClaims.push value
  let q₀ := wire.firstQuery
  checkQueryRows events frames b message (log-4) q₀
  weights := none
  if let some state := first.state then
    for i in [:q₀.positions.size] do
      let row := Array.ofFn (n := q₀.rowWidth) fun lane =>
        fieldAt events frames[q₀.rowsIndex]! (i*q₀.rowWidth + lane.val)
      nextPoints := nextPoints.push q₀.positions[i]!
      nextClaims := nextClaims.push (foldedQuery row first.challenges)
    let gamma := frameValues events frames (q₀.stop+1) (1+nextPoints.size)
    weights := some (batch b state (log-4) 0 gamma nextPoints nextClaims)
  -- One batch nonce, then a coefficient for the claim and for each pin and query.
  let start := q₀.stop + 2 + p.secondPins + p.first.queries
  let last ← checkLevelFolds events frames b p.second start (log-4) false first.message weights
  for i in [:last.message.size] do
    let value := if i < p.terminalWords then fieldAt events frames[last.stop]! i else 0
    unless last.message[i]! == value do throw s!"BEEP terminal message word {i}"
  if let some state := last.state then
    unless dot last.message state.weights == state.claim do throw "BEEP terminal inner product"
  checkQueryRows events frames b first.message (log-7) wire.finalQuery

end HonestRows

/-- Replay the authenticated transcript, derive honest sampled rows from the supplied
physical message at each level, and check both stages of binding and all seven folds. -/
def checkRows (events masked : ByteArray) : Except String Unit := HonestRows.check events masked none

/-- In addition to the sampled rows, check all fourteen sumcheck coefficients, the initial
physical inner product, and the final claim after the seven fold and batching steps. The
physical capture contains the prover's vector followed by the verifier's vector. -/
def checkFoldsFromWeights (events masked physical : ByteArray) : Except String Unit :=
  HonestRows.check events masked (some physical)

end PQZcash.Hinoki.Spec

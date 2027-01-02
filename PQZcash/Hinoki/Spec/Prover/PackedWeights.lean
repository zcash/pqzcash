module

public import PQZcash.Hinoki.Spec.Prover.WitnessPacking
public import PQZcash.Hinoki.Spec.Prover.TranscriptReplay

@[expose] public section

/-!
# Recovering the Step 7 inner product

The opening transcript describes the weights on the packed witness by an evaluation
point and the images of a binary basis. Applying that linear map to the equality
polynomial at each occupied index gives the witness coefficients. The descriptor
supplies the remaining coefficients directly for the pad claims. Their dot product
with the logical data gives the target that BEEP must open on the physical message.
-/

namespace PQZcash.Hinoki.Spec

namespace PackedWeights

open TranscriptReplay

/-- Equality-polynomial evaluations in little-endian Boolean index order. Each
coordinate appends the high half and adds it to the old half in characteristic two.
Only the first `occupied` entries can contribute to the opening. -/
def equalityPrefix (point : Array Nat) (occupied : Nat) : Array Nat := Id.run do
  if occupied == 0 then return #[]
  let mut table := #[1]
  for x in point do
    let half := table.size
    for i in [:half] do
      let value := table[i]!
      let hi := gfMul value x
      table := table.set! i (value ^^^ hi)
      if half + i < occupied then table := table.push hi
  return table

/-- The map sends the coefficient of bit i to the supplied i-th image of the
polynomial basis of GF(2¹²⁸). -/
def linear (images : @& Array Nat) (value : Nat) : Nat := Id.run do
  let mut out := 0
  for i in [:images.size] do
    if value.testBit i then out := out ^^^ images[i]!
  return out

def readFields (events : ByteArray) (frames : Array Frame) (idx : Nat) :
    Array Nat × Nat := Id.run do
  -- The caller has checked the count, tag, width and boundaries of every frame.
  let count := readLength events frames[idx]!.payload
  let frame := frames[idx + 1]!
  let result := Array.ofFn (n := count) fun i => readLE events (frame.payload + i.val * fieldBytes) fieldBytes
  return (result, idx + 2)

/-- Extract the descriptor before the nested BEEP binding and return the active word count with it. -/
def openingPrefix (events : ByteArray) : Except String (Nat × Array Frame) := do
  let (start,active,_) ← readBinding events
  let rest := events.size-start
  let mid := start+rest/2
  unless rest > 0 && rest % 2 == 0 &&
      events.extract start mid == events.extract mid events.size do
    throw "packed weights: prover and verifier transcripts differ"
  let fs ← readFrames events start mid
  let isDomain := fun (f : Frame) (name : String) =>
    f.tag == domainTag && events.extract f.payload f.stop == name.toUTF8
  let domain := "Halo2 BEEP opening v2"
  let mut starts := #[]
  let mut stops := #[]
  for i in [:fs.size] do
    if isDomain fs[i]! domain then starts := starts.push i
    if isDomain fs[i]! bindingDomain then stops := stops.push i
  let #[first] := starts | throw "packed weights: expected a single opening domain"
  let #[stop] := stops | throw "packed weights: expected a single nested binding"
  unless first < stop do throw "packed weights: unexpected domain order"
  let desc := fs.extract (first+1) stop
  checkOpeningPrefix events desc
  return (active,desc)

end PackedWeights

/-- Recompute every logical packed-opening weight, check both recorded copies,
and evaluate the public target as the GF(2¹²⁸) dot product with the private data. -/
def checkWeights (events weights data : ByteArray) : Except String Unit := do
  let (active,desc) ← PackedWeights.openingPrefix events
  unless data.size == 16*active && weights.size == 2*data.size do
    throw "packed weights: inconsistent data or weight length"
  unless TranscriptReplay.readLength events desc[2]!.payload == active do
    throw "packed weights: active word count differs from binding transcript"
  let occupied := TranscriptReplay.readLength events desc[6]!.payload
  let (point,atMap) := PackedWeights.readFields events desc 7
  let (images,atMasks) := PackedWeights.readFields events desc atMap
  let (masks,atTarget) := PackedWeights.readFields events desc atMasks
  unless occupied + masks.size == active && images.size == 128 do
    throw "packed weights: inconsistent descriptor dimensions"
  let eqs := PackedWeights.equalityPrefix point occupied
  unless eqs.size == occupied do throw "packed weights: point has too few coordinates"
  let mut sum := 0
  for i in [:active] do
    let expected := if i < occupied then PackedWeights.linear images eqs[i]! else masks[i-occupied]!
    unless word128 weights i == expected && word128 weights (active+i) == expected do
      throw s!"packed weights: incorrect coefficient at word {i}"
    sum := sum ^^^ gfMul expected (word128 data i)
  unless sum == readLE events desc[atTarget]!.payload 16 do
    throw "BEEP opening target differs from the packed-data dot product"

end PQZcash.Hinoki.Spec

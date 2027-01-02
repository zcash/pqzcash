module
public import PQZcash.Hinoki.Spec.Prover.BinaryProjection
public import PQZcash.Hinoki.Spec.Prover.BitZ
public import PQZcash.Hinoki.Spec.Prover.ProductGKR
public import PQZcash.Hinoki.Spec.Prover.RingSwitch

/-!
# Step 5. Combining the arithmetic and binary claims

The two reductions now speak about the same bits. After both targets are fixed,
the transcript supplies β. Combine the arithmetic weights with β times the
binary weights and scale the corresponding mask terms in the same way. These
are the coefficients from which the ring switch must start.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec

/-- Check the two targets and every coefficient of the batch passed to the ring switch.
The GKR mask region precedes the binary-gate mask region. -/
def batch (l : Layout) (events inherited weights : ByteArray)
    (a : ArithmeticContribution) (b : BinaryContribution) : Except String Unit := do
  let r ← RingSwitch.readTerminal events l.logBits
  unless a.target == r.arithmeticTarget && b.target == r.binaryTarget &&
      b.beta == r.batchChallenge do throw "ring-switch affine targets"
  let scale := HonestRows.byteProducts b.beta
  let masks := a.masks ++ b.masks.map (HonestRows.product scale)
  unless inherited.size == 32*masks.size do throw "inherited mask count"
  for i in [:masks.size] do
    unless word128 inherited i == masks[i]! && word128 inherited (i+masks.size) == masks[i]! do
      throw s!"ring-switch mask {i}"
  unless b.weights.size == 2^l.logBits && weights.size == 16*b.weights.size do
    throw "ring-switch batch width"
  for i in [:b.weights.size] do
    let y := b.weights[i]!
    let x := a.weight i ^^^ (if y == 0 then 0 else HonestRows.product scale y)
    unless word128 weights i == x do throw s!"ring-switch weight at bit {i}"

/-- Recover the linear and constant parts of the very same factors whose
evaluations form the product forest. Check the entire dense batch. -/
def checkClaimBatch (p : Profile) (l : Layout) (s : Sections) (e : Expansion)
    (grid data pallas events bridge forest inherited weights : ByteArray) : Except String Unit := do
  let (trees,rows) ← BitZ.factorsAndRows p l s.fields grid data pallas events bridge
  unless forest == rows ++ BitZ.materialize data trees do throw "forest leaves"
  checkProductGKR p l events grid data forest
  let a ← arithmeticProjection p l events forest trees
  let b ← binaryProjection p l s e events
  batch l events inherited weights a b

end PQZcash.Hinoki.Spec

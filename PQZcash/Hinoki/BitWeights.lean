import PQZcash.Fields.Fp64
import PQZcash.Hinoki.Pallas

/-!
# The weights of the bit sumcheck

The masked Pallas reduction leaves a weight for each witness slot
(`PQZcash/Hinoki/Pallas.lean`). The fp64 bit sumcheck, the stage after it, reads those weights:
it splits each into 13 digits of 20 bits, weighs the digits with 25 mixes that it samples, and
ends with the value of the resulting weights of the witness bits at a point. This file has that
value as a function of the slots' weights, which is the one part of the bit sumcheck that reads
them (`digits`, `projection` and `evaluate_weights` in
`halo2_proofs/src/plonk/hinoki/proof/reductions/fp64_bit_sumcheck.rs`). The rest of the stage,
which follows the transcript, is not written.

A slot of `w` bits is `⌈w / 20⌉` limbs of the witness, and limb `i` of a slot has the weight
`Σ digit k of the slot's weight * mix (i + k)`. A witness bit has the weight of its limb times
the power of two of its place in the limb. So the value at a point is linear in the mixes, and
`weightColumns` is the coefficient of each mix.

## What it is for

A run records the claim that its bit sumcheck ended with: the point, the value of the weights
there, and the weights of the bridge columns, which are the mixes times the negated product of
the point's coordinates (`terminal`). `Capture.slotWeightsAgree`
(`PQZcash/Hinoki/Capture/Key.lean`) compares the two through `weightColumns`. That is the check
of the slots' weights that the masked Pallas reduction leaves, which nothing in that stage's own
transcript or claim depends on.

The arithmetic is in coordinates: an element `a + b u` of the fp64 extension is the pair
`(a, b)`, and `ofCoordinates_mulPair` says that the product of pairs is the field's.
-/

namespace PQZcash.Hinoki.BitWeights

open CompElliptic.Fields.Pasta PQZcash.Fields.Fp64

/-- The 64-bit prime field of the bit sumcheck. -/
local notation "Fq" => PQZcash.Fields.Fp64.Fq

/-- The 13 digits of 20 bits of an element of the Pallas base field: of its least residue, least
significant first (`digits`). -/
def digits (x : PallasBaseField) : Array ℕ :=
  (Array.range 13).map fun limb => x.val / 2 ^ (20 * limb) % 2 ^ 20

/-- The product of two elements of the fp64 extension, in coordinates:
`(a + b u) (c + d u) = (a c + 2 b d) + (a d + b c) u`. -/
def mulPair (x y : Fq × Fq) : Fq × Fq := (x.1 * y.1 + 2 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

/-- The product of pairs is the product of the extension field. -/
theorem ofCoordinates_mulPair (x y : Fq × Fq) :
    ofCoordinates (mulPair x y).1 (mulPair x y).2
      = ofCoordinates x.1 x.2 * ofCoordinates y.1 y.2 :=
  (ofCoordinates_mul x.1 x.2 y.1 y.2).symm

/-- The weights of the points of a Boolean cube at a point of the extension field, in coordinates
(`eq_table`): as `Pallas.eqTable`. -/
def eqTable (point : List (Fq × Fq)) : Array (Fq × Fq) :=
  point.foldl (fun table coordinate =>
    let high := table.map (mulPair · coordinate)
    Array.zipWith (fun a b => (a.1 - b.1, a.2 - b.2)) table high ++ high) #[(1, 0)]

/-- **The coefficient of each of the 25 mixes in the value of the bit sumcheck's weights at a
point** (`projection` and `evaluate_weights`), for the weights `words` of the slots.

The point is cut into a low and a high half, and the weight of the witness bit `p` at the point
is the low table at `p` modulo its size times the high table at the quotient. A limb at the bit
`bit` and of `width` bits has the weight `Σ b < width, 2 ^ b * weight of bit (bit + b)`, which
`suffix` gives without the sum, row of the low table by row: `suffix[i]` is
`Σ j ≥ i, 2 ^ (j - i) * low[j]`. Limb `i` of a slot adds its weight times digit `k` of the slot's
weight to the coefficient of mix `i + k`. -/
def weightColumns (r : Relation) (words : Array PallasBaseField) (point : List (Fq × Fq)) :
    Array (Fq × Fq) := Id.run do
  let half := (point.length + 1) / 2
  let low := eqTable (point.take half)
  let high := eqTable (point.drop half)
  let size := low.size
  let mut suffix := Array.replicate (size + 1) ((0, 0) : Fq × Fq)
  for step in [0:size] do
    let i := size - 1 - step
    let next := suffix[i + 1]!
    suffix := suffix.set! i (low[i]!.1 + 2 * next.1, low[i]!.2 + 2 * next.2)
  -- The weight of the bits `start`, …, `start + length - 1` of a row, the first with weight 1.
  let interval (start length : ℕ) : Fq × Fq :=
    let power : Fq := ((2 ^ length : ℕ) : Fq)
    (suffix[start]!.1 - power * suffix[start + length]!.1,
      suffix[start]!.2 - power * suffix[start + length]!.2)
  let mut columns := Array.replicate 25 ((0, 0) : Fq × Fq)
  let mut slot := 0
  for span in r.slots do
    let slotDigits := digits (words[slot]?.getD 0)
    for limb in [0:divCeil span.width 20] do
      let width := min 20 (span.width - 20 * limb)
      -- The limb's bits, row by row: a part of a row has one bit at least.
      let mut weight : Fq × Fq := (0, 0)
      let mut position := span.bit + 20 * limb
      let mut remaining := width
      let mut offset := 0
      for _ in [0:width] do
        if remaining ≠ 0 then
          let start := position % size
          let length := min remaining (size - start)
          let part := mulPair (high[position / size]?.getD (0, 0)) (interval start length)
          let power : Fq := ((2 ^ offset : ℕ) : Fq)
          weight := (weight.1 + power * part.1, weight.2 + power * part.2)
          position := position + length
          remaining := remaining - length
          offset := offset + length
      for k in [0:13] do
        let digit : Fq := ((slotDigits[k]?.getD 0 : ℕ) : Fq)
        columns := columns.modify (limb + k) fun (a, b) =>
          (a + digit * weight.1, b + digit * weight.2)
    slot := slot + 1
  return columns

/-- **Whether a claim of the bit sumcheck is about these weights of the slots**: its `weight` is
the value at `point` of the weights that the mixes give, where the claim has the mixes as
`bridge`, each times the negated product of the point's coordinates. So
`weight * -(the product) = Σ bridge j * weightColumns j`. -/
def claimAgrees (r : Relation) (words : Array PallasBaseField) (point bridge : List (Fq × Fq))
    (weight : Fq × Fq) : Bool :=
  let product := point.foldl mulPair (1, 0)
  let columns := weightColumns r words point
  let sum := (bridge.zip columns.toList).foldl (fun sum (b, c) =>
    let term := mulPair b c
    (sum.1 + term.1, sum.2 + term.2)) ((0, 0) : Fq × Fq)
  bridge.length == 25 && mulPair weight (-product.1, -product.2) == sum

/-! ## Small cases

The digits, which the kernel checks, and on a small circuit the coefficients of the mixes against
the sum that defines them, which `#guard` evaluates when this file is built: the kernel does not
reduce the loops of `weightColumns`. -/

/-- The digits of `2 ^ 20 + 5` are 5, 1, and eleven zeros, and the digits of `-1` are those of
the modulus less one, the last of 15 bits. -/
example :
    digits (2 ^ 20 + 5) = #[5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      ∧ (digits (-1))[12]! = (PALLAS_BASE_CARD - 1) / 2 ^ 240 := by
  decide +kernel

/-- A circuit of two slots, of 24 bits at bit 2 and of 7 bits at bit 30. -/
def testRelation : Relation where
  bits := 40
  rows := 8
  adviceLength := 0
  slots := #[{ bit := 2, width := 24 }, { bit := 30, width := 7 }]
  equations := #[]
  factored := false
  products := #[]
  publicCells := #[]
  instanceColumns := 0
  instanceRule := .none
  binary := none
  bitProducts := #[]
  selections := #[]

/-- A point of six coordinates. -/
def testPoint : List (Fq × Fq) := [(3, 1), (5, 0), (7, 2), (11, 4), (13, 6), (17, 8)]

/-- The coefficient of a mix by the sum that defines it: over the limbs `(slot, limb)` and the
bits `b` of each, the weight of the witness bit times `2 ^ b` and the digit `mix - limb` of the
slot's weight. The weight of bit `p` is the product, over the coordinates, of the coordinate if
the bit of `p` is set and of one less the coordinate if not. -/
def testColumn (words : Array PallasBaseField) (mix : ℕ) : Fq × Fq :=
  let bitWeight (position : ℕ) : Fq × Fq :=
    (testPoint.zipIdx.map fun (coordinate, i) =>
      if position / 2 ^ i % 2 = 1 then coordinate else (1 - coordinate.1, -coordinate.2)).foldl
        mulPair (1, 0)
  let limbs : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 2, 20), (0, 1, 22, 4), (1, 0, 30, 7)]
  (limbs.flatMap fun (slot, limb, bit, width) =>
    (List.range width).map fun b =>
      let digit : Fq := (((digits words[slot]!)[mix - limb]?.getD 0 : ℕ) : Fq)
      let scale : Fq := if limb ≤ mix then digit * ((2 ^ b : ℕ) : Fq) else 0
      ((bitWeight (bit + b)).1 * scale, (bitWeight (bit + b)).2 * scale)).foldl
    (fun sum term => (sum.1 + term.1, sum.2 + term.2)) (0, 0)

-- On the small circuit, with two weights of the slots that have several digits, every
-- coefficient is that sum. The point's low half has three coordinates, so a row of the low table
-- is 8 bits, and the limbs lie across rows.
#guard
  let words : Array PallasBaseField := #[2 ^ 45 + 3 * 2 ^ 20 + 9, 7 * 2 ^ 240 + 2 ^ 21]
  (List.range 25).all fun mix =>
    (weightColumns testRelation words testPoint)[mix]! = testColumn words mix

-- Some coefficients of that case are not zero, so the comparison is not of zeros.
#guard
  let words : Array PallasBaseField := #[2 ^ 45 + 3 * 2 ^ 20 + 9, 7 * 2 ^ 240 + 2 ^ 21]
  ((weightColumns testRelation words testPoint).toList.filter (· ≠ (0, 0))).length = 5

end PQZcash.Hinoki.BitWeights

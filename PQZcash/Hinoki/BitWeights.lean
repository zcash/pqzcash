module

public import PQZcash.Fields.Fp64
public import PQZcash.Hinoki.Pallas
meta import PQZcash.Hinoki.Pallas
import all Init.Data.Array.Basic

@[expose] public section

/-!
# The weights of the bit sumcheck

The masked Pallas reduction leaves a weight for each witness slot
(`PQZcash/Hinoki/Pallas.lean`). The fp64 bit sumcheck, the stage after it, reads those weights:
it splits each into 13 digits of 20 bits, weighs the digits with 25 mixes that it samples, and
ends with the value of the resulting weights of the witness bits at a point. This file has that
value as a function of the slots' weights, which is the one part of the bit sumcheck that reads
them (`digits`, `projection` and `evaluate_weights` in
`halo2_proofs/src/plonk/hinoki/proof/reductions/fp64_bit_sumcheck.rs`). The rest of the stage,
which follows the transcript, is in `PQZcash/Hinoki/BitSumcheck.lean`, and its claim takes the
value from here (`weightAt`).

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

The arithmetic is in coordinates: `Coordinates` is an element `constant + root u` of the fp64
extension by its two coordinates, and `Coordinates.toField_mul` and `Coordinates.toField_add` say
that its product and its sum are the field's. So the value that `weightAt` computes in
coordinates is the field's own (`toField_weightAt`).
-/

namespace PQZcash.Hinoki.BitWeights

open CompElliptic.Fields.Pasta CompPoly.Extension PQZcash.Fields.Fp64

/-- The 64-bit prime field of the bit sumcheck. -/
local notation "Fq" => PQZcash.Fields.Fp64.Fq

/-- The 13 digits of 20 bits of an element of the Pallas base field: of its least residue, least
significant first (`digits`). -/
def digits (x : PallasBaseField) : Array ℕ :=
  (Array.range 13).map fun limb => x.val / 2 ^ (20 * limb) % 2 ^ 20

/-- An element `constant + root u` of the fp64 extension, by its two coordinates. -/
structure Coordinates where
  /-- The coefficient of 1. -/
  constant : Fq
  /-- The coefficient of `u`, the square root of 2. -/
  root : Fq
  deriving DecidableEq

namespace Coordinates

/-- The element of the extension field. -/
def toField (x : Coordinates) : Fq2 := ofCoordinates x.constant x.root

/-- The coordinates of an element of the extension field. -/
def ofField (x : Fq2) : Coordinates where
  constant := x.coeff ⟨0, by decide⟩
  root := x.coeff ⟨1, by decide⟩

/-- An element of the extension field is the element of its coordinates. -/
theorem toField_ofField (x : Fq2) : (ofField x).toField = x := ofCoordinates_coeff x

/-- The sum, coordinate by coordinate. -/
def add (x y : Coordinates) : Coordinates where
  constant := x.constant + y.constant
  root := x.root + y.root

/-- The difference, coordinate by coordinate. -/
def sub (x y : Coordinates) : Coordinates where
  constant := x.constant - y.constant
  root := x.root - y.root

/-- The product with an element of the prime field. -/
def scale (x : Coordinates) (c : Fq) : Coordinates where
  constant := c * x.constant
  root := c * x.root

/-- The product: `(a + b u) (c + d u) = (a c + 2 b d) + (a d + b c) u`. -/
def mul (x y : Coordinates) : Coordinates where
  constant := x.constant * y.constant + 2 * (x.root * y.root)
  root := x.constant * y.root + x.root * y.constant

/-- The product of coordinates is the product of the extension field. -/
theorem toField_mul (x y : Coordinates) : (x.mul y).toField = x.toField * y.toField :=
  (ofCoordinates_mul x.constant x.root y.constant y.root).symm

/-- The sum of coordinates is the sum of the extension field. -/
theorem toField_add (x y : Coordinates) : (x.add y).toField = x.toField + y.toField := by
  simp only [toField, add, ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase, map_add]
  ring

/-- The difference of coordinates is the difference of the extension field. -/
theorem toField_sub (x y : Coordinates) : (x.sub y).toField = x.toField - y.toField := by
  simp only [toField, sub, ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase, map_sub]
  ring

/-- The multiple of coordinates by an element of the prime field is the multiple in the
extension field. -/
theorem toField_scale (x : Coordinates) (c : Fq) :
    (x.scale c).toField = algebraMap Fq Fq2 c * x.toField := by
  simp only [toField, scale, ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase, map_mul]
  ring

end Coordinates

/-- The weights of the points of a Boolean cube at a point of the extension field, in coordinates
(`eq_table`): as `Pallas.eqTable`. -/
def eqTable (point : List Coordinates) : Array Coordinates :=
  point.foldl (fun table coordinate =>
    let high := table.map (·.mul coordinate)
    Array.zipWith Coordinates.sub table high ++ high) #[{ constant := 1, root := 0 }]

/-- The table of a point with one more coordinate, from the table of the point. -/
theorem eqTable_append (l : List Coordinates) (c : Coordinates) :
    eqTable (l ++ [c])
      = Array.zipWith Coordinates.sub (eqTable l) ((eqTable l).map (·.mul c))
        ++ (eqTable l).map (·.mul c) := by
  simp [eqTable, List.foldl_append]

/-- The table of a point of `k` coordinates has `2 ^ k` entries. -/
theorem size_eqTable (l : List Coordinates) : (eqTable l).size = 2 ^ l.length := by
  induction l using List.reverseRec with
  | nil => rfl
  | append_singleton l c ih =>
    rw [eqTable_append]
    simp only [Array.size_append, Array.size_zipWith, Array.size_map, ih, min_self,
      List.length_append, List.length_cons, List.length_nil, pow_succ]
    omega

/-- An entry of the table of a point with one more coordinate `c`, in coordinates: the entry of
the point's table less its product with `c` in the lower half, and the product in the upper
half. -/
theorem getD_eqTable_append (l : List Coordinates) (c : Coordinates) (i : ℕ) :
    (eqTable (l ++ [c])).getD i { constant := 0, root := 0 }
      = if i < 2 ^ l.length then
          ((eqTable l).getD i { constant := 0, root := 0 }).sub
            (((eqTable l).getD i { constant := 0, root := 0 }).mul c)
        else ((eqTable l).getD (i - 2 ^ l.length) { constant := 0, root := 0 }).mul c := by
  rw [eqTable_append]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_zipWith,
    Array.size_map, size_eqTable, min_self, Array.getElem?_zipWith, Array.getElem?_map]
  split
  · rename_i hi
    cases hget : (eqTable l)[i]? with
    | none =>
      rw [Array.getElem?_eq_none_iff, size_eqTable] at hget
      omega
    | some v => rfl
  · cases (eqTable l)[i - 2 ^ l.length]? with
    | none => simp [Coordinates.mul]
    | some v => rfl

/-- **The coefficient of each of the 25 mixes in the value of the bit sumcheck's weights at a
point** (`projection` and `evaluate_weights`), for the weights `words` of the slots.

The point is cut into a low and a high half, and the weight of the witness bit `p` at the point
is the low table at `p` modulo its size times the high table at the quotient. A limb at the bit
`bit` and of `width` bits has the weight `Σ b < width, 2 ^ b * weight of bit (bit + b)`, which
`suffix` gives without the sum, row of the low table by row: `suffix[i]` is
`Σ j ≥ i, 2 ^ (j - i) * low[j]`. Limb `i` of a slot adds its weight times digit `k` of the slot's
weight to the coefficient of mix `i + k`. A slot or a bit that the tables do not have counts for
nothing. -/
def weightColumns (r : Relation) (words : Array PallasBaseField) (point : List Coordinates) :
    Array Coordinates := Id.run do
  let zero : Coordinates := { constant := 0, root := 0 }
  let half := (point.length + 1) / 2
  let low := eqTable (point.take half)
  let high := eqTable (point.drop half)
  let size := low.size
  let mut suffix := Array.replicate (size + 1) zero
  for step in [0:size] do
    let i := size - 1 - step
    suffix := suffix.set! i ((low.getD i zero).add ((suffix.getD (i + 1) zero).scale 2))
  -- The weight of the bits `start`, …, `start + length - 1` of a row, the first with weight 1.
  let interval (start length : ℕ) : Coordinates :=
    (suffix.getD start zero).sub
      ((suffix.getD (start + length) zero).scale ((2 ^ length : ℕ) : Fq))
  let mut columns := Array.replicate 25 zero
  let mut slot := 0
  for span in r.slots do
    let slotDigits := digits (words.getD slot 0)
    for limb in [0:divCeil span.width 20] do
      let width := min 20 (span.width - 20 * limb)
      -- The limb's bits, row by row: a part of a row has one bit at least.
      let mut weight := zero
      let mut position := span.bit + 20 * limb
      let mut remaining := width
      let mut offset := 0
      for _ in [0:width] do
        if remaining ≠ 0 then
          let start := position % size
          let length := min remaining (size - start)
          let part := (high.getD (position / size) zero).mul (interval start length)
          weight := weight.add (part.scale ((2 ^ offset : ℕ) : Fq))
          position := position + length
          remaining := remaining - length
          offset := offset + length
      for k in [0:13] do
        let digit : Fq := ((slotDigits.getD k 0 : ℕ) : Fq)
        columns := columns.modify (limb + k) (·.add (weight.scale digit))
    slot := slot + 1
  return columns

/-- **The value at a point of the weights of the witness bits** (`evaluate_weights`), for the
weights `words` of the slots and the mixes: each mix times its coefficient (`weightColumns`). -/
def weightAt (r : Relation) (words : Array PallasBaseField) (mixes point : List Coordinates) :
    Coordinates :=
  (mixes.zip (weightColumns r words point).toList).foldl
    (fun sum (mix, column) => sum.add (mix.mul column)) { constant := 0, root := 0 }

/-- The coordinates zero and zero are of the zero of the extension field. -/
theorem Coordinates.toField_zero : ({ constant := 0, root := 0 } : Coordinates).toField = 0 := by
  rw [Coordinates.toField, ofCoordinates_eq]
  simp

/-- The coordinates one and zero are of the one of the extension field. -/
theorem Coordinates.toField_one : ({ constant := 1, root := 0 } : Coordinates).toField = 1 := by
  rw [Coordinates.toField, ofCoordinates_eq]
  simp

/-- A sum of products of coordinates, taken one pair after another, is the sum of the products
in the extension field. -/
private theorem toField_foldl (pairs : List (Coordinates × Coordinates)) (sum : Coordinates) :
    (pairs.foldl (fun sum (mix, column) => sum.add (mix.mul column)) sum).toField
      = sum.toField + (pairs.map fun (mix, column) => mix.toField * column.toField).sum := by
  induction pairs generalizing sum with
  | nil => simp
  | cons pair pairs ih =>
    obtain ⟨mix, column⟩ := pair
    rw [List.foldl_cons, ih, Coordinates.toField_add, Coordinates.toField_mul, List.map_cons,
      List.sum_cons]
    ring

/-- **The value at a point, in the extension field.** `weightAt` is computed in coordinates, and
it is the element that the field's own sum and product give: the sum of the mixes, each times
its coefficient. -/
theorem toField_weightAt (r : Relation) (words : Array PallasBaseField)
    (mixes point : List Coordinates) :
    (weightAt r words mixes point).toField
      = (List.zipWith (fun mix column => mix.toField * column.toField) mixes
        (weightColumns r words point).toList).sum := by
  rw [weightAt, toField_foldl, Coordinates.toField_zero, zero_add, List.zip_eq_zipWith,
    List.map_zipWith]

/-- **The vertex of the cube of `n` coordinates at an address**, in coordinates: coordinate `j`
is bit `j` of the address. -/
def vertex (n address : ℕ) : List Coordinates :=
  List.ofFn fun j : Fin n => Coordinates.ofField (if address.testBit j then 1 else 0)

/-- **Whether a claim of the bit sumcheck is about these weights of the slots**: its `weight` is
the value at `point` of the weights that the mixes give, where the claim has the mixes as
`bridge`, each times the negated product of the point's coordinates. So
`weight * -(the product) = Σ bridge j * weightColumns j`, which is `weightAt` for the mixes
`bridge`. -/
def claimAgrees (r : Relation) (words : Array PallasBaseField) (point bridge : List Coordinates)
    (weight : Coordinates) : Bool :=
  let zero : Coordinates := { constant := 0, root := 0 }
  let product := point.foldl Coordinates.mul { constant := 1, root := 0 }
  bridge.length == 25 && weight.mul (zero.sub product) == weightAt r words bridge point

/-! ## Small cases

The digits, which the kernel checks, and on a small circuit the coefficients of the mixes against
the sum that defines them, which `#guard` evaluates when this file is built: the kernel does not
reduce the loops of `weightColumns`. -/

/-- The digits of `2 ^ 20 + 5` are 5, 1, and eleven zeros, and the digits of `-1` are those of
the modulus less one, the last of 15 bits. -/
example :
    digits (2 ^ 20 + 5) = #[5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      ∧ (digits (-1)).getD 12 0 = (PALLAS_BASE_CARD - 1) / 2 ^ 240 := by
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
def testPoint : List Coordinates :=
  [{ constant := 3, root := 1 }, { constant := 5, root := 0 }, { constant := 7, root := 2 },
    { constant := 11, root := 4 }, { constant := 13, root := 6 }, { constant := 17, root := 8 }]

/-- A limb of the small circuit: its slot, its place among the slot's limbs, its first bit and
its width. -/
structure TestLimb where
  /-- The slot. -/
  slot : ℕ
  /-- The place of the limb among the limbs of its slot. -/
  limb : ℕ
  /-- The first bit. -/
  bit : ℕ
  /-- The number of bits. -/
  width : ℕ

/-- The coefficient of a mix by the sum that defines it: over the limbs and the bits `b` of
each, the weight of the witness bit times `2 ^ b` and the digit `mix - limb` of the slot's weight.
The weight of bit `p` is the product, over the coordinates, of the coordinate if the bit of `p`
is set and of one less the coordinate if not. -/
def testColumn (words : Array PallasBaseField) (mix : ℕ) : Coordinates :=
  let one : Coordinates := { constant := 1, root := 0 }
  let bitWeight (position : ℕ) : Coordinates :=
    (testPoint.zipIdx.map fun (coordinate, i) =>
      if position / 2 ^ i % 2 = 1 then coordinate else one.sub coordinate).foldl
        Coordinates.mul one
  let limbs : List TestLimb :=
    [{ slot := 0, limb := 0, bit := 2, width := 20 },
      { slot := 0, limb := 1, bit := 22, width := 4 },
      { slot := 1, limb := 0, bit := 30, width := 7 }]
  (limbs.flatMap fun l =>
    (List.range l.width).map fun b =>
      let digit : Fq := (((digits (words.getD l.slot 0)).getD (mix - l.limb) 0 : ℕ) : Fq)
      (bitWeight (l.bit + b)).scale (if l.limb ≤ mix then digit * ((2 ^ b : ℕ) : Fq) else 0)).foldl
    Coordinates.add { constant := 0, root := 0 }

-- On the small circuit, with two weights of the slots that have several digits, every
-- coefficient is that sum. The point's low half has three coordinates, so a row of the low table
-- is 8 bits, and the limbs lie across rows.
#guard
  let words : Array PallasBaseField := #[2 ^ 45 + 3 * 2 ^ 20 + 9, 7 * 2 ^ 240 + 2 ^ 21]
  (List.range 25).all fun mix =>
    (weightColumns testRelation words testPoint).getD mix { constant := 0, root := 0 }
      = testColumn words mix

-- Some coefficients of that case are not zero, so the comparison is not of zeros.
#guard
  let words : Array PallasBaseField := #[2 ^ 45 + 3 * 2 ^ 20 + 9, 7 * 2 ^ 240 + 2 ^ 21]
  ((weightColumns testRelation words testPoint).toList.filter
    (· ≠ { constant := 0, root := 0 })).length = 5

end PQZcash.Hinoki.BitWeights

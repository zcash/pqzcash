module

public import Mathlib.Data.List.GetD
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.Soundness.Bridge.Layout
public import PQZcash.Hinoki.Soundness.Bridge.Pallas

@[expose] public section

/-!
# The BitZ bridge: the digits and the 25 column sums

The masked Pallas reduction leaves a claim about the weighted sum of the slots' values, in the
Pallas base field. The fp64 bit sumcheck cannot compute there. So the prover splits each weight
into 13 digits of 20 bits and each slot into limbs of 20 bits, and announces 25 integers, the
bridge columns: column `k` is the sum, over the slots, of the products of a digit and a limb
whose places add up to `k`. This file proves what the columns are for.

* **The columns recombine.** With the weight `2 ^ (20 k)` for column `k`, the true columns sum
  to the weighted sum of the slots' values, as integers (`sum_columnSum`). So if the columns
  that the pads hide are the true ones, the claim that the bridge leaves (`Recomposes`) is the
  claim of the masked Pallas reduction (`PallasHolds`, by `pallasHolds_of_columns`).
* **The cap.** A true column is below `2 ^ columnBits` (`columnSum_lt`), and so is a hidden one.
  A layout has at most 63 bits for a column, so both are below the order of the fp64 field, and
  two that are equal in its extension are equal (`natCast_injOn`).
* **The mixes.** The bit sumcheck takes the 25 columns in one sum, each with a mix that is
  sampled after the columns. If that sum is the sum of the true columns with the same mixes
  (`MixedHolds`), then *either* every hidden column is the true one, *or* one of the mixes is in
  a set of at most one element that is fixed before that mix is sampled
  (`columns_eq_or_mem_mixSet`).

## The set of a mix

Let `e k` be the difference between hidden column `k` and the true one. If some `e k` is not
zero, take the last such `k`, say `j`. The mixed sum has no term after `j`, so mix `j` is the
one value that cancels the terms before it: `mixSet` has that value, and it depends on the
columns and on the mixes before `j` only. Taking the first wrong column would not do, since its
mix would then depend on the mixes after it.

## What is not here

`MixedHolds` is stated with the true columns, `columnSum`. The bit sumcheck's own first claim is
a sum over the bits of the grid, of the bit times the weight that `BitWeights.weightAt` has at
the bit's vertex. That the two are the same sum is not proved here, where nothing is about
`BitWeights.weightColumns`: `mixedHolds_of_vertices` proves it, for slots that the sumcheck counts
(`PQZcash/Hinoki/Soundness/Bridge/Weights.lean`).
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset PQZcash.Fields.Fp64 PQZcash.Hinoki.BitSumcheck
open CompElliptic.Fields.Pasta (PallasBaseField PALLAS_BASE_CARD)

/-- The Pallas base field. -/
local notation "Fp" => PallasBaseField

/-! ## Slots, limbs and digits -/

/-- Slot `i` of a compiled circuit, or a slot of no bit if the circuit has no slot `i`. -/
def slotAt (r : Relation) (i : ℕ) : Relation.Slot := r.slots.getD i { bit := 0, width := 0 }

/-- A slot of a compiled circuit, by its index, is one of its slots. -/
theorem slotAt_mem {r : Relation} {i : ℕ} (h : i < r.slots.size) : slotAt r i ∈ r.slots := by
  rw [slotAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact Array.getElem_mem h

/-- **The value of a slot**, for the bits of the committed message: the integer of its bits. -/
def slotValue (bit : ℕ → Bool) (slot : Relation.Slot) : ℕ := integerAt bit slot.bit slot.width

/-- **Limb `l` of a slot**: the integer of its 20 bits from bit `20 l` on, or of as many as the
slot has left. -/
def limb (bit : ℕ → Bool) (slot : Relation.Slot) (l : ℕ) : ℕ :=
  integerAt bit (slot.bit + 20 * l) (min 20 (slot.width - 20 * l))

/-- A limb is below `2 ^ 20`. -/
theorem limb_lt (bit : ℕ → Bool) (slot : Relation.Slot) (l : ℕ) : limb bit slot l < 2 ^ 20 :=
  lt_of_lt_of_le (integerAt_lt _ _ _) (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _))

/-- A slot has no limb past its bits. -/
theorem limb_eq_zero (bit : ℕ → Bool) {slot : Relation.Slot} {l : ℕ} (h : slot.width ≤ 20 * l) :
    limb bit slot l = 0 := by
  rw [limb, Nat.sub_eq_zero_of_le h, Nat.min_zero]
  rfl

/-- **The limbs recompose the slot**: the first `n` limbs, limb `l` with the weight
`2 ^ (20 l)`, sum to the integer of the slot's first `20 n` bits, or of all of them. -/
theorem sum_limb (bit : ℕ → Bool) (slot : Relation.Slot) (n : ℕ) :
    ∑ l ∈ range n, (2 ^ 20) ^ l * limb bit slot l
      = integerAt bit slot.bit (min slot.width (20 * n)) := by
  induction n with
  | zero => simp [integerAt, ofBits]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hle : slot.width ≤ 20 * n
    · rw [limb_eq_zero bit hle, Nat.min_eq_left hle, Nat.min_eq_left (by omega), Nat.mul_zero,
        Nat.add_zero]
    · have hsplit : min slot.width (20 * (n + 1))
          = 20 * n + min 20 (slot.width - 20 * n) := by omega
      rw [hsplit, integerAt_add, Nat.min_eq_right (by omega), limb, ← pow_mul]

/-- The least residue of an element of the Pallas base field has at most 13 digits of 20
bits. -/
theorem val_lt (w : Fp) {h : ℕ} (hh : 13 ≤ h) : w.val < 2 ^ (20 * h) :=
  calc w.val < PALLAS_BASE_CARD := ZMod.val_lt w
    _ ≤ (2 ^ 20) ^ 13 := by unfold PALLAS_BASE_CARD; norm_num
    _ ≤ (2 ^ 20) ^ h := Nat.pow_le_pow_right (by norm_num) hh
    _ = 2 ^ (20 * h) := (pow_mul 2 20 h).symm

/-- Digit `h` of a weight is the digit of 20 bits at the place `h` of its least residue. There
are 13 digits, and the residue has no digit past them. -/
theorem getD_digits (w : Fp) (h : ℕ) :
    (BitWeights.digits w).getD h 0 = w.val / 2 ^ (20 * h) % 2 ^ 20 := by
  unfold BitWeights.digits
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  split
  · rfl
  · rename_i hge
    rw [Nat.div_eq_of_lt (val_lt w (by omega))]
    rfl

/-- The first `n` digits of 20 bits of an integer, digit `h` with the weight `2 ^ (20 h)`, sum
to its low `20 n` bits. -/
theorem sum_digits (v n : ℕ) :
    ∑ h ∈ range n, (2 ^ 20) ^ h * (v / 2 ^ (20 * h) % 2 ^ 20) = v % 2 ^ (20 * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, pow_add, Nat.mod_mul, ← pow_mul]

/-- **The products of the digits of a weight and the limbs of a slot recombine to the weight
times the slot's value**: the sums of the products whose places add up to `k`, for the 25 `k`,
each with the weight `2 ^ (20 k)`. It is for a slot of at most 260 bits, which has 13 limbs at
most. -/
theorem sum_products (w : Fp) (bit : ℕ → Bool) {slot : Relation.Slot}
    (hwidth : slot.width ≤ 260) :
    ∑ k ∈ range 25, (2 ^ 20) ^ k
        * ∑ l ∈ range (k + 1), (BitWeights.digits w).getD (k - l) 0 * limb bit slot l
      = w.val * slotValue bit slot := by
  calc ∑ k ∈ range 25, (2 ^ 20) ^ k
          * ∑ l ∈ range (k + 1), (BitWeights.digits w).getD (k - l) 0 * limb bit slot l
      = ∑ k ∈ range 25, ∑ l ∈ range (k + 1), (2 ^ 20) ^ (l + (k - l))
          * ((BitWeights.digits w).getD (k - l) 0 * limb bit slot l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    _ = ∑ l ∈ range 25, ∑ h ∈ range (25 - l), (2 ^ 20) ^ (l + h)
          * ((BitWeights.digits w).getD h 0 * limb bit slot l) :=
        Finset.sum_range_diag_flip 25 fun l h =>
          (2 ^ 20) ^ (l + h) * ((BitWeights.digits w).getD h 0 * limb bit slot l)
    _ = ∑ l ∈ range 25, (2 ^ 20) ^ l * limb bit slot l * w.val := by
        refine Finset.sum_congr rfl fun l hl => ?_
        by_cases hlimb : l < 13
        · -- The weight has no digit past the first 13, and the sum has 13 at least.
          have hdigits : ∑ h ∈ range (25 - l), (2 ^ 20) ^ h * (BitWeights.digits w).getD h 0
              = w.val := by
            rw [Finset.sum_congr rfl fun h _ => by rw [getD_digits], sum_digits,
              Nat.mod_eq_of_lt (val_lt w (by omega))]
          rw [← hdigits, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [pow_add]
          ring
        · -- The slot has no limb from the 13th on.
          rw [limb_eq_zero bit (by omega : slot.width ≤ 20 * l)]
          simp
    _ = w.val * slotValue bit slot := by
        rw [← Finset.sum_mul, sum_limb, Nat.min_eq_left (by omega), slotValue, Nat.mul_comm]

/-! ## The columns -/

/-- **Column `k` of the bridge**, for the weights `words` of the slots and the bits of the
committed message: the sum, over the slots, of the products of digit `h` of the slot's weight
and limb `l` of the slot, for `h + l = k`. -/
def columnSum (r : Relation) (words : Array Fp) (bit : ℕ → Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ range r.slots.size, ∑ l ∈ range (k + 1),
    (BitWeights.digits (words.getD i 0)).getD (k - l) 0 * limb bit (slotAt r i) l

/-- **The 25 columns recombine to the weighted sum of the slots' values**, as integers: column
`k` has the weight `2 ^ (20 k)`, and a slot's weight is its least residue. It is for slots of at
most 260 bits, which is what `Relation.slotsSplit` asks. -/
theorem sum_columnSum (r : Relation) (words : Array Fp) (bit : ℕ → Bool)
    (hsplit : ∀ slot ∈ r.slots, slot.width ≤ 260) :
    ∑ k ∈ range 25, (2 ^ 20) ^ k * columnSum r words bit k
      = ∑ i ∈ range r.slots.size, (words.getD i 0).val * slotValue bit (slotAt r i) := by
  calc ∑ k ∈ range 25, (2 ^ 20) ^ k * columnSum r words bit k
      = ∑ k ∈ range 25, ∑ i ∈ range r.slots.size, (2 ^ 20) ^ k * ∑ l ∈ range (k + 1),
          (BitWeights.digits (words.getD i 0)).getD (k - l) 0 * limb bit (slotAt r i) l :=
        Finset.sum_congr rfl fun k _ => by rw [columnSum, Finset.mul_sum]
    _ = ∑ i ∈ range r.slots.size, ∑ k ∈ range 25, (2 ^ 20) ^ k * ∑ l ∈ range (k + 1),
          (BitWeights.digits (words.getD i 0)).getD (k - l) 0 * limb bit (slotAt r i) l :=
        Finset.sum_comm
    _ = ∑ i ∈ range r.slots.size, (words.getD i 0).val * slotValue bit (slotAt r i) :=
        Finset.sum_congr rfl fun i hi =>
          sum_products _ bit (hsplit _ (slotAt_mem (Finset.mem_range.mp hi)))

/-- A sum that a loop adds up one entry after another is the sum of the entries. -/
theorem foldl_add_eq_sum {α : Type*} (g : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun sum a => sum + g a) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- The number of limbs of a compiled circuit is the sum of the numbers of limbs of its slots. -/
theorem limbs_eq_sum (r : Relation) :
    r.limbs = ∑ i ∈ range r.slots.size, divCeil (slotAt r i).width 20 := by
  rw [Relation.limbs, ← Array.foldl_toList, foldl_add_eq_sum, Nat.zero_add,
    sum_map_eq_sum_range _ _ ({ bit := 0, width := 0 } : Relation.Slot), Array.length_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slotAt, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- A column is at most the number of limbs times the largest product of a digit and a limb. -/
theorem columnSum_le (r : Relation) (words : Array Fp) (bit : ℕ → Bool) (k : ℕ) :
    columnSum r words bit k ≤ r.limbs * (2 ^ 20 - 1) ^ 2 := by
  rw [limbs_eq_sum, Finset.sum_mul, columnSum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ l ∈ range (k + 1),
          (BitWeights.digits (words.getD i 0)).getD (k - l) 0 * limb bit (slotAt r i) l
      ≤ ∑ l ∈ range (divCeil (slotAt r i).width 20),
          (BitWeights.digits (words.getD i 0)).getD (k - l) 0 * limb bit (slotAt r i) l := by
        refine Finset.sum_le_sum_of_ne_zero fun l _ hne => ?_
        rw [Finset.mem_range]
        by_contra hge
        refine hne ?_
        rw [limb_eq_zero bit (by unfold divCeil at hge; omega), Nat.mul_zero]
    _ ≤ ∑ _l ∈ range (divCeil (slotAt r i).width 20), (2 ^ 20 - 1) ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [sq]
        refine Nat.mul_le_mul ?_ (Nat.le_sub_one_of_lt (limb_lt _ _ _))
        rw [getD_digits]
        exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num))
    _ = divCeil (slotAt r i).width 20 * (2 ^ 20 - 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **The cap.** A column is below `2 ^ columnBits`, for the bits that a compiled circuit
derives for a column of the bridge. -/
theorem columnSum_lt (r : Relation) (words : Array Fp) (bit : ℕ → Bool) (k : ℕ) :
    columnSum r words bit k < 2 ^ r.columnBits :=
  calc columnSum r words bit k ≤ r.limbs * (2 ^ 20 - 1) ^ 2 := columnSum_le r words bit k
    _ < 2 ^ (r.limbs * (2 ^ 20 - 1) ^ 2).size := Nat.lt_size_self _
    _ ≤ 2 ^ r.columnBits := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

/-- **Integers below the order of the fp64 field are equal if they are equal in its
extension.** -/
theorem natCast_injOn {a b : ℕ} (ha : a < modulus) (hb : b < modulus)
    (h : ((a : ℕ) : Fq2) = ((b : ℕ) : Fq2)) : a = b := by
  have hbase : ((a : ℕ) : Fq) = ((b : ℕ) : Fq) := by
    apply (algebraMap Fq Fq2).injective
    rw [map_natCast, map_natCast]
    exact h
  have hmod := (ZMod.natCast_eq_natCast_iff' a b modulus).mp hbase
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- An integer of at most 63 bits is below the order of the fp64 field. -/
theorem lt_modulus_of_lt_two_pow {a bits : ℕ} (hbits : bits ≤ 63) (ha : a < 2 ^ bits) :
    a < modulus := by
  have hpow : 2 ^ bits ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) hbits
  unfold modulus
  norm_num at hpow ⊢
  omega

/-! ## The mixes -/

/-- The sum of the products of two lists, place by place, as a sum over the places of the
first. -/
theorem dot_eq_sum (left right : List Fq2) :
    dot left right = ∑ k ∈ range left.length, left.getD k 0 * right.getD k 0 := by
  induction left generalizing right with
  | nil => simp [dot]
  | cons a left ih =>
    cases right with
    | nil => simp [dot]
    | cons b right =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih right]
      simp [dot, add_comm]

/-- Entry `k` of a list of the values of a function at `0, …, n - 1`. -/
theorem getD_map_range (f : ℕ → Fq2) (n k : ℕ) :
    ((List.range n).map f).getD k 0 = if k < n then f k else 0 := by
  by_cases h : k < n
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h, Option.map_some, Option.getD_some]
  · simp only [h, ↓reduceIte]
    exact List.getD_eq_default _ _ (by simpa using h)

/-- **The set of a mix**, for the errors of the columns and the mixes before it: the mix `j`
that this set is for is the one after `earlier`. If column `j` is the last one whose error is
not zero, the set has the one value of the mix for which the mixed sum of the errors is zero.
If not, it is empty. It does not depend on mix `j` or on the mixes after it. -/
def mixSet (errors earlier : List Fq2) : Set Fq2 :=
  {mix | errors.getD earlier.length 0 ≠ 0 ∧ (∀ k, earlier.length < k → errors.getD k 0 = 0)
    ∧ dot earlier errors + mix * errors.getD earlier.length 0 = 0}

/-- **The set of a mix has at most one element.** -/
theorem ncard_mixSet_le (errors earlier : List Fq2) : (mixSet errors earlier).ncard ≤ 1 := by
  have hsub : (mixSet errors earlier).Subsingleton := by
    rintro a ⟨hne, -, ha⟩ b ⟨-, -, hb⟩
    exact mul_right_cancel₀ hne (by linear_combination ha - hb)
  exact (Set.ncard_le_one hsub.finite).mpr fun a ha b hb => hsub ha hb

/-- **A mixed sum of errors that is zero.** If the errors, each times its mix, sum to zero, then
*either* every error is zero, *or* the mix of the last error that is not zero is in its set. -/
theorem errors_eq_zero_or_mem_mixSet {mixes errors : List Fq2}
    (hlength : errors.length ≤ mixes.length) (h : dot mixes errors = 0) :
    (∀ k, errors.getD k 0 = 0)
      ∨ ∃ j < mixes.length, mixes.getD j 0 ∈ mixSet errors (mixes.take j) := by
  classical
  by_cases hall : ∀ k, errors.getD k 0 = 0
  · exact Or.inl hall
  · right
    obtain ⟨first, hfirst⟩ := not_forall.mp hall
    have hbound : ∀ k, errors.getD k 0 ≠ 0 → k < errors.length := fun k hk => by
      by_contra hge
      exact hk (List.getD_eq_default _ _ (not_lt.mp hge))
    -- The last column whose error is not zero.
    obtain ⟨j, hlast, hafter⟩ :
        ∃ j, errors.getD j 0 ≠ 0 ∧ ∀ k, j < k → errors.getD k 0 = 0 := by
      refine ⟨Nat.findGreatest (fun k => errors.getD k 0 ≠ 0) errors.length, ?_, fun k hk => ?_⟩
      · exact Nat.findGreatest_spec (P := fun k => errors.getD k 0 ≠ 0)
          (Nat.le_of_lt (hbound first hfirst)) hfirst
      · by_contra hne
        exact absurd (Nat.le_findGreatest (P := fun k => errors.getD k 0 ≠ 0)
          (Nat.le_of_lt (hbound k hne)) hne) (not_le.mpr hk)
    have hlt : j < mixes.length := lt_of_lt_of_le (hbound j hlast) hlength
    have htake : (mixes.take j).length = j := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    refine ⟨j, hlt, ?_, ?_, ?_⟩
    · rw [htake]
      exact hlast
    · rw [htake]
      exact hafter
    · rw [htake, dot_eq_sum, htake]
      rw [dot_eq_sum] at h
      have hcut : ∑ k ∈ range (j + 1), mixes.getD k 0 * errors.getD k 0
          = ∑ k ∈ range mixes.length, mixes.getD k 0 * errors.getD k 0 := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlt)) fun k _ hk => ?_
        rw [hafter k (by rw [Finset.mem_range] at hk; omega), mul_zero]
      rw [← hcut, Finset.sum_range_succ] at h
      refine Eq.trans (congrArg (· + mixes.getD j 0 * errors.getD j 0) ?_) h
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Finset.mem_range.mp hk)]

/-- The errors of the 25 columns: for each, the integer that its pad hides less the true
column, in the extension of the fp64 field. -/
def columnErrors (r : Relation) (words : Array Fp) (layout : BitzLayout) (bit : ℕ → Bool)
    (columns : List ℕ) : List Fq2 :=
  (List.range 25).map fun k =>
    ((hiddenColumn layout bit columns k : ℕ) : Fq2) - ((columnSum r words bit k : ℕ) : Fq2)

/-- **The mixed claim holds of the committed message**: the 25 integers that the pads of the
announced columns hide, each times its mix, sum in the extension of the fp64 field to the 25
true columns of the message, each times the same mix. This is the claim that the rounds of the
bit sumcheck start from, with the sum over the bits written by columns. -/
def MixedHolds (r : Relation) (words : Array Fp) (layout : BitzLayout) (bit : ℕ → Bool)
    (columns : List ℕ) (mixes : List Fq2) : Prop :=
  dot mixes ((List.range 25).map fun k => ((hiddenColumn layout bit columns k : ℕ) : Fq2))
    = dot mixes ((List.range 25).map fun k => ((columnSum r words bit k : ℕ) : Fq2))

/-- **The mixes.** For a layout whose columns have the bits of the compiled circuit, 63 at most,
and 25 mixes at least: if the mixed claim holds, then *either* every hidden column is the true
column of the committed message, *or* one of the mixes is in its set, which has at most one
element (`ncard_mixSet_le`) and is fixed by the columns and the mixes before it. -/
theorem columns_eq_or_mem_mixSet {r : Relation} {words : Array Fp} {layout : BitzLayout}
    {bit : ℕ → Bool} {columns : List ℕ} {mixes : List Fq2}
    (hbits : layout.columnBits = r.columnBits) (hle : layout.columnBits ≤ 63)
    (hmixes : 25 ≤ mixes.length) (h : MixedHolds r words layout bit columns mixes) :
    (∀ k < 25, hiddenColumn layout bit columns k = columnSum r words bit k)
      ∨ ∃ j < mixes.length,
        mixes.getD j 0 ∈ mixSet (columnErrors r words layout bit columns) (mixes.take j) := by
  have hzero : dot mixes (columnErrors r words layout bit columns) = 0 := by
    rw [MixedHolds, dot_eq_sum, dot_eq_sum] at h
    have hsub := sub_eq_zero.mpr h
    rw [← Finset.sum_sub_distrib] at hsub
    rw [dot_eq_sum]
    refine Eq.trans ?_ hsub
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [columnErrors, getD_map_range, getD_map_range, getD_map_range]
    split <;> ring
  refine (errors_eq_zero_or_mem_mixSet (by simp [columnErrors]; exact hmixes) hzero).imp_left
    fun herrors k hk => ?_
  have herror := herrors k
  simp only [columnErrors, getD_map_range, hk, ↓reduceIte, sub_eq_zero] at herror
  exact natCast_injOn (lt_modulus_of_lt_two_pow hle (hiddenColumn_lt layout bit columns k))
    (lt_modulus_of_lt_two_pow (hbits ▸ hle) (hbits ▸ columnSum_lt r words bit k)) herror

/-! ## The claim of the masked Pallas reduction -/

/-- **The claim of the masked Pallas reduction holds of the committed message**: the values of
the slots, each times the weight that the reduction left it, sum in the Pallas base field to
the value of the claim at the Pallas pads. -/
def PallasHolds (r : Relation) (layout : BitzLayout) (bit : ℕ → Bool) (words : Array Fp)
    (claim : Pallas.Claim) : Prop :=
  ∑ i ∈ range r.slots.size, words.getD i 0 * ((slotValue bit (slotAt r i) : ℕ) : Fp)
    = claim.eval (pallasPad layout bit)

/-- **True columns that recompose the claim give the claim.** If the hidden columns recompose
the Pallas claim, and each is the true column of the committed message, then the claim of the
masked Pallas reduction holds of the message. -/
theorem pallasHolds_of_columns {r : Relation} {words : Array Fp} {layout : BitzLayout}
    {bit : ℕ → Bool} {claim : Pallas.Claim} {columns : List ℕ}
    (hsplit : ∀ slot ∈ r.slots, slot.width ≤ 260)
    (hrecomposes : Recomposes layout bit claim columns)
    (hcolumns : ∀ k < 25, hiddenColumn layout bit columns k = columnSum r words bit k) :
    PallasHolds r layout bit words claim := by
  have hsum := congrArg (Nat.cast : ℕ → Fp) (sum_columnSum r words bit hsplit)
  rw [Nat.cast_sum, Nat.cast_sum] at hsum
  unfold Recomposes at hrecomposes
  rw [PallasHolds, ← hrecomposes]
  calc ∑ i ∈ range r.slots.size, words.getD i 0 * ((slotValue bit (slotAt r i) : ℕ) : Fp)
      = ∑ i ∈ range r.slots.size,
          (((words.getD i 0).val * slotValue bit (slotAt r i) : ℕ) : Fp) :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = ∑ k ∈ range 25, (((2 ^ 20) ^ k * columnSum r words bit k : ℕ) : Fp) := hsum.symm
    _ = ∑ k ∈ range 25, (2 ^ 20 : Fp) ^ k * ((hiddenColumn layout bit columns k : ℕ) : Fp) :=
        Finset.sum_congr rfl fun k hk => by
          rw [hcolumns k (Finset.mem_range.mp hk), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
            Nat.cast_ofNat]

/-- **The digits and the 25 sums.** For the layout of a key: if the hidden columns recompose
the Pallas claim and the mixed claim holds, then *either* the claim of the masked Pallas
reduction holds of the committed message, *or* one of the 25 mixes is in its set
(`mixSet`). -/
theorem pallasHolds_or_mem_mixSet {key : Key} {layout : BitzLayout} (hkey : KeyLayout key layout)
    {words : Array Fp} {bit : ℕ → Bool} {claim : Pallas.Claim} {columns : List ℕ}
    {mixes : List Fq2} (hmixes : mixes.length = 25)
    (hrecomposes : Recomposes layout bit claim columns)
    (hmixed : MixedHolds key.relation words layout bit columns mixes) :
    PallasHolds key.relation layout bit words claim
      ∨ ∃ j < 25, mixes.getD j 0
        ∈ mixSet (columnErrors key.relation words layout bit columns) (mixes.take j) := by
  rcases columns_eq_or_mem_mixSet hkey.columnBits_eq hkey.columnBits_le (Nat.le_of_eq hmixes.symm)
    hmixed with hcolumns | ⟨j, hj, hmem⟩
  · exact Or.inl (pallasHolds_of_columns (fun slot hslot => hkey.width_le hslot) hrecomposes
      hcolumns)
  · exact Or.inr ⟨j, hmixes ▸ hj, hmem⟩

end PQZcash.Hinoki.Bitz.Bridge

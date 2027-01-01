module

public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.Soundness.Bridge.Equation
public import PQZcash.Hinoki.Soundness.Bridge.Layout

@[expose] public section

/-!
# The BitZ bridge: the integer folds and the two fp64 congruences

The bit sumcheck ends with a claim in the extension of the fp64 field: its terminal. The BitZ
reduction checks the terminal as integers. For each active column of the witness grid and each
of the two coordinates, the prover sends, masked, the integer fold of the column's bits with the
coordinates of the rows' weights. Two congruences modulo the order of the fp64 field then say
that the folds, the pads of the rounds' coefficients and the pads of the bridge columns add up
to the terminal's value.

This file proves that step, from the products of the leaves on.

* **The hypothesis.** `LeafProducts` says that the products of the leaves are what the verifier
  takes them to be: in the lane of a fold, the witness's leaves and the leaves of the fold's mask
  multiply to the image of the masked fold, and the leaves of each of the five congruences
  multiply to 1. It is what the product tree is for, and nothing here proves it.
* **The folds.** Under it, the integer that the mask of a fold hides is the fold of the bits of
  the committed message (`foldSum_eq_unmasked`).
* **The terminal.** Under it, the terminal's claim holds of the committed message
  (`TerminalHolds`, by `terminalHolds_of_leafProducts`). No challenge is in this step: the
  integers are small, so the equations hold as integers.

## What the claim says

`TerminalHolds` is stated with the verifier's own tables: `dataAt` is the sum, over the rows and
the active columns, of the bit times the weight of its row and the weight of its column
(`BitWeights.eqTable`). Only the bits before the pads count: the witness's leaves of a fold are
constants from `BitzLayout.firstBit` on.

## What is not here

That `BitWeights.eqTable` gives the weights of the vertices of a cube, so that `dataAt` is the value
at the point of the multilinear extension of the data bits, is `dataAt_eq_eval`
(`PQZcash/Hinoki/Soundness/Bridge/Extension.lean`).
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset CompPoly.Extension PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Fields.F128 (generator)
open PQZcash.Hinoki.BitWeights (Coordinates)

/-! ## Lists and arrays -/

/-- A product that a list of the values of a function at `0, …, n - 1` multiplies up. -/
theorem prod_map_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

/-- An entry of a list of integers that are all below a bound is below it, and so is the zero
that stands for an entry that is not there. -/
theorem getD_lt {l : List ℕ} {bound : ℕ} (h : ∀ a ∈ l, a < bound) (hbound : 0 < bound) (i : ℕ) :
    l.getD i 0 < bound := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact hbound
  | some a => exact h a (List.mem_of_getElem? hi)

/-- An entry of a list, by an index below its length, is in the list. -/
theorem getD_mem {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- An entry of two lists taken in pairs is the pair of their entries. -/
theorem getD_zip {α β : Type*} (left : List α) (right : List β) {k : ℕ}
    (h : k < (left.zip right).length) (a : α) (b : β) :
    (left.zip right).getD k (a, b) = (left.getD k a, right.getD k b) := by
  have hk := h
  rw [List.length_zip] at hk
  rw [List.getD_eq_getElem _ _ h, List.getElem_zip, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)]

/-- An entry of an array of the values of a function is the value at the entry. -/
theorem getD_map_array {α β : Type*} (f : α → β) (xs : Array α) (i : ℕ) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases xs[i]? <;> rfl

/-! ## The witness's leaves in the lane of a fold -/

/-- The address of the bit of a row in the lane of a fold: the lane is of the column
`index % activeColumns`. -/
def foldAddress (layout : BitzLayout) (index row : ℕ) : ℕ :=
  index % layout.activeColumns * layout.grid.rows + row

/-- **The exponent of a row in the lane of a fold**: the coordinate of the row's weight that the
fold is over, as an integer. The first `activeColumns` folds are over the first coordinate, and
the rest over the second. -/
def rowExponent (layout : BitzLayout) (x : Inputs) (index row : ℕ) : ℕ :=
  if index / layout.activeColumns = 0 then x.rowsConstant.getD row 0 else x.rowsRoot.getD row 0

/-- **The witness's leaves in the lane of a fold** (the data lanes of `reduce`): for each row, the
leaf of the bit of the row in the fold's column, which is the image of the row's exponent if the
bit is set and 1 if not. From `firstBit` on the grid holds pads, which the fold is not over:
the leaf of such a row is the constant 1. -/
def witnessLeaves (layout : BitzLayout) (x : Inputs) (index : ℕ) : Array Factor :=
  (Array.range layout.grid.rows).map fun row =>
    if foldAddress layout index row < layout.firstBit then
      Factor.ofBit (foldAddress layout index row)
        ((Powers.new (· * ·)).word (· * ·) (rowExponent layout x index row))
    else Factor.constant 1

/-- **The integer fold of the bits of the committed message**, for the lane of a fold: the sum
of the exponents of the rows whose bit is set, over the bits before the pads. -/
def foldSum (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (index : ℕ) : ℕ :=
  ∑ row ∈ range layout.grid.rows,
    if foldAddress layout index row < layout.firstBit ∧ bit (foldAddress layout index row) = true
    then rowExponent layout x index row else 0

/-- **The witness's leaves of a fold multiply to the image of the fold**, for exponents below
`2 ^ 64`. -/
theorem prod_witnessLeaves (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (index : ℕ)
    (hexponents : ∀ row, rowExponent layout x index row < 2 ^ 64) :
    ((witnessLeaves layout x index).toList.map (·.value bit)).prod
      = generator ^ foldSum layout x bit index := by
  rw [witnessLeaves, Array.toList_map, Array.toList_range, List.map_map, prod_map_range, foldSum,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun row _ => ?_
  simp only [Function.comp_apply]
  by_cases haddress : foldAddress layout index row < layout.firstBit
  · simp only [haddress, ↓reduceIte, true_and]
    rw [Factor.value_ofBit, Powers.word_eq (hexponents row)]
    split <;> simp
  · simp only [haddress, ↓reduceIte, false_and, pow_zero]
    rfl

/-- A fold is below the order of the group of the images, for a grid of at most `2 ^ 25` rows
and exponents below `2 ^ 64`. -/
theorem foldSum_lt (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (index : ℕ)
    (hrows : layout.grid.rows ≤ 2 ^ 25)
    (hexponents : ∀ row, rowExponent layout x index row < 2 ^ 64) :
    foldSum layout x bit index < 2 ^ 128 - 1 := by
  have hle : foldSum layout x bit index ≤ layout.grid.rows * 2 ^ 64 := by
    rw [foldSum]
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 64) fun row _ => ?_).trans
      (by rw [Finset.card_range, smul_eq_mul])
    split
    · exact Nat.le_of_lt (hexponents row)
    · exact Nat.zero_le _
  have hmul : layout.grid.rows * 2 ^ 64 ≤ 2 ^ 25 * 2 ^ 64 := Nat.mul_le_mul_right _ hrows
  have hpow : (2 : ℕ) ^ 25 * 2 ^ 64 < 2 ^ 128 - 1 := by norm_num
  omega

/-! ## The hypothesis: the products of the leaves -/

/-- **The products of the leaves are what the verifier takes them to be**, for the bits of the
committed message. This is what the product tree of the reduction is for, and it is a hypothesis
here: the product tree is not part of this file.

The root of the product tree gives a lane of a fold the image of the masked fold that was read,
and every other lane 1 (`Bitz.root`). The lane of a fold holds the witness's leaves
(`witnessLeaves`) in the first block and the leaves of the fold's mask (`Bitz.maskLeaves`) in the
second. A congruence is laid out in a lane of its own, over the two blocks
(`Bitz.layOut`). -/
structure LeafProducts (layout : BitzLayout) (x : Inputs) (m : Messages) (bit : ℕ → Bool) :
    Prop where
  /-- In the lane of a fold, the witness's leaves and the leaves of the fold's mask multiply to
  the image of the masked fold. -/
  folds : ∀ index < m.folds.length,
    ((witnessLeaves layout x index).toList.map (·.value bit)).prod
        * ((maskLeaves (· * ·) (Powers.new (· * ·)) 1 (layout.firstBit + 128 * index)
          layout.foldBits (m.folds.getD index 0)).toList.map (·.value bit)).prod
      = (Powers.new (· * ·)).power (· * ·) (m.folds.getD index 0)
  /-- The leaves of each of the five congruences multiply to 1: the three fingerprints of the
  Pallas bridge, and the two coordinates of the terminal's equation. -/
  congruences : ∀ leaves ∈ fingerprints (· * ·) (Powers.new (· * ·)) layout x m
      ++ fp64Congruences (· * ·) (Powers.new (· * ·)) layout x m,
    (leaves.toList.map (·.value bit)).prod = 1

/-! ## The folds -/

/-- **The row folds are those of the committed bits.** If the products of the leaves are what
the verifier takes them to be, the integer that the mask of a fold hides is the fold of the
bits of the committed message. It is for folds of fewer than 128 bits that were read in their
range, a grid of at most `2 ^ 25` rows, and exponents below `2 ^ 64`. -/
theorem foldSum_eq_unmasked {layout : BitzLayout} {x : Inputs} {m : Messages} {bit : ℕ → Bool}
    (hbits : layout.foldBits < 128) (hrows : layout.grid.rows ≤ 2 ^ 25)
    (hexponents : ∀ index row, rowExponent layout x index row < 2 ^ 64)
    (hfolds : ∀ fold ∈ m.folds, fold < 2 ^ layout.foldBits)
    (hleaves : LeafProducts layout x m bit) {index : ℕ} (hindex : index < m.folds.length) :
    foldSum layout x bit index
      = unmasked bit (layout.firstBit + 128 * index) layout.foldBits (m.folds.getD index 0) := by
  have hmasked : m.folds.getD index 0 < 2 ^ layout.foldBits := hfolds _ (getD_mem hindex 0)
  have h := hleaves.folds index hindex
  rw [prod_witnessLeaves layout x bit index (hexponents index),
    Powers.power_eq (lt_of_lt_of_le hmasked
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hbits)))] at h
  exact (fold_mul_prod_eq_iff bit hbits hmasked
    (foldSum_lt layout x bit index hrows (hexponents index))).mp h

/-! ## The two congruences -/

/-- **A congruence of a coordinate, in the fp64 field.** If the leaves of a congruence modulo
the order of the fp64 field multiply to 1, the sum of the coefficients of the set bits is the
target, as elements of the field. It is for terms of residues that fit two lanes of a product
tree of at most `2 ^ 25` rows, and a masked quotient of 24 bits. -/
theorem cast_setSum_of_congruence (bit : ℕ → Bool) {terms : Array BitTerm} {target : Fq}
    {pad masked rows : ℕ} (hterms : ∀ term ∈ terms, term.coefficient < fp64Modulus)
    (hsize : terms.size + 25 ≤ 2 * rows) (hrows : rows ≤ 2 ^ 25) (hmasked : masked < 2 ^ 24)
    (h : ((congruence (· * ·) (Powers.new (· * ·)) terms target.val fp64Modulus pad
      masked).toList.map (·.value bit)).prod = 1) :
    ((setSum bit terms.toList : ℕ) : Fq) = target := by
  have hmodulus : fp64Modulus = 18446744073709551557 := by
    unfold fp64Modulus modulus
    norm_num
  have htarget : target.val < 18446744073709551557 := hmodulus ▸ ZMod.val_lt target
  have hsum : (terms.toList.map (·.coefficient)).sum ≤ terms.size * 18446744073709551557 := by
    have hle := List.sum_le_length_nsmul (terms.toList.map (·.coefficient)) fp64Modulus
      fun c hc => by
        obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hc
        exact Nat.le_of_lt (hterms term (Array.mem_toList_iff.mp hterm))
    rwa [List.length_map, Array.length_toList, smul_eq_mul, hmodulus] at hle
  have hlength : terms.size * 18446744073709551557 ≤ 2 ^ 26 * 18446744073709551557 :=
    Nat.mul_le_mul_right _ (by
      have hpow : (2 : ℕ) ^ 26 = 2 * 2 ^ 25 := by norm_num
      omega)
  have hequation := (prod_congruence_eq_one_iff bit
    (fun term hterm => lt_trans (hterms term hterm) (by rw [hmodulus]; norm_num))
    (by rw [hmodulus]; norm_num at hlength ⊢; omega)
    (by rw [hmodulus]; norm_num; omega) hmasked).mp h
  have hcast := congrArg (Nat.cast : ℕ → Fq) hequation
  have hzero : ((fp64Modulus : ℕ) : Fq) = 0 := ZMod.natCast_self _
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hzero, zero_mul, add_zero] at hcast
  exact hcast

/-- **The two congruences of the terminal say that its equation holds** in the extension of the
fp64 field: the terms of the equation have the value of its target, for the bits of the
committed message. -/
theorem termsValue_eq_target {layout : BitzLayout} {x : Inputs} {m : Messages} {bit : ℕ → Bool}
    (hfits : fits layout x m.folds = true) (hrows : layout.grid.rows ≤ 2 ^ 25)
    (hquotients : ∀ quotient ∈ m.quotients, quotient < 2 ^ 24)
    (hleaves : LeafProducts layout x m bit) :
    termsValue bit (fp64Equation layout x m.folds).terms
      = (fp64Equation layout x m.folds).target.toField := by
  obtain ⟨hconstant, hroot⟩ := small_fp64Equation layout x m.folds
  simp only [fits, leafCounts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hfits
  have hfirst := cast_setSum_of_congruence bit
    (target := (fp64Equation layout x m.folds).target.constant)
    (pad := layout.quotientStart + 64 * 4) hconstant hfits.2.2.2.1 hrows
    (getD_lt hquotients (by norm_num) 3)
    (hleaves.congruences _ (Array.mem_append_right _ (by simp [fp64Congruences])))
  have hsecond := cast_setSum_of_congruence bit
    (target := (fp64Equation layout x m.folds).target.root)
    (pad := layout.quotientStart + 64 * 5) hroot hfits.2.2.2.2 hrows
    (getD_lt hquotients (by norm_num) 4)
    (hleaves.congruences _ (Array.mem_append_right _ (by simp [fp64Congruences])))
  rw [termsValue, hfirst, hsecond, Coordinates.toField]

/-! ## The terminal's equation, with what the masks hide -/

/-- A weighted sum of integers that masks hide is the sum of what was sent and the sum of what
the pads add, each with its weight. -/
theorem sum_mul_unmasked (bit : ℕ → Bool) (weight : ℕ → Fq2) (start masked : ℕ → ℕ) (bits n : ℕ)
    (h : ∀ i < n, masked i < 2 ^ bits) :
    ∑ i ∈ range n, weight i * ((unmasked bit (start i) bits (masked i) : ℕ) : Fq2)
      = ∑ i ∈ range n, weight i * ((masked i : ℕ) : Fq2)
        + ∑ i ∈ range n, weight i * ((correction bit (start i) bits (masked i) : ℤ) : Fq2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cast_unmasked bit _ (h i (Finset.mem_range.mp hi))]
  ring

/-- A weighted sum of the differences between what masks hide and what was sent is the sum of
what the pads add, each with its weight. -/
theorem sum_mul_unmasked_sub (bit : ℕ → Bool) (weight : ℕ → Fq2) (start masked : ℕ → ℕ)
    (bits n : ℕ) (h : ∀ i < n, masked i < 2 ^ bits) :
    ∑ i ∈ range n, weight i
        * (((unmasked bit (start i) bits (masked i) : ℕ) : Fq2) - ((masked i : ℕ) : Fq2))
      = ∑ i ∈ range n, weight i * ((correction bit (start i) bits (masked i) : ℤ) : Fq2) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cast_unmasked bit _ (h i (Finset.mem_range.mp hi))]
  ring

/-- **The terminal's value, from the congruences.** If the leaves of the two congruences of the
terminal multiply to 1, the terminal's value is the sum of the integers that the masks of the
folds hide, each with the fold's weight, of the pads of the rounds' coefficients, each with its
round weight, and of the differences between the columns that the pads hide and the columns that
were announced, each with its bridge weight. -/
theorem terminal_eq_of_congruences {layout : BitzLayout} {x : Inputs} {m : Messages}
    {bit : ℕ → Bool} (hfits : fits layout x m.folds = true) (hrows : layout.grid.rows ≤ 2 ^ 25)
    (hfolds : ∀ fold ∈ m.folds, fold < 2 ^ layout.foldBits)
    (hquotients : ∀ quotient ∈ m.quotients, quotient < 2 ^ 24)
    (hcolumns : ∀ masked ∈ x.announcedColumns, masked < 2 ^ layout.columnBits)
    (hleaves : LeafProducts layout x m bit) :
    x.terminal.toField
      = ∑ i ∈ range m.folds.length, (foldWeight layout x i).toField
          * ((unmasked bit (layout.firstBit + 128 * i) layout.foldBits (m.folds.getD i 0) : ℕ)
            : Fq2)
        + ∑ j ∈ range x.roundWeights.length,
          (x.roundWeights.getD j { constant := 0, root := 0 }).toField * roundPad layout bit j
        + ∑ k ∈ range (x.bridgeWeights.zip x.announcedColumns).length,
          ((x.bridgeWeights.zip x.announcedColumns).getD k
              ({ constant := 0, root := 0 }, 0)).1.toField
            * (((unmasked bit (layout.columnStart + 64 * k) layout.columnBits
                ((x.bridgeWeights.zip x.announcedColumns).getD k
                  ({ constant := 0, root := 0 }, 0)).2 : ℕ) : Fq2)
              - ((((x.bridgeWeights.zip x.announcedColumns).getD k
                  ({ constant := 0, root := 0 }, 0)).2 : ℕ) : Fq2)) := by
  have hvalue := termsValue_eq_target hfits hrows hquotients hleaves
  rw [termsValue_fp64Equation, toField_target_fp64Equation] at hvalue
  have hsent := sum_mul_unmasked bit (fun i => (foldWeight layout x i).toField)
    (fun i => layout.firstBit + 128 * i) (fun i => m.folds.getD i 0) layout.foldBits
    m.folds.length fun i hi => hfolds _ (getD_mem hi 0)
  have hbridge := sum_mul_unmasked_sub bit
    (fun k => ((x.bridgeWeights.zip x.announcedColumns).getD k
      ({ constant := 0, root := 0 }, 0)).1.toField)
    (fun k => layout.columnStart + 64 * k)
    (fun k => ((x.bridgeWeights.zip x.announcedColumns).getD k
      ({ constant := 0, root := 0 }, 0)).2) layout.columnBits
    (x.bridgeWeights.zip x.announcedColumns).length fun k hk =>
      hcolumns _ (List.of_mem_zip (getD_mem hk ({ constant := 0, root := 0 }, 0))).2
  linear_combination -hsent - hbridge - hvalue

/-! ## The claim of the terminal -/

/-- **The value at a point of the bits of the data**, with the verifier's own tables of weights
(`BitWeights.eqTable`): the sum, over the active columns and the rows, of the bit of the
committed message times the weight of its column at the point's column coordinates and the
weight of its row at the point's row coordinates. The bits from `firstBit` on, which are pads,
do not count. -/
def dataAt (layout : BitzLayout) (bit : ℕ → Bool) (point : List Fq2) : Fq2 :=
  ∑ column ∈ range layout.activeColumns, ∑ row ∈ range layout.grid.rows,
    if column * layout.grid.rows + row < layout.firstBit
        ∧ bit (column * layout.grid.rows + row) = true then
      ((BitWeights.eqTable ((point.map Coordinates.ofField).drop layout.grid.logRows)).getD column
          { constant := 0, root := 0 }).toField
        * ((BitWeights.eqTable ((point.map Coordinates.ofField).take layout.grid.logRows)).getD row
          { constant := 0, root := 0 }).toField
    else 0

/-- **The terminal of the bit sumcheck holds of the committed message**, for the bridge columns
that were announced. The terminal's value is its weight times the value at its point of the bits
of the data (`dataAt`), plus the pads of the rounds' coefficients, each times its round weight,
plus the differences between the columns that the pads hide and the columns that were announced,
each times its bridge weight. -/
def TerminalHolds (layout : BitzLayout) (bit : ℕ → Bool) (t : BitSumcheck.Terminal)
    (columns : List ℕ) : Prop :=
  t.value = t.weight * dataAt layout bit t.point
    + ∑ j ∈ range t.roundWeights.length, t.roundWeights.getD j 0 * roundPad layout bit j
    + ∑ k ∈ range (min t.bridgeWeights.length columns.length), t.bridgeWeights.getD k 0
      * (((hiddenColumn layout bit columns k : ℕ) : Fq2) - ((columns.getD k 0 : ℕ) : Fq2))

/-! ## The inputs of the reduction -/

/-- The element of two coordinates, by their least residues. -/
theorem toField_eq_natCast (e : Coordinates) :
    e.toField = ((e.constant.val : ℕ) : Fq2) + Ext.gen * ((e.root.val : ℕ) : Fq2) := by
  rw [mul_comm, ← ofCoordinates_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    Coordinates.toField]

/-- An entry of a list of the coordinates of elements is of the entry of the elements. -/
theorem toField_getD_map_ofField (l : List Fq2) (j : ℕ) :
    ((l.map Coordinates.ofField).getD j { constant := 0, root := 0 }).toField = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? with
  | none => exact Coordinates.toField_zero
  | some a => exact Coordinates.toField_ofField a

/-- An entry of a table whose entries were multiplied by `w` is the entry times `w`. -/
theorem toField_getD_map_mul (table : Array Coordinates) (w : Coordinates) (i : ℕ) :
    ((table.map fun e : Coordinates => e.mul w).getD i { constant := 0, root := 0 }).toField
      = (table.getD i { constant := 0, root := 0 }).toField * w.toField := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases table[i]? with
  | none => simp [Coordinates.toField_zero]
  | some e => simp [Coordinates.toField_mul]

/-- The exponent of a row for the first coordinate, for the inputs of the reduction: the least
residue of the first coordinate of the row's weight. -/
theorem rowsConstant_of (grid : Grid) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal)
    (bits : BitSumcheckProof) (row : ℕ) :
    (Inputs.of grid pallas terminal bits).rowsConstant.getD row 0
      = ((BitWeights.eqTable ((terminal.point.map Coordinates.ofField).take grid.logRows)).getD row
        { constant := 0, root := 0 }).constant.val := by
  have h := getD_map_array (fun e : Coordinates => e.constant.val)
    (BitWeights.eqTable ((terminal.point.map Coordinates.ofField).take grid.logRows)) row
    { constant := 0, root := 0 }
  simp only [ZMod.val_zero] at h
  exact h

/-- The exponent of a row for the second coordinate, for the inputs of the reduction. -/
theorem rowsRoot_of (grid : Grid) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal)
    (bits : BitSumcheckProof) (row : ℕ) :
    (Inputs.of grid pallas terminal bits).rowsRoot.getD row 0
      = ((BitWeights.eqTable ((terminal.point.map Coordinates.ofField).take grid.logRows)).getD row
        { constant := 0, root := 0 }).root.val := by
  have h := getD_map_array (fun e : Coordinates => e.root.val)
    (BitWeights.eqTable ((terminal.point.map Coordinates.ofField).take grid.logRows)) row
    { constant := 0, root := 0 }
  simp only [ZMod.val_zero] at h
  exact h

/-- The weight of a column, for the inputs of the reduction: the weight of the column's place
at the point's column coordinates, times the weight of the terminal. -/
theorem toField_columns_of (grid : Grid) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) (column : ℕ) :
    ((Inputs.of grid pallas terminal bits).columns.getD column
        { constant := 0, root := 0 }).toField
      = ((BitWeights.eqTable ((terminal.point.map Coordinates.ofField).drop grid.logRows)).getD
          column { constant := 0, root := 0 }).toField * terminal.weight :=
  (toField_getD_map_mul _ (Coordinates.ofField terminal.weight) column).trans
    (by rw [Coordinates.toField_ofField])

/-- The exponents of the rows are residues of the order of the fp64 field, for the inputs of
the reduction. -/
theorem rowExponent_of_lt (layout : BitzLayout) (grid : Grid) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) (index row : ℕ) :
    rowExponent layout (Inputs.of grid pallas terminal bits) index row < 2 ^ 64 := by
  have hmodulus : modulus < 2 ^ 64 := by
    unfold modulus
    norm_num
  rw [rowExponent]
  split
  · rw [rowsConstant_of]
    exact lt_trans (ZMod.val_lt _) hmodulus
  · rw [rowsRoot_of]
    exact lt_trans (ZMod.val_lt _) hmodulus

/-! ## The folds, each with its weight -/

/-- The weight of a fold of the first coordinate is the weight of its column. -/
theorem foldWeight_first {layout : BitzLayout} {x : Inputs} {c : ℕ}
    (hc : c < layout.activeColumns) :
    foldWeight layout x c = x.columns.getD c { constant := 0, root := 0 } := by
  rw [foldWeight, ite_eq_left hc, Nat.mod_eq_of_lt hc]

/-- The weight of a fold of the second coordinate is the weight of its column times `u`. -/
theorem foldWeight_second {layout : BitzLayout} {x : Inputs} {c : ℕ}
    (hc : c < layout.activeColumns) :
    foldWeight layout x (layout.activeColumns + c)
      = (x.columns.getD c { constant := 0, root := 0 }).mul { constant := 0, root := 1 } := by
  rw [foldWeight, ite_eq_right (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hc]

/-- A fold of the first coordinate, over the bits of its column. -/
theorem foldSum_first {layout : BitzLayout} {x : Inputs} {bit : ℕ → Bool} {c : ℕ}
    (hc : c < layout.activeColumns) :
    foldSum layout x bit c = ∑ row ∈ range layout.grid.rows,
      if c * layout.grid.rows + row < layout.firstBit
          ∧ bit (c * layout.grid.rows + row) = true then x.rowsConstant.getD row 0 else 0 := by
  simp only [foldSum, foldAddress, rowExponent, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc,
    ↓reduceIte]

/-- A fold of the second coordinate, over the bits of its column. -/
theorem foldSum_second {layout : BitzLayout} {x : Inputs} {bit : ℕ → Bool} {c : ℕ}
    (hc : c < layout.activeColumns) :
    foldSum layout x bit (layout.activeColumns + c) = ∑ row ∈ range layout.grid.rows,
      if c * layout.grid.rows + row < layout.firstBit
          ∧ bit (c * layout.grid.rows + row) = true then x.rowsRoot.getD row 0 else 0 := by
  have hdiv : (layout.activeColumns + c) / layout.activeColumns = 1 := by
    rw [Nat.add_div_left _ (by omega), Nat.div_eq_of_lt hc]
  simp only [foldSum, foldAddress, rowExponent, Nat.add_mod_left, Nat.mod_eq_of_lt hc, hdiv,
    one_ne_zero, ↓reduceIte]

/-- **The two folds of a column, each with its weight**: the weight of the column times the sum,
over the set bits of the column's data, of the element whose coordinates are the row's two
exponents. -/
theorem foldPair (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) {c : ℕ}
    (hc : c < layout.activeColumns) :
    (foldWeight layout x c).toField * ((foldSum layout x bit c : ℕ) : Fq2)
        + (foldWeight layout x (layout.activeColumns + c)).toField
          * ((foldSum layout x bit (layout.activeColumns + c) : ℕ) : Fq2)
      = (x.columns.getD c { constant := 0, root := 0 }).toField
        * ∑ row ∈ range layout.grid.rows,
          if c * layout.grid.rows + row < layout.firstBit
              ∧ bit (c * layout.grid.rows + row) = true then
            ((x.rowsConstant.getD row 0 : ℕ) : Fq2) + Ext.gen * ((x.rowsRoot.getD row 0 : ℕ) : Fq2)
          else 0 := by
  rw [foldWeight_first hc, foldWeight_second hc, foldSum_first hc, foldSum_second hc,
    Coordinates.toField_mul, toField_root, Nat.cast_sum, Nat.cast_sum, mul_assoc, ← mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun row _ => ?_)
  by_cases hdata : c * layout.grid.rows + row < layout.firstBit
      ∧ bit (c * layout.grid.rows + row) = true
  · simp only [ite_eq_left hdata]
  · simp only [ite_eq_right hdata, Nat.cast_zero, mul_zero, add_zero]

/-- **The folds, each with its weight, are the terminal's weight times the value at its point
of the bits of the data**, for the inputs of the reduction. -/
theorem sum_folds_of (layout : BitzLayout) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) (bit : ℕ → Bool) :
    ∑ i ∈ range (layout.activeColumns * 2),
        (foldWeight layout (Inputs.of layout.grid pallas terminal bits) i).toField
          * ((foldSum layout (Inputs.of layout.grid pallas terminal bits) bit i : ℕ) : Fq2)
      = terminal.weight * dataAt layout bit terminal.point := by
  rw [Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, dataAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [foldPair layout _ bit (Finset.mem_range.mp hc), toField_columns_of, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun row _ => ?_
  rw [rowsConstant_of, rowsRoot_of, ← toField_eq_natCast]
  by_cases hdata : c * layout.grid.rows + row < layout.firstBit
      ∧ bit (c * layout.grid.rows + row) = true
  · simp only [ite_eq_left hdata]
    ring
  · simp only [ite_eq_right hdata, mul_zero]

/-! ## In an accepted stage -/

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The row folds of an accepted stage are those of the committed bits**, if the products of
the leaves are what the verifier takes them to be: the integer that the mask of a fold hides is
the fold of the bits of the committed message. -/
theorem foldSum_eq_unmasked_of_leafProducts {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool)
    (hleaves : LeafProducts layout (Inputs.of layout.grid pallas terminal proof.bits)
      reduction.exchange.messages bit) {index : ℕ} (hindex : index < layout.folds) :
    foldSum layout (Inputs.of layout.grid pallas terminal proof.bits) bit index
      = unmasked bit (layout.firstBit + 128 * index) layout.foldBits
        (reduction.exchange.messages.folds.getD index 0) := by
  obtain ⟨hread, -⟩ := Key.of_bitzReductionWithin hlayout h
  have hkey := keyLayout_of_bitz? hlayout
  have hlog := hkey.logRows_le
  exact foldSum_eq_unmasked (by unfold BitzLayout.foldBits; omega) hkey.rows_le
    (rowExponent_of_lt layout layout.grid pallas terminal proof.bits) hread.folds_lt hleaves
    (hread.folds_length ▸ hindex)

/-- **The integer folds and the two fp64 congruences.** In an accepted stage, for a proof whose
columns are below their bound: if the products of the leaves are what the verifier takes them
to be (`LeafProducts`), then the terminal of the bit sumcheck holds of the committed message
(`TerminalHolds`). There is no challenge in this step. -/
theorem terminalHolds_of_leafProducts {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool)
    (hcolumns : ∀ column ∈ proof.bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (hleaves : LeafProducts layout (Inputs.of layout.grid pallas terminal proof.bits)
      reduction.exchange.messages bit) :
    TerminalHolds layout bit terminal (proof.bits.columns.toList.map (·.toNat)) := by
  obtain ⟨hread, -⟩ := Key.of_bitzReductionWithin hlayout h
  have hkey := keyLayout_of_bitz? hlayout
  have hannounced : ∀ masked ∈ proof.bits.columns.toList.map (·.toNat),
      masked < 2 ^ layout.columnBits := fun masked hmasked => by
    obtain ⟨column, hcolumn, rfl⟩ := List.mem_map.mp hmasked
    exact hcolumns column hcolumn
  have hvalue := terminal_eq_of_congruences hread.fits hkey.rows_le hread.folds_lt
    hread.quotients_lt hannounced hleaves
  -- The folds that the masks hide are the folds of the committed bits.
  have hfolds : ∑ i ∈ range reduction.exchange.messages.folds.length,
      (foldWeight layout (Inputs.of layout.grid pallas terminal proof.bits) i).toField
        * ((unmasked bit (layout.firstBit + 128 * i) layout.foldBits
          (reduction.exchange.messages.folds.getD i 0) : ℕ) : Fq2)
      = terminal.weight * dataAt layout bit terminal.point := by
    rw [← sum_folds_of layout pallas terminal proof.bits bit, hread.folds_length,
      BitzLayout.folds]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [foldSum_eq_unmasked_of_leafProducts hlayout h bit hleaves
      (by rw [BitzLayout.folds]; exact Finset.mem_range.mp hi)]
  -- The weights of the rounds' coefficients, in the extension field.
  have hrounds : ∑ j ∈ range (terminal.roundWeights.map Coordinates.ofField).length,
      ((terminal.roundWeights.map Coordinates.ofField).getD j
        { constant := 0, root := 0 }).toField * roundPad layout bit j
      = ∑ j ∈ range terminal.roundWeights.length,
        terminal.roundWeights.getD j 0 * roundPad layout bit j := by
    rw [List.length_map]
    exact Finset.sum_congr rfl fun j _ => by rw [toField_getD_map_ofField]
  -- The weights of the bridge columns, and the columns that were announced.
  have hbridge : ∑ k ∈ range ((terminal.bridgeWeights.map Coordinates.ofField).zip
        (proof.bits.columns.toList.map (·.toNat))).length,
      (((terminal.bridgeWeights.map Coordinates.ofField).zip
          (proof.bits.columns.toList.map (·.toNat))).getD k
            ({ constant := 0, root := 0 }, 0)).1.toField
        * (((unmasked bit (layout.columnStart + 64 * k) layout.columnBits
            (((terminal.bridgeWeights.map Coordinates.ofField).zip
              (proof.bits.columns.toList.map (·.toNat))).getD k
                ({ constant := 0, root := 0 }, 0)).2 : ℕ) : Fq2)
          - (((((terminal.bridgeWeights.map Coordinates.ofField).zip
              (proof.bits.columns.toList.map (·.toNat))).getD k
                ({ constant := 0, root := 0 }, 0)).2 : ℕ) : Fq2))
      = ∑ k ∈ range (min terminal.bridgeWeights.length
          (proof.bits.columns.toList.map (·.toNat)).length),
        terminal.bridgeWeights.getD k 0
          * (((hiddenColumn layout bit (proof.bits.columns.toList.map (·.toNat)) k : ℕ) : Fq2)
            - (((proof.bits.columns.toList.map (·.toNat)).getD k 0 : ℕ) : Fq2)) := by
    rw [List.length_zip, List.length_map]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [getD_zip _ _ (by
      rw [List.length_zip, List.length_map]
      exact Finset.mem_range.mp hk), toField_getD_map_ofField, hiddenColumn]
  rw [TerminalHolds, ← hfolds, ← hrounds, ← hbridge, ← Coordinates.toField_ofField terminal.value]
  exact hvalue

end PQZcash.Hinoki.Bitz.Bridge

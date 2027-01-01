module

public import PQZcash.Hinoki.Soundness.Bridge.Pallas

@[expose] public section

/-!
# The BitZ bridge: the equation of the bit sumcheck's terminal

`Bitz.fp64Equation` computes the terms and the target of an equation in the extension of the fp64
field, coordinate by coordinate, in three loops over `CoordinateTerms.append`
(`PQZcash/Hinoki/Bitz/Claim.lean`). This file proves what the loops compute.

* The terms of the two coordinates have a value in the extension, for the bits of the committed
  message (`termsValue`). `CoordinateTerms.append` adds to it the weight times what the bits of a
  pad add to an integer that was sent masked (`termsValue_append`).
* The value of the equation's terms is the sum of what the pads of the folds, of the rounds'
  coefficients and of the bridge columns add, each with its weight
  (`termsValue_fp64Equation`), and the target is the terminal's value less the folds that were
  sent, each with its weight (`toField_target_fp64Equation`).
* Every coefficient is a residue of the order of the fp64 field (`small_fp64Equation`), which
  the statement of a congruence asks.

Nothing here is about the leaves or the product tree.
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset CompPoly.Extension PQZcash.Fields.Fp64
open PQZcash.Hinoki.BitWeights (Coordinates)

/-! ## Coordinates -/

/-- The coordinates zero and one are of `u`, the square root of 2. -/
theorem toField_root : ({ constant := 0, root := 1 } : Coordinates).toField = (Ext.gen : Fq2) := by
  simp only [Coordinates.toField, ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase, map_zero, map_one,
    zero_add, one_mul]

/-- The element whose coordinates are two integers. -/
theorem ofCoordinates_natCast (a b : ℕ) :
    ofCoordinates (a : Fq) (b : Fq) = (a : Fq2) + (b : Fq2) * Ext.gen := by
  rw [ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase, ← Ext.algebraMap_eq_ofBase, map_natCast,
    map_natCast]

/-! ## The terms of the two coordinates -/

/-- **The value of the terms of the two coordinates**, for the bits of the committed message:
the element of the extension whose coordinates are the sums of the coefficients of the set
bits. -/
def termsValue (bit : ℕ → Bool) (t : CoordinateTerms) : Fq2 :=
  ofCoordinates ((setSum bit t.constant.toList : ℕ) : Fq) ((setSum bit t.root.toList : ℕ) : Fq)

/-- The coefficients of the terms of both coordinates are residues of the order of the fp64
field. -/
def Small (t : CoordinateTerms) : Prop :=
  (∀ term ∈ t.constant, term.coefficient < fp64Modulus)
    ∧ ∀ term ∈ t.root, term.coefficient < fp64Modulus

/-- The weight that `CoordinateTerms.append` gives a bit, with its sign: negated if the bit's
place is set in `complemented`. -/
def signedAt (complemented : ℕ) (current : Coordinates) (offset : ℕ) : Coordinates :=
  if complemented.testBit offset = true then
    ({ constant := 0, root := 0 } : Coordinates).sub current
  else current

/-- **The state of the loop of `CoordinateTerms.append`**: the terms of the two coordinates, and
the weight of the next bit. -/
structure AppendState where
  /-- The terms of the first coordinate. -/
  constant : Array BitTerm
  /-- The terms of the second coordinate. -/
  root : Array BitTerm
  /-- The weight of the next bit. -/
  current : Coordinates

/-- One step of the loop of `CoordinateTerms.append`, on the terms of the two coordinates and
the weight of the bit. -/
def appendStep (bit complemented : ℕ) (s : AppendState) (offset : ℕ) : AppendState :=
  if (signedAt complemented s.current offset).constant.val ≠ 0 then
    if (signedAt complemented s.current offset).root.val ≠ 0 then
      { constant := s.constant.push
          { bit := bit + offset
            coefficient := (signedAt complemented s.current offset).constant.val },
        root := s.root.push
          { bit := bit + offset, coefficient := (signedAt complemented s.current offset).root.val },
        current := s.current.add s.current }
    else
      { constant := s.constant.push
          { bit := bit + offset
            coefficient := (signedAt complemented s.current offset).constant.val },
        root := s.root, current := s.current.add s.current }
  else
    if (signedAt complemented s.current offset).root.val ≠ 0 then
      { constant := s.constant,
        root := s.root.push
          { bit := bit + offset, coefficient := (signedAt complemented s.current offset).root.val },
        current := s.current.add s.current }
    else { constant := s.constant, root := s.root, current := s.current.add s.current }

/-- **`CoordinateTerms.append`, as a loop over a list.** -/
theorem append_eq_foldl (t : CoordinateTerms) (bit width : ℕ) (weight : Coordinates)
    (complemented : ℕ) :
    t.append bit width weight complemented
      = { constant := ((List.range' 0 width).foldl (appendStep bit complemented)
            { constant := t.constant, root := t.root, current := weight }).constant
          root := ((List.range' 0 width).foldl (appendStep bit complemented)
            { constant := t.constant, root := t.root, current := weight }).root } := by
  unfold CoordinateTerms.append
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind,
    ite_pure_yield, Std.Legacy.Range.size, Id.run_pure, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rw [List.foldl_hom (fun s : AppendState => (s.constant, s.root, s.current))
    (g₁ := appendStep bit complemented) (init := ⟨_, _, _⟩)]
  intro _ _
  unfold appendStep signedAt
  dsimp only
  split_ifs <;> rfl

/-- A step adds a term to the first coordinate if its coefficient is not zero. -/
theorem appendStep_constant (bit complemented : ℕ) (s : AppendState) (offset : ℕ) :
    (appendStep bit complemented s offset).constant
      = if (signedAt complemented s.current offset).constant.val ≠ 0 then
          s.constant.push
            { bit := bit + offset
              coefficient := (signedAt complemented s.current offset).constant.val }
        else s.constant := by
  unfold appendStep
  split_ifs <;> rfl

/-- A step adds a term to the second coordinate if its coefficient is not zero. -/
theorem appendStep_root (bit complemented : ℕ) (s : AppendState) (offset : ℕ) :
    (appendStep bit complemented s offset).root
      = if (signedAt complemented s.current offset).root.val ≠ 0 then
          s.root.push
            { bit := bit + offset
              coefficient := (signedAt complemented s.current offset).root.val }
        else s.root := by
  unfold appendStep
  split_ifs <;> rfl

/-- A step doubles the weight. -/
theorem appendStep_current (bit complemented : ℕ) (s : AppendState) (offset : ℕ) :
    (appendStep bit complemented s offset).current = s.current.add s.current := by
  unfold appendStep
  split_ifs <;> rfl

/-- A term that is added if its coefficient is not zero adds the coefficient to the sum of the
set bits, as an element of the fp64 field, if its bit is set. -/
theorem cast_setSum_pushIf (bitOf : ℕ → Bool) (terms : Array BitTerm) (address : ℕ) (v : Fq) :
    ((setSum bitOf (if v.val ≠ 0 then terms.push { bit := address, coefficient := v.val }
        else terms).toList : ℕ) : Fq)
      = (setSum bitOf terms.toList : ℕ) + if bitOf address then v else 0 := by
  split
  · rw [setSum_push, Nat.cast_add]
    by_cases hbit : bitOf address = true
    · simp only [hbit, ↓reduceIte, ZMod.natCast_zmod_val]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
  · rename_i hzero
    rw [(ZMod.val_eq_zero v).mp (not_not.mp hzero)]
    simp

/-- A term that is added if its coefficient is not zero has a residue for coefficient. -/
theorem coefficient_lt_of_mem_pushIf {terms : Array BitTerm} {address : ℕ} {v : Fq}
    (h : ∀ term ∈ terms, term.coefficient < fp64Modulus) :
    ∀ term ∈ (if v.val ≠ 0 then terms.push { bit := address, coefficient := v.val } else terms),
      term.coefficient < fp64Modulus := by
  split
  · intro term hterm
    rcases Array.mem_push.mp hterm with hmem | rfl
    · exact h term hmem
    · exact ZMod.val_lt v
  · exact h

/-- The first coordinate of the weight of a bit, with its sign. -/
theorem signedAt_constant (complemented : ℕ) (current : Coordinates) (offset : ℕ) :
    (signedAt complemented current offset).constant
      = if complemented.testBit offset = true then -current.constant else current.constant := by
  unfold signedAt
  split <;> simp [Coordinates.sub]

/-- The second coordinate of the weight of a bit, with its sign. -/
theorem signedAt_root (complemented : ℕ) (current : Coordinates) (offset : ℕ) :
    (signedAt complemented current offset).root
      = if complemented.testBit offset = true then -current.root else current.root := by
  unfold signedAt
  split <;> simp [Coordinates.sub]

/-- What a step adds to one coordinate, as the coordinate of the weight times what the bit adds
to a masked integer. -/
theorem step_eq (bitOf : ℕ → Bool) (bit complemented j : ℕ) (w : Fq) :
    (if bitOf (bit + j) then
        (if complemented.testBit j = true then -(2 ^ j * w) else 2 ^ j * w) else 0)
      = w * (((if bitOf (bit + j) then (if complemented.testBit j then -(2 ^ j : ℤ) else 2 ^ j)
        else 0 : ℤ) : ℤ) : Fq) := by
  by_cases hbit : bitOf (bit + j) = true <;> by_cases hflip : complemented.testBit j = true
    <;> simp only [hbit, hflip, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring

/-- **What the loop of `CoordinateTerms.append` keeps**: the weight doubles at each bit, and the
sums of the set bits of the two coordinates grow by the coordinates of the weight times what the
bits so far add to a masked integer. -/
theorem foldl_appendStep (bitOf : ℕ → Bool) (t : CoordinateTerms) (bit : ℕ) (weight : Coordinates)
    (complemented width : ℕ) :
    ((setSum bitOf ((List.range' 0 width).foldl (appendStep bit complemented)
        { constant := t.constant, root := t.root, current := weight }).constant.toList : ℕ) : Fq)
        = (setSum bitOf t.constant.toList : ℕ)
          + weight.constant * ((correction bitOf bit width complemented : ℤ) : Fq)
      ∧ ((setSum bitOf ((List.range' 0 width).foldl (appendStep bit complemented)
        { constant := t.constant, root := t.root, current := weight }).root.toList : ℕ) : Fq)
        = (setSum bitOf t.root.toList : ℕ)
          + weight.root * ((correction bitOf bit width complemented : ℤ) : Fq) := by
  have h := foldl_range'_induction (appendStep bit complemented)
    (fun j s => s.current.constant = 2 ^ j * weight.constant
      ∧ s.current.root = 2 ^ j * weight.root
      ∧ ((setSum bitOf s.constant.toList : ℕ) : Fq) = (setSum bitOf t.constant.toList : ℕ)
        + weight.constant * ((correction bitOf bit j complemented : ℤ) : Fq)
      ∧ ((setSum bitOf s.root.toList : ℕ) : Fq) = (setSum bitOf t.root.toList : ℕ)
        + weight.root * ((correction bitOf bit j complemented : ℤ) : Fq))
    { constant := t.constant, root := t.root, current := weight } width ?_ ?_
  · exact ⟨h.2.2.1, h.2.2.2⟩
  · refine ⟨by rw [pow_zero, one_mul], by rw [pow_zero, one_mul], ?_, ?_⟩ <;>
      simp [correction]
  · intro j _ s ⟨hconstant, hroot, hfirst, hsecond⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [appendStep_current, Coordinates.add, hconstant]
      ring
    · rw [appendStep_current, Coordinates.add, hroot]
      ring
    · rw [appendStep_constant, cast_setSum_pushIf, hfirst, signedAt_constant, hconstant,
        correction_succ, Int.cast_add, step_eq]
      ring
    · rw [appendStep_root, cast_setSum_pushIf, hsecond, signedAt_root, hroot,
        correction_succ, Int.cast_add, step_eq]
      ring

/-- **`CoordinateTerms.append` adds the weight times what the bits of the pad add** to an
integer that was sent masked as `complemented`: the value of the terms grows by the weight times
`correction`. -/
theorem termsValue_append (bitOf : ℕ → Bool) (t : CoordinateTerms) (bit width : ℕ)
    (weight : Coordinates) (complemented : ℕ) :
    termsValue bitOf (t.append bit width weight complemented)
      = termsValue bitOf t
        + weight.toField * ((correction bitOf bit width complemented : ℤ) : Fq2) := by
  obtain ⟨hconstant, hroot⟩ := foldl_appendStep bitOf t bit weight complemented width
  rw [append_eq_foldl]
  simp only [termsValue, hconstant, hroot, Coordinates.toField, ofCoordinates_eq,
    ← Ext.algebraMap_eq_ofBase, map_add, map_mul, map_intCast]
  ring

/-- `CoordinateTerms.append` keeps the coefficients residues. -/
theorem small_append {t : CoordinateTerms} (h : Small t) (bit width : ℕ) (weight : Coordinates)
    (complemented : ℕ) : Small (t.append bit width weight complemented) := by
  rw [append_eq_foldl]
  exact foldl_range'_induction (appendStep bit complemented)
    (fun _ s => (∀ term ∈ s.constant, term.coefficient < fp64Modulus)
      ∧ ∀ term ∈ s.root, term.coefficient < fp64Modulus)
    { constant := t.constant, root := t.root, current := weight } width h fun j _ s hs => by
      rw [appendStep_constant, appendStep_root]
      exact ⟨coefficient_lt_of_mem_pushIf hs.1, coefficient_lt_of_mem_pushIf hs.2⟩

/-! ## The three loops of the equation -/

/-- **The weight of a fold in the terminal's equation**: the weight of the fold's column, and
for the folds of the second coordinate also `u`. -/
def foldWeight (layout : BitzLayout) (x : Inputs) (index : ℕ) : Coordinates :=
  if index < layout.activeColumns then
    x.columns.getD (index % layout.activeColumns) { constant := 0, root := 0 }
  else
    (x.columns.getD (index % layout.activeColumns) { constant := 0, root := 0 }).mul
      { constant := 0, root := 1 }

/-- **The state of the loop over the folds**: the target, the terms, and the index of the next
fold. -/
structure FoldsState where
  /-- The target. -/
  target : Coordinates
  /-- The terms. -/
  terms : CoordinateTerms
  /-- The index of the next fold. -/
  index : ℕ

/-- One step of the loop over the folds: on the target, the terms and the index. -/
def foldsStep (layout : BitzLayout) (x : Inputs) (s : FoldsState) (masked : ℕ) : FoldsState :=
  { target := s.target.sub ((foldWeight layout x s.index).scale (masked : Fq)),
    terms := s.terms.append (layout.firstBit + 128 * s.index) layout.foldBits
      (foldWeight layout x s.index) masked,
    index := s.index + 1 }

/-- One step of the loop over the weights of the rounds' coefficients. -/
def roundsStep (layout : BitzLayout) (s : CoordinateTerms × ℕ) (weight : Coordinates) :
    CoordinateTerms × ℕ :=
  ((s.1.append (layout.roundStart + 128 * s.2) 64 weight 0).append
      (layout.roundStart + 128 * s.2 + 64) 64 (weight.mul { constant := 0, root := 1 }) 0,
    s.2 + 1)

/-- One step of the loop over the weights of the bridge columns and the announced columns. -/
def bridgeStep (layout : BitzLayout) (s : CoordinateTerms × ℕ) (a : Coordinates × ℕ) :
    CoordinateTerms × ℕ :=
  (s.1.append (layout.columnStart + 64 * s.2) layout.columnBits a.1 a.2, s.2 + 1)

/-- **The equation of the terminal, as three loops over lists**: over the masked folds, over
the weights of the rounds' coefficients, and over the bridge columns. -/
theorem fp64Equation_eq_foldl (layout : BitzLayout) (x : Inputs) (folds : List ℕ) :
    fp64Equation layout x folds
      = { terms := ((x.bridgeWeights.zip x.announcedColumns).foldl (bridgeStep layout)
            ((x.roundWeights.foldl (roundsStep layout)
              ((folds.foldl (foldsStep layout x)
                { target := x.terminal, terms := { constant := #[], root := #[] },
                  index := 0 }).terms, 0)).1, 0)).1
          target := (folds.foldl (foldsStep layout x)
            { target := x.terminal, terms := { constant := #[], root := #[] },
              index := 0 }).target } := by
  unfold fp64Equation
  simp only [List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [List.foldl_hom (fun s : FoldsState => (s.target, s.terms, s.index))
    (g₁ := foldsStep layout x) (init := ⟨_, _, _⟩)]
  · rfl
  · intro _ _
    rfl

/-- **The pad of a coefficient of the rounds**, for the bits of the committed message: the
element whose two coordinates are the integers of the 64 bits from the pad's place on, and of
the 64 bits after them. -/
def roundPad (layout : BitzLayout) (bit : ℕ → Bool) (index : ℕ) : Fq2 :=
  ofCoordinates ((integerAt bit (layout.roundStart + 128 * index) 64 : ℕ) : Fq)
    ((integerAt bit (layout.roundStart + 128 * index + 64) 64 : ℕ) : Fq)

/-- A property that every step of a loop keeps holds at its end. -/
theorem foldl_invariant {α σ : Type*} (f : σ → α → σ) (P : σ → Prop) (l : List α) (init : σ)
    (h0 : P init) (hstep : ∀ s a, P s → P (f s a)) : P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih => exact ih _ (hstep _ _ h0)

/-- An entry of a list, by its index. -/
theorem getD_of_getElem? {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) (d : α) :
    l.getD k d = a := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- **The loop over the folds.** The target is the terminal's value less the masked folds, each
with its weight, and the terms have the value of what the pads of the folds add, each with its
weight. -/
theorem foldl_foldsStep (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (folds : List ℕ) :
    (folds.foldl (foldsStep layout x)
          { target := x.terminal, terms := { constant := #[], root := #[] },
            index := 0 }).target.toField
        = x.terminal.toField - ∑ i ∈ range folds.length,
          (foldWeight layout x i).toField * ((folds.getD i 0 : ℕ) : Fq2)
      ∧ termsValue bit
          (folds.foldl (foldsStep layout x)
            { target := x.terminal, terms := { constant := #[], root := #[] },
              index := 0 }).terms
        = ∑ i ∈ range folds.length, (foldWeight layout x i).toField
          * ((correction bit (layout.firstBit + 128 * i) layout.foldBits (folds.getD i 0) : ℤ)
            : Fq2) := by
  have h := foldl_index_induction (foldsStep layout x)
    (fun k s => s.index = k
      ∧ s.target.toField = x.terminal.toField - ∑ i ∈ range k,
        (foldWeight layout x i).toField * ((folds.getD i 0 : ℕ) : Fq2)
      ∧ termsValue bit s.terms = ∑ i ∈ range k, (foldWeight layout x i).toField
        * ((correction bit (layout.firstBit + 128 * i) layout.foldBits (folds.getD i 0) : ℤ)
          : Fq2))
    { target := x.terminal, terms := { constant := #[], root := #[] }, index := 0 } folds ?_ ?_
  · exact h.2
  · refine ⟨rfl, by rw [Finset.range_zero, Finset.sum_empty, sub_zero], ?_⟩
    rw [Finset.range_zero, Finset.sum_empty, termsValue]
    simp [ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase]
  · rintro k a ha s ⟨rfl, htarget, hterms⟩
    have hget := getD_of_getElem? ha 0
    refine ⟨rfl, ?_, ?_⟩
    · simp only [foldsStep]
      rw [Coordinates.toField_sub, Coordinates.toField_scale, htarget, Finset.sum_range_succ, hget,
        map_natCast]
      ring
    · simp only [foldsStep]
      rw [termsValue_append, hterms, Finset.sum_range_succ, hget]

/-- **The loop over the weights of the rounds' coefficients.** The value of the terms grows by
the pads of the coefficients, each with its weight. -/
theorem foldl_roundsStep (layout : BitzLayout) (bit : ℕ → Bool) (weights : List Coordinates)
    (t : CoordinateTerms) :
    termsValue bit (weights.foldl (roundsStep layout) (t, 0)).1
      = termsValue bit t + ∑ j ∈ range weights.length,
        (weights.getD j { constant := 0, root := 0 }).toField * roundPad layout bit j := by
  have h := foldl_index_induction (roundsStep layout)
    (fun k s => s.2 = k ∧ termsValue bit s.1 = termsValue bit t + ∑ j ∈ range k,
      (weights.getD j { constant := 0, root := 0 }).toField * roundPad layout bit j)
    (t, 0) weights ?_ ?_
  · exact h.2
  · exact ⟨rfl, by rw [Finset.range_zero, Finset.sum_empty, add_zero]⟩
  · rintro k a ha s ⟨rfl, hterms⟩
    refine ⟨rfl, ?_⟩
    simp only [roundsStep]
    rw [termsValue_append, termsValue_append, hterms, Finset.sum_range_succ,
      getD_of_getElem? ha, correction_zero, correction_zero, BitWeights.Coordinates.toField_mul,
      toField_root, roundPad, ofCoordinates_natCast, Int.cast_natCast, Int.cast_natCast]
    ring

/-- **The loop over the bridge columns.** The value of the terms grows by what the pads of the
columns add to the announced columns, each with its weight. -/
theorem foldl_bridgeStep (layout : BitzLayout) (bit : ℕ → Bool) (pairs : List (Coordinates × ℕ))
    (t : CoordinateTerms) :
    termsValue bit (pairs.foldl (bridgeStep layout) (t, 0)).1
      = termsValue bit t + ∑ k ∈ range pairs.length,
        (pairs.getD k ({ constant := 0, root := 0 }, 0)).1.toField
          * ((correction bit (layout.columnStart + 64 * k) layout.columnBits
            (pairs.getD k ({ constant := 0, root := 0 }, 0)).2 : ℤ) : Fq2) := by
  have h := foldl_index_induction (bridgeStep layout)
    (fun k s => s.2 = k ∧ termsValue bit s.1 = termsValue bit t + ∑ k ∈ range k,
      (pairs.getD k ({ constant := 0, root := 0 }, 0)).1.toField
        * ((correction bit (layout.columnStart + 64 * k) layout.columnBits
          (pairs.getD k ({ constant := 0, root := 0 }, 0)).2 : ℤ) : Fq2))
    (t, 0) pairs ?_ ?_
  · exact h.2
  · exact ⟨rfl, by rw [Finset.range_zero, Finset.sum_empty, add_zero]⟩
  · rintro k a ha s ⟨rfl, hterms⟩
    refine ⟨rfl, ?_⟩
    simp only [bridgeStep]
    rw [termsValue_append, hterms, Finset.sum_range_succ, getD_of_getElem? ha, add_assoc]

/-! ## The equation -/

/-- **The target of the terminal's equation**: the terminal's value less the masked folds, each
with its weight. -/
theorem toField_target_fp64Equation (layout : BitzLayout) (x : Inputs) (folds : List ℕ) :
    (fp64Equation layout x folds).target.toField
      = x.terminal.toField - ∑ i ∈ range folds.length,
        (foldWeight layout x i).toField * ((folds.getD i 0 : ℕ) : Fq2) := by
  rw [fp64Equation_eq_foldl]
  exact (foldl_foldsStep layout x (fun _ => false) folds).1

/-- **The value of the terms of the terminal's equation**, for the bits of the committed
message: what the pads of the folds add to the masked folds, each with the fold's weight, then
the pads of the rounds' coefficients, each with its round weight, then what the pads of the
bridge columns add to the announced columns, each with its bridge weight. -/
theorem termsValue_fp64Equation (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool)
    (folds : List ℕ) :
    termsValue bit (fp64Equation layout x folds).terms
      = ∑ i ∈ range folds.length, (foldWeight layout x i).toField
          * ((correction bit (layout.firstBit + 128 * i) layout.foldBits (folds.getD i 0) : ℤ)
            : Fq2)
        + ∑ j ∈ range x.roundWeights.length,
          (x.roundWeights.getD j { constant := 0, root := 0 }).toField * roundPad layout bit j
        + ∑ k ∈ range (x.bridgeWeights.zip x.announcedColumns).length,
          ((x.bridgeWeights.zip x.announcedColumns).getD k
              ({ constant := 0, root := 0 }, 0)).1.toField
            * ((correction bit (layout.columnStart + 64 * k) layout.columnBits
              ((x.bridgeWeights.zip x.announcedColumns).getD k
                ({ constant := 0, root := 0 }, 0)).2 : ℤ) : Fq2) := by
  rw [fp64Equation_eq_foldl]
  simp only
  rw [foldl_bridgeStep, foldl_roundsStep, (foldl_foldsStep layout x bit folds).2]

/-- **Every coefficient of the terminal's equation is a residue** of the order of the fp64
field. -/
theorem small_fp64Equation (layout : BitzLayout) (x : Inputs) (folds : List ℕ) :
    Small (fp64Equation layout x folds).terms := by
  rw [fp64Equation_eq_foldl]
  refine foldl_invariant (bridgeStep layout) (fun s => Small s.1) _ _ ?_
    fun s a h => small_append h _ _ _ _
  refine foldl_invariant (roundsStep layout) (fun s => Small s.1) _ _ ?_
    fun s a h => small_append (small_append h _ _ _ _) _ _ _ _
  refine foldl_invariant (foldsStep layout x) (fun s => Small s.terms) _ _ ?_
    fun s a h => small_append h _ _ _ _
  exact ⟨fun term h => absurd h (by simp), fun term h => absurd h (by simp)⟩

end PQZcash.Hinoki.Bitz.Bridge

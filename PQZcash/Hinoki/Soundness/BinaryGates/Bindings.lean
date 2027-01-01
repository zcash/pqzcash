module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.Soundness.BinaryGates.Gates

@[expose] public section

/-!
# The weights of the bound bits: what the loops compute

Each bound bit of the binary circuit has a weight in the claim of the circuit. The sixth stage of
Hinoki's verifier computes with those weights in two loops, `Circuit.boundConstant` and
`Circuit.boundSums`, and takes the sum of products `dot` of what the second leaves
(`PQZcash/Hinoki/RingSwitch/Claim.lean`). They follow `BindingWeights::apply` and
`BinaryWeights::evaluate` in `proof/reductions/binary_sumcheck.rs`. This file proves that the
three give the sums that they are for, with the product of the field.

## The sums

The sums are over `boundList`, the bound bits in the order of their weights
(`PQZcash/Hinoki/Soundness/BinaryGates/Gates.lean`). The weight of a bound bit is the entry of
the weights at the bit's index in that list, and zero past the end of the weights.

* `dot_eq_sum`: `dot` is the sum of the products of the entries of two tables, place by place.
* `length_boundList`: the bound bits are as many as `Circuit.boundBits` counts.
* `boundConstant_eq`: `Circuit.boundConstant` is the sum of the weights, each times the bit of
  the constant that its bit is bound to (`BoundBit.constant`).
* `dot_boundSums`: `dot` of `Circuit.boundSums` and the weights of the columns at a point is the
  sum of the weights, each times the weight of two places at the point (`place`): the place of
  its bit, and the place of the cell's bit that its bit is bound to (`BoundBit.cell`).

## The loops as folds

The two loops go over the bindings and, in a binding, over the offsets of its bits, with an index
that counts the bound bits so far. Such a loop is a fold over `boundList`
(`run_forIn_boundList`). A fold that adds a term for each bound bit, at the bit's index, adds
`sumFrom` of the terms.

## What is not proved

The statements are for the product of the field. The verifier computes with `F128.mulFast`, which
is that product (`F128.mulFast_eq_mul`). Nothing is proved here of the weights that the gates
give the bits (`Circuit.linear`), whose value `Weights.value` adds to that of the bound bits.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields
open Finset

/-! ## The sum of products -/

/-- `dot` is the sum of the products of the entries of two tables, place by place. The entries
of the second that are zero, which `dot` skips, add nothing. -/
theorem dot_eq_sum (left right : Array F128) :
    dot (· * ·) left right
      = ∑ k ∈ range (min left.size right.size), left.getD k 0 * right.getD k 0 := by
  -- The same for two lists, from any sum on.
  have hfold : ∀ (as bs : List F128) (init : F128),
      (as.zip bs).foldl (fun sum (a, b) => if b = 0 then sum else sum + a * b) init
        = init + ∑ k ∈ range (min as.length bs.length), as.getD k 0 * bs.getD k 0 := by
    intro as
    induction as with
    | nil => intro bs init; simp
    | cons a as ih =>
      intro bs init
      cases bs with
      | nil => simp
      | cons b bs =>
        rw [List.zip_cons_cons, List.foldl_cons, ih]
        simp only [List.length_cons, Nat.add_min_add_right, sum_range_succ', List.getD_cons_succ,
          List.getD_cons_zero]
        split
        · rename_i hb
          rw [hb]
          ring
        · ring
  unfold dot
  rw [← Array.foldl_toList, Array.toList_zip, hfold, zero_add]
  simp only [Array.length_toList, List.getD_eq_getElem?_getD, Array.getElem?_toList,
    Array.getD_eq_getD_getElem?]

/-- The sum of products of a table of zeros is zero. -/
private theorem dot_replicate_zero (size : ℕ) (columns : Array F128) :
    dot (· * ·) (Array.replicate size 0) columns = 0 := by
  rw [dot_eq_sum]
  refine sum_eq_zero fun k _ => ?_
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-- Adding `v` to entry `k` of the first table adds `v` times entry `k` of the second, for tables
of one size. Past their end nothing is added, and the entry of the second counts as zero. -/
private theorem dot_modify {sums columns : Array F128} (hsize : sums.size = columns.size) (k : ℕ)
    (v : F128) :
    dot (· * ·) (sums.modify k (· + v)) columns
      = dot (· * ·) sums columns + v * columns.getD k 0 := by
  rw [dot_eq_sum, dot_eq_sum, Array.size_modify, hsize, Nat.min_self]
  -- The product at `j` has `v` times the entry of the second more if `j` is `k`.
  have hentry : ∀ j ∈ range columns.size,
      (sums.modify k (· + v)).getD j 0 * columns.getD j 0
        = sums.getD j 0 * columns.getD j 0 + if k = j then v * columns.getD k 0 else 0 := by
    intro j hj
    have hlt : j < sums.size := by
      rw [hsize]
      exact mem_range.mp hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hlt]
    split
    · rename_i hk
      subst hk
      simp only [Option.map_some, Option.getD_some]
      ring
    · rw [add_zero]
  rw [sum_congr rfl hentry, sum_add_distrib, sum_ite_eq]
  split
  · rfl
  · rename_i hk
    have hzero : columns.getD k 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (not_lt.mp (mt mem_range.mpr hk))]
      rfl
    rw [hzero, mul_zero]

/-- A weight more for the witness bit at `address`, as `Circuit.boundSums` adds it: the weight
times the weight of the bit's row, to the sum of the bit's column. With the weights of the
columns, that is the weight times the weight of the bit's place. -/
private theorem dot_modify_place {sums columns : Array F128} (hsize : sums.size = columns.size)
    (rows : Array F128) (weight : F128) (address : ℕ) :
    dot (· * ·)
        (sums.modify (address / rows.size) (· + weight * rows.getD (address % rows.size) 0))
        columns
      = dot (· * ·) sums columns + weight * place rows columns address := by
  rw [dot_modify hsize, place, mul_assoc]

/-! ## The bound bits, and the loops over them -/

/-- The bound bits are as many as the circuit counts. -/
theorem length_boundList (c : Circuit) : (boundList c).length = c.boundBits := by
  rw [boundList, Circuit.boundBits, List.length_flatMap, ← Array.foldl_toList, List.sum_eq_foldl,
    List.foldl_map]
  simp only [List.length_map, List.length_range]

/-- **A loop over the bound bits is a fold over `boundList`.** The loop goes over the bindings
and, in a binding, over the offsets of its bits. If each turn takes the state to `step` of the
state and the bound bit at that offset of the binding, then the loop leaves what the fold of
`step` leaves. -/
private theorem run_forIn_boundList {σ : Type} (c : Circuit) (step : σ → BoundBit → σ)
    {body : Binding → ℕ → σ → Id (ForInStep σ)}
    (hbody : ∀ binding offset state, body binding offset state
      = pure (ForInStep.yield
        (step state { slot := binding.start + offset, bits := binding.bits, offset := offset })))
    (init : σ) :
    (forIn (m := Id) c.bindings init fun binding state => do
        let state ← forIn [:binding.width] state (body binding)
        pure (ForInStep.yield state)).run
      = (boundList c).foldl step init := by
  -- The offsets that the inner loop takes are the numbers below the width, in their order.
  have hrange : ∀ width : ℕ,
      List.range' [:width].start [:width].size [:width].step = List.range width := by
    intro width
    simp [Std.Legacy.Range.size, List.range_eq_range']
  -- So the inner loop is a fold over the offsets of the binding.
  have hinner : ∀ (binding : Binding) (state : σ),
      forIn [:binding.width] state (body binding)
        = (pure ((List.range binding.width).foldl
            (fun state offset =>
              step state { slot := binding.start + offset, bits := binding.bits, offset := offset })
            state) : Id σ) := by
    intro binding state
    have hturn : body binding = fun offset state =>
        pure (ForInStep.yield
          (step state
            { slot := binding.start + offset, bits := binding.bits, offset := offset })) :=
      funext fun offset => funext fun state => hbody binding offset state
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hturn, List.forIn_pure_yield_eq_foldl, hrange]
  simp only [hinner, pure_bind]
  -- The outer loop is a fold over the bindings, and the two folds are one over the bound bits.
  rw [← Array.forIn_toList, List.forIn_pure_yield_eq_foldl, Id.run_pure, boundList,
    List.foldl_flatMap]
  simp only [List.foldl_map]

/-- A fold that adds `term index entry` for each entry of a list, with an index that counts the
entries, adds `sumFrom term`. -/
private theorem foldl_sumFrom {α : Type} (term : ℕ → α → F128) (entries : List α) (sum : F128)
    (index : ℕ) :
    (entries.foldl (fun (state : F128 × ℕ) entry => (state.1 + term state.2 entry, state.2 + 1))
        (sum, index)).1
      = sum + sumFrom term entries index := by
  induction entries generalizing sum index with
  | nil => simp [sumFrom]
  | cons entry rest ih => rw [List.foldl_cons, ih, sumFrom, add_assoc]

/-! ## The constant of the bindings -/

/-- **The constant of the bindings**: the sum, over the bound bits, of the bit's weight times the
bit of the constant that it is bound to. -/
theorem boundConstant_eq (c : Circuit) (weights : Array F128) :
    c.boundConstant weights
      = sumFrom (fun index bound => weights.getD index 0 * bound.constant) (boundList c) 0 := by
  unfold Circuit.boundConstant
  simp only [Id.run_bind, Id.run_pure]
  -- A turn of the loop adds the weight times the bit of the constant, and counts the bit.
  rw [run_forIn_boundList c fun (state : F128 × ℕ) bound =>
    (state.1 + weights.getD state.2 0 * bound.constant, state.2 + 1)]
  · rw [foldl_sumFrom fun index (bound : BoundBit) => weights.getD index 0 * bound.constant,
      zero_add]
  · rintro ⟨start, width, ⟨cell, cellWidth⟩ | value⟩ offset state
    · simp [BoundBit.constant]
    · by_cases hbit : value.testBit offset <;> simp [BoundBit.constant, hbit]

/-! ## The sums by column -/

/-- **The sums by column after a turn of the loop of `Circuit.boundSums`**, at the bound bit
`bound`, whose index is `index`. The bit's weight times the weight of a row is added to the sum
of a column: for the bit of the circuit and, if the bit is bound to a cell that is wide enough,
for the cell's bit. -/
private def addBound (c : Circuit) (weights rows : Array F128) (index : ℕ) (sums : Array F128)
    (bound : BoundBit) : Array F128 :=
  let weight := weights.getD index 0
  let bit := c.address bound.slot
  let sums := sums.modify (bit / rows.size) (· + weight * rows.getD (bit % rows.size) 0)
  match bound.bits with
  | .cell cell width =>
    if bound.offset < width then
      sums.modify ((cell + bound.offset) / rows.size)
        (· + weight * rows.getD ((cell + bound.offset) % rows.size) 0)
    else sums
  | .constant _ => sums

/-- A turn of the loop keeps the number of the sums. -/
private theorem size_addBound (c : Circuit) (weights rows : Array F128) (index : ℕ)
    (sums : Array F128) (bound : BoundBit) :
    (addBound c weights rows index sums bound).size = sums.size := by
  unfold addBound
  split
  · split <;> simp only [Array.size_modify]
  · simp only [Array.size_modify]

/-- What a turn of the loop adds to the sum of products with the weights of the columns: the
weight of the bound bit times the weight of the bit's place plus that of the place of the
cell's bit that it is bound to. -/
private theorem dot_addBound (c : Circuit) (weights rows : Array F128) (index : ℕ)
    {sums columns : Array F128} (hsize : sums.size = columns.size) (bound : BoundBit) :
    dot (· * ·) (addBound c weights rows index sums bound) columns
      = dot (· * ·) sums columns
        + weights.getD index 0
          * (place rows columns (c.address bound.slot) + bound.cell (place rows columns)) := by
  rcases bound with ⟨slot, ⟨cell, width⟩ | value, offset⟩
  · simp only [addBound, BoundBit.cell]
    split
    · rw [dot_modify_place (by rw [Array.size_modify, hsize]), dot_modify_place hsize, mul_add,
        add_assoc]
    · rw [dot_modify_place hsize, add_zero]
  · simp only [addBound, BoundBit.cell]
    rw [dot_modify_place hsize, add_zero]

/-- What the turns of the loop at some bound bits add to the sum of products with the weights of
the columns, for the index `index` of the first of the bits: `sumFrom` of what each adds. -/
private theorem dot_foldl_addBound (c : Circuit) (weights rows columns : Array F128)
    (bounds : List BoundBit) (sums : Array F128) (index : ℕ)
    (hsize : sums.size = columns.size) :
    dot (· * ·)
        (bounds.foldl (fun (state : Array F128 × ℕ) bound =>
          (addBound c weights rows state.2 state.1 bound, state.2 + 1)) (sums, index)).1 columns
      = dot (· * ·) sums columns
        + sumFrom
          (fun index bound => weights.getD index 0
            * (place rows columns (c.address bound.slot) + bound.cell (place rows columns)))
          bounds index := by
  induction bounds generalizing sums index with
  | nil => simp [sumFrom]
  | cons bound rest ih =>
    rw [List.foldl_cons, ih _ _ ((size_addBound ..).trans hsize), dot_addBound _ _ _ _ hsize,
      sumFrom, add_assoc]

/-- The loop of `Circuit.boundSums` is the fold of its turns over the bound bits, from sums that
are zero. -/
private theorem boundSums_eq_foldl (c : Circuit) (weights rows : Array F128) (columns : ℕ) :
    c.boundSums (· * ·) weights rows columns
      = ((boundList c).foldl (fun (state : Array F128 × ℕ) bound =>
          (addBound c weights rows state.2 state.1 bound, state.2 + 1))
        (Array.replicate columns 0, 0)).1 := by
  unfold Circuit.boundSums
  simp only [Id.run_bind, Id.run_pure]
  rw [run_forIn_boundList c fun (state : Array F128 × ℕ) bound =>
    (addBound c weights rows state.2 state.1 bound, state.2 + 1)]
  -- A turn of the loop is `addBound`, whatever the bit is bound to.
  rintro ⟨start, width, ⟨cell, cellWidth⟩ | value⟩ offset state
  · simp only [addBound]
    split <;> rfl
  · rfl

/-- **The value of the weights of the bound bits at a point**: the sum, over the bound bits, of
the bit's weight times the weight of the bit's place plus that of the place of the cell's bit
that it is bound to. -/
theorem dot_boundSums (c : Circuit) (weights rows columns : Array F128) :
    dot (· * ·) (c.boundSums (· * ·) weights rows columns.size) columns
      = sumFrom
          (fun index bound => weights.getD index 0
            * (place rows columns (c.address bound.slot) + bound.cell (place rows columns)))
          (boundList c) 0 := by
  rw [boundSums_eq_foldl, dot_foldl_addBound _ _ _ _ _ _ _ Array.size_replicate,
    dot_replicate_zero, zero_add]

end PQZcash.Hinoki.RingSwitch.Gates

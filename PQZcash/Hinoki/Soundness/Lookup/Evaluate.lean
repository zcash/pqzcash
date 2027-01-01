module

public import PQZcash.Hinoki.Soundness.Lookup.Projection

@[expose] public section

/-!
# The split lookup: halo2's evaluation of a selection

halo2 says what a point selection adds to the equations of the relation in one function, a test
helper: `SplitSelection::evaluate` (`halo2_proofs/src/plonk/hinoki/circuit/relation/
split_lookup.rs`), which the relation's own evaluation calls for each selection
(`circuit/relation/mod.rs`). The soundness lemmas read a selection by `added`
(`Hinoki/Soundness/Lookup/Projection.lean`), a sum over the queries of what each selects. This
file transcribes halo2's function, loop for loop, and proves that it adds `added` to each
equation (`getD_evaluate`).

The transcription differs from the Rust in three ways, none of which changes a value that the
Rust computes. The witness is a function, where the Rust indexes a slice and panics past its end.
An equation past the end of the array is left alone, where the Rust panics. And the loop over the
coefficients runs over the 64 pairs of masks, where the Rust runs over the boxed slice: halo2's
compiler builds it with `1 << SELECTION_LOG` = 64 entries (`split_lookup`), and `Relation.parse`
reads 2048 coefficients, 32 for each.

## What is proved

* `indicator_eq`: halo2's indicator of a mask of three bits is `indicators 3` of the group.
* `high_eq`: halo2's pairing of the monomial coefficients with the high slots is the sum of the
  coefficients times the indicators of the high group.
* `getD_evaluate`: `evaluate` adds `added` to each equation of the array.
-/

namespace PQZcash.Hinoki.Pallas.Lookup

open CompElliptic.Fields.Pasta Finset

/-- The Pallas base field, which the slots' values are in. -/
local notation "Fp" => PallasBaseField

/-- The number of ones among the 64 bits of a number (`count_ones` of a `usize`). -/
def countOnes (n : ℕ) : ℕ := (List.range 64).countP fun bit => n.testBit bit

/-- **halo2's indicator of a mask** of three bits, from the slots of a group: the sum over the
subsets that contain the mask of the slot's value, with the sign of the number of bits that the
subset adds to the mask. The Rust closure in `SplitSelection::evaluate`:

```
let indicator = |mask: usize, slots: &[Option<Var>; SIDE_SUBSETS]| {
    slots
        .iter()
        .enumerate()
        .filter(|&(superset, _)| mask & superset == mask)
        .map(|(superset, &slot)| {
            let value = value(slot);
            if (superset ^ mask).count_ones() % 2 == 0 {
                value
            } else {
                -value
            }
        })
        .sum::<Fp>()
};
```

The Rust array has `SIDE_SUBSETS` = 8 slots; the list is read at its first 8. -/
def indicator (witness : ℕ → Fp) (mask : ℕ) (slots : List (Option ℕ)) : Fp :=
  (((List.range 8).filter fun superset => mask &&& superset == mask).map fun superset =>
    if countOnes (superset ^^^ mask) % 2 = 0 then value witness (slots.getD superset none)
    else -value witness (slots.getD superset none)).sum

/-- halo2's indicator of a mask of three bits is the indicator of the group (`indicators 3`). -/
theorem indicator_eq (witness : ℕ → Fp) {mask : ℕ} (hmask : mask < 8)
    (slots : List (Option ℕ)) :
    indicator witness mask slots = indicators 3 (group witness slots) mask := by
  interval_cases mask <;>
    simp (config := { decide := true }) [indicator, indicators, differ, group, countOnes,
      List.range_succ] <;> ring

/-- The 16 coefficients of a pair of masks and a coordinate, as an array over the high masks
(`coefficients[index][coordinate]` in the Rust). -/
def highCoefficients (selection : Relation.Selection) (pair coordinate : ℕ) : Array Fp :=
  ((List.range 16).map fun upper => coefficient selection pair coordinate upper).toArray

/-- **halo2's high factor** of a query, for a pair of masks and a coordinate: the monomial
coefficients of the pair's 16 coefficients, paired with the values of the high slots. The Rust
lines in `SplitSelection::evaluate`:

```
let mut coefficients = coefficients.map(|coefficient| [coefficient]);
monomial_coefficients(&mut coefficients, HIGH_BITS);
let high: Fp = coefficients
    .iter()
    .zip(row.high)
    .map(|(&[coefficient], slot)| coefficient * value(slot))
    .sum();
```

The Rust array has `HIGH_SUBSETS` = 16 slots; the list is read at its first 16. -/
def high (selection : Relation.Selection) (witness : ℕ → Fp) (row : Relation.SelectionRow)
    (pair coordinate : ℕ) : Fp :=
  let coefficients := monomialCoefficients (highCoefficients selection pair coordinate) 4
  ((List.range 16).map fun upper =>
    coefficients.getD upper 0 * value witness (row.high.getD upper none)).sum

/-- halo2's high factor is the sum over the high masks of the coefficient times the indicator of
the high group (`indicators 4`). -/
theorem high_eq (selection : Relation.Selection) (witness : ℕ → Fp)
    (row : Relation.SelectionRow) (pair coordinate : ℕ) :
    high selection witness row pair coordinate
      = ∑ upper ∈ range 16,
          coefficient selection pair coordinate upper * indicators 4 (group witness row.high) upper
    := by
  have hsize : (highCoefficients selection pair coordinate).size = 2 ^ 4 := by
    simp [highCoefficients]
  have hduality := sum_monomialCoefficients _ hsize 4 le_rfl (group witness row.high)
  rw [high, List.range_eq_range', sum_map_range']
  refine (hduality.trans (sum_congr rfl fun upper hupper => ?_))
  have hupper : upper < 16 := mem_range.mp hupper
  simp [highCoefficients, hupper]

/-- **halo2's evaluation of a point selection** (`SplitSelection::evaluate`): for each query, each
pair of a low and a middle mask, and each coordinate, add the product of the low and the middle
indicators and the high factor to the coordinate's equation. The Rust loop:

```
for row in &self.rows {
    for (index, coordinates) in self.coefficients.iter().enumerate() {
        let low_middle = indicator(index & (SIDE_SUBSETS - 1), &row.low)
            * indicator(index >> SIDE_BITS, &row.middle);
        for (coordinate, coefficients) in coordinates.iter().enumerate() {
            -- `high`, as above
            equations[row.equation + coordinate] += low_middle * high;
        }
    }
}
```

The boxed slice of coefficients has 64 entries, of two coordinates each. -/
def evaluate (selection : Relation.Selection) (equations : Array Fp) (witness : ℕ → Fp) :
    Array Fp :=
  selection.rows.foldl (fun equations row =>
    (List.range 64).foldl (fun equations index =>
      let lowMiddle := indicator witness (index &&& (8 - 1)) row.low
        * indicator witness (index >>> 3) row.middle
      (List.range 2).foldl (fun equations coordinate =>
        equations.modify (row.equation + coordinate)
          (· + lowMiddle * high selection witness row index coordinate))
        equations)
      equations)
    equations

/-- An addition to one entry adds to that entry alone, if it is in the array. -/
theorem getD_modify_add (words : Array Fp) (i : ℕ) (x : Fp) (e : ℕ) :
    (words.modify i (· + x)).getD e 0
      = words.getD e 0 + if e < words.size then (if i = e then x else 0) else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases he : e < words.size
  · by_cases hi : i = e
    · subst hi; simp [he]
    · simp [he, hi]
  · simp [he]

/-- A run of steps that keep the size of an array, each of which adds to the entries in the
array, adds the sum of what each adds. -/
theorem getD_foldl_add {α : Type} (l : List α) (body : Array Fp → α → Array Fp)
    (add : α → ℕ → Fp) (hsize : ∀ words a, (body words a).size = words.size)
    (hadd : ∀ words a e, (body words a).getD e 0
      = words.getD e 0 + if e < words.size then add a e else 0) :
    ∀ (words : Array Fp) (e : ℕ),
      (l.foldl body words).size = words.size
        ∧ (l.foldl body words).getD e 0
          = words.getD e 0 + if e < words.size then (l.map (add · e)).sum else 0 := by
  induction l with
  | nil => intro words e; simp
  | cons a l ih =>
    intro words e
    obtain ⟨h1, h2⟩ := ih (body words a) e
    rw [hsize] at h1 h2
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, hadd, List.map_cons, List.sum_cons]
    split_ifs <;> ring

/-- The sum over the 64 pairs of masks of the product of halo2's low and middle indicators and
its high factor is what the query selects of the coordinate (`selected`). -/
theorem sum_lowMiddle_high (selection : Relation.Selection) (witness : ℕ → Fp)
    (row : Relation.SelectionRow) (coordinate : ℕ) :
    ((List.range 64).map fun index =>
        indicator witness (index &&& (8 - 1)) row.low * indicator witness (index >>> 3) row.middle
          * high selection witness row index coordinate).sum
      = selected selection witness row coordinate := by
  rw [List.range_eq_range', sum_map_range', selected]
  refine sum_congr rfl fun index hindex => ?_
  have hindex : index < 64 := mem_range.mp hindex
  have hand : index &&& (8 - 1) = index % 8 := Nat.and_two_pow_sub_one_eq_mod index 3
  have hshift : index >>> 3 = index / 8 := Nat.shiftRight_eq_div_pow index 3
  rw [hand, hshift, indicator_eq _ (Nat.mod_lt _ (by norm_num)),
    indicator_eq _ (by omega), high_eq]

/-- **halo2's evaluation adds `added`.** `evaluate` adds to each equation of the array what the
selection adds to it in the model (`added`), where the equation is in the array. -/
theorem getD_evaluate (selection : Relation.Selection) (equations : Array Fp) (witness : ℕ → Fp)
    (e : ℕ) :
    (evaluate selection equations witness).getD e 0
      = equations.getD e 0 + if e < equations.size then added selection witness e else 0 := by
  -- The innermost loop, over the two coordinates.
  have hcoordinates := fun (row : Relation.SelectionRow) (lowMiddle : ℕ → Fp) (index : ℕ) =>
    getD_foldl_add (List.range 2)
      (fun equations coordinate => equations.modify (row.equation + coordinate)
        (· + lowMiddle index * high selection witness row index coordinate))
      (fun coordinate e => if row.equation + coordinate = e
        then lowMiddle index * high selection witness row index coordinate else 0)
      (fun _ _ => Array.size_modify ..) (fun _ _ _ => getD_modify_add ..)
  -- The loop over the pairs of masks.
  have hpairs := fun (row : Relation.SelectionRow) =>
    getD_foldl_add (List.range 64)
      (fun equations index => (List.range 2).foldl (fun equations coordinate =>
        equations.modify (row.equation + coordinate)
          (· + (indicator witness (index &&& (8 - 1)) row.low
            * indicator witness (index >>> 3) row.middle)
            * high selection witness row index coordinate)) equations)
      (fun index e => ((List.range 2).map fun coordinate => if row.equation + coordinate = e
        then indicator witness (index &&& (8 - 1)) row.low
          * indicator witness (index >>> 3) row.middle
          * high selection witness row index coordinate else 0).sum)
      (fun words index => (hcoordinates row (fun index => indicator witness (index &&& (8 - 1))
        row.low * indicator witness (index >>> 3) row.middle) index words 0).1)
      (fun words index e => (hcoordinates row (fun index => indicator witness (index &&& (8 - 1))
        row.low * indicator witness (index >>> 3) row.middle) index words e).2)
  -- The loop over the queries.
  have hrows := getD_foldl_add selection.rows
    (fun equations row => (List.range 64).foldl (fun equations index =>
      (List.range 2).foldl (fun equations coordinate =>
        equations.modify (row.equation + coordinate)
          (· + (indicator witness (index &&& (8 - 1)) row.low
            * indicator witness (index >>> 3) row.middle)
            * high selection witness row index coordinate)) equations) equations)
    (fun row e => ((List.range 64).map fun index =>
      ((List.range 2).map fun coordinate => if row.equation + coordinate = e
        then indicator witness (index &&& (8 - 1)) row.low
          * indicator witness (index >>> 3) row.middle
          * high selection witness row index coordinate else 0).sum).sum)
    (fun words row => (hpairs row words 0).1) (fun words row e => (hpairs row words e).2)
    equations e
  rw [evaluate, hrows.2, added]
  refine congrArg (equations.getD e 0 + ·) (if_congr Iff.rfl ?_ rfl)
  refine congrArg List.sum (List.map_congr_left fun row _ => ?_)
  have htwo : List.range 2 = [0, 1] := rfl
  simp only [htwo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.sum_map_add]
  have hsplit : ∀ (p : Prop) [Decidable p] (coordinate : ℕ),
      ((List.range 64).map fun index => if p then
        indicator witness (index &&& (8 - 1)) row.low * indicator witness (index >>> 3) row.middle
          * high selection witness row index coordinate else 0).sum
        = if p then selected selection witness row coordinate else 0 := by
    intro p _ coordinate
    split_ifs
    · exact sum_lowMiddle_high selection witness row coordinate
    · simp
  exact congrArg₂ (· + ·) (hsplit _ 0) (hsplit _ 1)

end PQZcash.Hinoki.Pallas.Lookup

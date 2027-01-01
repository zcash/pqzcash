module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.Soundness.BinaryGates.Gates
public import PQZcash.Polynomial.SchwartzZippel

@[expose] public section

/-!
# The equality weights that batch the gates

The sixth stage of Hinoki's verifier batches the gates of the binary circuit with the entries of
an equality table (`Bitz.eqTable`), which it holds in two halves (`Halves.of`, `projectionOf`).
`PQZcash/Hinoki/Soundness/BinaryGates/Gates.lean` defines the weight of an index at a point by
recursion on the point (`eqAt`). This file proves that the tables hold these weights, and two
facts about a sum with them.

* **The tables hold the weights.** Entry `k` of the equality table of a point is `eqAt point k`
  (`getD_eqTable`), and past the end of the table the weight is zero (`eqAt_of_le`). The two
  halves of the table give the index `k` the same weight (`weight_of`). So the gates have the
  weights of the point that batches them (`weight_gate_projectionOf`). The products have the
  weights of the point that the rounds of the sumcheck end at, times the challenge that joins
  the children (`weight_product_projectionOf`).
* **A sum with the weights is a fold.** Take the first `2 ^ n` entries of a table, each times
  the weight of its index at a point of `n` coordinates. Their sum is entry 0 of the table with
  its `n` lowest variables fixed to the coordinates (`sum_eqAt_mul`).
* **Schwartz–Zippel.** If those entries are not all zero, the sum is zero at no more than
  `n * |F| ^ (n - 1)` of the `|F| ^ n` points, where `|F|` is the size of the field
  (`card_eqAt_vanish_le`). The sum is the value at the point of the multilinear extension of
  the entries (`eval_extension_ofFn`), and `PQZcash/Polynomial/SchwartzZippel.lean` bounds the
  zeros of such a polynomial.

## The two recursions

`Bitz.eqTable` and `eqAt` both give coordinate `i` of the point to bit `i` of the index, and go
through the point from opposite ends. A step of `Bitz.eqTable` doubles the table for the next
coordinate, which is for the highest bit so far (`eqTable_concat`). `eqAt` takes the first
coordinate, for the lowest bit, and goes on with half the index. `eqAt_append` joins the two:
the weight at a point in two parts is the weight of the low bits of the index at the first part
times the weight of its high bits at the second. That gives the rule for one more coordinate at
the end (`eqAt_concat`), and it is why the two halves of a table give the weights.

## What is not here

Nothing here is about the gates, or about the passes of the verifier over them: that the sum
which a pass is for is a sum with these weights is not proved in this file. The bound counts the
points for entries that are fixed. It says nothing of entries that are chosen with the point in
view.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields
open Finset

/-! ## The weight of an index -/

/-- An index that has a bit past the coordinates of the point has the weight zero. -/
theorem eqAt_of_le {point : List F128} {k : ℕ} (h : 2 ^ point.length ≤ k) : eqAt point k = 0 := by
  induction point generalizing k with
  | nil =>
    have hk : k ≠ 0 := by
      rw [List.length_nil, pow_zero] at h
      omega
    rw [eqAt, ite_eq_right hk]
  | cons x point ih =>
    rw [List.length_cons, pow_succ] at h
    rw [eqAt, ih (by omega), mul_zero]

/-- The weight of an even index: the first coordinate `x` gives `1 + x`, and the others give the
weight of half the index. -/
theorem eqAt_cons_even (x : F128) (point : List F128) (j : ℕ) :
    eqAt (x :: point) (2 * j) = (1 + x) * eqAt point j := by
  rw [eqAt, Nat.mul_mod_right, ite_eq_right (by decide), Nat.mul_div_cancel_left j (by decide)]

/-- The weight of an odd index: the first coordinate `x` gives `x`, and the others give the
weight of half the index. -/
theorem eqAt_cons_odd (x : F128) (point : List F128) (j : ℕ) :
    eqAt (x :: point) (2 * j + 1) = x * eqAt point j := by
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [eqAt, hmod, hdiv, ite_eq_left rfl]

/-- At a point of one coordinate `c`, the index 0 has the weight `1 + c`. -/
theorem eqAt_singleton_zero (c : F128) : eqAt [c] 0 = 1 + c := by simp [eqAt]

/-- At a point of one coordinate `c`, the index 1 has the weight `c`. -/
theorem eqAt_singleton_one (c : F128) : eqAt [c] 1 = c := by simp [eqAt]

/-- The weight of an index at a point in two parts: the weight of its low bits at the first part
times the weight of its high bits at the second. -/
theorem eqAt_append (xs ys : List F128) (k : ℕ) :
    eqAt (xs ++ ys) k = eqAt xs (k % 2 ^ xs.length) * eqAt ys (k / 2 ^ xs.length) := by
  induction xs generalizing k with
  | nil => simp [eqAt, Nat.mod_one]
  | cons x xs ih =>
    -- The index and its low bits have the same lowest bit. Half the index has half the low
    -- bits, and the same high bits.
    have hbit : k % 2 ^ (xs.length + 1) % 2 = k % 2 :=
      Nat.mod_mod_of_dvd k (dvd_pow_self 2 (Nat.succ_ne_zero _))
    have hlow : k % 2 ^ (xs.length + 1) / 2 = k / 2 % 2 ^ xs.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hhigh : k / 2 ^ (xs.length + 1) = k / 2 / 2 ^ xs.length := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [List.cons_append, eqAt, ih, List.length_cons, eqAt, hbit, hlow, hhigh, mul_assoc]

/-- The weight of an index at a point with one more coordinate `c`, the last, which is for the
highest bit. An index below `2 ^ point.length` has its weight at the point, times `1 + c`. An
index from there on has the weight of the index less `2 ^ point.length`, times `c`. -/
theorem eqAt_concat (point : List F128) (c : F128) (k : ℕ) :
    eqAt (point ++ [c]) k
      = if k < 2 ^ point.length then eqAt point k * (1 + c)
        else eqAt point (k - 2 ^ point.length) * c := by
  by_cases hlow : k < 2 ^ point.length
  · -- The bit of `c` is not set.
    rw [ite_eq_left hlow, eqAt_append, Nat.mod_eq_of_lt hlow, Nat.div_eq_of_lt hlow,
      eqAt_singleton_zero]
  · rw [ite_eq_right hlow]
    rw [not_lt] at hlow
    by_cases hhigh : k < 2 ^ (point.length + 1)
    · -- The bit of `c` is set, and no bit past it.
      rw [pow_succ] at hhigh
      have hmod : k % 2 ^ point.length = k - 2 ^ point.length := by
        rw [Nat.mod_eq_sub_mod hlow, Nat.mod_eq_of_lt (by omega)]
      have hdiv : k / 2 ^ point.length = 1 := by
        rw [Nat.div_eq_iff (Nat.two_pow_pos _)]
        omega
      rw [eqAt_append, hmod, hdiv, eqAt_singleton_one]
    · -- A bit past that of `c` is set, and both sides are zero.
      rw [not_lt] at hhigh
      have hpast : 2 ^ (point ++ [c]).length ≤ k := by
        rw [List.length_append, List.length_singleton]
        exact hhigh
      rw [pow_succ] at hhigh
      rw [eqAt_of_le hpast, eqAt_of_le (by omega), zero_mul]

/-! ## The equality tables -/

/-- Entry `k` of a table with every entry times `c` is entry `k` of the table, times `c`. Past
the end both are zero. -/
private theorem getD_map_mul (table : Array F128) (c : F128) (k : ℕ) :
    (table.map (· * c)).getD k 0 = table.getD k 0 * c := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases table[k]? <;> simp

/-- A table after the step that `Bitz.eqTable` takes for a coordinate `c`. An index below the
size of the table has its entry times `1 + c`. An index from the size on has the entry of the
index less the size, times `c`, which is zero past the end. -/
private theorem getD_zipWith_append (table : Array F128) (c : F128) (k : ℕ) :
    (Array.zipWith (· + ·) table (table.map (· * c)) ++ table.map (· * c)).getD k 0
      = if k < table.size then table.getD k 0 * (1 + c)
        else table.getD (k - table.size) 0 * c := by
  have hsize : (Array.zipWith (· + ·) table (table.map (· * c))).size = table.size := by
    rw [Array.size_zipWith, Array.size_map, Nat.min_self]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append, hsize]
  -- The two cases are taken by name: `Array.getD` unfolds to a conditional of its own.
  by_cases hlt : k < table.size
  · rw [ite_eq_left hlt, ite_eq_left hlt, Array.getElem?_zipWith, Array.getElem?_map,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    simp only [Option.map_some, Option.getD_some]
    ring
  · rw [ite_eq_right hlt, ite_eq_right hlt, ← Array.getD_eq_getD_getElem?, getD_map_mul]

/-- The equality table of a point with one more coordinate `c`, the last: the entries of the
table of the point, each plus its product with `c`, and then those products. -/
theorem eqTable_concat (point : List F128) (c : F128) :
    Bitz.eqTable (· * ·) (point ++ [c])
      = Array.zipWith (· + ·) (Bitz.eqTable (· * ·) point)
          ((Bitz.eqTable (· * ·) point).map (· * c))
        ++ (Bitz.eqTable (· * ·) point).map (· * c) := by
  simp only [Bitz.eqTable, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **An equality table holds the weights of the indices.** -/
theorem getD_eqTable (point : List F128) (k : ℕ) :
    (Bitz.eqTable (· * ·) point).getD k 0 = eqAt point k := by
  -- The table takes a coordinate at its end, so the induction is from the end of the point.
  induction point using List.reverseRecOn generalizing k with
  | nil =>
    rw [eqAt]
    cases k <;> simp [Bitz.eqTable]
  | append_singleton point c ih =>
    rw [eqTable_concat, getD_zipWith_append, eqAt_concat, size_eqTable, ih, ih]

/-- **The two halves of an equality table are the table.** -/
theorem weight_of (point : List F128) (k : ℕ) :
    weight (Halves.of (· * ·) point) k = eqAt point k := by
  simp only [weight, Halves.of, size_eqTable, getD_eqTable]
  rw [← eqAt_append, List.take_append_drop]

/-- The weights that batch the gates are those of the indices at the point that batches them. -/
theorem weight_gate_projectionOf (m : BinaryMessages) (k : ℕ) :
    weight (projectionOf (· * ·) m).gate k = eqAt m.point k :=
  weight_of m.point k

/-- The weights of the products are those of the indices at the point that the rounds end at,
times the challenge that joins the children. -/
theorem weight_product_projectionOf (m : BinaryMessages) (k : ℕ) :
    weight (projectionOf (· * ·) m).product k
      = eqAt (m.layer.rounds.map (·.challenge)) k * m.layer.join := by
  -- The high half has every entry times the challenge, and the low half is as it was.
  rw [← weight_of]
  simp only [weight, projectionOf]
  rw [getD_map_mul, mul_assoc]

/-! ## A sum with the weights -/

/-- A sum over the indices below `2 * m`, by the pairs `2 * j` and `2 * j + 1`. -/
private theorem sum_range_two_mul (g : ℕ → F128) (m : ℕ) :
    ∑ k ∈ range (2 * m), g k = ∑ j ∈ range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- **A sum with the weights of a point is the table folded at the point.** -/
theorem sum_eqAt_mul (point : List F128) (f : ℕ → F128) :
    ∑ k ∈ range (2 ^ point.length), eqAt point k * f k = foldAll point f 0 := by
  induction point generalizing f with
  | nil => simp [eqAt, foldAll]
  | cons x point ih =>
    -- The terms of the indices `2 * j` and `2 * j + 1` are the term of `j` for the folded table.
    rw [List.length_cons, pow_succ', sum_range_two_mul, foldAll, List.foldl_cons, ← foldAll, ← ih]
    refine sum_congr rfl fun j _ => ?_
    rw [eqAt_cons_even, eqAt_cons_odd, fold]
    ring

/-! ## Schwartz–Zippel -/

/-- The weight of an index below `2 ^ n` at a point of `n` coordinates is a product over the
coordinates: of `r j` if bit `j` of the index is set, and of `1 - r j`, which is `1 + r j` in
characteristic two, if not. -/
theorem eqAt_ofFn {n : ℕ} (r : Fin n → F128) {i : ℕ} (hi : i < 2 ^ n) :
    eqAt (List.ofFn r) i = ∏ j : Fin n, if i.testBit j then r j else 1 - r j := by
  -- The index is a natural number with a bound, so that the induction may take half of it.
  induction n generalizing i with
  | zero =>
    have hzero : i = 0 := by simpa using hi
    simp [eqAt, hzero]
  | succ n ih =>
    have hhalf : i / 2 < 2 ^ n := by
      rw [pow_succ] at hi
      omega
    rw [Fin.prod_univ_succ, List.ofFn_succ, eqAt, ih (fun j => r j.succ) hhalf]
    congr 1
    · simp [Nat.testBit_zero, CharTwo.sub_eq_add]
    · refine prod_congr rfl fun j _ => ?_
      rw [Fin.val_succ, Nat.testBit_succ]

/-- The value at a point of the multilinear extension of the entries `e 0`, …, `e (2 ^ n - 1)`
is the sum of the entries, each with the weight of its index at the point. -/
theorem eval_extension_ofFn {n : ℕ} (e : ℕ → F128) (r : Fin n → F128) :
    MvPolynomial.eval r (Polynomial.extension (F := F128) (n := n) (Vector.ofFn fun i => e i))
      = ∑ i ∈ range (2 ^ n), eqAt (List.ofFn r) i * e i := by
  rw [← Fin.sum_univ_eq_sum_range fun i => eqAt (List.ofFn r) i * e i]
  simp only [Polynomial.extension, Polynomial.vertexPolynomial, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine sum_congr rfl fun i _ => ?_
  rw [Vector.get_ofFn, eqAt_ofFn r i.isLt, mul_comm (e i)]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  split <;> simp

/-- **Schwartz–Zippel for the weights of a point.** A table of `2 ^ n` entries that are not all
zero has a weighted sum of zero at no more than `n * |F| ^ (n - 1)` of the `|F| ^ n` points. -/
theorem card_eqAt_vanish_le {n : ℕ} {e : ℕ → F128} (h : ∃ i < 2 ^ n, e i ≠ 0) :
    #{r : Fin n → F128 | ∑ i ∈ range (2 ^ n), eqAt (List.ofFn r) i * e i = 0}
        * Fintype.card F128
      ≤ n * Fintype.card F128 ^ n := by
  obtain ⟨i, hi, hne⟩ := h
  -- The extension of the entries is not zero: it has the value `e i` at the vertex `i`.
  have hp : Polynomial.extension (F := F128) (n := n) (Vector.ofFn fun i => e i) ≠ 0 := by
    intro hzero
    have hvertex := Polynomial.eval_vertex (F := F128) (Vector.ofFn fun i => e i) ⟨i, hi⟩
    rw [hzero, map_zero, Vector.get_ofFn] at hvertex
    exact hne hvertex.symm
  -- So it has few zeros, and its value at a point is the sum.
  have hbound :=
    Polynomial.multilinear_vanishing_prob_le hp (Polynomial.degreeOf_extension_le _)
  simp only [eval_extension_ofFn] at hbound
  -- The bound is a quotient, and the statement is the same without the denominators.
  have hcard : (0 : ℚ≥0) < Fintype.card F128 := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hcard n) hcard] at hbound
  exact_mod_cast hbound

end PQZcash.Hinoki.RingSwitch.Gates

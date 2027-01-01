module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.Soundness.BinaryGates

@[expose] public section

/-!
# Sums with the weights of an array

The claims of the ring switch are sums: of the witness bits with the weights of a claim, of the
words of the masks with their weights, and of the words of the committed message with the weights
of the packed claim. The verifier holds weights as arrays. This file has the sum of a table with
the weights of an array, `wsum`, and what the soundness of the ring switch needs of it.

* The verifier's sum of products of two arrays is such a sum (`dot_eq_wsum`).
* With two arrays of weights, one after the other, the sum is in two parts (`wsum_append`).
* With the weights of a vertex, the sum is the entry at the vertex (`wsum_unit`).

Nothing here is about a claim of the verifier.
-/

namespace PQZcash.Hinoki.RingSwitch.Packing

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch.Gates
open Finset

/-! ## Entries of arrays -/

/-- An entry within an array is the entry. -/
theorem getD_of_lt (table : Array F128) {i : ℕ} (h : i < table.size) :
    table.getD i 0 = table[i] := by
  simp [Array.getD, h]

/-- An entry past the end of an array is zero. -/
theorem getD_of_le (table : Array F128) {i : ℕ} (h : table.size ≤ i) : table.getD i 0 = 0 := by
  simp [Array.getD, Nat.not_lt.mpr h]

/-- An entry of the image of an array under a map that fixes zero is the image of the entry. -/
theorem getD_map (table : Array F128) (f : F128 → F128) (hf : f 0 = 0) (i : ℕ) :
    (table.map f).getD i 0 = f (table.getD i 0) := by
  by_cases hi : i < table.size
  · rw [getD_of_lt _ (by simpa using hi), getD_of_lt _ hi, Array.getElem_map]
  · rw [getD_of_le _ (by simpa using hi), getD_of_le _ (Nat.not_lt.mp hi), hf]

/-- An entry of two arrays, one after the other. -/
theorem getD_append (first second : Array F128) (i : ℕ) :
    (first ++ second).getD i 0
      = if i < first.size then first.getD i 0 else second.getD (i - first.size) 0 := by
  by_cases hi : i < first.size
  · rw [ite_eq_left hi, getD_of_lt _ (by simp; omega), getD_of_lt _ hi,
      Array.getElem_append_left hi]
  · rw [ite_eq_right hi]
    by_cases hi2 : i - first.size < second.size
    · rw [getD_of_lt _ (by simp; omega), getD_of_lt _ hi2,
        Array.getElem_append_right (Nat.not_lt.mp hi)]
    · rw [getD_of_le _ (by simp; omega), getD_of_le _ (by omega)]

/-- An entry of the array of a list is the entry of the list. -/
theorem getD_toArray (list : List F128) (i : ℕ) : list.toArray.getD i 0 = list.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- An entry of the list of an array is the entry of the array. -/
theorem getD_toList (table : Array F128) (i : ℕ) : table.toList.getD i 0 = table.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-! ## Sums with the weights of an array -/

/-- A sum over `m * n` indices, `m` at a time. -/
theorem sum_range_mul (g : ℕ → F128) (m n : ℕ) :
    ∑ a ∈ range (m * n), g a = ∑ c ∈ range n, ∑ r ∈ range m, g (m * c + r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- **The sum of a table with the weights of an array**: each entry of the table times the
weight at its index. -/
def wsum (weights : Array F128) (f : ℕ → F128) : F128 :=
  ∑ k ∈ range weights.size, weights.getD k 0 * f k

/-- The sum with two arrays of weights, one after the other. -/
theorem wsum_append (first second : Array F128) (f : ℕ → F128) :
    wsum (first ++ second) f = wsum first f + wsum second fun k => f (first.size + k) := by
  have hfirst : ∑ k ∈ range first.size, (first ++ second).getD k 0 * f k
      = ∑ k ∈ range first.size, first.getD k 0 * f k :=
    sum_congr rfl fun k hk => by rw [getD_append, ite_eq_left (mem_range.mp hk)]
  have hsecond : ∑ k ∈ range second.size, (first ++ second).getD (first.size + k) 0
        * f (first.size + k)
      = ∑ k ∈ range second.size, second.getD k 0 * f (first.size + k) :=
    sum_congr rfl fun k _ => by
      rw [getD_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  simp only [wsum]
  rw [Array.size_append, sum_range_add, hfirst, hsecond]

/-- The sum with weights that are all times `c`. -/
theorem wsum_map_mul (weights : Array F128) (c : F128) (f : ℕ → F128) :
    wsum (weights.map (· * c)) f = c * wsum weights f := by
  rw [wsum, wsum, Array.size_map, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [getD_map _ _ (zero_mul c)]
  ring

/-- The sum of a multiple of a table is the multiple of the sum. -/
theorem wsum_smul (weights : Array F128) (c : F128) (f : ℕ → F128) :
    wsum weights (fun k => c * f k) = c * wsum weights f := by
  simp only [wsum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- A sum with the weights of an array may run past the array's end, where the weights are
zero. -/
theorem sum_getD_eq_wsum (weights : Array F128) (f : ℕ → F128) {n : ℕ} (h : weights.size ≤ n) :
    ∑ k ∈ range n, weights.getD k 0 * f k = wsum weights f := by
  refine (sum_subset (range_subset_range.mpr h) fun k _ hk => ?_).symm
  rw [getD_of_le _ (by simpa using hk), zero_mul]

/-- The sum with the weights of a vertex is the entry at the vertex. -/
theorem wsum_unit {size index : ℕ} (h : index < size) (f : ℕ → F128) :
    wsum (unit size index) f = f index := by
  have hentry : ∀ k ∈ range size, (unit size index).getD k 0 * f k
      = if k = index then f k else 0 := by
    intro k hk
    rw [getD_unit]
    split <;> rename_i hcase
    · rw [ite_eq_left hcase.2, one_mul]
    · rw [ite_eq_right fun heq => hcase ⟨mem_range.mp hk, heq⟩, zero_mul]
  rw [wsum, size_unit, sum_congr rfl hentry, sum_ite_eq', ite_eq_left (mem_range.mpr h)]

/-- **The verifier's sum of products of two arrays** is the sum of the entries of the second with
the weights of the first. -/
theorem dot_eq_wsum (left right : Array F128) :
    dot (· * ·) left right = wsum left fun i => right.getD i 0 := by
  rw [dot_eq_sum, wsum]
  refine sum_subset (range_subset_range.mpr (Nat.min_le_left _ _)) fun k hk hnot => ?_
  rw [mem_range] at hk hnot
  rw [getD_of_le right (by omega), mul_zero]

end PQZcash.Hinoki.RingSwitch.Packing

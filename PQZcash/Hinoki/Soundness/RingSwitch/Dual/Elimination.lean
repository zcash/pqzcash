module

public import PQZcash.Hinoki.Soundness.RingSwitch.Dual.Rows

@[expose] public section

/-!
# The elimination that gives the dual basis

The dual basis of Hinoki's verifier is what Gauss–Jordan elimination makes of the identity,
while it makes the identity of the matrix of the traces (`dualBasis` and `Elimination.step` in
`PQZcash/Hinoki/RingSwitch/Trace.lean`). This file proves the two facts about the elimination
that make the result a dual basis.

## What the elimination keeps

Each step swaps two rows, and adds one row to others, on both halves alike. So at every step,
each row of the half that was the matrix is the sum of the rows of the matrix that the same row
of the other half chooses (`Combines`, with `Rows.combine`). That holds at the start, where the
other half is the identity (`combines_start`), a swap keeps it, and adding a row keeps it
because the sum of rows is additive (`Combines.step`). It needs nothing about which rows a step
picks.

## Where the matrix ends

The half that was the matrix ends as the identity (`matrix_end`). The kernel computes that: it
runs the 128 steps on that half alone, which does not depend on the other half.

The kernel is slow on arrays, so it does not run `Elimination.step`. It runs `matrixStep`, on a
list of rows, with functions that walk a list once and arithmetic on integers. `matrix_step`
proves that `matrixStep` is the matrix's half of `Elimination.step`, for every state and every
column. The check is one evaluation of 128 steps over 128 rows.

Together: when the matrix has become the identity, row `j` of the other half chooses rows of
the matrix of the traces that sum to the row with the bit `j` alone. By
`trace_basis_mul_element` that is what it is for a basis to be dual, which
`PQZcash/Hinoki/Soundness/RingSwitch/Dual.lean` concludes.
-/

namespace PQZcash.Hinoki.RingSwitch.Dual

open PQZcash.Fields

/-! ## Entries of the arrays of a step -/

/-- An entry of an array after two of its entries are swapped. -/
theorem getD_swapIfInBounds (xs : Array ℕ) (i j r : ℕ) :
    (xs.swapIfInBounds i j).getD r 0
      = if i < xs.size ∧ j < xs.size then
          if r = i then xs.getD j 0 else if r = j then xs.getD i 0 else xs.getD r 0
        else xs.getD r 0 := by
  rw [Array.swapIfInBounds_def]
  by_cases hi : i < xs.size
  · by_cases hj : j < xs.size
    · simp only [hi, hj, ↓reduceDIte, and_self, ↓reduceIte, Array.getD_eq_getD_getElem?,
        Array.getElem?_swap, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj]
      by_cases hri : r = i
      · subst hri
        by_cases hjr : j = r <;> simp [hjr]
      · by_cases hrj : r = j
        · subst hrj
          simp [hri]
        · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
    · simp [hi, hj]
  · simp [hi]

/-- An entry of an array after a function of the index and the entry is applied to each. -/
theorem getD_mapIdx (f : ℕ → ℕ → ℕ) (xs : Array ℕ) (r : ℕ) :
    (xs.mapIdx f).getD r 0 = if r < xs.size then f r (xs.getD r 0) else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  by_cases hr : r < xs.size
  · simp [hr]
  · simp [hr]

/-- An entry of the array of the values of a function on the numbers below `n`. -/
theorem getD_map_range (f : ℕ → ℕ) (n r : ℕ) :
    ((List.range n).map f).toArray.getD r 0 = if r < n then f r else 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  by_cases hr : r < n
  · simp [hr]
  · simp [hr]

/-! ## What the elimination keeps -/

/-- **What the elimination keeps**: the two halves have as many rows, and each row of the
matrix's half is the sum of the rows of the matrix of the traces that the same row of the other
half chooses. -/
structure Combines (e : Elimination) : Prop where
  /-- The two halves have as many rows. -/
  size : e.inverse.size = e.matrix.size
  /-- Row `r` of the matrix's half is the sum of the rows that row `r` of the other half
  chooses. Past the last row both are zero. -/
  row : ∀ r, combine (e.inverse.getD r 0) = e.matrix.getD r 0

/-- **The start**: the matrix of the traces beside the identity. Row `r` of the identity chooses
row `r` of the matrix. -/
theorem combines_start :
    Combines { matrix := gram (· * ·), inverse := (Array.range 128).map (2 ^ ·) } := by
  have hrange : Array.range 128 = (List.range 128).toArray := by
    apply Array.ext'
    rw [Array.toList_range]
  refine ⟨?_, fun r => ?_⟩
  · simp [gram_eq]
  · show combine (((Array.range 128).map (2 ^ ·)).getD r 0) = (gram (· * ·)).getD r 0
    rw [gram_eq, hrange, List.map_toArray, getD_map_range, getD_map_range]
    by_cases hr : r < 128
    · rw [ite_eq_left hr, ite_eq_left hr, combine_two_pow hr]
    · rw [ite_eq_right hr, ite_eq_right hr, combine_zero]

/-- A swap of two rows and the addition of a row to others, on both halves alike, keep what the
elimination keeps, whichever rows are swapped. -/
theorem combines_clear {matrix inverse : Array ℕ} (hsize : inverse.size = matrix.size)
    (hrow : ∀ r, combine (inverse.getD r 0) = matrix.getD r 0) (column pivot : ℕ) :
    Combines
      { matrix := (matrix.swapIfInBounds column pivot).mapIdx fun row value =>
          if row ≠ column ∧ value.testBit column then
            value ^^^ (matrix.swapIfInBounds column pivot).getD column 0
          else value
        inverse := (inverse.swapIfInBounds column pivot).mapIdx fun row value =>
          if row ≠ column ∧ ((matrix.swapIfInBounds column pivot).getD row 0).testBit column then
            value ^^^ (inverse.swapIfInBounds column pivot).getD column 0
          else value } := by
  -- The swap moves the same two rows of both halves.
  have hswap : ∀ r, combine ((inverse.swapIfInBounds column pivot).getD r 0)
      = (matrix.swapIfInBounds column pivot).getD r 0 := by
    intro r
    rw [getD_swapIfInBounds, getD_swapIfInBounds, hsize]
    split
    · split
      · exact hrow _
      · split
        · exact hrow _
        · exact hrow _
    · exact hrow _
  refine ⟨by simp only [Array.size_mapIdx, Array.size_swapIfInBounds, hsize], fun r => ?_⟩
  show combine (Array.getD (Array.mapIdx _ _) r 0) = Array.getD (Array.mapIdx _ _) r 0
  rw [getD_mapIdx, getD_mapIdx, Array.size_swapIfInBounds, Array.size_swapIfInBounds, hsize]
  by_cases hr : r < matrix.size
  · rw [ite_eq_left hr, ite_eq_left hr]
    split
    · -- The pivot row is added to both: the sum of rows is additive.
      rw [combine_xor, hswap, hswap]
    · exact hswap r
  · rw [ite_eq_right hr, ite_eq_right hr, combine_zero]

/-- **A step keeps it.** -/
theorem Combines.step {e : Elimination} (h : Combines e) (column : ℕ) :
    Combines (e.step column) :=
  combines_clear h.size h.row column _

/-- **The steps keep it.** -/
theorem Combines.foldl (columns : List ℕ) {e : Elimination} (h : Combines e) :
    Combines (columns.foldl Elimination.step e) := by
  induction columns generalizing e with
  | nil => exact h
  | cons column columns ih => exact ih (h.step column)

/-! ## The matrix's half, on a list of rows

The functions here are what the kernel runs. They are written for it: each walks a list once,
and the arithmetic is on integers, with no instance to unfold. Each has a lemma that says what
it is in the usual terms. -/

/-- Row `row` of a list of rows, and zero past the last. -/
def rowAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | value :: _, 0 => value
  | _ :: rest, row + 1 => rowAt rest row

/-- `rowAt` is the entry, or zero. -/
theorem rowAt_eq (rows : List ℕ) (row : ℕ) : rowAt rows row = rows.getD row 0 := by
  induction rows generalizing row with
  | nil => simp [rowAt]
  | cons value rest ih =>
    cases row with
    | zero => simp [rowAt]
    | succ row => rw [rowAt, ih, List.getD_cons_succ]

/-- Whether a list of rows has the row `row`. -/
def hasRow : List ℕ → ℕ → Bool
  | [], _ => false
  | _ :: _, 0 => true
  | _ :: rest, row + 1 => hasRow rest row

/-- `hasRow` is that the index is below the number of rows. -/
theorem hasRow_eq (rows : List ℕ) (row : ℕ) : hasRow rows row = decide (row < rows.length) := by
  induction rows generalizing row with
  | nil => simp [hasRow]
  | cons value rest ih =>
    cases row with
    | zero => simp [hasRow]
    | succ row => simp [hasRow, ih]

/-- Bit `column` of a row, as the integer 0 or 1. -/
def bitOf (value column : ℕ) : ℕ := Nat.mod (Nat.shiftRight value column) 2

/-- `bitOf` is the bit. -/
theorem bitOf_eq (value column : ℕ) :
    bitOf value column = if value.testBit column then 1 else 0 := by
  show (value >>> column) % 2 = _
  rw [Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (value >>> column) with h | h <;> simp [h]

/-- A row with the pivot row added to it if it has the bit `column`. -/
def clearRow (pivotRow column value : ℕ) : ℕ :=
  Nat.xor value (Nat.mul pivotRow (bitOf value column))

/-- `clearRow` adds the pivot row exactly if the row has the bit. -/
theorem clearRow_eq (pivotRow column value : ℕ) :
    clearRow pivotRow column value
      = if value.testBit column then value ^^^ pivotRow else value := by
  show value ^^^ pivotRow * bitOf value column = _
  rw [bitOf_eq]
  split <;> simp

/-- The first row with the bit `column`, among the next `fuel` rows of `rows`, which start at
the index `row`. -/
def pivotFrom (column : ℕ) : ℕ → ℕ → List ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, row, rows =>
    match bitOf (rows.headD 0) column with
    | 0 => pivotFrom column fuel (Nat.succ row) rows.tail
    | _ => some row

/-- `pivotFrom` finds the first row with the bit among the indices from `first` on. -/
theorem find?_range' (column : ℕ) (rows : List ℕ) (count first : ℕ) :
    (List.range' first count).find? (fun row => (rows.getD row 0).testBit column)
      = pivotFrom column count first (rows.drop first) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have hhead : (rows.drop first).headD 0 = rows.getD first 0 := by
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    rw [List.range'_succ, List.find?_cons, pivotFrom, hhead, bitOf_eq, List.tail_drop, ← ih]
    cases (rows.getD first 0).testBit column <;> rfl

/-- **The pivot.** The verifier looks for the first row from `column` on with the bit `column`,
among 128 rows. `pivotFrom` finds it, from row `column`. -/
theorem pivot_eq (column : ℕ) (rows : List ℕ) :
    (List.range 128).find? (fun row => decide (column ≤ row) && (rows.getD row 0).testBit column)
      = pivotFrom column (128 - column) column (rows.drop column) := by
  by_cases hc : column ≤ 128
  · have hsplit : List.range 128
        = List.range' 0 column ++ List.range' column (128 - column) := by
      have h := List.range'_append_1 (s := 0) (m := column) (n := 128 - column)
      rw [Nat.zero_add, show column + (128 - column) = 128 by omega] at h
      rw [List.range_eq_range', h]
    have hfront : (List.range' 0 column).find?
        (fun row => decide (column ≤ row) && (rows.getD row 0).testBit column) = none := by
      rw [List.find?_eq_none]
      intro row hrow
      have hlt := (List.mem_range'_1.mp hrow).2
      simp
      omega
    rw [hsplit, List.find?_append, hfront, Option.none_or, ← find?_range']
    refine List.find?_congr fun row hrow => ?_
    have hle := (List.mem_range'_1.mp hrow).1
    simp [hle]
  · have hzero : 128 - column = 0 := by omega
    rw [hzero, pivotFrom, List.find?_eq_none]
    intro row hrow
    have hlt := List.mem_range.mp hrow
    simp
    omega

/-- A list of rows with two of them swapped, if it has both. -/
def swapRows (rows : List ℕ) (i j : ℕ) : List ℕ :=
  bif Nat.beq i j then rows
  else bif hasRow rows i && hasRow rows j then (rows.set i (rowAt rows j)).set j (rowAt rows i)
  else rows

/-- `swapRows` is the verifier's swap. -/
theorem swapRows_eq (rows : List ℕ) (i j : ℕ) :
    rows.toArray.swapIfInBounds i j = (swapRows rows i j).toArray := by
  rw [Array.swapIfInBounds_def, swapRows, hasRow_eq, hasRow_eq, rowAt_eq, rowAt_eq]
  by_cases hi : i < rows.length
  · by_cases hj : j < rows.length
    · have hi' : i < rows.toArray.size := by simpa using hi
      have hj' : j < rows.toArray.size := by simpa using hj
      rw [dite_eq_left hi', dite_eq_left hj', List.swap_toArray,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      by_cases hij : i = j
      · subst hij
        simp [List.set_getElem_self]
      · simp [hij, hi, hj]
    · by_cases hij : i = j
      · simp [hij, hj]
      · simp [hij, hi, hj]
  · by_cases hij : i = j
    · simp [hij]
    · simp [hij, hi]

/-- **A step of the elimination, on the matrix's half alone**, as a list of rows: the pivot is
found and swapped into its place, every row with the bit `column` gets the pivot row added, and
the pivot row is put back. -/
def matrixStep (rows : List ℕ) (column : ℕ) : List ℕ :=
  let swapped :=
    swapRows rows column
      ((pivotFrom column (128 - column) column (rows.drop column)).getD column)
  let pivotRow := rowAt swapped column
  (swapped.map (clearRow pivotRow column)).set column pivotRow

/-- Adding the pivot row to the other rows with the bit, as the verifier does it, is adding it
to every row with the bit and putting the pivot row back. -/
theorem clear_eq (rows : List ℕ) (column : ℕ) :
    rows.mapIdx (fun row value =>
        if row ≠ column ∧ value.testBit column then value ^^^ rows.getD column 0 else value)
      = (rows.map (clearRow (rowAt rows column) column)).set column (rowAt rows column) := by
  rw [rowAt_eq]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_mapIdx, List.getElem_set, List.getElem_map, clearRow_eq]
  have hi : i < rows.length := by simpa using h₁
  by_cases hcolumn : column = i
  · subst hcolumn
    rw [ite_eq_left rfl, ite_eq_right (by simp)]
    exact (List.getD_eq_getElem _ _ hi).symm
  · rw [ite_eq_right hcolumn]
    by_cases hbit : rows[i].testBit column <;> simp [hbit, Ne.symm hcolumn]

/-- An entry of the array of a list is the entry of the list. -/
theorem getD_toArray (rows : List ℕ) (row : ℕ) : rows.toArray.getD row 0 = rows.getD row 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- **`matrixStep` is the matrix's half of the verifier's step**, for every state and every
column. -/
theorem matrix_step (e : Elimination) (column : ℕ) :
    (e.step column).matrix = (matrixStep e.matrix.toList column).toArray := by
  obtain ⟨matrix, inverse⟩ := e
  obtain ⟨rows⟩ := matrix
  have hpivot : ((List.range 128).find? fun row =>
        decide (column ≤ row) && (rows.toArray.getD row 0).testBit column)
      = pivotFrom column (128 - column) column (rows.drop column) := by
    rw [← pivot_eq]
    simp only [getD_toArray]
  show (rows.toArray.swapIfInBounds column
        (((List.range 128).find? fun row =>
          decide (column ≤ row) && (rows.toArray.getD row 0).testBit column).getD column)).mapIdx
      (fun row value =>
        if row ≠ column ∧ value.testBit column then
          value ^^^ (rows.toArray.swapIfInBounds column
            (((List.range 128).find? fun row =>
              decide (column ≤ row)
                && (rows.toArray.getD row 0).testBit column).getD column)).getD column 0
        else value)
    = (matrixStep rows column).toArray
  rw [hpivot, swapRows_eq, List.mapIdx_toArray, getD_toArray, clear_eq]
  rfl

/-- **The steps, on the matrix's half alone.** -/
theorem matrix_foldl (columns : List ℕ) (e : Elimination) :
    (columns.foldl Elimination.step e).matrix
      = (columns.foldl matrixStep e.matrix.toList).toArray := by
  induction columns generalizing e with
  | nil => rfl
  | cons column columns ih => rw [List.foldl_cons, List.foldl_cons, ih, matrix_step]

/-! ## Where the matrix ends -/

/-- The rows of the matrix of the traces. -/
def gramRows : List ℕ := (List.range 128).map gramRow

/-- The rows of the identity: row `r` has the bit `r` alone. -/
def unitRows : List ℕ := (List.range 128).map (2 ^ ·)

/-- **The elimination makes the identity of the matrix of the traces**: the kernel runs the 128
steps on the 128 rows. -/
theorem matrix_spec : (List.range 128).foldl matrixStep gramRows = unitRows := by
  decide +kernel

/-- **Where the matrix ends.** After the verifier's 128 steps from the matrix of the traces,
whatever is beside it, the matrix's half is the identity. -/
theorem matrix_end (inverse : Array ℕ) :
    ((List.range 128).foldl Elimination.step
      { matrix := gram (· * ·), inverse := inverse }).matrix = unitRows.toArray := by
  rw [matrix_foldl]
  show ((List.range 128).foldl matrixStep (gram (· * ·)).toList).toArray = _
  rw [gram_eq]
  exact congrArg List.toArray matrix_spec

end PQZcash.Hinoki.RingSwitch.Dual

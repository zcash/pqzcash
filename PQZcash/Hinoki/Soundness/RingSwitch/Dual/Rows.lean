module

public import PQZcash.Hinoki.Soundness.RingSwitch.Dual.Powers

@[expose] public section

/-!
# The matrix of the traces, and sums of its rows

The dual basis of Hinoki's verifier is the inverse of the matrix of the traces: its entry at row
`k` and column `i` is the trace of `X ^ i * X ^ k`. The verifier holds a row as an integer, a
bit for each column (`gram` in `PQZcash/Hinoki/RingSwitch/Trace.lean`).

This file has the matrix as a function of the traces of the powers of `X` (`gramRow`,
`gram_eq`), and the sum of the rows that the set bits of an integer choose (`combine`). Two
facts about that sum are what the proof that the basis is dual uses.

* It is additive (`combine_xor`). So an elimination that adds one row to another, on the matrix
  and on the identity alike, keeps each row of what was the matrix equal to `combine` of the row
  of what was the identity.
* Its bits are traces (`trace_basis_mul_fieldOfNat`): the trace of `X ^ i` times the element whose
  coordinates are the bits of `bits` is 1 exactly if `combine bits` has the bit `i`. The
  element is the sum of the basis elements at its set bits, and the trace is additive.

Nothing here is about the elimination.
-/

namespace PQZcash.Hinoki.RingSwitch.Dual

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-! ## The matrix -/

/-- **Row `k` of the matrix of the traces**, as an integer: bit `i` is the trace of
`X ^ i * X ^ k`, for `i` below 128. -/
def gramRow (k : ℕ) : ℕ := (tracePowers >>> k) % 2 ^ 128

/-- Bit `i` of row `k` is bit `k + i` of the traces of the powers, for `i` below 128. -/
theorem testBit_gramRow (k i : ℕ) :
    (gramRow k).testBit i = (decide (i < 128) && tracePowers.testBit (k + i)) := by
  rw [gramRow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- The bits of an integer that a fold sets one at a time: bit `b` is set if `b` is below the
number of steps and the test of `b` fails. -/
theorem testBit_foldl_or (c : ℕ → Bool) (n b : ℕ) :
    ((List.range n).foldl (fun row j => if c j then row else row ||| 2 ^ j) 0).testBit b
      = (decide (b < n) && !c b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_trichotomy b n with hb | hb | hb
    · by_cases hc : c n <;>
        simp [hc, ih, Nat.testBit_or, hb, Nat.lt_succ_of_lt hb, Nat.ne_of_gt hb]
    · subst hb
      by_cases hc : c b <;> simp [hc, ih, Nat.testBit_or]
    · by_cases hc : c n <;>
        simp [hc, ih, Nat.testBit_or, Nat.not_lt.mpr hb.le, Nat.ne_of_lt hb,
          show ¬b < n + 1 by omega]

/-- **The verifier's matrix is the matrix of the traces**: row `i` of `gram`, with the product
of the field, is `gramRow i`. The verifier sets bit `j` of row `i` if `X ^ i * X ^ j` fails the
test of its trace, which is that its trace is not zero. -/
theorem gram_eq : gram (· * ·) = ((List.range 128).map gramRow).toArray := by
  apply Array.ext'
  unfold gram
  rw [Array.toList_map, Array.toList_range]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [testBit_foldl_or (fun j => traceZero (fieldOfNat (2 ^ i) * fieldOfNat (2 ^ j))),
    testBit_gramRow]
  by_cases hb : b < 128
  · have htrace := trace_basis_mul hi hb
    have hzero := traceZero_iff (fieldOfNat (2 ^ i) * fieldOfNat (2 ^ b))
    cases hbit : tracePowers.testBit (i + b)
    · rw [hbit] at htrace
      simp [hb, hzero.mpr (by simpa using htrace)]
    · rw [hbit] at htrace
      have hne : traceZero (fieldOfNat (2 ^ i) * fieldOfNat (2 ^ b)) = false := by
        cases hcase : traceZero (fieldOfNat (2 ^ i) * fieldOfNat (2 ^ b))
        · rfl
        · rw [hzero.mp hcase] at htrace
          simp at htrace
      simp [hb, hne]
  · simp [hb]

/-! ## Sums of rows -/

/-- **The sum of the rows that the set bits of an integer choose**, among the 128 rows of the
matrix of the traces: row `k` is taken if `bits` has the bit `k`. Rows are added as integers
are, a bit at a time. -/
def combine (bits : ℕ) : ℕ :=
  (List.range 128).foldl (fun sum k => if bits.testBit k then sum ^^^ gramRow k else sum) 0

/-- One step of the sum, for the sum of two choices of rows. -/
theorem add_row_xor (p q : Bool) (x y g : ℕ) :
    (if (p ^^ q) = true then (x ^^^ y) ^^^ g else x ^^^ y)
      = (if p = true then x ^^^ g else x) ^^^ if q = true then y ^^^ g else y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases p <;> cases q <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor] <;>
    cases x.testBit i <;> cases y.testBit i <;> cases g.testBit i <;> rfl

/-- The fold of the sum, for the sum of two choices of rows, from any two starts. -/
theorem foldl_combine_xor (a b : ℕ) (rows : List ℕ) (x y : ℕ) :
    rows.foldl (fun sum k => if (a ^^^ b).testBit k then sum ^^^ gramRow k else sum) (x ^^^ y)
      = rows.foldl (fun sum k => if a.testBit k then sum ^^^ gramRow k else sum) x
        ^^^ rows.foldl (fun sum k => if b.testBit k then sum ^^^ gramRow k else sum) y := by
  induction rows generalizing x y with
  | nil => rfl
  | cons k rows ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← ih, Nat.testBit_xor, add_row_xor]

/-- **The sum of rows is additive**: the rows that the sum of two integers chooses add up to the
sum of what each chooses. A row that both choose is added twice, which is not at all. -/
theorem combine_xor (a b : ℕ) : combine (a ^^^ b) = combine a ^^^ combine b := by
  have h := foldl_combine_xor a b (List.range 128) 0 0
  rwa [Nat.zero_xor] at h

/-- No rows sum to zero. -/
theorem combine_zero : combine 0 = 0 := by
  have h := combine_xor 0 0
  rw [Nat.xor_self] at h
  exact h.trans (Nat.xor_self _)

/-- The fold of the sum, for one row. -/
theorem foldl_two_pow (r n : ℕ) :
    (List.range n).foldl (fun sum k => if (2 ^ r).testBit k then sum ^^^ gramRow k else sum) 0
      = if r < n then gramRow r else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy r n with hr | hr | hr
    · simp [hr, Nat.lt_succ_of_lt hr, Nat.ne_of_lt hr]
    · subst hr
      simp
    · simp [Nat.not_lt.mpr hr.le, Nat.ne_of_gt hr, show ¬r < n + 1 by omega]

/-- **One row.** The sum that the integer `2 ^ r` chooses is row `r`. -/
theorem combine_two_pow {r : ℕ} (hr : r < 128) : combine (2 ^ r) = gramRow r := by
  rw [combine, foldl_two_pow, ite_eq_left hr]

/-! ## The bits of a sum of rows are traces -/

/-- A bit of the fold of the sum, as an element of the field, is the sum of that bit over the
rows taken. -/
theorem bit_foldl_rows (bits i n : ℕ) :
    (if ((List.range n).foldl (fun sum k => if bits.testBit k then sum ^^^ gramRow k else sum)
        0).testBit i then (1 : F128) else 0)
      = ∑ k ∈ range n, if (bits.testBit k && (gramRow k).testBit i) = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ, ← ih]
    cases hbit : bits.testBit n
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      rw [Nat.testBit_xor, ite_xor]

/-- A coordinate of the element of an integer is a bit of the integer, below 128. -/
theorem bitAt_fieldOfNat (bits : ℕ) {k : ℕ} (hk : k < 128) :
    bitAt (fieldOfNat bits) k = if bits.testBit k then 1 else 0 := by
  rw [bitAt, fieldOfNat, BF128Ghash.toBitVec_ofBitVec, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp [hk]

/-- **The bits of a sum of rows are traces.** The trace of `X ^ i` times the element whose
coordinates are the bits of `bits` is 1 exactly if the sum of the rows that `bits` chooses has
the bit `i`. The element is the sum of the basis elements `X ^ k` at its set bits, the trace is
additive, and the trace of `X ^ i * X ^ k` is bit `i` of row `k`. -/
theorem trace_basis_mul_fieldOfNat {i : ℕ} (hi : i < 128) (bits : ℕ) :
    trace (fieldOfNat (2 ^ i) * fieldOfNat bits) = if (combine bits).testBit i then 1 else 0 := by
  rw [combine, bit_foldl_rows]
  conv_lhs => rw [eq_sum_bits (fieldOfNat bits), mul_sum, trace_finset_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [show fieldOfNat (2 ^ i) * (bitAt (fieldOfNat bits) k * fieldOfNat (2 ^ k))
      = bitAt (fieldOfNat bits) k * (fieldOfNat (2 ^ i) * fieldOfNat (2 ^ k)) by ring,
    trace_bit_mul (bitAt_eq_zero_or _ _), trace_basis_mul hi hk, bitAt_fieldOfNat bits hk,
    testBit_gramRow, Nat.add_comm k i]
  cases bits.testBit k <;> simp [hi]

end PQZcash.Hinoki.RingSwitch.Dual

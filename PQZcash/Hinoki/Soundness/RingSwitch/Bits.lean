module

public import Mathlib.Algebra.CharP.Two
public import PQZcash.Hinoki.Soundness.RingSwitch.Table

@[expose] public section

/-!
# The bits of a word, and the maps that are linear in them

A word of the field of 128 bits is the sum of the basis elements `X ^ i` at its set bits
(`eq_sum_bits`). The trace packing of the sixth stage reads the bits of a word with the trace,
and it weighs a word with maps that are linear in its bits. This file has what the soundness of
the trace packing (`PQZcash/Hinoki/Soundness/RingSwitch/Packing.lean`) takes about both.

* `bitAt` is a bit of a word, as 0 or 1 in the field. The bits of a sum are the sums of the bits
  (`bitAt_add`).
* `IsDual` says that a basis is dual to `1, X, …, X ^ 127` under the trace. For such a basis the
  trace of a word times element `j` is bit `j` of the word (`trace_dual_mul`).
* `at_new`: the map that `BitLinear.new` makes of 128 coefficients takes a word to the sum of
  the coefficients at its set bits.

## What is proved, and what is not

That the basis which the verifier computes (`dualBasis`) is dual is proved in
`PQZcash/Hinoki/Soundness/RingSwitch/Dual.lean` (`RingSwitch.Dual.isDual_dualBasis`). A test of it
is evaluated when `PQZcash/Hinoki/RingSwitch/Trace.lean` is built, and the soundness of the trace
packing takes `IsDual` of the basis as a hypothesis.
-/

namespace PQZcash.Hinoki.RingSwitch.Packing

open PQZcash.Fields
open Finset

/-! ## The bits of a word -/

/-- **Bit `i` of a word**, as the element 0 or 1 of the field: the coefficient of `X ^ i`. -/
def bitAt (x : F128) (i : ℕ) : F128 := if x.toBitVec.toNat.testBit i then 1 else 0

/-- A bit is 0 or 1. -/
theorem bitAt_eq_zero_or (x : F128) (i : ℕ) : bitAt x i = 0 ∨ bitAt x i = 1 := by
  unfold bitAt
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The bits of a sum are the sums of the bits**, in characteristic two. -/
theorem bitAt_add (x y : F128) (i : ℕ) : bitAt (x + y) i = bitAt x i + bitAt y i := by
  simp only [bitAt, BF128Ghash.toBitVec_add, BitVec.toNat_xor, Nat.testBit_xor]
  cases x.toBitVec.toNat.testBit i <;> cases y.toBitVec.toNat.testBit i <;> simp
  exact (CharTwo.add_self_eq_zero (1 : F128)).symm

/-- The bits of zero are zero. -/
theorem bitAt_zero (i : ℕ) : bitAt 0 i = 0 := by
  simp [bitAt]

/-- Bit `i` of a word, as a map that is additive. -/
def bitHom (i : ℕ) : F128 →+ F128 where
  toFun x := bitAt x i
  map_zero' := bitAt_zero i
  map_add' x y := bitAt_add x y i

/-- The bits of a sum are the sums of the bits. -/
theorem bitAt_sum {ι : Type} (s : Finset ι) (f : ι → F128) (i : ℕ) :
    bitAt (∑ k ∈ s, f k) i = ∑ k ∈ s, bitAt (f k) i :=
  map_sum (bitHom i) f s

/-- The bits of a word times 0 or 1 are the bits of the word times that. -/
theorem bitAt_bit_mul {b : F128} (hb : b = 0 ∨ b = 1) (y : F128) (i : ℕ) :
    bitAt (b * y) i = b * bitAt y i := by
  rcases hb with rfl | rfl
  · rw [zero_mul, zero_mul, bitAt_zero]
  · rw [one_mul, one_mul]

/-- A sum over the places of a list where a test passes, as a sum over a range. -/
theorem sum_filter_range (p : ℕ → Bool) (f : ℕ → F128) (k : ℕ) :
    (((List.range k).filter p).map f).sum = ∑ i ∈ range k, if p i then f i else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, sum_range_succ]
    cases hp : p k <;> simp [hp]

/-- **A word is the sum of the basis elements at its set bits.** -/
theorem eq_sum_bits (x : F128) : x = ∑ i ∈ range 128, bitAt x i * fieldOfNat (2 ^ i) := by
  have hx : x = fieldOfNat (x.toBitVec.toNat % 2 ^ 128) := by
    apply BF128Ghash.ConcreteBF128Ghash.ext
    apply BitVec.eq_of_toNat_eq
    simp only [fieldOfNat, BF128Ghash.toBitVec_ofBitVec, BitVec.toNat_ofNat, Nat.mod_mod]
    exact (Nat.mod_eq_of_lt x.toBitVec.isLt).symm
  conv_lhs => rw [hx]
  rw [fieldOfNat_mod_two_pow, sum_filter_range]
  refine sum_congr rfl fun i _ => ?_
  rw [bitAt]
  split <;> simp

/-- A word whose 128 bits are zero is zero. -/
theorem eq_zero_of_bitAt {x : F128} (h : ∀ i < 128, bitAt x i = 0) : x = 0 := by
  rw [eq_sum_bits x]
  exact sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi), zero_mul]

/-! ## The trace and the dual basis -/

/-- The trace, as a map that is additive. -/
def traceHom : F128 →+ F128 where
  toFun := trace
  map_zero' := trace_zero
  map_add' := trace_add

/-- The trace of a sum is the sum of the traces. -/
theorem trace_finset_sum {ι : Type} (s : Finset ι) (f : ι → F128) :
    trace (∑ k ∈ s, f k) = ∑ k ∈ s, trace (f k) :=
  map_sum traceHom f s

/-- The trace of a word times 0 or 1 is the trace of the word times that. -/
theorem trace_bit_mul {b : F128} (hb : b = 0 ∨ b = 1) (y : F128) :
    trace (b * y) = b * trace y := by
  rcases hb with rfl | rfl
  · rw [zero_mul, zero_mul, trace_zero]
  · rw [one_mul, one_mul]

/-- **A basis is dual to `1, X, …, X ^ 127` under the trace**: it has 128 elements, and the trace
of `X ^ i` times its element `j` is 1 if `i = j` and 0 if not. The trace packing is sound for
such a basis. For the basis that the verifier computes (`dualBasis`),
`RingSwitch.Dual.isDual_dualBasis` proves it. -/
structure IsDual (dual : Array F128) : Prop where
  /-- The basis has 128 elements. -/
  size : dual.size = 128
  /-- The trace of `X ^ i` times the element `j` is 1 if `i = j`, and 0 if not. -/
  trace_mul : ∀ i < 128, ∀ j < 128,
    trace (fieldOfNat (2 ^ i) * dual.getD j 0) = if i = j then 1 else 0

/-- **The trace reads a bit**: the trace of a word times element `j` of a dual basis is bit `j`
of the word. -/
theorem trace_dual_mul {dual : Array F128} (h : IsDual dual) {j : ℕ} (hj : j < 128) (y : F128) :
    trace (dual.getD j 0 * y) = bitAt y j := by
  have hterm : ∀ i ∈ range 128, trace (dual.getD j 0 * (bitAt y i * fieldOfNat (2 ^ i)))
      = if i = j then bitAt y i else 0 := by
    intro i hi
    rw [show dual.getD j 0 * (bitAt y i * fieldOfNat (2 ^ i))
        = bitAt y i * (fieldOfNat (2 ^ i) * dual.getD j 0) by ring,
      trace_bit_mul (bitAt_eq_zero_or y i), h.trace_mul i (mem_range.mp hi) j hj]
    split <;> simp
  conv_lhs => rw [eq_sum_bits y, mul_sum, trace_finset_sum]
  rw [sum_congr rfl hterm, sum_ite_eq', ite_eq_left (mem_range.mpr hj)]

/-! ## Maps that are linear in the bits of a word -/

/-- A fold that adds a term for each index below `n` is the sum of the terms. -/
theorem foldl_range_add (g : ℕ → F128) (n : ℕ) :
    (List.range n).foldl (fun sum k => sum + g k) 0 = ∑ k ∈ range n, g k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, sum_range_succ]
    rfl

/-- The sums that `bitTable` builds, from a table of `2 ^ j` entries: the table has an entry for
each choice of `j` bits and of a bit for each coefficient, which is the entry of the first bits
plus the coefficients at the set bits. -/
theorem foldl_bitTable (coefficients : List F128) (table : Array F128) (j : ℕ)
    (hsize : table.size = 2 ^ j) :
    (coefficients.foldl (fun table coefficient => table ++ table.map (· + coefficient))
        table).size = 2 ^ (j + coefficients.length)
      ∧ ∀ b < 2 ^ (j + coefficients.length),
        (coefficients.foldl (fun table coefficient => table ++ table.map (· + coefficient))
            table).getD b 0
          = table.getD (b % 2 ^ j) 0
            + ∑ i ∈ range coefficients.length,
              if b.testBit (j + i) then coefficients.getD i 0 else 0 := by
  induction coefficients generalizing table j with
  | nil =>
    refine ⟨by simpa using hsize, fun b hb => ?_⟩
    rw [List.length_nil, Nat.add_zero] at hb
    simp [Nat.mod_eq_of_lt hb]
  | cons c cs ih =>
    have hstep : (table ++ table.map (· + c)).size = 2 ^ (j + 1) := by
      rw [Array.size_append, Array.size_map, hsize, pow_succ]
      ring
    obtain ⟨hsz, hentries⟩ := ih (table ++ table.map (· + c)) (j + 1) hstep
    have harith : j + 1 + cs.length = j + (cs.length + 1) := by omega
    rw [List.foldl_cons, List.length_cons]
    refine ⟨by rw [hsz, harith], fun b hb => ?_⟩
    rw [hentries b (by rw [harith]; exact hb)]
    -- The table after the step, at the low `j + 1` bits of the index.
    have hlow : b % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hfirst : (table ++ table.map (· + c)).getD (b % 2 ^ (j + 1)) 0
        = table.getD (b % 2 ^ j) 0 + if b.testBit j then c else 0 := by
      have hmod : b % 2 ^ (j + 1) % 2 ^ j = b % 2 ^ j :=
        Nat.mod_mod_of_dvd b (pow_dvd_pow 2 (Nat.le_succ j))
      have hbit : (b % 2 ^ (j + 1)).testBit j = b.testBit j := by
        simp [Nat.testBit_mod_two_pow]
      generalize b % 2 ^ (j + 1) = b' at hlow hmod hbit
      rw [← hmod, ← hbit, getD_append, hsize]
      by_cases hb' : b' < 2 ^ j
      · rw [ite_eq_left hb', Nat.mod_eq_of_lt hb', Nat.testBit_lt_two_pow hb']
        simp
      · have hsub : b' - 2 ^ j < 2 ^ j := by
          rw [pow_succ] at hlow
          omega
        have hmod' : b' % 2 ^ j = b' - 2 ^ j := by
          rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hb'), Nat.mod_eq_of_lt hsub]
        have hset : b'.testBit j = true := by
          have hsplit : b' = 2 ^ j + (b' - 2 ^ j) := by omega
          rw [hsplit, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hsub]
          rfl
        rw [ite_eq_right hb', hmod', hset, getD_of_lt _ (by simpa [hsize] using hsub),
          Array.getElem_map, ← getD_of_lt table (by rw [hsize]; exact hsub)]
        simp
    have hshift : ∀ i ∈ range cs.length,
        (if b.testBit (j + 1 + i) then cs.getD i 0 else 0)
          = if b.testBit (j + (i + 1)) then cs.getD i 0 else 0 :=
      fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega]
    rw [hfirst, sum_range_succ', sum_congr rfl hshift]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    ring

/-- **Entry `b` of the table of eight coefficients** is the sum of the coefficients at the set
bits of `b`. -/
theorem getD_bitTable {coefficients : List F128} (hlength : coefficients.length = 8) {b : ℕ}
    (hb : b < 256) :
    (bitTable coefficients).getD b 0
      = ∑ i ∈ range 8, if b.testBit i then coefficients.getD i 0 else 0 := by
  obtain ⟨hsize, hentries⟩ := foldl_bitTable coefficients #[0] 0 rfl
  rw [hlength] at hsize hentries
  have hb' : b < 2 ^ (0 + 8) := hb
  rw [bitTable, getD_of_lt _ (by simpa using hb)]
  simp only [Array.getElem_map, Array.getElem_range]
  rw [hsize, Nat.mod_eq_of_lt hb', hentries b hb']
  simp

/-- **The value of a map of 128 coefficients at a word** is the sum of the coefficients at the
set bits of the word. -/
theorem at_new {coefficients : Array F128} (hsize : coefficients.size = 128) (word : F128) :
    (BitLinear.new coefficients).at word
      = ∑ k ∈ range 128, bitAt word k * coefficients.getD k 0 := by
  -- Table `k` gives the eight bits from `8 k` on.
  have hgroup : ∀ k ∈ range 16,
      ((BitLinear.new coefficients).tables.getD k #[]).getD
          (word.toBitVec.toNat >>> (8 * k) &&& 255) 0
        = ∑ j ∈ range 8, bitAt word (8 * k + j) * coefficients.getD (8 * k + j) 0 := by
    intro k hk
    have hk := mem_range.mp hk
    have htable : (BitLinear.new coefficients).tables.getD k #[]
        = bitTable (coefficients.extract (8 * k) (8 * k + 8)).toList := by
      simp [BitLinear.new, Array.getD_eq_getD_getElem?, hsize, hk]
    have hbyte : word.toBitVec.toNat >>> (8 * k) &&& 255 < 256 :=
      Nat.lt_succ_of_le Nat.and_le_right
    rw [htable, getD_bitTable (by simp [hsize]; omega) hbyte]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have hbit : (word.toBitVec.toNat >>> (8 * k) &&& 255).testBit j
        = word.toBitVec.toNat.testBit (8 * k + j) := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight, show (255 : ℕ) = 2 ^ 8 - 1 from rfl,
        Nat.testBit_two_pow_sub_one]
      simp [hj]
    have hentry : (coefficients.extract (8 * k) (8 * k + 8)).toList.getD j 0
        = coefficients.getD (8 * k + j) 0 := by
      rw [getD_toList, getD_of_lt _ (by simp [hsize]; omega), Array.getElem_extract,
        getD_of_lt _ (by omega)]
    rw [hbit, hentry, bitAt]
    split <;> simp
  unfold BitLinear.at
  simp only []
  rw [foldl_range_add, sum_congr rfl hgroup, show (128 : ℕ) = 8 * 16 from rfl, sum_range_mul]

end PQZcash.Hinoki.RingSwitch.Packing

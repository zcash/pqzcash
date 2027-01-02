module

public import PQZcash.Fields.Binary128
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# The 128-bit binary field on natural-number words

The executable specification of the prover computes in the field on natural numbers below
`2 ^ 128`: bit `i` of the number is the coefficient of `X ^ i`, addition is exclusive or, and
multiplication is shift-and-add with the reduction `X ^ 128 = X ^ 7 + X ^ 2 + X + 1`. The model
computes in `F128`. This file relates the two.

* `ofNat` and `toNat` convert between a number and the field element with the same bits. They are
  inverse on numbers below `2 ^ 128` (`ofNat_toNat`, `toNat_ofNat_of_lt`).
* Addition is exclusive or (`ofNat_xor`, `toNat_add`).
* `mulXNat` is multiplication by `X` (`X_mul_ofNat`), and `mulNat` is multiplication
  (`ofNat_mulNat`, `toNat_mul`). Both are structural recursions on numbers, so the kernel
  evaluates them on literals.
* A word is the sum of the powers of `X` at its set bits (`ofNat_eq_sum`, `sum_coord_mul`).

One product is evaluated by the kernel: `X * X ^ 127 = X ^ 7 + X ^ 2 + X + 1`, inside
`X_mul_ofNat`. The rest is proved from the field laws of `F128` and from the map to the quotient
ring. The statements about multiplication need the first word to be below `2 ^ 128`.
-/

namespace PQZcash.Fields.F128

open BF128Ghash

/-! ## Words and field elements -/

/-- The field element whose coefficients are the low 128 bits of `n`. -/
def ofNat (n : ℕ) : F128 := ofBitVec (BitVec.ofNat 128 n)

/-- The coefficients of a field element as a number below `2 ^ 128`. -/
def toNat (x : F128) : ℕ := x.toBitVec.toNat

/-- The word of a field element is below `2 ^ 128`. -/
theorem toNat_lt (x : F128) : toNat x < 2 ^ 128 := x.toBitVec.isLt

@[simp] theorem ofNat_toNat (x : F128) : ofNat (toNat x) = x := by
  simp [ofNat, toNat]

/-- `toNat` after `ofNat` keeps the low 128 bits: `toNat (ofNat n) = n % 2 ^ 128`. -/
theorem toNat_ofNat (n : ℕ) : toNat (ofNat n) = n % 2 ^ 128 := by
  simp [ofNat, toNat]

/-- A number below `2 ^ 128` is the word of its field element. -/
theorem toNat_ofNat_of_lt {n : ℕ} (h : n < 2 ^ 128) : toNat (ofNat n) = n := by
  rw [toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Distinct field elements have distinct words. -/
theorem toNat_injective : Function.Injective toNat := fun x y h => by
  rw [← ofNat_toNat x, ← ofNat_toNat y, h]

/-- Only the low 128 bits of the number matter. -/
theorem ofNat_mod (n : ℕ) : ofNat (n % 2 ^ 128) = ofNat n := by
  apply toNat_injective
  rw [toNat_ofNat, toNat_ofNat, Nat.mod_mod]

@[simp] theorem ofNat_zero : ofNat 0 = 0 := rfl

@[simp] theorem ofNat_one : ofNat 1 = 1 := rfl

@[simp] theorem toNat_zero : toNat 0 = 0 := rfl

@[simp] theorem toNat_one : toNat 1 = 1 := rfl

/-- Exclusive or of words is addition in the field. -/
theorem ofNat_xor (a b : ℕ) : ofNat (a ^^^ b) = ofNat a + ofNat b := by
  apply ConcreteBF128Ghash.ext
  simp [ofNat, BitVec.ofNat_xor]

/-- Addition in the field is exclusive or of words. -/
theorem toNat_add (x y : F128) : toNat (x + y) = toNat x ^^^ toNat y := by
  simp [toNat]

/-! ## Multiplication by `X` -/

/-- The class of the indeterminate: the word `2`. -/
def X : F128 := ofNat 2

/-- Multiplication by `X` on words: shift left, and reduce the bit that leaves with
`X ^ 128 = X ^ 7 + X ^ 2 + X + 1`. -/
def mulXNat (n : ℕ) : ℕ := (n <<< 1) % 2 ^ 128 ^^^ (n >>> 127) * 135

/-- `X` maps to the root of the GHASH polynomial in the quotient ring. -/
theorem toQuot_X : toQuot X = AdjoinRoot.root ghashPoly := by
  have h := X_ZMod2Poly_eq_X
  unfold X_ZMod2Poly X_val at h
  rw [toQuot, X, ofNat, toBitVec_ofBitVec, h, AdjoinRoot.mk_X]

/-- Without overflow, multiplication by `X` doubles the word. -/
theorem X_mul_ofNat_of_lt {n : ℕ} (h : n < 2 ^ 127) : X * ofNat n = ofNat (2 * n) := by
  apply toQuot_injective
  rw [toQuot_mul, toQuot_X]
  have hs : BitVec.ofNat 128 (2 * n) = BitVec.ofNat 128 n <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hlt : (BitVec.ofNat 128 n).toNat < 2 ^ 127 := by
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [toQuot, ofNat, toBitVec_ofBitVec, hs]
  rw [toPoly_shiftLeft_no_overflow _ hlt (by norm_num), map_mul, map_pow, AdjoinRoot.mk_X,
    pow_one]
  exact mul_comm _ _

/-- The bits of a number below position `k + 1` are those below `k` and bit `k`. -/
theorem mod_two_pow_succ_eq_xor (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k ^^^ (if n.testBit k then 2 ^ k else 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy j k with hj | rfl | hj
  · have h1 : j < k + 1 := by omega
    have h2 : k ≠ j := by omega
    split <;> simp [hj, h1, h2]
  · split <;> simp_all
  · have h1 : ¬ j < k + 1 := by omega
    have h2 : ¬ j < k := by omega
    have h3 : k ≠ j := by omega
    split <;> simp [h1, h2, h3]

/-- **Multiplication by `X` on words.** -/
theorem X_mul_ofNat {n : ℕ} (h : n < 2 ^ 128) : X * ofNat n = ofNat (mulXNat n) := by
  have hn : n = n % 2 ^ 127 ^^^ (if n.testBit 127 then 2 ^ 127 else 0) := by
    rw [← mod_two_pow_succ_eq_xor n 127, Nat.mod_eq_of_lt h]
  have hlo : n % 2 ^ 127 < 2 ^ 127 := Nat.mod_lt _ (by positivity)
  have hsh : (n <<< 1) % 2 ^ 128 = 2 * (n % 2 ^ 127) := by
    rw [Nat.shiftLeft_eq]
    omega
  have htop : X * ofNat (2 ^ 127) = ofNat 135 := by decide +kernel
  have hbit : n.testBit 127 = decide (n / 2 ^ 127 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [mulXNat, hsh, Nat.shiftRight_eq_div_pow, ofNat_xor, ← X_mul_ofNat_of_lt hlo]
  conv_lhs => rw [hn, ofNat_xor, mul_add]
  rw [add_right_inj]
  by_cases hb : n.testBit 127
  · have hd : n / 2 ^ 127 = 1 := by
      rw [hbit] at hb
      have := of_decide_eq_true hb
      omega
    simp only [hb, ite_true, hd, htop]
  · have hd : n / 2 ^ 127 = 0 := by
      rw [hbit] at hb
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hb)
      omega
    rw [hd]
    simp [hb]

/-- Multiplication by `X` on words keeps a word below `2 ^ 128`. -/
theorem mulXNat_lt {n : ℕ} (h : n < 2 ^ 128) : mulXNat n < 2 ^ 128 := by
  refine Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) ?_
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- A word with one set bit is a power of `X`. -/
theorem ofNat_two_pow {k : ℕ} (hk : k < 128) : ofNat (2 ^ k) = X ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 ^ k < 2 ^ 127 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ' (2 : ℕ), pow_succ' X, ← ih (by omega), X_mul_ofNat_of_lt h1]

/-- The low `k ≤ 128` bits of a number are the sum of the powers of `X` at its set bits below
`k`. The induction behind `ofNat_eq_sum`. -/
theorem ofNat_mod_two_pow_eq_sum (n : ℕ) {k : ℕ} (hk : k ≤ 128) :
    ofNat (n % 2 ^ k) = ∑ i ∈ Finset.range k, if n.testBit i then X ^ i else 0 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [mod_two_pow_succ_eq_xor, ofNat_xor, ih (by omega), Finset.sum_range_succ]
    congr 1
    split
    · exact ofNat_two_pow (by omega)
    · rfl

/-- **A word is the sum of the powers of `X` at its set bits.** -/
theorem ofNat_eq_sum (n : ℕ) :
    ofNat n = ∑ i ∈ Finset.range 128, if n.testBit i then X ^ i else 0 := by
  rw [← ofNat_mod_two_pow_eq_sum n le_rfl, ofNat_mod]

/-! ## Coordinates in the monomial basis -/

/-- Coordinate `i` of a field element in the basis `1, X, …, X ^ 127`, as `0` or `1` in the
field: bit `i` of its word. -/
def coord (x : F128) (i : ℕ) : F128 := if (toNat x).testBit i then 1 else 0

/-- Coordinate `i < 128` of `ofNat n` is bit `i` of `n`. -/
theorem coord_ofNat (n : ℕ) {i : ℕ} (hi : i < 128) :
    coord (ofNat n) i = if n.testBit i then 1 else 0 := by
  rw [coord, toNat_ofNat, Nat.testBit_mod_two_pow]
  simp [hi]

/-- A coordinate is additive. -/
theorem coord_add (x y : F128) (i : ℕ) : coord (x + y) i = coord x i + coord y i := by
  simp only [coord, toNat_add, Nat.testBit_xor]
  cases (toNat x).testBit i <;> cases (toNat y).testBit i <;> simp [CharTwo.add_self_eq_zero]

@[simp] theorem coord_zero (i : ℕ) : coord 0 i = 0 := by
  simp [coord]

/-- A coordinate is `0` or `1`. -/
theorem coord_eq_zero_or_one (x : F128) (i : ℕ) : coord x i = 0 ∨ coord x i = 1 := by
  unfold coord
  split <;> simp

/-- Coordinate `i` as an additive map. -/
def coordHom (i : ℕ) : F128 →+ F128 where
  toFun x := coord x i
  map_zero' := coord_zero i
  map_add' x y := coord_add x y i

/-- The coordinates of a power of `X` below `128`. -/
theorem coord_X_pow {k : ℕ} (hk : k < 128) (i : ℕ) :
    coord (X ^ k) i = if i = k then 1 else 0 := by
  rw [← ofNat_two_pow hk, coord, toNat_ofNat_of_lt (Nat.pow_lt_pow_right (by norm_num) hk),
    Nat.testBit_two_pow]
  simp [eq_comm]

/-- **A field element is the sum of its coordinates times the powers of `X`.** -/
theorem sum_coord_mul (x : F128) : ∑ i ∈ Finset.range 128, coord x i * X ^ i = x := by
  conv_rhs => rw [← ofNat_toNat x, ofNat_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coord
  split <;> simp

/-! ## Multiplication on words -/

/-- One step of shift-and-add multiplication on the state `(x, y, acc)`: add `x` when the low bit
of `y` is set, multiply `x` by `X`, shift `y` right. -/
def mulStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (mulXNat s.1, s.2.1 >>> 1, if s.2.1 % 2 = 1 then s.2.2 ^^^ s.1 else s.2.2)

/-- Multiplication on words: 128 steps of shift-and-add. The bits of `b` above 128 are ignored. -/
def mulNat (a b : ℕ) : ℕ := (mulStep^[128] (a, b, 0)).2.2

/-- The invariant of shift-and-add. After `k ≤ 128` steps from `(a, b, 0)` with `a < 2 ^ 128`,
the state is `(x, b >>> k, acc)` with both words below `2 ^ 128`, `x = X ^ k * a` and
`acc = a * (b % 2 ^ k)` in the field. -/
theorem mulStep_iterate {a : ℕ} (ha : a < 2 ^ 128) (b : ℕ) {k : ℕ} (hk : k ≤ 128) :
    ∃ x acc, mulStep^[k] (a, b, 0) = (x, b >>> k, acc) ∧ x < 2 ^ 128 ∧ acc < 2 ^ 128 ∧
      ofNat x = X ^ k * ofNat a ∧ ofNat acc = ofNat a * ofNat (b % 2 ^ k) := by
  induction k with
  | zero => exact ⟨a, 0, rfl, ha, by norm_num, by simp, by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨x, acc, hs, hx, hacc, hxv, haccv⟩ := ih (by omega)
    have hbit : (b >>> k % 2 = 1) ↔ b.testBit k = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]
    refine ⟨mulXNat x, if b >>> k % 2 = 1 then acc ^^^ x else acc, ?_, mulXNat_lt hx, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hs, mulStep, Nat.shiftRight_add]
    · split
      · exact Nat.xor_lt_two_pow hacc hx
      · exact hacc
    · rw [← X_mul_ofNat hx, hxv, pow_succ', mul_assoc]
    · rw [mod_two_pow_succ_eq_xor, ofNat_xor, mul_add, ← haccv]
      by_cases hb : b.testBit k = true
      · simp only [hbit.mpr hb, hb, ite_true, ofNat_xor, hxv, ofNat_two_pow (show k < 128 by omega),
          mul_comm]
      · have hb' : ¬ b >>> k % 2 = 1 := fun h => hb (hbit.mp h)
        simp [hb', hb]

/-- **Multiplication on words is multiplication in the field**, when the first word is below
`2 ^ 128`. -/
theorem ofNat_mulNat {a : ℕ} (ha : a < 2 ^ 128) (b : ℕ) :
    ofNat (mulNat a b) = ofNat a * ofNat b := by
  obtain ⟨x, acc, hs, -, -, -, haccv⟩ := mulStep_iterate ha b (le_refl 128)
  rw [mulNat, hs, haccv, ofNat_mod]

/-- Multiplication on words gives a word below `2 ^ 128` when the first word is. -/
theorem mulNat_lt {a : ℕ} (ha : a < 2 ^ 128) (b : ℕ) : mulNat a b < 2 ^ 128 := by
  obtain ⟨x, acc, hs, -, hacc, -, -⟩ := mulStep_iterate ha b (le_refl 128)
  rw [mulNat, hs]
  exact hacc

/-- **Multiplication in the field is multiplication on words.** -/
theorem toNat_mul (x y : F128) : toNat (x * y) = mulNat (toNat x) (toNat y) := by
  rw [← toNat_ofNat_of_lt (mulNat_lt (toNat_lt x) _), ofNat_mulNat (toNat_lt x), ofNat_toNat,
    ofNat_toNat]

/-- Multiplication by a power of `X` is repeated multiplication by `X` on words. -/
theorem ofNat_mulXNat_iterate {n : ℕ} (h : n < 2 ^ 128) (k : ℕ) :
    mulXNat^[k] n < 2 ^ 128 ∧ ofNat (mulXNat^[k] n) = X ^ k * ofNat n := by
  induction k with
  | zero => exact ⟨h, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨mulXNat_lt ih.1, by rw [← X_mul_ofNat ih.1, ih.2, pow_succ', mul_assoc]⟩

end PQZcash.Fields.F128

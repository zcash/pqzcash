module

public import PQZcash.Fields.Binary128

@[expose] public section

/-!
# A faster product for the 128-bit binary field

CompPoly's product of the field with `2 ^ 128` elements goes over the 128 bits of a factor, one
after another, on bit vectors of 256 bits. Under Lean's interpreter that is about a tenth of a
millisecond, and a reduction of Hinoki's verifier takes more than a million products.

`F128.mulFast` is the same product, computed over natural numbers: the carry-less product takes
the first factor four bits at a time, against a table of the 16 multiples of the second, and the
reduction modulo `X ^ 128 + X ^ 7 + X ^ 2 + X + 1` is two folds of the high half. It is about
five times as fast. `F128.mulFast_eq` proves that it is the product of the field.

The proof is by CompPoly's `clMulNat`, the carry-less product over the bits of a natural number:
the product by nibbles is that product (`clmulNibbles_eq`), that product is the carry-less
product of the bit vectors (`toNat_clMul`), and the two folds are CompPoly's reduction
(`toNat_reduce_clMul`).

`fieldOfNat` is the element whose bits are those of an integer, which is how the Rust and the
files of Hinoki write a constant of the field.
-/

namespace PQZcash.Fields

/-- The element of the field whose bits are those of an integer: bit `i` is the coefficient of
`X ^ i` (`F128::from_bits`). -/
def fieldOfNat (n : ℕ) : F128 := BF128Ghash.ofBitVec (BitVec.ofNat 128 n)

end PQZcash.Fields

namespace PQZcash.Fields.F128

open BF128Ghash BinaryField

/-! ## The carry-less product, by nibbles -/

/-- One more bit of the first factor adds the second factor at that bit's place, if the bit is
set. -/
theorem clMulNat_succ (a b n : ℕ) :
    clMulNat a b (n + 1)
      = if a.testBit n then clMulNat a b n ^^^ (b <<< n) else clMulNat a b n := rfl

/-- The product over `m + n` bits of the first factor is the product over its first `m` bits,
and the product over the next `n` bits at their place. -/
theorem clMulNat_add (a b m n : ℕ) :
    clMulNat a b (m + n) = clMulNat a b m ^^^ (clMulNat (a >>> m) b n <<< m) := by
  induction n with
  | zero => simp [clMulNat]
  | succ n ih =>
    rw [← Nat.add_assoc, clMulNat_succ, clMulNat_succ, ih, Nat.testBit_shiftRight]
    split
    · rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.xor_assoc, Nat.add_comm n m]
    · rfl

/-- The product over `n` bits of the first factor takes nothing else of it. -/
theorem clMulNat_congr {a a' : ℕ} (b : ℕ) {n : ℕ} (h : ∀ i < n, a.testBit i = a'.testBit i) :
    clMulNat a b n = clMulNat a' b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clMulNat_succ, clMulNat_succ, h n (Nat.lt_succ_self n),
      ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- The 16 carry-less multiples of `b` by an integer of four bits. -/
def nibbleTable (b : ℕ) : Array ℕ :=
  let b1 := b <<< 1
  let b2 := b <<< 2
  let b3 := b <<< 3
  #[0, b, b1, b1 ^^^ b, b2, b2 ^^^ b, b2 ^^^ b1, b2 ^^^ b1 ^^^ b, b3, b3 ^^^ b, b3 ^^^ b1,
    b3 ^^^ b1 ^^^ b, b3 ^^^ b2, b3 ^^^ b2 ^^^ b, b3 ^^^ b2 ^^^ b1, b3 ^^^ b2 ^^^ b1 ^^^ b]

/-- Entry `v` of the table is the carry-less product of `v` and `b`. -/
theorem nibbleTable_getD (b : ℕ) {v : ℕ} (hv : v < 16) :
    (nibbleTable b).getD v 0 = clMulNat v b 4 := by
  interval_cases v <;>
    simp [nibbleTable, clMulNat, Nat.testBit, Nat.xor_comm, Nat.xor_assoc]

/-- The carry-less product of the low `nibbles` nibbles of `a` with the factor that `table` is
for: the low nibble's multiple, and the product of the rest four bits up. -/
def clmulNibbles (table : Array ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | nibbles + 1, a => table.getD (a % 16) 0 ^^^ (clmulNibbles table nibbles (a / 16) <<< 4)

/-- **The product by nibbles is the carry-less product**, over the bits of that many nibbles. -/
theorem clmulNibbles_eq (b nibbles a : ℕ) :
    clmulNibbles (nibbleTable b) nibbles a = clMulNat a b (4 * nibbles) := by
  induction nibbles generalizing a with
  | zero => rfl
  | succ nibbles ih =>
    rw [clmulNibbles, ih, nibbleTable_getD b (Nat.mod_lt _ (by decide)),
      show 4 * (nibbles + 1) = 4 + 4 * nibbles by ring, clMulNat_add]
    congr 1
    · refine clMulNat_congr b fun i hi => ?_
      rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
      simp [hi]
    · rw [Nat.shiftRight_eq_div_pow]

/-! ## The reduction -/

/-- The carry-less product with `X ^ 7 + X ^ 2 + X + 1`, which `X ^ 128` is modulo the field's
polynomial. -/
def timesTail (h : ℕ) : ℕ := h ^^^ (h <<< 1) ^^^ (h <<< 2) ^^^ (h <<< 7)

/-- The product with the tail is additive. -/
theorem timesTail_xor (x y : ℕ) : timesTail (x ^^^ y) = timesTail x ^^^ timesTail y := by
  simp only [timesTail, Nat.shiftLeft_xor_distrib]
  ac_rfl

/-- The product with the tail commutes with a shift. -/
theorem timesTail_shiftLeft (x n : ℕ) : timesTail (x <<< n) = timesTail x <<< n := by
  simp only [timesTail, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm]

/-- One more low bit of an integer: the bits below it, and the bit itself. -/
theorem mod_two_pow_succ_xor (h n : ℕ) :
    h % 2 ^ (n + 1) = (h % 2 ^ n) ^^^ (if h.testBit n then 2 ^ n else 0) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hbit : h.testBit n
  · rw [ite_eq_left hbit, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy i n with hi | hi | hi
    · simp [hi, Nat.lt_succ_of_lt hi, Nat.ne_of_gt hi]
    · subst hi
      simp [hbit]
    · have : ¬ i < n + 1 := by omega
      have : ¬ i < n := by omega
      simp [*, Nat.ne_of_lt hi]
  · rw [ite_eq_right hbit, Nat.zero_testBit]
    rcases Nat.lt_trichotomy i n with hi | hi | hi
    · simp [hi, Nat.lt_succ_of_lt hi]
    · subst hi
      simp [hbit]
    · have : ¬ i < n + 1 := by omega
      have : ¬ i < n := by omega
      simp [*]

/-- The carry-less product of the low `n` bits of `h` with 135, which is the tail as an integer,
is the product with the tail. -/
theorem clMulNat_tail (h n : ℕ) : clMulNat h 135 n = timesTail (h % 2 ^ n) := by
  induction n with
  | zero => simp [clMulNat, timesTail, Nat.mod_one]
  | succ n ih =>
    rw [clMulNat_succ, ih, mod_two_pow_succ_xor, timesTail_xor]
    split
    · congr 1
      rw [show (2 : ℕ) ^ n = 1 <<< n by simp [Nat.shiftLeft_eq], timesTail_shiftLeft]
      rfl
    · simp [timesTail]

/-- One fold: the high half times the tail, and the low half (`fold_step`). -/
def foldNat (p : ℕ) : ℕ := timesTail (p >>> 128) ^^^ (p % 2 ^ 128)

/-- The reduction of a carry-less product: two folds, and the low half (`reduce_clMul`). -/
def reduceNat (p : ℕ) : ℕ := foldNat (foldNat p) % 2 ^ 128

/-! ## The bit vectors -/

/-- A carry-less product over `n` bits with a factor of `k` bits has at most `k + n` bits. -/
theorem clMulNat_lt (a : ℕ) {b k : ℕ} (hb : b < 2 ^ k) (n : ℕ) : clMulNat a b n < 2 ^ (k + n) := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    have hprev : clMulNat a b n < 2 ^ (k + (n + 1)) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    rw [clMulNat_succ]
    split
    · refine Nat.xor_lt_two_pow hprev ?_
      rw [Nat.shiftLeft_eq]
      calc b * 2 ^ n < 2 ^ k * 2 ^ n := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
        _ = 2 ^ (k + n) := (Nat.pow_add 2 k n).symm
        _ ≤ 2 ^ (k + (n + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    · exact hprev

/-- The carry-less product over natural numbers, as a bit vector, is a sum over the set bits of
the first factor. CompPoly has this with its checkers, where it is private. -/
theorem ofNat_clMulNat (a b : ℕ) : ∀ n,
    (BitVec.ofNat 256 (clMulNat a b n) : B256) =
      (Finset.range n).fold BitVec.xor 0
        (fun i => if a.testBit i then ((BitVec.ofNat 256 b : B256) <<< i) else 0)
  | 0 => by simp [clMulNat]
  | n + 1 => by
    have hxor : ∀ x y : ℕ, (BitVec.ofNat 256 (x ^^^ y) : B256)
        = (BitVec.ofNat 256 x : B256) ^^^ (BitVec.ofNat 256 y : B256) := by
      intro x y
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.xor_mod_two_pow]
    have hshift : ∀ x s : ℕ, (BitVec.ofNat 256 (x <<< s) : B256)
        = ((BitVec.ofNat 256 x : B256) <<< s) := by
      intro x s
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_mul_mod]
    rw [Finset.range_add_one, Finset.fold_insert (by simp), clMulNat_succ]
    by_cases hbit : a.testBit n
    · simp [hbit, hxor, hshift, ofNat_clMulNat a b n, BitVec.xor_comm]
    · simp [hbit, ofNat_clMulNat a b n]

/-- **CompPoly's carry-less product of two bit vectors is the one of their integers.** -/
theorem toNat_clMul (a b : B128) : (clMul a b).toNat = clMulNat a.toNat b.toNat 128 := by
  have hfold : clMul a b =
      (Finset.range 128).fold BitVec.xor 0
        (fun i => if a.toNat.testBit i then (to256 b) <<< i else 0) := by
    rw [clMul_unfold, fold_range_xor_eq_foldl]
    rfl
  have hb : (BitVec.ofNat 256 b.toNat : B256) = to256 b := by
    apply BitVec.eq_of_toNat_eq
    rw [to256_toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt (by decide))
  have hofNat : (BitVec.ofNat 256 (clMulNat a.toNat b.toNat 128) : B256) = clMul a b := by
    rw [ofNat_clMulNat, hfold, hb]
  rw [← hofNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (clMulNat_lt a.toNat b.isLt 128)

/-- A fold of CompPoly's reduction is the fold over natural numbers. -/
theorem toNat_fold_step (p : B256) : (fold_step p).toNat = foldNat p.toNat := by
  have hbound : p.toNat >>> 128 < 2 ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul p.isLt
  have hhigh : (p.extractLsb 255 128).toNat = p.toNat >>> 128 := by
    rw [BitVec.extractLsb_toNat]
    exact Nat.mod_eq_of_lt hbound
  have hlow : (p.extractLsb 127 0).toNat = p.toNat % 2 ^ 128 := by
    rw [BitVec.extractLsb_toNat, Nat.shiftRight_zero]
  show (clMul (p.extractLsb 255 128) R_val ^^^ to256 (p.extractLsb 127 0)).toNat = _
  rw [BitVec.toNat_xor, toNat_clMul, to256_toNat, hhigh, hlow, show R_val.toNat = 135 from rfl,
    clMulNat_tail, foldNat, Nat.mod_eq_of_lt hbound]

/-- **CompPoly's reduction is the reduction over natural numbers.** -/
theorem toNat_reduce_clMul (p : B256) : (reduce_clMul p).toNat = reduceNat p.toNat := by
  show ((fold_step (fold_step p)).extractLsb 127 0).toNat = _
  rw [BitVec.extractLsb_toNat, Nat.shiftRight_zero, toNat_fold_step, toNat_fold_step, reduceNat]

/-! ## The product -/

/-- **The product of the field, computed over natural numbers**: the carry-less product of the
two words by the nibbles of the first, reduced. -/
def mulFast (x y : F128) : F128 :=
  ofBitVec (BitVec.ofNat 128
    (reduceNat (clmulNibbles (nibbleTable y.toBitVec.toNat) 32 x.toBitVec.toNat)))

/-- **`mulFast` is the product of the field.** -/
theorem mulFast_eq (x y : F128) : mulFast x y = x * y := by
  apply ConcreteBF128Ghash.ext
  apply BitVec.eq_of_toNat_eq
  rw [toBitVec_mul, toNat_reduce_clMul, toNat_clMul, mulFast, toBitVec_ofBitVec,
    BitVec.toNat_ofNat, clmulNibbles_eq]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- `mulFast` and the product of the field are one function. -/
theorem mulFast_eq_mul : mulFast = fun x y : F128 => x * y :=
  funext fun x => funext fun y => mulFast_eq x y

/-! ## Small cases

The product of the test of `PQZcash/Fields/Binary128.lean`, which pins the reduction, and a
product of two full words against the field's own. The kernel checks them. -/

/-- `X ^ 127 * X = X ^ 7 + X ^ 2 + X + 1`. -/
example : mulFast (ofBitVec (1 <<< 127)) (ofBitVec 2) = ofBitVec 0x87 := by decide +kernel

/-- Two words with bits throughout. -/
example :
    mulFast (ofBitVec 0x123456789abcdef0fedcba9876543211)
        (ofBitVec 0x0f1e2d3c4b5a69788796a5b4c3d2e1f1)
      = ofBitVec 0x123456789abcdef0fedcba9876543211
        * ofBitVec 0x0f1e2d3c4b5a69788796a5b4c3d2e1f1 := by
  decide +kernel

end PQZcash.Fields.F128

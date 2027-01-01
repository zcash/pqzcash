module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# A power modulo a number, by squaring

`powMod64 base exponent modulus` is `base ^ exponent % modulus` for an exponent below `2 ^ 64`,
computed over the 64 bits of the exponent, so that the kernel can evaluate it for a large
exponent. `powMod64_eq` proves that it is that power, and `natCast_pow_eq_one_iff` reads it as a
power of the integers modulo the number.

Hinoki's test of primality takes its powers this way (`PQZcash/Hinoki/Bitz.lean`), and so does
the certificate that a factor of `2 ^ 128 - 1` is prime
(`PQZcash/Fields/Binary128/Generator.lean`).
-/

namespace PQZcash.Fields

/-- A power in the middle of its computation by squaring: the power so far, and the square that
the next bit of the exponent takes. -/
structure Squaring where
  /-- The power so far. -/
  power : ℕ
  /-- The base, squared once for each bit so far. -/
  square : ℕ

/-- `base ^ exponent` modulo `modulus`, for an exponent below `2 ^ 64`: by squaring, over the 64
bits of the exponent. -/
def powMod64 (base exponent modulus : ℕ) : ℕ :=
  ((List.range 64).foldl
    (fun (s : Squaring) bit =>
      { power := if exponent.testBit bit then s.power * s.square % modulus else s.power
        square := s.square * s.square % modulus })
    { power := 1 % modulus, square := base % modulus }).power

/-- What `powMod64` carries after `k` bits of the exponent: the power to the exponent's low `k`
bits, and the base squared `k` times. -/
theorem powMod64_fold (base exponent modulus k : ℕ) :
    (List.range k).foldl
        (fun (s : Squaring) bit =>
          { power := if exponent.testBit bit then s.power * s.square % modulus else s.power
            square := s.square * s.square % modulus })
        { power := 1 % modulus, square := base % modulus }
      = { power := base ^ (exponent % 2 ^ k) % modulus, square := base ^ 2 ^ k % modulus } := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Squaring.mk.injEq]
    constructor
    · rw [Nat.mod_pow_succ, ← Nat.toNat_testBit]
      cases exponent.testBit k with
      | false => simp
      | true =>
        simp only [Bool.toNat_true, Nat.mul_one, ↓reduceIte, Nat.pow_add]
        rw [← Nat.mul_mod]
    · rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']

/-- **`powMod64` is the power modulo the number**, for an exponent below `2 ^ 64`. -/
theorem powMod64_eq (base : ℕ) {exponent : ℕ} (h : exponent < 2 ^ 64) (modulus : ℕ) :
    powMod64 base exponent modulus = base ^ exponent % modulus := by
  rw [powMod64, powMod64_fold, Nat.mod_eq_of_lt h]

/-- A power of an integer modulo `p` is 1 exactly if `powMod64` computes 1 modulo `p`. So the kernel
can decide a power of the integers modulo a number, for an exponent below `2 ^ 64`. -/
theorem natCast_pow_eq_one_iff (a : ℕ) {e : ℕ} (he : e < 2 ^ 64) (p : ℕ) :
    ((a : ZMod p) ^ e = 1) ↔ powMod64 a e p = 1 % p := by
  rw [powMod64_eq a he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
    ZMod.natCast_eq_natCast_iff']

end PQZcash.Fields

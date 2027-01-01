module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime
public import PQZcash.Fields.Binary128.Product
public import PQZcash.Fields.PowMod

@[expose] public section

/-!
# The generator of the 128-bit binary field

Hinoki's BitZ reduction encodes an integer `e` as the field element `X ^ e`, and a sum of
integers as a product. That needs `X` to generate the multiplicative group of the field, which
has `2 ^ 128 - 1` elements: then `X ^ a = X ^ b` exactly if `a` and `b` agree modulo
`2 ^ 128 - 1`.

`F128.orderOf_generator` proves it. The order of the group is
`3 * 5 * 17 * 257 * 641 * 65537 * 274177 * 6700417 * 67280421310721`, and `X` to the order over
each of the nine primes is not 1. The Rust tests the same nine powers (`integer_image_generator`
in `halo2_proofs/src/plonk/hinoki/pcs/bitz/integer_folds.rs`).

The kernel computes those powers with `F128.powFast`, by squaring with `F128.mulFast`, which is
proved to be the power of the field (`F128.powFast_eq`). The largest of the nine factors is too
large to be found prime by trial division, so `prime_67280421310721` has a certificate: 3 has
the order `67280421310720` modulo it (Lucas, as Mathlib has it in `lucas_primality`).
-/

namespace PQZcash.Fields

/-- The largest prime factor of `2 ^ 128 - 1` is prime: 3 to the power `p - 1` is 1 modulo it,
and 3 to `(p - 1) / q` is not, for each of the five primes `q` that divide
`p - 1 = 2 ^ 8 * 5 * 47 * 373 * 2998279`. -/
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  have h2998279 : Nat.Prime 2998279 := by norm_num
  refine lucas_primality _ ((3 : ℕ) : ZMod 67280421310721) ?_ ?_
  · rw [natCast_pow_eq_one_iff 3 (by norm_num)]
    decide +kernel
  · intro q hq hdvd
    have hfact : (67280421310721 - 1 : ℕ) = 2 ^ 8 * 5 * 47 * 373 * 2998279 := by norm_num
    rw [hfact] at hdvd
    have hcases : q = 2 ∨ q = 5 ∨ q = 47 ∨ q = 373 ∨ q = 2998279 := by
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
                (hq.dvd_of_dvd_pow h))
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h2998279).mp h))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [show (67280421310721 - 1) / 2 = 33640210655360 by norm_num, Ne,
        natCast_pow_eq_one_iff 3 (by norm_num)]
      decide +kernel
    · rw [show (67280421310721 - 1) / 5 = 13456084262144 by norm_num, Ne,
        natCast_pow_eq_one_iff 3 (by norm_num)]
      decide +kernel
    · rw [show (67280421310721 - 1) / 47 = 1431498325760 by norm_num, Ne,
        natCast_pow_eq_one_iff 3 (by norm_num)]
      decide +kernel
    · rw [show (67280421310721 - 1) / 373 = 180376464640 by norm_num, Ne,
        natCast_pow_eq_one_iff 3 (by norm_num)]
      decide +kernel
    · rw [show (67280421310721 - 1) / 2998279 = 22439680 by norm_num, Ne,
        natCast_pow_eq_one_iff 3 (by norm_num)]
      decide +kernel

namespace F128

open BF128Ghash

/-- The generator of the multiplicative group: the polynomial `X` (`F::from_bits(2)`). -/
def generator : F128 := ofBitVec 2

/-- A power in the field in the middle of its computation by squaring: the power so far, and the
square that the next bit of the exponent takes. -/
structure Squaring where
  /-- The power so far. -/
  power : F128
  /-- The base, squared once for each bit so far. -/
  square : F128

/-- `x ^ e` for an exponent below `2 ^ 128`: by squaring with `mulFast`, over the 128 bits of the
exponent, so that the kernel can evaluate it. -/
def powFast (x : F128) (e : ℕ) : F128 :=
  ((List.range 128).foldl
    (fun (s : Squaring) bit =>
      { power := if e.testBit bit then mulFast s.power s.square else s.power
        square := mulFast s.square s.square })
    { power := 1, square := x }).power

/-- What `powFast` carries after `k` bits of the exponent: the power to the exponent's low `k`
bits, and the base squared `k` times. -/
theorem powFast_fold (x : F128) (e k : ℕ) :
    (List.range k).foldl
        (fun (s : Squaring) bit =>
          { power := if e.testBit bit then mulFast s.power s.square else s.power
            square := mulFast s.square s.square })
        { power := 1, square := x }
      = { power := x ^ (e % 2 ^ k), square := x ^ 2 ^ k } := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Squaring.mk.injEq, mulFast_eq]
    constructor
    · rw [Nat.mod_pow_succ, ← Nat.toNat_testBit]
      cases e.testBit k with
      | false => simp
      | true => simp [pow_add]
    · rw [← pow_add, ← two_mul, ← pow_succ']

/-- **`powFast` is the power of the field**, for an exponent below `2 ^ 128`. -/
theorem powFast_eq (x : F128) {e : ℕ} (h : e < 2 ^ 128) : powFast x e = x ^ e := by
  rw [powFast, powFast_fold, Nat.mod_eq_of_lt h]

/-- Squaring `k` times is the power `2 ^ k`. -/
theorem iterate_square (b : F128) (k : ℕ) : (fun x : F128 => x * x)^[k] b = b ^ 2 ^ k := by
  induction k generalizing b with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, ← pow_two, ← pow_mul, pow_succ']

/-- The generator to the order of the group is 1, as every element of the group is. -/
theorem generator_pow_card_sub_one : generator ^ (2 ^ 128 - 1) = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one generator (by decide +kernel)
  rwa [F128.card] at h

/-- **`X` generates the multiplicative group of the field**: its order is `2 ^ 128 - 1`. So two
powers of it are the same element exactly if their exponents agree modulo `2 ^ 128 - 1`. -/
theorem orderOf_generator : orderOf generator = 2 ^ 128 - 1 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) generator_pow_card_sub_one ?_
  intro p hp hdvd
  have hfact : (2 ^ 128 - 1 : ℕ)
      = 3 * 5 * 17 * 257 * 641 * 65537 * 274177 * 6700417 * 67280421310721 := by norm_num
  rw [hfact] at hdvd
  have hcases : p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 641 ∨ p = 65537 ∨ p = 274177
      ∨ p = 6700417 ∨ p = 67280421310721 := by
    have heq : ∀ {q : ℕ}, q.Prime → p ∣ q → p = q := fun hq h =>
      (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
              · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
                · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
                  · exact Or.inl (heq (by norm_num) h)
                  · exact Or.inr (Or.inl (heq (by norm_num) h))
                · exact Or.inr (Or.inr (Or.inl (heq (by norm_num) h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (heq (by norm_num) h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq (by norm_num) h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq (by norm_num) h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (heq (by norm_num) h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (heq (by norm_num) h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (heq prime_67280421310721 h))))))))
  have hlt : ∀ q : ℕ, (2 ^ 128 - 1) / q < 2 ^ 128 := fun q =>
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [← powFast_eq _ (hlt _)]
    decide +kernel

/-- Two powers of the generator are the same element exactly if their exponents agree modulo
`2 ^ 128 - 1`. -/
theorem generator_pow_eq_pow_iff {a b : ℕ} :
    generator ^ a = generator ^ b ↔ a ≡ b [MOD 2 ^ 128 - 1] := by
  have hne : generator ≠ 0 := by decide +kernel
  have horder : orderOf (Units.mk0 generator hne) = 2 ^ 128 - 1 := by
    rw [← orderOf_units, Units.val_mk0, orderOf_generator]
  rw [← horder, ← pow_eq_pow_iff_modEq, ← Units.val_inj, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_mk0]

end F128

end PQZcash.Fields

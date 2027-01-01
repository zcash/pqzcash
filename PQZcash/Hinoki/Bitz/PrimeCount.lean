module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.Primorial

@[expose] public section

/-!
# The BitZ reduction: how many primes there are between `2 ^ 63` and `2 ^ 64`

A candidate for a prime of the reduction is an odd integer from `2 ^ 63` up to `2 ^ 64`, and
the reduction samples candidates until one is prime (`Bitz.prime` in
`PQZcash/Hinoki/Bitz.lean`). How often it samples depends on how many primes that range has.
This file proves a lower bound on their number: at least `2 ^ 62 / 49`, which is one candidate
in 49 (`card_primes_ge`).

## The argument

It is the count in Erdős's proof of Bertrand's postulate, as
`Mathlib/NumberTheory/Bertrand.lean` has it, kept as a count where that proof needs one prime
only. Write `n` for `2 ^ 63`. The central binomial coefficient of `n` is more than `4 ^ n / n`.
It is the product of the powers of the primes up to `2 * n` that divide it, and each such power
is at most `2 * n`:

* the primes up to the square root of `2 * n`, of which there are at most `2 ^ 32`, give at
  most `(2 * n) ^ 2 ^ 32`;
* a larger prime up to `2 * n / 3` divides it once at most, and the product of all primes up
  to `2 * n / 3` is at most `4 ^ (2 * n / 3)`;
* a prime above `2 * n / 3` and up to `n` does not divide it;
* a prime above `n` gives at most `2 * n`.

So `4 ^ n` is less than `n * (2 * n) ^ 2 ^ 32 * 4 ^ (2 * n / 3)` times `2 * n` to the number of
primes above `n` (`centralBinom_le_mul_pow`). All of these are powers of two, and their
exponents give the count (`two_mul_two_pow_lt`): 64 times the number of primes is more than
`2 ^ 64 - 2 * (2 ^ 64 / 3) - 2 ^ 38 - 63`, which is more than 64 times `2 ^ 62 / 49`.

## What is proved, and what is not

Proved: the bound, with no hypothesis. The true number is 209,366,672,181,778,359, which is
more than one candidate in 23 (the entries 63 and 64 of the b-file of
[OEIS A007053](https://oeis.org/A007053), "Number of primes <= 2^n", as read on 2026-12-27).
That count is not reproduced: the argument here loses a factor near 2.2, and one candidate in
48 is already more than it gives.
-/

namespace PQZcash.Hinoki.Bitz

open Finset

/-- **The primes up to two thirds of `n` give little of the central binomial coefficient of
`n`**: the product of their powers that divide it is at most
`(2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)`. A prime up to the square root of `2 * n` gives at
most `2 * n`, and a larger one divides the coefficient once at most, so those give at most the
product of all primes up to `2 * n / 3`. -/
theorem prod_small_primes_le {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ (range (2 * n / 3 + 1)).filter Nat.Prime, p ^ (Nat.centralBinom n).factorization p
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  rw [← prod_filter_mul_prod_filter_not _ (· ≤ Nat.sqrt (2 * n))]
  refine Nat.mul_le_mul ?_ ?_
  · -- The primes up to the square root: each power is at most `2 * n`.
    refine (prod_le_pow_card _ _ (2 * n) fun p _ =>
      Nat.pow_factorization_choose_le (by omega)).trans ?_
    refine Nat.pow_le_pow_right (by omega) ((card_le_card fun p hp => ?_).trans_eq
      (by rw [Nat.card_Icc, Nat.add_sub_cancel] : (Icc 1 (Nat.sqrt (2 * n))).card = _))
    rw [mem_filter, mem_filter] at hp
    exact mem_Icc.mpr ⟨hp.1.2.one_lt.le, hp.2⟩
  · -- The larger ones: each divides once at most, and the primorial bounds their product.
    refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (prod_le_prod fun p hp => ?_).trans
      (prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ =>
        (mem_filter.mp hp).2.one_lt.le)
    rw [mem_filter, mem_filter] at hp
    exact (Nat.pow_le_pow_right hp.1.2.pos
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp.2)))).trans_eq (pow_one p)

/-- **The central binomial coefficient of `n` is small if few primes are above `n`**: it is at
most `(2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)` times `2 * n` to the number of primes above `n`
and up to `2 * n`. The first two factors are for the primes up to `2 * n / 3`
(`prod_small_primes_le`), and no prime from there up to `n` divides the coefficient. -/
theorem centralBinom_le_mul_pow {n : ℕ} (hn : 2 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
      * (2 * n) ^ ((Ioc n (2 * n)).filter Nat.Prime).card := by
  -- The coefficient is the product of its prime powers, over the primes up to `2 * n`.
  have hprod : ∏ p ∈ (range (2 * n + 1)).filter Nat.Prime,
      p ^ (Nat.centralBinom n).factorization p = Nat.centralBinom n := by
    refine (prod_filter_of_ne fun p _ hne => ?_).trans
      (Nat.prod_pow_factorization_centralBinom n)
    by_contra hp
    exact hne (by rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
  rw [← hprod, ← prod_filter_mul_prod_filter_not _ (· ≤ n)]
  refine Nat.mul_le_mul ?_ ?_
  · -- The primes up to `n`: those above `2 * n / 3` do not divide the coefficient.
    refine le_trans (le_of_eq ?_) (prod_small_primes_le (by omega : 0 < n))
    symm
    refine prod_subset (fun p hp => ?_) fun p hp hnot => ?_
    · rw [mem_filter, mem_range] at hp
      rw [mem_filter, mem_filter, mem_range]
      exact ⟨⟨by omega, hp.2⟩, by omega⟩
    · rw [mem_filter, mem_filter] at hp
      rw [mem_filter, mem_range, not_and] at hnot
      have hlarge : ¬p < 2 * n / 3 + 1 := fun h => hnot h hp.1.2
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.2 (by omega),
        pow_zero]
  · -- The primes above `n`: each power is at most `2 * n`.
    refine (prod_le_pow_card _ _ (2 * n) fun p _ =>
      Nat.pow_factorization_choose_le (by omega)).trans ?_
    refine Nat.pow_le_pow_right (by omega) (card_le_card fun p hp => ?_)
    rw [mem_filter, mem_filter, mem_range] at hp
    rw [mem_filter, mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hp.1.2⟩

/-- **The primes between a power of two and the next, as an inequality of exponents.** For `n`
the power `2 ^ k`: `2 * n` is less than `k`, and `k + 1` times the square root of `2 * n`, and
twice `2 * n / 3`, and `k + 1` times the number of primes above `n` and up to `2 * n`. These
are the exponents of two in `4 ^ n < n * centralBinom n` with the bound of
`centralBinom_le_mul_pow` for the coefficient. -/
theorem two_mul_two_pow_lt {k : ℕ} (hk : 2 ≤ k) :
    2 * 2 ^ k < k + ((k + 1) * Nat.sqrt (2 * 2 ^ k) + 2 * (2 * 2 ^ k / 3)
      + (k + 1) * ((Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime).card) := by
  have hfour : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h := (Nat.four_pow_lt_mul_centralBinom (2 ^ k) hfour).trans_le
    (Nat.mul_le_mul_left _ (centralBinom_le_mul_pow (by omega : 2 < 2 ^ k)))
  have hdouble : 2 * 2 ^ k = 2 ^ (k + 1) := (pow_succ' 2 k).symm
  rw [hdouble] at h
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add, ← pow_add] at h
  have hlt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h
  rw [← hdouble] at hlt
  exact hlt

/-- **There are at least `2 ^ 62 / 49` primes from `2 ^ 63` up to `2 ^ 64`**, which is one in
49 of the `2 ^ 62` odd integers there. It is `two_mul_two_pow_lt` at `2 ^ 63`: the square root
of `2 ^ 64` is `2 ^ 32`, and `2 ^ 64` is not prime. -/
theorem card_primes_ge :
    2 ^ 62 / 49 ≤ ((Ico (2 ^ 63) (2 ^ 64)).filter Nat.Prime).card := by
  have h := two_mul_two_pow_lt (k := 63) (by norm_num)
  have hsqrt : Nat.sqrt (2 * 2 ^ 63) = 2 ^ 32 := by
    rw [show 2 * 2 ^ 63 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.sqrt_eq]
  have hcard : ((Ioc (2 ^ 63) (2 * 2 ^ 63)).filter Nat.Prime).card
      ≤ ((Ico (2 ^ 63) (2 ^ 64)).filter Nat.Prime).card := by
    refine card_le_card fun p hp => ?_
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_filter, mem_Ico]
    have hodd := hp.2.eq_two_or_odd
    exact ⟨by omega, hp.2⟩
  rw [hsqrt] at h
  omega

end PQZcash.Hinoki.Bitz

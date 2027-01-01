module

public import Mathlib.FieldTheory.Finite.Basic
public import PQZcash.Hinoki.Bitz

@[expose] public section

/-!
# The BitZ reduction: its test of primality

The reduction samples three primes, and takes a candidate by the test of the Rust: trial
division by the primes up to 37, and then Miller–Rabin on seven bases (`Bitz.isPrime` in
`PQZcash/Hinoki/Bitz.lean`).

* The test takes every prime below `2 ^ 64` (`isPrime_of_prime`). So a candidate that is prime
  is never passed over, and the bound on the candidates of a prime (`Bitz.primeAttempts`) is met
  only if that many candidates in a row are not new primes.
* An integer from `2 ^ 63` to `2 ^ 64` that the test takes is odd and is a strong probable prime
  to each of the seven bases (`strongProbablePrime_of_isPrime`, with `StrongProbablePrime`). So
  the model's test is the test that the bases are a record of.
* That such an integer is prime is not proved: it is the hypothesis `BasesSuffice`, a statement
  about integers that names nothing of the model. With it, what the test takes from `2 ^ 63` on
  is prime (`prime_of_isPrime`), and the three primes of an accepted exchange are primes
  (`prime_of_exchange`).

## The hypothesis

The seven bases are a record of Jim Sinclair's, listed as a test for every integer below
`2 ^ 64` at least (Izykowski, [Deterministic variants of the Miller-Rabin primality
test](https://miller-rabin.appspot.com/), the record for 7 bases). That list says that some of
its results depend on the list of the pseudoprimes to the base 2 below `2 ^ 64` that Jan Feitsma
computed and William Galway arranged and edited. Nothing of that computation is reproduced here.
The hypothesis asks the record only from `2 ^ 63` on, where the reduction's primes are, and
there no base is a multiple of the integer.
-/

namespace PQZcash.Hinoki.Bitz

open PQZcash.Fields PQZcash.Hinoki.Step

/-- In a field, an element whose power `2 ^ s` is 1 is 1, or one of its powers `2 ^ i`, for an
`i` below `s`, is -1: the square roots of 1 are 1 and -1. -/
theorem eq_one_or_pow_two_pow_eq_neg_one {K : Type*} [Field K] (y : K) (s : ℕ)
    (h : y ^ 2 ^ s = 1) : y = 1 ∨ ∃ i < s, y ^ 2 ^ i = -1 := by
  induction s with
  | zero => exact Or.inl (by simpa using h)
  | succ s ih =>
    have hsquare : y ^ 2 ^ s * y ^ 2 ^ s = 1 := by
      rw [← pow_add, ← two_mul, ← pow_succ']
      exact h
    rcases mul_self_eq_one_iff.mp hsquare with hone | hminus
    · rcases ih hone with hy | ⟨i, hi, hpow⟩
      · exact Or.inl hy
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hpow⟩
    · exact Or.inr ⟨s, Nat.lt_succ_self s, hminus⟩

/-- **The test takes every prime below `2 ^ 64`.** A prime that the trial division meets is the
small prime itself. For another, Miller–Rabin passes on every base: by Fermat's theorem the
base to the power `n - 1` is 1 modulo `n`, and a square root of 1 modulo a prime is 1 or -1. -/
theorem isPrime_of_prime {n : ℕ} (hn : n.Prime) (hlt : n < 2 ^ 64) : isPrime n = true := by
  have : Fact n.Prime := ⟨hn⟩
  have htwo : ¬n < 2 := not_lt.mpr hn.two_le
  unfold isPrime
  simp only [htwo, ↓reduceIte]
  split
  · rename_i small hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hdvd : small ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using List.find?_some hfind)
    have hsmall : small ≠ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    rcases (Nat.dvd_prime hn).mp hdvd with h | h
    · exact absurd h hsmall
    · simp [h]
  · have hdecomp : (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ trailingZeros 64 (n - 1)
        = n - 1 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_mul_cancel (two_pow_trailingZeros_dvd 64 (n - 1))
    have hexponent : ∀ i ≤ trailingZeros 64 (n - 1),
        (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ i < 2 ^ 64 := by
      intro i hi
      have hle : (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ i ≤ n - 1 :=
        calc (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ i
            ≤ (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ trailingZeros 64 (n - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 0 < 2) hi)
          _ = n - 1 := hdecomp
      omega
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
    intro base _
    by_cases hbase : base % n = 0
    · exact Or.inl (Or.inl hbase)
    · have hne : (base : ZMod n) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => hbase (Nat.mod_eq_zero_of_dvd h)
      have hfermat : ((base : ZMod n) ^ ((n - 1) >>> trailingZeros 64 (n - 1)))
          ^ 2 ^ trailingZeros 64 (n - 1) = 1 := by
        rw [← pow_mul, hdecomp]
        exact ZMod.pow_card_sub_one_eq_one hne
      rcases eq_one_or_pow_two_pow_eq_neg_one _ _ hfermat with hone | ⟨i, hi, hminus⟩
      · refine Or.inl (Or.inr ?_)
        have hexp := hexponent 0 (Nat.zero_le _)
        rw [pow_zero, Nat.mul_one] at hexp
        have h := (natCast_pow_eq_one_iff base hexp n).mp hone
        rwa [Nat.mod_eq_of_lt hn.one_lt] at h
      · refine Or.inr ⟨i, hi, ?_⟩
        have hexp := hexponent i (Nat.le_of_lt hi)
        rw [powMod64_eq base hexp]
        have hcast : ((base ^ ((n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ i) : ℕ) : ZMod n)
            = ((n - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_pow, pow_mul, hminus, Nat.cast_sub hn.one_le, ZMod.natCast_self,
            Nat.cast_one, zero_sub]
        have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
        rwa [Nat.mod_eq_of_lt (Nat.sub_lt hn.pos Nat.one_pos)] at h

/-- Shifted right by its trailing zeros, a number that is not zero and has at most `bits` bits
is odd. -/
theorem shiftRight_trailingZeros_mod_two {bits m : ℕ} (hpos : 0 < m) (hlt : m < 2 ^ bits) :
    (m >>> trailingZeros bits m) % 2 = 1 := by
  induction bits generalizing m with
  | zero => omega
  | succ bits ih =>
    rw [trailingZeros]
    split
    · rename_i hodd
      simpa using hodd
    · rw [Nat.shiftRight_succ_inside]
      exact ih (by omega) (by omega)

/-- **A strong probable prime to a base**: with `n - 1 = d * 2 ^ s` for an odd `d`, the base to
the power `d` is 1 modulo `n`, or the base to the power `d * 2 ^ r` is `n - 1` modulo `n` for an
`r` below `s`. It is the condition of Miller–Rabin for one base, for an `n` above 1 that the
base is not a multiple of. -/
def StrongProbablePrime (n a : ℕ) : Prop :=
  ∃ s d : ℕ, d % 2 = 1 ∧ n - 1 = d * 2 ^ s
    ∧ (a ^ d % n = 1 ∨ ∃ r < s, a ^ (d * 2 ^ r) % n = n - 1)

/-- **That the seven bases are enough from `2 ^ 63` to `2 ^ 64`**: an odd integer there that is
a strong probable prime to each of the seven bases is prime. It is not proved here: it is a
published record that rests on a computation (the module docstring, `§ The hypothesis`). What
rests on it takes it as a hypothesis. -/
def BasesSuffice : Prop :=
  ∀ n : ℕ, 2 ^ 63 ≤ n → n < 2 ^ 64 → n % 2 = 1 →
    (∀ a ∈ [2, 325, 9375, 28178, 450775, 9780504, 1795265022], StrongProbablePrime n a) →
      n.Prime

/-- **What the test's acceptance says.** An integer from `2 ^ 63` to `2 ^ 64` that the test
takes is odd, and is a strong probable prime to each of the seven bases: the trial division
finds no small factor, no base is a multiple of the integer, and the powers of `Fields.powMod64`
are the powers modulo the integer. -/
theorem strongProbablePrime_of_isPrime {n : ℕ} (hlarge : 2 ^ 63 ≤ n) (hlt : n < 2 ^ 64)
    (h : isPrime n = true) :
    n % 2 = 1
      ∧ ∀ a ∈ [2, 325, 9375, 28178, 450775, 9780504, 1795265022], StrongProbablePrime n a := by
  have htwo : ¬n < 2 := by omega
  unfold isPrime at h
  simp only [htwo, ↓reduceIte] at h
  split at h
  · -- A small prime divides `n` and is `n`: there is none that large.
    rename_i small hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have heq : n = small := by simpa using h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  · rename_i hnone
    have hodd : n % 2 = 1 := by
      have hne := List.find?_eq_none.mp hnone 2 (by simp)
      simp only [beq_iff_eq] at hne
      omega
    refine ⟨hodd, fun a ha => ?_⟩
    have hdecomp : (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ trailingZeros 64 (n - 1)
        = n - 1 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_mul_cancel (two_pow_trailingZeros_dvd 64 (n - 1))
    have hexponent : ∀ i ≤ trailingZeros 64 (n - 1),
        (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ i < 2 ^ 64 := by
      intro i hi
      have hle : (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ i ≤ n - 1 :=
        calc (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ i
            ≤ (n - 1) >>> trailingZeros 64 (n - 1) * 2 ^ trailingZeros 64 (n - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 0 < 2) hi)
          _ = n - 1 := hdecomp
      omega
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      List.mem_range] at h
    refine ⟨trailingZeros 64 (n - 1), (n - 1) >>> trailingZeros 64 (n - 1),
      shiftRight_trailingZeros_mod_two (by omega) (by omega), hdecomp.symm, ?_⟩
    rcases h a ha with (hzero | hone) | ⟨i, hi, hminus⟩
    · -- No base is a multiple of an integer that large.
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      have hbase : a % n = a := Nat.mod_eq_of_lt (by omega)
      omega
    · have hexp := hexponent 0 (Nat.zero_le _)
      rw [pow_zero, Nat.mul_one] at hexp
      rw [powMod64_eq a hexp] at hone
      exact Or.inl hone
    · rw [powMod64_eq a (hexponent i (Nat.le_of_lt hi))] at hminus
      exact Or.inr ⟨i, hi, hminus⟩

/-- **If the seven bases are enough, what the test takes from `2 ^ 63` on is prime.** -/
theorem prime_of_isPrime (h : BasesSuffice) {n : ℕ} (hlarge : 2 ^ 63 ≤ n)
    (hlt : n < 2 ^ 64) (hpasses : isPrime n = true) : n.Prime :=
  h n hlarge hlt (strongProbablePrime_of_isPrime hlarge hlt hpasses).1
    (strongProbablePrime_of_isPrime hlarge hlt hpasses).2

/-- **If the seven bases are enough, the three primes of an accepted exchange are primes**, no
two of them the same, and each at least `2 ^ 63`. -/
theorem prime_of_exchange (h : BasesSuffice) {O : blake3.Tables} {attempts : ℕ}
    {layout : BitzLayout} {fits : List ℕ → Bool} {e last : Exchange} {m : Messages}
    (hresult : (exchange attempts layout fits).result O e = .ok (m, last)) :
    m.primes.length = 3 ∧ m.primes.Nodup ∧ ∀ p ∈ m.primes, p.Prime ∧ 2 ^ 63 ≤ p := by
  have hread := of_exchange hresult
  exact ⟨hread.primes_length, hread.primes_nodup, fun p hp =>
    ⟨prime_of_isPrime h (hread.primes p hp).2.1 (hread.primes p hp).2.2 (hread.primes p hp).1,
      (hread.primes p hp).2.1⟩⟩

end PQZcash.Hinoki.Bitz

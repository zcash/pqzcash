import Mathlib.FieldTheory.Finite.Basic
import PQZcash.Hinoki.Bitz

/-!
# The BitZ reduction: its test of primality

The reduction samples three primes, and takes a candidate by the test of the Rust: trial
division by the primes up to 37, and then Miller–Rabin on seven bases (`Bitz.isPrime` in
`PQZcash/Hinoki/Bitz.lean`).

One direction is proved here: the test takes every prime below `2 ^ 64`
(`isPrime_of_prime`). So a candidate that is prime is never passed over, and the bound on the
candidates of a prime (`Bitz.primeAttempts`) is met only if that many candidates in a row are
not new primes.

The other direction is not proved: that the test takes only primes. The seven bases are a record
of Jim Sinclair's, which is listed as a test for every integer below `2 ^ 64` at least
(Izykowski, [Deterministic variants of the Miller-Rabin primality
test](https://miller-rabin.appspot.com/), the record for 7 bases). That list says that some of
its results depend on a list of the pseudoprimes to the base 2 below `2 ^ 64`, computed by Jan
Feitsma and edited by William Galway. Nothing of that computation is reproduced here. The
direction is named, `TakesOnlyPrimes`, so that what rests on it says so: with it, the test is
primality (`isPrime_iff`), and the three primes of an accepted exchange are primes
(`prime_of_exchange`).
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

/-- **That the test takes only primes**, among the integers below `2 ^ 64`. It is not proved
here: the seven bases are listed as a test for every integer below `2 ^ 64` at least
(Izykowski, [Deterministic variants of the Miller-Rabin primality
test](https://miller-rabin.appspot.com/), the record for 7 bases, by Jim Sinclair), and that
computation is not reproduced. What rests on it takes it as a hypothesis. -/
def TakesOnlyPrimes : Prop := ∀ n : ℕ, n < 2 ^ 64 → isPrime n = true → n.Prime

/-- If the test takes only primes, it is primality, for an integer below `2 ^ 64`. -/
theorem isPrime_iff (h : TakesOnlyPrimes) {n : ℕ} (hlt : n < 2 ^ 64) :
    isPrime n = true ↔ n.Prime :=
  ⟨h n hlt, fun hn => isPrime_of_prime hn hlt⟩

/-- **If the test takes only primes, the three primes of an accepted exchange are primes**, no
two of them the same, and each at least `2 ^ 63`. -/
theorem prime_of_exchange (h : TakesOnlyPrimes) {O : blake3.Tables} {attempts : ℕ}
    {layout : BitzLayout} {fits : List ℕ → Bool} {e last : Exchange} {m : Messages}
    (hresult : (exchange attempts layout fits).result O e = .ok (m, last)) :
    m.primes.length = 3 ∧ m.primes.Nodup ∧ ∀ p ∈ m.primes, p.Prime ∧ 2 ^ 63 ≤ p := by
  have hread := of_exchange hresult
  exact ⟨hread.primes_length, hread.primes_nodup, fun p hp =>
    ⟨h p (hread.primes p hp).2.2 (hread.primes p hp).1, (hread.primes p hp).2.1⟩⟩

end PQZcash.Hinoki.Bitz

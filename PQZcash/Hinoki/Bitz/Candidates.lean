module

public import PQZcash.Hinoki.Bitz.Primality
public import PQZcash.Hinoki.Bitz.PrimeCount

@[expose] public section

/-!
# The BitZ reduction: how many candidates its test of primality takes

A candidate for a prime of the reduction is 8 sampled bytes with the top and the bottom bit
set: an odd integer from `2 ^ 63` up to `2 ^ 64`, of which there are `2 ^ 62`. The reduction
samples candidates until the test of primality takes one (`Bitz.prime`), so how often it
samples depends on how many candidates the test takes.

`takesManyCandidates` proves that the test takes one candidate in 49 at least. That many of
the candidates are prime (`card_primes_ge` in `PQZcash/Hinoki/Bitz/PrimeCount.lean`), and the
test takes every prime below `2 ^ 64` (`isPrime_of_prime`). More than one candidate in 23 is
prime, by a count of the primes that is not reproduced: `PrimeCount.lean` says where it is from.
-/

namespace PQZcash.Hinoki.Bitz

/-- **The test takes one candidate in 49 at least**, of the `2 ^ 62` odd integers from
`2 ^ 63` up to `2 ^ 64`. That many of them are prime (`card_primes_ge`), the test takes every
prime below `2 ^ 64`, and such a prime is odd. -/
theorem takesManyCandidates :
    2 ^ 62 / 49
      ≤ ((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c => c % 2 = 1 ∧ isPrime c = true).card := by
  refine card_primes_ge.trans (Finset.card_le_card fun n hn => ?_)
  rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
  obtain ⟨⟨hlow, hhigh⟩, hprime⟩ := hn
  refine ⟨⟨hlow, hhigh⟩, ?_, isPrime_of_prime hprime hhigh⟩
  rcases hprime.eq_two_or_odd with htwo | hodd
  · rw [htwo] at hlow
    exact absurd hlow (by norm_num)
  · exact hodd

end PQZcash.Hinoki.Bitz

module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.PrimesTie

@[expose] public section

/-!
# The test of the class of the primes

The class of the three primes of the fifth stage (`primesClass`) is built from `primeAccept`, a
`decide` under `open Classical` of: the state is in the context of the fp64 reduction, the
integer is in the set of the primes of the residual (`Bitz.Bridge.primeSet`), and at most four
integers of 64 bits are in that set. This file gives the computed twin:

* `primeSetTest r q`: `r ≠ 0`, `q` is prime, `2 ^ 63 ≤ q` and `q` divides `r`, with
  `primeSetTest_iff`;
* `primeCount r`: the number of integers of 64 bits in the set, as the prime factors of `|r|`
  in `[2 ^ 63, 2 ^ 64)`, with `ncard_primeSet_fin` (the count over `Fin (2 ^ 64)` is it);
* `primeAcceptTest`, with `primeAcceptTest_eq`: it is `primeAccept` at every argument.

The prime factors are found by `Nat.primeFactorsList`, which divides by the least factor in
turn: a program, though not one that could be run on residuals of the key's sizes.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields

/-- **The test of the set of the primes of a residual** (`Bitz.Bridge.primeSet`). -/
def primeSetTest (r : ℤ) (q : ℕ) : Bool :=
  r != 0 && decide q.Prime && decide (2 ^ 63 ≤ q) && decide (q ∣ r.natAbs)

/-- **`primeSetTest` decides `Bitz.Bridge.primeSet`.** -/
theorem primeSetTest_iff (r : ℤ) (q : ℕ) : primeSetTest r q = true ↔ q ∈ Bitz.Bridge.primeSet r := by
  simp only [primeSetTest, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bitz.Bridge.primeSet, Set.mem_ofPred_eq, ← Int.natCast_dvd]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- The integers of 64 bits in the set of the primes of a residual, as a list without repeats:
the prime factors of its absolute value from `2 ^ 63` on. -/
def primeList (r : ℤ) : List ℕ :=
  (r.natAbs.primeFactorsList.filter fun q => decide (2 ^ 63 ≤ q ∧ q < 2 ^ 64)).dedup

/-- **The number of integers of 64 bits in the set of the primes of a residual.** -/
def primeCount (r : ℤ) : ℕ := (primeList r).length

/-- The list holds exactly the integers below `2 ^ 64` of the set. -/
theorem mem_primeList (r : ℤ) (n : ℕ) :
    n ∈ primeList r ↔ n < 2 ^ 64 ∧ n ∈ Bitz.Bridge.primeSet r := by
  unfold primeList Bitz.Bridge.primeSet
  rw [List.mem_dedup, List.mem_filter, Set.mem_ofPred_eq, decide_eq_true_eq, Int.natCast_dvd]
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [Nat.mem_primeFactorsList (Int.natAbs_ne_zero.mpr hr)]
    constructor
    · rintro ⟨⟨hp, hd⟩, hlo, hhi⟩
      exact ⟨hhi, hr, hp, hlo, hd⟩
    · rintro ⟨hhi, -, hp, hlo, hd⟩
      exact ⟨⟨hp, hd⟩, hlo, hhi⟩

/-- **The count of the integers of 64 bits in the set is `primeCount`.** -/
theorem ncard_primeSet_fin (r : ℤ) :
    {q : Fin (2 ^ 64) | q.val ∈ Bitz.Bridge.primeSet r}.ncard = primeCount r := by
  have himage : Fin.val '' {q : Fin (2 ^ 64) | q.val ∈ Bitz.Bridge.primeSet r}
      = ↑(primeList r).toFinset := by
    ext n
    rw [Finset.mem_coe, List.mem_toFinset, mem_primeList]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.isLt, hq⟩
    · rintro ⟨hlt, hn⟩
      exact ⟨⟨n, hlt⟩, hn, rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective, himage, Set.ncard_coe_finset,
    primeCount]
  exact List.toFinset_card_of_nodup (List.nodup_dedup _)

/-- **The computed twin of `primeAccept`**: the state is in the context of the fp64 reduction,
the integer is a prime of the residual, and at most four integers of 64 bits are. -/
def primeAcceptTest (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)
    (before : blake3.Log) (s : Transcript) (p : ℕ) : Bool :=
  let r := Bitz.Bridge.residual (reading before s).bit
    (Bitz.pallasBridge layout (reading before s).inputs) layout.quotientStart
    (bridgeQuotientOf s)
  s.context == .fp64Reduction && primeSetTest r p && decide (primeCount r ≤ 4)

/-- **`primeAcceptTest` is `primeAccept`** at every argument. -/
theorem primeAcceptTest_eq (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)
    (before : blake3.Log) (s : Transcript) (p : ℕ) :
    primeAcceptTest layout reading before s p = primeAccept layout reading before s p := by
  unfold primeAcceptTest primeAccept primeTargets
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, primeSetTest_iff, decide_eq_true_eq,
    ncard_primeSet_fin, and_assoc]

end PQZcash.Hinoki.Composition.BitzTie

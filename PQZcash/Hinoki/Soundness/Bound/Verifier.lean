module

public import PQZcash.Hinoki.Soundness.Bound
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied

@[expose] public section

/-!
# The verifier's soundness error at the Recovery key's numbers

`PQZcash/Hinoki/Soundness/Bound.lean` evaluates the composition's formula and the verifier's
error at the numbers of the Recovery key. `PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`
bounds the chance that Hinoki's verifier accepts a false statement by the verifier's error
(`verifierError`), which is at most the formula, with every stage's challenges tied to the
queries of a run. This file puts the two together: one inequality about the verifier, with a
number on the right.

## The statement

Take a key that passes the comparison with the Recovery key's numbers (`hasCounts`), and an
adversary with a budget of at most `2 ^ bits`, for `bits` up to 120. The budget is the number
of queries that the adversary and the verifier make, with each query to the transcript oracle
counted three times. Under the hypotheses of `verify_soundness_tied_prob_le`, the verifier
accepts public inputs for which the statement holds of no message with probability at most
`1 / 2 ^ (120 - bits)` (`verify_soundness_prob_le_of_check`).

So 120 is the level for a unit of the budget. The level for a query is 121. With at most
`2 ^ bits` queries in all the budget is at most three times that, only the classes of the third
stage and of the opening count it, and a query counts for one of the other three stages, and
in the fifth for one round, one join or the last block of the product tree: the probability is
at most `1 / 2 ^ (121 - bits)`, for `bits` up to 121 (`verify_soundness_prob_le_of_queries`).

## What it rests on

The hypotheses are those of `verify_soundness_tied_prob_le`, whose module docstring names
them, and one more. None is about a challenge: they are computations on the key, that the seven
bases of the test of primality are enough, and the bound on the queries. `hcheck` is a run of a
program on the key, and not a theorem for the Recovery key, which is too large to commit. The ties
add three events of two queries to the eight, and the eleven cost less than one term.

`PQZcash/Hinoki/Soundness/Bound/Queries.lean` states the level in queries for a key that is read
from its bytes, and for the verifier within any larger limits on its samples.
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

/-- **Soundness with the extractor's message: `verify_soundness_extract_prob_le_of_check`**, the
form of `verify_soundness_prob_le_of_check` with the message given: the extractor's, read from the
log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses are
those of `verify_soundness_prob_le_of_check`. -/
theorem verify_soundness_extract_prob_le_of_check {key : Key} {A : Adversary}
    (hcheck : hasCounts key = true) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 120) (hbudget : (∑ i, q i) + 2 * q .transcript ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ 1 / 2 ^ (120 - bits) := by
  rw [← bound_one_div_two_pow]
  refine (verify_soundness_tied_extract_prob_le P hdomain hkey hrange htest hq).trans
    (bound_mono ?_)
  refine (verifierError_le_epsilon key (Nat.le_add_right _ _) _).trans ?_
  rw [terms_eq (ofKey?_eq_of_hasCounts hcheck)]
  exact level_error_bound_of_pairs hbits hbudget (by decide)

/-- **Soundness of Hinoki's verifier for a key with the Recovery key's numbers.** With a budget
of at most `2 ^ bits`, for `bits` up to 120, the adversary gets the verifier to accept public
inputs for which the statement holds of no message with probability at most
`1 / 2 ^ (120 - bits)`. The budget is the number of queries, with each query to the transcript
counted three times: `verify_soundness_prob_le_of_queries` is the statement for the number of
queries.

The hypotheses are what is not proved: those of `verify_soundness_tied_prob_le`, and that the
key passes the comparison with the numbers (`hcheck`). It follows from
`verify_soundness_extract_prob_le_of_check`, whose event contains this one. -/
theorem verify_soundness_prob_le_of_check {key : Key} {A : Adversary}
    (hcheck : hasCounts key = true) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 120) (hbudget : (∑ i, q i) + 2 * q .transcript ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ 1 / 2 ^ (120 - bits) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨⟨h1, h2⟩, -⟩
    exact And.intro h1 fun h => h2 ⟨_, h⟩))
    (verify_soundness_extract_prob_le_of_check hcheck P hdomain hkey hrange htest hq hbits hbudget)

/-- **Soundness with the extractor's message: `verify_soundness_extract_prob_le_of_queries`**, the
form of `verify_soundness_prob_le_of_queries` with the message given: the extractor's, read from the
log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses are
those of `verify_soundness_prob_le_of_queries`. -/
theorem verify_soundness_extract_prob_le_of_queries {key : Key} {A : Adversary}
    (hcheck : hasCounts key = true) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ 1 / 2 ^ (121 - bits) := by
  rw [← bound_one_div_two_pow]
  refine (verify_soundness_tied_extract_prob_le P hdomain hkey hrange htest hq).trans
    (bound_mono ?_)
  rw [verifierError_eq (ofKey?_eq_of_hasCounts hcheck)]
  have hone : q .transcript ≤ ∑ i, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact queries_error_bound_of_pairs hbits hqueries (by omega) (by decide)

/-- **Soundness of Hinoki's verifier for a key with the Recovery key's numbers, in queries.**
With at most `2 ^ bits` queries in all to the five oracles, the adversary's and the verifier's,
for `bits` up to 121, the adversary gets the verifier to accept public inputs for which the
statement holds of no message with probability at most `1 / 2 ^ (121 - bits)`.

The budget of `verify_soundness_prob_le_of_check` counts a query to the transcript three times,
so it is at most three times the number of the queries. The classes of the fourth, the fifth
and the sixth stage count the queries and not the budget, a query counts for one of the three
stages, and in the fifth stage for one round, one join or the last block of the product tree:
the level for a query is 121 (`queries_error_bound_of_pairs`). The hypotheses are those of
that theorem. It follows from `verify_soundness_extract_prob_le_of_queries`, whose event
contains this one. -/
theorem verify_soundness_prob_le_of_queries {key : Key} {A : Adversary}
    (hcheck : hasCounts key = true) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ 1 / 2 ^ (121 - bits) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨⟨h1, h2⟩, -⟩
    exact And.intro h1 fun h => h2 ⟨_, h⟩))
    (verify_soundness_extract_prob_le_of_queries hcheck P hdomain hkey hrange htest hq hbits
      hqueries)

end PQZcash.Hinoki.Composition.Recovery

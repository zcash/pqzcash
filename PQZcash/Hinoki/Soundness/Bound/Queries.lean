module

public import PQZcash.Hinoki.Soundness.Bound.Limits
public import PQZcash.Hinoki.Soundness.Bound.ReadKey
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Instance

@[expose] public section

/-!
# The verifier's soundness error in queries, for a key that is read, within any limits

Three statements about the verifier at the Recovery key's numbers each remove one thing from
`verify_soundness_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`):

* `verify_soundness_prob_le_of_queries` (the same file) counts queries, where the budget of that
  theorem counts a query to the transcript three times;
* `verify_soundness_read_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/ReadKey.lean`) is
  for a key that is read from its bytes, and takes neither the length of its domain nor the
  range of its indices as a hypothesis;
* `verifyWithin_soundness_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/Limits.lean`) is
  for the verifier within any limits on its samples that are at least the model's.

This file states the three together, for the whole statement that a proof is for: that the key
takes the public inputs, and that the relation holds of them and some message
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Instance.lean`).

## The statement

Take a key that `Capture.KeyFile.key` read, that passes the comparison with the Recovery key's
numbers, and limits that are at least the model's on the three samples from an oracle. With at
most `2 ^ bits` queries in all to the five oracles, the adversary's and the verifier's, for
`bits` up to 121, the adversary gets the verifier within those limits to accept public inputs
that the key does not take, or for which the relation holds of no message, with probability at
most `1 / 2 ^ (121 - bits)` (`verifyWithin_soundness_read_prob_le_of_queries`). The queries are
those of the game with the model's verifier at the same limit on the reads of a scale.

## The numbers

For each query the verifier's error is at most `116 / 2 ^ 128`, for up to `2 ^ 121` queries
(`error_le_of_pairs`): the classes of the fourth, the fifth and the sixth stage count the
queries, a query for one of the three stages and in the fifth for one round, one join or the
last block of the product tree, and the classes of the third stage and of the opening and the
pair events count the budget, which is at most three times the queries. The limits charge at
most `1 / 2 ^ 130` for each unit of the budget (`limitError_le_of_check`). Together that is
less than `117 / 2 ^ 128` for a query, of the `128 / 2 ^ 128` that the level 121 allows
(`queries_error_bound_with_limits`).

## What it rests on

Of the key: that it is read (`hread`), that it derives its layouts (`P`), that the bit sumcheck
counts every bit of every slot (`hslots`), and that it passes the comparison with the numbers
(`hcheck`). The last two are runs of a program on the key, which
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` reports for the Recovery key. One hypothesis is not proved:
that the seven bases of the test of primality are enough (`htest`). The rest is the bound on the
queries (`hq`, `hqueries`).

## The reads of a scale

The theorem for larger limits takes nothing of the seed of the proof. The model's chain holds
for every limit on the reads of a scale, and the verifier within larger limits is compared with
the model at its own limit on the scales, so a run on a seed that the model's 4 reads do not
serve is covered too.
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Limits (LimitMet limitError)
open scoped ENNReal NNRat

variable {scales : ℕ}

/-! ## The error for a query -/

/-- **The level in queries, with the limits**: for a key that passes the check, at most
`2 ^ bits` queries, for `bits` up to 121, and a budget of at most three times the queries, the
verifier's error with eleven pair events and the budget times the term of the limits are
together at most `1 / 2 ^ (121 - bits)`. The verifier's budget counts a query to the transcript
three times, so it is at most three times the number of the queries, and this is the level for
that number. -/
theorem queries_error_bound_with_limits {key : Key} (hcheck : hasCounts key = true)
    {queries budget bits : ℕ} (hbits : bits ≤ 121) (hqueries : queries ≤ 2 ^ bits)
    (hbudget : budget ≤ 3 * queries) :
    verifierError key queries budget (pairs + 3) + (budget : ℚ≥0) * limitError key
      ≤ 1 / 2 ^ (121 - bits) := by
  have hmax : queries ≤ 2 ^ 121 := hqueries.trans (Nat.pow_le_pow_right (by decide) hbits)
  have hcast : (queries : ℚ≥0) ≤ 2 ^ bits := by exact_mod_cast hqueries
  have hthree : (budget : ℚ≥0) ≤ 3 * queries := by exact_mod_cast hbudget
  have hsplit : (2 : ℚ≥0) ^ 121 = 2 ^ bits * 2 ^ (121 - bits) := by
    rw [← pow_add, Nat.add_sub_cancel' hbits]
  -- For a query: less than 117 of the 128 parts of `1 / 2 ^ 121`.
  have hparts : (116 : ℚ≥0) / 2 ^ 128 + 3 / 2 ^ 130 ≤ 1 / 2 ^ 121 := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  rw [verifierError_eq (ofKey?_eq_of_hasCounts hcheck)]
  calc counts.error queries budget (pairs + 3) + (budget : ℚ≥0) * limitError key
      ≤ queries * (116 / 2 ^ 128) + 3 * queries * (1 / 2 ^ 130) :=
        add_le_add (error_le_of_pairs hmax hbudget (by decide))
          (mul_le_mul hthree (limitError_le_of_check hcheck) zero_le zero_le)
    _ = queries * (116 / 2 ^ 128 + 3 / 2 ^ 130) := by ring
    _ ≤ 2 ^ bits * (116 / 2 ^ 128 + 3 / 2 ^ 130) := mul_le_mul_of_nonneg_right hcast zero_le
    _ ≤ 2 ^ bits * (1 / 2 ^ 121) := mul_le_mul_of_nonneg_left hparts zero_le
    _ = 1 / 2 ^ (121 - bits) := by
        rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]

/-! ## The verifier -/

variable {key : Key} {A : Adversary}

/-- **Soundness with the extractor's message:
`verify_soundness_or_limit_read_extract_prob_le_of_queries`**, the form of
`verify_soundness_or_limit_read_prob_le_of_queries` with the message given: the extractor's, read
from the log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the
hypotheses are those of `verify_soundness_or_limit_read_prob_le_of_queries`. -/
theorem verify_soundness_or_limit_read_extract_prob_le_of_queries {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true) (P : KeyParts key)
    (hslots : key.slotsCounted = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | (y.1.accepted = true ∧ ¬(key.relation.acceptsInstance y.1.statement = true
          ∧ relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof)))
          ∨ LimitMet key y.2}
      ≤ 1 / 2 ^ (121 - bits) := by
  have hone : q .transcript ≤ ∑ i, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [← bound_one_div_two_pow]
  refine (event_prob_le_of_runs (game scales key A) fun O hO => ?_).trans
    ((Limits.verify_soundness_or_limit_extract_prob_le P
      (Capture.KeyFile.length_domain_of_key hread)
      ((Capture.KeyFile.soundnessConditions_eq_of_key hread).trans hslots)
      (Capture.KeyFile.inRange_of_key hread) htest hq).trans
      (bound_mono (queries_error_bound_with_limits hcheck hbits hqueries (by omega))))
  -- An accepted outcome is on public inputs that the key takes.
  rcases hO with ⟨haccepted, hnot⟩ | hmet
  · exact .inl ⟨haccepted, fun hmessage =>
      hnot ⟨acceptsInstance_of_game haccepted, hmessage⟩⟩
  · exact .inr hmet

/-- **Soundness of Hinoki's verifier for a key that is read and has the Recovery key's numbers,
in queries, with the chance that a run meets a limit.** With at most `2 ^ bits` queries in all
to the five oracles, the adversary's and the verifier's, for `bits` up to 121, the adversary
gets the verifier to accept public inputs that the key does not take or for which the relation
holds of no message, *or* the log of the game has a limit met, with probability at most
`1 / 2 ^ (121 - bits)`.

Of the key it takes that it is read, the check of the slots (`hslots`) and the comparison with
the numbers (`hcheck`). That the seven bases of the test of primality are enough (`htest`) is not
proved. It follows from `verify_soundness_or_limit_read_extract_prob_le_of_queries`, whose event
contains this one. -/
theorem verify_soundness_or_limit_read_prob_le_of_queries {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true) (P : KeyParts key)
    (hslots : key.slotsCounted = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | (y.1.accepted = true ∧ ¬(key.relation.acceptsInstance y.1.statement = true
          ∧ ∃ message, relationOf key P y.1.statement message)) ∨ LimitMet key y.2}
      ≤ 1 / 2 ^ (121 - bits) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨h | h, -⟩
    · exact .inl (And.intro h.1 fun hr => h.2 ⟨hr.1, _, hr.2⟩)
    · exact .inr h))
    (verify_soundness_or_limit_read_extract_prob_le_of_queries hread hcheck P hslots htest hq hbits
      hqueries)

/-- **Soundness with the extractor's message:
`verifyWithin_soundness_read_extract_prob_le_of_queries`**, the form of
`verifyWithin_soundness_read_prob_le_of_queries` with the message given: the extractor's, read from
the log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses
are those of `verifyWithin_soundness_read_prob_le_of_queries`. -/
theorem verifyWithin_soundness_read_extract_prob_le_of_queries {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game limits.opening.scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬(key.relation.acceptsInstance y.1.statement = true
            ∧ relationOf key P y.1.statement (Beep.Join.messageOfBytes limits.opening.scales key
                y.2 y.1.proof))}
      ≤ 1 / 2 ^ (121 - bits) := by
  have hone : q .transcript ≤ ∑ i, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hdomain := Capture.KeyFile.length_domain_of_key hread
  rw [← bound_one_div_two_pow]
  refine (event_prob_le_of_tables_log (game limits.opening.scales key A) (soundnessGame A
      (key.verifyWithin limits))
    (F := {y | (y.1.accepted = true
        ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes limits.opening.scales key y.2
            y.1.proof))
      ∨ LimitMet key y.2}) fun O hO => ?_).trans
    ((Limits.verify_soundness_or_limit_extract_prob_le P hdomain
      ((Capture.KeyFile.soundnessConditions_eq_of_key hread).trans hslots)
      (Capture.KeyFile.inRange_of_key hread) htest hq).trans
      (bound_mono (queries_error_bound_with_limits hcheck hbits hqueries (by omega))))
  obtain ⟨haccepted, hnot⟩ := hO
  rw [runTables_soundnessGame] at haccepted hnot
  by_cases hmet : LimitMet key ((game limits.opening.scales key A).logFrom O [])
  · exact .inr hmet
  · -- With no limit met the model's verifier decides the same, with the same log, and it takes
    -- the public inputs.
    have haccepts : Accepts limits.opening.scales key A O :=
      (Limits.verifyWithin_iff_accepts_of_not_limitMet hdomain hle hmet).mp haccepted
    rw [Limits.logFrom_verifyWithin_of_not_limitMet hdomain hle hmet] at hnot
    refine .inl ?_
    rw [game, runTables_soundnessGame]
    exact ⟨haccepts, fun hmessage => hnot ⟨acceptsInstance_of_verify haccepts, hmessage⟩⟩

/-- **Soundness of the verifier within any larger limits, for a key that is read and has the
Recovery key's numbers, in queries.** Take limits that are at least the model's on the three
samples from an oracle, and the game in which the verifier within those limits decides. With at
most `2 ^ bits` queries in all to the five oracles, for `bits` up to 121, the adversary gets
that verifier to accept public inputs that the key does not take or for which the relation
holds of no message, with probability at most `1 / 2 ^ (121 - bits)`. The queries are those of
the game with the model's verifier at the same limit on the reads of a scale: a verifier within
larger limits asks more only in a run that meets a limit, and the bound has the chance of such
a run.

The hypotheses are those of `verify_soundness_or_limit_read_prob_le_of_queries`, for that game.
It follows from
`verifyWithin_soundness_read_extract_prob_le_of_queries`, whose event contains this one. -/
theorem verifyWithin_soundness_read_prob_le_of_queries {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game limits.opening.scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬(key.relation.acceptsInstance y.1.statement = true
            ∧ ∃ message, relationOf key P y.1.statement message)}
      ≤ 1 / 2 ^ (121 - bits) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨⟨h1, h2⟩, -⟩
    refine And.intro h1 ?_
    rintro ⟨hacc, hrel⟩
    exact h2 ⟨hacc, _, hrel⟩))
    (verifyWithin_soundness_read_extract_prob_le_of_queries hread hcheck P hle hslots htest hq
      hbits hqueries)

end PQZcash.Hinoki.Composition.Recovery

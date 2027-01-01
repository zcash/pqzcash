module

public import PQZcash.Hinoki.Soundness.Composition.Limits.Verifier
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied

@[expose] public section

/-!
# Soundness of the verifier, with the chance that a run meets a limit

`verify_soundness_tied_prob_le` bounds the chance that the model's verifier accepts a false
statement. The model refuses a proof that meets one of its limits on a sample, where the Rust
samples on, so that theorem says nothing of a run that meets a limit. This file adds the chance
of such a run, by a union bound. No term of the formula changes.

## The event and its term

`LimitMet key log` says that the log holds the samples of a limit that is met: 3 samples in a
row of which none is a challenge of the bit sumcheck (`ChallengeLimit`), 4,500 candidates in a
row of which none will do for a prime (`PrimeLimit`), or 2,048 samples that leave a level of
the key's opening too few positions (`PositionsLimit`). A run of the verifier that meets a limit
leaves such a log (`limitMet_of_meetsLimit`).

`limitError key` is the chance of the event for each query: `challengeError 3`, which is
`1 / 2 ^ 171`, and `primeError 4500`, and `positionsError` of the two levels of the key's
policy (`limitMet_prob_le`).

## The theorems

* `verify_soundness_or_limit_prob_le`: in the game of `verify_soundness_tied_prob_le`, the
  chance that the verifier accepts a statement that holds of no message, *or* that the log has
  a limit met, is at most the bound of that theorem plus the budget times `limitError key`.
* `verifyWithin_iff_accepts_of_not_limitMet`, `logFrom_verifyWithin_of_not_limitMet`: against
  any oracles, if the log of the game at the same limit on the reads of a scale has no limit
  met, the verifier within any limits that are at least the model's on the three samples from
  an oracle accepts what the adversary outputs exactly if the verifier of that game does, and
  the two games have one log.
* `verifyWithin_soundness_prob_le` puts the two together, for the game in which the verifier
  within such limits decides: the chance that it accepts a statement that holds of no message
  is at most the same bound, for the game at its limit on the reads of a scale. The two games
  are compared against the same functions (`event_prob_le_of_tables_log` in
  `PQZcash/Oracle/Logged.lean`).

## What is still assumed

The hypotheses of `verify_soundness_tied_prob_le`, and no other. The term of a prime takes no
hypothesis: the test of primality takes one candidate in 49 at least
(`Bitz.takesManyCandidates`).

## The reads of a scale

The fourth loop reads a scale of the mask from the mixer's stream, which is not an oracle, so
its limit has no chance. None is needed: the chain is proved for every limit on the reads of a
scale (`game scales key A`), and a verifier within larger limits is compared with the model at
its own limit on the scales, which reads the mask alike. So no run is left out, whatever the
seed of the proof.
-/

namespace PQZcash.Hinoki.Composition.Limits

open PQZcash.Fields
open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNRat

variable {scales : ℕ}

variable {key : Key} {A : Adversary}

/-! ## The event in a log -/

/-- **A limit is met, in a log**: the log has 3 samples in a row of which none is a challenge of
the bit sumcheck, or 4,500 candidates in a row of which none will do for a prime, or 2,048
samples that leave the first or the second level of the key's opening fewer positions than it
has queries. -/
def LimitMet (key : Key) (log : blake3.Log) : Prop :=
  ChallengeLimit BitSumcheck.sampleAttempts log ∨ PrimeLimit Bitz.primeAttempts log
    ∨ ∃ policy, key.policy? = some policy
      ∧ (PositionsLimit policy.firstSecurity.positions policy.firstSecurity.queries
          Beep.bounds.samples log
        ∨ PositionsLimit policy.secondSecurity.positions policy.secondSecurity.queries
          Beep.bounds.samples log)

/-- **A run that meets a limit leaves a log with the limit met.** If a limit is met among the
queries of a computation, against the oracles `O`, the log of its run against `O` has it. -/
theorem limitMet_of_meetsLimit {α : Type} (G : Blake3Comp α) {O : blake3.Tables}
    (h : MeetsLimit key O (G.queries O)) : LimitMet key (G.logFrom O []) := by
  rcases h with h | h | ⟨policy, hpolicy, h | h⟩
  · exact .inl (passed_logFrom G O h)
  · exact .inr (.inl (passed_logFrom G O h))
  · exact .inr (.inr ⟨policy, hpolicy, .inl (passed_logFrom G O h)⟩)
  · exact .inr (.inr ⟨policy, hpolicy, .inr (passed_logFrom G O h)⟩)

/-! ## The chance of the event -/

/-- The term of the limit on the positions of the two levels of a policy. -/
def levelsError (policy : Beep.Policy) : ℚ≥0 :=
  positionsError policy.firstSecurity.positions policy.firstSecurity.queries Beep.bounds.samples
    + positionsError policy.secondSecurity.positions policy.secondSecurity.queries
      Beep.bounds.samples

/-- **The term of the limits, for a key**: the chance, for each query, that the log has a limit
met. It is the term of 3 samples for a challenge, of 4,500 candidates for a prime, and of 2,048
samples for the positions of each level of the key's policy. -/
def limitError (key : Key) : ℚ≥0 :=
  challengeError BitSumcheck.sampleAttempts + primeError Bitz.primeAttempts
    + (key.policy?.map levelsError).getD 0

/-- **The chance that a limit is met.** A computation with `q i` queries to each oracle `i`
ends with a limit met in its log with probability at most the number of its queries times
`limitError key`. -/
theorem limitMet_prob_le {α : Type} (key : Key)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | LimitMet key y.2}
      ≤ bound ((∑ i, q i : ℕ) * limitError key) := by
  have hchallenge := challengeLimit_prob_le BitSumcheck.sampleAttempts hq
  have hprime := primeLimit_prob_le Bitz.primeAttempts hq
  cases hpolicy : key.policy? with
  | none =>
    have hsub : {y : α × blake3.Log | LimitMet key y.2}
        ⊆ {y | ChallengeLimit BitSumcheck.sampleAttempts y.2}
          ∪ {y | PrimeLimit Bitz.primeAttempts y.2} := by
      rintro y (h | h | ⟨policy, hsome, -⟩)
      · exact .inl h
      · exact .inr h
      · rw [hpolicy] at hsome
        cases hsome
    refine (MeasureTheory.measure_mono hsub).trans
      ((MeasureTheory.measure_union_le _ _).trans ((add_le_add hchallenge hprime).trans_eq ?_))
    rw [limitError, hpolicy, Option.map_none, Option.getD_none, add_zero, mul_add, bound_add]
  | some policy =>
    have hfirst := positionsLimit_prob_le (modulus := policy.firstSecurity.positions)
      (count := policy.firstSecurity.queries)
      (Opening.positions_dvd_of_policy? hpolicy .first) Beep.bounds.samples hq
    have hsecond := positionsLimit_prob_le (modulus := policy.secondSecurity.positions)
      (count := policy.secondSecurity.queries)
      (Opening.positions_dvd_of_policy? hpolicy .second) Beep.bounds.samples hq
    have hsub : {y : α × blake3.Log | LimitMet key y.2}
        ⊆ ({y | ChallengeLimit BitSumcheck.sampleAttempts y.2}
            ∪ {y | PrimeLimit Bitz.primeAttempts y.2})
          ∪ ({y | PositionsLimit policy.firstSecurity.positions policy.firstSecurity.queries
              Beep.bounds.samples y.2}
            ∪ {y | PositionsLimit policy.secondSecurity.positions
              policy.secondSecurity.queries Beep.bounds.samples y.2}) := by
      rintro y (h | h | ⟨policy', hsome, h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · rw [hpolicy, Option.some.injEq] at hsome
        subst hsome
        exact .inr h
    refine (MeasureTheory.measure_mono hsub).trans
      ((MeasureTheory.measure_union_le _ _).trans ((add_le_add
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add hchallenge hprime))
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add hfirst hsecond))).trans_eq ?_))
    rw [limitError, hpolicy, Option.map_some, Option.getD_some, levelsError, mul_add, mul_add,
      mul_add, bound_add, bound_add, bound_add]

/-! ## The game -/

/-- **Soundness with the extractor's message: `verify_soundness_or_limit_extract_prob_le`**, the
form of `verify_soundness_or_limit_prob_le` with the message given: the extractor's, read from the
log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses are
those of `verify_soundness_or_limit_prob_le`. -/
theorem verify_soundness_or_limit_extract_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | (y.1.accepted = true
            ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof))
          ∨ LimitMet key y.2}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)
        + ((∑ i, q i) + 2 * q .transcript : ℕ) * limitError key) := by
  have hsound := verify_soundness_tied_extract_prob_le P hdomain hkey hrange htest hq
  have hlimit := (limitMet_prob_le key hq).trans
    (bound_mono (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right _ (2 * q .transcript))) zero_le))
  rw [bound_add]
  exact (MeasureTheory.measure_union_le
    {y : Outcome (List (List Fp)) (List UInt8) × blake3.Log |
      y.1.accepted = true
        ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
    {y | LimitMet key y.2}).trans (add_le_add hsound hlimit)

/-- **Soundness of Hinoki's verifier, with the chance that a run meets a limit.** In the game of
`verify_soundness_tied_prob_le` and under its hypotheses, the adversary gets the verifier to
accept public inputs for which the statement holds of no message, *or* the log of the game has
a limit met, with probability at most the bound of that theorem plus the budget times
`limitError key`. It follows from
`verify_soundness_or_limit_extract_prob_le`, whose event contains this one. -/
theorem verify_soundness_or_limit_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | (y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message)
          ∨ LimitMet key y.2}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)
        + ((∑ i, q i) + 2 * q .transcript : ℕ) * limitError key) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨h | h, -⟩
    · exact .inl (And.intro h.1 fun hr => h.2 ⟨_, hr⟩)
    · exact .inr h))
    (verify_soundness_or_limit_extract_prob_le P hdomain hkey hrange htest hq)

/-- **With no limit met in the log of the game, larger limits change no decision.** Against any
oracles, for a key with a short domain: if the log of the game at the same limit on the reads of
a scale has no limit met, the verifier within limits that are at least the model's on the three
samples from an oracle accepts what the adversary outputs exactly if the verifier of that game
does. -/
theorem verifyWithin_iff_accepts_of_not_limitMet {O : blake3.Tables} {limits : SamplingLimits}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits)
    (hnone : ¬LimitMet key ((game limits.opening.scales key A).logFrom O [])) :
    (key.verifyWithin limits (A.runTables O).1 (A.runTables O).2).runTables O = true
      ↔ Accepts limits.opening.scales key A O := by
  rw [(verifyWithin_eq_verify_of_not_meetsLimit hdomain hle _ _ fun hmeets =>
    hnone (limitMet_of_meetsLimit (game limits.opening.scales key A)
      (keptByMore_meetsLimit key O _ _ hmeets fun x hx => mem_queries_game key A O hx))).1]
  exact Iff.rfl

/-- **With no limit met in the log of the game, larger limits change no query.** Against any
oracles, for a key with a short domain: if the log of the game at the same limit on the reads of
a scale has no limit met, the game in which the verifier within limits that are at least the
model's on the three samples from an oracle decides has the log of that game. -/
theorem logFrom_verifyWithin_of_not_limitMet {O : blake3.Tables} {limits : SamplingLimits}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits)
    (hnone : ¬LimitMet key ((game limits.opening.scales key A).logFrom O [])) :
    (soundnessGame A (key.verifyWithin limits)).logFrom O []
      = (game limits.opening.scales key A).logFrom O [] := by
  rw [logFrom_eq_record, logFrom_eq_record, game, queries_soundnessGame, queries_soundnessGame,
    (verifyWithin_eq_verify_of_not_meetsLimit hdomain hle _ _ fun hmeets =>
      hnone (limitMet_of_meetsLimit (game limits.opening.scales key A)
        (keptByMore_meetsLimit key O _ _ hmeets fun x hx => mem_queries_game key A O hx))).2]

/-- **Soundness of the verifier within any larger limits, with the extractor's message.** Take
limits that are at least the model's on the three samples from an oracle, and the game in which the
verifier within those limits decides. Under the hypotheses of
`verify_soundness_tied_extract_prob_le`, for the game at the same limit on the reads of a scale: the
adversary gets that verifier to accept public inputs for which the statement does not hold of the
message that the extractor reads from the log of the game and the proof's bytes
(`Beep.Join.messageOfBytes`), with the mask read within the same limit, with probability at most the
bound of `verify_soundness_or_limit_extract_prob_le`. No limit on the reads of a scale is excluded:
with no limit met, the two games have one log and one decision
(`logFrom_verifyWithin_of_not_limitMet`). -/
theorem verifyWithin_soundness_extract_prob_le (P : KeyParts key) {limits : SamplingLimits}
    (hle : SamplingLimits.verifier.Within limits)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game limits.opening.scales key A).QueryBound q) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬relationOf key P y.1.statement
            (Beep.Join.messageOfBytes limits.opening.scales key y.2 y.1.proof)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)
        + ((∑ i, q i) + 2 * q .transcript : ℕ) * limitError key) := by
  refine (event_prob_le_of_tables_log (game limits.opening.scales key A)
    (soundnessGame A (key.verifyWithin limits))
    (F := {y | (y.1.accepted = true
        ∧ ¬relationOf key P y.1.statement
          (Beep.Join.messageOfBytes limits.opening.scales key y.2 y.1.proof))
      ∨ LimitMet key y.2}) fun O hO => ?_).trans
    (verify_soundness_or_limit_extract_prob_le P hdomain hkey hrange htest hq)
  obtain ⟨haccepted, hnot⟩ := hO
  rw [runTables_soundnessGame] at haccepted hnot
  by_cases hmet : LimitMet key ((game limits.opening.scales key A).logFrom O [])
  · exact .inr hmet
  · refine .inl ?_
    rw [logFrom_verifyWithin_of_not_limitMet hdomain hle hmet] at hnot
    rw [game, runTables_soundnessGame]
    exact ⟨(verifyWithin_iff_accepts_of_not_limitMet hdomain hle hmet).mp haccepted, hnot⟩

/-- **Soundness of the verifier within any larger limits.** Take limits that are at least the
model's on the three samples from an oracle, and the game in which the verifier within those
limits decides. Under the hypotheses of `verify_soundness_tied_prob_le`, for the game at the
same limit on the reads of a scale: the adversary gets that verifier to accept public inputs for
which the statement holds of no message with probability at most the bound of
`verify_soundness_or_limit_prob_le`.

The budget `q` is that of the game with the model's verifier at that limit. A verifier within
larger limits asks more only in a run that meets a limit, and the bound has the chance of such
a run. It follows from `verifyWithin_soundness_extract_prob_le`, whose event contains this
one. -/
theorem verifyWithin_soundness_prob_le (P : KeyParts key) {limits : SamplingLimits}
    (hle : SamplingLimits.verifier.Within limits)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game limits.opening.scales key A).QueryBound q) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)
        + ((∑ i, q i) + 2 * q .transcript : ℕ) * limitError key) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨⟨h1, h2⟩, -⟩
    exact And.intro h1 fun h => h2 ⟨_, h⟩))
    (verifyWithin_soundness_extract_prob_le P hle hdomain hkey hrange htest hq)

end PQZcash.Hinoki.Composition.Limits

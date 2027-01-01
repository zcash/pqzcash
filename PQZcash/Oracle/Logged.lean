module

public import PQZcash.Oracle.Compare

@[expose] public section

/-!
# An event of one computation and its own log, bounded in the run of another

`event_prob_le_of_tables` compares the result of one computation with the result and the log of
another. This file lets the first event depend on the first computation's own log too.

* `logged A log` runs `A` and returns, with its result, the log that a random run of `A` from
  `log` leaves: the queries that the log does not hold yet, each with its answer.
* `runTables_logged`: against fixed functions it returns the result and `A.logFrom O log`.
* `outcome_logged`: against random oracles its result has the distribution of the random run of
  `A`, result and log together.
* `event_prob_le_of_tables_log`: if, against any fixed functions, the result and the log of `B`
  are in `E` only when the result and the log of `A` are in `F`, then `B` ends in `E` with
  probability at most that of `F` for `A`.

## What is proved

The three statements, for every computation, every log and every pair of events.
-/

namespace PQZcash.Oracle

open scoped ENNReal

namespace MultiOracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0, 0} ι} {α β : Type}

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- **A computation that returns its own log**: it asks what `A` asks, and returns the result
of `A` with the log that a random run of `A` from `log` leaves, which adds each query that the
log does not hold yet, with its answer. -/
def logged : MultiOracleComp spec α → spec.Log → MultiOracleComp spec (α × spec.Log)
  | .pure a, log => .pure (a, log)
  | .query i t k, log =>
    .query i t fun r =>
      match log.dlookup ⟨i, t⟩ with
      | some _ => logged (k r) log
      | none => logged (k r) (⟨⟨i, t⟩, r⟩ :: log)

/-- Against fixed functions, the computation that returns its own log returns the result and
the log of the run. -/
theorem runTables_logged (A : MultiOracleComp spec α) (O : spec.Tables) (log : spec.Log) :
    (logged A log).runTables O = (A.runTables O, A.logFrom O log) := by
  induction A generalizing log with
  | pure a => rfl
  | query i t k ih =>
    change (match log.dlookup (⟨i, t⟩ : spec.Query) with
      | some _ => logged (k (O i t)) log
      | none => logged (k (O i t)) (⟨⟨i, t⟩, O i t⟩ :: log)).runTables O = _
    rw [runTables, logFrom]
    cases log.dlookup (⟨i, t⟩ : spec.Query) <;> exact ih _ _

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- **The result of the computation that returns its own log has the distribution of the
random run**, result and log together, from a log of earlier queries. -/
theorem outcome_logged (A : MultiOracleComp spec α) (log : spec.Log) :
    outcome (logged A log) log = A.runRandom log := by
  induction A generalizing log with
  | pure a => rw [logged, outcome_pure, runRandom]
  | query i t k ih =>
    cases hl : log.dlookup (⟨i, t⟩ : spec.Query) with
    | none =>
      rw [logged, outcome_query_none hl, runRandom, hl]
      congr 1
      funext r
      exact ih r _
    | some r =>
      rw [logged, outcome_query_some hl, runRandom, hl]
      exact ih r _

/-- **An event of one computation and its log, bounded by an event of another.** If, against
any fixed functions, the result and the log of `B` are in `E` only when the result and the log
of `A` are in `F`, then against random oracles `B` ends in `E` with probability at most that of
`F` for `A`. -/
theorem event_prob_le_of_tables_log (A : MultiOracleComp spec α) (B : MultiOracleComp spec β)
    {E : Set (β × spec.Log)} {F : Set (α × spec.Log)}
    (h : ∀ O : spec.Tables, (B.runTables O, B.logFrom O []) ∈ E →
      (A.runTables O, A.logFrom O []) ∈ F) :
    (B.runRandom []).toOuterMeasure E ≤ (A.runRandom []).toOuterMeasure F := by
  have hB : (B.runRandom []).toOuterMeasure E
      = ((logged B []).runRandom []).toOuterMeasure {y | y.1 ∈ E} := by
    rw [← outcome_logged, outcome, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hB]
  exact event_prob_le_of_tables A (logged B []) fun O hO => h O (by
    rwa [runTables_logged] at hO)

end MultiOracleComp

end PQZcash.Oracle

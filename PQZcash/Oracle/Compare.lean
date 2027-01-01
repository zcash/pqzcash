module

public import PQZcash.Oracle.Intercept

@[expose] public section

/-!
# An event of one computation, bounded in the run of another

Two computations that run against the same functions can be compared run by run. Against random
oracles each has its own run, and its own log. This file carries a comparison against fixed
functions over to the chances.

## What is proved

* `event_prob_le_of_tables`: if, against any fixed functions, the result of `B` is in `E` only
  when the result and the log of `A` are in `F`, then `B` ends in `E` with probability at most
  that of `F` for `A`.
* `event_prob_le_of_runs`: the same for two events of one computation, each of which may
  depend on the log.

The proof runs `A` first and `B` after it, from the log that `A` leaves. That gives the result
of `B` the distribution that it has alone (`outcome_after`), and every run of the two is a run
against functions that agree with the log of both.

## What is not here

Nothing here says which computations to compare.
-/

namespace PQZcash.Oracle

open scoped ENNReal

namespace MultiOracleComp

universe u

variable {ι : Type*} {spec : OracleSpec ι} {α β : Type u}

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- **An event of one computation, bounded by an event of another.** If, against any fixed
functions, the result of `B` is in `E` only when the result and the log of `A` are in `F`, then
against random oracles `B` ends in `E` with probability at most that of `F` for `A`. -/
theorem event_prob_le_of_tables (A : MultiOracleComp spec α) (B : MultiOracleComp spec β)
    {E : Set β} {F : Set (α × spec.Log)}
    (h : ∀ O : spec.Tables, B.runTables O ∈ E → (A.runTables O, A.logFrom O []) ∈ F) :
    (B.runRandom []).toOuterMeasure {y | y.1 ∈ E} ≤ (A.runRandom []).toOuterMeasure F := by
  have hB : (B.runRandom []).toOuterMeasure {y | y.1 ∈ E} = (outcome B []).toOuterMeasure E := by
    rw [outcome, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hB, ← outcome_after A B [], PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ F
  · rw [Set.indicator_of_mem hy]
    exact mul_le_of_le_one_right zero_le
      (((outcome B y.2).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
        ▸ PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans (Set.subset_univ _)))
  · rw [Set.indicator_of_notMem hy]
    by_cases hsupp : y ∈ (A.runRandom []).support
    · have hzero : (outcome B y.2).toOuterMeasure E = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro b hb hbE
        rw [outcome, PMF.support_map] at hb
        obtain ⟨⟨b', log'⟩, hmem, rfl⟩ := hb
        obtain ⟨hnodup, -, hrunA⟩ := runTables_of_mem_support hsupp List.nodupKeys_nil
        obtain ⟨hnodup', hsub, hrunB⟩ := runTables_of_mem_support hmem hnodup
        -- Extend the log of both to functions, anyhow outside it.
        let O : spec.Tables := fun i t => (log'.dlookup ⟨i, t⟩).getD (Classical.arbitrary _)
        have hO : ∀ e ∈ log', O e.1.1 e.1.2 = e.2 := fun e he => by
          simp only [O, Option.mem_def.mp (List.mem_dlookup hnodup' he), Option.getD_some]
        have hOA : ∀ e ∈ y.2, O e.1.1 e.1.2 = e.2 := fun e he => hO e (hsub he)
        have hF := h O (by rw [(hrunB O hO).1]; exact hbE)
        rw [(hrunA O hOA).1, logFrom_of_mem_support hsupp List.nodupKeys_nil hOA] at hF
        exact hy hF
      rw [hzero, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]

/-- **An event of a computation, bounded by another of its events.** If, against any fixed
functions, the result and the log of `A` are in `E` only when they are in `F`, then against
random oracles `A` ends in `E` with probability at most that of `F`. Every random run is a run
against some functions that leaves the same log. -/
theorem event_prob_le_of_runs (A : MultiOracleComp spec α) {E F : Set (α × spec.Log)}
    (h : ∀ O : spec.Tables, (A.runTables O, A.logFrom O []) ∈ E →
      (A.runTables O, A.logFrom O []) ∈ F) :
    (A.runRandom []).toOuterMeasure E ≤ (A.runRandom []).toOuterMeasure F := by
  refine PMF.toOuterMeasure_mono _ ?_
  rintro ⟨a, log⟩ ⟨hy, hsupp⟩
  obtain ⟨O, rfl, rfl⟩ := exists_tables_log_of_mem_support hsupp
  exact h O hy

end MultiOracleComp

end PQZcash.Oracle

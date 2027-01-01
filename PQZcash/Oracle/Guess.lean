module

public import PQZcash.Oracle.Breaks

@[expose] public section

/-!
# An answer that an earlier query fixed

`hits_prob_le` bounds the chance of a bad answer when the set of bad answers of a query grows
with the queries that its own oracle has answered. A set may also be fixed by queries to other
oracles: a hash that comes out as a value which an earlier query to another oracle holds. Then
the set grows with the whole log.

* `hits_prob_le_of_length`: if an answer is bad with probability at most `ε n` after `n`
  queries to all the oracles, a run with a budget of `Q` queries gets a bad answer with
  probability at most the sum of `ε n` over `n < Q`, from an empty log.
* `guess_prob_le`: with `ε n = n / m`, that is `C(Q, 2) / m`. This is the chance that some
  answer is one of at most one value for each earlier query, among `m` values.

## What is proved

Both bounds, for every computation with a query budget. Nothing here says which answers are
bad.
-/

namespace PQZcash.Oracle

open Finset MeasureTheory
open scoped ENNReal

variable {ι : Type*} {spec : OracleSpec ι}

namespace MultiOracleComp

variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type*}

/-- **The cost of a query, by the length of the log.** Suppose that an answer is bad with
probability at most `ε n`, where `n` is the number of queries that the oracles have answered
before. Then a run with a budget of `Q` queries in all gets a bad answer with probability at
most the sum of `ε` over the lengths that the log can have. -/
theorem hits_prob_le_of_length
    {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)} {ε : ℕ → ℝ≥0∞}
    (hbad : ∀ (log : spec.Log) (x : spec.Query),
      (uniform (spec.range x.1)).toOuterMeasure (bad log x) ≤ ε log.length)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) {log : spec.Log}
    (hlog : ¬log.Hits bad) :
    (A.runRandom log).toOuterMeasure {y | y.2.Hits bad}
      ≤ ∑ n ∈ range (∑ i, q i), ε (log.length + n) := by
  induction hq generalizing log with
  | pure a q =>
    rw [runRandom, PMF.toOuterMeasure_pure_apply, ite_eq_right (by exact hlog)]
    exact zero_le
  | @query i t k q _ ih =>
    rw [runRandom, sum_update_add_one]
    split
    · -- A repeated query uses up budget, and nothing new can be bad.
      exact (ih _ hlog).trans
        (sum_le_sum_of_subset (range_subset_range.mpr (Nat.le_succ _)))
    · set U := uniform (spec.range i)
      set B := bad log ⟨i, t⟩
      set rest := ∑ n ∈ range (∑ j, q j), ε (log.length + 1 + n)
      have hstep (r : spec.range i) :
          U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | y.2.Hits bad} ≤
            B.indicator U r + U r * rest := by
        by_cases hr : r ∈ B
        · rw [Set.indicator_of_mem hr]
          refine le_add_right (mul_le_of_le_one_right' ?_)
          exact (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le
        · rw [Set.indicator_of_notMem hr, zero_add]
          gcongr
          simpa only [List.length_cons] using
            ih r (log := ⟨⟨i, t⟩, r⟩ :: log) (not_or.mpr ⟨hr, hlog⟩)
      calc (U.bind _).toOuterMeasure _
          = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure _ :=
            PMF.toOuterMeasure_bind_apply ..
        _ ≤ ∑' r, (B.indicator U r + U r * rest) := ENNReal.tsum_le_tsum hstep
        _ = U.toOuterMeasure B + rest := by
            rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, U.tsum_coe,
              one_mul]
        _ ≤ ε log.length + rest := by gcongr; exact hbad log ⟨i, t⟩
        _ = _ := by
            rw [sum_range_succ', add_zero, add_comm]
            exact congrArg (· + _) (sum_congr rfl fun n _ => by rw [add_assoc, add_comm 1 n])

/-- **A guess.** Suppose that an answer is bad with probability at most `n / m` after `n`
queries: it is one of at most one value for each earlier query, among `m`. Then a run with a
budget of `Q` queries in all gets a bad answer with probability at most `C(Q, 2) / m`. -/
theorem guess_prob_le {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)}
    {m : ℕ}
    (hbad : ∀ (log : spec.Log) (x : spec.Query),
      (uniform (spec.range x.1)).toOuterMeasure (bad log x) ≤ (log.length : ℝ≥0∞) / m)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | y.2.Hits bad}
      ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) / m := by
  refine (hits_prob_le_of_length (ε := fun n => (n : ℝ≥0∞) / m) hbad hq (log := []) id).trans_eq
    ?_
  simp only [List.length_nil, zero_add]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, sum_range_id, Nat.choose_two_right]

end MultiOracleComp

end PQZcash.Oracle

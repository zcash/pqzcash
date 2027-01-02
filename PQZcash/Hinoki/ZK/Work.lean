module

public import PQZcash.Hinoki.ZK.FiatShamirHalt

@[expose] public section

/-!
# The two outcomes of one nonce of a proof of work

Hinoki's prover grinds: it hashes a seed that holds the transcript so far with the nonces `0, 1, …`
until a hash is accepted, publishes that nonce, and absorbs it (`grind` in `transcript/mod.rs`).
`workAccept ok` and `workReject ok` are the probabilities that a uniform answer passes the test `ok`
and that it does not. They add up to one (`workAccept_add_workReject`). `WorkSchedule.lean` has the
schedules with searches.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## The law of the nonce -/

section Law

variable {B : Type} [Fintype B] [Nonempty B]

/-- The probability that a uniform answer is accepted. -/
noncomputable def workAccept (ok : B → Bool) : ℝ≥0∞ :=
  (uniform B).toOuterMeasure {b | ok b = true}

/-- The probability that a uniform answer is rejected. -/
noncomputable def workReject (ok : B → Bool) : ℝ≥0∞ :=
  (uniform B).toOuterMeasure {b | ok b = false}

omit [Fintype B] [Nonempty B] in
/-- The expectation of a function with two values. -/
theorem expect_ite_bool (μ : PMF B) (ok : B → Bool) (x y : ℝ≥0∞) :
    expect μ (fun b => if ok b then x else y) =
      μ.toOuterMeasure {b | ok b = true} * x + μ.toOuterMeasure {b | ok b = false} * y := by
  simp only [expect, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine tsum_congr fun b => ?_
  cases hb : ok b <;> simp [Set.indicator, hb]

/-- An answer is accepted or rejected. -/
theorem workAccept_add_workReject (ok : B → Bool) : workAccept ok + workReject ok = 1 := by
  have h := expect_ite_bool (uniform B) ok 1 1
  simp only [ite_self, expect_const, mul_one] at h
  exact h.symm

end Law

end PQZcash.Hinoki.ZK

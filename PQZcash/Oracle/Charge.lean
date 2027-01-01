module

public import PQZcash.Oracle.Intercept
public import PQZcash.Oracle.Potential

@[expose] public section

/-!
# Queries that an event does not count

The bounds of `PQZcash/Oracle/Potential.lean` count every query of a computation. Some queries
cannot start an instance of an event: a query of one part of a protocol starts no test of a
challenge of another part. `ChargeBound P A n` says that the computation `A` asks at most `n`
queries with the property `P` on every path, and any number of queries without it.

* `potential_charge_prob_le`: the potential method, when a fresh answer to a query without `P`
  does not raise the potential on average. The bound has `n` times the rise of a query.
* `Charged Bad c`: the event `Bad` of a log has a potential that a fresh answer to the query
  `x` after the log `log` raises by `c log x` at most on average. The charge may depend on the
  query and on the log, so that a query is charged for the events that it can start, and not
  for every event. `Charged.or` and `Charged.exists_mem`: the charges of two events, and of a
  list of events, add up, for the event that one of them holds. `Charged.prob_le`: the chance of the event is at most `n` times the
  largest charge of a query with `P`, if a query without `P` has charge 0.
* `hits_charged` and `tests_charged`: a bad answer, and a family of tests, have the charge of
  the answer's set and of the tests that the query starts.
* `QueryBound.chargeBound`: a computation with `q i` queries to each oracle `i` asks at most
  `∑ i, q i` queries with any property.
* `ChargeBound.intercept`: if `pre` asks no query with `P`, the computation that asks `pre`
  before each query of `A` asks at most as many queries with `P` as `A` asks queries.

## What is not here

Which queries an event of a verifier counts, and that the queries which are asked first are not
among them.
-/

namespace PQZcash.Oracle

open Finset MeasureTheory
open scoped ENNReal

namespace MultiOracleComp

universe u

variable {ι : Type*} {spec : OracleSpec ι} {α β : Type u}

/-! ## The count -/

/-- The computation asks at most `n` queries with the property `P`, on every path. A query
without the property is not counted. -/
inductive ChargeBound (P : spec.Query → Prop) : MultiOracleComp spec α → ℕ → Prop
  /-- A computation without queries is within any count. -/
  | pure (a : α) (n : ℕ) : ChargeBound P (.pure a) n
  /-- A query, with or without the property, takes one from the count. -/
  | charged {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α} {n : ℕ}
      (h : ∀ r, ChargeBound P (k r) n) : ChargeBound P (.query i t k) (n + 1)
  /-- A query without the property takes nothing from the count. -/
  | free {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α} {n : ℕ}
      (hx : ¬P ⟨i, t⟩) (h : ∀ r, ChargeBound P (k r) n) : ChargeBound P (.query i t k) n

/-- A computation within a count is within any larger one. -/
theorem ChargeBound.mono {P : spec.Query → Prop} {A : MultiOracleComp spec α} {n m : ℕ}
    (h : A.ChargeBound P n) (hle : n ≤ m) : A.ChargeBound P m := by
  induction h generalizing m with
  | pure a n => exact .pure a m
  | @charged i t k n _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .charged fun r => ih r (by omega)
  | @free i t k n hx _ ih => exact .free hx fun r => ih r hle

/-- Counts add in sequence. If `A` is within `n` and whatever follows it is within `m`, then
`A >>= f` is within their sum. -/
theorem ChargeBound.bind {P : spec.Query → Prop} {A : MultiOracleComp spec α}
    {f : α → MultiOracleComp spec β} {n m : ℕ} (hA : A.ChargeBound P n)
    (hf : ∀ a, (f a).ChargeBound P m) : (A >>= f).ChargeBound P (n + m) := by
  induction hA with
  | pure a n => exact (hf a).mono (Nat.le_add_left _ _)
  | @charged i t k n _ ih =>
    rw [Nat.add_right_comm]
    exact ChargeBound.charged (t := t) ih
  | @free i t k n hx _ ih => exact ChargeBound.free (t := t) hx ih

/-- **A budget is a count for any property.** A computation with at most `q i` queries to each
oracle `i` asks at most `∑ i, q i` queries with the property. -/
theorem QueryBound.chargeBound [DecidableEq ι] [Fintype ι] (P : spec.Query → Prop)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) :
    A.ChargeBound P (∑ i, q i) := by
  induction hq with
  | pure a q => exact .pure a _
  | @query i t k q _ ih =>
    rw [sum_update_add_one]
    exact .charged ih

/-- **The count with the queries of `pre`.** If `A` makes at most `q i` queries to each oracle
`i`, and `pre` of a query asks no query with the property `P`, then the computation with the
queries of `pre` asks at most `∑ i, q i` queries with `P`: those of `A`. -/
theorem ChargeBound.intercept [DecidableEq ι] [Fintype ι] {P : spec.Query → Prop}
    {pre : spec.Query → MultiOracleComp spec β} (hpre : ∀ x, (pre x).ChargeBound P 0)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hA : A.QueryBound q) :
    (MultiOracleComp.intercept pre A).ChargeBound P (∑ i, q i) := by
  induction hA with
  | pure a q => exact .pure a _
  | @query i t k q _ ih =>
    rw [sum_update_add_one]
    have h := ChargeBound.bind (hpre ⟨i, t⟩) fun _ => ChargeBound.charged (t := t) ih
    rwa [Nat.zero_add] at h

/-! ## The potential method -/

section Random

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- **The potential method, for the queries that count.** Suppose that a log with the property
`Bad` has potential at least 1, that a uniform answer to a fresh query with the property `P`
raises the potential by at most `c` on average, and that one to a fresh query without `P` does
not raise it. Then a run that asks at most `n` queries with `P` ends with a log that has `Bad`
with probability at most the potential of the log that it starts from, and `n * c`. -/
theorem potential_charge_prob_le {P : spec.Query → Prop} {Φ : spec.Log → ℝ≥0∞} {c : ℝ≥0∞}
    (hstep : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none → P x →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log + c)
    (hfree : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none → ¬P x →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log)
    {Bad : spec.Log → Prop} (hBad : ∀ log, Bad log → 1 ≤ Φ log)
    {A : MultiOracleComp spec α} {n : ℕ} (hn : A.ChargeBound P n) {log : spec.Log}
    (hlog : log.NodupKeys) :
    (A.runRandom log).toOuterMeasure {y | Bad y.2} ≤ Φ log + n * c := by
  classical
  -- After a fresh query, the chance is the average over the answer of the chance of the rest.
  have hquery : ∀ {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α}
      {log : spec.Log} {b : ℝ≥0∞},
      (∀ r, ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | Bad y.2}
        ≤ Φ (⟨⟨i, t⟩, r⟩ :: log) + b) →
      ((uniform (spec.range i)).bind fun r =>
          (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | Bad y.2}
        ≤ ∑ r, uniform (spec.range i) r * Φ (⟨⟨i, t⟩, r⟩ :: log) + b := by
    intro i t k log b h
    set U := uniform (spec.range i)
    calc (U.bind _).toOuterMeasure _
        = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | Bad y.2} :=
          PMF.toOuterMeasure_bind_apply ..
      _ ≤ ∑' r, (U r * Φ (⟨⟨i, t⟩, r⟩ :: log) + U r * b) :=
          ENNReal.tsum_le_tsum fun r => by
            rw [← mul_add]
            exact mul_le_mul_right (h r) _
      _ = ∑ r, U r * Φ (⟨⟨i, t⟩, r⟩ :: log) + b := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, U.tsum_coe, one_mul, tsum_fintype]
  induction hn generalizing log with
  | pure a n =>
    rw [runRandom, PMF.toOuterMeasure_pure_apply]
    split
    · rename_i h
      exact (hBad log h).trans le_self_add
    · exact zero_le
  | @charged i t k n _ ih =>
    have hcount : ((n + 1 : ℕ) : ℝ≥0∞) * c = c + n * c := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    rw [runRandom]
    split
    · exact (ih _ hlog).trans (by rw [hcount]; exact add_le_add_right le_add_self _)
    · rename_i hnone
      have hnodup (r : spec.range i) : (⟨⟨i, t⟩, r⟩ :: log : spec.Log).NodupKeys :=
        List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnone, hlog⟩
      refine (hquery fun r => ih r (hnodup r)).trans ?_
      rw [hcount, ← add_assoc]
      refine add_le_add_left ?_ _
      by_cases hx : P ⟨i, t⟩
      · exact hstep log ⟨i, t⟩ hlog hnone hx
      · exact (hfree log ⟨i, t⟩ hlog hnone hx).trans le_self_add
  | @free i t k n hx _ ih =>
    rw [runRandom]
    split
    · exact ih _ hlog
    · rename_i hnone
      have hnodup (r : spec.range i) : (⟨⟨i, t⟩, r⟩ :: log : spec.Log).NodupKeys :=
        List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnone, hlog⟩
      exact (hquery fun r => ih r (hnodup r)).trans
        (add_le_add_left (hfree log ⟨i, t⟩ hlog hnone hx) _)

/-! ## An event with a charge for each query -/

/-- **An event with a charge for each query.** There is a potential of logs that is 0 at the
empty log and at least 1 at a log with the property `Bad`, and a uniform answer to a fresh
query `x` after the log `log` raises it by `c log x` at most on average. -/
def Charged (Bad : spec.Log → Prop) (c : spec.Log → spec.Query → ℝ≥0∞) : Prop :=
  ∃ Φ : spec.Log → ℝ≥0∞, Φ [] = 0
    ∧ (∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log + c log x)
    ∧ ∀ log, Bad log → 1 ≤ Φ log

/-- A smaller event has any larger charge. -/
theorem Charged.mono {Bad Bad' : spec.Log → Prop} {c c' : spec.Log → spec.Query → ℝ≥0∞}
    (h : Charged Bad c) (hBad : ∀ log, Bad' log → Bad log)
    (hc : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      c log x ≤ c' log x) : Charged Bad' c' := by
  obtain ⟨Φ, hzero, hstep, hbad⟩ := h
  exact ⟨Φ, hzero, fun log x hlog hx =>
    (hstep log x hlog hx).trans (add_le_add_right (hc log x hlog hx) _),
    fun log h => hbad log (hBad log h)⟩

/-- **The charges of two events add up.** If each of two events has a charge, the event that
one of them holds has the sum of the charges: the potentials add up. -/
theorem Charged.or {Bad Bad' : spec.Log → Prop} {c c' : spec.Log → spec.Query → ℝ≥0∞}
    (h : Charged Bad c) (h' : Charged Bad' c') :
    Charged (fun log => Bad log ∨ Bad' log) fun log x => c log x + c' log x := by
  obtain ⟨Φ, hzero, hstep, hbad⟩ := h
  obtain ⟨Ψ, hzero', hstep', hbad'⟩ := h'
  refine ⟨fun log => Φ log + Ψ log, (congrArg₂ (· + ·) hzero hzero').trans (add_zero 0),
    fun log x hlog hx => ?_, ?_⟩
  · calc ∑ r, uniform (spec.range x.1) r * (Φ (⟨x, r⟩ :: log) + Ψ (⟨x, r⟩ :: log))
        = ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log)
          + ∑ r, uniform (spec.range x.1) r * Ψ (⟨x, r⟩ :: log) := by
          simp_rw [mul_add, sum_add_distrib]
      _ ≤ (Φ log + c log x) + (Ψ log + c' log x) :=
          add_le_add (hstep log x hlog hx) (hstep' log x hlog hx)
      _ = Φ log + Ψ log + (c log x + c' log x) := add_add_add_comm _ _ _ _
  · rintro log (hb | hb)
    · exact (hbad log hb).trans le_self_add
    · exact (hbad' log hb).trans le_add_self

/-- **The charges of a list of events add up.** If each event of a list has a charge, the
event that one of them holds has the sum of the charges. -/
theorem Charged.exists_mem {κ : Type*} (l : List κ) {Bad : κ → spec.Log → Prop}
    {c : κ → spec.Log → spec.Query → ℝ≥0∞} (h : ∀ k ∈ l, Charged (Bad k) (c k)) :
    Charged (fun log => ∃ k ∈ l, Bad k log) fun log x => (l.map fun k => c k log x).sum := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0, rfl, fun _ _ _ _ => by simp, ?_⟩
    rintro log ⟨k, hk, -⟩
    cases hk
  | cons a l ih =>
    refine ((h a List.mem_cons_self).or
      (ih fun k hk => h k (List.mem_cons_of_mem _ hk))).mono ?_ fun log x _ _ => ?_
    · rintro log ⟨k, hk, hb⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl hb
      · exact Or.inr ⟨k, hk, hb⟩
    · rw [List.map_cons, List.sum_cons]

/-- **The chance of an event with a charge.** Suppose that a query with the property `P` has
charge `δ` at most, and a query without it charge 0. Then a run that asks at most `n` queries
with `P` ends with a log that has the event with probability at most `n * δ`. -/
theorem Charged.prob_le {Bad : spec.Log → Prop} {c : spec.Log → spec.Query → ℝ≥0∞}
    (h : Charged Bad c) {P : spec.Query → Prop} {δ : ℝ≥0∞}
    (hP : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none → P x →
      c log x ≤ δ)
    (hfree : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ¬P x → c log x = 0)
    {A : MultiOracleComp spec α} {n : ℕ} (hn : A.ChargeBound P n) :
    (A.runRandom []).toOuterMeasure {y | Bad y.2} ≤ n * δ := by
  obtain ⟨Φ, hzero, hstep, hbad⟩ := h
  refine (potential_charge_prob_le
    (fun log x hlog hx hPx =>
      (hstep log x hlog hx).trans (add_le_add_right (hP log x hlog hx hPx) _))
    (fun log x hlog hx hPx =>
      (hstep log x hlog hx).trans_eq (by rw [hfree log x hlog hx hPx, add_zero]))
    hbad hn List.nodupKeys_nil).trans_eq ?_
  rw [hzero, zero_add]

/-- **The chance of an event with a charge, for every query.** If every query has charge `δ`
at most, a run with `q i` queries to each oracle `i` ends with a log that has the event with
probability at most `δ` for each of its queries. -/
theorem Charged.queries_prob_le [Fintype ι] {Bad : spec.Log → Prop}
    {c : spec.Log → spec.Query → ℝ≥0∞} (h : Charged Bad c) {δ : ℝ≥0∞}
    (hc : ∀ (log : spec.Log) (x : spec.Query), c log x ≤ δ)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | Bad y.2} ≤ (∑ i, q i : ℕ) * δ :=
  h.prob_le (P := fun _ => True) (fun log x _ _ _ => hc log x)
    (fun _ _ _ _ hx => absurd trivial hx) (hq.chargeBound _)

/-- **A bad answer has the charge of its set.** The event that some answer of the log was in
the set of its query, for the log before it, is charged at a query the chance that a uniform
answer is in that set. -/
theorem hits_charged (bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)) :
    Charged (fun log => log.Hits bad)
      fun log x => (uniform (spec.range x.1)).toOuterMeasure (bad log x) := by
  classical
  refine ⟨fun log => if log.Hits bad then 1 else 0, ite_eq_right fun h => h,
    fun log x _ _ => ?_, fun log h => (ite_eq_left h).ge⟩
  have hsum : ∑ r, uniform (spec.range x.1) r = 1 :=
    (tsum_fintype fun r => uniform (spec.range x.1) r).symm.trans (PMF.tsum_coe _)
  by_cases hlog : log.Hits bad
  · have hone (r : spec.range x.1) :
        (if OracleSpec.Log.Hits bad (⟨x, r⟩ :: log) then (1 : ℝ≥0∞) else 0) = 1 :=
      ite_eq_left (Or.inr hlog)
    simp_rw [hone, mul_one, hsum]
    exact (ite_eq_left hlog).ge.trans le_self_add
  · have hin (r : spec.range x.1) :
        uniform (spec.range x.1) r
            * (if OracleSpec.Log.Hits bad (⟨x, r⟩ :: log) then (1 : ℝ≥0∞) else 0)
          = (bad log x).indicator (uniform (spec.range x.1)) r := by
      by_cases hr : r ∈ bad log x
      · have hhit : OracleSpec.Log.Hits bad (⟨x, r⟩ :: log) := Or.inl hr
        rw [Set.indicator_of_mem hr, ite_eq_left hhit, mul_one]
      · have hnone : ¬OracleSpec.Log.Hits bad (⟨x, r⟩ :: log) := not_or.mpr ⟨hr, hlog⟩
        rw [Set.indicator_of_notMem hr, ite_eq_right hnone, mul_zero]
    simp_rw [hin]
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    exact le_add_self

/-- **A family of tests has the charge of the tests that a query starts.** Each query starts
the tests of `newStarts`. If the chances of the tests that the query `x` starts after the log
`log`, at the moment when it is asked, add up to at most `c log x`, the event that a started
test has chance 1 has the charge `c`. A property `Excl` of the log that stays once it holds is
left out of the event, and the charge of a query after a log with `Excl` may be anything. -/
theorem tests_charged {Start : Type*} (C : Start → MultiOracleComp spec Bool)
    (newStarts : spec.Log → spec.Query → List Start) {Excl : spec.Log → Prop}
    {c : spec.Log → spec.Query → ℝ≥0∞}
    (hExcl : ∀ (log : spec.Log) (e : Σ x : spec.Query, spec.range x.1),
      Excl log → Excl (e :: log))
    (hcharge : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ¬Excl log → ((newStarts log x).map fun s => chance (C s) log).sum ≤ c log x) :
    Charged (fun log => ¬Excl log ∧ ∃ s ∈ startedBy newStarts log, chance (C s) log = 1) c := by
  classical
  -- The potential of a log: the chances of the tests that it has started, and 0 with `Excl`.
  let Φ : spec.Log → ℝ≥0∞ := fun log =>
    if Excl log then 0 else ((startedBy newStarts log).map fun s => chance (C s) log).sum
  have hΦ (log : spec.Log) (h : ¬Excl log) :
      Φ log = ((startedBy newStarts log).map fun s => chance (C s) log).sum := ite_eq_right h
  have hzero : Φ [] = 0 := by
    by_cases h : Excl []
    · exact ite_eq_left h
    · rw [hΦ [] h]
      rfl
  refine ⟨Φ, hzero, fun log x hnodup hx => ?_, ?_⟩
  · -- A fresh answer raises the potential by the chances of the tests that its query starts.
    by_cases hexcl : Excl log
    · have hnone (r : spec.range x.1) : Φ (⟨x, r⟩ :: log) = 0 :=
        ite_eq_left (hExcl log _ hexcl)
      simp [hnone]
    · have hle (r : spec.range x.1) : Φ (⟨x, r⟩ :: log)
          ≤ ((newStarts log x).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum
            + ((startedBy newStarts log).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum := by
        by_cases hexcl' : Excl (⟨x, r⟩ :: log)
        · rw [show Φ (⟨x, r⟩ :: log) = 0 from ite_eq_left hexcl']
          exact zero_le
        · rw [hΦ _ hexcl', startedBy, List.map_append, List.sum_append]
      calc ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log)
          ≤ ∑ r, uniform (spec.range x.1) r
              * (((newStarts log x).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum
                + ((startedBy newStarts log).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum) :=
            sum_le_sum fun r _ => mul_le_mul_right (hle r) _
        _ = ((newStarts log x).map fun s => chance (C s) log).sum
              + ((startedBy newStarts log).map fun s => chance (C s) log).sum := by
            simp_rw [mul_add, sum_add_distrib, sum_mul_list_sum, chance_cons _ hx]
        _ ≤ Φ log + c log x := by
            rw [hΦ log hexcl, add_comm]
            exact add_le_add_right (hcharge log x hnodup hx hexcl) _
  · rintro log ⟨hexcl, s, hs, hchance⟩
    rw [hΦ log hexcl, ← hchance]
    exact List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

end Random

end MultiOracleComp

end PQZcash.Oracle

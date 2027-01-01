module

public import PQZcash.Oracle.Breaks

@[expose] public section

/-!
# Events of several answers together

A bad answer is an event of one answer: the chance that a run gets one is the budget times the
chance of a set (`hits_prob_le`). Some events of a verifier are of several answers together. A
block of challenges is in its set, when each challenge is the answer to a query of its own. A
proof of work passes and the challenge behind it is in its set. An adversary may ask the queries
of such an event in any order, and may give one up when its first answers are bad for it, so the
event has no fixed set for any one of its queries.

## The potential method

`potential_prob_le`: give every log a potential, such that a log with the event has potential 1
at least, and a fresh answer raises the potential by `c i` at most on average, for a query to
oracle `i`. Then a run with `q i` queries to each oracle `i` ends with the event with
probability at most the potential at the start and `q i * c i` for each `i`.

## Tests

A test is a computation with the oracles that returns a truth value: it asks the queries of one
instance of the event, and says whether the event holds of the answers. `chance C log` is the
chance that the test `C` passes when the answers in `log` are fixed and every other answer is
uniform. A fresh answer does not change it on average (`chance_cons`). It is 0 or 1 once the log
has the answers to all the queries of the test (`chance_of_agrees`), and it is the chance from
the empty log while the log has none of them (`chance_of_untouched`).

`tests_prob_le` is the bound for a family of tests `C s`. Each query starts some of the tests,
those of `newStarts log x`, and the chances at that moment of the tests that one query starts
add up to `δ i` at most. Then a run ends with a started test of chance 1 with probability at
most `q i * δ i` for each oracle `i`. A property `Excl` of the log that stays once it holds may
be left out: the bound is for the runs that end without it, and the hypothesis is only asked of
logs without it.

## What is proved

The two bounds, for every computation with a query budget. Which tests a verifier has, when a
query starts one, and the chance of a test at that moment, are not proved here.
-/

namespace PQZcash.Oracle

open Finset MeasureTheory
open scoped ENNReal

variable {ι : Type*} {spec : OracleSpec ι}

/-- The average, over a uniform `a`, of a function of `f a` is at most `c` times the sum of the
function, if each value of `f` has probability at most `c`. -/
theorem sum_uniform_comp_le {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (f : α → β) (G : β → ℝ≥0∞) {c : ℝ≥0∞}
    (hf : ∀ b, (uniform α).toOuterMeasure {a | f a = b} ≤ c) :
    ∑ a, uniform α a * G (f a) ≤ c * ∑ b, G b := by
  calc ∑ a, uniform α a * G (f a)
      = ∑ b, ∑ a with f a = b, uniform α a * G (f a) := (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, (∑ a with f a = b, uniform α a) * G b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
    _ ≤ ∑ b, c * G b := by
        refine Finset.sum_le_sum fun b _ => ?_
        gcongr
        refine le_trans (le_of_eq ?_) (hf b)
        rw [← PMF.toOuterMeasure_apply_finset]
        congr 1
        ext a
        simp
    _ = c * ∑ b, G b := (Finset.mul_sum _ _ _).symm

namespace MultiOracleComp

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type*}

/-! ## The potential method -/

/-- **The potential method.** Suppose that a log with the property `Bad` has potential at least
1, and that a uniform answer to a fresh query raises the potential by at most `c i` on average,
for a query to oracle `i`. Then a run with budget `q` ends with a log that has the property with
probability at most the potential of the log that it starts from, and `q i * c i` for each
oracle `i`. -/
theorem potential_prob_le [Fintype ι] {Φ : spec.Log → ℝ≥0∞} {c : ι → ℝ≥0∞}
    (hstep : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log + c x.1)
    {Bad : spec.Log → Prop} (hBad : ∀ log, Bad log → 1 ≤ Φ log)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) {log : spec.Log}
    (hlog : log.NodupKeys) :
    (A.runRandom log).toOuterMeasure {y | Bad y.2} ≤ Φ log + ∑ i, q i * c i := by
  induction hq generalizing log with
  | pure a q =>
    rw [runRandom, PMF.toOuterMeasure_pure_apply]
    split
    · rename_i h
      exact (hBad log h).trans le_self_add
    · exact zero_le
  | @query i t k q _ ih =>
    have hbudget : ∑ j, ((Function.update q i (q i + 1) j : ℕ) : ℝ≥0∞) * c j
        = c i + ∑ j, (q j : ℝ≥0∞) * c j := by
      rw [← Fintype.sum_ite_eq i fun j => c j, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases eq_or_ne i j with rfl | hj
      · simp only [↓reduceIte, Function.update_self, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul, add_comm]
      · simp [hj, Function.update_of_ne hj.symm]
    rw [runRandom]
    split
    · exact (ih _ hlog).trans (by rw [hbudget]; exact add_le_add_right le_add_self _)
    · rename_i hnone
      set U := uniform (spec.range i)
      have hnodup (r : spec.range i) : (⟨⟨i, t⟩, r⟩ :: log : spec.Log).NodupKeys :=
        List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnone, hlog⟩
      calc (U.bind _).toOuterMeasure _
          = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | Bad y.2} :=
            PMF.toOuterMeasure_bind_apply ..
        _ ≤ ∑' r, (U r * Φ (⟨⟨i, t⟩, r⟩ :: log) + U r * ∑ j, (q j : ℝ≥0∞) * c j) :=
            ENNReal.tsum_le_tsum fun r => by
              rw [← mul_add]
              exact mul_le_mul_right (ih r (hnodup r)) _
        _ = ∑ r, U r * Φ (⟨⟨i, t⟩, r⟩ :: log) + ∑ j, (q j : ℝ≥0∞) * c j := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, U.tsum_coe, one_mul, tsum_fintype]
        _ ≤ Φ log + c i + ∑ j, (q j : ℝ≥0∞) * c j :=
            add_le_add_left (hstep log ⟨i, t⟩ hlog hnone) _
        _ = _ := by rw [hbudget, add_assoc]

/-! ## The chance of a test -/

/-- The chance that a test passes, when the answers in the log are fixed and every other answer
is uniform. -/
noncomputable def chance (C : MultiOracleComp spec Bool) (log : spec.Log) : ℝ≥0∞ :=
  (C.runRandom log).toOuterMeasure {y | y.1 = true}

/-- A test that asks nothing passes or fails, whatever the log. -/
theorem chance_pure (b : Bool) (log : spec.Log) :
    chance (.pure b : MultiOracleComp spec Bool) log = if b = true then 1 else 0 := by
  rw [chance, runRandom, PMF.toOuterMeasure_pure_apply]
  by_cases hb : b = true
  · rw [ite_eq_left hb]
    exact ite_eq_left hb
  · rw [ite_eq_right hb]
    exact ite_eq_right hb

/-- A test that starts with a query goes on with the answer in the log, or with a uniform answer
if the log has none. -/
theorem chance_query (i : ι) (t : spec.domain i) (k : spec.range i → MultiOracleComp spec Bool)
    (log : spec.Log) :
    chance (.query i t k) log
      = match log.dlookup ⟨i, t⟩ with
        | some r => chance (k r) log
        | none => ∑ r, uniform (spec.range i) r * chance (k r) (⟨⟨i, t⟩, r⟩ :: log) := by
  rw [chance, runRandom]
  cases log.dlookup ⟨i, t⟩ with
  | some r => rfl
  | none =>
    simp only
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    rfl

/-- The chance of a test whose first query the log has: the chance of what follows its
answer. -/
theorem chance_query_of_some {i : ι} {t : spec.domain i}
    (k : spec.range i → MultiOracleComp spec Bool) {log : spec.Log} {r : spec.range i}
    (h : log.dlookup ⟨i, t⟩ = some r) : chance (.query i t k) log = chance (k r) log := by
  rw [chance_query, h]

/-- The chance of a test whose first query is new: the average over its answer. -/
theorem chance_query_of_none {i : ι} {t : spec.domain i}
    (k : spec.range i → MultiOracleComp spec Bool) {log : spec.Log}
    (h : log.dlookup ⟨i, t⟩ = none) :
    chance (.query i t k) log
      = ∑ r, uniform (spec.range i) r * chance (k r) (⟨⟨i, t⟩, r⟩ :: log) := by
  rw [chance_query, h]

/-- The chance of a test depends on the log only through the answers that it has. -/
theorem chance_congr (C : MultiOracleComp spec Bool) {log log' : spec.Log}
    (h : ∀ x, log.dlookup x = log'.dlookup x) : chance C log = chance C log' := by
  induction C generalizing log log' with
  | pure b => rw [chance_pure, chance_pure]
  | query i t k ih =>
    rw [chance_query, chance_query, ← h ⟨i, t⟩]
    split
    · exact ih _ h
    · refine sum_congr rfl fun r _ => congrArg _ (ih r fun x => ?_)
      by_cases hx : x = ⟨i, t⟩
      · subst hx
        rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
      · rw [List.dlookup_cons_ne _ _ hx, List.dlookup_cons_ne _ _ hx, h x]

/-- **A fresh answer does not change the chance of a test, on average.** -/
theorem chance_cons (C : MultiOracleComp spec Bool) {log : spec.Log} {x : spec.Query}
    (hx : log.dlookup x = none) :
    ∑ r, uniform (spec.range x.1) r * chance C (⟨x, r⟩ :: log) = chance C log := by
  induction C generalizing log with
  | pure b =>
    simp_rw [chance_pure]
    rw [← sum_mul, (tsum_fintype fun r => uniform (spec.range x.1) r).symm.trans
      (PMF.tsum_coe _), one_mul]
  | query i t k ih =>
    by_cases hit : x = ⟨i, t⟩
    · subst hit
      rw [chance_query _ _ _ log, hx]
      exact sum_congr rfl fun r _ => by rw [chance_query, List.dlookup_cons_eq]
    · have hne (r : spec.range x.1) :
          (⟨x, r⟩ :: log : spec.Log).dlookup ⟨i, t⟩ = log.dlookup ⟨i, t⟩ :=
        List.dlookup_cons_ne _ _ (Ne.symm hit)
      rw [chance_query _ _ _ log]
      simp_rw [chance_query _ _ _ (_ :: log), hne]
      cases hlookup : log.dlookup ⟨i, t⟩ with
      | some r' => exact ih r' hx
      | none =>
        simp only
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r' _ => ?_
        have hswap (r : spec.range x.1) :
            chance (k r') (⟨⟨i, t⟩, r'⟩ :: ⟨x, r⟩ :: log)
              = chance (k r') (⟨x, r⟩ :: ⟨⟨i, t⟩, r'⟩ :: log) := by
          refine chance_congr _ fun z => ?_
          by_cases hz : z = ⟨i, t⟩
          · subst hz
            rw [List.dlookup_cons_eq, List.dlookup_cons_ne _ _ (Ne.symm hit),
              List.dlookup_cons_eq]
          · by_cases hz' : z = x
            · subst hz'
              rw [List.dlookup_cons_ne _ _ hz, List.dlookup_cons_eq, List.dlookup_cons_eq]
            · rw [List.dlookup_cons_ne _ _ hz, List.dlookup_cons_ne _ _ hz',
                List.dlookup_cons_ne _ _ hz', List.dlookup_cons_ne _ _ hz]
        simp_rw [hswap, mul_left_comm _ (uniform (spec.range i) r'), ← mul_sum]
        rw [ih r' (by rw [List.dlookup_cons_ne _ _ hit]; exact hx)]

/-- **A test whose answers the log has.** If the log agrees with fixed functions and has the
answer to every query that the test makes against them, the test passes or fails as it does
against them. -/
theorem chance_of_agrees (C : MultiOracleComp spec Bool) (O : spec.Tables) {log : spec.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) (hqueries : ∀ x ∈ C.queries O, x ∈ log.keys) :
    chance C log = if C.runTables O = true then 1 else 0 := by
  induction C with
  | pure b => exact chance_pure b log
  | query i t k ih =>
    have hmem : (⟨i, t⟩ : spec.Query) ∈ log.keys := hqueries _ List.mem_cons_self
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.dlookup_isSome.mpr hmem)
    have hO : O i t = r := hlog ⟨⟨i, t⟩, r⟩ (List.of_mem_dlookup hr)
    rw [chance_query, hr]
    simp only
    rw [← hO]
    exact ih (O i t) fun x hx => hqueries x (List.mem_cons_of_mem _ hx)

/-- A query that a computation makes on some path. -/
inductive Reaches : MultiOracleComp spec α → spec.Query → Prop
  /-- The first query. -/
  | here (i : ι) (t : spec.domain i) (k : spec.range i → MultiOracleComp spec α) :
      Reaches (.query i t k) ⟨i, t⟩
  /-- A query after some answer to the first. -/
  | later {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α}
      (r : spec.range i) {x : spec.Query} : Reaches (k r) x → Reaches (.query i t k) x

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- A computation that asks nothing makes no query. -/
theorem not_reaches_pure (a : α) (x : spec.Query) :
    ¬(MultiOracleComp.pure a : MultiOracleComp spec α).Reaches x := by
  intro h
  cases h

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- A computation that starts with a query makes that query, and the queries that it makes after
some answer to it. -/
theorem reaches_query_iff {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {x : spec.Query} :
    (MultiOracleComp.query i t k).Reaches x ↔ x = ⟨i, t⟩ ∨ ∃ r, (k r).Reaches x := by
  constructor
  · intro h
    cases h with
    | here => exact Or.inl rfl
    | later r h => exact Or.inr ⟨r, h⟩
  · rintro (rfl | ⟨r, h⟩)
    · exact .here i t k
    · exact .later r h

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- A query of a run against fixed functions is one that the computation makes on some path. -/
theorem reaches_of_mem_queries (C : MultiOracleComp spec α) (O : spec.Tables) {x : spec.Query}
    (hx : x ∈ C.queries O) : C.Reaches x := by
  induction C with
  | pure a => cases hx
  | query i t k ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .here i t k
    · exact .later (O i t) (ih (O i t) hx)

/-- **A test that the log has not touched.** Answers to queries that the test makes on no path
do not change its chance. -/
theorem chance_of_untouched (C : MultiOracleComp spec Bool) (log rest : spec.Log)
    (hrest : ∀ e ∈ rest, ¬C.Reaches e.1) : chance C (log ++ rest) = chance C log := by
  induction C generalizing log with
  | pure b => rw [chance_pure, chance_pure]
  | query i t k ih =>
    have hnone : rest.dlookup ⟨i, t⟩ = none := List.dlookup_eq_none.mpr fun hmem => by
      obtain ⟨r, hr⟩ := List.exists_of_mem_keys hmem
      exact hrest _ hr (.here i t k)
    have hlookup : (log ++ rest).dlookup ⟨i, t⟩ = log.dlookup ⟨i, t⟩ := by
      rw [List.dlookup_append, hnone, Option.or_none]
    rw [chance_query, chance_query, hlookup]
    cases log.dlookup ⟨i, t⟩ with
    | some r => exact ih r log fun e he h => hrest e he (.later r h)
    | none =>
      exact sum_congr rfl fun r _ => congrArg _
        (ih r (⟨⟨i, t⟩, r⟩ :: log) fun e he h => hrest e he (.later r h))

/-! ## A family of tests -/

/-- The tests that the queries of a log have started: `newStarts log x` are those that the query
`x` starts when it is asked after `log`. -/
def startedBy {Start : Type*} (newStarts : spec.Log → spec.Query → List Start) :
    spec.Log → List Start
  | [] => []
  | e :: log => newStarts log e.1 ++ startedBy newStarts log

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- A test that a query starts stays started when the log grows. -/
theorem mem_startedBy_append {Start : Type*} (newStarts : spec.Log → spec.Query → List Start)
    (after : spec.Log) (e : Σ x : spec.Query, spec.range x.1) (before : spec.Log) {s : Start}
    (hs : s ∈ newStarts before e.1) : s ∈ startedBy newStarts (after ++ e :: before) := by
  induction after with
  | nil => exact List.mem_append_left _ hs
  | cons e' after ih => exact List.mem_append_right _ ih

/-- The average of a sum over a list is the sum of the averages. -/
theorem sum_mul_list_sum {β γ : Type*} [Fintype β] (u : β → ℝ≥0∞) (f : β → γ → ℝ≥0∞)
    (l : List γ) :
    ∑ r, u r * (l.map (f r)).sum = (l.map fun s => ∑ r, u r * f r s).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]

/-- **Tests that take several queries.** Each query starts the tests of `newStarts`, and the
chances of the tests that one query to oracle `i` starts, at the moment when it is asked, add up
to at most `δ i`. Then a run with budget `q` ends with a started test of chance 1 with
probability at most `q i * δ i` for each oracle `i`. A property `Excl` of the log that stays
once it holds is left out: the bound is for the runs that end without it, and the chances are
only asked of logs without it. -/
theorem tests_prob_le [Fintype ι] {Start : Type*} (C : Start → MultiOracleComp spec Bool)
    (newStarts : spec.Log → spec.Query → List Start) {δ : ι → ℝ≥0∞} {Excl : spec.Log → Prop}
    (hExcl : ∀ (log : spec.Log) (e : Σ x : spec.Query, spec.range x.1),
      Excl log → Excl (e :: log))
    (hcharge : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ¬Excl log → ((newStarts log x).map fun s => chance (C s) log).sum ≤ δ x.1)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure
        {y | ¬Excl y.2 ∧ ∃ s ∈ startedBy newStarts y.2, chance (C s) y.2 = 1}
      ≤ ∑ i, q i * δ i := by
  classical
  -- The potential of a log: the chances of the tests that it has started, and 0 with `Excl`.
  let Φ : spec.Log → ℝ≥0∞ := fun log =>
    if Excl log then 0 else ((startedBy newStarts log).map fun s => chance (C s) log).sum
  have hΦ (log : spec.Log) (h : ¬Excl log) :
      Φ log = ((startedBy newStarts log).map fun s => chance (C s) log).sum := ite_eq_right h
  have hstep : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log + δ x.1 := by
    intro log x hnodup hx
    by_cases hexcl : Excl log
    · have hzero (r : spec.range x.1) : Φ (⟨x, r⟩ :: log) = 0 :=
        ite_eq_left (hExcl log _ hexcl)
      simp [hzero]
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
        _ ≤ δ x.1 + Φ log := add_le_add (hcharge log x hnodup hx hexcl) (hΦ log hexcl).ge
        _ = Φ log + δ x.1 := add_comm _ _
  have hBad : ∀ log : spec.Log,
      (¬Excl log ∧ ∃ s ∈ startedBy newStarts log, chance (C s) log = 1) → 1 ≤ Φ log := by
    rintro log ⟨hexcl, s, hs, hchance⟩
    rw [hΦ log hexcl, ← hchance]
    exact List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  refine (potential_prob_le hstep hBad hq List.nodupKeys_nil).trans_eq ?_
  have hzero : Φ [] = 0 := by
    by_cases h : Excl []
    · exact ite_eq_left h
    · rw [hΦ [] h]
      rfl
  rw [hzero, zero_add]

end MultiOracleComp

end PQZcash.Oracle

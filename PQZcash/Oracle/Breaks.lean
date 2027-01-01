module

public import PQZcash.Oracle.Random

@[expose] public section

/-!
# From what a run against fixed functions shows to a probability

A reduction works with fixed functions: it takes a run that ends in some event, and shows that
something went wrong among the run's queries. `PQZcash/Oracle/Random.lean` turns one such thing
into a bound for random oracles. A verifier with many challenges can go wrong in many ways, so
this file has the bound for a finite family of them.

## The log of a run

`runRandom` returns the log of a run: each query once, with its answer, newest first. `logFrom`
computes the same log for fixed functions, and `logFrom_of_mem_support` says that it is the same.
So a reduction can speak of the order in which the answers were given. That is what a set of bad
answers needs if it depends on the queries before it, as the set of a challenge does when the
message that it is about is read from earlier queries.

## What is here

* `event_prob_le_of_support` is the union bound: if every run that ends in an event has a log
  with one of finitely many properties, the chance of the event is at most the sum of the
  chances of the properties.
* `event_prob_le_of_breaks` is the same for fixed functions, with `logFrom` for the log.
* `hits_prob_le_of_const` is the chance of a bad answer, where the set of bad answers of a
  query may depend on the log before it: at most `ε i` for each query to the oracle `i`, if
  every answer of `i` is bad with probability at most `ε i`.
* `hits_logFrom_of_mem_queries` gives a bad answer of the log from a query of the run whose
  answer is in the set for the log before it.

## What is proved

The bounds hold for every computation with a query budget. Nothing here says which answers are
bad: that is the lemma of each reduction.
-/

namespace PQZcash.Oracle

open Finset MeasureTheory
open scoped ENNReal

variable {ι : Type*} {spec : OracleSpec ι}

/-- An answer in the log is a bad answer if it is in the set of its query for the log before it,
wherever the log is cut at the query. -/
theorem OracleSpec.Log.hits_of_mem_split
    {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)} {x : spec.Query}
    {r : spec.range x.1} {log : spec.Log} (h : ⟨x, r⟩ ∈ log)
    (hr : ∀ after before : spec.Log, log = after ++ ⟨x, r⟩ :: before → r ∈ bad before x) :
    log.Hits bad := by
  induction log with
  | nil => cases h
  | cons e log ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (hr [] log rfl)
    · exact Or.inr (ih h fun after before hlog => hr (e :: after) before (by rw [hlog]; rfl))

/-- An answer that is in the set of its query for the log before it is a bad answer of any log
that goes on from there. -/
theorem OracleSpec.Log.hits_append_cons
    {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)} (after : spec.Log)
    (x : spec.Query) (r : spec.range x.1) (before : spec.Log) (h : r ∈ bad before x) :
    OracleSpec.Log.Hits bad (after ++ ⟨x, r⟩ :: before) := by
  induction after with
  | nil => exact Or.inl h
  | cons e after ih => exact Or.inr ih

namespace MultiOracleComp

/-- One more query to an oracle is one more query in all. -/
theorem sum_update_add_one [DecidableEq ι] [Fintype ι] (q : ι → ℕ) (i : ι) :
    ∑ j, Function.update q i (q i + 1) j = (∑ j, q j) + 1 := by
  have hterm : ∀ j, Function.update q i (q i + 1) j = q j + if j = i then 1 else 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_ite_eq' univ i]
  simp

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {α : Type*}

/-! ## The log of a run against fixed functions -/

/-- The log that a run against fixed functions leaves, after a log of earlier queries: each new
query with its answer, newest first. A repeated query adds nothing. -/
def logFrom : MultiOracleComp spec α → spec.Tables → spec.Log → spec.Log
  | .pure _, _, log => log
  | .query i t k, O, log =>
    match log.dlookup ⟨i, t⟩ with
    | some _ => (k (O i t)).logFrom O log
    | none => (k (O i t)).logFrom O (⟨⟨i, t⟩, O i t⟩ :: log)

/-- The log of a run holds the log that it started from and every query of the run with its
answer, and it has only answers of the functions, if the log that it started from has. -/
theorem logFrom_spec (A : MultiOracleComp spec α) (O : spec.Tables) {log : spec.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) :
    log ⊆ A.logFrom O log ∧ (∀ x ∈ A.queries O, ⟨x, O x.1 x.2⟩ ∈ A.logFrom O log)
      ∧ ∀ e ∈ A.logFrom O log, O e.1.1 e.1.2 = e.2 := by
  induction A generalizing log with
  | pure b => exact ⟨List.Subset.refl _, fun x hx => (by cases hx), hlog⟩
  | query i t k ih =>
    rw [logFrom, queries]
    split
    · rename_i r hr
      obtain ⟨hsub, hq, hans⟩ := ih (O i t) hlog
      have hmem : (⟨⟨i, t⟩, O i t⟩ : Σ x : spec.Query, spec.range x.1) ∈ log := by
        have h := List.of_mem_dlookup hr
        have hOt : O i t = r := hlog _ h
        rwa [← hOt] at h
      refine ⟨hsub, fun x hx => ?_, hans⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hsub hmem
      · exact hq x hx
    · have hlog' : ∀ e ∈ (⟨⟨i, t⟩, O i t⟩ :: log : spec.Log), O e.1.1 e.1.2 = e.2 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hlog e he
      obtain ⟨hsub, hq, hans⟩ := ih (O i t) hlog'
      refine ⟨fun e he => hsub (List.mem_cons_of_mem _ he), fun x hx => ?_, hans⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hsub List.mem_cons_self
      · exact hq x hx

/-- Every query of a run against fixed functions is in the run's log, with its answer. -/
theorem mem_logFrom (A : MultiOracleComp spec α) (O : spec.Tables) {x : spec.Query}
    (hx : x ∈ A.queries O) : ⟨x, O x.1 x.2⟩ ∈ A.logFrom O [] :=
  (A.logFrom_spec O (log := []) (fun _ he => by cases he)).2.1 x hx

/-- **From a challenge to a bad answer of the log.** A query of a run has a bad answer in the
run's log if its answer is in the set of the query for the log before it. This is how a set that
is fixed before a challenge becomes a set of answers: it may depend on the queries before, and on
nothing after. -/
theorem hits_logFrom_of_mem_queries (A : MultiOracleComp spec α) (O : spec.Tables)
    {x : spec.Query} (hx : x ∈ A.queries O)
    {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)}
    (h : ∀ after before : spec.Log, A.logFrom O [] = after ++ ⟨x, O x.1 x.2⟩ :: before →
      O x.1 x.2 ∈ bad before x) :
    (A.logFrom O []).Hits bad :=
  OracleSpec.Log.hits_of_mem_split (A.mem_logFrom O hx) h

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- **The log of a random run is the log of a run against fixed functions.** Any functions that
agree with the final log of a random run leave that log, from the log that the run started
from. -/
theorem logFrom_of_mem_support {A : MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) (hlog : log.NodupKeys) {O : spec.Tables}
    (hO : ∀ e ∈ log', O e.1.1 e.1.2 = e.2) : A.logFrom O log = log' := by
  induction A generalizing log with
  | pure b =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    rfl
  | query i t k ih =>
    rw [runRandom] at h
    rw [logFrom]
    split at h
    · rename_i r hr
      have hsub := (runTables_of_mem_support h hlog).2.1
      have hOt : O i t = r := hO _ (hsub (List.of_mem_dlookup hr))
      simp only [hr, hOt]
      exact ih r h hlog
    · rename_i hnone
      obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hnodup : (⟨⟨i, t⟩, r⟩ :: log : spec.Log).NodupKeys :=
        List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnone, hlog⟩
      have hsub := (runTables_of_mem_support h hnodup).2.1
      have hOt : O i t = r := hO _ (hsub List.mem_cons_self)
      simp only [hnone, hOt]
      exact ih r h hnodup

/-- Every outcome of a random run comes from a run against fixed functions that leaves the same
log. -/
theorem exists_tables_log_of_mem_support {A : MultiOracleComp spec α} {a : α} {log : spec.Log}
    (h : (a, log) ∈ (A.runRandom []).support) :
    ∃ O : spec.Tables, A.runTables O = a ∧ A.logFrom O [] = log := by
  obtain ⟨hnodup, -, hrun⟩ := runTables_of_mem_support h List.nodupKeys_nil
  -- Extend the log to functions, anyhow outside it.
  let O : spec.Tables := fun i t => (log.dlookup ⟨i, t⟩).getD (Classical.arbitrary _)
  have hO : ∀ e ∈ log, O e.1.1 e.1.2 = e.2 := fun e he => by
    simp only [O, Option.mem_def.mp (List.mem_dlookup hnodup he), Option.getD_some]
  exact ⟨O, (hrun O hO).1, logFrom_of_mem_support h List.nodupKeys_nil hO⟩

/-! ## The union bound -/

/-- **A union bound over the ways that a run goes wrong.** Suppose that the log of every random
run that ends in `E` has one of the properties `Bad k`, for `k` in a finite set. Then the chance
of `E` is at most the sum of the chances of the properties. The event may depend on the log as
well as on the result. -/
theorem event_prob_le_of_support {κ : Type*} (s : Finset κ) {Bad : κ → spec.Log → Prop}
    {δ : κ → ℝ≥0∞} {A : MultiOracleComp spec α}
    (hBad : ∀ k ∈ s, (A.runRandom []).toOuterMeasure {y | Bad k y.2} ≤ δ k)
    {E : Set (α × spec.Log)}
    (hE : ∀ y ∈ (A.runRandom []).support, y ∈ E → ∃ k ∈ s, Bad k y.2) :
    (A.runRandom []).toOuterMeasure E ≤ ∑ k ∈ s, δ k := by
  calc _ ≤ (A.runRandom []).toOuterMeasure (⋃ k ∈ s, {y | Bad k y.2}) := by
        refine PMF.toOuterMeasure_mono _ ?_
        rintro y ⟨hy, hsupp⟩
        obtain ⟨k, hk, hbad⟩ := hE y hsupp hy
        exact Set.mem_biUnion hk hbad
    _ ≤ ∑ k ∈ s, (A.runRandom []).toOuterMeasure {y | Bad k y.2} :=
        measure_biUnion_finset_le s _
    _ ≤ _ := sum_le_sum hBad

/-- **From what a run against fixed functions shows to a probability.** Suppose that whenever a
run against fixed functions ends in `E`, its log has one of the properties `Bad k`, for `k` in a
finite set. Then a random run ends in `E` with probability at most the sum of the chances of the
properties. -/
theorem event_prob_le_of_breaks {κ : Type*} (s : Finset κ) {Bad : κ → spec.Log → Prop}
    {δ : κ → ℝ≥0∞} {A : MultiOracleComp spec α}
    (hBad : ∀ k ∈ s, (A.runRandom []).toOuterMeasure {y | Bad k y.2} ≤ δ k)
    {E : Set (α × spec.Log)}
    (hE : ∀ O : spec.Tables, (A.runTables O, A.logFrom O []) ∈ E →
      ∃ k ∈ s, Bad k (A.logFrom O [])) :
    (A.runRandom []).toOuterMeasure E ≤ ∑ k ∈ s, δ k := by
  refine event_prob_le_of_support s hBad ?_
  rintro ⟨a, log⟩ hsupp hy
  obtain ⟨O, rfl, rfl⟩ := exists_tables_log_of_mem_support hsupp
  exact hE O hy

/-! ## Bad answers of several kinds -/

variable [Fintype ι]

/-- A run with budget `q` gets a bad answer with probability at most `ε i` for each query to
each oracle `i`, if every answer of `i` is bad with probability at most `ε i`. This is
`hits_prob_le` with a chance that does not grow with the log. -/
theorem hits_prob_le_of_const {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)}
    {ε : ι → ℝ≥0∞}
    (hbad : ∀ (log : spec.Log) (x : spec.Query),
      (uniform (spec.range x.1)).toOuterMeasure (bad log x) ≤ ε x.1)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | y.2.Hits bad} ≤ ∑ i, q i * ε i := by
  calc _ ≤ ∑ i, ∑ _n ∈ range (q i), ε i :=
        hits_prob_le (ε := fun i _ => ε i) hbad hq (log := []) id
    _ = _ := by simp

end MultiOracleComp

end PQZcash.Oracle

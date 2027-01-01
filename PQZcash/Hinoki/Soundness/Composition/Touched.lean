module

public import PQZcash.Hinoki.Soundness.Composition.Blocks

@[expose] public section

/-!
# Tests that the first query to touch them starts

A family of tests `C s`, one for each start `s`, where each query belongs to the test of one
start at most. An adversary may ask the queries of a test in any order, so no one query is the
test's first. The test of `s` is started by the first query of the log that belongs to it, and
at that moment the log has none of its answers: its chance is the chance against fresh answers.

* `PassedAmong C Ok O asked`: against the functions `O`, the test of some start that is `Ok`
  asks at least one query, asks only queries among `asked`, and passes.
* `Passed C Ok log`: the same of a log, for some functions that give its answers.
* `passed_prob_le`: if a query that a test can ask belongs to the test (`In`), a query belongs
  to one test only, and each test passes against fresh answers with probability `δ` at most,
  then a computation ends with `Passed` with probability at most `δ` for each of its queries.
* `passed_logFrom`: a run that asks the queries of a test that passes has `Passed` in its log.

## What is proved

The bound, for every computation with a budget and every family of tests. Which tests a
verifier has, to which test a query belongs, and the chance of a test against fresh answers
are not proved here.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

variable {Start : Type}

/-- **A test of the family passes against fixed functions, among some queries**: for a start
that is `Ok`, the test asks a query, every query that it asks is among `asked`, and it
passes. -/
def PassedAmong (C : Start → Blake3Comp Bool) (Ok : Start → Prop) (O : blake3.Tables)
    (asked : List blake3.Query) : Prop :=
  ∃ s, Ok s ∧ (C s).queries O ≠ [] ∧ (∀ x ∈ (C s).queries O, x ∈ asked)
    ∧ (C s).runTables O = true

/-- A test that passes among some queries passes among any that hold them. -/
theorem PassedAmong.mono {C : Start → Blake3Comp Bool} {Ok : Start → Prop} {O : blake3.Tables}
    {asked asked' : List blake3.Query} (h : PassedAmong C Ok O asked)
    (hsub : ∀ x ∈ asked, x ∈ asked') : PassedAmong C Ok O asked' := by
  obtain ⟨s, hok, hne, hqueries, hpass⟩ := h
  exact ⟨s, hok, hne, fun x hx => hsub x (hqueries x hx), hpass⟩

/-- **A test of the family passes in a log**: against some functions that give the answers of
the log, among the queries of the log. -/
def Passed (C : Start → Blake3Comp Bool) (Ok : Start → Prop) (log : blake3.Log) : Prop :=
  ∃ O : blake3.Tables, (∀ e ∈ log, O e.1.1 e.1.2 = e.2) ∧ PassedAmong C Ok O log.keys

open Classical in
/-- The test that a query touches first: the start whose test the query belongs to, if the log
has no query of that test yet. -/
noncomputable def touchStarts (Ok : Start → Prop) (In : Start → blake3.Query → Prop)
    (log : blake3.Log) (x : blake3.Query) : List Start :=
  if h : ∃ s, Ok s ∧ In s x ∧ ∀ e ∈ log, ¬In s e.1 then [Classical.choose h] else []

/-- The first query of a test that is asked starts the test. -/
theorem mem_touchStarts {Ok : Start → Prop} {In : Start → blake3.Query → Prop}
    (hunique : ∀ s s' x, Ok s → Ok s' → In s x → In s' x → s = s') {log : blake3.Log}
    {x : blake3.Query} {s : Start} (hok : Ok s) (hx : In s x) (hlog : ∀ e ∈ log, ¬In s e.1) :
    s ∈ touchStarts Ok In log x := by
  have hex : ∃ s', Ok s' ∧ In s' x ∧ ∀ e ∈ log, ¬In s' e.1 := ⟨s, hok, hx, hlog⟩
  have hchoose : Classical.choose hex = s :=
    hunique _ _ x (Classical.choose_spec hex).1 hok (Classical.choose_spec hex).2.1 hx
  unfold touchStarts
  split
  · exact List.mem_singleton.mpr hchoose.symm
  · next h => exact absurd hex h

/-- **The chance that a test of the family passes.** Suppose that a query which the test of a
start can ask belongs to that start, that a query belongs to one start at most, and that each
test passes against fresh answers with probability at most `δ`. Then a computation ends with a
test that passes in its log with probability at most `δ` for each of its queries. -/
theorem passed_prob_le {α : Type} (C : Start → Blake3Comp Bool) {Ok : Start → Prop}
    (In : Start → blake3.Query → Prop)
    (hreach : ∀ s, Ok s → ∀ x, (C s).Reaches x → In s x)
    (hunique : ∀ s s' x, Ok s → Ok s' → In s x → In s' x → s = s') {δ : ℝ≥0∞}
    (hchance : ∀ s, Ok s → chance (C s) [] ≤ δ) {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | Passed C Ok y.2} ≤ ((∑ i, q i : ℕ) : ℝ≥0∞) * δ := by
  refine (MeasureTheory.measure_mono ?_).trans
    ((tests_prob_le C (touchStarts Ok In) (δ := fun _ => δ) (Excl := fun _ => False)
      (fun _ _ h => h) ?_ hq).trans_eq ?_)
  · rintro y ⟨O, hagrees, s, hok, hne, hqueries, hpass⟩
    -- The log has a query of the test, so one of its entries touched the test first.
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys (hqueries x hx)
    obtain ⟨after, e, before, hlog, he, hbefore⟩ := exists_split_last
      (P := fun e : Σ x : blake3.Query, blake3.range x.1 => In s e.1) y.2
      ⟨_, hr, hreach s hok x (reaches_of_mem_queries _ O hx)⟩
    refine ⟨not_false, s, ?_, ?_⟩
    · rw [hlog]
      exact mem_startedBy_append _ after e before (mem_touchStarts hunique hok he hbefore)
    · rw [chance_of_agrees _ O hagrees hqueries, hpass]
      rfl
  · intro log x _ _ _
    unfold touchStarts
    split
    · next h =>
      obtain ⟨hok, -, huntouched⟩ := Classical.choose_spec h
      have hsame := chance_of_untouched (C (Classical.choose h)) [] log
        fun e he hreached => huntouched e he (hreach _ hok _ hreached)
      rw [List.nil_append] at hsame
      rw [List.map_singleton, List.sum_singleton, hsame]
      exact hchance _ hok
    · exact zero_le
  · rw [Nat.cast_sum, Finset.sum_mul]

/-- **A test of a run that passes.** If a test of the family passes against the functions `O`
among the queries of a run against them, it passes in the log of the run. -/
theorem passed_logFrom {α : Type} {C : Start → Blake3Comp Bool} {Ok : Start → Prop}
    (A : Blake3Comp α) (O : blake3.Tables) (h : PassedAmong C Ok O (A.queries O)) :
    Passed C Ok (A.logFrom O []) :=
  ⟨O, (A.logFrom_spec O (log := []) fun _ he => by cases he).2.2,
    h.mono fun _ hx => List.mem_keys_of_mem (A.mem_logFrom O hx)⟩

end PQZcash.Hinoki.Composition

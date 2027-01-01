module

public import PQZcash.Oracle.Potential

@[expose] public section

/-!
# A test that asks first

A test of `PQZcash/Oracle/Potential.lean` is any computation with the oracles that returns a
truth value. The smallest tests ask the queries of one event and decide by a set that is fixed
before. Some sets are not fixed before: they depend on answers that nobody has asked for yet.
The test of such an event asks for those answers itself, and then goes on as the test for the
set that they give.

* `chance_bind_le`: the chance of a test `C >>= k` is at most `δ`, if the chance of every
  `k a` is at most `δ` when the log has, on top of what it had, any answers to queries that `C`
  can make. So the first part of a test costs nothing, as long as what follows has its chance
  whatever the first part was answered.
* `C.only P` is the computation `C` cut at its first query without the property `P`: it returns
  `none` there. It makes only queries with `P` (`of_reaches_only`), and against functions for
  which every query of `C` has `P`, it is `C` (`runTables_only`, `queries_only`). A test that
  asks first is cut in this way, so that its first part can make no query of what follows.
* `reaches_bind`: a query of `C >>= k` is one of `C`, or one of some `k a`.

## A test with one decisive answer

Some tests ask several queries of which one decides: whatever the other answers are, few
answers to that one make the test pass. The test need not ask it last.

* `chance_le_of_asked`: the chance of a test is at most `δ` given a log, if it is given the log
  with answers to the queries of a list on top. A fresh answer does not change the chance on
  average, so the answers may be fixed before the test runs.
* `chance_le_of_last`: take a test whose queries are in a list, whatever the answers, and a
  query `x` that the log has no answer to. If, for all functions, the answers to `x` for which
  the test passes against the functions with that answer have probability `δ` at most, the
  chance of the test given the log is `δ` at most. `patched log O` are the functions `O` with
  the answers of a log in the place of theirs.

## What is proved

These, for every computation. Which tests a verifier has is not proved here.
-/

namespace PQZcash.Oracle.MultiOracleComp

open Finset
open scoped ENNReal

variable {ι : Type*} {spec : OracleSpec ι}

/-! ## The queries of two computations in sequence -/

/-- A query that two computations in sequence make on some path is one of the first, or one of
the second after some result of the first. -/
theorem reaches_bind {α β : Type} {C : MultiOracleComp spec α} {k : α → MultiOracleComp spec β}
    {x : spec.Query} (h : (C >>= k).Reaches x) : C.Reaches x ∨ ∃ a, (k a).Reaches x := by
  induction C with
  | pure a => exact Or.inr ⟨a, h⟩
  | query i t f ih =>
    rcases reaches_query_iff.mp (show (MultiOracleComp.query i t fun r => f r >>= k).Reaches x
      from h) with rfl | ⟨r, hr⟩
    · exact Or.inl (.here i t f)
    · exact (ih r hr).imp_left fun h => .later r h

/-! ## A computation cut at a query -/

/-- **A computation cut at its first query without a property**: it goes on as the computation
does while the queries have the property `P`, and returns `none` at the first that has not. -/
def only {α : Type*} (P : spec.Query → Bool) :
    MultiOracleComp spec α → MultiOracleComp spec (Option α)
  | .pure a => .pure (some a)
  | .query i t k => if P ⟨i, t⟩ then .query i t fun r => only P (k r) else .pure none

/-- A cut computation makes only queries with the property. -/
theorem of_reaches_only {α : Type*} {P : spec.Query → Bool} {C : MultiOracleComp spec α}
    {x : spec.Query} (h : (C.only P).Reaches x) : P x = true := by
  induction C with
  | pure a => exact absurd h (not_reaches_pure _ _)
  | query i t k ih =>
    rw [only] at h
    split at h
    · next hP =>
      rcases reaches_query_iff.mp h with rfl | ⟨r, hr⟩
      · exact hP
      · exact ih r hr
    · exact absurd h (not_reaches_pure _ _)

/-- Against functions for which every query of a computation has the property, the cut
computation returns what the computation returns. -/
theorem runTables_only {α : Type*} {P : spec.Query → Bool} {C : MultiOracleComp spec α}
    (O : spec.Tables) (h : ∀ x ∈ C.queries O, P x = true) :
    (C.only P).runTables O = some (C.runTables O) := by
  induction C with
  | pure a => rfl
  | query i t k ih =>
    rw [only, ite_eq_left (h _ List.mem_cons_self)]
    exact ih (O i t) fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Against functions for which every query of a computation has the property, the cut
computation asks the queries of the computation. -/
theorem queries_only {α : Type*} {P : spec.Query → Bool} {C : MultiOracleComp spec α}
    (O : spec.Tables) (h : ∀ x ∈ C.queries O, P x = true) :
    (C.only P).queries O = C.queries O := by
  induction C with
  | pure a => rfl
  | query i t k ih =>
    rw [only, ite_eq_left (h _ List.mem_cons_self)]
    exact congrArg (List.cons _) (ih (O i t) fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## The chance of a test that asks first -/

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- **The chance of a test that asks first.** Take a computation `C` and a test `k a` for each
of its results. If the chance of every `k a` is at most `δ` given the log with any answers to
queries of `C` on top, then the chance of the test that runs `C` and goes on with the test of
its result is at most `δ` given the log. -/
theorem chance_bind_le {α : Type} (C : MultiOracleComp spec α)
    (k : α → MultiOracleComp spec Bool) {δ : ℝ≥0∞} (log : spec.Log)
    (h : ∀ (a : α) (rest : spec.Log), (∀ e ∈ rest, C.Reaches e.1) →
      chance (k a) (rest ++ log) ≤ δ) :
    chance (C >>= k) log ≤ δ := by
  induction C generalizing log with
  | pure a => exact h a [] fun _ he => by cases he
  | query i t f ih =>
    change chance (.query i t fun r => f r >>= k) log ≤ δ
    rw [chance_query]
    cases log.dlookup ⟨i, t⟩ with
    | some r => exact ih r log fun a rest hrest => h a rest fun e he => .later r (hrest e he)
    | none =>
      have hsum : ∑ r, uniform (spec.range i) r = 1 :=
        (tsum_fintype fun r => uniform (spec.range i) r).symm.trans (PMF.tsum_coe _)
      refine (sum_le_sum fun r _ => mul_le_mul_right
        (ih r (⟨⟨i, t⟩, r⟩ :: log) fun a rest hrest => ?_) _).trans_eq ?_
      · have hall : ∀ e ∈ rest ++ [(⟨⟨i, t⟩, r⟩ : Σ x : spec.Query, spec.range x.1)],
            (MultiOracleComp.query i t f).Reaches e.1 := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact .later r (hrest e he)
          · rw [List.mem_singleton.mp he]
            exact .here i t f
        have hle := h a _ hall
        rwa [List.append_assoc, List.singleton_append] at hle
      · rw [← sum_mul, hsum, one_mul]

/-! ## A test with one decisive answer -/

/-- The functions `O`, with the answers of a log in the place of theirs. -/
def patched (log : spec.Log) (O : spec.Tables) : spec.Tables :=
  fun i t => (log.dlookup ⟨i, t⟩).getD (O i t)

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- The patched functions give the answers of the log, if no query is in it twice. -/
theorem patched_agrees {log : spec.Log} (hnodup : log.NodupKeys) (O : spec.Tables) :
    ∀ e ∈ log, patched log O e.1.1 e.1.2 = e.2 := by
  rintro ⟨⟨i, t⟩, r⟩ he
  have hlookup : log.dlookup (⟨i, t⟩ : spec.Query) = some r :=
    List.mem_dlookup_iff hnodup |>.mpr he
  rw [patched, hlookup, Option.getD_some]

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- Patching with a log is patching with its first entry after the others. -/
theorem patched_cons (x : spec.Query) (r : spec.range x.1) (log : spec.Log) (O : spec.Tables) :
    patched (⟨x, r⟩ :: log) O = patched [⟨x, r⟩] (patched log O) := by
  funext i t
  by_cases h : (⟨i, t⟩ : spec.Query) = x
  · subst h
    rw [patched, patched, List.dlookup_cons_eq, List.dlookup_cons_eq]
    rfl
  · rw [patched, patched, List.dlookup_cons_ne _ _ h, List.dlookup_cons_ne _ _ h,
      List.dlookup_nil, Option.getD_none]
    rfl

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- The functions patched with one answer give it. -/
theorem patched_singleton_self (x : spec.Query) (r : spec.range x.1) (O : spec.Tables) :
    patched [⟨x, r⟩] O x.1 x.2 = r := by
  rw [patched, List.dlookup_cons_eq, Option.getD_some]

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- The functions patched with one answer are as they were at another query. -/
theorem patched_singleton_ne {x : spec.Query} (r : spec.range x.1) (O : spec.Tables) {i : ι}
    {t : spec.domain i} (h : (⟨i, t⟩ : spec.Query) ≠ x) : patched [⟨x, r⟩] O i t = O i t := by
  rw [patched, List.dlookup_cons_ne _ _ h, List.dlookup_nil, Option.getD_none]

/-- A test has chance `δ` at most given a log, if it has given the log with any answer to a
query that the log has no answer to. -/
theorem chance_le_of_fresh (C : MultiOracleComp spec Bool) {log : spec.Log} {x : spec.Query}
    (hx : log.dlookup x = none) {δ : ℝ≥0∞} (h : ∀ r, chance C (⟨x, r⟩ :: log) ≤ δ) :
    chance C log ≤ δ := by
  have hsum : ∑ r, uniform (spec.range x.1) r = 1 :=
    (tsum_fintype fun r => uniform (spec.range x.1) r).symm.trans (PMF.tsum_coe _)
  rw [← chance_cons C hx]
  refine (sum_le_sum fun r _ => mul_le_mul_right (h r) _).trans_eq ?_
  rw [← sum_mul, hsum, one_mul]

/-- **Answers may be fixed before a test runs.** A test has chance `δ` at most given a log in
which no query is twice, if it has given every such log that extends it by answers to queries
of a list, and has an answer to each query of the list. -/
theorem chance_le_of_asked (C : MultiOracleComp spec Bool) (xs : List spec.Query) {δ : ℝ≥0∞}
    {log : spec.Log} (hnodup : log.NodupKeys)
    (h : ∀ rest : spec.Log, (rest ++ log).NodupKeys → (∀ e ∈ rest, e.1 ∈ xs) →
      (∀ x ∈ xs, x ∈ (rest ++ log).keys) → chance C (rest ++ log) ≤ δ) :
    chance C log ≤ δ := by
  induction xs generalizing log with
  | nil => exact h [] hnodup (fun _ he => by cases he) fun _ hx => by cases hx
  | cons x xs ih =>
    by_cases hx : x ∈ log.keys
    · refine ih hnodup fun rest hnd hrest hall =>
        h rest hnd (fun e he => List.mem_cons_of_mem _ (hrest e he)) fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [List.keys_append]
        exact List.mem_append_right _ hx
      · exact hall y hy
    · refine chance_le_of_fresh C (List.dlookup_eq_none.mpr hx) fun r => ?_
      refine ih (List.nodupKeys_cons.mpr ⟨hx, hnodup⟩) fun rest hnd hrest hall => ?_
      have hsplit : rest ++ (⟨x, r⟩ : Σ x : spec.Query, spec.range x.1) :: log
          = (rest ++ [⟨x, r⟩]) ++ log := by
        rw [List.append_assoc, List.singleton_append]
      rw [hsplit] at hnd hall ⊢
      refine h _ hnd (fun e he => ?_) fun y hy => ?_
      · rcases List.mem_append.mp he with he | he
        · exact List.mem_cons_of_mem _ (hrest e he)
        · rw [List.mem_singleton.mp he]
          exact List.mem_cons_self
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [List.keys_append, List.keys_append]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
        · exact hall y hy

/-- **A test with one decisive answer.** Take a test whose queries are in a list, against all
functions, a log in which no query is twice, and a query `x` that the log has no answer to.
If, for all functions, the answers to `x` for which the test passes against the functions with
that answer have probability `δ` at most, the chance of the test given the log is `δ` at
most. -/
theorem chance_le_of_last (C : MultiOracleComp spec Bool) (x : spec.Query)
    (ys : List spec.Query) {δ : ℝ≥0∞} {log : spec.Log} (hnodup : log.NodupKeys)
    (hx : x ∉ log.keys) (hqueries : ∀ (O : spec.Tables), ∀ y ∈ C.queries O, y ∈ ys)
    (hcount : ∀ O : spec.Tables,
      (uniform (spec.range x.1)).toOuterMeasure
        {r | C.runTables (patched [⟨x, r⟩] O) = true} ≤ δ) :
    chance C log ≤ δ := by
  classical
  refine chance_le_of_asked C (ys.filter fun y => y ≠ x) hnodup fun rest hnd hrest hall => ?_
  -- The log has an answer to every query of the test but `x`, and none to `x`.
  have hfresh : x ∉ (rest ++ log).keys := by
    rw [List.keys_append]
    intro hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      exact (of_decide_eq_true (List.mem_filter.mp (hrest e he)).2) rfl
    · exact hx hmem
  let O₀ : spec.Tables := fun i _ => Classical.arbitrary (spec.range i)
  have hterm (r : spec.range x.1) : chance C (⟨x, r⟩ :: (rest ++ log))
      = if C.runTables (patched [⟨x, r⟩] (patched (rest ++ log) O₀)) = true then 1 else 0 := by
    rw [← patched_cons]
    refine chance_of_agrees C _
      (patched_agrees (List.nodupKeys_cons.mpr ⟨hfresh, hnd⟩) O₀) fun y hy => ?_
    by_cases hyx : y = x
    · rw [hyx]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (hall y (List.mem_filter.mpr ⟨hqueries _ y hy, decide_eq_true hyx⟩))
  rw [← chance_cons C (List.dlookup_eq_none.mpr hfresh)]
  refine le_of_eq_of_le ?_ (hcount (patched (rest ++ log) O₀))
  rw [PMF.toOuterMeasure_apply_fintype]
  refine sum_congr rfl fun r _ => ?_
  rw [hterm r, Set.indicator_apply]
  by_cases hr : C.runTables (patched [⟨x, r⟩] (patched (rest ++ log) O₀)) = true
  · rw [ite_eq_left hr, mul_one]
    exact (ite_eq_left (show r ∈ {r | _} from hr)).symm
  · rw [ite_eq_right hr, mul_zero]
    exact (ite_eq_right (show r ∉ {r | _} from hr)).symm

end PQZcash.Oracle.MultiOracleComp

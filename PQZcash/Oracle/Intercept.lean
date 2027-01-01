module

public import PQZcash.Oracle.Breaks

@[expose] public section

/-!
# A computation that asks more before each of its queries

A set of bad answers may depend on the log before its query. For a set that depends on answers
which a prover may ask for late, the log before the query does not hold them. This file has the
way out: bound the chance in a computation that asks for them first.

`intercept pre A` is the computation `A` in which each query `x` comes after the queries of
`pre x`, whose result is thrown away.

## What is proved

* `runTables_intercept`: against fixed functions it has the result of `A`.
* `queries_intercept`: its queries are those of `A`, each after the queries of `pre` of it.
* `QueryBound.intercept`: if `A` makes at most `q i` queries to each oracle `i`, and `pre` of a
  query to `i` at most `p i j` queries to each oracle `j`, it makes at most
  `q j + ∑ i, q i * p i j` queries to `j`.
* `logFrom_eq_record`: the log of a run against fixed functions is a function of the list of its
  queries, `record`. `record_split` says what is before an entry of such a log: the log of the
  queries before the first that asked for it.
* `pre_mem_keys_of_intercept`: in the log of `intercept pre A` against fixed functions, the
  queries of `pre x` come before the entry of a query `x` of `A`, if no `pre` of a query of `A`
  asks `x`.
* `outcome_intercept` and `intercept_prob_eq`: against random oracles the result of
  `intercept pre A` has the distribution of the result of `A`. A query that is asked early gets
  the answer that it would get late (`outcome_presample`, `outcome_after`).

So an event of the result of `A` has the chance that it has for `intercept pre A`, and a bound
for the second, with sets that depend on the log of the second, is a bound for the first.

## What is not here

Nothing here says what to ask: `pre` is any function from queries to computations.
-/

namespace PQZcash.Oracle

open scoped ENNReal

namespace MultiOracleComp

universe u

variable {ι : Type*} {spec : OracleSpec ι} {α β : Type u}

/-! ## The computation -/

/-- **Ask more before each query.** The computation `A`, in which each query `x` comes after
the computation `pre x`, whose result is thrown away. -/
def intercept (pre : spec.Query → MultiOracleComp spec β) :
    MultiOracleComp spec α → MultiOracleComp spec α
  | .pure a => .pure a
  | .query i t k => (pre ⟨i, t⟩).bind fun _ => .query i t fun r => intercept pre (k r)

/-- Against fixed functions, the computation with the queries of `pre` has the result of the
computation without them. -/
theorem runTables_intercept (pre : spec.Query → MultiOracleComp spec β)
    (A : MultiOracleComp spec α) (O : spec.Tables) :
    (intercept pre A).runTables O = A.runTables O := by
  induction A with
  | pure a => rfl
  | query i t k ih =>
    change ((pre ⟨i, t⟩ >>= fun _ => MultiOracleComp.query i t fun r => intercept pre (k r))
      : MultiOracleComp spec α).runTables O = _
    rw [runTables_bind]
    exact ih (O i t)

/-- The queries of the computation with the queries of `pre`: those of the computation without
them, each after the queries of `pre` of it. -/
theorem queries_intercept (pre : spec.Query → MultiOracleComp spec β)
    (A : MultiOracleComp spec α) (O : spec.Tables) :
    (intercept pre A).queries O
      = (A.queries O).flatMap fun x => (pre x).queries O ++ [x] := by
  induction A with
  | pure a => rfl
  | query i t k ih =>
    change ((pre ⟨i, t⟩ >>= fun _ => MultiOracleComp.query i t fun r => intercept pre (k r))
      : MultiOracleComp spec α).queries O = _
    rw [queries_bind, queries, queries, List.flatMap_cons, ih (O i t), List.append_assoc]
    rfl

/-- **The budget with the queries of `pre`.** If `A` makes at most `q i` queries to each oracle
`i`, and `pre` of a query to `i` makes at most `p i j` queries to each oracle `j`, then the
computation with the queries of `pre` makes at most `q j + ∑ i, q i * p i j` queries to `j`. -/
theorem QueryBound.intercept [DecidableEq ι] [Fintype ι]
    {pre : spec.Query → MultiOracleComp spec β} {p : ι → ι → ℕ}
    (hpre : ∀ x : spec.Query, (pre x).QueryBound (p x.1)) {A : MultiOracleComp spec α}
    {q : ι → ℕ} (hA : A.QueryBound q) :
    (MultiOracleComp.intercept pre A).QueryBound fun j => q j + ∑ i, q i * p i j := by
  induction hA with
  | pure a q => exact .pure a _
  | @query i t k q _ ih =>
    have hquery := QueryBound.query (t := t) ih
    have hbind := QueryBound.bind (hpre ⟨i, t⟩) fun _ => hquery
    refine QueryBound.mono hbind fun j => le_of_eq ?_
    have hsum : ∑ m, Function.update q i (q i + 1) m * p m j
        = ∑ m, q m * p m j + p i j := by
      have hterm : ∀ m, Function.update q i (q i + 1) m * p m j
          = q m * p m j + if m = i then p i j else 0 := by
        intro m
        rcases eq_or_ne m i with rfl | hm
        · simp only [Function.update_self, ↓reduceIte, Nat.add_mul, Nat.one_mul]
        · simp only [Function.update_of_ne hm, hm, ↓reduceIte, Nat.add_zero]
      rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      omega
    · simp only [Function.update_of_ne hj]
      omega

/-! ## The log of a run, by its queries -/

section Log

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- The log that a list of queries leaves against fixed functions, after a log of earlier
queries: each new query with its answer, newest first. -/
def record (O : spec.Tables) : List spec.Query → spec.Log → spec.Log
  | [], log => log
  | x :: xs, log =>
    match log.dlookup x with
    | some _ => record O xs log
    | none => record O xs (⟨x, O x.1 x.2⟩ :: log)

/-- **The log of a run is the log of its queries.** -/
theorem logFrom_eq_record (A : MultiOracleComp spec α) (O : spec.Tables) (log : spec.Log) :
    A.logFrom O log = record O (A.queries O) log := by
  induction A generalizing log with
  | pure a => rfl
  | query i t k ih =>
    rw [logFrom, queries, record]
    cases hl : log.dlookup (⟨i, t⟩ : spec.Query) with
    | some r => exact ih _ _
    | none => exact ih _ _

/-- A query of the list is in the log that the list leaves. -/
theorem mem_keys_record (O : spec.Tables) {xs : List spec.Query} {log : spec.Log}
    {z : spec.Query} (h : z ∈ xs ∨ z ∈ log.keys) : z ∈ (record O xs log).keys := by
  induction xs generalizing log with
  | nil => exact h.resolve_left (by simp)
  | cons y ys ih =>
    rw [record]
    split
    · rename_i r hr
      refine ih ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (List.mem_keys_of_mem (List.of_mem_dlookup hr))
        · exact .inl h
      · exact .inr h
    · refine ih ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (by simp)
        · exact .inl h
      · exact .inr (by simp [h])

/-- An entry of the log that a list of queries leaves is of a query of the list, or was in the
log that the list started from. -/
theorem mem_of_mem_record (O : spec.Tables) {xs : List spec.Query} {log : spec.Log}
    {e : Σ x : spec.Query, spec.range x.1} (h : e ∈ record O xs log) : e.1 ∈ xs ∨ e ∈ log := by
  induction xs generalizing log with
  | nil => exact .inr h
  | cons y ys ih =>
    rw [record] at h
    split at h
    · rcases ih h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
    · rcases ih h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h

/-- What is before an entry of the log that a list of queries leaves: the entry was in the log
that the list started from, or what is before it is the log that the queries before the first
that asked for it leave. -/
theorem record_split_aux (O : spec.Tables) {xs : List spec.Query} {log after before : spec.Log}
    {x : spec.Query} {r : spec.range x.1}
    (h : record O xs log = after ++ ⟨x, r⟩ :: before) :
    (∃ earlier : spec.Log, log = earlier ++ ⟨x, r⟩ :: before)
      ∨ ∃ xs₁ xs₂, xs = xs₁ ++ x :: xs₂ ∧ x ∉ xs₁ ∧ x ∉ log.keys
        ∧ before = record O xs₁ log := by
  induction xs generalizing log with
  | nil => exact .inl ⟨after, h⟩
  | cons y ys ih =>
    rw [record] at h
    split at h
    · rename_i found hfound
      rcases ih h with hlog | ⟨xs₁, xs₂, hxs, hnot, hkeys, hbefore⟩
      · exact .inl hlog
      · have hne : x ≠ y := fun hxy =>
          hkeys (hxy ▸ List.mem_keys_of_mem (List.of_mem_dlookup hfound))
        refine .inr ⟨y :: xs₁, xs₂, by rw [hxs]; rfl, ?_, hkeys, ?_⟩
        · exact fun hmem => (List.mem_cons.mp hmem).elim hne hnot
        · rw [record, hfound]
          exact hbefore
    · rename_i hnone
      rcases ih h with ⟨earlier, hlog⟩ | ⟨xs₁, xs₂, hxs, hnot, hkeys, hbefore⟩
      · cases earlier with
        | nil =>
          rw [List.nil_append, List.cons.injEq] at hlog
          obtain ⟨hentry, rfl⟩ := hlog
          have hxy : y = x := congrArg Sigma.fst hentry
          subst hxy
          exact .inr ⟨[], ys, rfl, by simp, List.dlookup_eq_none.mp hnone, rfl⟩
        | cons e earlier =>
          rw [List.cons_append, List.cons.injEq] at hlog
          exact .inl ⟨earlier, hlog.2⟩
      · have hne : x ≠ y := fun hxy => hkeys (by simp [hxy])
        refine .inr ⟨y :: xs₁, xs₂, by rw [hxs]; rfl, ?_, ?_, ?_⟩
        · exact fun hmem => (List.mem_cons.mp hmem).elim hne hnot
        · exact fun hmem => hkeys (by simp [hmem])
        · rw [record, hnone]
          exact hbefore

/-- **What is before an entry of the log of a list of queries**: the log of the queries before
the first that asked for it. -/
theorem record_split (O : spec.Tables) {xs : List spec.Query} {after before : spec.Log}
    {x : spec.Query} {r : spec.range x.1} (h : record O xs [] = after ++ ⟨x, r⟩ :: before) :
    ∃ xs₁ xs₂, xs = xs₁ ++ x :: xs₂ ∧ x ∉ xs₁ ∧ before = record O xs₁ [] := by
  rcases record_split_aux O h with ⟨earlier, hlog⟩ | ⟨xs₁, xs₂, hxs, hnot, -, hbefore⟩
  · exact absurd hlog (by simp)
  · exact ⟨xs₁, xs₂, hxs, hnot, hbefore⟩

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- In queries that each come after the queries of `pre` of it, what is before the first query
`x` holds the queries of `pre x`, if no `pre` asks `x`. -/
theorem pre_subset_of_flatMap {P : spec.Query → List spec.Query} {x : spec.Query} :
    ∀ {qs xs₁ xs₂ : List spec.Query}, x ∈ qs → (∀ y ∈ qs, x ∉ P y) →
      (qs.flatMap fun y => P y ++ [y]) = xs₁ ++ x :: xs₂ → x ∉ xs₁ → P x ⊆ xs₁
  | [], _, _, hx, _, _, _ => absurd hx (by simp)
  | y :: qs, xs₁, xs₂, hx, hP, h, hnot => by
    rw [List.flatMap_cons, List.append_assoc] at h
    have hPy : x ∉ P y := hP y List.mem_cons_self
    rcases List.append_eq_append_iff.mp h with ⟨c, hxs, hrest⟩ | ⟨c, hPc, hrest⟩
    · -- The queries of `pre y` are all before `x`.
      rw [hxs] at hnot ⊢
      rcases eq_or_ne y x with rfl | hne
      · cases c with
        | nil => exact fun z hz => List.mem_append_left _ hz
        | cons e c =>
          rw [List.singleton_append, List.cons_append, List.cons.injEq] at hrest
          exact absurd (List.mem_append_right _ (hrest.1 ▸ List.mem_cons_self)) hnot
      · cases c with
        | nil =>
          rw [List.singleton_append, List.nil_append, List.cons.injEq] at hrest
          exact absurd hrest.1 hne
        | cons e c =>
          rw [List.singleton_append, List.cons_append, List.cons.injEq] at hrest
          have hx' : x ∈ qs := (List.mem_cons.mp hx).resolve_left hne.symm
          have hsub := pre_subset_of_flatMap hx' (fun z hz => hP z (List.mem_cons_of_mem _ hz))
            hrest.2 fun hmem => hnot (List.mem_append_right _ (List.mem_cons_of_mem _ hmem))
          exact fun z hz => List.mem_append_right _ (List.mem_cons_of_mem _ (hsub hz))
    · -- The first `x` would be a query of `pre y`.
      cases c with
      | nil =>
        rw [List.append_nil] at hPc
        rw [List.nil_append] at hrest
        rw [← hPc]
        rcases eq_or_ne y x with rfl | hne
        · exact List.Subset.refl _
        · rw [List.singleton_append, List.cons.injEq] at hrest
          exact absurd hrest.1 hne.symm
      | cons e c =>
        rw [List.cons_append, List.cons.injEq] at hrest
        exact absurd (hPc ▸ List.mem_append_right _ (hrest.1 ▸ List.mem_cons_self)) hPy

/-- An entry of the log of the computation with the queries of `pre` is of a query of `A`, or
of a query of `pre` of one. -/
theorem mem_queries_of_mem_logFrom_intercept (pre : spec.Query → MultiOracleComp spec β)
    (A : MultiOracleComp spec α) (O : spec.Tables) {e : Σ x : spec.Query, spec.range x.1}
    (h : e ∈ (intercept pre A).logFrom O []) :
    e.1 ∈ A.queries O ∨ ∃ y ∈ A.queries O, e.1 ∈ (pre y).queries O := by
  rw [logFrom_eq_record, queries_intercept] at h
  rcases mem_of_mem_record O h with h | h
  · obtain ⟨y, hy, hmem⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact .inr ⟨y, hy, hmem⟩
    · rw [List.mem_singleton.mp hmem]
      exact .inl hy
  · exact absurd h (by simp)

/-- **The queries of `pre` are before the query.** Take a query `x` of `A` against fixed
functions that no `pre` of a query of `A` asks. In the log of the computation with the queries
of `pre`, every query of `pre x` has its entry before the entry of `x`. -/
theorem pre_mem_keys_of_intercept (pre : spec.Query → MultiOracleComp spec β)
    (A : MultiOracleComp spec α) (O : spec.Tables) {x : spec.Query} (hx : x ∈ A.queries O)
    (hpre : ∀ y ∈ A.queries O, x ∉ (pre y).queries O) {after before : spec.Log}
    {r : spec.range x.1}
    (hlog : (intercept pre A).logFrom O [] = after ++ ⟨x, r⟩ :: before) :
    ∀ z ∈ (pre x).queries O, z ∈ before.keys := by
  rw [logFrom_eq_record, queries_intercept] at hlog
  obtain ⟨xs₁, xs₂, hxs, hnot, hbefore⟩ := record_split O hlog
  intro z hz
  rw [hbefore]
  exact mem_keys_record O (.inl (pre_subset_of_flatMap (P := fun y => (pre y).queries O) hx hpre
    hxs hnot hz))

end Log

/-! ## Random oracles -/

section Random

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- A random run of two computations in sequence runs the first, and then the second from the
log that the first leaves. -/
theorem runRandom_bind (A : MultiOracleComp spec α) (f : α → MultiOracleComp spec β)
    (log : spec.Log) :
    (A.bind f).runRandom log = (A.runRandom log).bind fun y => (f y.1).runRandom y.2 := by
  induction A generalizing log with
  | pure a =>
    change (f a).runRandom log = _
    rw [runRandom, PMF.pure_bind]
  | query i t k ih =>
    change (MultiOracleComp.query i t fun r => (k r).bind f).runRandom log = _
    rw [runRandom, runRandom]
    split
    · exact ih _ _
    · simp only [ih]
      rw [PMF.bind_bind]

/-- The distribution of the result of a random run, from a log of earlier queries. -/
noncomputable def outcome (A : MultiOracleComp spec α) (log : spec.Log) : PMF α :=
  (A.runRandom log).map Prod.fst

/-- A computation that only returns gives its result. -/
theorem outcome_pure (a : α) (log : spec.Log) :
    outcome (.pure a : MultiOracleComp spec α) log = PMF.pure a := by
  rw [outcome, runRandom, PMF.pure_map]

/-- A query that the log holds gets the log's answer. -/
theorem outcome_query_some {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {log : spec.Log} {r : spec.range i}
    (h : log.dlookup (⟨i, t⟩ : spec.Query) = some r) :
    outcome (.query i t k) log = outcome (k r) log := by
  rw [outcome, runRandom, h]
  rfl

/-- A query that the log does not hold gets a uniform answer. -/
theorem outcome_query_none {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {log : spec.Log}
    (h : log.dlookup (⟨i, t⟩ : spec.Query) = none) :
    outcome (.query i t k) log
      = (uniform (spec.range i)).bind fun r => outcome (k r) (⟨⟨i, t⟩, r⟩ :: log) := by
  rw [outcome, runRandom, h]
  exact PMF.map_bind _ _ _

/-- The result of a random run depends on the log only by the answers that it holds. -/
theorem outcome_congr (A : MultiOracleComp spec α) {log log' : spec.Log}
    (h : ∀ x : spec.Query, log.dlookup x = log'.dlookup x) : outcome A log = outcome A log' := by
  induction A generalizing log log' with
  | pure a => rw [outcome_pure, outcome_pure]
  | query i t k ih =>
    cases hl : log.dlookup (⟨i, t⟩ : spec.Query) with
    | none =>
      rw [outcome_query_none hl, outcome_query_none ((h _).symm.trans hl)]
      congr 1
      funext r
      refine ih r fun x => ?_
      by_cases hx : x = ⟨i, t⟩
      · subst hx
        rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
      · rw [List.dlookup_cons_ne _ _ hx, List.dlookup_cons_ne _ _ hx]
        exact h x
    | some r =>
      rw [outcome_query_some hl, outcome_query_some ((h _).symm.trans hl)]
      exact ih r h

/-- **An answer that is drawn early.** If the log does not hold a query, drawing its answer
before the run gives the result the distribution that it has without. -/
theorem outcome_presample (A : MultiOracleComp spec α) {log : spec.Log} {j : ι}
    {s : spec.domain j} (h : log.dlookup (⟨j, s⟩ : spec.Query) = none) :
    ((uniform (spec.range j)).bind fun r => outcome A (⟨⟨j, s⟩, r⟩ :: log)) = outcome A log := by
  induction A generalizing log with
  | pure a =>
    simp only [outcome_pure]
    exact PMF.bind_const _ _
  | query i t k ih =>
    by_cases hx : (⟨i, t⟩ : spec.Query) = ⟨j, s⟩
    · cases hx
      rw [outcome_query_none h]
      congr 1
      funext r
      exact outcome_query_some (List.dlookup_cons_eq _ _ _)
    · cases hl : log.dlookup (⟨i, t⟩ : spec.Query) with
      | some found =>
        have hstep : ∀ r : spec.range j,
            outcome (.query i t k) (⟨⟨j, s⟩, r⟩ :: log)
              = outcome (k found) (⟨⟨j, s⟩, r⟩ :: log) := fun r =>
          outcome_query_some (by rw [List.dlookup_cons_ne _ _ hx, hl])
        simp only [hstep]
        rw [outcome_query_some hl]
        exact ih found h
      | none =>
        have hstep : ∀ r : spec.range j,
            outcome (.query i t k) (⟨⟨j, s⟩, r⟩ :: log)
              = (uniform (spec.range i)).bind fun r' =>
                outcome (k r') (⟨⟨i, t⟩, r'⟩ :: ⟨⟨j, s⟩, r⟩ :: log) := fun r =>
          outcome_query_none (by rw [List.dlookup_cons_ne _ _ hx, hl])
        simp only [hstep]
        rw [outcome_query_none hl, PMF.bind_comm]
        congr 1
        funext r'
        have hswap : ∀ r : spec.range j,
            outcome (k r') (⟨⟨i, t⟩, r'⟩ :: ⟨⟨j, s⟩, r⟩ :: log)
              = outcome (k r') (⟨⟨j, s⟩, r⟩ :: ⟨⟨i, t⟩, r'⟩ :: log) := fun r =>
          outcome_congr (k r') fun x => by
            by_cases hxi : x = ⟨i, t⟩
            · subst hxi
              rw [List.dlookup_cons_eq, List.dlookup_cons_ne _ _ hx, List.dlookup_cons_eq]
            · by_cases hxj : x = ⟨j, s⟩
              · subst hxj
                rw [List.dlookup_cons_ne _ _ hxi, List.dlookup_cons_eq, List.dlookup_cons_eq]
              · rw [List.dlookup_cons_ne _ _ hxi, List.dlookup_cons_ne _ _ hxj,
                  List.dlookup_cons_ne _ _ hxj, List.dlookup_cons_ne _ _ hxi]
        simp only [hswap]
        exact ih r' (by rw [List.dlookup_cons_ne _ _ (Ne.symm hx), h])

/-- **A computation that runs first.** Running any computation before, and throwing its result
away, gives the result of a random run the distribution that it has without. -/
theorem outcome_after (P : MultiOracleComp spec β) (A : MultiOracleComp spec α)
    (log : spec.Log) : ((P.runRandom log).bind fun y => outcome A y.2) = outcome A log := by
  induction P generalizing log with
  | pure b => rw [runRandom, PMF.pure_bind]
  | query j s k ih =>
    rw [runRandom]
    split
    · exact ih _ log
    · rename_i hnone
      rw [PMF.bind_bind]
      simp only [ih]
      exact outcome_presample A hnone

/-- **The result with the queries of `pre` has the distribution of the result without them**,
against random oracles and from any log. -/
theorem outcome_intercept (pre : spec.Query → MultiOracleComp spec β)
    (A : MultiOracleComp spec α) (log : spec.Log) :
    outcome (intercept pre A) log = outcome A log := by
  induction A generalizing log with
  | pure a => rfl
  | query i t k ih =>
    have hbind : outcome (intercept pre (.query i t k)) log
        = ((pre ⟨i, t⟩).runRandom log).bind fun y =>
          outcome (.query i t fun r => intercept pre (k r)) y.2 := by
      change ((((pre ⟨i, t⟩).bind fun _ =>
        MultiOracleComp.query i t fun r => intercept pre (k r)).runRandom log).map Prod.fst) = _
      rw [runRandom_bind, PMF.map_bind]
      rfl
    rw [hbind, outcome_after]
    cases hl : log.dlookup (⟨i, t⟩ : spec.Query) with
    | none =>
      rw [outcome_query_none hl, outcome_query_none hl]
      congr 1
      funext r
      exact ih r _
    | some r =>
      rw [outcome_query_some hl, outcome_query_some hl]
      exact ih r log

/-- **An event of the result has the same chance with the queries of `pre`.** -/
theorem intercept_prob_eq (pre : spec.Query → MultiOracleComp spec β)
    (A : MultiOracleComp spec α) (E : Set α) :
    ((intercept pre A).runRandom []).toOuterMeasure {y | y.1 ∈ E}
      = (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} := by
  have h := congrArg (fun p : PMF α => p.toOuterMeasure E) (outcome_intercept pre A [])
  simp only [outcome, PMF.toOuterMeasure_map_apply] at h
  exact h

end Random

end MultiOracleComp

end PQZcash.Oracle

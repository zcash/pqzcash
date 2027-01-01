module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Sigma
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PQZcash.Oracle.Comp

@[expose] public section

/-!
# Random oracles

`runRandom` runs a computation against independent random oracles. A new query gets a uniform
answer, and a repeated query gets the same answer as before. The result comes with the log of
queries and answers, which is where a security argument looks for what went wrong.

## Bounds

* `hits_prob_le` is the general bound. If each answer is bad with some small probability, given
  the queries before it, then a run with a query budget rarely gets any bad answer.
* `projCollision_prob_le` is the birthday bound for answers compared through a function `f`, such
  as their first half: an answer is bad if it agrees under `f` with one that the same oracle gave
  before. `collision_prob_le` is the case in which `f` is the identity.

## From fixed functions to probabilities

A reduction works with fixed functions. It takes a run that ends in some event, and finds something
among that run's queries. Three theorems turn this into a bound on the event for random oracles:

* `event_prob_le_of_collision`, when the reduction finds a `Collision`;
* `event_prob_le_of_projCollision`, when it finds a `ProjCollision`, a collision of the answers
  compared through a function;
* `event_prob_le_of_hit`, when it finds an answer in a set that is fixed for the query.

## Adversaries

Every query-bounded theorem in this file is in the classical random-oracle model: an adversary asks
one classical point per query, not a quantum superposition. The lift of these bounds to a quantum
adversary is not done.

The adversary has no coins of its own. The bounds hold for every computation, so they hold for
each way that an adversary's coins could fall.
-/

namespace PQZcash.Oracle

open Finset MeasureTheory
open scoped ENNReal

/-! ## The uniform distribution -/

section Uniform

variable (α : Type*) [Fintype α] [Nonempty α]

/-- The uniform distribution on a finite type. It is defined here because Mathlib's own uniform
distribution on a finite type is a measure rather than a `PMF`, and the experiment below composes
`PMF`s. -/
noncomputable def uniform : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) <| by
    rw [sum_const, card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

variable {α}

/-- The uniform probability of a set is its share of the elements. -/
theorem uniform_apply_set (s : Set α) :
    (uniform α).toOuterMeasure s = s.ncard / Fintype.card α := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, Set.ncard_eq_toFinset_card', div_eq_mul_inv,
    ← nsmul_eq_mul, ← sum_const, ← sum_indicator_subset _ (subset_univ s.toFinset)]
  exact sum_congr rfl fun x _ => by simp [Set.indicator_apply, uniform]

end Uniform

variable {ι : Type*} {spec : OracleSpec ι}

/-! ## The experiment -/

/-- The queries made so far with their answers, newest first. -/
abbrev OracleSpec.Log (spec : OracleSpec ι) := List (Σ x : spec.Query, spec.range x.1)

/-- The number of queries in a log to one oracle. -/
def OracleSpec.Log.count [DecidableEq ι] (log : spec.Log) (i : ι) : ℕ :=
  log.countP fun e => e.1.1 = i

namespace MultiOracleComp

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α : Type*}

/-- Run a computation against independent random oracles, from a log of earlier queries. A new
query gets a uniform answer, and a repeated one gets the answer in the log. The result comes with
the log of the whole run. -/
noncomputable def runRandom : MultiOracleComp spec α → spec.Log → PMF (α × spec.Log)
  | .pure a, log => PMF.pure (a, log)
  | .query i t k, log =>
    match log.dlookup ⟨i, t⟩ with
    | some r => (k r).runRandom log
    | none => (uniform (spec.range i)).bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)

/-- **A random run is a run against fixed functions.** Any functions that agree with the final log
give the same result, and the log holds every query that this run makes. So what a reduction finds
in a run against fixed functions is in the log of the random run. -/
theorem runTables_of_mem_support {A : MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) (hlog : log.NodupKeys) :
    log'.NodupKeys ∧ log ⊆ log' ∧ ∀ O : spec.Tables, (∀ e ∈ log', O e.1.1 e.1.2 = e.2) →
      A.runTables O = a ∧ A.queries O ⊆ log'.keys := by
  induction A generalizing log with
  | pure b =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact ⟨hlog, List.Subset.refl _, fun O _ => ⟨rfl, List.nil_subset _⟩⟩
  | query i t k ih =>
    rw [runRandom] at h
    split at h
    · rename_i r hr
      obtain ⟨hnodup, hsub, hrun⟩ := ih r h hlog
      refine ⟨hnodup, hsub, fun O hO => ?_⟩
      have hmem := hsub (List.of_mem_dlookup hr)
      have hOt : O i t = r := hO _ hmem
      rw [runTables, queries, hOt]
      exact ⟨(hrun O hO).1, List.cons_subset.mpr ⟨List.mem_keys_of_mem hmem, (hrun O hO).2⟩⟩
    · rename_i hnone
      obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨hnodup, hsub, hrun⟩ :=
        ih r h (List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnone, hlog⟩)
      refine ⟨hnodup, (List.cons_subset.mp hsub).2, fun O hO => ?_⟩
      have hmem := (List.cons_subset.mp hsub).1
      have hOt : O i t = r := hO _ hmem
      rw [runTables, queries, hOt]
      exact ⟨(hrun O hO).1, List.cons_subset.mpr ⟨List.mem_keys_of_mem hmem, (hrun O hO).2⟩⟩

end MultiOracleComp

/-! ## Bad answers -/

/-- Some answer in the log was bad when it was given. `bad log x` is the set of bad answers to the
query `x` after the queries in `log`. -/
def OracleSpec.Log.Hits (bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)) :
    spec.Log → Prop
  | [] => False
  | ⟨x, r⟩ :: log => r ∈ bad log x ∨ Hits bad log

namespace MultiOracleComp

variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type*}

/-- **The cost of a query (classical ROM).** Suppose that an answer of oracle `i` is bad with
probability at most `ε i n`, where `n` is the number of queries that `i` has answered before. Then
a run with a budget `q` of classical queries gets a bad answer with probability at most the sum of
`ε i n` over the queries it can make.

Bad answers may depend on the log so far. For a collision they are the earlier answers, and for a
preimage hit they are a set of targets that is fixed before the query. The lift to a quantum
adversary is not done. -/
theorem hits_prob_le {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)}
    {ε : ι → ℕ → ℝ≥0∞}
    (hbad : ∀ (log : spec.Log) (x : spec.Query),
      (uniform (spec.range x.1)).toOuterMeasure (bad log x) ≤ ε x.1 (log.count x.1))
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) {log : spec.Log}
    (hlog : ¬log.Hits bad) :
    (A.runRandom log).toOuterMeasure {y | y.2.Hits bad} ≤
      ∑ i, ∑ n ∈ range (q i), ε i (log.count i + n) := by
  induction hq generalizing log with
  | pure a q =>
    rw [runRandom, PMF.toOuterMeasure_pure_apply, ite_eq_right (by exact hlog)]
    exact zero_le
  | @query i t k q _ ih =>
    rw [runRandom]
    split
    · -- A repeated query uses up budget, and nothing new can be bad.
      refine (ih _ hlog).trans (sum_le_sum fun j _ => sum_le_sum_of_subset ?_)
      refine range_subset_range.mpr ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact Nat.le_succ _
      · rw [Function.update_of_ne hj]
    · rename_i hnone
      set U := uniform (spec.range i)
      set B := bad log ⟨i, t⟩
      have hcount (r : spec.range i) (j : ι) :
          OracleSpec.Log.count (⟨⟨i, t⟩, r⟩ :: log) j = log.count j + if i = j then 1 else 0 := by
        simp [OracleSpec.Log.count, List.countP_cons]
      set rest := ∑ j, ∑ n ∈ range (q j), ε j (log.count j + (if i = j then 1 else 0) + n)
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
          simpa only [hcount] using ih r (log := ⟨⟨i, t⟩, r⟩ :: log) (not_or.mpr ⟨hr, hlog⟩)
      calc (U.bind _).toOuterMeasure _
          = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure _ :=
            PMF.toOuterMeasure_bind_apply ..
        _ ≤ ∑' r, (B.indicator U r + U r * rest) := ENNReal.tsum_le_tsum hstep
        _ = U.toOuterMeasure B + rest := by
            rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, U.tsum_coe,
              one_mul]
        _ ≤ ε i (log.count i) + rest := by gcongr; exact hbad log ⟨i, t⟩
        _ = _ := by
            rw [← Fintype.sum_ite_eq i fun j => ε j (log.count j), ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            rcases eq_or_ne i j with rfl | hj
            · simp only [↓reduceIte, Function.update_self, sum_range_succ', add_zero]
              rw [add_comm]
              exact congrArg (· + _) (sum_congr rfl fun n _ => by rw [add_assoc, add_comm 1 n])
            · simp [hj, Function.update_of_ne hj.symm]

end MultiOracleComp

/-! ## Collisions

A collision is two different queries to one oracle with the same answer. A reduction often compares
only part of two answers, as when a 32-byte context is the first half of a 64-byte block. So the
bound is stated for answers compared through a function `f`. It is the birthday bound with the size
of the largest fibre of `f` in place of 1: each new answer lands in the fibre of an earlier one
with probability at most that size over the number of answers. -/

/-- Two different points of oracle `i` have the same answer in the log. -/
def OracleSpec.Log.HasCollision (log : spec.Log) (i : ι) : Prop :=
  ∃ x y r, x ≠ y ∧ ⟨⟨i, x⟩, r⟩ ∈ log ∧ ⟨⟨i, y⟩, r⟩ ∈ log

/-- Two different points of oracle `i` have answers in the log that agree under `f`. -/
def OracleSpec.Log.HasProjCollision (log : spec.Log) (i : ι) {β : Type*} (f : spec.range i → β) :
    Prop :=
  ∃ x y r r', x ≠ y ∧ f r = f r' ∧ ⟨⟨i, x⟩, r⟩ ∈ log ∧ ⟨⟨i, y⟩, r'⟩ ∈ log

/-- The answers that oracle `i` has given in a log. -/
def OracleSpec.Log.answers (log : spec.Log) (i : ι) : Set (spec.range i) :=
  {r | ∃ x, ⟨⟨i, x⟩, r⟩ ∈ log}

/-- An oracle has given at most one answer for each query to it. -/
theorem OracleSpec.Log.ncard_answers_le [DecidableEq ι] [∀ i, Finite (spec.range i)]
    (log : spec.Log) (i : ι) : (log.answers i).ncard ≤ log.count i := by
  induction log with
  | nil => simp [answers, count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    have hcons : count (⟨⟨j, x⟩, r⟩ :: log) i = count log i + if j = i then 1 else 0 := by
      simp [count, List.countP_cons]
    rw [hcons]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]
      have hsub : answers (⟨⟨j, x⟩, r⟩ :: log) j ⊆ insert r (answers log j) := by
        rintro r' ⟨y, hy⟩
        rcases List.mem_cons.mp hy with h | h
        · cases h; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨y, h⟩
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (by omega))
    · rw [ite_eq_right hj, add_zero]
      refine (Set.ncard_le_ncard ?_).trans ih
      rintro r' ⟨y, hy⟩
      rcases List.mem_cons.mp hy with h | h
      · cases h; exact absurd rfl hj
      · exact ⟨y, h⟩

/-- The answers that agree under `f` with an answer that oracle `i` has given: the union of the
fibres of the earlier answers. -/
def OracleSpec.Log.fibres (log : spec.Log) (i : ι) {β : Type*} (f : spec.range i → β) :
    Set (spec.range i) :=
  {r | ∃ r' ∈ log.answers i, f r = f r'}

/-- The union of the fibres of the earlier answers has at most `count i * m` elements, where `m`
bounds every fibre of `f`. -/
theorem OracleSpec.Log.ncard_fibres_le [DecidableEq ι] [∀ i, Finite (spec.range i)]
    (log : spec.Log) (i : ι) {β : Type*} (f : spec.range i → β) {m : ℕ}
    (hm : ∀ b, {r | f r = b}.ncard ≤ m) : (log.fibres i f).ncard ≤ log.count i * m := by
  classical
  let := Fintype.ofFinite (spec.range i)
  let A := (log.answers i).toFinset
  have hsub : (log.fibres i f).toFinset ⊆ A.biUnion fun r' => {r | f r = f r'}.toFinset := by
    intro r hr
    obtain ⟨r', hr', hfr⟩ := Set.mem_toFinset.mp hr
    exact Finset.mem_biUnion.mpr ⟨r', Set.mem_toFinset.mpr hr', Set.mem_toFinset.mpr hfr⟩
  calc (log.fibres i f).ncard = (log.fibres i f).toFinset.card := Set.ncard_eq_toFinset_card' _
    _ ≤ (A.biUnion fun r' => {r | f r = f r'}.toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ r' ∈ A, {r | f r = f r'}.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _r' ∈ A, m := sum_le_sum fun r' _ => by rw [← Set.ncard_eq_toFinset_card']; exact hm _
    _ = (log.answers i).ncard * m := by rw [sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
    _ ≤ log.count i * m := Nat.mul_le_mul_right m (log.ncard_answers_le i)

namespace MultiOracleComp

variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type*}

/-- **The birthday bound under a projection (classical ROM).** A run that makes at most `q i`
classical queries to oracle `i` finds two answers that agree under `f` with probability at most
`C(q i, 2) * m` divided by the number of answers, where `C(q, 2) = q (q - 1) / 2` and every fibre
of `f` has at most `m` elements. The lift to a quantum adversary is not done. -/
theorem projCollision_prob_le {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q)
    (i : ι) {β : Type*} (f : spec.range i → β) {m : ℕ} (hm : ∀ b, {r | f r = b}.ncard ≤ m) :
    (A.runRandom []).toOuterMeasure {y | y.2.HasProjCollision i f} ≤
      (q i).choose 2 * m / Fintype.card (spec.range i) := by
  -- An answer is bad if it agrees under `f` with one that oracle `i` has given before.
  let bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1) :=
    fun log x => {r | ∃ h : x.1 = i, (h ▸ r) ∈ log.fibres i f}
  let ε : ι → ℕ → ℝ≥0∞ := fun j n => if j = i then n * m / Fintype.card (spec.range j) else 0
  have hbad (log : spec.Log) (x : spec.Query) :
      (uniform (spec.range x.1)).toOuterMeasure (bad log x) ≤ ε x.1 (log.count x.1) := by
    obtain ⟨j, t⟩ := x
    by_cases hj : j = i
    · subst hj
      have hbad : bad log ⟨j, t⟩ = log.fibres j f := Set.ext fun r => by simp [bad]
      rw [hbad, uniform_apply_set]
      simp only [ε, ↓reduceIte]
      gcongr
      exact_mod_cast log.ncard_fibres_le j f hm
    · simp [bad, ε, hj]
  have hits_of_collision (log : spec.Log) (h : log.HasProjCollision i f) : log.Hits bad := by
    induction log with
    | nil => obtain ⟨x, y, r, r', -, -, hx, -⟩ := h; cases hx
    | cons e log ih =>
      obtain ⟨x, y, r, r', hne, hf, hx, hy⟩ := h
      rcases List.mem_cons.mp hx with h | hx' <;> rcases List.mem_cons.mp hy with h' | hy'
      · cases h; cases h'; exact absurd rfl hne
      · subst h; exact Or.inl ⟨rfl, r', ⟨y, hy'⟩, hf⟩
      · subst h'; exact Or.inl ⟨rfl, r, ⟨x, hx'⟩, hf.symm⟩
      · exact Or.inr (ih ⟨x, y, r, r', hne, hf, hx', hy'⟩)
  calc _ ≤ (A.runRandom []).toOuterMeasure {y | y.2.Hits bad} :=
        (A.runRandom []).toOuterMeasure.mono fun y hy => hits_of_collision y.2 hy
    _ ≤ ∑ j, ∑ n ∈ range (q j), ε j (OracleSpec.Log.count ([] : spec.Log) j + n) :=
        hits_prob_le hbad hq (log := []) id
    _ = ∑ n ∈ range (q i), (n * m / Fintype.card (spec.range i) : ℝ≥0∞) := by
        simp [ε, OracleSpec.Log.count, sum_ite_irrel]
    _ = (q i).choose 2 * m / Fintype.card (spec.range i) := by
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, sum_range_id, Nat.choose_two_right]

/-- **The birthday bound (classical ROM).** A run that makes at most `q i` classical queries to
oracle `i` finds a collision of that oracle with probability at most `q i * (q i - 1) / 2` divided
by the number of answers. This is `projCollision_prob_le` for the identity, whose fibres have one
element. The lift to a quantum adversary is not done. -/
theorem collision_prob_le {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) (i : ι) :
    (A.runRandom []).toOuterMeasure {y | y.2.HasCollision i} ≤
      (q i).choose 2 / Fintype.card (spec.range i) := by
  have hm (b : spec.range i) : {r | id r = b}.ncard ≤ 1 := by simp
  calc _ ≤ (A.runRandom []).toOuterMeasure {y | y.2.HasProjCollision i id} := by
        refine (A.runRandom []).toOuterMeasure.mono ?_
        rintro y ⟨x, x', r, hne, hx, hx'⟩
        exact ⟨x, x', r, r, hne, rfl, hx, hx'⟩
    _ ≤ (q i).choose 2 * (1 : ℕ) / Fintype.card (spec.range i) := projCollision_prob_le hq i id hm
    _ = _ := by rw [Nat.cast_one, mul_one]

/-! ## From fixed functions to probabilities -/

omit [Fintype ι] in
/-- Every outcome of a random run comes from a run against fixed functions whose queries are all in
the log with their answers. -/
theorem exists_tables_of_mem_support {A : MultiOracleComp spec α} {a : α} {log : spec.Log}
    (h : (a, log) ∈ (A.runRandom []).support) :
    ∃ O : spec.Tables, A.runTables O = a ∧ ∀ x ∈ A.queries O, ⟨x, O x.1 x.2⟩ ∈ log := by
  obtain ⟨hnodup, -, hrun⟩ := runTables_of_mem_support h List.nodupKeys_nil
  -- Extend the log to functions, anyhow outside it.
  let O : spec.Tables := fun i t => (log.dlookup ⟨i, t⟩).getD (Classical.arbitrary _)
  have hO : ∀ e ∈ log, O e.1.1 e.1.2 = e.2 := fun e he => by
    simp only [O, Option.mem_def.mp (List.mem_dlookup hnodup he), Option.getD_some]
  obtain ⟨hresult, hqueries⟩ := hrun O hO
  refine ⟨O, hresult, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := List.exists_of_mem_keys (hqueries hx)
  rwa [← show O x.1 x.2 = r from hO _ hr] at hr

/-- **From a computed collision to a probability (classical ROM).** Suppose that whenever a run
against fixed functions ends in `E`, two of its queries to some oracle in `S` collide. Then a
random run with a budget `q` of classical queries ends in `E` with probability at most the sum of
the birthday bounds for the oracles in `S`. The lift to a quantum adversary is not done. -/
theorem event_prob_le_of_collision {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q)
    (S : Finset ι) {E : Set α}
    (hE : ∀ O : spec.Tables, A.runTables O ∈ E → ∃ i ∈ S, Nonempty (Collision O i (A.queries O))) :
    (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} ≤
      ∑ i ∈ S, ((q i).choose 2 / Fintype.card (spec.range i) : ℝ≥0∞) := by
  calc _ ≤ (A.runRandom []).toOuterMeasure (⋃ i ∈ S, {y | y.2.HasCollision i}) := by
        refine PMF.toOuterMeasure_mono _ ?_
        rintro ⟨a, log⟩ ⟨ha, hsupp⟩
        obtain ⟨O, rfl, hlog⟩ := exists_tables_of_mem_support hsupp
        obtain ⟨i, hi, ⟨c⟩⟩ := hE O ha
        refine Set.mem_biUnion hi ⟨c.x, c.y, _, c.ne, hlog _ c.mem_x, ?_⟩
        rw [c.eq]
        exact hlog _ c.mem_y
    _ ≤ ∑ i ∈ S, (A.runRandom []).toOuterMeasure {y | y.2.HasCollision i} :=
        measure_biUnion_finset_le S _
    _ ≤ _ := sum_le_sum fun i _ => collision_prob_le hq i

/-- **From a computed collision under a projection to a probability (classical ROM).** As
`event_prob_le_of_collision`, for one oracle and answers compared through `f`. The lift to a
quantum adversary is not done. -/
theorem event_prob_le_of_projCollision {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (i : ι) {β : Type*} (f : spec.range i → β) {m : ℕ}
    (hm : ∀ b, {r | f r = b}.ncard ≤ m) {E : Set α}
    (hE : ∀ O : spec.Tables, A.runTables O ∈ E → Nonempty (ProjCollision O i f (A.queries O))) :
    (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} ≤
      (q i).choose 2 * m / Fintype.card (spec.range i) := by
  refine le_trans (PMF.toOuterMeasure_mono _ ?_) (projCollision_prob_le hq i f hm)
  rintro ⟨a, log⟩ ⟨ha, hsupp⟩
  obtain ⟨O, rfl, hlog⟩ := exists_tables_of_mem_support hsupp
  obtain ⟨c⟩ := hE O ha
  exact ⟨c.x, c.y, _, _, c.ne, c.eq, hlog _ c.mem_x, hlog _ c.mem_y⟩

/-- **From a hit to a probability (classical ROM).** Suppose that whenever a run against fixed
functions ends in `E`, one of its queries gets an answer in a set that is fixed for that query. If
a uniform answer of oracle `i` is in that set with probability at most `ε i`, then a random run
with a budget `q` of classical queries ends in `E` with probability at most `ε i` for each query to
each oracle `i`. The lift to a quantum adversary is not done. -/
theorem event_prob_le_of_hit {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q)
    {targets : (x : spec.Query) → Set (spec.range x.1)} {ε : ι → ℝ≥0∞}
    (htargets : ∀ x, (uniform (spec.range x.1)).toOuterMeasure (targets x) ≤ ε x.1) {E : Set α}
    (hE : ∀ O : spec.Tables, A.runTables O ∈ E → ∃ x ∈ A.queries O, O x.1 x.2 ∈ targets x) :
    (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} ≤ ∑ i, q i * ε i := by
  have hits_of_mem {x : spec.Query} {r : spec.range x.1} (hr : r ∈ targets x) (log : spec.Log)
      (h : ⟨x, r⟩ ∈ log) : log.Hits fun _ => targets := by
    induction log with
    | nil => cases h
    | cons e log ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hr
      · exact Or.inr (ih h)
  calc _ ≤ (A.runRandom []).toOuterMeasure {y | y.2.Hits fun _ => targets} := by
        refine PMF.toOuterMeasure_mono _ ?_
        rintro ⟨a, log⟩ ⟨ha, hsupp⟩
        obtain ⟨O, rfl, hlog⟩ := exists_tables_of_mem_support hsupp
        obtain ⟨x, hx, hmem⟩ := hE O ha
        exact hits_of_mem hmem log (hlog x hx)
    _ ≤ ∑ i, ∑ _n ∈ range (q i), ε i :=
        hits_prob_le (ε := fun i _ => ε i) (fun _ x => htargets x) hq (log := []) id
    _ = _ := by simp

end MultiOracleComp

end PQZcash.Oracle

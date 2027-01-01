module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# Computations with an indexed family of oracles

A `MultiOracleComp spec α` is a computation that asks oracles for answers and returns an `α`. Each
query names an oracle `i` and one classical point in that oracle's domain, and what follows may
depend on the answer. Classical adversaries are written in this type, and so are the parts of the
verifier that hash. The type does not model quantum queries in superposition.

The type and its query budget are those of Ironwood's `Zcash/Common/Oracle/MultiOracleComp.lean`.

## What is here

* `runTables` runs a computation against fixed functions, one for each oracle. Reductions use this
  view: they take a run that went wrong and compute a break from it.
* `queries` lists what that run asks.
* `QueryBound` bounds the number of queries to each oracle, on every path. `QueryBound.mono` and
  `QueryBound.bind` build the budget of a game from the budgets of its parts.
* `Collision` and `ProjCollision` are the breaks that the hash-based reductions compute: two
  queries with the same answer, or with answers that agree under a function.

`PQZcash/Oracle/Random.lean` runs the same computations against random oracles.
-/

namespace PQZcash.Oracle

/-- An indexed family of oracle interfaces: oracle `i` takes points in `domain i` and answers in
`range i`. -/
structure OracleSpec (ι : Type*) where
  /-- The points that each oracle takes. -/
  domain : ι → Type*
  /-- The answers that each oracle gives. -/
  range : ι → Type*

namespace OracleSpec

variable {ι : Type*} (spec : OracleSpec ι)

/-- A query: an oracle, and a point in its domain. -/
abbrev Query := Σ i, spec.domain i

/-- One function for each oracle. -/
abbrev Tables := ∀ i, spec.domain i → spec.range i

end OracleSpec

/-- An adaptive computation with an indexed family of oracles: either a result, or a query to
oracle `i` at point `t` with the computation that continues from each possible answer. -/
inductive MultiOracleComp {ι : Type*} (spec : OracleSpec ι) (α : Type*) where
  | pure (a : α)
  | query (i : ι) (t : spec.domain i) (k : spec.range i → MultiOracleComp spec α)

namespace MultiOracleComp

universe u

variable {ι : Type*} {spec : OracleSpec ι} {α β : Type u}

/-- Run one computation, then the one that its result selects. -/
def bind : MultiOracleComp spec α → (α → MultiOracleComp spec β) → MultiOracleComp spec β
  | .pure a, f => f a
  | .query i t k, f => .query i t fun r => (k r).bind f

instance : Monad (MultiOracleComp spec) where
  pure := .pure
  bind := .bind

/-- Ask oracle `i` at point `t` and return the answer. -/
def ask (i : ι) (t : spec.domain i) : MultiOracleComp spec (spec.range i) := .query i t .pure

/-! ## Running against fixed functions -/

/-- Run a computation against fixed functions, answering each query by evaluation. -/
def runTables : MultiOracleComp spec α → spec.Tables → α
  | .pure a, _ => a
  | .query i t k, O => (k (O i t)).runTables O

/-- The queries that a run against fixed functions makes, in order. -/
def queries : MultiOracleComp spec α → spec.Tables → List spec.Query
  | .pure _, _ => []
  | .query i t k, O => ⟨i, t⟩ :: (k (O i t)).queries O

section

variable (O : spec.Tables)

/-- A computation that only returns gives its result. -/
@[simp] theorem runTables_pure (a : α) :
    (Pure.pure a : MultiOracleComp spec α).runTables O = a := rfl

/-- Two computations in sequence run one after the other, against the same functions. -/
@[simp] theorem runTables_bind (A : MultiOracleComp spec α) (f : α → MultiOracleComp spec β) :
    (A >>= f).runTables O = (f (A.runTables O)).runTables O := by
  induction A with
  | pure a => rfl
  | query i t k ih => exact ih (O i t)

/-- Running one computation for each entry of a list gives the list of their results. -/
theorem runTables_mapM' {γ : Type*} (f : γ → MultiOracleComp spec β) (l : List γ) :
    (l.mapM' f).runTables O = l.map fun c => (f c).runTables O := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

/-- A computation that only returns makes no queries. -/
@[simp] theorem queries_pure (a : α) :
    (Pure.pure a : MultiOracleComp spec α).queries O = [] := rfl

/-- Two computations in sequence make the queries of the first, then those of the second. -/
@[simp] theorem queries_bind (A : MultiOracleComp spec α) (f : α → MultiOracleComp spec β) :
    (A >>= f).queries O = A.queries O ++ (f (A.runTables O)).queries O := by
  induction A with
  | pure a => rfl
  | query i t k ih => exact congrArg (⟨i, t⟩ :: ·) (ih (O i t))

/-- Running one computation for each entry of a list makes the queries of each in turn. -/
theorem queries_mapM' {γ : Type*} (f : γ → MultiOracleComp spec β) (l : List γ) :
    (l.mapM' f).queries O = l.flatMap fun c => (f c).queries O := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

end

/-! ## Query budgets -/

/-- The computation makes at most `q i` queries to oracle `i`, on every path. -/
inductive QueryBound [DecidableEq ι] : MultiOracleComp spec α → (ι → ℕ) → Prop
  | pure (a : α) (q : ι → ℕ) : QueryBound (.pure a) q
  | query {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α} {q : ι → ℕ}
      (h : ∀ r, QueryBound (k r) q) : QueryBound (.query i t k) (Function.update q i (q i + 1))

/-- A computation within a budget is within any larger one. -/
theorem QueryBound.mono [DecidableEq ι] {A : MultiOracleComp spec α} {q q' : ι → ℕ}
    (h : A.QueryBound q) (hle : ∀ j, q j ≤ q' j) : A.QueryBound q' := by
  induction h generalizing q' with
  | pure a q => exact .pure a q'
  | @query i t k q _ ih =>
    -- Take one query to `i` off the larger budget, and bound what follows by the rest.
    have hi := hle i
    rw [Function.update_self] at hi
    have hrest (j : ι) : q j ≤ Function.update q' i (q' i - 1) j := by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; omega
      · have hj' := hle j
        rw [Function.update_of_ne hj] at hj'
        rwa [Function.update_of_ne hj]
    have h := QueryBound.query (t := t) fun r => ih r hrest
    rwa [Function.update_self, Function.update_idem, Nat.sub_add_cancel (by omega),
      Function.update_eq_self] at h

/-- Budgets add in sequence. If `A` is within `q₁` and whatever follows it is within `q₂`, then
`A >>= f` is within their sum. -/
theorem QueryBound.bind [DecidableEq ι] {A : MultiOracleComp spec α}
    {f : α → MultiOracleComp spec β} {q₁ q₂ : ι → ℕ} (hA : A.QueryBound q₁)
    (hf : ∀ a, (f a).QueryBound q₂) : (A >>= f).QueryBound fun j => q₁ j + q₂ j := by
  induction hA with
  | pure a q => exact (hf a).mono fun j => Nat.le_add_left _ _
  | @query i t k q _ ih =>
    have hbudget : (fun j => Function.update q i (q i + 1) j + q₂ j) =
        Function.update (fun j => q j + q₂ j) i (q i + q₂ i + 1) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]; omega
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rw [hbudget]
    exact QueryBound.query (t := t) ih

end MultiOracleComp

/-! ## Collisions -/

/-- A collision of oracle `i` among the given queries, as data: two of them, at different points,
get the same answer.

The list of queries is what gives this content. A hash function that compresses has collisions, so
one that nobody asked for would say nothing. `collision_prob_le` bounds the probability of one
among the queries of a run with a budget, for random oracles. -/
structure Collision {ι : Type*} {spec : OracleSpec ι} (O : spec.Tables) (i : ι)
    (queries : List spec.Query) where
  /-- One point. -/
  x : spec.domain i
  /-- The other point. -/
  y : spec.domain i
  ne : x ≠ y
  eq : O i x = O i y
  mem_x : ⟨i, x⟩ ∈ queries
  mem_y : ⟨i, y⟩ ∈ queries

/-- A collision among some queries is one among any list that contains them. -/
def Collision.mono {ι : Type*} {spec : OracleSpec ι} {O : spec.Tables} {i : ι}
    {queries queries' : List spec.Query} (c : Collision O i queries) (h : queries ⊆ queries') :
    Collision O i queries' :=
  { c with mem_x := h c.mem_x, mem_y := h c.mem_y }

/-- A collision of oracle `i` under `f` among the given queries, as data: two of them, at different
points, whose answers agree under `f`. `projCollision_prob_le` bounds its probability. -/
structure ProjCollision {ι : Type*} {spec : OracleSpec ι} (O : spec.Tables) (i : ι) {β : Type*}
    (f : spec.range i → β) (queries : List spec.Query) where
  /-- One point. -/
  x : spec.domain i
  /-- The other point. -/
  y : spec.domain i
  ne : x ≠ y
  eq : f (O i x) = f (O i y)
  mem_x : ⟨i, x⟩ ∈ queries
  mem_y : ⟨i, y⟩ ∈ queries

/-- A collision under `f` among some queries is one among any list that contains them. -/
def ProjCollision.mono {ι : Type*} {spec : OracleSpec ι} {O : spec.Tables} {i : ι} {β : Type*}
    {f : spec.range i → β} {queries queries' : List spec.Query} (c : ProjCollision O i f queries)
    (h : queries ⊆ queries') : ProjCollision O i f queries' :=
  { c with mem_x := h c.mem_x, mem_y := h c.mem_y }

end PQZcash.Oracle

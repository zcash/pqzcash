module

public import PQZcash.Hinoki.Step

@[expose] public section

/-!
# Bounds on the queries of the verifier's steps

The verifier's stages are computations of `Blake3Comp`, and most of them run steps of
`Hinoki.Step σ`, a state and a refusal over `Blake3Comp`. This file has what the bounds on their
queries are built from.

* `only i n` is the budget of `n` queries to the oracle `i` and none to the others.
* `Post A P`: every result of `A`, on every path, has the property `P`. `queryBound_bind_post`
  adds the budgets of two computations in sequence, where the second is bounded only after a
  result with the property.
* `Within I s q P`: from every state with the invariant `I`, the step's computation is within
  `q`, and every result that it accepts has `P`, with a state that has `I` again.
  `within_bind` adds budgets in sequence, `within_lift` lifts a computation, and
  `within_forIn` bounds a loop over a list by its length times the budget of its body.
* The tactics `budget`, which compares two budgets oracle by oracle, and `qzero`, which shows
  that a computation of returns, sequences and loops makes no query.

## What is proved

The lemmas, for every state, every step and every budget. Nothing here is about a stage.
-/

namespace PQZcash.Hinoki.OwnQueries

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## Budgets -/

/-- **The budget of `n` queries to the oracle `i`**, and of none to the others. -/
def only (i : Blake3Oracle) (n : ℕ) : Blake3Oracle → ℕ := fun j => if j = i then n else 0

/-- Two budgets of one oracle add as their numbers. -/
theorem only_add (i : Blake3Oracle) (m n : ℕ) : only i m + only i n = only i (m + n) := by
  funext j
  simp only [only, Pi.add_apply]
  split <;> simp

/-- A budget of one oracle is within a larger one. -/
theorem only_mono (i : Blake3Oracle) {m n : ℕ} (h : m ≤ n) : only i m ≤ only i n := by
  intro j
  simp only [only]
  split <;> omega

/-- The budget of no query to one oracle is the budget of no query. -/
theorem only_zero (i : Blake3Oracle) : only i 0 = 0 := by
  funext j
  simp [only]

/-- Budgets of one oracle, one for each entry of a list, add up to the budget of the sum. -/
theorem sum_map_only {γ : Type} (i : Blake3Oracle) (l : List γ) (g : γ → ℕ) :
    (l.map fun c => only i (g c)).sum = only i (l.map g).sum := by
  induction l with
  | nil => exact (only_zero i).symm
  | cons c l ih => rw [List.map_cons, List.sum_cons, ih, only_add, List.map_cons, List.sum_cons]

/-! ## Computations -/

variable {α β : Type}

/-- A computation that only returns makes no query. -/
theorem queryBound_pure (a : α) : (Pure.pure a : Blake3Comp α).QueryBound 0 :=
  QueryBound.pure a 0

/-- **Budgets add in sequence**, written as a sum of budgets. -/
theorem queryBound_bind {A : Blake3Comp α} {f : α → Blake3Comp β} {q₁ q₂ : Blake3Oracle → ℕ}
    (hA : A.QueryBound q₁) (hf : ∀ a, (f a).QueryBound q₂) : (A >>= f).QueryBound (q₁ + q₂) :=
  QueryBound.bind hA hf

/-- A computation within a budget is within any larger one, as budgets are ordered. -/
theorem queryBound_mono {A : Blake3Comp α} {q q' : Blake3Oracle → ℕ} (h : A.QueryBound q)
    (hle : q ≤ q') : A.QueryBound q' :=
  QueryBound.mono h hle

/-- One query to the transcript oracle. -/
theorem queryBound_hashInContext (input : Context × List UInt8) :
    (hashInContext input).QueryBound (only .transcript 1) := by
  have h : (hashInContext input).QueryBound
      (Function.update 0 .transcript ((0 : Blake3Oracle → ℕ) .transcript + 1)) :=
    QueryBound.query fun r => QueryBound.pure r 0
  refine h.mono fun j => ?_
  by_cases hj : j = .transcript
  · subst hj
    simp [only]
  · simp [only, Function.update_of_ne hj]

/-- **Every result of a computation has a property**, on every path, whatever the answers. -/
inductive Post : Blake3Comp α → (α → Prop) → Prop
  /-- A computation that returns a value with the property. -/
  | pure {a : α} {P : α → Prop} (h : P a) : Post (.pure a) P
  /-- A query after each answer to which every result has the property. -/
  | query {i : Blake3Oracle} {t : blake3.domain i} {k : blake3.range i → Blake3Comp α}
      {P : α → Prop} (h : ∀ r, Post (k r) P) : Post (.query i t k) P

/-- A computation whose results all have a property, followed by one whose results all have
another one after each of those, has results with the second. -/
theorem Post.bind {A : Blake3Comp α} {f : α → Blake3Comp β} {P : α → Prop} {Q : β → Prop}
    (hA : Post A P) (hf : ∀ a, P a → Post (f a) Q) : Post (A >>= f) Q := by
  induction hA with
  | pure h => exact hf _ h
  | query _ ih => exact Post.query fun r => ih r hf

/-- Every property holds of every result, if every result has a stronger one. -/
theorem Post.mono {A : Blake3Comp α} {P Q : α → Prop} (h : Post A P) (hPQ : ∀ a, P a → Q a) :
    Post A Q := by
  induction h with
  | pure h => exact Post.pure (hPQ _ h)
  | query _ ih => exact Post.query fun r => ih r hPQ

/-- Every result of every computation has the property that always holds. -/
theorem post_true (A : Blake3Comp α) : Post A fun _ => True := by
  induction A with
  | pure a => exact Post.pure trivial
  | query i t k ih => exact Post.query ih

/-- **Budgets add in sequence, after a property of the first result**: if `A` is within `q₁`
and its results have `P`, and what follows a result with `P` is within `q₂`, then `A >>= f` is
within their sum. -/
theorem queryBound_bind_post {A : Blake3Comp α} {f : α → Blake3Comp β} {P : α → Prop}
    {q₁ q₂ : Blake3Oracle → ℕ} (hA : A.QueryBound q₁) (hP : Post A P)
    (hf : ∀ a, P a → (f a).QueryBound q₂) : (A >>= f).QueryBound (q₁ + q₂) := by
  induction hA with
  | pure a q =>
    cases hP with
    | pure h => exact (hf a h).mono fun j => Nat.le_add_left _ _
  | @query i t k q _ ih =>
    cases hP with
    | query h =>
      have hbudget : (Function.update q i (q i + 1) + q₂) =
          Function.update (q + q₂) i (q i + q₂ i + 1) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp only [Pi.add_apply, Function.update_self]
          omega
        · simp only [Pi.add_apply, Function.update_of_ne hj]
      rw [hbudget]
      exact QueryBound.query (t := t) fun r => ih r (h r)

/-- **A loop over a list, as a computation**, is within the list's length times the budget of
its body. -/
theorem queryBound_forIn {γ : Type} (l : List γ) (init : β)
    (f : γ → β → Blake3Comp (ForInStep β)) {q : Blake3Oracle → ℕ}
    (hf : ∀ c b, (f c b).QueryBound q) : (forIn l init f).QueryBound (l.length • q) := by
  induction l generalizing init with
  | nil => exact (QueryBound.pure init _).mono fun _ => Nat.zero_le _
  | cons c l ih =>
    rw [List.forIn_cons]
    refine queryBound_mono (q := q + l.length • q) (queryBound_bind (hf c init) fun r => ?_) ?_
    · cases r with
      | done b => exact (QueryBound.pure b _).mono fun _ => Nat.zero_le _
      | yield b => exact ih b
    · intro j
      simp only [Pi.add_apply, List.length_cons, Pi.smul_apply, smul_eq_mul]
      rw [Nat.succ_mul]
      omega

/-- **A loop over a range of numbers, as a computation**, is within the size of the range times
the budget of its body. -/
theorem queryBound_forIn_range (r : Std.Legacy.Range) (init : β)
    (f : ℕ → β → Blake3Comp (ForInStep β)) {q : Blake3Oracle → ℕ}
    (hf : ∀ c b, (f c b).QueryBound q) : (forIn r init f).QueryBound (r.size • q) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h := queryBound_forIn (List.range' r.start r.size r.step) init f hf
  rwa [List.length_range'] at h

/-- A loop over a list, as a computation, whose body makes no query makes none. -/
theorem queryBound_forIn_zero {γ : Type} (l : List γ) (init : β)
    (f : γ → β → Blake3Comp (ForInStep β)) (hf : ∀ c b, (f c b).QueryBound 0) :
    (forIn l init f).QueryBound 0 :=
  queryBound_mono (queryBound_forIn l init f hf) fun j => by simp

/-- A loop over an array, as a computation, whose body makes no query makes none. -/
theorem queryBound_forIn_array_zero {γ : Type} (l : Array γ) (init : β)
    (f : γ → β → Blake3Comp (ForInStep β)) (hf : ∀ c b, (f c b).QueryBound 0) :
    (forIn l init f).QueryBound 0 := by
  rw [← Array.forIn_toList]
  exact queryBound_forIn_zero _ init f hf

/-- Two computations in sequence that make no query make none. -/
theorem queryBound_bind_zero {A : Blake3Comp α} {f : α → Blake3Comp β} (hA : A.QueryBound 0)
    (hf : ∀ a, (f a).QueryBound 0) : (A >>= f).QueryBound 0 :=
  queryBound_mono (queryBound_bind hA hf) fun j => by simp

/-- Show that a computation built of returns, sequences and loops makes no query. -/
macro "qzero" : tactic =>
  `(tactic| repeat (first
    | (intro _)
    | (apply queryBound_bind_zero)
    | (apply queryBound_forIn_zero)
    | (apply queryBound_forIn_array_zero)
    | (exact queryBound_pure _)
    | split))

/-! ## Steps -/

variable {σ : Type}

/-- **A step within a budget, from states with an invariant**: from every state with `I`, its
computation makes at most `q i` queries to the oracle `i` on every path, and every result that
it accepts has `P`, with a state that has `I` again. -/
def Within (I : σ → Prop) (s : Hinoki.Step σ α) (q : Blake3Oracle → ℕ) (P : α → Prop) : Prop :=
  ∀ st : σ, I st → ((s.run st).run).QueryBound q ∧
    OwnQueries.Post ((s.run st).run) fun r => ∀ a st', r = .ok (a, st') → P a ∧ I st'

/-- A step within a budget is within a larger one, and its results have every weaker
property. -/
theorem Within.mono {I : σ → Prop} {s : Hinoki.Step σ α} {q q' : Blake3Oracle → ℕ}
    {P P' : α → Prop} (h : Within I s q P) (hle : q ≤ q') (hP : ∀ a, P a → P' a) :
    Within I s q' P' := fun st hst =>
  ⟨(h st hst).1.mono hle, (h st hst).2.mono fun _ hr a st' he =>
    ⟨hP a (hr a st' he).1, (hr a st' he).2⟩⟩

/-- A step that only returns makes no query, and returns its value. -/
theorem within_pure {I : σ → Prop} {a : α} {P : α → Prop} (h : P a) :
    Within I (Pure.pure a : Hinoki.Step σ α) 0 P := fun st hst =>
  ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => by cases he; exact ⟨h, hst⟩⟩

/-- A step that only returns makes no query. -/
theorem within_ret {I : σ → Prop} {a : α} :
    Within I (Pure.pure a : Hinoki.Step σ α) 0 fun _ => True :=
  within_pure trivial

/-- A step within a budget is within a larger one. -/
theorem Within.weaken {I : σ → Prop} {s : Hinoki.Step σ α} {q q' : Blake3Oracle → ℕ}
    (h : Within I s q fun _ => True) (hle : q ≤ q') : Within I s q' fun _ => True :=
  h.mono hle fun _ h => h

/-- Reading the state makes no query, and returns a state with the invariant. -/
theorem within_get {I : σ → Prop} : Within I (get : Hinoki.Step σ σ) 0 I := fun st hst =>
  ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => by cases he; exact ⟨hst, hst⟩⟩

/-- Writing a state with the invariant makes no query. -/
theorem within_set {I : σ → Prop} {s : σ} (hs : I s) :
    Within I (set s : Hinoki.Step σ PUnit) 0 fun _ => True := fun _ _ =>
  ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => by cases he; exact ⟨trivial, hs⟩⟩

/-- Changing the state in a way that keeps the invariant makes no query. -/
theorem within_modify {I : σ → Prop} {f : σ → σ} (hf : ∀ st, I st → I (f st)) :
    Within I (modify f : Hinoki.Step σ PUnit) 0 fun _ => True :=
  fun st hst =>
    ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => by
      cases he; exact ⟨trivial, hf st hst⟩⟩

/-- A refusal at a given state makes no query and accepts nothing. -/
theorem within_throw {I : σ → Prop} {s : σ} {q : Blake3Oracle → ℕ} {P : α → Prop} :
    Within I (throw s : Hinoki.Step σ α) q P := fun _ _ =>
  ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => absurd he (by simp)⟩

/-- A refusal makes no query and accepts nothing. -/
theorem within_refuse {I : σ → Prop} {q : Blake3Oracle → ℕ} {P : α → Prop} :
    Within I (Hinoki.Step.refuse : Hinoki.Step σ α) q P := fun st _ =>
  ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => absurd he (by simp)⟩

/-- A refusal followed by anything makes no query and accepts nothing. -/
theorem within_refuse_bind {I : σ → Prop} {f : α → Hinoki.Step σ β} {q : Blake3Oracle → ℕ}
    {P : β → Prop} : Within I (Hinoki.Step.refuse >>= f) q P := fun _ _ =>
  ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => absurd he (by simp)⟩

/-- **Budgets of steps add in sequence**, where what follows is bounded only after a result of
the first with its property. -/
theorem within_bind {I : σ → Prop} {s : Hinoki.Step σ α} {f : α → Hinoki.Step σ β}
    {q₁ q₂ : Blake3Oracle → ℕ} {P : α → Prop} {Q : β → Prop} (hs : Within I s q₁ P)
    (hf : ∀ a, P a → Within I (f a) q₂ Q) : Within I (s >>= f) (q₁ + q₂) Q := by
  intro st hst
  show QueryBound (((s.run st).run >>= ExceptT.bindCont fun p => (f p.1).run p.2) :
      Blake3Comp _) _ ∧ OwnQueries.Post (((s.run st).run >>= ExceptT.bindCont
      fun p => (f p.1).run p.2) : Blake3Comp _) _
  refine ⟨queryBound_bind_post (hs st hst).1 (hs st hst).2 fun r hr => ?_,
    (hs st hst).2.bind fun r hr => ?_⟩
  · cases r with
    | ok p => exact (hf p.1 (hr p.1 p.2 rfl).1 p.2 (hr p.1 p.2 rfl).2).1
    | error e => exact QueryBound.pure _ _
  · cases r with
    | ok p => exact (hf p.1 (hr p.1 p.2 rfl).1 p.2 (hr p.1 p.2 rfl).2).2
    | error e => exact OwnQueries.Post.pure fun _ _ he => absurd he (by simp)

/-- **A computation lifted into a step** has the budget of the computation, and keeps the
state. -/
theorem within_lift {I : σ → Prop} {c : Blake3Comp α} {q : Blake3Oracle → ℕ} {P : α → Prop}
    (hc : c.QueryBound q) (hP : Post c P) : Within I (monadLift c : Hinoki.Step σ α) q P := by
  intro st hst
  show ((c >>= fun a => Pure.pure (Except.ok a)) >>= ExceptT.bindCont
    fun a => Pure.pure (a, st) : Blake3Comp _).QueryBound q ∧ OwnQueries.Post
      ((c >>= fun a => Pure.pure (Except.ok a)) >>= ExceptT.bindCont
        fun a => Pure.pure (a, st) : Blake3Comp _) _
  have hcont : ∀ r : Except σ α, (ExceptT.bindCont
      (fun a => (Pure.pure (a, st) : ExceptT σ Blake3Comp _)) r : Blake3Comp _).QueryBound 0 :=
    fun r => by cases r <;> exact QueryBound.pure _ _
  refine ⟨(queryBound_bind (queryBound_bind hc fun a => QueryBound.pure (Except.ok a) 0)
    hcont).mono fun j => by simp, ?_⟩
  refine (hP.bind (Q := fun r => ∀ a, r = Except.ok a → P a) fun a ha =>
    OwnQueries.Post.pure fun _ he => by cases he; exact ha).bind fun r hr => ?_
  cases r with
  | ok a => exact OwnQueries.Post.pure fun _ _ he => by cases he; exact ⟨hr a rfl, hst⟩
  | error e => exact OwnQueries.Post.pure fun _ _ he => absurd he (by simp)

/-- A computation lifted into a step, with no property of its results. -/
theorem within_lift' {I : σ → Prop} {c : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hc : c.QueryBound q) : Within I (monadLift c : Hinoki.Step σ α) q fun _ => True :=
  within_lift hc (post_true c)

/-- A computation lifted into a step by `liftM`, with no property of its results. -/
theorem within_liftM {I : σ → Prop} {c : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hc : c.QueryBound q) : Within I (liftM c : Hinoki.Step σ α) q fun _ => True :=
  within_lift hc (post_true c)

/-- **A loop over a list, as a step**, is within the list's length times the budget of its
body. -/
theorem within_forIn {I : σ → Prop} {γ : Type} (l : List γ) (init : β)
    (f : γ → β → Hinoki.Step σ (ForInStep β)) {q : Blake3Oracle → ℕ}
    (hf : ∀ c b, Within I (f c b) q fun _ => True) :
    Within I (forIn l init f) (l.length • q) fun _ => True := by
  induction l generalizing init with
  | nil => exact (within_pure trivial).mono (fun _ => Nat.zero_le _) fun _ h => h
  | cons c l ih =>
    rw [List.forIn_cons]
    refine Within.mono (q := q + l.length • q) (within_bind (hf c init) fun r _ => ?_) ?_
      fun _ h => h
    · cases r with
      | done b => exact (within_pure trivial).mono (fun _ => Nat.zero_le _) fun _ h => h
      | yield b => exact ih b
    · intro j
      simp only [Pi.add_apply, List.length_cons, Pi.smul_apply, smul_eq_mul]
      rw [Nat.succ_mul]
      omega

/-- A loop over a list, as a step, whose body makes no query makes none. -/
theorem within_forIn_zero {I : σ → Prop} {γ : Type} (l : List γ) (init : β)
    (f : γ → β → Hinoki.Step σ (ForInStep β)) (hf : ∀ c b, Within I (f c b) 0 fun _ => True) :
    Within I (forIn l init f) 0 fun _ => True :=
  (within_forIn l init f hf).weaken fun j => by simp

/-- **A loop over a range of numbers, as a step**, is within the size of the range times the
budget of its body. -/
theorem within_forIn_range {I : σ → Prop} (r : Std.Legacy.Range) (init : β)
    (f : ℕ → β → Hinoki.Step σ (ForInStep β)) {q : Blake3Oracle → ℕ}
    (hf : ∀ c b, Within I (f c b) q fun _ => True) :
    Within I (forIn r init f) (r.size • q) fun _ => True := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h := within_forIn (List.range' r.start r.size r.step) init f hf
  rwa [List.length_range'] at h

/-- **A loop over a list, as a step, with a budget for each entry**, is within the sum of the
budgets of its entries. -/
theorem within_forIn_sum {I : σ → Prop} {γ : Type} (l : List γ) (init : β)
    (f : γ → β → Hinoki.Step σ (ForInStep β)) (g : γ → Blake3Oracle → ℕ)
    (hf : ∀ c b, Within I (f c b) (g c) fun _ => True) :
    Within I (forIn l init f) (l.map g).sum fun _ => True := by
  induction l generalizing init with
  | nil => exact within_pure trivial
  | cons c l ih =>
    rw [List.forIn_cons, List.map_cons, List.sum_cons]
    refine within_bind (hf c init) fun r _ => ?_
    cases r with
    | done b => exact (within_pure trivial).mono (fun _ => Nat.zero_le _) fun _ h => h
    | yield b => exact ih b

/-- The numbers from `m` below `n` are `n - m`. -/
@[simp] theorem size_range (m n : ℕ) : [m:n].size = n - m := by
  simp [Std.Legacy.Range.size]

/-- Discharge an inequality of concrete budgets, oracle by oracle. -/
macro "budget" : tactic =>
  `(tactic| (intro j; cases j <;>
    simp [only, Pi.add_apply, Pi.smul_apply, smul_eq_mul, size_range, Nat.add_mul] <;> omega))

/-- **A step's computation, from a state with the invariant**, is within the step's budget. -/
theorem Within.queryBound {I : σ → Prop} {s : Hinoki.Step σ α} {q : Blake3Oracle → ℕ}
    {P : α → Prop} (h : Within I s q P) {st : σ} (hst : I st) : ((s.run st).run).QueryBound q :=
  (h st hst).1

end PQZcash.Hinoki.OwnQueries

module

public import PQZcash.Hinoki.Soundness.Join.Opening.Queries

@[expose] public section

/-!
# Two runs that agree unless a limit is met

The model's verifier gives up where the Rust samples on. To compare the model with a verifier
that has larger limits, this file has a relation between two computations against fixed
oracles: the second gives what the first gives, and asks the same queries in the same order,
unless a property `Hit` holds of the queries that the first asks. `Hit` will say that a limit
is met among those queries.

* `AgreeUnless O Hit A B` is the relation for two computations with the oracles, and
  `StepsAgree O Hit P a b` is the one for two steps of a stage, from every state where `P`
  holds.
* Both pass through a sequence (`AgreeUnless.bind`, `StepsAgree.bind`), if `Hit` holds of every
  list of queries that has the queries of one it holds of. For steps, the second step is
  compared from the states that the first leaves, and `Q` says what is known of them.
* `StepsAgree.run` takes two steps that agree to the computations that run them.

Nothing here is about a chance.
-/

namespace PQZcash.Hinoki.Composition.Limits

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked asked_bind)

variable {σ α β : Type}

/-- **A property of the queries that more queries keep**: it holds of every list that has the
queries of a list that it holds of. -/
def KeptByMore (Hit : List blake3.Query → Prop) : Prop :=
  ∀ asked asked' : List blake3.Query, Hit asked → (∀ x ∈ asked, x ∈ asked') → Hit asked'

/-- **Two computations agree unless the first is hit.** Against the oracles `O`, the second
gives what the first gives and asks the queries that the first asks, in the same order, unless
`Hit` holds of the queries that the first asks. -/
def AgreeUnless (O : blake3.Tables) (Hit : List blake3.Query → Prop) (A B : Blake3Comp α) :
    Prop :=
  (B.runTables O = A.runTables O ∧ B.queries O = A.queries O) ∨ Hit (A.queries O)

/-- A computation agrees with itself. -/
theorem AgreeUnless.refl (O : blake3.Tables) (Hit : List blake3.Query → Prop)
    (A : Blake3Comp α) : AgreeUnless O Hit A A :=
  .inl ⟨rfl, rfl⟩

/-- Computations that agree unless one property holds agree unless a weaker one does. -/
theorem AgreeUnless.of_hit_imp {O : blake3.Tables} {Hit Hit' : List blake3.Query → Prop}
    {A B : Blake3Comp α} (h : AgreeUnless O Hit A B) (hHit : ∀ asked, Hit asked → Hit' asked) :
    AgreeUnless O Hit' A B :=
  h.imp_right (hHit _)

/-- **Two computations in sequence agree with two others**, if the first two agree and the
second two agree on what the first gives. -/
theorem AgreeUnless.bind {O : blake3.Tables} {Hit : List blake3.Query → Prop}
    (hkept : KeptByMore Hit) {A B : Blake3Comp α} {f g : α → Blake3Comp β}
    (hA : AgreeUnless O Hit A B)
    (hf : AgreeUnless O Hit (f (A.runTables O)) (g (A.runTables O))) :
    AgreeUnless O Hit (A >>= f) (B >>= g) := by
  unfold AgreeUnless
  rw [runTables_bind, runTables_bind, queries_bind, queries_bind]
  rcases hA with ⟨hA, hAq⟩ | hA
  · rw [hA, hAq]
    rcases hf with ⟨hf, hfq⟩ | hf
    · exact .inl ⟨hf, by rw [hfq]⟩
    · exact .inr (hkept _ _ hf fun x hx => List.mem_append_right _ hx)
  · exact .inr (hkept _ _ hA fun x hx => List.mem_append_left _ hx)

/-- **Two steps agree unless the first is hit**, from every state where `P` holds: against the
oracles `O`, the second leaves what the first leaves and asks the queries that the first asks,
in the same order, unless `Hit` holds of the queries that the first asks. -/
def StepsAgree (O : blake3.Tables) (Hit : List blake3.Query → Prop) (P : σ → Prop)
    (a b : Step σ α) : Prop :=
  ∀ s, P s → (b.result O s = a.result O s ∧ asked b O s = asked a O s) ∨ Hit (asked a O s)

/-- A step agrees with itself, from every state. -/
theorem StepsAgree.refl (O : blake3.Tables) (Hit : List blake3.Query → Prop) (P : σ → Prop)
    (a : Step σ α) : StepsAgree O Hit P a a :=
  fun _ _ => .inl ⟨rfl, rfl⟩

/-- Steps that agree from the states of `P` agree from those of a property that gives `P`. -/
theorem StepsAgree.of_imp {O : blake3.Tables} {Hit : List blake3.Query → Prop}
    {P P' : σ → Prop} {a b : Step σ α} (h : StepsAgree O Hit P a b) (hP : ∀ s, P' s → P s) :
    StepsAgree O Hit P' a b :=
  fun s hs => h s (hP s hs)

/-- Steps that agree unless one property holds agree unless a weaker one does. -/
theorem StepsAgree.of_hit_imp {O : blake3.Tables} {Hit Hit' : List blake3.Query → Prop}
    {P : σ → Prop} {a b : Step σ α} (h : StepsAgree O Hit P a b)
    (hHit : ∀ asked, Hit asked → Hit' asked) : StepsAgree O Hit' P a b :=
  fun s hs => (h s hs).imp_right (hHit _)

/-- **Two steps in sequence agree with two others**, if the first two agree from the states of
`P`, the first step leaves states of `Q`, and the second two agree from those. -/
theorem StepsAgree.bind {O : blake3.Tables} {Hit : List blake3.Query → Prop}
    (hkept : KeptByMore Hit) {P : σ → Prop} {Q : α → σ → Prop} {a b : Step σ α}
    {f g : α → Step σ β} (ha : StepsAgree O Hit P a b)
    (hQ : ∀ s x s', P s → a.result O s = .ok (x, s') → Q x s')
    (hf : ∀ x, StepsAgree O Hit (Q x) (f x) (g x)) :
    StepsAgree O Hit P (a >>= f) (b >>= g) := by
  intro s hs
  rw [Step.result_bind, Step.result_bind, asked_bind, asked_bind]
  rcases ha s hs with ⟨hab, habq⟩ | hhit
  · rw [hab, habq]
    cases hstep : a.result O s with
    | error stopped => exact .inl ⟨rfl, rfl⟩
    | ok r =>
      obtain ⟨x, s'⟩ := r
      rcases hf x s' (hQ s x s' hs hstep) with ⟨h, hq⟩ | h
      · exact .inl ⟨h, by simp only [hq]⟩
      · exact .inr (hkept _ _ h fun y hy => List.mem_append_right _ hy)
  · exact .inr (hkept _ _ hhit fun y hy => List.mem_append_left _ hy)

/-- A choice between two steps agrees with the same choice between two others, if each agrees
with its counterpart. -/
theorem StepsAgree.ite {O : blake3.Tables} {Hit : List blake3.Query → Prop} {P : σ → Prop}
    {c : Prop} [Decidable c] {a a' b b' : Step σ α} (ha : StepsAgree O Hit P a a')
    (hb : StepsAgree O Hit P b b') :
    StepsAgree O Hit P (if c then a else b) (if c then a' else b') := by
  split
  · exact ha
  · exact hb

/-- **Steps that agree run to computations that agree**, from a state where `P` holds. -/
theorem StepsAgree.run {O : blake3.Tables} {Hit : List blake3.Query → Prop} {P : σ → Prop}
    {a b : Step σ α} (h : StepsAgree O Hit P a b) {s : σ} (hs : P s) :
    AgreeUnless O Hit ((a.run s).run) ((b.run s).run) :=
  h s hs

end PQZcash.Hinoki.Composition.Limits

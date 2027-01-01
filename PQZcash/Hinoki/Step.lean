module

public import PQZcash.Hinoki.Blake3

@[expose] public section

/-!
# The steps of a stage

A stage of Hinoki's verifier reads a part of a proof against a transcript, one step after
another. A step goes on with a new state, or it refuses, and a refusal is the state where it
stopped, so that a refused run can be compared with a recorded one. `Step σ` is such a step over
a state `σ`. It asks BLAKE3 through the oracles of `PQZcash/Hinoki/Blake3.lean`.

`Step.result` is what a step leaves from a state, against fixed oracles, and `Step.asked` the
queries that it asks. The lemmas take a sequence of steps apart, so that what a stage leaves and
asks can be stated of the stage itself, and not only of what it calls. `Step.Extends` compares two steps: one extends the other if it accepts
whatever the other accepts, and leaves the same.
-/

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- A step of a stage over a state `σ`. It goes on with a new state, or it refuses, and a refusal
is the state where it stopped. -/
abbrev Step (σ : Type) := StateT σ (ExceptT σ Blake3Comp)

namespace Step

variable {σ α β : Type}

/-- Refuse, at the state as it is. -/
def refuse : Step σ α := do throw (← get)

/-- What a step leaves from a state, against fixed oracles: its result with the new state, or the
state where it was refused. -/
def result (step : Step σ α) (O : blake3.Tables) (s : σ) : Except σ (α × σ) :=
  ((step.run s).run).runTables O

/-- A step that only returns leaves the state as it is. -/
theorem result_pure (a : α) (O : blake3.Tables) (s : σ) :
    (Pure.pure a : Step σ α).result O s = .ok (a, s) := rfl

/-- Reading the state returns it and leaves it. -/
theorem result_get (O : blake3.Tables) (s : σ) : (get : Step σ σ).result O s = .ok (s, s) := rfl

/-- A refusal is the state as it is. -/
theorem result_refuse (O : blake3.Tables) (s : σ) :
    (refuse : Step σ α).result O s = .error s := rfl

/-- Two steps in sequence: the second runs from the state that the first leaves, and a refusal
of the first is a refusal of both. -/
theorem result_bind (step : Step σ α) (next : α → Step σ β) (O : blake3.Tables) (s : σ) :
    (step >>= next).result O s
      = match step.result O s with
        | .ok (a, s') => (next a).result O s'
        | .error stopped => .error stopped := by
  show (((step.run s).run >>= ExceptT.bindCont fun p => (next p.1).run p.2) :
    Blake3Comp _).runTables O = _
  rw [runTables_bind]
  unfold result
  cases ((step.run s).run).runTables O with
  | ok p => rfl
  | error stopped => rfl

/-- If two steps in sequence accept, the first accepts, and the second accepts from the state
that the first leaves. -/
theorem of_result_bind {step : Step σ α} {next : α → Step σ β} {O : blake3.Tables} {s last : σ}
    {b : β} (h : (step >>= next).result O s = .ok (b, last)) :
    ∃ a s', step.result O s = .ok (a, s') ∧ (next a).result O s' = .ok (b, last) := by
  rw [result_bind] at h
  split at h
  · rename_i a s' hstep
    exact ⟨a, s', hstep, h⟩
  · exact absurd h (by simp)

/-- The queries that a step asks from a state, against fixed oracles, in order. -/
def asked (step : Step σ α) (O : blake3.Tables) (s : σ) : List blake3.Query :=
  ((step.run s).run).queries O

/-- Two steps in sequence ask the queries of the first, and then those of the second from the
state that the first leaves, if it accepts. -/
theorem asked_bind (step : Step σ α) (next : α → Step σ β) (O : blake3.Tables) (s : σ) :
    asked (step >>= next) O s
      = asked step O s ++ match step.result O s with
        | .ok (a, s') => asked (next a) O s'
        | .error _ => [] := by
  show (((step.run s).run >>= ExceptT.bindCont fun p => (next p.1).run p.2) :
    Blake3Comp _).queries O = _
  rw [queries_bind]
  unfold asked result
  cases ((step.run s).run).runTables O with
  | ok p => rfl
  | error stopped => rfl

/-- A query of the first of two steps is a query of both. -/
theorem mem_asked_bind_left {step : Step σ α} {next : α → Step σ β} {O : blake3.Tables} {s : σ}
    {x : blake3.Query} (hx : x ∈ asked step O s) : x ∈ asked (step >>= next) O s := by
  rw [asked_bind]
  exact List.mem_append_left _ hx

/-- A query of the second of two steps, from the state that the first leaves, is a query of
both. -/
theorem mem_asked_bind_right {step : Step σ α} {next : α → Step σ β} {O : blake3.Tables}
    {s s' : σ} {a : α} {x : blake3.Query} (hstep : step.result O s = .ok (a, s'))
    (hx : x ∈ asked (next a) O s') : x ∈ asked (step >>= next) O s := by
  rw [asked_bind, hstep]
  exact List.mem_append_right _ hx

/-- One step extends another if it accepts whatever the other accepts, with the same result and
the same state. -/
def Extends (a b : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (r : α × σ), a.result O s = .ok r → b.result O s = .ok r

/-- A step extends itself. -/
theorem Extends.refl (a : Step σ α) : Extends a a := fun _ _ _ h => h

/-- A step that extends one that extends a third extends the third. -/
theorem Extends.trans {a b c : Step σ α} (hab : Extends a b) (hbc : Extends b c) : Extends a c :=
  fun O s r h => hbc O s r (hab O s r h)

/-- A refusal accepts nothing, so every step extends it. -/
theorem extends_refuse (a : Step σ α) : Extends refuse a := by
  intro O s r h
  rw [result_refuse] at h
  exact absurd h (by simp)

/-- Two steps in sequence extend two others in sequence, if each extends its counterpart. -/
theorem Extends.bind {a a' : Step σ α} {f f' : α → Step σ β} (ha : Extends a a')
    (hf : ∀ x, Extends (f x) (f' x)) : Extends (a >>= f) (a' >>= f') := by
  intro O s r h
  obtain ⟨b, last⟩ := r
  obtain ⟨x, s', hx, hnext⟩ := of_result_bind h
  rw [result_bind, ha O s _ hx]
  exact hf x O s' _ hnext

/-- A choice between two steps extends the same choice between two others, if each extends its
counterpart. -/
theorem Extends.ite {c : Prop} [Decidable c] {a a' b b' : Step σ α} (ha : Extends a a')
    (hb : Extends b b') : Extends (if c then a else b) (if c then a' else b') := by
  split
  · exact ha
  · exact hb

end Step

end PQZcash.Hinoki

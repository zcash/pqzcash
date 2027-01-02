module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.ZK.Game
public import PQZcash.Hinoki.ZK.Uniform

@[expose] public section

/-!
# Composing simulated stages

A long proof is simulated one stage at a time. This file gives the interface of a stage and proves
that stages compose: if each stage can be simulated from the public state, so can the whole run.

## A stage

The run keeps a public state, which holds everything the verifier has seen, and a private state,
which holds the witness and every mask drawn so far. A `Stage` reads both, draws fresh coins, and
returns a law over results: either the next public and private states, or a public abort. The
stage's messages are part of the next public state. So the verifier's view of a stage is the
result with the private state dropped (`Stage.view`).

## The property

`StageHVZK Inv st sim Inv'` relates a stage `st` to a simulated law `sim`, which reads the public
state only. It has two parts, for every public and private state that satisfy the incoming
invariant `Inv`:

* the view of `st` has the law `sim` of the public state;
* every completed outcome of `st` satisfies the outgoing invariant `Inv'`.

The invariant is how a later stage learns what earlier stages did to the private state. The
second part is about the whole support, so it holds for every hidden state the next stage can
meet.

## Composition

* `StageHVZK.comp`: two stages in sequence. The second stage reads the private state that the
  first one produced. An abort of the first stage ends the run in both worlds.
* `SimStage` is a simulated stage as a function on explicit coins. `SimStage.comp` runs two such
  functions in sequence on a pair of coins. `stage_comp_hvzk_capstone` states the composition for
  them: the simulator of the run is the composition of the simulators of the stages.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

variable {α β γ E P P' P'' S S' S'' C C₁ C₂ : Type*}

/-! ## Laws with a public abort -/

/-- The continuation of a result: run `f` on a completed value, and keep an abort. -/
noncomputable def continueWith (f : α → PMF (Result E β)) : Result E α → PMF (Result E β)
  | .done a => f a
  | .abort e => PMF.pure (.abort e)

/-- Run `p`, then run `f` on its value if it completed. If `p` aborts, the abort is the result and
`f` does not run. -/
noncomputable def andThen (p : PMF (Result E α)) (f : α → PMF (Result E β)) : PMF (Result E β) :=
  p.bind (continueWith f)

/-- On an abort, `continueWith f` returns the abort. -/
@[simp] theorem continueWith_abort (f : α → PMF (Result E β)) (e : E) :
    continueWith f (.abort e) = PMF.pure (.abort e) := rfl

/-- A sequence completes with `b` exactly when the first run completes with some `a` and the
second run, from `a`, completes with `b`. -/
theorem done_mem_support_andThen {p : PMF (Result E α)} {f : α → PMF (Result E β)} {b : β} :
    .done b ∈ (andThen p f).support ↔
      ∃ a, .done a ∈ p.support ∧ .done b ∈ (f a).support := by
  rw [andThen, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨r, hr, hb⟩
    cases r with
    | done a => exact ⟨a, hr, hb⟩
    | abort e => simp at hb
  · rintro ⟨a, ha, hb⟩
    exact ⟨.done a, ha, hb⟩

/-! ## Stages -/

/-- A real stage. From the public state and the private state it gives the law of the result: the
next public and private states, or a public abort. The law is over the stage's fresh coins. -/
abbrev Stage (P S E P' S' : Type*) := P → S → PMF (Result E (P' × S'))

/-- The law of a simulated stage. It reads the public state only. -/
abbrev SimLaw (P E P' : Type*) := P → PMF (Result E P')

/-- The verifier's view of a real stage: the result without the private state. -/
noncomputable def Stage.view (st : Stage P S E P' S') (p : P) (s : S) : PMF (Result E P') :=
  (st p s).map (Result.map Prod.fst)

/-- Two real stages in sequence. The second stage starts from the public and the private state
that the first one produced. If the first stage aborts, the second does not run. -/
noncomputable def Stage.comp (st₁ : Stage P S E P' S') (st₂ : Stage P' S' E P'' S'') :
    Stage P S E P'' S'' :=
  fun p s => andThen (st₁ p s) fun x => st₂ x.1 x.2

/-- Two simulated laws in sequence. -/
noncomputable def SimLaw.comp (sim₁ : SimLaw P E P') (sim₂ : SimLaw P' E P'') : SimLaw P E P'' :=
  fun p => andThen (sim₁ p) sim₂

/-! ## The stage property and its composition -/

/-- A real stage `st` is simulated by `sim` between the invariants `Inv` and `Inv'`. The
simulated law reads the public state only. The invariants relate the public state to the private
state, before and after the stage. -/
structure StageHVZK (Inv : P → S → Prop) (st : Stage P S E P' S') (sim : SimLaw P E P')
    (Inv' : P' → S' → Prop) : Prop where
  /-- For every private state that satisfies `Inv`, the view has the law `sim` of the public
  state. -/
  view_eq : ∀ p s, Inv p s → st.view p s = sim p
  /-- From such a state, every completed outcome satisfies `Inv'`. -/
  inv : ∀ p s, Inv p s → ∀ p' s', .done (p', s') ∈ (st p s).support → Inv' p' s'

/-- The property still holds with a stronger incoming and a weaker outgoing invariant. -/
theorem StageHVZK.mono {Inv Inv₀ : P → S → Prop} {Inv' Inv₁ : P' → S' → Prop}
    {st : Stage P S E P' S'} {sim : SimLaw P E P'} (h : StageHVZK Inv st sim Inv')
    (hin : ∀ p s, Inv₀ p s → Inv p s) (hout : ∀ p s, Inv' p s → Inv₁ p s) :
    StageHVZK Inv₀ st sim Inv₁ where
  view_eq p s hp := h.view_eq p s (hin p s hp)
  inv p s hp p' s' hmem := hout p' s' (h.inv p s (hin p s hp) p' s' hmem)

/-- **Two simulated stages compose.** The view of the two real stages in sequence has the law of
the two simulated laws in sequence. The second real stage reads the private state left by the
first, which satisfies the middle invariant in every outcome. That is all the second simulation
needs. -/
theorem StageHVZK.comp {Inv : P → S → Prop} {Inv' : P' → S' → Prop} {Inv'' : P'' → S'' → Prop}
    {st₁ : Stage P S E P' S'} {st₂ : Stage P' S' E P'' S''} {sim₁ : SimLaw P E P'}
    {sim₂ : SimLaw P' E P''} (h₁ : StageHVZK Inv st₁ sim₁ Inv')
    (h₂ : StageHVZK Inv' st₂ sim₂ Inv'') :
    StageHVZK Inv (st₁.comp st₂) (sim₁.comp sim₂) Inv'' where
  view_eq p s hp := by
    -- After the first stage the view of the rest depends on the public part of the result only.
    have hrest : ∀ r ∈ (st₁ p s).support,
        (continueWith (fun x : P' × S' => st₂ x.1 x.2) r).map (Result.map Prod.fst) =
          continueWith sim₂ (r.map Prod.fst) := by
      intro r hr
      cases r with
      | done x => exact h₂.view_eq x.1 x.2 (h₁.inv p s hp x.1 x.2 hr)
      | abort e => exact PMF.pure_map _ _
    rw [Stage.view, Stage.comp, andThen, PMF.map_bind,
      bind_eq_map_bind_of_support (Result.map Prod.fst) hrest]
    exact congrArg (fun q => q.bind (continueWith sim₂)) (h₁.view_eq p s hp)
  inv p s hp p'' s'' hmem := by
    obtain ⟨x, hx, hmem⟩ := done_mem_support_andThen.mp hmem
    exact h₂.inv x.1 x.2 (h₁.inv p s hp x.1 x.2 hx) p'' s'' hmem

/-! ## Simulators on explicit coins -/

/-- A simulated stage as a function on explicit coins: from the public state and a tape it
computes the next public state or an abort. -/
abbrev SimStage (P C E P' : Type*) := P → C → Result E P'

/-- The law of a simulated stage whose tape has law `μ`. -/
noncomputable def SimStage.law (sim : SimStage P C E P') (μ : PMF C) : SimLaw P E P' :=
  fun p => μ.map (sim p)

/-- Two simulated stages in sequence, on a pair of tapes. The second runs on the public state
that the first computed, and does not run after an abort. -/
def SimStage.comp (sim₁ : SimStage P C₁ E P') (sim₂ : SimStage P' C₂ E P'') :
    SimStage P (C₁ × C₂) E P'' :=
  fun p c => (sim₁ p c.1).bind fun p' => sim₂ p' c.2

/-- The law of two simulated stages in sequence on independent tapes is the sequence of their
laws. -/
theorem SimStage.law_comp (sim₁ : SimStage P C₁ E P') (sim₂ : SimStage P' C₂ E P'')
    (μ₁ : PMF C₁) (μ₂ : PMF C₂) :
    (sim₁.comp sim₂).law (prodLaw μ₁ μ₂) = (sim₁.law μ₁).comp (sim₂.law μ₂) := by
  funext p
  simp only [SimStage.law, SimStage.comp, SimLaw.comp, andThen, prodLaw_map, PMF.bind_map]
  refine congrArg _ (funext fun c₁ => ?_)
  rw [Function.comp_apply]
  cases sim₁ p c₁ with
  | done p' => rfl
  | abort e => exact PMF.map_const _ _

/-- **Composition of two simulated stages, on coins.** If each real stage is simulated by a
function on coins, the two real stages in sequence are simulated by `SimStage.comp` of the two
functions on an independent pair of tapes. -/
theorem stage_comp_hvzk_capstone {Inv : P → S → Prop} {Inv' : P' → S' → Prop}
    {Inv'' : P'' → S'' → Prop} {st₁ : Stage P S E P' S'} {st₂ : Stage P' S' E P'' S''}
    {sim₁ : SimStage P C₁ E P'} {sim₂ : SimStage P' C₂ E P''} {μ₁ : PMF C₁} {μ₂ : PMF C₂}
    (h₁ : StageHVZK Inv st₁ (sim₁.law μ₁) Inv') (h₂ : StageHVZK Inv' st₂ (sim₂.law μ₂) Inv'') :
    StageHVZK Inv (st₁.comp st₂) ((sim₁.comp sim₂).law (prodLaw μ₁ μ₂)) Inv'' := by
  rw [SimStage.law_comp]
  exact h₁.comp h₂

/-! ## Real stages on explicit coins

A real prover may draw its whole tape before the first stage, while a `Stage` draws its coins when
it runs. For a schedule in which stage `i` reads tape `i` and no other, the property of the schedule
can be proved stage by stage with fresh coins. A tape that two stages read is not covered: the
second read is a read of private state. -/

/-- A real stage as a function on explicit coins. -/
abbrev CoinStage (P S C E P' S' : Type*) := P → S → C → Result E (P' × S')

/-- The real stage that draws a tape with law `μ` and runs `f` on it. -/
noncomputable def CoinStage.law (f : CoinStage P S C E P' S') (μ : PMF C) : Stage P S E P' S' :=
  fun p s => μ.map (f p s)

end PQZcash.Hinoki.ZK

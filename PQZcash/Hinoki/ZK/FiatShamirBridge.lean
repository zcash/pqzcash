module

public import PQZcash.Hinoki.ZK.FiatShamirHalt
public import PQZcash.Hinoki.ZK.Rounds

@[expose] public section

/-!
# From a game in rounds to a Fiat–Shamir prover

`FiatShamirHalt.lean` proves zero knowledge of the hashed protocol with retries from one input of
the interactive layer, `hint`: what is kept of the interactive view of an `FSProver` is close to
a simulator without a witness. This file builds the `FSProver` from a prover in rounds
(`Rounds.Prover`) and proves `hint` from the success-only statement about the interleaved game of
`Rounds.lean`. So the theorem of `FiatShamirHalt.lean` is stated here with an interactive
hypothesis about the game in the order in which the prover plays it.

## What the view of the format must hold

A `RoundReading F M Z` says how the format `F` reads a view in rounds. The challenges of the
game are whole answer blocks of the transcript oracle.

* `toView` maps a view in rounds to the view type `V` of `F`. `V` may hold less than the view in
  rounds, but it must hold what the next two items read.
* `coins_toView`: the coins of the image are the blocks of the rounds, all of each block.
* `inputs_toView`: the transcript input of a round is `input r pre a`, a public function of the
  root `r`, the rounds `pre` before it and the message `a` of the round. So `V` holds every
  message of the prover that enters a transcript input.
* The opened positions and columns are read by `F.opened` and `F.openedRow`. `RoundProver` asks
  that the opened columns of the image are committed columns (`openedRow_view`).

`RoundProver.fsProver` is the `FSProver`. Its `next` is `input` of the rounds so far and the
next message, which is a function of the private state and the blocks so far, as `FSProver`
requires. Nothing else of this file reads the commitment: a format with more than one tree
needs its own `RoundReading`, and `Rounds.lean` is unchanged.

## What the tests may read

* `good : V → Bool` reads the view of the format.
* `halt : List (M × Block) → Bool` reads the public transcript of the rounds so far:
  the messages and the blocks. A stop on a zero challenge is of this form.
* Neither reads the root, the salts or the cache.
* `hgood`: a view that passes `good` belongs to a run that did not stop.

## Results

* `interactiveView_fsProver`: the interactive view of `fsProver` is the coins-first view of the
  prover in rounds, read by `toView`.
* `interactiveView_forget_eq_interleaved`: what `forgetView good` keeps of it has the law of
  what `Rounds.passed` keeps of the interleaved game with the stop `halt`.
* `hint_of_interleaved`: the hypothesis `hint` of `fiatShamir_halt_forget_error_bound`, from
  the success-only statement about the interleaved game.

## What is not covered

* The scope of `FiatShamirHalt.lean`: one statement, one tree, a classical oracle, no proof of
  work, one published proof.
* The challenges are whole blocks. An interactive statement about decoded challenges needs the
  blocks in its view, or a step that draws a block again given its decoded value. That step is
  in `RoundsDecode.lean`.
* No theorem here bounds the probability that an attempt fails.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-- The transcript inputs of the rounds `tail`, after the rounds `pre`. The input of a round is
`inp` of the rounds before it and its message. The block of a round is not in its own input. -/
def roundInputs {T B M : Type*} (inp : List (M × B) → M → T) :
    List (M × B) → List (M × B) → List T
  | _, [] => []
  | pre, e :: tail => inp pre e.1 :: roundInputs inp (pre ++ [e]) tail

/-- The inputs of the rounds of a prover are a chain: the input after the blocks `bs` is `inp`
of the transcript of `bs` and the next message. -/
theorem roundInputs_rounds {Ω B M Z T : Type*} (G : Rounds.Prover Ω B M Z)
    (inp : List (M × B) → M → T) (ω : Ω) (pre tail : List B) :
    roundInputs inp (G.rounds ω [] pre) (G.rounds ω pre tail) =
      chainInputs (fun bs => inp (G.rounds ω [] bs) (G.msg ω bs)) pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons c tail ih =>
    rw [Rounds.Prover.rounds, roundInputs, chainInputs, ← G.rounds_snoc, ih]

section Bridge

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr R Out : Type} {m : ℕ} {M Z Ω : Type}

/-- How the format `F` reads a view in rounds whose challenges are answer blocks of the
transcript oracle. `toView` gives the view of the format. Its coins are the blocks of the
rounds, and its transcript inputs are `input` of the root, the earlier rounds and the message of
each round. -/
structure RoundReading (F : FSFormat spec τ ℓ Salt Row V Tr R Out m) (M Z : Type) where
  /-- The view of the format, from a view in rounds. -/
  toView : Rounds.View M (spec.range τ) Z → V
  /-- The transcript input of a round, from the root, the rounds before it and its message. -/
  input : R → List (M × spec.range τ) → M → spec.domain τ
  coins_toView : ∀ v, F.coins (toView v) = v.1.map Prod.snd
  inputs_toView : ∀ r v, F.inputs r (toView v) = roundInputs (input r) [] v.1

/-- A prover in rounds with committed columns, for the format `F` read by `A`. `rows` are the
columns of the tree. `openedRow_view` says that the columns which the format reads at the opened
positions of a view of this prover are committed columns. -/
structure RoundProver (F : FSFormat spec τ ℓ Salt Row V Tr R Out m) (A : RoundReading F M Z)
    (Ω : Type) extends Rounds.Prover Ω (spec.range τ) M Z where
  /-- The committed columns. -/
  rows : Ω → Fin m → Row
  openedRow_view : ∀ ω bs j (h : j ∈ F.opened (A.toView (toProver.view ω bs))),
    F.openedRow (A.toView (toProver.view ω bs)) j h = rows ω j

variable {F : FSFormat spec τ ℓ Salt Row V Tr R Out m} {A : RoundReading F M Z}

/-- The `FSProver` of a prover in rounds. The transcript input after the blocks `bs` is
`A.input` of the root, the transcript of `bs` and the message after `bs`. The view of a run is
the view in rounds, read by `A.toView`. -/
def RoundProver.fsProver (G : RoundProver F A Ω) : FSProver F Ω where
  rows := G.rows
  next ω r bs := A.input r (G.rounds ω [] bs) (G.msg ω bs)
  view ω bs := A.toView (G.view ω bs)
  coins_view ω bs := by
    rw [A.coins_toView]
    exact G.map_snd_rounds ω [] bs
  inputs_view ω r bs := by
    rw [A.inputs_toView]
    exact roundInputs_rounds G.toProver (A.input r) ω [] bs
  openedRow_view := G.openedRow_view

/-- The stop of the hashed prover, from a public stop of the game in rounds: `halt` of the
transcript of the blocks so far. -/
def RoundProver.fsHalt (G : RoundProver F A Ω) (halt : List (M × spec.range τ) → Bool) :
    Ω → List (spec.range τ) → Bool :=
  fun ω bs => halt (G.rounds ω [] bs)

/-- What `forgetView` keeps of the image of a view in rounds is the image of what `Rounds.pass`
keeps, for the test `good` read through `toView`. -/
theorem forgetView_toView (A : RoundReading F M Z) (good : V → Bool)
    (v : Rounds.View M (spec.range τ) Z) :
    forgetView good (A.toView v) = (Rounds.pass (fun v => good (A.toView v)) v).map A.toView := by
  simp only [forgetView, Rounds.pass]
  split_ifs <;> rfl

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- The interactive view of `fsProver` is the coins-first view of the prover in rounds, read by
`toView`. -/
theorem interactiveView_fsProver (G : RoundProver F A Ω) (n : ℕ) (μ : PMF Ω) :
    interactiveView G.fsProver n μ = (G.toProver.coinsFirst n μ).map A.toView := by
  rw [interactiveView, Rounds.Prover.coinsFirst, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- **What the hashed protocol needs of the interactive view is a statement about the
interleaved game.** Let a view that passes `good` belong to a run that did not stop (`hgood`).
Then what `forgetView good` keeps of the interactive view of `fsProver` has the law of what is
kept of an attempt of the interleaved game with the stop `halt`, read by `toView`. -/
theorem interactiveView_forget_eq_interleaved (G : RoundProver F A Ω) (n : ℕ) (μ : PMF Ω)
    (good : V → Bool) (halt : List (M × spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (A.toView (G.view ω bs)) = true →
      ∀ i < bs.length, halt (G.rounds ω [] (bs.take i)) = false) :
    (interactiveView G.fsProver n μ).map (forgetView good) =
      ((G.toProver.interleaved halt n μ).map
        (Rounds.passed fun v => good (A.toView v))).map (Option.map A.toView) := by
  rw [interactiveView_fsProver, G.toProver.interleaved_passed _ halt hgood, PMF.map_comp,
    PMF.map_comp]
  exact congrArg (PMF.map · _) (funext (forgetView_toView A good))

/-- **The interactive input of the retry theorem, from the interleaved game.** If what is kept
of an interleaved attempt is within `ε` of `sim`, the hypothesis `hint` of
`fiatShamir_halt_forget_error_bound` holds for `fsProver`, with the simulator `sim` read by
`toView`. `sim` has no witness if the given one has none: `toView` is a public function. -/
theorem hint_of_interleaved (G : RoundProver F A Ω) (n : ℕ) (μ : PMF Ω) (good : V → Bool)
    (halt : List (M × spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (A.toView (G.view ω bs)) = true →
      ∀ i < bs.length, halt (G.rounds ω [] (bs.take i)) = false)
    {sim : PMF (Option (Rounds.View M (spec.range τ) Z))} {ε : ℝ≥0∞}
    (h : EventClose
      ((G.toProver.interleaved halt n μ).map (Rounds.passed fun v => good (A.toView v))) sim ε) :
    EventClose ((interactiveView G.fsProver n μ).map (forgetView good))
      (sim.map (Option.map A.toView)) ε := by
  rw [interactiveView_forget_eq_interleaved G n μ good halt hgood]
  exact h.map _

end Bridge

end PQZcash.Hinoki.ZK

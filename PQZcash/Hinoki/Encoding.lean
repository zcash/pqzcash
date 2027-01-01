module

public import PQZcash.Hinoki.Step
public import PQZcash.Hinoki.Transcript

@[expose] public section

/-!
# What a stage of the verifier consumed of its stream

The stages of the verifier keep the part of the proof's stream that they have not read in their
state, and absorb what they read into their transcript. This file has the property of a step
that says that the bytes it consumed are fixed by what it decoded, in a form that passes through
the ways in which the stages are built from their steps.

## The property

`Keeps f step`: an accepted run of the step leaves a state at which `f` is what it was. With
`f` the bytes that the transcript absorbed followed by the bytes not read yet
(`absorbed`), it says that every byte that the step consumed is a byte that the transcript
absorbed, in the same order, and that nothing else was absorbed. So the bytes that an accepted
run consumed to the end of its stream are the messages that it decoded, and two accepted runs that
absorbed the same messages consumed the same bytes.

It passes through `pure`, `>>=` and loops over a list (`Keeps.pure`, `Keeps.bind`,
`Keeps.forIn`), through a read of the state (`Keeps.of_state`, `Keeps.get_bind`), and a step
that never accepts has it (`Keeps.of_never`, `Keeps.refuse`).

## What is proved, and what is not

Proved: the property, and the ways in which it passes through the construction of a stage. No
step of a stage is shown to have it here; the files under `PQZcash/Hinoki/Encoding/` do that.
-/

namespace PQZcash.Hinoki.Encoding

open PQZcash.Oracle

/-- The bytes that the absorbed steps of a history hold, in order. A sampled step holds none. -/
def absorbed (history : List Transcript.Entry) : List UInt8 :=
  history.flatMap fun
    | .absorbed message => message
    | .sampled _ => []

/-- The absorbed bytes of two histories one after the other are those of each, in turn. -/
theorem absorbed_append (h h' : List Transcript.Entry) :
    absorbed (h ++ h') = absorbed h ++ absorbed h' := List.flatMap_append

/-- The absorbed bytes of an absorbed message are that message. -/
theorem absorbed_absorbed (message : List UInt8) : absorbed [.absorbed message] = message := by
  simp [absorbed]

/-- A sampled step holds no absorbed bytes. -/
theorem absorbed_sampled (output : List UInt8) : absorbed [.sampled output] = [] := by
  simp [absorbed]

variable {σ α β γ : Type}

/-- **A step keeps `f`**: after an accepted run, against any oracles, `f` of the state at the
end is `f` of the state at the start. -/
def Keeps (f : σ → β) (step : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) → f last = f s

namespace Keeps

variable {f : σ → β}

/-- A step that only returns keeps everything. -/
theorem pure (a : α) : Keeps f (Pure.pure a : Step σ α) := by
  intro O s b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]

/-- A step that never accepts keeps everything. -/
theorem of_never {step : Step σ α}
    (h : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s ≠ .ok (a, last)) :
    Keeps f step :=
  fun O s a last hrun => absurd hrun (h O s a last)

/-- A refusal keeps everything. -/
theorem refuse : Keeps f (Step.refuse : Step σ α) :=
  of_never fun O s a last h => by
    rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- Two steps in sequence keep `f`, if each does. -/
theorem bind {step : Step σ α} {k : α → Step σ γ} (hstep : Keeps f step)
    (hk : ∀ a, Keeps f (k a)) : Keeps f (step >>= k) := by
  intro O s b last h
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  rw [hk a O mid b last hrest, hstep O s a mid hrun]

/-- A loop over a list keeps `f`, if each turn does. -/
theorem forIn {δ : Type} (l : List δ) {g : δ → γ → Step σ (ForInStep γ)}
    (hg : ∀ c b, Keeps f (g c b)) (init : γ) : Keeps f (ForIn.forIn l init g) := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact pure init
  | cons c l ih =>
    rw [List.forIn_cons]
    refine bind (hg c init) fun r => ?_
    cases r with
    | done b => exact pure b
    | yield b => exact ih b

/-- A step that reads the state first, moves it in a way that keeps `f`, and goes on with a step
that keeps `f`, keeps `f`. -/
theorem of_state {step : Step σ α} (prog : σ → Step σ α) (move : σ → σ)
    (hstep : ∀ (O : blake3.Tables) (s : σ), step.result O s = (prog s).result O (move s))
    (hmove : ∀ s, f (move s) = f s) (hprog : ∀ s, Keeps f (prog s)) : Keeps f step := by
  intro O s a last h
  rw [hstep] at h
  rw [hprog s O (move s) a last h, hmove]

/-- A step that reads the state and goes on keeps `f`, if what it goes on with does. -/
theorem get_bind {k : σ → Step σ α} (hk : ∀ s, Keeps f (k s)) : Keeps f (get >>= k) :=
  of_state k id (fun O s => by rw [Step.result_bind, Step.result_get]; rfl) (fun _ => rfl) hk

end Keeps

end PQZcash.Hinoki.Encoding

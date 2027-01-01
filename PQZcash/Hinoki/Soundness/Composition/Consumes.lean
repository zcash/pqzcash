module

public import PQZcash.Hinoki.Step

@[expose] public section

/-!
# A step reads a start of its stream

A replay rebuilds the stream that a run read from what its transcript absorbed, but the bytes
after the last read are not recorded. A step that only reads a start of its stream is accepted,
with the same result, on any stream with that start: `Consumes`.

* `StreamOf σ`: the stream of a state, and the state with another stream.
* `StreamOf.Consumes step`: every accepted run read some bytes off the front of the stream, and
  from the state with those bytes and any rest, the step is accepted with the same result and
  leaves the same state with that rest.
* It passes through `pure`, `>>=`, loops, `of_never`, `get_bind`, and holds of a step that does
  not look at the stream (`of_blind`).
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The stream of a state type**: the bytes left, and the state with other bytes left. -/
structure StreamOf (σ : Type) where
  /-- The bytes that are left. -/
  bytes : σ → List UInt8
  /-- The state with other bytes left. -/
  withBytes : σ → List UInt8 → σ
  /-- The state with other bytes has them. -/
  bytes_withBytes : ∀ s b, bytes (withBytes s b) = b
  /-- Replacing the bytes twice is replacing them once. -/
  withBytes_withBytes : ∀ s b b', withBytes (withBytes s b) b' = withBytes s b'
  /-- Replacing the bytes with the bytes is nothing. -/
  withBytes_bytes : ∀ s, withBytes s (bytes s) = s

namespace StreamOf

variable {σ α β γ : Type} (S : StreamOf σ)

/-- **A step reads a start of its stream**: an accepted run read `read` off the front, and from
the state with `read` and any rest, the step is accepted with the same result and leaves the
same state with that rest. -/
def Consumes (step : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
    ∃ read : List UInt8, S.bytes s = read ++ S.bytes last
      ∧ ∀ rest, step.result O (S.withBytes s (read ++ rest)) = .ok (a, S.withBytes last rest)

/-- **A step that does not look at the stream**: from the state with other bytes, it does what
it does, and leaves those bytes. -/
def Blind (step : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
    S.bytes last = S.bytes s ∧ ∀ b, step.result O (S.withBytes s b) = .ok (a, S.withBytes last b)

variable {S}

/-- A step that does not look at the stream reads nothing of it. -/
theorem Consumes.of_blind {step : Step σ α} (h : S.Blind step) : S.Consumes step := by
  intro O s a last hrun
  obtain ⟨hbytes, hrest⟩ := h O s a last hrun
  exact ⟨[], by rw [hbytes, List.nil_append], fun rest => by rw [List.nil_append]; exact hrest rest⟩

/-- A step that only returns reads nothing. -/
theorem Consumes.pure (a : α) : S.Consumes (Pure.pure a : Step σ α) := by
  intro O s b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], rfl, fun rest => by rw [List.nil_append]; rfl⟩

/-- A step that never accepts reads a start of its stream. -/
theorem Consumes.of_never {step : Step σ α}
    (h : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s ≠ .ok (a, last)) :
    S.Consumes step :=
  fun O s a last hrun => absurd hrun (h O s a last)

/-- A refusal reads a start of its stream. -/
theorem Consumes.refuse : S.Consumes (Step.refuse : Step σ α) :=
  Consumes.of_never fun O s a last h => by rw [Step.result_refuse] at h; exact absurd h (by simp)

/-- **Two steps in sequence read a start of the stream**, if each does. -/
theorem Consumes.bind {step : Step σ α} {k : α → Step σ β} (hstep : S.Consumes step)
    (hk : ∀ a, S.Consumes (k a)) : S.Consumes (step >>= k) := by
  intro O s b last h
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  obtain ⟨read, hbytes, hread⟩ := hstep O s a mid hrun
  obtain ⟨read', hbytes', hread'⟩ := hk a O mid b last hrest
  refine ⟨read ++ read', by rw [hbytes, hbytes', List.append_assoc], fun rest => ?_⟩
  rw [Step.result_bind, List.append_assoc, hread (read' ++ rest)]
  exact hread' rest

/-- **A loop reads a start of the stream**, if each turn does. -/
theorem Consumes.forIn (l : List γ) {f : γ → β → Step σ (ForInStep β)}
    (hf : ∀ c b, S.Consumes (f c b)) (init : β) : S.Consumes (forIn l init f) := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact Consumes.pure init
  | cons c l ih =>
    rw [List.forIn_cons]
    refine Consumes.bind (hf c init) fun r => ?_
    cases r with
    | done b => exact Consumes.pure b
    | yield b => exact ih b

/-- **A step that reads the state and goes on reads a start of the stream**, if what it goes on
with does, and does not depend on the stream of the state that it read. -/
theorem Consumes.get_bind {k : σ → Step σ α} (hk : ∀ s, S.Consumes (k s))
    (hind : ∀ s b, k (S.withBytes s b) = k s) : S.Consumes (get >>= k) := by
  intro O s a last h
  rw [Step.result_bind, Step.result_get] at h
  obtain ⟨read, hbytes, hread⟩ := hk s O s a last h
  refine ⟨read, hbytes, fun rest => ?_⟩
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [hind]
  exact hread rest

end StreamOf

end PQZcash.Hinoki.Composition

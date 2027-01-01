module

public import PQZcash.Hinoki.Step

@[expose] public section

/-!
# An honest prover that writes where the verifier reads

A stage of the verifier reads a stream of bytes against a transcript, and its challenges come
from the transcript, which absorbs what it reads. An honest prover therefore has to know the
transcript before it writes its next message. Here the honest prover of a stage is a step over
the verifier's own state that *writes*: where the verifier reads a message, the prover appends
the message's bytes to the state's stream and absorbs them, and where the verifier samples a
challenge, the prover does the same.

`Mirrored σ` says how a state `σ` of a stage holds its stream, and at which states an honest
prover of the stage can be stopped (a proof of work with no passing nonce, a challenge that the
verifier refuses, a limit on samples met). It is what the masked Pallas reduction's exchange and
the BitZ reduction's exchange share.

* `MirrorAt` and `Mirror` say that a prover's step is followed by the verifier's: whenever the
  prover's step accepts, it has appended some bytes to its stream, and the verifier's step, on a
  stream that starts with those bytes, accepts with the same result and leaves the same state,
  with the rest of the stream. `Mirror.bind`, `Mirror.ite`, `Mirror.forIn` and `Mirror.get_bind`
  carry it through the verifier's sequences, choices, loops and reads of the state.
* `Outcome` says that a prover's step either accepts, with a property of what it leaves, or
  stops at a state where an honest prover can be stopped (`Mirrored.stuck`). `Outcome.bind` and
  `Outcome.forIn` carry it. `Outcome.mirror` joins the two.
* `Ensures` says what an accepted step leaves, without the states where it can be stopped, and
  `Writes` that an accepted step appends exactly `n` bytes to its stream. They count the honest
  provers' streams: the count of a sequence is the sum, and that of a loop the sum of its turns.
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (refuse)

/-- **A state of a stage that holds a stream**: the stream, the state with another stream, and
the states where an honest prover of the stage can be stopped. -/
class Mirrored (σ : Type) where
  /-- The stream that the state holds. -/
  bytes : σ → List UInt8
  /-- The state with another stream. -/
  withBytes : σ → List UInt8 → σ
  /-- The states where an honest prover can be stopped, for the oracles. -/
  stuck : blake3.Tables → σ → Prop

variable {σ α β : Type} [Mirrored σ] {O : blake3.Tables}

/-! ## The verifier follows the prover -/

/-- **The verifier follows the prover from a state.** Whenever the prover's step accepts from
`e`, it has appended bytes `sent` to the stream that it writes, and the verifier's step, from the
same state with a stream that starts with `sent`, accepts with the same result and leaves the
same state, with the rest of the stream. -/
def MirrorAt (O : blake3.Tables) (prover verifier : Hinoki.Step σ α) (e : σ) : Prop :=
  ∀ a e', prover.result O e = .ok (a, e') → ∃ sent : List UInt8,
    Mirrored.bytes e' = Mirrored.bytes e ++ sent ∧
      ∀ rest, verifier.result O (Mirrored.withBytes e (sent ++ rest))
        = .ok (a, Mirrored.withBytes e' rest)

/-- **The verifier follows the prover** from every state (`MirrorAt`). -/
def Mirror (O : blake3.Tables) (prover verifier : Hinoki.Step σ α) : Prop :=
  ∀ e, MirrorAt O prover verifier e

/-- A value that is returned is followed by the same value. -/
theorem Mirror.pure (O : blake3.Tables) (a : α) :
    Mirror O (Pure.pure a : Hinoki.Step σ α) (Pure.pure a) := by
  intro e b e' h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by simp, fun rest => rfl⟩

/-- A refusal accepts nothing, so anything follows it. -/
theorem Mirror.refuse (O : blake3.Tables) (verifier : Hinoki.Step σ α) :
    Mirror O (refuse : Hinoki.Step σ α) verifier := by
  intro e a e' h
  rw [Step.result_refuse] at h
  exact absurd h (by simp)

/-- **Two steps in sequence are followed** by two steps in sequence that follow them. -/
theorem Mirror.bind {p v : Hinoki.Step σ α} {q w : α → Hinoki.Step σ β}
    (hp : Mirror O p v) (hq : ∀ a, Mirror O (q a) (w a)) : Mirror O (p >>= q) (v >>= w) := by
  intro e b e2 h
  obtain ⟨a, e1, h1, h2⟩ := Step.of_result_bind h
  obtain ⟨sent1, hbytes1, hv⟩ := hp e a e1 h1
  obtain ⟨sent2, hbytes2, hw⟩ := hq a e1 b e2 h2
  refine ⟨sent1 ++ sent2, by rw [hbytes2, hbytes1, List.append_assoc], fun rest => ?_⟩
  rw [Step.result_bind, List.append_assoc, hv]
  exact hw rest

/-- A choice between two steps is followed by the same choice between two that follow them. -/
theorem Mirror.ite {c : Prop} [Decidable c] {p p' v v' : Hinoki.Step σ α} (hp : Mirror O p v)
    (hp' : Mirror O p' v') : Mirror O (if c then p else p') (if c then v else v') := by
  split
  · exact hp
  · exact hp'

/-- **A loop is followed** by the same loop of steps that follow its turns. -/
theorem Mirror.forIn {γ : Type} (l : List γ) {f g : γ → β → Hinoki.Step σ (ForInStep β)}
    (h : ∀ x b, Mirror O (f x b) (g x b)) (init : β) :
    Mirror O (ForIn.forIn l init f) (ForIn.forIn l init g) := by
  induction l generalizing init with
  | nil => exact Mirror.pure O init
  | cons x l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine Mirror.bind (h x init) fun r => ?_
    cases r with
    | done b => exact Mirror.pure O b
    | yield b => exact ih b

/-- A loop over a range of numbers is followed by the same loop of steps that follow its turns. -/
theorem Mirror.forIn_range (range : Std.Legacy.Range)
    {f g : ℕ → β → Hinoki.Step σ (ForInStep β)} (h : ∀ x b, Mirror O (f x b) (g x b))
    (init : β) : Mirror O (ForIn.forIn range init f) (ForIn.forIn range init g) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Mirror.forIn _ h init

/-- **A step that reads the state is followed** by one that reads it, if what comes after
follows for every state, and the verifier's continuation does not look at the stream. -/
theorem Mirror.get_bind {q w : σ → Hinoki.Step σ α} (h : ∀ s, Mirror O (q s) (w s))
    (hw : ∀ (s : σ) (b : List UInt8), w (Mirrored.withBytes s b) = w s) :
    Mirror O (get >>= q) (get >>= w) := by
  intro e a e' hp
  rw [Step.result_bind, Step.result_get] at hp
  obtain ⟨sent, hbytes, hv⟩ := h e e a e' hp
  refine ⟨sent, hbytes, fun rest => ?_⟩
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [hw]
  exact hv rest

/-! ## What a prover's step does -/

/-- **What a prover's step does from a state**: it accepts and what it leaves has the property
`post`, or it stops at a state where an honest prover can be stopped (`Mirrored.stuck`). -/
def Outcome (O : blake3.Tables) (prover : Hinoki.Step σ α) (e : σ) (post : α → σ → Prop) :
    Prop :=
  (∃ a e', prover.result O e = .ok (a, e') ∧ post a e')
    ∨ ∃ s, prover.result O e = .error s ∧ Mirrored.stuck O s

/-- A step that accepts with a property has that outcome. -/
theorem Outcome.of_ok {p : Hinoki.Step σ α} {e : σ} {post : α → σ → Prop} {a : α} {e' : σ}
    (h : p.result O e = .ok (a, e')) (hpost : post a e') : Outcome O p e post :=
  .inl ⟨a, e', h, hpost⟩

/-- A weaker property is an outcome too. -/
theorem Outcome.mono {p : Hinoki.Step σ α} {e : σ} {post post' : α → σ → Prop}
    (h : Outcome O p e post) (himp : ∀ a e', post a e' → post' a e') : Outcome O p e post' := by
  rcases h with ⟨a, e', hp, hpost⟩ | hstuck
  · exact .inl ⟨a, e', hp, himp a e' hpost⟩
  · exact .inr hstuck

/-- **Two steps in sequence**: if the first has an outcome with a property, and the second has one
from every state with that property, so has the sequence. -/
theorem Outcome.bind {p : Hinoki.Step σ α} {q : α → Hinoki.Step σ β} {e : σ}
    {mid : α → σ → Prop} {post : β → σ → Prop} (hp : Outcome O p e mid)
    (hq : ∀ a e', mid a e' → Outcome O (q a) e' post) : Outcome O (p >>= q) e post := by
  rcases hp with ⟨a, e1, h1, hmid⟩ | ⟨s, hs, hstuck⟩
  · rcases hq a e1 hmid with ⟨b, e2, h2, hpost⟩ | ⟨s, hs, hstuck⟩
    · exact .inl ⟨b, e2, by rw [Step.result_bind, h1]; exact h2, hpost⟩
    · exact .inr ⟨s, by rw [Step.result_bind, h1]; exact hs, hstuck⟩
  · exact .inr ⟨s, by rw [Step.result_bind, hs], hstuck⟩

/-- A step that reads the state has the outcome of what comes after, from the state. -/
theorem Outcome.get_bind {q : σ → Hinoki.Step σ α} {e : σ} {post : α → σ → Prop}
    (h : Outcome O (q e) e post) : Outcome O (get >>= q) e post := by
  rcases h with ⟨a, e', hq, hpost⟩ | ⟨s, hq, hstuck⟩
  · exact .inl ⟨a, e', by rw [Step.result_bind, Step.result_get]; exact hq, hpost⟩
  · exact .inr ⟨s, by rw [Step.result_bind, Step.result_get]; exact hq, hstuck⟩

/-- **A loop**: if each turn, from a state with the property `P` of the elements passed so far,
goes on with the property of one more, the loop has the property of all of them. -/
theorem Outcome.forIn {γ : Type} (P : List γ → β → σ → Prop)
    (f : γ → β → Hinoki.Step σ (ForInStep β)) (l : List γ)
    (hstep : ∀ (passed : List γ) (x : γ) (b : β) (s : σ),
      (∃ rest, l = passed ++ x :: rest) → P passed b s →
      Outcome O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Outcome O (ForIn.forIn l init f) s (P l) := by
  suffices hgen : ∀ (passed rest : List γ), l = passed ++ rest → ∀ (b : β) (s : σ),
      P passed b s → Outcome O (ForIn.forIn rest b f) s (P l) from hgen [] l rfl init s h0
  intro passed rest
  induction rest generalizing passed with
  | nil =>
    intro hl b s hP
    rw [List.append_nil] at hl
    subst hl
    exact .inl ⟨b, s, by rw [List.forIn_nil, Step.result_pure], hP⟩
  | cons x rest ih =>
    intro hl b s hP
    rw [List.forIn_cons]
    refine Outcome.bind (hstep passed x b s ⟨rest, hl⟩ hP) fun r s' ⟨b', hr, hP'⟩ => ?_
    subst hr
    exact ih (passed ++ [x]) (by rw [hl, List.append_assoc, List.singleton_append]) b' s' hP'

/-- A loop over a range of numbers, with the property of the numbers passed so far. -/
theorem Outcome.forIn_range (n : ℕ) (P : List ℕ → β → σ → Prop)
    (f : ℕ → β → Hinoki.Step σ (ForInStep β))
    (hstep : ∀ (passed : List ℕ) (x : ℕ) (b : β) (s : σ),
      (∃ rest, List.range' 0 n = passed ++ x :: rest) → P passed b s →
      Outcome O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Outcome O (ForIn.forIn [0:n] init f) s (P (List.range' 0 n)) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  exact Outcome.forIn P f _ hstep h0

/-- A loop over a range of numbers from `m` up to `n`, with the property of the numbers passed so
far. -/
theorem Outcome.forIn_rangeFrom (m n : ℕ) (P : List ℕ → β → σ → Prop)
    (f : ℕ → β → Hinoki.Step σ (ForInStep β))
    (hstep : ∀ (passed : List ℕ) (x : ℕ) (b : β) (s : σ),
      (∃ rest, List.range' m (n - m) = passed ++ x :: rest) → P passed b s →
      Outcome O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Outcome O (ForIn.forIn [m:n] init f) s (P (List.range' m (n - m))) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  exact Outcome.forIn P f _ hstep h0

/-- **An outcome that the verifier follows.** If a prover's step has an outcome from `e` and the
verifier follows it, then either the prover accepts, and the verifier, on a stream that starts
with what the prover sent, accepts with the prover's result and leaves its state, and the
property holds; or the prover stopped where an honest prover can be stopped. -/
theorem Outcome.mirror {p v : Hinoki.Step σ α} {e : σ} {post : α → σ → Prop}
    (h : Outcome O p e post) (hv : Mirror O p v) :
    (∃ a e' sent, p.result O e = .ok (a, e') ∧ Mirrored.bytes e' = Mirrored.bytes e ++ sent
      ∧ (∀ rest, v.result O (Mirrored.withBytes e (sent ++ rest))
        = .ok (a, Mirrored.withBytes e' rest))
      ∧ post a e')
      ∨ ∃ s, p.result O e = .error s ∧ Mirrored.stuck O s := by
  rcases h with ⟨a, e', hp, hpost⟩ | hstuck
  · obtain ⟨sent, hbytes, hrun⟩ := hv e a e' hp
    exact .inl ⟨a, e', sent, hp, hbytes, hrun, hpost⟩
  · exact .inr hstuck

/-! ## What a prover's step leaves when it accepts, and how many bytes it writes

`Outcome` also says where a prover can be stopped. To count what a prover writes, only its
accepted runs matter: `Ensures` says that what an accepted step leaves has a property, and
`Writes` that an accepted step, from a state with an invariant, keeps it and has appended exactly
`n` bytes to the stream. Both are carried through sequences, choices, reads of the state and loops
(the count of a loop is the sum of the counts of its turns). -/

/-- **What a prover's step leaves when it accepts**, from a state: the property `post` of its
result and of the state that it leaves. -/
def Ensures (O : blake3.Tables) (prover : Hinoki.Step σ α) (e : σ) (post : α → σ → Prop) :
    Prop :=
  ∀ a e', prover.result O e = .ok (a, e') → post a e'

omit [Mirrored σ] in
/-- A value that is returned leaves the state as it is. -/
theorem Ensures.pure {e : σ} {post : α → σ → Prop} (a : α) (h : post a e) :
    Ensures O (Pure.pure a : Hinoki.Step σ α) e post := by
  intro b e' hp
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact h

omit [Mirrored σ] in
/-- A refusal accepts nothing. -/
theorem Ensures.refuse {e : σ} {post : α → σ → Prop} :
    Ensures O (refuse : Hinoki.Step σ α) e post := by
  intro a e' hp
  rw [Step.result_refuse] at hp
  exact absurd hp (by simp)

omit [Mirrored σ] in
/-- A step that accepts with a property ensures it. -/
theorem Ensures.of_ok {p : Hinoki.Step σ α} {e : σ} {post : α → σ → Prop} {a : α} {e' : σ}
    (h : p.result O e = .ok (a, e')) (hpost : post a e') : Ensures O p e post := by
  intro b e'' hp
  rw [h, Except.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact hpost

omit [Mirrored σ] in
/-- A weaker property is ensured too. -/
theorem Ensures.mono {p : Hinoki.Step σ α} {e : σ} {post post' : α → σ → Prop}
    (h : Ensures O p e post) (himp : ∀ a e', post a e' → post' a e') : Ensures O p e post' :=
  fun a e' hp => himp a e' (h a e' hp)

omit [Mirrored σ] in
/-- What a step ensures holds of an accepted run. -/
theorem Ensures.apply {p : Hinoki.Step σ α} {e : σ} {post : α → σ → Prop} (h : Ensures O p e post)
    {a : α} {e' : σ} (hp : p.result O e = .ok (a, e')) : post a e' :=
  h a e' hp

omit [Mirrored σ] in
/-- **Two steps in sequence**: if the first ensures a property, and the second ensures another
from every state with it, the sequence ensures the second. -/
theorem Ensures.bind {p : Hinoki.Step σ α} {q : α → Hinoki.Step σ β} {e : σ}
    {mid : α → σ → Prop} {post : β → σ → Prop} (hp : Ensures O p e mid)
    (hq : ∀ a e', mid a e' → Ensures O (q a) e' post) : Ensures O (p >>= q) e post := by
  intro b e2 h
  obtain ⟨a, e1, h1, h2⟩ := Step.of_result_bind h
  exact hq a e1 (hp a e1 h1) b e2 h2

omit [Mirrored σ] in
/-- A step that reads the state ensures what comes after ensures, from the state. -/
theorem Ensures.get_bind {q : σ → Hinoki.Step σ α} {e : σ} {post : α → σ → Prop}
    (h : Ensures O (q e) e post) : Ensures O (get >>= q) e post := by
  intro a e' hp
  rw [Step.result_bind, Step.result_get] at hp
  exact h a e' hp

omit [Mirrored σ] in
/-- A choice between two steps ensures what both ensure. -/
theorem Ensures.ite {c : Prop} [Decidable c] {p p' : Hinoki.Step σ α} {e : σ}
    {post : α → σ → Prop} (hp : c → Ensures O p e post) (hp' : ¬c → Ensures O p' e post) :
    Ensures O (if c then p else p') e post := by
  split
  · rename_i h
    exact hp h
  · rename_i h
    exact hp' h

/-- Every accepted step ensures what its outcome says. -/
theorem Ensures.of_outcome {p : Hinoki.Step σ α} {e : σ} {post : α → σ → Prop}
    (h : Outcome O p e post) : Ensures O p e post := by
  intro a e' hp
  rcases h with ⟨b, e'', hb, hpost⟩ | ⟨s, hs, -⟩
  · rw [hp, Except.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hpost
  · rw [hp] at hs
    exact absurd hs (by simp)

omit [Mirrored σ] in
/-- **A loop**: if each turn, from a state with the property `P` of the elements passed so far,
yields with the property of one more, the loop ensures the property of all of them. -/
theorem Ensures.forIn {γ : Type} (P : List γ → β → σ → Prop)
    (f : γ → β → Hinoki.Step σ (ForInStep β)) (l : List γ)
    (hstep : ∀ (passed : List γ) (x : γ) (b : β) (s : σ),
      (∃ rest, l = passed ++ x :: rest) → P passed b s →
      Ensures O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Ensures O (ForIn.forIn l init f) s (P l) := by
  suffices hgen : ∀ (passed rest : List γ), l = passed ++ rest → ∀ (b : β) (s : σ),
      P passed b s → Ensures O (ForIn.forIn rest b f) s (P l) from hgen [] l rfl init s h0
  intro passed rest
  induction rest generalizing passed with
  | nil =>
    intro hl b s hP
    rw [List.append_nil] at hl
    subst hl
    rw [List.forIn_nil]
    exact Ensures.pure b hP
  | cons x rest ih =>
    intro hl b s hP
    rw [List.forIn_cons]
    refine Ensures.bind (hstep passed x b s ⟨rest, hl⟩ hP) fun r s' ⟨b', hr, hP'⟩ => ?_
    subst hr
    exact ih (passed ++ [x]) (by rw [hl, List.append_assoc, List.singleton_append]) b' s' hP'

omit [Mirrored σ] in
/-- A loop over a range of numbers, with the property of the numbers passed so far. -/
theorem Ensures.forIn_range (m n : ℕ) (P : List ℕ → β → σ → Prop)
    (f : ℕ → β → Hinoki.Step σ (ForInStep β))
    (hstep : ∀ (passed : List ℕ) (x : ℕ) (b : β) (s : σ),
      (∃ rest, List.range' m (n - m) = passed ++ x :: rest) → P passed b s →
      Ensures O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Ensures O (ForIn.forIn [m:n] init f) s (P (List.range' m (n - m))) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  exact Ensures.forIn P f _ hstep h0

/-- **A step writes `n` bytes**, for an invariant `inv` of the states: from a state with the
invariant, whenever it accepts, it leaves a state with the invariant and a stream that is the one
it started from with exactly `n` more bytes. -/
def Writes (O : blake3.Tables) (prover : Hinoki.Step σ α) (inv : σ → Prop) (n : ℕ) : Prop :=
  ∀ e, inv e → Ensures O prover e fun _ e' =>
    inv e' ∧ (Mirrored.bytes e').length = (Mirrored.bytes e).length + n

/-- A value that is returned writes nothing. -/
theorem Writes.pure (inv : σ → Prop) (a : α) :
    Writes O (Pure.pure a : Hinoki.Step σ α) inv 0 :=
  fun _ he => Ensures.pure a ⟨he, rfl⟩

/-- A refusal accepts nothing, so it writes any number of bytes. -/
theorem Writes.refuse (inv : σ → Prop) (n : ℕ) : Writes O (refuse : Hinoki.Step σ α) inv n :=
  fun _ _ => Ensures.refuse

/-- **Two steps in sequence write what the first writes and then what the second does.** -/
theorem Writes.bind {p : Hinoki.Step σ α} {q : α → Hinoki.Step σ β} {inv : σ → Prop} {n m : ℕ}
    (hp : Writes O p inv n) (hq : ∀ a, Writes O (q a) inv m) :
    Writes O (p >>= q) inv (n + m) := by
  intro e he
  refine Ensures.bind (hp e he) fun a e1 ⟨he1, hlen1⟩ =>
    (hq a e1 he1).mono fun _ e2 ⟨he2, hlen2⟩ => ⟨he2, ?_⟩
  rw [hlen2, hlen1, Nat.add_assoc]

/-- A choice between two steps that write `n` bytes writes `n` bytes. -/
theorem Writes.ite {c : Prop} [Decidable c] {p p' : Hinoki.Step σ α} {inv : σ → Prop} {n : ℕ}
    (hp : Writes O p inv n) (hp' : Writes O p' inv n) :
    Writes O (if c then p else p') inv n := by
  split
  · exact hp
  · exact hp'

/-- A step with another count that is the same number writes that number. -/
theorem Writes.of_eq {p : Hinoki.Step σ α} {inv : σ → Prop} {n m : ℕ} (h : Writes O p inv n)
    (hnm : n = m) : Writes O p inv m :=
  hnm ▸ h

/-- **A step that reads the state** writes `n` bytes if what comes after writes them from each
state with the invariant. -/
theorem Writes.get_bind {q : σ → Hinoki.Step σ α} {inv : σ → Prop} {n : ℕ}
    (h : ∀ s, inv s → Ensures O (q s) s fun _ e' =>
      inv e' ∧ (Mirrored.bytes e').length = (Mirrored.bytes s).length + n) :
    Writes O (get >>= q) inv n :=
  fun e he => Ensures.get_bind (h e he)

/-- **A loop writes the sum of what its turns write**, if each turn yields. -/
theorem Writes.forIn {γ : Type} (f : γ → β → Hinoki.Step σ (ForInStep β)) (inv : σ → Prop)
    (count : γ → ℕ)
    (hstep : ∀ x b e, inv e → Ensures O (f x b) e fun r e' => (∃ b', r = .yield b') ∧ inv e'
      ∧ (Mirrored.bytes e').length = (Mirrored.bytes e).length + count x)
    (l : List γ) (init : β) :
    Writes O (ForIn.forIn l init f) inv (l.map count).sum := by
  intro e he
  refine (Ensures.forIn (l := l) (init := init)
    (fun passed _ s => inv s ∧ (Mirrored.bytes s).length
      = (Mirrored.bytes e).length + (passed.map count).sum) f
    (fun passed x b s _ ⟨hs, hlen⟩ => (hstep x b s hs).mono fun r s' ⟨⟨b', hr⟩, hs', hlen'⟩ =>
      ⟨b', hr, hs', by rw [hlen', hlen, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.add_assoc]⟩) ⟨he, rfl⟩).mono fun _ _ h => h

/-- A loop over a range of numbers writes the sum of what its turns write, if each turn yields. -/
theorem Writes.forIn_range (m n : ℕ) (f : ℕ → β → Hinoki.Step σ (ForInStep β)) (inv : σ → Prop)
    (count : ℕ → ℕ)
    (hstep : ∀ x b e, inv e → Ensures O (f x b) e fun r e' => (∃ b', r = .yield b') ∧ inv e'
      ∧ (Mirrored.bytes e').length = (Mirrored.bytes e).length + count x)
    (init : β) :
    Writes O (ForIn.forIn [m:n] init f) inv ((List.range' m (n - m)).map count).sum := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  exact Writes.forIn f inv count hstep _ init

/-- **What a step writes, on an accepted run**: the stream that it leaves has `n` more bytes. -/
theorem Writes.length {p : Hinoki.Step σ α} {inv : σ → Prop} {n : ℕ} (h : Writes O p inv n)
    {e : σ} (he : inv e) {a : α} {e' : σ} (hp : p.result O e = .ok (a, e')) :
    (Mirrored.bytes e').length = (Mirrored.bytes e).length + n :=
  (h e he a e' hp).2

end PQZcash.Hinoki.Complete

module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasRecorded
public import PQZcash.Hinoki.Soundness.Composition.Replay
public import PQZcash.Hinoki.Soundness.Composition.Consumes

@[expose] public section

/-!
# The masked Pallas exchange replays from its history

The steps of the third stage, and the parts of the exchange before each of its challenges,
replay against the oracles of the history that they leave (`Frame.Replays`), read only a start
of the Pallas stream (`StreamOf.Consumes`), and are recorded (`Frame.Recorded`): `PallasReplays`
bundles the three, so that they pass through `>>=`, loops and reads of the state together.

The proofs follow those of `PallasRecorded.lean`, step for step.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Exchange)

/-- The Pallas stream of a state of the exchange. -/
def pallasStream : StreamOf Exchange where
  bytes e := e.bytes
  withBytes e b := { e with bytes := b }
  bytes_withBytes _ _ := rfl
  withBytes_withBytes _ _ _ := rfl
  withBytes_bytes _ := rfl

/-- **A step that does not look at the stream reads a start of it**, when it reads the state
first and moves it: the step from `s` is `prog s` from `move s`, where `prog` and `move` do not
depend on the stream and `move` keeps it. -/
theorem StreamOf.Consumes.of_state {σ α : Type} {S : StreamOf σ} {step : Step σ α}
    (prog : σ → Step σ α) (move : σ → σ)
    (hstep : ∀ (O : blake3.Tables) (s : σ), step.result O s = (prog s).result O (move s))
    (hprog : ∀ s, S.Consumes (prog s)) (hind : ∀ s b, prog (S.withBytes s b) = prog s)
    (hmove : ∀ s b, move (S.withBytes s b) = S.withBytes (move s) b)
    (hbytes : ∀ s, S.bytes (move s) = S.bytes s) : S.Consumes step := by
  intro O s a last h
  rw [hstep] at h
  obtain ⟨read, hread, hrun⟩ := hprog s O (move s) a last h
  refine ⟨read, by rw [← hbytes, hread], fun rest => ?_⟩
  rw [hstep, hind, hmove]
  exact hrun rest


/-! ## The bundle -/

/-- **A step of the masked Pallas exchange replays**: it replays against the oracles of the
history that it leaves, reads only a start of the Pallas stream, and is recorded. -/
structure PallasReplays {α : Type} (step : Pallas.Step α) : Prop where
  /-- It replays against the oracles of a history, from a transcript of an ordinary context. -/
  replays : pallasFrame.ReplaysFrom step
  /-- It reads a start of the Pallas stream. -/
  consumes : pallasStream.Consumes step
  /-- It is recorded. -/
  recorded : pallasFrame.Recorded step

namespace PallasReplays

variable {α β γ : Type}

/-- A step that only returns. -/
theorem pure (a : α) : PallasReplays (Pure.pure a : Pallas.Step α) :=
  ⟨(Frame.Replays.pure a).replaysFrom, StreamOf.Consumes.pure a, Frame.Recorded.pure a⟩

/-- A refusal. -/
theorem refuse : PallasReplays (Step.refuse : Pallas.Step α) :=
  ⟨Frame.Replays.refuse.replaysFrom, StreamOf.Consumes.refuse, Frame.Recorded.refuse⟩

/-- **Two steps in sequence.** -/
theorem bind {step : Pallas.Step α} {k : α → Pallas.Step β} (hstep : PallasReplays step)
    (hk : ∀ a, PallasReplays (k a)) : PallasReplays (step >>= k) :=
  ⟨Frame.ReplaysFrom.bind hstep.replays (fun a => (hk a).replays) hstep.recorded.grows
      fun a => (hk a).recorded.grows,
    StreamOf.Consumes.bind hstep.consumes fun a => (hk a).consumes,
    Frame.Recorded.bind hstep.recorded fun a => (hk a).recorded⟩

/-- **A loop.** -/
theorem forIn (l : List γ) {f : γ → β → Pallas.Step (ForInStep β)}
    (hf : ∀ c b, PallasReplays (f c b)) (init : β) : PallasReplays (ForIn.forIn l init f) :=
  ⟨Frame.ReplaysFrom.forIn l (fun c b => (hf c b).replays) (fun c b => (hf c b).recorded.grows)
      init,
    StreamOf.Consumes.forIn l (fun c b => (hf c b).consumes) init,
    Frame.Recorded.forIn l (fun c b => (hf c b).recorded) init⟩

/-- **A step that reads the state and goes on**, with a step that states that agree share and
that does not depend on the stream. -/
theorem get_bind {k : Exchange → Pallas.Step α}
    (hagree : ∀ s s', pallasFrame.Agree s s' → k s = k s')
    (hind : ∀ s b, k { s with bytes := b } = k s) (hk : ∀ s, PallasReplays (k s)) :
    PallasReplays (get >>= k) :=
  ⟨Frame.ReplaysFrom.get_bind fun s => (hk s).replays,
    StreamOf.Consumes.get_bind (fun s => (hk s).consumes) hind,
    Frame.Recorded.get_bind hagree fun s => (hk s).recorded⟩

end PallasReplays

/-! ## The primitive steps -/

/-- What a read gives, against any oracles: it asks none. -/
theorem result_pallasRead (O : blake3.Tables) (e : Exchange) :
    Pallas.read.result O e = match readBytes 32 e.bytes with
      | some (message, rest) =>
        match (ByteCodec.ofBytesList? message : Option Fp) with
        | some value =>
          .ok (value, { e with bytes := rest, transcript := e.transcript.absorb message })
        | none => .error e
      | none => .error e := by
  unfold Pallas.read
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rcases hr : readBytes 32 e.bytes with _ | ⟨m, r⟩
  · rfl
  · dsimp only
    rcases hv : (ByteCodec.ofBytesList? m : Option Fp) with _ | v
    · rfl
    · dsimp only
      rw [Step.result_bind, Pallas.result_set]
      rfl

/-- **A read replays**: it reads 32 bytes off the front, absorbs them, and asks no oracle. -/
theorem pallasReplays_read : PallasReplays Pallas.read := by
  refine ⟨(Frame.Replays.of_free fun O O' e => by
      rw [result_pallasRead, result_pallasRead]).replaysFrom, ?_, recorded_pallasRead⟩
  intro O e v last h
  obtain ⟨message, rest, hlen, hvalue, rfl⟩ := of_pallasRead h
  have hread : readBytes 32 e.bytes = some (message, rest) := by
    rw [result_pallasRead] at h
    split at h
    · rename_i m r hr
      split at h
      · rw [Except.ok.injEq, Prod.mk.injEq] at h
        have hb := congrArg Exchange.bytes h.2
        have ht := congrArg Exchange.transcript h.2
        simp only at hb ht
        have hm : m = message := by
          have := congrArg Transcript.history ht
          simpa [Transcript.absorb] using this
        rw [hr, hm, hb]
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  obtain ⟨hbytes, -⟩ := eq_append_of_readBytes hread
  refine ⟨message, hbytes, fun rest' => ?_⟩
  rw [result_pallasRead]
  show (match readBytes 32 (message ++ rest') with
    | some (message, rest) => _ | none => _) = _
  rw [← hlen, readBytes_append]
  dsimp only
  rw [hvalue]
  rfl


/-- What a challenge gives: the sample of 64 bytes, in the field. -/
theorem result_pallasChallenge (O : blake3.Tables) (e : Exchange) :
    Pallas.challenge.result O e = .ok (Pallas.challengeOf ((e.transcript.sample 64).runTables O).1,
      { e with transcript := ((e.transcript.sample 64).runTables O).2 }) := rfl

/-- **A challenge replays**: its sample replays, and it does not look at the stream. -/
theorem pallasReplays_challenge : PallasReplays Pallas.challenge := by
  refine ⟨?_, StreamOf.Consumes.of_blind ?_, recorded_pallasChallenge⟩
  · intro O e x last hctx h hist hprefix
    rw [result_pallasChallenge, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hs := runTables_sample_canon (O := O) (t := e.transcript) (n := 64) (by decide) hctx rfl
      hprefix
    rw [result_pallasChallenge, hs]
    rfl
  · intro O e x last h
    rw [result_pallasChallenge, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun b => rfl⟩

/-- **Adding a form replays**: it asks no oracle and does not look at the stream. -/
theorem pallasReplays_constrain (value : Pallas.Affine) :
    PallasReplays (Pallas.constrain value) := by
  have hresult : ∀ (O : blake3.Tables) (e : Exchange), (Pallas.constrain value).result O e
      = .ok ((), { e with checks := e.checks.push value }) := fun _ _ => rfl
  refine ⟨(Frame.Replays.of_free fun O O' e => by rw [hresult, hresult]).replaysFrom,
    StreamOf.Consumes.of_blind ?_, recorded_pallasConstrain value⟩
  intro O e u last h
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, fun b => rfl⟩

/-- A masked message replays. -/
theorem pallasReplays_maskAt (index : ℕ) : PallasReplays (Pallas.maskAt index) :=
  pallasReplays_read.bind fun _ => PallasReplays.pure _

/-- **A product of two masked forms replays**: two reads, and two forms. -/
theorem pallasReplays_maskedProduct (left right : Pallas.Affine) (start : ℕ) :
    PallasReplays (Pallas.maskedProduct left right start) :=
  pallasReplays_read.bind fun _ => pallasReplays_read.bind fun _ =>
    (pallasReplays_constrain _).bind fun _ => (pallasReplays_constrain _).bind fun _ =>
      PallasReplays.pure _


/-- What an accepted challenge behind a proof of work did: it read 8 bytes of nonce off the
stream, the circuit proof of work passed and left a transcript, and the challenge was sampled
from there. -/
theorem of_pallasGrind_run {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ nonce rest t, readBytes 8 e.bytes = some (nonce, rest)
      ∧ (e.transcript.checkCircuitWork (UInt64.ofNat (ofListLE nonce))).runTables O = some t
      ∧ Pallas.challenge.result O { e with bytes := rest, transcript := t } = .ok (x, last) := by
  unfold Pallas.grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    rw [Step.result_bind, Pallas.result_lift] at h
    dsimp only at h
    split at h
    · rename_i t ht
      rw [Step.result_bind, Pallas.result_set] at h
      exact ⟨nonce, rest, t, hread, ht, h⟩
    · rw [Step.result_bind, Pallas.result_lift] at h
      exact absurd h (by simp [Pallas.result_throw])
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- The challenge behind a proof of work, from what it read and what the work left. -/
theorem result_pallasGrind_of {O : blake3.Tables} {e : Exchange} {nonce rest : List UInt8}
    {t : Transcript} (hread : readBytes 8 e.bytes = some (nonce, rest))
    (ht : (e.transcript.checkCircuitWork (UInt64.ofNat (ofListLE nonce))).runTables O = some t) :
    Pallas.grind.result O e
      = Pallas.challenge.result O { e with bytes := rest, transcript := t } := by
  unfold Pallas.grind
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [hread]
  dsimp only
  rw [Step.result_bind, Pallas.result_lift]
  dsimp only
  rw [ht]
  dsimp only
  rw [Step.result_bind, Pallas.result_set]

/-- **A challenge behind a proof of work replays**: it reads its nonce off the front of the
stream, its proof of work and its sample replay. -/
theorem pallasReplays_grind : PallasReplays Pallas.grind := by
  refine ⟨?_, ?_, recorded_pallasGrind⟩
  · intro O e x last hctx h hist hprefix
    obtain ⟨nonce, rest, t, hread, ht, hc⟩ := of_pallasGrind_run h
    obtain ⟨htt, -, -⟩ := Transcript.of_checkCircuitWork ht
    have hlast : last.transcript = ((t.sample 64).runTables O).2 := by
      rw [result_pallasChallenge, Except.ok.injEq, Prod.mk.injEq] at hc
      rw [← hc.2]
    have htprefix : t.history <+: hist := by
      have : t.history <+: last.transcript.history := by
        rw [hlast]
        exact List.prefix_append _ _
      exact this.trans hprefix
    have ht' := runTables_checkCircuitWork_canon hctx ht htprefix
    rw [result_pallasGrind_of hread ht']
    refine pallasReplays_challenge.replays O _ x last ?_ hc hist hprefix
    show OrdinaryContext t.context
    rw [htt]
    exact hctx
  · intro O e x last h
    obtain ⟨nonce, rest, t, hread, ht, hc⟩ := of_pallasGrind_run h
    obtain ⟨hbytes, hlen⟩ := eq_append_of_readBytes hread
    rw [result_pallasChallenge, Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨nonce, hbytes, fun rest' => ?_⟩
    have hread' : readBytes 8 ((pallasStream.withBytes e (nonce ++ rest')).bytes)
        = some (nonce, rest') := by
      show readBytes 8 (nonce ++ rest') = _
      rw [← hlen, readBytes_append]
    rw [result_pallasGrind_of hread' ht, result_pallasChallenge]
    rfl


/-- **A step that reads the state first replays**, if what it then runs does: the step from `s`
is `prog s` from `move s`, where `move` keeps the transcript, and neither depends on the stream
but for `move` keeping it. -/
theorem PallasReplays.of_state {α : Type} {step : Pallas.Step α} (prog : Exchange → Pallas.Step α)
    (move : Exchange → Exchange)
    (hstep : ∀ (O : blake3.Tables) (s : Exchange), step.result O s = (prog s).result O (move s))
    (htranscript : ∀ s, (move s).transcript = s.transcript)
    (hind : ∀ s b, prog { s with bytes := b } = prog s)
    (hmove : ∀ s b, move { s with bytes := b } = { move s with bytes := b })
    (hbytes : ∀ s, (move s).bytes = s.bytes)
    (hprog : ∀ s, PallasReplays (prog s)) (hrecorded : pallasFrame.Recorded step) :
    PallasReplays step :=
  ⟨Frame.ReplaysFrom.of_state prog move hstep (fun s => by
      show (move s).transcript.context = s.transcript.context
      rw [htranscript]) fun s => (hprog s).replays,
    StreamOf.Consumes.of_state prog move hstep (fun s => (hprog s).consumes) hind hmove hbytes,
    hrecorded⟩

/-- **A message of the gate sumcheck replays.** -/
theorem pallasReplays_message : PallasReplays Pallas.message := by
  refine PallasReplays.of_state
    (fun e => if e.messages = e.layout.messages then Step.refuse else Pallas.maskAt e.messages)
    (fun e => if e.messages = e.layout.messages then e else { e with messages := e.messages + 1 })
    ?_ ?_ (fun _ _ => rfl) ?_ ?_ ?_ recorded_pallasMessage
  · intro O e
    unfold Pallas.message
    rw [Step.result_bind, Step.result_get]
    dsimp only
    split
    · rw [Step.result_bind, Step.result_refuse, Step.result_refuse]
    · rw [Step.result_bind, Pallas.result_set]
  · intro e
    split <;> rfl
  · intro e b
    show (if e.messages = e.layout.messages then _ else _) = _
    split <;> rfl
  · intro e
    split <;> rfl
  · intro e
    split
    · exact PallasReplays.refuse
    · exact pallasReplays_maskAt _

/-- A step of the masked Pallas exchange that is known to replay. -/
syntax "pallas_replay_step" : tactic

macro_rules | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact PallasReplays.pure _)
macro_rules | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact PallasReplays.refuse)
macro_rules | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_read)
macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_challenge)
macro_rules | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_grind)
macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_message)
macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_maskAt _)
macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_constrain _)
macro_rules
  | `(tactic| pallas_replay_step) =>
    `(tactic| with_reducible exact pallasReplays_maskedProduct _ _ _)

/-- Take a step of the masked Pallas exchange apart into steps that replay: through `>>=`,
loops, and the cases of a condition. -/
macro "pallas_replays" : tactic => `(tactic|
  repeat (first
    | pallas_replay_step
    | with_reducible (refine PallasReplays.forIn _ (fun _ _ => ?_) _)
    | with_reducible (refine PallasReplays.bind ?_ (fun _ => ?_))
    | split
    | (dsimp only)))

/-- **A sacrifice replays.** -/
theorem pallasReplays_sacrifice (start : ℕ) : PallasReplays (Pallas.sacrifice start) := by
  unfold Pallas.sacrifice
  pallas_replays

macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_sacrifice _)

/-- **A product with the next triple replays.** -/
theorem pallasReplays_mul (left right : Pallas.Affine) : PallasReplays (Pallas.mul left right) := by
  refine PallasReplays.of_state
    (fun e => if e.products = e.layout.products then Step.refuse
      else Pallas.maskedProduct left right (e.layout.productStart e.products) >>= fun product =>
        if (!e.layout.batched) = true then
          Pallas.sacrifice (e.layout.productStart e.products) >>= fun _ => Pure.pure product
        else Pure.pure product)
    (fun e => if e.products = e.layout.products then e
      else { e with products := e.products + 1 }) ?_ ?_ (fun _ _ => rfl) ?_ ?_ ?_
    (recorded_pallasMul left right)
  · intro O e
    unfold Pallas.mul
    rw [Step.result_bind, Step.result_get]
    dsimp only
    by_cases hfull : e.products = e.layout.products
    · simp only [hfull, ↓reduceIte]
      rw [Step.result_bind, Step.result_refuse, Step.result_refuse]
    · simp only [hfull, ↓reduceIte]
      rw [Step.result_bind, Pallas.result_set]
  · intro e
    split <;> rfl
  · intro e b
    show (if e.products = e.layout.products then _ else _) = _
    split <;> rfl
  · intro e
    split <;> rfl
  · intro e
    pallas_replays

macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_mul _ _)

/-- **The rounds of the gate sumcheck replay.** -/
theorem pallasReplays_gateRounds (r : Relation) (claim : Pallas.Affine) :
    PallasReplays (Pallas.gateRounds r claim) := by
  unfold Pallas.gateRounds
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  pallas_replays

/-- **The check of the products in one batch replays.** -/
theorem pallasReplays_checkBatchedProducts : PallasReplays Pallas.checkBatchedProducts := by
  unfold Pallas.checkBatchedProducts
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine PallasReplays.get_bind ?_ (fun _ _ => rfl) fun e => ?_
  · rintro e e' ⟨-, hl, -, -, -⟩
    simp only [hl]
  · pallas_replays

/-- **The last challenge and its claim replay.** -/
theorem pallasReplays_batchChecks (value : Pallas.Affine) (words : ℕ) :
    PallasReplays (Pallas.batchChecks value words) := by
  unfold Pallas.batchChecks
  refine PallasReplays.bind pallasReplays_grind fun eta => ?_
  refine PallasReplays.get_bind ?_ (fun _ _ => rfl) fun e => ?_
  · rintro e e' ⟨-, -, -, -, hc⟩
    simp only [hc]
  · pallas_replays

macro_rules
  | `(tactic| pallas_replay_step) =>
    `(tactic| with_reducible exact pallasReplays_checkBatchedProducts)
macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_batchChecks _ _)

/-- **The end of the exchange replays.** -/
theorem pallasReplays_finish (value : Pallas.Affine) : PallasReplays (Pallas.finish value) := by
  unfold Pallas.finish
  refine PallasReplays.get_bind ?_ (fun _ _ => rfl) fun e => ?_
  · rintro e e' ⟨-, hl, hm, hp, -⟩
    simp only [hl, hm, hp]
  · pallas_replays

macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_gateRounds _ _)
macro_rules
  | `(tactic| pallas_replay_step) => `(tactic| with_reducible exact pallasReplays_finish _)

/-- **The masked reduction replays.** -/
theorem pallasReplays_reduce (r : Relation) (batch : Pallas.Batch) :
    PallasReplays (Pallas.reduce r batch) := by
  unfold Pallas.reduce
  pallas_replays

/-- **The end of the exchange before its last challenge replays.** -/
theorem pallasReplays_finishPrefix : PallasReplays finishPrefix := by
  unfold finishPrefix
  refine PallasReplays.get_bind ?_ (fun _ _ => rfl) fun e => ?_
  · rintro e e' ⟨-, hl, hm, hp, -⟩
    simp only [hl, hm, hp]
  · pallas_replays

end PQZcash.Hinoki.Composition

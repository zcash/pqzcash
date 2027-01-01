module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitStates
public import PQZcash.Hinoki.Soundness.Composition.Replay

@[expose] public section

/-!
# The fp64 bit sumcheck replays from its history

The steps of the fourth stage's exchange, whose state is the circuit transcript, replay against
the oracles of the history that they leave (`Frame.ReplaysFrom bitFrame`): a sample of a
challenge, a challenge within its samples, the challenges, an absorb, a proof of work, the
rounds, the parts before a mix and before the challenge of a round, and the exchange.
`BitReplays` bundles `ReplaysFrom` with `Grows`, so that they pass through `>>=` together.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitSumcheck (sampleOr challenge challenges absorbAll checkWork rounds exchange Challenges)

/-- **A step of the bit sumcheck replays**, and only extends the history. -/
structure BitReplays {α : Type} (step : BitSumcheck.Step α) : Prop where
  /-- It replays from a transcript of an ordinary context. -/
  replays : bitFrame.ReplaysFrom step
  /-- It only extends the history. -/
  grows : bitFrame.Grows step

namespace BitReplays

variable {α β : Type}

/-- A step that only returns. -/
theorem pure (a : α) : BitReplays (Pure.pure a : BitSumcheck.Step α) :=
  ⟨(Frame.Replays.pure a).replaysFrom, Frame.Grows.pure a⟩

/-- A refusal. -/
theorem refuse : BitReplays (Step.refuse : BitSumcheck.Step α) :=
  ⟨Frame.Replays.refuse.replaysFrom, Frame.Recorded.refuse.grows⟩

/-- Two steps in sequence. -/
theorem bind {step : BitSumcheck.Step α} {k : α → BitSumcheck.Step β} (hstep : BitReplays step)
    (hk : ∀ a, BitReplays (k a)) : BitReplays (step >>= k) :=
  ⟨Frame.ReplaysFrom.bind hstep.replays (fun a => (hk a).replays) hstep.grows
      fun a => (hk a).grows,
    Frame.Grows.bind hstep.grows fun a => (hk a).grows⟩

end BitReplays

/-- What one sample of a challenge gives: the sample of 16 bytes, and the element that it is, or
what follows from the transcript with the sample. -/
theorem result_sampleOr (O : blake3.Tables) (otherwise : BitSumcheck.Step Fq2) (t : Transcript) :
    (sampleOr otherwise).result O t
      = match (decode? ((t.sample 16).runTables O).1.toList : Option (Fq2 × List UInt8)) with
        | some (element, _) => .ok (element, ((t.sample 16).runTables O).2)
        | none => otherwise.result O ((t.sample 16).runTables O).2 := by
  rw [sampleOr, Step.result_bind, Step.result_bind, Step.result_get]
  dsimp only
  rw [Pallas.result_lift]
  dsimp only
  rw [Step.result_bind, Pallas.result_set]
  dsimp only
  generalize (decode? ((t.sample 16).runTables O).1.toList : Option (Fq2 × List UInt8)) = r
  rcases r with _ | ⟨element, rest⟩ <;> rfl

/-- **One sample of a challenge replays**, if what follows a sample that is no element does. -/
theorem bitReplays_sampleOr {otherwise : BitSumcheck.Step Fq2} (hother : BitReplays otherwise) :
    BitReplays (sampleOr otherwise) := by
  refine ⟨?_, ?_⟩
  · intro O t c last hctx h hist hprefix
    have hctx' : OrdinaryContext t.context := hctx
    rw [result_sampleOr] at h ⊢
    obtain ⟨⟨bytes, sampled⟩, hs⟩ : ∃ q, (t.sample 16).runTables O = q := ⟨_, rfl⟩
    simp only [hs] at h
    generalize hdec : (decode? bytes.toList : Option (Fq2 × List UInt8)) = r at h
    have hsampled : sampled.history <+: hist := by
      rcases r with _ | ⟨element, rest⟩
      · exact (hother.grows O _ c last h).2.trans hprefix
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2] at hprefix
        exact hprefix
    rw [runTables_sample_canon (by decide) hctx' hs hsampled]
    dsimp only
    rw [hdec]
    rcases r with _ | ⟨element, rest⟩
    · exact hother.replays O _ c last (by
        show OrdinaryContext sampled.context
        have : sampled.context = t.context := by
          have h2 := congrArg (fun q => q.2.context) hs
          exact h2.symm
        rw [this]
        exact hctx') h hist hprefix
    · exact h
  · intro O t c last h
    obtain ⟨bytes, ⟨-, rfl⟩ | ⟨-, hrest⟩⟩ := of_sampleOr h
    · exact ⟨rfl, List.prefix_append _ _⟩
    · obtain ⟨hcontext, hprefix⟩ := hother.grows O _ c last hrest
      exact ⟨hcontext, (List.prefix_append _ _).trans hprefix⟩


/-- **A challenge within its samples replays.** -/
theorem bitReplays_challenge : ∀ attempts : ℕ, BitReplays (challenge attempts)
  | 0 => BitReplays.refuse
  | attempts + 1 => bitReplays_sampleOr (bitReplays_challenge attempts)

/-- **Challenges one after another replay.** -/
theorem bitReplays_challenges (attempts : ℕ) : ∀ count : ℕ, BitReplays (challenges attempts count)
  | 0 => BitReplays.pure _
  | count + 1 => (bitReplays_challenge attempts).bind fun _ =>
      (bitReplays_challenges attempts count).bind fun _ => BitReplays.pure _

/-- **An absorb replays**: it asks no oracle. -/
theorem bitReplays_absorbAll (messages : List (List UInt8)) : BitReplays (absorbAll messages) :=
  ⟨(Frame.Replays.of_free fun _ _ _ => rfl).replaysFrom, grows_absorbAll messages⟩

/-- What a proof of work gives, when it passes. -/
theorem result_checkWork_of {O : blake3.Tables} {t checked : Transcript} {nonce : UInt64}
    (h : (t.checkCircuitWork nonce).runTables O = some checked) :
    (checkWork nonce).result O t = .ok ((), checked) := by
  unfold checkWork
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, Pallas.result_lift]
  dsimp only
  rw [h]
  rfl

/-- **A proof of work replays.** -/
theorem bitReplays_checkWork (nonce : UInt64) : BitReplays (checkWork nonce) := by
  refine ⟨?_, grows_checkWork nonce⟩
  intro O t u last hctx h hist hprefix
  unfold checkWork at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  rw [Step.result_bind, Pallas.result_lift] at h
  dsimp only at h
  cases hc : (t.checkCircuitWork nonce).runTables O with
  | none =>
    rw [hc] at h
    obtain ⟨_, _, _, hthrow⟩ := Step.of_result_bind h
    exact absurd hthrow (by simp [Pallas.result_throw])
  | some checked =>
    rw [hc] at h
    have hset : (Except.ok ((), checked) : Except Transcript (Unit × Transcript))
        = .ok (u, last) := h
    rw [Except.ok.injEq, Prod.mk.injEq] at hset
    obtain ⟨rfl, rfl⟩ := hset
    exact result_checkWork_of (runTables_checkCircuitWork_canon hctx hc hprefix)

/-- **The rounds replay.** -/
theorem bitReplays_rounds (attempts : ℕ) :
    ∀ proof : List BitRound, BitReplays (rounds attempts proof)
  | [] => BitReplays.pure _
  | _ :: rest => (bitReplays_absorbAll _).bind fun _ => (bitReplays_checkWork _).bind fun _ =>
      (bitReplays_challenge attempts).bind fun _ =>
        (bitReplays_rounds attempts rest).bind fun _ => BitReplays.pure _

/-- **The part before mix `j` replays.** -/
theorem bitReplays_mixPrefix (attempts : ℕ) (proof : BitSumcheckProof) (j : ℕ) :
    BitReplays (mixPrefix attempts proof j) :=
  (bitReplays_absorbAll _).bind fun _ => bitReplays_challenges attempts j

/-- **The part before the challenge of round `i` replays.** -/
theorem bitReplays_roundPrefix (attempts : ℕ) (proof : BitSumcheckProof) (i : ℕ) :
    BitReplays (roundPrefix attempts proof i) := by
  refine (bitReplays_absorbAll _).bind fun _ => (bitReplays_challenges attempts 25).bind fun _ =>
    (bitReplays_rounds attempts _).bind fun _ => BitReplays.bind ?_ fun _ => BitReplays.pure _
  cases proof.rounds[i]? with
  | none => exact BitReplays.refuse
  | some round => exact (bitReplays_absorbAll _).bind fun _ => bitReplays_checkWork _

/-- **The exchange of the bit sumcheck replays.** -/
theorem bitReplays_exchange (attempts columnBits logBits : ℕ) (proof : BitSumcheckProof) :
    BitReplays (exchange attempts columnBits logBits proof) := by
  unfold exchange
  split
  · exact BitReplays.refuse
  · refine (bitReplays_absorbAll _).bind fun _ => (bitReplays_challenges attempts 25).bind
      fun mixes => ?_
    split
    · exact BitReplays.refuse
    · exact (bitReplays_rounds attempts _).bind fun _ => BitReplays.pure _

end PQZcash.Hinoki.Composition

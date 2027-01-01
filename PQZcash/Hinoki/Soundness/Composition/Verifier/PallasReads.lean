module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasPrefixReplay

@[expose] public section

/-!
# What the masked Pallas exchange reads is what its transcript absorbs

A replay rebuilds the Pallas stream from the history: the bytes that a run read off the stream
are the messages that it absorbed, in order (`ReadsAbsorbed`). A read absorbs its 32 bytes, a
proof of work its 8 bytes of nonce, and a sample or a form reads nothing.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Affine Exchange)

/-- The bytes of the absorbed entries, in order. -/
def absorbedBytes (entries : List Transcript.Entry) : List UInt8 :=
  entries.flatMap fun e => match e with
    | .absorbed message => message
    | .sampled _ => []

/-- The absorbed bytes of two lists of entries one after the other. -/
theorem absorbedBytes_append (l l' : List Transcript.Entry) :
    absorbedBytes (l ++ l') = absorbedBytes l ++ absorbedBytes l' := by
  simp [absorbedBytes]

/-- **What a step reads is what it absorbs**: an accepted run added entries to the history, and
the stream before it is the absorbed bytes of those entries followed by the stream after it. -/
def ReadsAbsorbed {α : Type} (step : Pallas.Step α) : Prop :=
  ∀ (O : blake3.Tables) (s : Exchange) (a : α) (last : Exchange), step.result O s = .ok (a, last) →
    ∃ entries, last.transcript.history = s.transcript.history ++ entries
      ∧ s.bytes = absorbedBytes entries ++ last.bytes

namespace ReadsAbsorbed

variable {α β γ : Type}

/-- A step that only returns reads nothing. -/
theorem pure (a : α) : ReadsAbsorbed (Pure.pure a : Pallas.Step α) := by
  intro O s b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by simp, by simp [absorbedBytes]⟩

/-- A refusal reads nothing. -/
theorem refuse : ReadsAbsorbed (Step.refuse : Pallas.Step α) := by
  intro O s a last h
  rw [Step.result_refuse] at h
  exact absurd h (by simp)

/-- Two steps in sequence. -/
theorem bind {step : Pallas.Step α} {k : α → Pallas.Step β} (hstep : ReadsAbsorbed step)
    (hk : ∀ a, ReadsAbsorbed (k a)) : ReadsAbsorbed (step >>= k) := by
  intro O s b last h
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  obtain ⟨entries, hh, hb⟩ := hstep O s a mid hrun
  obtain ⟨entries', hh', hb'⟩ := hk a O mid b last hrest
  exact ⟨entries ++ entries', by rw [hh', hh, List.append_assoc],
    by rw [hb, hb', absorbedBytes_append, List.append_assoc]⟩

/-- A loop. -/
theorem forIn (l : List γ) {f : γ → β → Pallas.Step (ForInStep β)}
    (hf : ∀ c b, ReadsAbsorbed (f c b)) (init : β) : ReadsAbsorbed (ForIn.forIn l init f) := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact pure init
  | cons c l ih =>
    rw [List.forIn_cons]
    refine bind (hf c init) fun r => ?_
    cases r with
    | done b => exact pure b
    | yield b => exact ih b

/-- A step that reads the state first, and moves it without changing its transcript or its
stream. -/
theorem of_state {step : Pallas.Step α} (prog : Exchange → Pallas.Step α)
    (move : Exchange → Exchange)
    (hstep : ∀ (O : blake3.Tables) (s : Exchange), step.result O s = (prog s).result O (move s))
    (htranscript : ∀ s, (move s).transcript = s.transcript) (hbytes : ∀ s, (move s).bytes = s.bytes)
    (hprog : ∀ s, ReadsAbsorbed (prog s)) : ReadsAbsorbed step := by
  intro O s a last h
  rw [hstep] at h
  obtain ⟨entries, hh, hb⟩ := hprog s O (move s) a last h
  exact ⟨entries, by rw [hh, htranscript], by rw [← hb, hbytes]⟩

/-- A step that reads the state and goes on. -/
theorem get_bind {k : Exchange → Pallas.Step α} (hk : ∀ s, ReadsAbsorbed (k s)) :
    ReadsAbsorbed (get >>= k) :=
  of_state k id (fun O s => by rw [Step.result_bind, Step.result_get]; rfl) (fun _ => rfl)
    (fun _ => rfl) hk

end ReadsAbsorbed

/-! ## The primitive steps -/

/-- **A read absorbs what it read.** -/
theorem readsAbsorbed_read : ReadsAbsorbed Pallas.read := by
  intro O e v last h
  have h' := h
  obtain ⟨message, rest, -, -, rfl⟩ := of_pallasRead h
  have hread : readBytes 32 e.bytes = some (message, rest) := by
    rw [result_pallasRead] at h'
    split at h'
    · rename_i m r hr
      split at h'
      · rw [Except.ok.injEq, Prod.mk.injEq] at h'
        have hb := congrArg Exchange.bytes h'.2
        have ht := congrArg Exchange.transcript h'.2
        simp only at hb ht
        have hm : m = message := by
          have := congrArg Transcript.history ht
          simpa [Transcript.absorb] using this
        rw [hr, hm, hb]
      · exact absurd h' (by simp)
    · exact absurd h' (by simp)
  refine ⟨[.absorbed message], rfl, ?_⟩
  simp only [absorbedBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact (eq_append_of_readBytes hread).1

/-- A challenge reads nothing. -/
theorem readsAbsorbed_challenge : ReadsAbsorbed Pallas.challenge := by
  intro O e x last h
  rw [result_pallasChallenge, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[.sampled ((e.transcript.sample 64).runTables O).1.toList], rfl, by simp [absorbedBytes]⟩

/-- Adding a form reads nothing. -/
theorem readsAbsorbed_constrain (value : Affine) : ReadsAbsorbed (Pallas.constrain value) := by
  intro O e u last h
  have hresult : (Pallas.constrain value).result O e
      = .ok ((), { e with checks := e.checks.push value }) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by simp, by simp [absorbedBytes]⟩

/-- **A challenge behind a proof of work absorbs the nonce that it read.** -/
theorem readsAbsorbed_grind : ReadsAbsorbed Pallas.grind := by
  intro O e x last h
  obtain ⟨nonce, rest, t, hread, ht, hc⟩ := of_pallasGrind_run h
  obtain ⟨hbytes, hlen⟩ := eq_append_of_readBytes hread
  obtain ⟨htt, -, -⟩ := Transcript.of_checkCircuitWork ht
  rw [result_pallasChallenge, Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  refine ⟨[.sampled ((e.transcript.sample 32).runTables O).1.toList,
    .absorbed (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat),
    .sampled ((t.sample 64).runTables O).1.toList], ?_, ?_⟩
  · have hs : ∀ (u : Transcript) (n : ℕ) (hn : n ≤ 64),
        ((u.sample n hn).runTables O).2.history
          = u.history ++ [.sampled ((u.sample n hn).runTables O).1.toList] := fun _ _ _ => rfl
    show (((t.sample 64).runTables O).2).history = _
    rw [hs, htt, Transcript.absorb, hs]
    simp
  · simp only [absorbedBytes, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      List.append_nil, Transcript.encodeU64_ofNat_ofListLE hlen]
    exact hbytes


/-- A masked message absorbs what it read. -/
theorem readsAbsorbed_maskAt (index : ℕ) : ReadsAbsorbed (Pallas.maskAt index) :=
  readsAbsorbed_read.bind fun _ => ReadsAbsorbed.pure _

/-- The two operands of a product. -/
theorem readsAbsorbed_maskedProduct (left right : Affine) (start : ℕ) :
    ReadsAbsorbed (Pallas.maskedProduct left right start) :=
  readsAbsorbed_read.bind fun _ => readsAbsorbed_read.bind fun _ =>
    (readsAbsorbed_constrain _).bind fun _ => (readsAbsorbed_constrain _).bind fun _ =>
      ReadsAbsorbed.pure _

/-- A message of the gate sumcheck. -/
theorem readsAbsorbed_message : ReadsAbsorbed Pallas.message := by
  refine ReadsAbsorbed.of_state
    (fun e => if e.messages = e.layout.messages then Step.refuse else Pallas.maskAt e.messages)
    (fun e => if e.messages = e.layout.messages then e else { e with messages := e.messages + 1 })
    ?_ ?_ ?_ ?_
  · intro O e
    unfold Pallas.message
    rw [Step.result_bind, Step.result_get]
    dsimp only
    split
    · rw [Step.result_bind, Step.result_refuse, Step.result_refuse]
    · rw [Step.result_bind, Pallas.result_set]
  · intro e
    split <;> rfl
  · intro e
    split <;> rfl
  · intro e
    split
    · exact ReadsAbsorbed.refuse
    · exact readsAbsorbed_maskAt _

/-- A step of the masked Pallas exchange that is known to absorb what it reads. -/
syntax "pallas_reads_step" : tactic

macro_rules | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact ReadsAbsorbed.pure _)
macro_rules | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact ReadsAbsorbed.refuse)
macro_rules | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_read)
macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_challenge)
macro_rules | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_grind)
macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_message)
macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_maskAt _)
macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_constrain _)
macro_rules
  | `(tactic| pallas_reads_step) =>
    `(tactic| with_reducible exact readsAbsorbed_maskedProduct _ _ _)

/-- Take a step of the masked Pallas exchange apart into steps that absorb what they read. -/
macro "pallas_reads" : tactic => `(tactic|
  repeat (first
    | pallas_reads_step
    | with_reducible (refine ReadsAbsorbed.forIn _ (fun _ _ => ?_) _)
    | with_reducible (refine ReadsAbsorbed.get_bind (fun _ => ?_))
    | with_reducible (refine ReadsAbsorbed.bind ?_ (fun _ => ?_))
    | split
    | (dsimp only)))

/-- A sacrifice. -/
theorem readsAbsorbed_sacrifice (start : ℕ) : ReadsAbsorbed (Pallas.sacrifice start) := by
  unfold Pallas.sacrifice
  pallas_reads

macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_sacrifice _)

/-- A product with the next triple. -/
theorem readsAbsorbed_mul (left right : Affine) : ReadsAbsorbed (Pallas.mul left right) := by
  refine ReadsAbsorbed.of_state
    (fun e => if e.products = e.layout.products then Step.refuse
      else Pallas.maskedProduct left right (e.layout.productStart e.products) >>= fun product =>
        if (!e.layout.batched) = true then
          Pallas.sacrifice (e.layout.productStart e.products) >>= fun _ => Pure.pure product
        else Pure.pure product)
    (fun e => if e.products = e.layout.products then e
      else { e with products := e.products + 1 }) ?_ ?_ ?_ ?_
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
  · intro e
    split <;> rfl
  · intro e
    pallas_reads

macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_mul _ _)

/-- The rounds of the gate sumcheck. -/
theorem readsAbsorbed_gateRounds (r : Relation) (claim : Affine) :
    ReadsAbsorbed (Pallas.gateRounds r claim) := by
  unfold Pallas.gateRounds
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  pallas_reads

/-- The check of the products in one batch. -/
theorem readsAbsorbed_checkBatchedProducts : ReadsAbsorbed Pallas.checkBatchedProducts := by
  unfold Pallas.checkBatchedProducts
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  pallas_reads

/-- The last challenge and its claim. -/
theorem readsAbsorbed_batchChecks (value : Affine) (words : ℕ) :
    ReadsAbsorbed (Pallas.batchChecks value words) := by
  unfold Pallas.batchChecks
  pallas_reads

macro_rules
  | `(tactic| pallas_reads_step) =>
    `(tactic| with_reducible exact readsAbsorbed_checkBatchedProducts)
macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_batchChecks _ _)
macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_gateRounds _ _)

/-- The end of the exchange. -/
theorem readsAbsorbed_finish (value : Affine) : ReadsAbsorbed (Pallas.finish value) := by
  unfold Pallas.finish
  pallas_reads

/-- The end of the exchange before its last challenge. -/
theorem readsAbsorbed_finishPrefix : ReadsAbsorbed finishPrefix := by
  unfold finishPrefix
  pallas_reads

macro_rules
  | `(tactic| pallas_reads_step) => `(tactic| with_reducible exact readsAbsorbed_finish _)

/-- The masked reduction. -/
theorem readsAbsorbed_reduce (r : Relation) (batch : Pallas.Batch) :
    ReadsAbsorbed (Pallas.reduce r batch) := by
  unfold Pallas.reduce
  pallas_reads

/-! ## The parts before the challenges -/

/-- The exchange before the challenge of a round of the gate sumcheck. -/
theorem readsAbsorbed_gatePrefix (r : Relation) (i : ℕ) (batch : Pallas.Batch) :
    ReadsAbsorbed (gatePrefix r i batch) := by
  unfold gatePrefix gateRoundPrefix gateRoundsBefore gateRound gateMessages
  pallas_reads

/-- The exchange before the challenge of the projection. -/
theorem readsAbsorbed_projectionPrefix (r : Relation) (batch : Pallas.Batch) :
    ReadsAbsorbed (projectionPrefix r batch) := by
  unfold projectionPrefix
  pallas_reads

/-- The exchange before its last challenge. -/
theorem readsAbsorbed_formsPrefix (r : Relation) (batch : Pallas.Batch) :
    ReadsAbsorbed (formsPrefix r batch) :=
  (readsAbsorbed_projectionPrefix r batch).bind fun _ =>
    readsAbsorbed_grind.bind fun _ =>
      readsAbsorbed_finishPrefix.bind fun _ => ReadsAbsorbed.pure _

/-- The exchange before a part of the check of the products in one batch, if the part absorbs
what it reads. -/
theorem readsAbsorbed_batchPrefix {α : Type} (r : Relation) {part : Pallas.Step α}
    (hpart : ReadsAbsorbed part) (batch : Pallas.Batch) :
    ReadsAbsorbed (batchPrefix r part batch) :=
  readsAbsorbed_message.bind fun _ => (readsAbsorbed_gateRounds r _).bind fun _ =>
    readsAbsorbed_grind.bind fun _ => hpart

/-- The first coordinates of the mix of the batch. -/
theorem readsAbsorbed_batchMix (n : ℕ) : ReadsAbsorbed (batchMix n) := by
  unfold batchMix
  pallas_reads

/-- The exchange of the check before the challenge of a round. -/
theorem readsAbsorbed_batchRoundPart (layout : PallasLayout) (i : ℕ) :
    ReadsAbsorbed (batchRoundPart layout i) := by
  unfold batchRoundPart batchRoundPrefix batchRoundsBefore batchRound
  refine (readsAbsorbed_batchMix _).bind fun _ => ?_
  pallas_reads

end PQZcash.Hinoki.Composition

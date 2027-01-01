module

public import PQZcash.Hinoki.Soundness.Composition.Challenges
public import PQZcash.Hinoki.Soundness.Composition.Recorded
public import PQZcash.Hinoki.Soundness.Pallas

@[expose] public section

/-!
# What the circuit transcript records of the masked Pallas exchange

The third stage's exchange (`Pallas.reduce`) keeps its stream in its state. This file shows
that the transcript records it (`PQZcash/Hinoki/Soundness/Composition/Recorded.lean`): two
accepted runs from states that agree, whose histories at the end are comparable, read and
sampled the same.

* `pallasFrame` is the frame: two states agree when they have the same transcript, layout,
  counts and forms, whatever is left of their streams.
* `recorded_pallasRead`, `recorded_pallasChallenge` and `recorded_pallasGrind`: a read absorbs
  the 32 bytes that it read, a challenge is the sample that the history gets, and a challenge
  behind a proof of work is the third of three entries, after the sample of the work and the
  nonce. Each is a fixed number of entries, of which the result is a function
  (`of_pallasRead`, `of_pallasGrind`).
* `recorded_pallasConstrain`: adding a form changes nothing of the transcript, and the forms
  of states that agree stay the same.
* The steps that are built from those by `>>=`, loops and reads of the state:
  `recorded_pallasMaskAt`, `recorded_pallasMaskedProduct`, `recorded_pallasMessage`,
  `recorded_pallasSacrifice`, `recorded_pallasMul`, `recorded_pallasGateRounds`,
  `recorded_pallasCheckBatchedProducts`, `recorded_pallasBatchChecks`,
  `recorded_pallasFinish`, and `recorded_pallasReduce` for the whole exchange. The tactic
  `pallas_recorded` takes a step apart into steps that are known to be recorded
  (`pallas_step`).

* `valid_pallasReduce`: the exchange keeps the transcript valid. Its steps absorb 32 bytes or
  the 8 of a nonce, and sample 32 or 64 (`valid_pallasRead`, `valid_pallasChallenge`,
  `valid_pallasGrind`), and the tactic `pallas_valid` takes a step apart as `pallas_recorded`
  does.

* `finishPrefix` is the end of the exchange before its last challenge. The transcript records
  it (`recorded_pallasFinishPrefix`).

## What is proved, and what is not

Proved: every step of the exchange is recorded, and so is `Pallas.reduce`, for any batch. Not
here: the same of the stage for a key, `Key.pallasReduction`, which samples the point of the
batch before the exchange and starts from the transcript of the verifier's start.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Exchange)

/-- **The frame of the masked Pallas exchange**: the state has the circuit transcript, and two
states agree when they are the same but for the bytes of the stream that are not read yet. -/
def pallasFrame : Frame Exchange where
  transcript e := e.transcript
  Agree e e' := e.transcript = e'.transcript ∧ e.layout = e'.layout ∧ e.messages = e'.messages
    ∧ e.products = e'.products ∧ e.checks = e'.checks
  transcript_eq h := h.1

/-- **What an accepted read leaves**: the 32 bytes of the stream that are the encoding of the
element are absorbed. -/
theorem of_pallasRead {O : blake3.Tables} {e last : Exchange} {v : Fp}
    (h : Pallas.read.result O e = .ok (v, last)) :
    ∃ message rest, message.length = 32
      ∧ (ByteCodec.ofBytesList? message : Option Fp) = some v
      ∧ last = { e with bytes := rest, transcript := e.transcript.absorb message } := by
  unfold Pallas.read at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i message rest hread
    split at h
    · rename_i value hvalue
      obtain ⟨_, state, hset, hpure⟩ := Step.of_result_bind h
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      exact ⟨message, rest, (eq_append_of_readBytes hread).2, by rw [hvalue, hpure.1],
        by rw [← hpure.2, ← hset.2]⟩
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A read is recorded**: the transcript absorbs the bytes that it read. -/
theorem recorded_pallasRead : pallasFrame.Recorded Pallas.read := by
  refine Frame.Recorded.of_appended 1
    (fun entries => match entries with
      | [.absorbed message] => ((ByteCodec.ofBytesList? message : Option Fp)).getD 0
      | _ => 0) ?_ ?_
  · intro O e v last h
    obtain ⟨message, rest, -, hvalue, rfl⟩ := of_pallasRead h
    exact ⟨[.absorbed message], rfl, rfl, rfl, by simp [hvalue]⟩
  · intro O O' e e' v v' last last' hagree h h' htranscript
    obtain ⟨message, rest, -, -, rfl⟩ := of_pallasRead h
    obtain ⟨message', rest', -, -, rfl⟩ := of_pallasRead h'
    exact ⟨htranscript, hagree.2⟩

/-- A masked message is recorded. -/
theorem recorded_pallasMaskAt (index : ℕ) : pallasFrame.Recorded (Pallas.maskAt index) :=
  recorded_pallasRead.bind fun _ => Frame.Recorded.pure _

/-- **A message of the gate sumcheck is recorded.** It reads the count of the messages from
the state, which states that agree share. -/
theorem recorded_pallasMessage : pallasFrame.Recorded Pallas.message := by
  refine Frame.Recorded.of_state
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
    change (ite _ _ _ : Exchange).transcript = _
    split <;> rfl
  · rintro e e' ⟨ht, hl, hm, hp, hc⟩
    have hcond : (e.messages = e.layout.messages) ↔ (e'.messages = e'.layout.messages) := by
      rw [hm, hl]
    refine ⟨?_, by simp only [hm, hl]⟩
    by_cases hfull : e.messages = e.layout.messages
    · simp only [hfull, hcond.mp hfull, ↓reduceIte]
      exact ⟨ht, hl, hm, hp, hc⟩
    · simp only [hfull, mt hcond.mpr hfull, ↓reduceIte]
      exact ⟨ht, hl, congrArg (· + 1) hm, hp, hc⟩
  · intro e
    split
    · exact Frame.Recorded.refuse
    · exact recorded_pallasMaskAt _

/-! ## A challenge, with and without a proof of work -/

/-- The challenge that sampled bytes give: the integer that they spell, in the field. -/
def challengeOfBytes (bytes : List UInt8) : Fp := ((ofListLE bytes : ℕ) : Fp)

/-- **A challenge is recorded**: it is the sample that the history gets. -/
theorem recorded_pallasChallenge : pallasFrame.Recorded Pallas.challenge := by
  refine Frame.Recorded.of_appended 1
    (fun entries => match entries with
      | [.sampled bytes] => challengeOfBytes bytes
      | _ => 0) ?_ ?_
  · intro O e x last h
    rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h
    refine ⟨[.sampled ((e.transcript.sample 64).runTables O).1.toList], rfl, ?_, ?_, ?_⟩
    · rw [← h.2]
      rfl
    · rw [← h.2]
      rfl
    · rw [← h.1]
      rfl
  · intro O O' e e' x x' last last' hagree h h' htranscript
    rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2] at htranscript ⊢
    rw [← h'.2] at htranscript ⊢
    exact ⟨htranscript, hagree.2⟩

/-- **What an accepted challenge behind a proof of work leaves**: the stream loses the 8 bytes
of the nonce, and the transcript gets the 32 bytes that the work sampled, the nonce, and the
64 bytes of the challenge. -/
theorem of_pallasGrind {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ (nonce : UInt64) (rest : List UInt8) (seed : Vector UInt8 32) (bytes : Vector UInt8 64),
      x = challengeOfBytes bytes.toList
        ∧ last = { e with
          bytes := rest
          transcript := ⟨e.transcript.context,
            e.transcript.history ++ [.sampled seed.toList]
              ++ [.absorbed (encodeU64 nonce.toNat)] ++ [.sampled bytes.toList]⟩ } := by
  unfold Pallas.grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest _
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    have hlift' : (Except.ok ((e.transcript.checkCircuitWork
        (UInt64.ofNat (ofListLE nonce))).runTables O, e)
        : Except Exchange (Option Transcript × Exchange)) = .ok (checked, state) := by
      rw [← hlift]
      exact (Pallas.result_lift (O := O) _ e).symm
    rw [Except.ok.injEq, Prod.mk.injEq] at hlift'
    obtain ⟨hchecked, rfl⟩ := hlift'
    cases checked with
    | some transcript =>
      obtain ⟨_, state, hset, hchallenge⟩ := Step.of_result_bind h
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      rw [← hset.2, result_challenge, Except.ok.injEq, Prod.mk.injEq] at hchallenge
      obtain ⟨ht, -, -⟩ := Transcript.of_checkCircuitWork hchecked
      refine ⟨UInt64.ofNat (ofListLE nonce), rest, ((e.transcript.sample 32).runTables O).1,
        ((transcript.sample 64).runTables O).1, ?_, ?_⟩
      · rw [← hchallenge.1]
        rfl
      · rw [← hchallenge.2, ht]
        rfl
    | none =>
      obtain ⟨sampled, state', -, hthrow⟩ := Step.of_result_bind h
      rw [Pallas.result_throw] at hthrow
      exact absurd hthrow (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A challenge behind a proof of work is recorded**: it is the third of the three entries
that the history gets. -/
theorem recorded_pallasGrind : pallasFrame.Recorded Pallas.grind := by
  refine Frame.Recorded.of_appended 3
    (fun entries => match entries with
      | [_, _, .sampled bytes] => challengeOfBytes bytes
      | _ => 0) ?_ ?_
  · intro O e x last h
    obtain ⟨nonce, rest, seed, bytes, rfl, rfl⟩ := of_pallasGrind h
    exact ⟨[.sampled seed.toList, .absorbed (encodeU64 nonce.toNat), .sampled bytes.toList],
      rfl, rfl, by simp [pallasFrame], rfl⟩
  · intro O O' e e' x x' last last' hagree h h' htranscript
    obtain ⟨nonce, rest, seed, bytes, -, rfl⟩ := of_pallasGrind h
    obtain ⟨nonce', rest', seed', bytes', -, rfl⟩ := of_pallasGrind h'
    exact ⟨htranscript, hagree.2⟩

/-! ## The forms -/

/-- **Adding a form is recorded**: it changes nothing of the transcript, and the forms of
states that agree stay the same. -/
theorem recorded_pallasConstrain (value : Pallas.Affine) :
    pallasFrame.Recorded (Pallas.constrain value) := by
  have hresult : ∀ (O : blake3.Tables) (e : Exchange), (Pallas.constrain value).result O e
      = .ok ((), { e with checks := e.checks.push value }) := fun _ _ => rfl
  refine Frame.Recorded.of_appended 0 (fun _ => ()) ?_ ?_
  · intro O e u last h
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨[], rfl, rfl, (List.append_nil _).symm, rfl⟩
  · intro O O' e e' u u' last last' hagree h h' _
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2, ← h'.2]
    obtain ⟨ht, hl, hm, hp, hc⟩ := hagree
    exact ⟨ht, hl, hm, hp, congrArg (·.push value) hc⟩

/-- **A product of two masked forms is recorded**: two reads, and two forms. -/
theorem recorded_pallasMaskedProduct (left right : Pallas.Affine) (start : ℕ) :
    pallasFrame.Recorded (Pallas.maskedProduct left right start) :=
  recorded_pallasRead.bind fun _ => recorded_pallasRead.bind fun _ =>
    (recorded_pallasConstrain _).bind fun _ => (recorded_pallasConstrain _).bind fun _ =>
      Frame.Recorded.pure _

/-! ## The steps that are built from those -/

/-- A step of the masked Pallas exchange that is known to be recorded. -/
syntax "pallas_step" : tactic

macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact Frame.Recorded.pure _)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact Frame.Recorded.refuse)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasRead)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasChallenge)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasGrind)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasMessage)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasMaskAt _)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasConstrain _)
macro_rules
  | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasMaskedProduct _ _ _)

/-- Take a step of the masked Pallas exchange apart into steps that are recorded: through
`>>=`, loops, and the cases of a condition. -/
macro "pallas_recorded" : tactic => `(tactic|
  repeat (first
    | pallas_step
    | with_reducible (refine Frame.Recorded.forIn _ (fun _ _ => ?_) _)
    | with_reducible (refine Frame.Recorded.bind ?_ (fun _ => ?_))
    | split
    | (dsimp only)))

/-- **A sacrifice is recorded.** -/
theorem recorded_pallasSacrifice (start : ℕ) : pallasFrame.Recorded (Pallas.sacrifice start) := by
  unfold Pallas.sacrifice
  pallas_recorded

macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasSacrifice _)

/-- **A product with the next triple is recorded.** It reads the count of the products and the
layout from the state, which states that agree share. -/
theorem recorded_pallasMul (left right : Pallas.Affine) :
    pallasFrame.Recorded (Pallas.mul left right) := by
  refine Frame.Recorded.of_state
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
    change (ite _ _ _ : Exchange).transcript = _
    split <;> rfl
  · rintro e e' ⟨ht, hl, hm, hp, hc⟩
    have hcond : (e.products = e.layout.products) ↔ (e'.products = e'.layout.products) := by
      rw [hp, hl]
    refine ⟨?_, by simp only [hp, hl]⟩
    by_cases hfull : e.products = e.layout.products
    · simp only [hfull, hcond.mp hfull, ↓reduceIte]
      exact ⟨ht, hl, hm, hp, hc⟩
    · simp only [hfull, mt hcond.mpr hfull, ↓reduceIte]
      exact ⟨ht, hl, hm, congrArg (· + 1) hp, hc⟩
  · intro e
    pallas_recorded

macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasMul _ _)

/-- **The rounds of the gate sumcheck are recorded.** -/
theorem recorded_pallasGateRounds (r : Relation) (claim : Pallas.Affine) :
    pallasFrame.Recorded (Pallas.gateRounds r claim) := by
  unfold Pallas.gateRounds
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  pallas_recorded

/-- **The check of the products in one batch is recorded.** It reads the layout from the
state. -/
theorem recorded_pallasCheckBatchedProducts :
    pallasFrame.Recorded Pallas.checkBatchedProducts := by
  unfold Pallas.checkBatchedProducts
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine Frame.Recorded.get_bind ?_ fun e => ?_
  · rintro e e' ⟨-, hl, -, -, -⟩
    simp only [hl]
  · pallas_recorded

/-- **The last challenge and its claim are recorded.** The claim reads the forms from the
state, which states that agree share. -/
theorem recorded_pallasBatchChecks (value : Pallas.Affine) (words : ℕ) :
    pallasFrame.Recorded (Pallas.batchChecks value words) := by
  unfold Pallas.batchChecks
  refine Frame.Recorded.bind recorded_pallasGrind fun eta => ?_
  refine Frame.Recorded.get_bind ?_ fun e => ?_
  · rintro e e' ⟨-, -, -, -, hc⟩
    simp only [hc]
  · pallas_recorded

macro_rules
  | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasCheckBatchedProducts)
macro_rules
  | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasBatchChecks _ _)

/-- **The end of the exchange is recorded.** -/
theorem recorded_pallasFinish (value : Pallas.Affine) :
    pallasFrame.Recorded (Pallas.finish value) := by
  unfold Pallas.finish
  refine Frame.Recorded.get_bind ?_ fun e => ?_
  · rintro e e' ⟨-, hl, hm, hp, -⟩
    simp only [hl, hm, hp]
  · pallas_recorded

macro_rules
  | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasGateRounds _ _)
macro_rules | `(tactic| pallas_step) => `(tactic| with_reducible exact recorded_pallasFinish _)

/-- **The masked reduction is recorded**: two accepted runs of `Pallas.reduce` on one batch,
from states that agree, whose histories at the end are comparable, leave the same claim and
the same batch, and states that agree. -/
theorem recorded_pallasReduce (r : Relation) (batch : Pallas.Batch) :
    pallasFrame.Recorded (Pallas.reduce r batch) := by
  unfold Pallas.reduce
  pallas_recorded

/-! ## The end of the exchange, cut before its last challenge -/

/-- **The end of the exchange before its last challenge**: `Pallas.finish` up to the batch of
the forms. Every message and every product has been read, and the triples are checked in one
batch if the layout has one. -/
def finishPrefix : Pallas.Step Unit :=
  get >>= fun e =>
    if e.messages ≠ e.layout.messages ∨ e.products ≠ e.layout.products then Step.refuse
    else if e.layout.batched then Pallas.checkBatchedProducts else Pure.pure ()

/-- The end of the exchange before its last challenge is recorded. -/
theorem recorded_pallasFinishPrefix : pallasFrame.Recorded finishPrefix := by
  unfold finishPrefix
  refine Frame.Recorded.get_bind ?_ fun e => ?_
  · rintro e e' ⟨-, hl, hm, hp, -⟩
    simp only [hl, hm, hp]
  · pallas_recorded

/-! ## The exchange keeps the transcript valid -/

/-- A read keeps the transcript valid: it absorbs 32 bytes. -/
theorem valid_pallasRead : pallasFrame.KeepsValid Pallas.read := by
  refine Frame.KeepsValid.of_appended fun O e v last h => ?_
  obtain ⟨message, rest, hlength, -, rfl⟩ := of_pallasRead h
  refine ⟨[.absorbed message], rfl, fun entry hentry => ?_⟩
  rw [List.mem_singleton.mp hentry]
  change message.length < 2 ^ 64
  rw [hlength]
  norm_num

/-- A challenge keeps the transcript valid: it samples 64 bytes. -/
theorem valid_pallasChallenge : pallasFrame.KeepsValid Pallas.challenge := by
  refine Frame.KeepsValid.of_appended fun O e x last h => ?_
  rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨[.sampled ((e.transcript.sample 64).runTables O).1.toList], by rw [← h.2]; rfl,
    fun entry hentry => ?_⟩
  rw [List.mem_singleton.mp hentry]
  change (Vector.toList _).length < 2 ^ 64
  rw [Vector.length_toList]
  norm_num

/-- A challenge behind a proof of work keeps the transcript valid. -/
theorem valid_pallasGrind : pallasFrame.KeepsValid Pallas.grind := by
  refine Frame.KeepsValid.of_appended fun O e x last h => ?_
  obtain ⟨nonce, rest, seed, bytes, -, rfl⟩ := of_pallasGrind h
  refine ⟨[.sampled seed.toList, .absorbed (encodeU64 nonce.toNat), .sampled bytes.toList],
    by simp [pallasFrame], fun entry hentry => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl
  · change (Vector.toList _).length < 2 ^ 64
    rw [Vector.length_toList]
    norm_num
  · change (encodeU64 _).length < 2 ^ 64
    rw [length_encodeU64]
    norm_num
  · change (Vector.toList _).length < 2 ^ 64
    rw [Vector.length_toList]
    norm_num

/-- Adding a form keeps the transcript. -/
theorem valid_pallasConstrain (value : Pallas.Affine) :
    pallasFrame.KeepsValid (Pallas.constrain value) := by
  refine Frame.KeepsValid.of_appended fun O e u last h => ?_
  have hresult : (Pallas.constrain value).result O e
      = .ok ((), { e with checks := e.checks.push value }) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact ⟨[], (List.append_nil _).symm, fun entry hentry => absurd hentry (by simp)⟩

/-- A step of the masked Pallas exchange that is known to keep the transcript valid. -/
syntax "pallas_valid_step" : tactic

macro_rules
  | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact Frame.KeepsValid.pure _)
macro_rules
  | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact Frame.KeepsValid.refuse)
macro_rules | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact valid_pallasRead)
macro_rules
  | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact valid_pallasChallenge)
macro_rules | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact valid_pallasGrind)
macro_rules
  | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact valid_pallasConstrain _)

/-- Take a step of the masked Pallas exchange apart into steps that keep the transcript
valid: through `>>=`, loops, reads of the state, and the cases of a condition. -/
macro "pallas_valid" : tactic => `(tactic|
  repeat (first
    | pallas_valid_step
    | with_reducible (refine Frame.KeepsValid.forIn _ (fun _ _ => ?_) _)
    | with_reducible (refine Frame.KeepsValid.get_bind (fun _ => ?_))
    | with_reducible (refine Frame.KeepsValid.bind ?_ (fun _ => ?_))
    | split
    | (dsimp only)))

/-- A message of the gate sumcheck keeps the transcript valid. -/
theorem valid_pallasMessage : pallasFrame.KeepsValid Pallas.message := by
  refine Frame.KeepsValid.of_state
    (fun e => if e.messages = e.layout.messages then Step.refuse else Pallas.maskAt e.messages)
    (fun e => if e.messages = e.layout.messages then e else { e with messages := e.messages + 1 })
    ?_ ?_ ?_
  · intro O e
    unfold Pallas.message
    rw [Step.result_bind, Step.result_get]
    dsimp only
    split
    · rw [Step.result_bind, Step.result_refuse, Step.result_refuse]
    · rw [Step.result_bind, Pallas.result_set]
  · intro e
    change (ite _ _ _ : Exchange).transcript = _
    split <;> rfl
  · intro e
    unfold Pallas.maskAt
    pallas_valid

macro_rules | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact valid_pallasMessage)

/-- A product with the next triple keeps the transcript valid. -/
theorem valid_pallasMul (left right : Pallas.Affine) :
    pallasFrame.KeepsValid (Pallas.mul left right) := by
  refine Frame.KeepsValid.of_state
    (fun e => if e.products = e.layout.products then Step.refuse
      else Pallas.maskedProduct left right (e.layout.productStart e.products) >>= fun product =>
        if (!e.layout.batched) = true then
          Pallas.sacrifice (e.layout.productStart e.products) >>= fun _ => Pure.pure product
        else Pure.pure product)
    (fun e => if e.products = e.layout.products then e
      else { e with products := e.products + 1 }) ?_ ?_ ?_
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
    change (ite _ _ _ : Exchange).transcript = _
    split <;> rfl
  · intro e
    unfold Pallas.maskedProduct Pallas.sacrifice
    pallas_valid

macro_rules | `(tactic| pallas_valid_step) => `(tactic| with_reducible exact valid_pallasMul _ _)

/-- **The masked reduction keeps the transcript valid.** -/
theorem valid_pallasReduce (r : Relation) (batch : Pallas.Batch) :
    pallasFrame.KeepsValid (Pallas.reduce r batch) := by
  unfold Pallas.reduce Pallas.gateRounds Pallas.finish Pallas.batchChecks
    Pallas.checkBatchedProducts Pallas.maskedProduct Pallas.sacrifice Pallas.maskAt
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  pallas_valid

end PQZcash.Hinoki.Composition

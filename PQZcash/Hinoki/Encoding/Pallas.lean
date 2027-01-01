module

public import PQZcash.Fields.Bytes
public import PQZcash.Hinoki.Encoding
public import PQZcash.Hinoki.Soundness.Pallas.Reduce
public import PQZcash.Hinoki.Transcript.Decode

@[expose] public section

/-!
# The Pallas stream is what the circuit transcript absorbed

The third stage's exchange (`Pallas.reduce`) reads the proof's Pallas stream with two readers.
`Pallas.read` takes 32 bytes that are the canonical encoding of a field element and absorbs
them; `Pallas.grind` takes the 8 bytes of a nonce and absorbs the nonce as 8 bytes. Every other
step only samples, or changes what is not the stream or the transcript.

* `pallasStream`: the bytes that the transcript absorbed, followed by the bytes not read yet.
* `keeps_pallasRead`, `keeps_pallasGrind`, `keeps_pallasChallenge`, `keeps_pallasConstrain`:
  each primitive step keeps it. `bytes_of_pallasRead`: a read consumed the canonical encoding of
  the element that it returned, so two streams that a read takes to the same element start with
  the same 32 bytes.
* `keeps_pallasReduce`: the whole exchange keeps it, through `>>=`, loops and the cases of a
  condition (the tactic `pallas_keeps`).
* `pallas_of_pallasReduction`: for a key, the Pallas stream of a proof that the stage accepts is
  the concatenation of the messages that the transcript absorbed in the stage, and
  `pallas_eq_of_pallasReduction`: **two runs of the stage that accept from the same transcript
  and leave the same transcript were on the same Pallas stream.**

## What is proved, and what is not

Proved: the Pallas stream of a proof that the stage accepts is the concatenation of the messages
that the circuit transcript absorbed in the stage, and so it is fixed by them. The verifier
accepts one encoding of each element and nonce: a read refuses bytes that are not a canonical
encoding, and the stage refuses a stream that it did not use up.
-/

namespace PQZcash.Hinoki.Encoding

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Exchange)

/-- **What the Pallas exchange keeps**: the bytes that its transcript absorbed, followed by the
bytes of its stream not read yet. -/
def pallasStream (e : Exchange) : List UInt8 := absorbed e.transcript.history ++ e.bytes

/-- **What an accepted read consumed**: the stream starts with 32 bytes that decode to the
element, and the transcript absorbed those bytes. -/
theorem of_pallasRead {O : blake3.Tables} {e last : Exchange} {v : Fp}
    (h : Pallas.read.result O e = .ok (v, last)) :
    ∃ message rest, e.bytes = message ++ rest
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
      exact ⟨message, rest, (eq_append_of_readBytes hread).1, by rw [hvalue, hpure.1],
        by rw [← hpure.2, ← hset.2]⟩
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A read consumed the encoding of what it returned.** An accepted read leaves the stream
without the canonical 32 bytes of the element that it returned. So two streams that a read takes
to the same element, leaving the same rest, are the same. -/
theorem bytes_of_pallasRead {O : blake3.Tables} {e last : Exchange} {v : Fp}
    (h : Pallas.read.result O e = .ok (v, last)) :
    e.bytes = (ByteCodec.toBytes v).toList ++ last.bytes := by
  obtain ⟨message, rest, hbytes, hvalue, rfl⟩ := of_pallasRead h
  rw [hbytes, Bytes.canonical_zmod _ message v hvalue]

/-- **A read keeps the stream**: the transcript absorbs the bytes that it read. -/
theorem keeps_pallasRead : Keeps pallasStream Pallas.read := by
  intro O e v last h
  obtain ⟨message, rest, hbytes, -, rfl⟩ := of_pallasRead h
  simp only [pallasStream, Transcript.history_absorb, absorbed_append, absorbed_absorbed, hbytes,
    List.append_assoc]

/-- **A challenge keeps the stream**: it adds a sample to the history and reads nothing. -/
theorem keeps_pallasChallenge : Keeps pallasStream Pallas.challenge := by
  intro O e x last h
  have hresult : Pallas.challenge.result O e
      = .ok (Pallas.challengeOf ((e.transcript.sample 64).runTables O).1,
        { e with transcript := ((e.transcript.sample 64).runTables O).2 }) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  change absorbed (e.transcript.history ++ [.sampled _]) ++ e.bytes = _
  rw [absorbed_append, absorbed_sampled, List.append_nil]
  rfl

/-- **What an accepted challenge behind a proof of work consumed**: the 8 bytes of the nonce,
which the transcript absorbed between the sample of the work and the sample of the
challenge. -/
theorem of_pallasGrind {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ (nonce rest : List UInt8) (seed bytes : List UInt8), e.bytes = nonce ++ rest
      ∧ nonce.length = 8
      ∧ last.bytes = rest
      ∧ last.transcript.history = e.transcript.history ++ [.sampled seed]
          ++ [.absorbed (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)] ++ [.sampled bytes] := by
  unfold Pallas.grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    rw [Pallas.result_lift, Except.ok.injEq, Prod.mk.injEq] at hlift
    obtain ⟨hchecked, rfl⟩ := hlift
    cases checked with
    | some transcript =>
      obtain ⟨_, state, hset, hchallenge⟩ := Step.of_result_bind h
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      have hresult : Pallas.challenge.result O state
          = .ok (Pallas.challengeOf ((state.transcript.sample 64).runTables O).1,
            { state with transcript := ((state.transcript.sample 64).runTables O).2 }) := rfl
      rw [hresult, Except.ok.injEq, Prod.mk.injEq] at hchallenge
      obtain ⟨ht, -, -⟩ := Transcript.of_checkCircuitWork hchecked
      refine ⟨nonce, rest, ((e.transcript.sample 32).runTables O).1.toList,
        ((transcript.sample 64).runTables O).1.toList, (eq_append_of_readBytes hread).1,
        (eq_append_of_readBytes hread).2, ?_, ?_⟩
      · rw [← hchallenge.2, ← hset.2]
      · rw [← hchallenge.2, ← hset.2, ht]
        rfl
    | none =>
      obtain ⟨sampled, state', -, hthrow⟩ := Step.of_result_bind h
      rw [Pallas.result_throw] at hthrow
      exact absurd hthrow (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A challenge behind a proof of work keeps the stream**: the transcript absorbs the 8 bytes
of the nonce that it read, as they were. -/
theorem keeps_pallasGrind : Keeps pallasStream Pallas.grind := by
  intro O e x last h
  obtain ⟨nonce, rest, seed, bytes, hbytes, hlength, hrest, hhistory⟩ := of_pallasGrind h
  simp only [pallasStream, hhistory, absorbed_append, absorbed_sampled, absorbed_absorbed,
    Transcript.encodeU64_ofNat_ofListLE hlength, hrest, hbytes, List.append_nil, List.nil_append,
    List.append_assoc]

/-- Adding a form keeps the stream. -/
theorem keeps_pallasConstrain (value : Pallas.Affine) :
    Keeps pallasStream (Pallas.constrain value) := by
  intro O e u last h
  have hresult : (Pallas.constrain value).result O e
      = .ok ((), { e with checks := e.checks.push value }) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  rfl

/-- A step of the masked Pallas exchange that is known to keep the stream. -/
syntax "pallas_keeps_step" : tactic

macro_rules | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact Keeps.pure _)
macro_rules | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact Keeps.refuse)
macro_rules | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact keeps_pallasRead)
macro_rules
  | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact keeps_pallasChallenge)
macro_rules | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact keeps_pallasGrind)
macro_rules
  | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact keeps_pallasConstrain _)

/-- Take a step of the masked Pallas exchange apart into steps that keep the stream: through
`>>=`, loops, reads of the state, and the cases of a condition. -/
macro "pallas_keeps" : tactic => `(tactic|
  repeat (first
    | pallas_keeps_step
    | with_reducible (refine Keeps.forIn _ (fun _ _ => ?_) _)
    | with_reducible (refine Keeps.get_bind (fun _ => ?_))
    | with_reducible (refine Keeps.bind ?_ (fun _ => ?_))
    | split
    | (dsimp only)))

/-- A message of the gate sumcheck keeps the stream: it counts the message, and reads. -/
theorem keeps_pallasMessage : Keeps pallasStream Pallas.message := by
  refine Keeps.of_state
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
    split <;> rfl
  · intro e
    unfold Pallas.maskAt
    pallas_keeps

macro_rules | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact keeps_pallasMessage)

/-- A product with the next triple keeps the stream: it counts the product, and reads. -/
theorem keeps_pallasMul (left right : Pallas.Affine) :
    Keeps pallasStream (Pallas.mul left right) := by
  refine Keeps.of_state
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
    split <;> rfl
  · intro e
    unfold Pallas.maskedProduct Pallas.sacrifice
    pallas_keeps

macro_rules | `(tactic| pallas_keeps_step) => `(tactic| with_reducible exact keeps_pallasMul _ _)

/-- **The masked reduction keeps the stream**: what an accepted run of `Pallas.reduce` consumed
is what its transcript absorbed, in order. -/
theorem keeps_pallasReduce (r : Relation) (batch : Pallas.Batch) :
    Keeps pallasStream (Pallas.reduce r batch) := by
  unfold Pallas.reduce Pallas.gateRounds Pallas.finish Pallas.batchChecks
    Pallas.checkBatchedProducts Pallas.maskedProduct Pallas.sacrifice Pallas.maskAt
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  pallas_keeps

/-- **The Pallas stream of an accepted stage is what the stage absorbed.** If the masked Pallas
reduction of a key accepts a proof from a transcript, the proof's Pallas stream is the
concatenation of the messages that the circuit transcript absorbed in the exchange, after the
tag of the reduction. -/
theorem pallas_of_pallasReduction {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {t : Transcript}
    {output : Pallas.Output}
    (h : (key.pallasReduction publicInputs proof t).runTables O = .ok output) :
    absorbed output.transcript.history
      = absorbed (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2
          ).transcript.history ++ proof.pallas := by
  obtain ⟨last, hrun, hused, htranscript⟩ := Pallas.reduce_of_pallasReduction h
  have hk := keeps_pallasReduce _ _ O _ _ last hrun
  simp only [pallasStream, hused, List.append_nil] at hk
  rw [htranscript, hk]
  rfl

/-- **Two accepted runs of the masked Pallas reduction that absorb the same were on the same
stream.** For a key, the public inputs and a transcript, if the stage accepts two proofs and
leaves the same transcript, the two proofs have the same Pallas stream. -/
theorem pallas_eq_of_pallasReduction {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {proof proof' : Proof} {t : Transcript}
    {output output' : Pallas.Output}
    (h : (key.pallasReduction publicInputs proof t).runTables O = .ok output)
    (h' : (key.pallasReduction publicInputs proof' t).runTables O = .ok output')
    (htranscript : output.transcript = output'.transcript) : proof.pallas = proof'.pallas := by
  have hk := pallas_of_pallasReduction h
  have hk' := pallas_of_pallasReduction h'
  rw [htranscript, hk'] at hk
  exact (List.append_cancel_left hk).symm

end PQZcash.Hinoki.Encoding

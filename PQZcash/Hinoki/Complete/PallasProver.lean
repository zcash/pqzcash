module

public import PQZcash.Hinoki.Complete.Pallas
public import PQZcash.Hinoki.Complete.Mirror

@[expose] public section

/-!
# The honest prover of the masked Pallas reduction, step by step

The verifier's exchange (`Pallas.Exchange`, `Pallas.reduce`) reads the Pallas stream, and its
challenges come from the transcript, which absorbs what it reads. So an honest prover has to
know the transcript before it writes the next message. Here the honest prover is a step over the
same exchange that *writes*: where the verifier reads a message, the prover appends the
message's bytes to `bytes` and absorbs them, and where the verifier samples a challenge or
collects a form, the prover does the same. The prover's steps follow the verifier's own text.

* The prover and the verifier are compared with `Mirror` and `Outcome`
  (`PQZcash/Hinoki/Complete/Mirror.lean`), for the exchange as `Mirrored`: its stream is the
  Pallas stream, and an honest prover can be stopped where `Stuck` says: at a transcript after
  which no nonce passes the proof of work (`NoNonce`), or at a sacrifice challenge that is zero
  (`ZeroChallenge`).
* The prover's steps, each with its `Mirror` lemma and its `Outcome`: `honestRead`,
  `honestMaskAt`, `honestMessage`, `honestGrind`, `honestMaskedProduct`, `honestSacrifice` and
  `honestMul`.

## What is not proved here

The loops of the stage (the gate sumcheck, the check of the products in one batch, the end of
the exchange) and the claim that the stage leaves: they are in the files that use these steps.
-/

namespace PQZcash.Hinoki.Complete

open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Pallas
open PQZcash.Hinoki.Step (refuse)

local notation "Fp" => PallasBaseField

variable {α β : Type} {O : blake3.Tables}

/-! ## Where an honest prover can be stopped -/

/-- **The proof of work passes** after the transcript `t` on the 8 bytes `nonce`: the hash of the
seed that `t` samples and the nonce has 10 leading zero bits (`Transcript.checkCircuitWork`). -/
def Passes (O : blake3.Tables) (t : Transcript) (nonce : List UInt8) : Prop :=
  10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
    ((t.sample 32).runTables O).1 (UInt64.ofNat (ofListLE nonce))))

/-- **No nonce passes** the proof of work after the transcript `t`, for the oracles `O`. -/
def NoNonce (O : blake3.Tables) (t : Transcript) : Prop :=
  ¬∃ nonce : List UInt8, nonce.length = 8 ∧ Passes O t nonce

/-- **The challenge of a sacrifice was zero**: the state's transcript is one after a sample of
64 bytes that is zero as a challenge. The verifier refuses it, as the Rust does. -/
def ZeroChallenge (O : blake3.Tables) (s : Exchange) : Prop :=
  ∃ t : Transcript, s.transcript = ((t.sample 64).runTables O).2
    ∧ challengeOf ((t.sample 64).runTables O).1 = 0

/-- **Where an honest prover can be stopped**: at a transcript after which no nonce passes the
proof of work, or after a sacrifice challenge that is zero. -/
def Stuck (O : blake3.Tables) (s : Exchange) : Prop :=
  NoNonce O s.transcript ∨ ZeroChallenge O s

/-- The exchange of the masked Pallas reduction holds the Pallas stream, and an honest prover of
it can be stopped where `Stuck` says. -/
instance : Mirrored Exchange where
  bytes := Exchange.bytes
  withBytes e b := { e with bytes := b }
  stuck := Stuck

/-- The stream of a state of the exchange is its Pallas stream. -/
@[simp] theorem stream_bytes (e : Exchange) : Mirrored.bytes e = e.bytes := rfl

/-- A state of the exchange with another stream. -/
@[simp] theorem stream_withBytes (e : Exchange) (b : List UInt8) :
    Mirrored.withBytes e b = { e with bytes := b } := rfl

/-- Where an honest prover of the exchange can be stopped. -/
@[simp] theorem stream_stuck (O : blake3.Tables) (s : Exchange) : Mirrored.stuck O s = Stuck O s :=
  rfl

/-! ## The verifier follows the prover -/

/-- Adding a form is followed by adding the same form. -/
theorem Mirror.constrain (O : blake3.Tables) (value : Affine) :
    Mirror O (Pallas.constrain value) (Pallas.constrain value) := by
  intro e a e' h
  rw [Pallas.constrain, result_modify, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by simp, fun rest => rfl⟩

/-- A challenge is followed by the same challenge: it reads no byte. -/
theorem Mirror.challenge (O : blake3.Tables) : Mirror O Pallas.challenge Pallas.challenge := by
  intro e a e' h
  rw [challenge_complete, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by simp, fun rest => challenge_complete O _⟩


/-! ## The prover's steps -/

/-- **The prover sends a field element**: its 32 bytes go on the stream that the prover writes,
and the transcript absorbs them, as `read` does on the verifier's side. -/
def honestRead (x : Fp) : Pallas.Step Fp :=
  modify (fun e => { e with
    bytes := e.bytes ++ Verifier.cellBytes x
    transcript := e.transcript.absorb (Verifier.cellBytes x) }) >>= fun _ => Pure.pure x

/-- What sending a field element leaves. -/
theorem result_honestRead (O : blake3.Tables) (x : Fp) (e : Exchange) :
    (honestRead x).result O e = .ok (x, { e with
      bytes := e.bytes ++ Verifier.cellBytes x
      transcript := e.transcript.absorb (Verifier.cellBytes x) }) := rfl

/-- Reading follows sending (`read_complete`). -/
theorem Mirror.read (O : blake3.Tables) (x : Fp) : Mirror O (honestRead x) Pallas.read := by
  intro e a e' h
  rw [result_honestRead, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Verifier.cellBytes x, rfl, fun rest => read_complete O _ x rest rfl⟩

/-- **The prover sends a masked message**: the announced value `x`, for the pad `index`. -/
def honestMaskAt (x : Fp) (index : ℕ) : Pallas.Step Affine := do
  return Affine.masked (← honestRead x) index

/-- Reading a masked message follows sending it. -/
theorem Mirror.maskAt (O : blake3.Tables) (x : Fp) (index : ℕ) :
    Mirror O (honestMaskAt x index) (Pallas.maskAt index) :=
  Mirror.bind (Mirror.read O x) fun _ => Mirror.pure O _

/-- **The prover sends the next message of the gate sumcheck**: the value `value`, masked by the
pad of the message (`maskedValue`). It stops, as the verifier does, if the sumcheck has had all
its messages. -/
def honestMessage (pads : ℕ → Fp) (value : Fp) : Pallas.Step Affine := do
  let e ← get
  if e.messages = e.layout.messages then refuse
  set { e with messages := e.messages + 1 }
  honestMaskAt (maskedValue value pads e.messages) e.messages

/-- What sending a message of the gate sumcheck leaves, while messages are left. -/
theorem result_honestMessage (O : blake3.Tables) (pads : ℕ → Fp) (value : Fp) (e : Exchange)
    (hleft : e.messages ≠ e.layout.messages) :
    (honestMessage pads value).result O e
      = .ok (Affine.masked (maskedValue value pads e.messages) e.messages, { e with
        messages := e.messages + 1
        bytes := e.bytes ++ Verifier.cellBytes (maskedValue value pads e.messages)
        transcript := e.transcript.absorb (Verifier.cellBytes (maskedValue value pads e.messages)) })
    := by
  unfold honestMessage
  rw [Step.result_bind, Step.result_get]
  simp only [hleft, ↓reduceIte]
  rw [Step.result_bind, result_set]
  rfl

/-- Sending a message of the gate sumcheck refuses only when all the messages have been sent. -/
theorem result_honestMessage_of_eq (O : blake3.Tables) (pads : ℕ → Fp) (value : Fp)
    (e : Exchange) (hfull : e.messages = e.layout.messages) :
    (honestMessage pads value).result O e = .error e := by
  unfold honestMessage
  rw [Step.result_bind, Step.result_get]
  simp only [hfull, ↓reduceIte]
  rw [Step.result_bind, Step.result_refuse]

/-- Reading a message of the gate sumcheck follows sending it (`message_complete`). -/
theorem Mirror.message (O : blake3.Tables) (pads : ℕ → Fp) (value : Fp) :
    Mirror O (honestMessage pads value) Pallas.message := by
  intro e a e' h
  by_cases hleft : e.messages = e.layout.messages
  · rw [result_honestMessage_of_eq O pads value e hleft] at h
    exact absurd h (by simp)
  rw [result_honestMessage O pads value e hleft, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl, fun rest => message_complete O _ value pads rest hleft rfl⟩

/-- **The nonce that the prover sends** after the transcript `t`: some 8 bytes that pass the
proof of work, which the prover finds by searching. -/
noncomputable def honestNonce (O : blake3.Tables) (t : Transcript)
    (h : ∃ nonce : List UInt8, nonce.length = 8 ∧ Passes O t nonce) : List UInt8 :=
  Classical.choose h

/-- The transcript after the proof of work on the nonce `nonce`: the seed that `t` samples, and
the nonce absorbed (`Transcript.checkCircuitWork`). -/
def workedTranscript (O : blake3.Tables) (t : Transcript) (nonce : List UInt8) : Transcript :=
  ((t.sample 32).runTables O).2.absorb
    (CompPoly.DelimitedCodec.encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)

open Classical in
/-- **The prover passes a proof of work and takes the challenge after it** (`grind`): it sends a
nonce that passes after the transcript (`honestNonce`), and samples the challenge as the verifier
does. It stops if no nonce passes. -/
noncomputable def honestGrind (O : blake3.Tables) : Pallas.Step Fp := do
  let e ← get
  if h : ∃ nonce : List UInt8, nonce.length = 8 ∧ Passes O e.transcript nonce then
    set { e with
      bytes := e.bytes ++ honestNonce O e.transcript h
      transcript := workedTranscript O e.transcript (honestNonce O e.transcript h) }
    Pallas.challenge
  else refuse

/-- What the prover's proof of work leaves, when a nonce passes. -/
theorem result_honestGrind (O : blake3.Tables) (e : Exchange)
    (h : ∃ nonce : List UInt8, nonce.length = 8 ∧ Passes O e.transcript nonce) :
    (honestGrind O).result O e = Pallas.challenge.result O { e with
      bytes := e.bytes ++ honestNonce O e.transcript h
      transcript := workedTranscript O e.transcript (honestNonce O e.transcript h) } := by
  unfold honestGrind
  rw [Step.result_bind, Step.result_get]
  simp only [h, ↓reduceDIte]
  rw [Step.result_bind, result_set]

/-- The prover's proof of work stops, at the state as it is, if no nonce passes. -/
theorem result_honestGrind_of_noNonce (O : blake3.Tables) (e : Exchange)
    (h : NoNonce O e.transcript) : (honestGrind O).result O e = .error e := by
  unfold honestGrind
  rw [Step.result_bind, Step.result_get]
  simp only [NoNonce] at h
  simp only [h, ↓reduceDIte]
  rw [Step.result_refuse]

/-- The verifier's proof of work and challenge follow the prover's (`grind_complete`). -/
theorem Mirror.grind (O : blake3.Tables) : Mirror O (honestGrind O) Pallas.grind := by
  intro e a e' h
  by_cases hwork : ∃ nonce : List UInt8, nonce.length = 8 ∧ Passes O e.transcript nonce
  · rw [result_honestGrind O e hwork, challenge_complete, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlength, hpasses⟩ := Classical.choose_spec hwork
    refine ⟨honestNonce O e.transcript hwork, rfl, fun rest => ?_⟩
    simp only [stream_withBytes]
    rw [grind_complete O { e with bytes := honestNonce O e.transcript hwork ++ rest } _ rest hlength
      rfl hpasses, challenge_complete]
    rfl
  · rw [result_honestGrind_of_noNonce O e hwork] at h
    exact absurd h (by simp)

/-- **The prover sends the two operands of a product**, each masked by its pad of the triple at
`start` (`maskedProduct`). -/
def honestMaskedProduct (pads : ℕ → Fp) (left right : Affine) (start : ℕ) :
    Pallas.Step Affine := do
  let x ← honestRead (maskedValue (left.eval pads) pads start)
  let y ← honestRead (maskedValue (right.eval pads) pads (start + 1))
  Pallas.constrain (operandCheck x start left)
  Pallas.constrain (operandCheck y (start + 1) right)
  return productForm x y start

/-- The verifier's product follows the prover's. -/
theorem Mirror.maskedProduct (O : blake3.Tables) (pads : ℕ → Fp) (left right : Affine)
    (start : ℕ) :
    Mirror O (honestMaskedProduct pads left right start) (Pallas.maskedProduct left right start) :=
  Mirror.bind (Mirror.read O _) fun _ => Mirror.bind (Mirror.read O _) fun _ =>
    Mirror.bind (Mirror.constrain O _) fun _ => Mirror.bind (Mirror.constrain O _) fun _ =>
      Mirror.pure O _

/-- **The prover sends the two differences of a sacrifice** for the challenge that it samples
(`sacrificeValues`). It stops, as the verifier does, if the challenge is zero. -/
def honestSacrifice (pads : ℕ → Fp) (start : ℕ) : Pallas.Step Unit := do
  let tau ← Pallas.challenge
  if tau = 0 then refuse
  let d ← honestRead (sacrificeValues tau pads start).1
  let e ← honestRead (sacrificeValues tau pads start).2
  for check in sacrificeChecks tau d e start do
    Pallas.constrain check

/-- The verifier's sacrifice follows the prover's. -/
theorem Mirror.sacrifice (O : blake3.Tables) (pads : ℕ → Fp) (start : ℕ) :
    Mirror O (honestSacrifice pads start) (Pallas.sacrifice start) := by
  unfold honestSacrifice Pallas.sacrifice
  refine Mirror.bind (Mirror.challenge O) fun tau => ?_
  have hjp : ∀ u : PUnit, Mirror O
      ((fun (_ : PUnit) => do
        let d ← honestRead (sacrificeValues tau pads start).1
        let e ← honestRead (sacrificeValues tau pads start).2
        for check in sacrificeChecks tau d e start do
          Pallas.constrain check) u)
      ((fun (_ : PUnit) => do
        let d ← Pallas.read
        let e ← Pallas.read
        for check in sacrificeChecks tau d e start do
          Pallas.constrain check) u) := fun _ =>
    Mirror.bind (Mirror.read O _) fun _ => Mirror.bind (Mirror.read O _) fun _ =>
      Mirror.bind (Mirror.forIn _ (fun _ _ => Mirror.bind (Mirror.constrain O _) fun _ =>
        Mirror.pure O _) _) fun _ => Mirror.pure O _
  dsimp only at hjp ⊢
  split
  · exact Mirror.bind (Mirror.refuse O _) fun u => hjp u
  · exact hjp PUnit.unit

/-- **The prover multiplies two forms** with the next triple (`mul`): it sends the two masked
operands, and if the products are not checked in a batch, the triple's sacrifice. It stops, as
the verifier does, if every product has been sent. -/
def honestMul (pads : ℕ → Fp) (left right : Affine) : Pallas.Step Affine := do
  let e ← get
  if e.products = e.layout.products then refuse
  let start := e.layout.productStart e.products
  set { e with products := e.products + 1 }
  let product ← honestMaskedProduct pads left right start
  if !e.layout.batched then honestSacrifice pads start
  return product

/-- The verifier's product follows the prover's. -/
theorem Mirror.mul (O : blake3.Tables) (pads : ℕ → Fp) (left right : Affine) :
    Mirror O (honestMul pads left right) (Pallas.mul left right) := by
  intro e a e' h
  unfold honestMul at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  by_cases hfull : e.products = e.layout.products
  · simp only [hfull, ↓reduceIte] at h
    rw [Step.result_bind, Step.result_refuse] at h
    exact absurd h (by simp)
  simp only [hfull, ↓reduceIte] at h
  rw [Step.result_bind, result_set] at h
  dsimp only at h
  have hrest : Mirror O
      (honestMaskedProduct pads left right (e.layout.productStart e.products) >>= fun product =>
        (if !e.layout.batched then honestSacrifice pads (e.layout.productStart e.products)
          else Pure.pure PUnit.unit) >>= fun _ => Pure.pure product)
      (Pallas.maskedProduct left right (e.layout.productStart e.products) >>= fun product =>
        (if !e.layout.batched then Pallas.sacrifice (e.layout.productStart e.products)
          else Pure.pure PUnit.unit) >>= fun _ => Pure.pure product) :=
    Mirror.bind (Mirror.maskedProduct O pads left right _) fun _ =>
      Mirror.bind (Mirror.ite (Mirror.sacrifice O pads _) (Mirror.pure O _)) fun _ =>
        Mirror.pure O _
  obtain ⟨sent, hbytes, hv⟩ := hrest _ a e' (by
    rw [← h]
    cases e.layout.batched <;> rfl)
  refine ⟨sent, hbytes, fun rest => ?_⟩
  have hv' := hv rest
  simp only [stream_withBytes] at hv' ⊢
  unfold Pallas.mul
  rw [Step.result_bind, Step.result_get]
  dsimp only
  simp only [hfull, ↓reduceIte]
  rw [Step.result_bind, result_set]
  dsimp only
  rw [← hv']
  cases e.layout.batched <;> rfl

/-! ## What the prover's steps leave -/

/-- **A form names pads below `n` only**: the end of the exchange needs every pad of its forms to
be one of the stage's pads (`Affine.claim?`). -/
def PadsBelow (a : Affine) (n : ℕ) : Prop := ∀ term ∈ a.terms.toList, term.pad < n

/-- A form without pads names none. -/
theorem padsBelow_public (value : Fp) (n : ℕ) : PadsBelow (Affine.public value) n := by
  intro term hterm
  simp [Affine.public] at hterm

/-- A masked message names its pad. -/
theorem padsBelow_masked (value : Fp) {index n : ℕ} (h : index < n) :
    PadsBelow (Affine.masked value index) n := by
  intro term hterm
  simp only [Affine.masked, List.mem_singleton] at hterm
  rw [hterm]
  exact h

/-- A form times a weight names its pads. -/
theorem PadsBelow.scale {a : Affine} {n : ℕ} (h : PadsBelow a n) (weight : Fp) :
    PadsBelow (a.scale weight) n := by
  intro term hterm
  simp only [Affine.scale, Array.toList_map, List.mem_map] at hterm
  obtain ⟨t, ht, rfl⟩ := hterm
  exact h t ht

/-- A form plus a weight times another names the pads of the two. -/
theorem PadsBelow.addScaled {a b : Affine} {n : ℕ} (ha : PadsBelow a n) (hb : PadsBelow b n)
    (weight : Fp) : PadsBelow (a.addScaled b weight) n := by
  intro term hterm
  simp only [Affine.addScaled, Array.toList_append, Array.toList_map, List.mem_append,
    List.mem_map] at hterm
  rcases hterm with hterm | ⟨t, ht, rfl⟩
  · exact ha term hterm
  · exact hb t ht

/-- **The forms of an exchange are honest**: each is zero at the pads and names the stage's pads
only. -/
def Good (pads : ℕ → Fp) (e : Exchange) : Prop :=
  ∀ check ∈ e.checks.toList, check.eval pads = 0 ∧ PadsBelow check e.layout.words

/-- Forms that are honest, appended to an exchange's honest forms, leave them honest. -/
theorem Good.append {pads : ℕ → Fp} {e : Exchange} (h : Good pads e) {new : List Affine}
    (hnew : ∀ check ∈ new, check.eval pads = 0 ∧ PadsBelow check e.layout.words) :
    Good pads { e with checks := e.checks ++ new.toArray } := by
  intro check hcheck
  simp only [Array.toList_append, List.mem_append] at hcheck
  rcases hcheck with hcheck | hcheck
  · exact h check hcheck
  · exact hnew check hcheck

/-- One more honest form leaves the forms honest. -/
theorem Good.push {pads : ℕ → Fp} {e : Exchange} (h : Good pads e) {check : Affine}
    (hzero : check.eval pads = 0) (hpads : PadsBelow check e.layout.words) :
    Good pads { e with checks := e.checks.push check } := by
  intro c hc
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact h c hc
  · exact ⟨hzero, hpads⟩

/-- Honest forms stay honest in a state with the same forms and the same layout. -/
theorem Good.of_eq {pads : ℕ → Fp} {e e' : Exchange} (h : Good pads e)
    (hchecks : e'.checks = e.checks) (hlayout : e'.layout = e.layout) : Good pads e' := by
  intro c hc
  rw [hchecks] at hc
  rw [hlayout]
  exact h c hc

/-- The prover's message of the gate sumcheck, while messages are left: the masked form of the
value, at the pad of the message. Nothing but the count of the messages and the transcript
changes. -/
theorem Outcome.message (O : blake3.Tables) (pads : ℕ → Fp) (value : Fp) (e : Exchange)
    (hleft : e.messages < e.layout.messages) :
    Outcome O (honestMessage pads value) e fun a e' =>
      a = Affine.masked (maskedValue value pads e.messages) e.messages
        ∧ e'.layout = e.layout ∧ e'.messages = e.messages + 1 ∧ e'.products = e.products
        ∧ e'.checks = e.checks :=
  Outcome.of_ok (result_honestMessage O pads value e (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The prover's proof of work and challenge: they stop where no nonce passes, and change only
the transcript and the stream. -/
theorem Outcome.grind (O : blake3.Tables) (e : Exchange) :
    Outcome O (honestGrind O) e fun _ e' =>
      e'.layout = e.layout ∧ e'.messages = e.messages ∧ e'.products = e.products
        ∧ e'.checks = e.checks := by
  by_cases hwork : ∃ nonce : List UInt8, nonce.length = 8 ∧ Passes O e.transcript nonce
  · exact Outcome.of_ok ((result_honestGrind O e hwork).trans (challenge_complete O _))
      ⟨rfl, rfl, rfl, rfl⟩
  · exact .inr ⟨e, result_honestGrind_of_noNonce O e hwork, .inl hwork⟩

/-- What the prover's two operands of a product leave. -/
theorem result_honestMaskedProduct (O : blake3.Tables) (pads : ℕ → Fp) (left right : Affine)
    (start : ℕ) (e : Exchange) :
    (honestMaskedProduct pads left right start).result O e
      = .ok (productForm (maskedValue (left.eval pads) pads start)
          (maskedValue (right.eval pads) pads (start + 1)) start, { e with
        bytes := e.bytes ++ Verifier.cellBytes (maskedValue (left.eval pads) pads start)
          ++ Verifier.cellBytes (maskedValue (right.eval pads) pads (start + 1))
        transcript := (e.transcript.absorb
            (Verifier.cellBytes (maskedValue (left.eval pads) pads start))).absorb
          (Verifier.cellBytes (maskedValue (right.eval pads) pads (start + 1)))
        checks := e.checks ++ [operandCheck (maskedValue (left.eval pads) pads start) start left,
          operandCheck (maskedValue (right.eval pads) pads (start + 1)) (start + 1) right].toArray })
    := by
  unfold honestMaskedProduct
  rw [Step.result_bind, result_honestRead]
  dsimp only
  rw [Step.result_bind, result_honestRead]
  dsimp only
  rw [Step.result_bind, Pallas.constrain, result_modify]
  dsimp only
  rw [Step.result_bind, Pallas.constrain, result_modify]
  dsimp only
  rw [Step.result_pure]
  congr 3

/-- The prover's sacrifice, when its challenge is not zero: the transcript samples the challenge
and absorbs the two differences, and the sacrifice's three forms are added. -/
theorem result_honestSacrifice (O : blake3.Tables) (pads : ℕ → Fp) (start : ℕ) (e : Exchange)
    (hnonzero : challengeOf ((e.transcript.sample 64).runTables O).1 ≠ 0) :
    (honestSacrifice pads start).result O e
      = .ok (PUnit.unit, { e with
        bytes := e.bytes
          ++ Verifier.cellBytes (sacrificeValues
            (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).1
          ++ Verifier.cellBytes (sacrificeValues
            (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).2
        transcript := ((((e.transcript.sample 64).runTables O).2.absorb
            (Verifier.cellBytes (sacrificeValues
              (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).1)).absorb
          (Verifier.cellBytes (sacrificeValues
            (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).2))
        checks := e.checks ++ (sacrificeChecks
            (challengeOf ((e.transcript.sample 64).runTables O).1)
            (sacrificeValues (challengeOf ((e.transcript.sample 64).runTables O).1) pads
              start).1
            (sacrificeValues (challengeOf ((e.transcript.sample 64).runTables O).1) pads
              start).2 start).toArray }) := by
  unfold honestSacrifice
  rw [Step.result_bind, challenge_complete]
  simp only [hnonzero, ↓reduceIte]
  rw [Step.result_bind, result_honestRead]
  dsimp only
  rw [Step.result_bind, result_honestRead]
  dsimp only
  rw [Step.result_bind, result_constrainAll]
  rfl

/-- The prover's sacrifice stops, after sampling its challenge, if the challenge is zero. -/
theorem result_honestSacrifice_of_zero (O : blake3.Tables) (pads : ℕ → Fp) (start : ℕ)
    (e : Exchange) (hzero : challengeOf ((e.transcript.sample 64).runTables O).1 = 0) :
    (honestSacrifice pads start).result O e
      = .error { e with transcript := ((e.transcript.sample 64).runTables O).2 } := by
  unfold honestSacrifice
  rw [Step.result_bind, challenge_complete]
  simp only [hzero, ↓reduceIte]
  rw [Step.result_bind, Step.result_refuse]

/-- **The prover's product**, while products are left, and with its triple right (and the
sacrificed one, if the products are not checked in a batch): the product's form has the product
of the two values, and the forms that it adds are zero at the pads, or the prover stops at a
sacrifice challenge that is zero. -/
theorem Outcome.mul (O : blake3.Tables) (pads : ℕ → Fp) (left right : Affine) (e : Exchange)
    (hleft : e.products < e.layout.products)
    (htriple : TripleAt pads (e.layout.productStart e.products))
    (hsacrificed : e.layout.batched = false →
      TripleAt pads (e.layout.productStart e.products + 3))
    (hbound : e.layout.productStart e.products + (if e.layout.batched then 3 else 6)
      ≤ e.layout.words)
    (hl : PadsBelow left e.layout.words) (hr : PadsBelow right e.layout.words)
    (hgood : Good pads e) :
    Outcome O (honestMul pads left right) e fun a e' =>
      a.eval pads = left.eval pads * right.eval pads ∧ PadsBelow a e.layout.words
        ∧ Good pads e' ∧ e'.layout = e.layout ∧ e'.messages = e.messages
        ∧ e'.products = e.products + 1 := by
  set start := e.layout.productStart e.products with hstart
  have hthree : start + 3 ≤ e.layout.words := by
    have : 3 ≤ (if e.layout.batched then 3 else 6) := by split <;> omega
    omega
  have hx := eval_operandCheck left pads start
  have hy := eval_operandCheck right pads (start + 1)
  have hproduct : (productForm (maskedValue (left.eval pads) pads start)
      (maskedValue (right.eval pads) pads (start + 1)) start).eval pads
        = left.eval pads * right.eval pads := eval_productForm hx hy htriple
  have hpads : PadsBelow (productForm (maskedValue (left.eval pads) pads start)
      (maskedValue (right.eval pads) pads (start + 1)) start) e.layout.words := by
    intro term hterm
    simp only [productForm, List.mem_cons, List.not_mem_nil, or_false]
      at hterm
    rcases hterm with rfl | rfl | rfl <;> dsimp only <;> omega
  have hopx : PadsBelow (operandCheck (maskedValue (left.eval pads) pads start) start left)
      e.layout.words := (padsBelow_masked _ (by omega)).addScaled hl _
  have hopy : PadsBelow (operandCheck (maskedValue (right.eval pads) pads (start + 1))
      (start + 1) right) e.layout.words := (padsBelow_masked _ (by omega)).addScaled hr _
  -- the state after the two operands
  set s1 : Exchange := { e with
    products := e.products + 1
    bytes := e.bytes ++ Verifier.cellBytes (maskedValue (left.eval pads) pads start)
      ++ Verifier.cellBytes (maskedValue (right.eval pads) pads (start + 1))
    transcript := (e.transcript.absorb
        (Verifier.cellBytes (maskedValue (left.eval pads) pads start))).absorb
      (Verifier.cellBytes (maskedValue (right.eval pads) pads (start + 1)))
    checks := e.checks ++ [operandCheck (maskedValue (left.eval pads) pads start) start left,
      operandCheck (maskedValue (right.eval pads) pads (start + 1)) (start + 1) right].toArray }
    with hs1
  have hgood1 : Good pads s1 := by
    refine Good.append (e := { e with products := e.products + 1 }) hgood ?_
    intro check hcheck
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcheck
    rcases hcheck with rfl | rfl
    · exact ⟨hx, hopx⟩
    · exact ⟨hy, hopy⟩
  have hrun : (honestMul pads left right).result O e
      = (if !e.layout.batched then honestSacrifice pads start >>= fun _ =>
            (Pure.pure (productForm (maskedValue (left.eval pads) pads start)
              (maskedValue (right.eval pads) pads (start + 1)) start) : Pallas.Step Affine)
          else Pure.pure (productForm (maskedValue (left.eval pads) pads start)
              (maskedValue (right.eval pads) pads (start + 1)) start)).result O s1 := by
    unfold honestMul
    rw [Step.result_bind, Step.result_get]
    dsimp only
    simp only [show e.products ≠ e.layout.products by omega, ↓reduceIte]
    rw [Step.result_bind, result_set]
    dsimp only
    rw [Step.result_bind, result_honestMaskedProduct]
  cases hbatched : e.layout.batched
  · -- each product has its own sacrifice
    have hsix : start + 6 ≤ e.layout.words := by
      simp only [hbatched, Bool.false_eq_true, ↓reduceIte] at hbound
      omega
    by_cases hzero : challengeOf ((s1.transcript.sample 64).runTables O).1 = 0
    · refine .inr ⟨{ s1 with transcript := ((s1.transcript.sample 64).runTables O).2 }, ?_,
        .inr ⟨s1.transcript, rfl, hzero⟩⟩
      rw [hrun, hbatched]
      simp only [Bool.not_false, ↓reduceIte]
      rw [Step.result_bind, result_honestSacrifice_of_zero O pads start s1 hzero]
    · refine Outcome.of_ok (a := ?a) (e' := ?e') ?h ?post
      case h =>
        rw [hrun, hbatched]
        simp only [Bool.not_false, ↓reduceIte]
        rw [Step.result_bind, result_honestSacrifice O pads start s1 hzero]
        rfl
      case post =>
      refine ⟨hproduct, hpads, ?_, rfl, rfl, rfl⟩
      · refine Good.append (e := { s1 with transcript := _ }) hgood1 ?_
        intro check hcheck
        refine ⟨eval_sacrificeChecks htriple (hsacrificed hbatched) check hcheck, ?_⟩
        have hw : s1.layout.words = e.layout.words := rfl
        simp only [sacrificeChecks, List.mem_cons, List.not_mem_nil,
          or_false] at hcheck
        rcases hcheck with rfl | rfl | rfl <;> intro term hterm <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm <;>
          rcases hterm with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · -- the products are checked in one batch
    refine Outcome.of_ok (e' := s1) ?_ ⟨hproduct, hpads, hgood1, rfl, rfl, rfl⟩
    rw [hrun, hbatched]
    rfl

/-- An entry of two lists zipped is made of an entry of each. -/
theorem exists_of_mem_zipWith {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β) (x : γ), x ∈ List.zipWith f l l' →
      ∃ a ∈ l, ∃ b ∈ l', x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', x, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self .., b, List.mem_cons_self .., rfl⟩
    · obtain ⟨a', ha', b', hb', rfl⟩ := exists_of_mem_zipWith f l l' x h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', rfl⟩

/-- What sending a masked message leaves. -/
theorem result_honestMaskAt (O : blake3.Tables) (x : Fp) (index : ℕ) (e : Exchange) :
    (honestMaskAt x index).result O e = .ok (Affine.masked x index, { e with
      bytes := e.bytes ++ Verifier.cellBytes x
      transcript := e.transcript.absorb (Verifier.cellBytes x) }) := rfl

/-- The prover's masked message: the masked form, and nothing but the transcript and the stream
change. -/
theorem Outcome.maskAt (O : blake3.Tables) (x : Fp) (index : ℕ) (s : Exchange) :
    Outcome O (honestMaskAt x index) s fun a s' => a = Affine.masked x index
      ∧ s'.layout = s.layout ∧ s'.messages = s.messages ∧ s'.products = s.products
      ∧ s'.checks = s.checks :=
  Outcome.of_ok (result_honestMaskAt O x index s) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A challenge changes nothing but the transcript. -/
theorem Outcome.challenge (O : blake3.Tables) (s : Exchange) :
    Outcome O Pallas.challenge s fun _ s' => s'.layout = s.layout ∧ s'.messages = s.messages
      ∧ s'.products = s.products ∧ s'.checks = s.checks :=
  Outcome.of_ok (challenge_complete O s) ⟨rfl, rfl, rfl, rfl⟩

/-- **The prover's two operands of a product**, with the triple at `start` right: the product's
form has the product of the two values, and the two forms that it adds are honest. -/
theorem Outcome.maskedProduct (O : blake3.Tables) (pads : ℕ → Fp) (left right : Affine)
    (start : ℕ) (s : Exchange) (htriple : TripleAt pads start)
    (hbound : start + 3 ≤ s.layout.words) (hl : PadsBelow left s.layout.words)
    (hr : PadsBelow right s.layout.words) (hgood : Good pads s) :
    Outcome O (honestMaskedProduct pads left right start) s fun a s' =>
      a.eval pads = left.eval pads * right.eval pads ∧ PadsBelow a s.layout.words
        ∧ Good pads s' ∧ s'.layout = s.layout ∧ s'.messages = s.messages
        ∧ s'.products = s.products := by
  refine Outcome.of_ok (result_honestMaskedProduct O pads left right start s)
    ⟨eval_productForm (eval_operandCheck left pads start) (eval_operandCheck right pads (start + 1))
      htriple, ?_, ?_, rfl, rfl, rfl⟩
  · intro term hterm
    simp only [productForm, List.mem_cons, List.not_mem_nil, or_false] at hterm
    rcases hterm with rfl | rfl | rfl <;> dsimp only <;> omega
  · refine Good.append hgood ?_
    intro check hcheck
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcheck
    rcases hcheck with rfl | rfl
    · exact ⟨eval_operandCheck left pads start, (padsBelow_masked _ (by omega)).addScaled hl _⟩
    · exact ⟨eval_operandCheck right pads (start + 1),
        (padsBelow_masked _ (by omega)).addScaled hr _⟩

/-- **The prover's sacrifice**, with both triples right: its three forms are honest, or the
prover stops at a challenge that is zero. -/
theorem Outcome.sacrifice (O : blake3.Tables) (pads : ℕ → Fp) (start : ℕ) (s : Exchange)
    (htriple : TripleAt pads start) (hsacrificed : TripleAt pads (start + 3))
    (hbound : start + 6 ≤ s.layout.words) (hgood : Good pads s) :
    Outcome O (honestSacrifice pads start) s fun _ s' =>
      Good pads s' ∧ s'.layout = s.layout ∧ s'.messages = s.messages
        ∧ s'.products = s.products := by
  by_cases hzero : challengeOf ((s.transcript.sample 64).runTables O).1 = 0
  · exact .inr ⟨_, result_honestSacrifice_of_zero O pads start s hzero,
      .inr ⟨s.transcript, rfl, hzero⟩⟩
  · refine Outcome.of_ok (result_honestSacrifice O pads start s hzero) ⟨?_, rfl, rfl, rfl⟩
    refine Good.append (e := { s with transcript := _ }) hgood ?_
    intro check hcheck
    refine ⟨eval_sacrificeChecks htriple hsacrificed check hcheck, ?_⟩
    have hw : ({ s with transcript := ((s.transcript.sample 64).runTables O).2 } : Exchange).layout
        = s.layout := rfl
    simp only [sacrificeChecks, List.mem_cons, List.not_mem_nil, or_false] at hcheck
    rcases hcheck with rfl | rfl | rfl <;> intro term hterm <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm <;>
      rcases hterm with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

end PQZcash.Hinoki.Complete

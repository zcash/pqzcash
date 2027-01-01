module

public import PQZcash.Hinoki.RingSwitch

@[expose] public section

/-!
# An honest prover on the stream of a stage

The stages after the circuit transcript read their messages from a stream of bytes and sample
their challenges from a transcript (`Bitz.Step`, `PQZcash/Hinoki/Bitz.lean`). An honest prover
writes each message as the reader takes it, after the challenges before it, which the transcript
gives as the verifier replays it. This file has the tools for such a prover and the readers'
laws for it.

## The prover

A prover (`Prover`) is a function of the transcript: what it writes on the stream from there, the
transcript after it, the value that the verifier gets, and a condition (`Sent.ok`). The condition
is what the honest prover cannot guarantee at that transcript: that its nonce passes a proof of
work, and in the stages, that a sampled challenge is not one that the verifier refuses. Provers
are put in sequence by `Prover.bind`, and their conditions are joined: the condition of a prover
of a stage is the conjunction of the conditions at the transcripts that the run reaches.

`HonestAt O cw step P t` says that the step, from the transcript `t` and the stream that starts
with what `P` writes, accepts with the value of `P` and leaves the transcript of `P` and the rest
of the stream, if the condition holds. `Honest` is the same for every transcript.

## The readers

`honest_read`, `honest_field`, `honest_fields`, `honest_challenge` and `honest_scalar` are the
laws of the readers of `Bitz.lean`. A proof of work reads a nonce of 2 or 8 bytes, and the
honest prover's nonce is a function of the transcript and of the number of bits (`nonce`). Its
condition (`WorkPasses`) is that the nonce fits the bytes and passes the check at that
transcript, against the oracles: the form of `hwork` of `Complete/Start.lean`.

## What is proved, and what is not

The laws hold for every oracle. That a passing nonce exists is not proved: for tables in which
none passes, the honest prover is refused there.
-/

namespace PQZcash.Hinoki.Complete.Stream

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompPoly.Bytes

/-! ## Provers -/

/-- **What a prover sends from a transcript**: the bytes that it writes on the stream, the
transcript after them, the value that the verifier gets, and the condition under which the
verifier accepts them. -/
structure Sent (α : Type) where
  /-- The bytes that the prover writes. -/
  bytes : List UInt8
  /-- The transcript after them. -/
  transcript : Transcript
  /-- What the verifier gets. -/
  value : α
  /-- What the honest prover cannot guarantee at this transcript. -/
  ok : Prop

/-- **A prover**: what it sends, as a function of the transcript that it starts from. -/
abbrev Prover (α : Type) := Transcript → Sent α

/-- A prover that sends nothing and gives `a`. -/
def Prover.pure {α : Type} (a : α) : Prover α := fun t =>
  { bytes := [], transcript := t, value := a, ok := True }

/-- **Two provers in sequence**: the second starts from the transcript that the first leaves, for
the value that the first gives, and the bytes and conditions of the two are joined. -/
def Prover.bind {α β : Type} (P : Prover α) (Q : α → Prover β) : Prover β := fun t =>
  { bytes := (P t).bytes ++ (Q (P t).value (P t).transcript).bytes
    transcript := (Q (P t).value (P t).transcript).transcript
    value := (Q (P t).value (P t).transcript).value
    ok := (P t).ok ∧ (Q (P t).value (P t).transcript).ok }

/-- **A step accepts a prover's bytes at a transcript**: from the transcript `t` and a stream
that starts with what the prover writes, if the prover's condition holds, the step accepts with
the prover's value, and leaves the prover's transcript and the rest of the stream. -/
def HonestAt {α : Type} (O : blake3.Tables) (cw : Bool) (step : Bitz.Step α) (P : Prover α)
    (t : Transcript) : Prop :=
  (P t).ok → ∀ rest : List UInt8,
    step.result O { transcript := t, bytes := (P t).bytes ++ rest, compactWork := cw }
      = .ok ((P t).value, { transcript := (P t).transcript, bytes := rest, compactWork := cw })

/-- **A step accepts a prover's bytes at every transcript.** -/
def Honest {α : Type} (O : blake3.Tables) (cw : Bool) (step : Bitz.Step α) (P : Prover α) :
    Prop :=
  ∀ t, HonestAt O cw step P t

/-- A step that only returns accepts the prover that sends nothing. -/
theorem honest_pure {α : Type} (O : blake3.Tables) (cw : Bool) (a : α) :
    Honest O cw (Pure.pure a) (Prover.pure a) := fun _ _ _ => rfl

/-- **Steps in sequence accept provers in sequence.** -/
theorem honestAt_bind {α β : Type} {O : blake3.Tables} {cw : Bool} {step : Bitz.Step α}
    {next : α → Bitz.Step β} {P : Prover α} {Q : α → Prover β} {t : Transcript}
    (hP : HonestAt O cw step P t)
    (hQ : (P t).ok → HonestAt O cw (next (P t).value) (Q (P t).value) (P t).transcript) :
    HonestAt O cw (step >>= next) (P.bind Q) t := by
  rintro ⟨ha, hb⟩ rest
  rw [Step.result_bind]
  simp only [Prover.bind]
  rw [List.append_assoc, hP ha]
  exact hQ ha hb rest

/-- **Steps in sequence accept provers in sequence**, at every transcript. -/
theorem honest_bind {α β : Type} {O : blake3.Tables} {cw : Bool} {step : Bitz.Step α}
    {next : α → Bitz.Step β} {P : Prover α} {Q : α → Prover β} (hP : Honest O cw step P)
    (hQ : ∀ a, Honest O cw (next a) (Q a)) : Honest O cw (step >>= next) (P.bind Q) :=
  fun t => honestAt_bind (hP t) fun _ => hQ _ _

/-- A step accepts a prover that sends what another sends, if it accepts that one. -/
theorem HonestAt.congr {α : Type} {O : blake3.Tables} {cw : Bool} {step : Bitz.Step α}
    {P P' : Prover α} {t : Transcript} (h : HonestAt O cw step P t) (heq : P t = P' t) :
    HonestAt O cw step P' t := by
  intro hok rest
  rw [← heq] at hok ⊢
  exact h hok rest

/-! ## The readers -/

/-- A computation of the oracles alone, taken as a step, leaves the state as it is. -/
theorem result_monadLift {σ α : Type} (x : Blake3Comp α) (O : blake3.Tables) (s : σ) :
    Step.result (monadLift x : Hinoki.Step σ α) O s = .ok (x.runTables O, s) := by
  induction x with
  | pure a => rfl
  | query i t k ih => exact ih (O i t)

/-- A prover that sends nothing and gives the result of a computation of the oracles. -/
def Prover.lift {α : Type} (O : blake3.Tables) (x : Blake3Comp α) : Prover α := fun t =>
  { bytes := [], transcript := t, value := x.runTables O, ok := True }

/-- A computation of the oracles accepts the prover that sends nothing. -/
theorem honest_lift {α : Type} (O : blake3.Tables) (cw : Bool) (x : Blake3Comp α) :
    Honest O cw (monadLift x) (Prover.lift O x) := fun t _ rest =>
  result_monadLift x O ({ transcript := t, bytes := rest, compactWork := cw } : Bitz.Exchange)

/-- Setting the state accepts, with the new state. -/
theorem result_set {σ : Type} (O : blake3.Tables) (s s' : σ) :
    (set s' : Hinoki.Step σ PUnit).result O s = .ok (PUnit.unit, s') := rfl

/-- A prover that sends nothing, for a message that the verifier absorbs. -/
def Prover.absorb (message : List UInt8) : Prover Unit := fun t =>
  { bytes := [], transcript := t.absorb message, value := (), ok := True }

/-- **The verifier absorbs a message that it has.** -/
theorem honest_absorb (O : blake3.Tables) (cw : Bool) (message : List UInt8) :
    Honest O cw (RingSwitch.absorb message) (Prover.absorb message) := fun _ _ _ => rfl

/-- A prover that writes a message, which the transcript absorbs. -/
def Prover.write (message : List UInt8) : Prover (List UInt8) := fun t =>
  { bytes := message, transcript := t.absorb message, value := message, ok := True }

/-- **The reader of a message reads back what was written.** -/
theorem honest_read (O : blake3.Tables) (cw : Bool) (message : List UInt8) :
    Honest O cw (Bitz.read message.length) (Prover.write message) := by
  intro t _ rest
  unfold Bitz.read
  rw [Step.result_bind, Step.result_get]
  simp only [Prover.write, readBytes_append]
  rfl

/-- A prover that writes a field element in 16 bytes. -/
def Prover.field (x : F128) : Prover F128 := fun t =>
  { bytes := Bitz.fieldBytes x, transcript := t.absorb (Bitz.fieldBytes x), value := x
    ok := True }

/-- **The reader of a field element reads back what was written.** -/
theorem honest_field (O : blake3.Tables) (cw : Bool) (x : F128) :
    Honest O cw Bitz.field (Prover.field x) := by
  intro t _ rest
  unfold Bitz.field
  have hread := honest_read O cw (Bitz.fieldBytes x) t trivial rest
  rw [Bitz.length_fieldBytes] at hread
  simp only [Prover.write] at hread
  simp only [Prover.field]
  have h : Bitz.fieldOfBytes (Bitz.fieldBytes x) = x := Bitz.fieldOfBytes_fieldBytes x
  rw [Step.result_bind, hread]
  dsimp only
  rw [Step.result_pure, h]

/-- **A prover that sends nothing for sampled field elements**: the transcript samples them, 16
bytes each. -/
def Prover.sample (O : blake3.Tables) : ℕ → Prover (List F128)
  | 0 => Prover.pure []
  | count + 1 => fun t =>
    { bytes := (Prover.sample O count ((t.sample 16).runTables O).2).bytes
      transcript := (Prover.sample O count ((t.sample 16).runTables O).2).transcript
      value := Bitz.fieldOfBytes ((t.sample 16).runTables O).1.toList
        :: (Prover.sample O count ((t.sample 16).runTables O).2).value
      ok := (Prover.sample O count ((t.sample 16).runTables O).2).ok }

/-- Sampling writes nothing. -/
theorem bytes_sample (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    (Prover.sample O count t).bytes = []
  | 0, _ => rfl
  | count + 1, _ => bytes_sample O count _

/-- Sampling asks nothing of the prover. -/
theorem ok_sample (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript), (Prover.sample O count t).ok
  | 0, _ => trivial
  | count + 1, _ => ok_sample O count _

/-- **The verifier samples field elements**, as the transcript gives them. -/
theorem honest_fields (O : blake3.Tables) (cw : Bool) :
    ∀ count, Honest O cw (Bitz.fields count) (Prover.sample O count)
  | 0 => honest_pure O cw []
  | count + 1 => by
    intro t hok rest
    simp only [Prover.sample] at hok ⊢
    unfold Bitz.fields
    rw [Step.result_bind, Step.result_get]
    dsimp only
    rw [Step.result_bind, RingSwitch.result_lift]
    dsimp only
    rw [Step.result_bind, result_set]
    dsimp only
    rw [Step.result_bind, honest_fields O cw count _ hok rest]
    dsimp only
    rw [Step.result_pure]

/-! ## Proofs of work -/

/-- **The nonce of an honest prover passes the proof of work** at the transcript `t`, for `bits`
bits: it fits the bytes of a nonce, and the check of the transcript accepts it, against the
oracles. -/
def WorkPasses (O : blake3.Tables) (cw : Bool) (t : Transcript) (bits : ℕ) (nonce : UInt64) :
    Prop :=
  nonce.toNat < 256 ^ Bitz.nonceWidth cw ∧ ((t.checkWork bits nonce).runTables O).isSome = true

/-- **A prover for a block of challenges**: the nonce that the honest prover picks for the
transcript and the number of bits, written in the bytes of a nonce, and then the challenges that
the transcript samples after it absorbs the nonce. Its condition is that the nonce passes. An
empty block sends nothing. -/
def Prover.challenge (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (coordinates : ℕ) : Prover (List F128) :=
  if coordinates = 0 then Prover.pure []
  else fun t =>
    { bytes := toListLE (Bitz.nonceWidth cw) (nonce t (arity (3 * coordinates))).toNat
      transcript := (Prover.sample O coordinates
        (((t.checkWork (arity (3 * coordinates)) (nonce t (arity (3 * coordinates)))).runTables
          O).getD t)).transcript
      value := (Prover.sample O coordinates
        (((t.checkWork (arity (3 * coordinates)) (nonce t (arity (3 * coordinates)))).runTables
          O).getD t)).value
      ok := WorkPasses O cw t (arity (3 * coordinates)) (nonce t (arity (3 * coordinates))) }

/-- **The reader of a block of challenges accepts an honest prover's nonce**, if it passes, and
gives the challenges that the transcript samples after it. -/
theorem honest_challenge (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (coordinates : ℕ) :
    Honest O cw (Bitz.challenge coordinates) (Prover.challenge O cw nonce coordinates) := by
  by_cases hzero : coordinates = 0
  · subst hzero
    intro t _ rest
    rfl
  intro t hok rest
  simp only [Prover.challenge, hzero, ↓reduceIte] at hok
  obtain ⟨hfits, hpass⟩ := hok
  obtain ⟨checked, hchecked⟩ := Option.isSome_iff_exists.mp hpass
  have hlength : (toListLE (Bitz.nonceWidth cw)
      (nonce t (arity (3 * coordinates))).toNat).length = Bitz.nonceWidth cw := by
    simp
  have hnonce : UInt64.ofNat (ofListLE (toListLE (Bitz.nonceWidth cw)
      (nonce t (arity (3 * coordinates))).toNat)) = nonce t (arity (3 * coordinates)) := by
    rw [ofListLE_toListLE_of_lt hfits, UInt64.ofNat_toNat]
  have hwidth : (if cw then 2 else 8) = Bitz.nonceWidth cw := rfl
  unfold Bitz.challenge
  simp only [Prover.challenge, hzero, ↓reduceIte]
  rw [Step.result_bind, Step.result_get]
  simp only [hwidth]
  have hread := readBytes_append
    (toListLE (Bitz.nonceWidth cw) (nonce t (arity (3 * coordinates))).toNat) rest
  rw [hlength] at hread
  rw [hread]
  dsimp only
  rw [hnonce]
  rw [Step.result_bind, RingSwitch.result_lift, hchecked]
  dsimp only
  rw [Step.result_bind, result_set]
  dsimp only
  have h := honest_fields O cw coordinates checked (ok_sample O coordinates checked) rest
  rw [bytes_sample, List.nil_append] at h
  rw [Option.getD_some]
  exact h

/-- **A prover for one challenge behind its proof of work.** -/
def Prover.scalar (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64) :
    Prover F128 :=
  (Prover.challenge O cw nonce 1).bind fun block => Prover.pure (block.headD 0)

/-- **The reader of one challenge accepts an honest prover's nonce**, if it passes. -/
theorem honest_scalar (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64) :
    Honest O cw Bitz.scalar (Prover.scalar O cw nonce) :=
  honest_bind (honest_challenge O cw nonce 1) fun _ => honest_pure O cw _

/-- Sampled field elements are as many as were asked for. -/
theorem length_sample (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    (Prover.sample O count t).value.length = count
  | 0, _ => rfl
  | count + 1, _ => by
    simp only [Prover.sample, List.length_cons]
    rw [length_sample O count]

/-- A block of challenges has as many as were asked for. -/
theorem length_challenge (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (coordinates : ℕ) (t : Transcript) :
    (Prover.challenge O cw nonce coordinates t).value.length = coordinates := by
  by_cases hzero : coordinates = 0
  · subst hzero
    rfl
  · simp only [Prover.challenge, hzero, ↓reduceIte]
    exact length_sample O coordinates _

/-! ## Refusals -/

/-- **A prover with a condition more**: the verifier refuses where `c` holds, which the honest
prover cannot rule out (a sampled challenge). -/
def Prover.unless {α : Type} (c : Prop) (P : Prover α) : Prover α := fun t =>
  { P t with ok := ¬c ∧ (P t).ok }

/-- **A refusal that an honest prover's run does not meet**, as a condition of the run. -/
theorem honest_unless {α : Type} {O : blake3.Tables} {cw : Bool} (c : Prop) [Decidable c]
    {step : Bitz.Step α} {P : Prover α} (h : Honest O cw step P) :
    Honest O cw (if c then Step.refuse else step) (Prover.unless c P) := by
  intro t hok rest
  obtain ⟨hc, hok⟩ := hok
  simp only [hc, ↓reduceIte]
  exact h t hok rest

/-- **A refusal that is ruled out**: the verifier refuses where `c` holds, and it does not. -/
theorem honest_ite_false {α : Type} {O : blake3.Tables} {cw : Bool} {c : Prop} [Decidable c]
    (hc : ¬c) {step : Bitz.Step α} {P : Prover α} (h : Honest O cw step P) :
    Honest O cw (if c then Step.refuse else step) P := by
  intro t hok rest
  simp only [hc, ↓reduceIte]
  exact h t hok rest

/-- A prover that sends nothing for the 32 bytes that the transcript samples last. -/
def Prover.context (O : blake3.Tables) : Prover (Vector UInt8 32) := fun t =>
  { bytes := [], transcript := ((t.sample 32).runTables O).2
    value := ((t.sample 32).runTables O).1, ok := True }

/-- **The verifier samples 32 bytes**, as the transcript gives them. -/
theorem honest_context (O : blake3.Tables) (cw : Bool) :
    Honest O cw RingSwitch.sampleContext (Prover.context O) := by
  intro t _ rest
  unfold RingSwitch.sampleContext
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, RingSwitch.result_lift]
  dsimp only
  rw [Step.result_bind, result_set]
  dsimp only
  rw [Step.result_pure]
  rfl

/-- A prover that writes field elements one after another. -/
def Prover.fieldList : List F128 → Prover (List F128)
  | [] => Prover.pure []
  | x :: xs => (Prover.field x).bind fun x => (Prover.fieldList xs).bind fun xs =>
    Prover.pure (x :: xs)

/-- An honest prover's field elements are what the verifier reads. -/
theorem value_fieldList : ∀ (xs : List F128) (t : Transcript), (Prover.fieldList xs t).value = xs
  | [], _ => rfl
  | x :: xs, t => by
    simp only [Prover.fieldList, Prover.bind, Prover.pure, Prover.field, List.cons.injEq,
      true_and]
    exact value_fieldList xs _

end PQZcash.Hinoki.Complete.Stream

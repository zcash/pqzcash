module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PointTest

@[expose] public section

/-!
# What the bit sumcheck absorbs, and the proof read back from it

The exchange of the fourth stage absorbs the encodings of the columns, and then, for each round,
the encodings of its two coefficients and its nonce; everything else that it adds to the history
is sampled (`AbsorbsMsgs`). So the bit sumcheck's part of a proof is read back from the absorbed
entries of the history (`bitsOf?`, `bitsOf?_messages`).
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitSumcheck (sampleOr challenge challenges absorbAll checkWork rounds exchange Challenges)

/-- **A step absorbs the messages `M`**: an accepted run added entries to the history whose
absorbed messages are `M`, in order. -/
def AbsorbsMsgs {α : Type} (M : List (List UInt8)) (step : BitSumcheck.Step α) : Prop :=
  ∀ (O : blake3.Tables) (t : Transcript) (a : α) (last : Transcript),
    step.result O t = .ok (a, last) →
      ∃ entries, last.history = t.history ++ entries ∧ entries.filterMap absorbed? = M

namespace AbsorbsMsgs

variable {α β : Type}

/-- A step that only returns absorbs nothing. -/
theorem pure (a : α) : AbsorbsMsgs [] (Pure.pure a : BitSumcheck.Step α) := by
  intro O t b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by simp, rfl⟩

/-- A refusal absorbs anything. -/
theorem refuse (M : List (List UInt8)) : AbsorbsMsgs M (Step.refuse : BitSumcheck.Step α) := by
  intro O t a last h
  rw [Step.result_refuse] at h
  exact absurd h (by simp)

/-- Two steps in sequence absorb the messages of each in turn. -/
theorem bind {M M' : List (List UInt8)} {step : BitSumcheck.Step α} {k : α → BitSumcheck.Step β}
    (hstep : AbsorbsMsgs M step) (hk : ∀ a, AbsorbsMsgs M' (k a)) :
    AbsorbsMsgs (M ++ M') (step >>= k) := by
  intro O t b last h
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  obtain ⟨e, he, hm⟩ := hstep O t a mid hrun
  obtain ⟨e', he', hm'⟩ := hk a O mid b last hrest
  exact ⟨e ++ e', by rw [he', he, List.append_assoc], by rw [List.filterMap_append, hm, hm']⟩

/-- Equal lists of messages. -/
theorem of_eq {M M' : List (List UInt8)} {step : BitSumcheck.Step α} (h : AbsorbsMsgs M step)
    (hM : M = M') : AbsorbsMsgs M' step := hM ▸ h

end AbsorbsMsgs

/-- One sample of a challenge absorbs nothing, if what follows does not. -/
theorem absorbsMsgs_sampleOr {otherwise : BitSumcheck.Step Fq2} (h : AbsorbsMsgs [] otherwise) :
    AbsorbsMsgs [] (sampleOr otherwise) := by
  intro O t c last hrun
  obtain ⟨bytes, ⟨-, rfl⟩ | ⟨-, hrest⟩⟩ := of_sampleOr hrun
  · exact ⟨[.sampled bytes.toList], rfl, rfl⟩
  · obtain ⟨e, he, hm⟩ := h O _ c last hrest
    refine ⟨.sampled bytes.toList :: e, ?_, by simpa [absorbed?] using hm⟩
    rw [he]
    simp [sampled16]

/-- A challenge absorbs nothing. -/
theorem absorbsMsgs_challenge : ∀ attempts : ℕ, AbsorbsMsgs [] (challenge attempts)
  | 0 => AbsorbsMsgs.refuse _
  | attempts + 1 => absorbsMsgs_sampleOr (absorbsMsgs_challenge attempts)

/-- Challenges absorb nothing. -/
theorem absorbsMsgs_challenges (attempts : ℕ) : ∀ count, AbsorbsMsgs [] (challenges attempts count)
  | 0 => AbsorbsMsgs.pure _
  | count + 1 => ((absorbsMsgs_challenge attempts).bind fun _ =>
      ((absorbsMsgs_challenges attempts count).bind fun _ => AbsorbsMsgs.pure _)).of_eq rfl

/-- An absorb absorbs its messages. -/
theorem absorbsMsgs_absorbAll (messages : List (List UInt8)) :
    AbsorbsMsgs messages (absorbAll messages) := by
  intro O t u last h
  have hr : (absorbAll messages).result O t = .ok ((), t.absorbAll messages) := rfl
  rw [hr, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨messages.map .absorbed, rfl, ?_⟩
  clear hr
  induction messages with
  | nil => rfl
  | cons m ms ih => simpa [absorbed?] using ih

/-- A proof of work absorbs its nonce. -/
theorem absorbsMsgs_checkWork (nonce : UInt64) :
    AbsorbsMsgs [encodeU64 nonce.toNat] (checkWork nonce) := by
  intro O t u last h
  obtain ⟨seed, rfl⟩ := of_checkWork h
  exact ⟨[.sampled seed.toList, .absorbed (encodeU64 nonce.toNat)], rfl, rfl⟩

/-- The messages of a round: its two coefficients and its nonce. -/
def roundMessages (round : BitRound) : List (List UInt8) :=
  [encode round.constant, encode round.quadratic, encodeU64 round.nonce.toNat]

/-- The rounds absorb their messages. -/
theorem absorbsMsgs_rounds (attempts : ℕ) :
    ∀ proof : List BitRound, AbsorbsMsgs (proof.flatMap roundMessages) (rounds attempts proof)
  | [] => AbsorbsMsgs.pure _
  | round :: rest =>
    ((absorbsMsgs_absorbAll _).bind fun _ => (absorbsMsgs_checkWork _).bind fun _ =>
      (absorbsMsgs_challenge attempts).bind fun _ =>
        (absorbsMsgs_rounds attempts rest).bind fun _ => AbsorbsMsgs.pure _).of_eq
      (by simp [roundMessages])

/-- The part before mix `j` absorbs the columns. -/
theorem absorbsMsgs_mixPrefix (attempts : ℕ) (proof : BitSumcheckProof) (j : ℕ) :
    AbsorbsMsgs (proof.columns.toList.map encode) (mixPrefix attempts proof j) :=
  ((absorbsMsgs_absorbAll _).bind fun _ => absorbsMsgs_challenges attempts j).of_eq (by simp)

/-- The part before the challenge of round `i` absorbs the columns and the rounds up to it. -/
theorem absorbsMsgs_roundPrefix (attempts : ℕ) (proof : BitSumcheckProof) {i : ℕ}
    (hi : i < proof.rounds.length) :
    AbsorbsMsgs (proof.columns.toList.map encode ++ (proof.rounds.take (i + 1)).flatMap
      roundMessages) (roundPrefix attempts proof i) := by
  have hround : proof.rounds[i]? = some proof.rounds[i] := List.getElem?_eq_getElem hi
  have hmsgs : (proof.rounds.take (i + 1)).flatMap roundMessages
      = (proof.rounds.take i).flatMap roundMessages ++ roundMessages proof.rounds[i] := by
    rw [List.take_succ_eq_append_getElem hi, List.flatMap_append]
    simp
  unfold roundPrefix
  rw [hround]
  exact ((absorbsMsgs_absorbAll _).bind fun _ => (absorbsMsgs_challenges attempts 25).bind
    fun _ => (absorbsMsgs_rounds attempts _).bind fun _ =>
      ((absorbsMsgs_absorbAll _).bind fun _ => absorbsMsgs_checkWork _).bind fun _ =>
        AbsorbsMsgs.pure _).of_eq (by rw [hmsgs]; simp [roundMessages])

/-- The exchange absorbs the columns and the rounds. -/
theorem absorbsMsgs_exchange (attempts columnBits logBits : ℕ) (proof : BitSumcheckProof) :
    AbsorbsMsgs (proof.columns.toList.map encode ++ proof.rounds.flatMap roundMessages)
      (exchange attempts columnBits logBits proof) := by
  unfold exchange
  split
  · exact AbsorbsMsgs.refuse _
  · refine ((absorbsMsgs_absorbAll _).bind fun _ => ((absorbsMsgs_challenges attempts 25).bind
      (M' := proof.rounds.flatMap roundMessages) fun _ => ?_)).of_eq (by simp)
    split
    · exact AbsorbsMsgs.refuse _
    · exact ((absorbsMsgs_rounds attempts _).bind fun _ => AbsorbsMsgs.pure _).of_eq (by simp)


/-! ## The proof read back -/

/-- An integer of 8 bytes, if the message has 8 bytes. -/
def u64Of? (m : List UInt8) : Option UInt64 :=
  if m.length = 8 then some (UInt64.ofNat (ofListLE m)) else none

/-- An integer of 8 bytes reads back. -/
theorem u64Of?_encode (n : UInt64) : u64Of? (encodeU64 n.toNat) = some n := by
  unfold u64Of?
  simp only [length_encodeU64, ↓reduceIte]
  rw [encodeU64, ofListLE_toListLE,
    Nat.mod_eq_of_lt (by have := n.toNat_lt; norm_num at this ⊢; omega), UInt64.ofNat_toNat]

/-- An element of the extension, if the message is its encoding and nothing more. -/
def fq2Of? (m : List UInt8) : Option Fq2 :=
  match (decode? m : Option (Fq2 × List UInt8)) with
  | some (x, []) => some x
  | _ => none

/-- An element of the extension reads back. -/
theorem fq2Of?_encode (x : Fq2) : fq2Of? (encode x) = some x := by
  unfold fq2Of?
  have h := decode?_encode_fq2 x []
  rw [List.append_nil] at h
  rw [h]

/-- The rounds that messages spell, three messages each. -/
def roundsOf : List (List UInt8) → Option (List BitRound)
  | [] => some []
  | c :: q :: n :: rest =>
    match fq2Of? c, fq2Of? q, u64Of? n, roundsOf rest with
    | some constant, some quadratic, some nonce, some rounds =>
      some ({ constant := constant, quadratic := quadratic, nonce := nonce } :: rounds)
    | _, _, _, _ => none
  | _ => none

/-- The messages of rounds read back as the rounds. -/
theorem roundsOf_messages : ∀ rounds : List BitRound,
    roundsOf (rounds.flatMap roundMessages) = some rounds
  | [] => rfl
  | r :: rs => by
    simp only [List.flatMap_cons, roundMessages, List.cons_append, List.nil_append]
    rw [roundsOf, fq2Of?_encode, fq2Of?_encode, u64Of?_encode, roundsOf_messages rs]

/-- The columns that 25 messages spell. -/
def columnsOf? (msgs : List (List UInt8)) : Option (Vector UInt64 25) :=
  match (msgs.take 25).mapM u64Of? with
  | some cols => if h : cols.length = 25 then some ⟨cols.toArray, by simpa using h⟩ else none
  | none => none

/-- **The bit sumcheck's part of a proof that the absorbed messages spell**: the 25 columns, and
then the rounds. -/
def bitsOf? (msgs : List (List UInt8)) : Option BitSumcheckProof :=
  match columnsOf? msgs, roundsOf (msgs.drop 25) with
  | some columns, some rounds => some { columns := columns, rounds := rounds }
  | _, _ => none

/-- The columns read back. -/
theorem mapM_u64Of? (cols : List UInt64) :
    (cols.map fun c => encodeU64 c.toNat).mapM u64Of? = some cols := by
  induction cols with
  | nil => rfl
  | cons c cs ih => simp [List.mapM_cons, u64Of?_encode, ih]

/-- **The absorbed messages of the exchange read back as the proof's part.** -/
theorem bitsOf?_messages (bits : BitSumcheckProof) :
    bitsOf? (bits.columns.toList.map encode ++ bits.rounds.flatMap roundMessages) = some bits := by
  have hlen : (bits.columns.toList.map (encode : UInt64 → List UInt8)).length = 25 := by simp
  unfold bitsOf? columnsOf?
  rw [List.take_left' hlen, List.drop_left' hlen, roundsOf_messages]
  have hcols : (bits.columns.toList.map (encode : UInt64 → List UInt8)).mapM u64Of?
      = some bits.columns.toList := mapM_u64Of? _
  rw [hcols]
  dsimp only
  rw [dite_eq_left_of_eq_true (by simp)]
  obtain ⟨⟨cols, hcols'⟩, rounds⟩ := bits
  rfl

/-- **The absorbed messages of the part before round `i` read back as the columns and the rounds
up to it.** -/
theorem bitsOf?_roundMessages (bits : BitSumcheckProof) (k : ℕ) :
    bitsOf? (bits.columns.toList.map encode ++ (bits.rounds.take k).flatMap roundMessages)
      = some { columns := bits.columns, rounds := bits.rounds.take k } :=
  bitsOf?_messages { columns := bits.columns, rounds := bits.rounds.take k }

end PQZcash.Hinoki.Composition

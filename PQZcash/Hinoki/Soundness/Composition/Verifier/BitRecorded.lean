module

public import PQZcash.Hinoki.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Challenges
public import PQZcash.Hinoki.Soundness.Composition.Recorded
public import PQZcash.Hinoki.Soundness.Composition.Work
public import PQZcash.Hinoki.Soundness.Pallas

@[expose] public section

/-!
# What the transcript of the bit sumcheck records

The fourth stage's exchange (`BitSumcheck.exchange`) runs over the circuit transcript, and its
stream is a parameter: the decoded part of the proof. This file shows that the transcript
records the exchange (`PQZcash/Hinoki/Soundness/Composition/Recorded.lean`): two accepted runs
from one transcript, on two proofs and against any oracles, whose histories at the end are
comparable, read the same proof and sampled the same challenges.

* `bitFrame` is the frame: the state is the transcript, and two states agree when they are
  equal.
* `recorded_challenge` and `recorded_challenges`: a challenge, which may be sampled again, and
  a list of challenges are recorded. A challenge is not a fixed number of entries, so this goes
  by its attempts (`of_sampleOr`, `recorded_sampleOr`).
* `same_absorbAll` and `same_checkWork`: two absorbs of as many messages are the same if the
  messages are, and two proofs of work if the nonces are.
* `same_rounds` and `same_exchange`: two runs of the rounds, on as many rounds, sampled the
  same point and read the same rounds, and two runs of the exchange sampled the same challenges
  and read the same proof.

## What is proved, and what is not

The statements hold for the verifier's own steps and any oracles. Nothing here is a set or a
chance. The ties of the stage's two classes are not here. They need the exchange cut at each
challenge, which is two runs in sequence of the steps above, and they need the same of the
third stage, since the sets of the fourth take the weights that the third left.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitSumcheck (sampleOr challenge challenges absorbAll checkWork rounds exchange Challenges)

/-- **The frame of the bit sumcheck**: the state is the circuit transcript, and two states
agree when they are equal. The stream of the stage is a parameter of its steps. -/
def bitFrame : Frame Transcript where
  transcript t := t
  Agree t t' := t = t'
  transcript_eq h := h

/-- Two valid elements with the same encoding are the same. -/
theorem encode_inj {α : Type} [DelimitedCodec α] {x y : α} (hx : DelimitedCodec.Valid x)
    (hy : DelimitedCodec.Valid y) (h : encode x = encode y) : x = y := by
  have hdecode := DelimitedCodec.decode?_encode_append x [] hx
  rw [h, DelimitedCodec.decode?_encode_append y [] hy, Option.some.injEq, Prod.mk.injEq]
    at hdecode
  exact hdecode.1.symm

/-! ## A challenge -/

/-- The transcript after a sample of 16 bytes. -/
def sampled16 (t : Transcript) (bytes : Vector UInt8 16) : Transcript :=
  ⟨t.context, t.history ++ [.sampled bytes.toList]⟩

/-- **What one sample of a challenge leaves.** The transcript gets the 16 bytes of the sample.
*Either* they are an element, which is the challenge, *or* they are none, and what follows
runs from there. -/
theorem of_sampleOr {O : blake3.Tables} {otherwise : BitSumcheck.Step Fq2} {t last : Transcript}
    {c : Fq2} (h : (sampleOr otherwise).result O t = .ok (c, last)) :
    ∃ bytes : Vector UInt8 16,
      ((∃ rest, (decode? bytes.toList : Option (Fq2 × List UInt8)) = some (c, rest))
          ∧ last = sampled16 t bytes)
        ∨ ((decode? bytes.toList : Option (Fq2 × List UInt8)) = none
          ∧ otherwise.result O (sampled16 t bytes) = .ok (c, last)) := by
  rw [sampleOr] at h
  obtain ⟨⟨bytes, sampled⟩, state, hsample, hnext⟩ := Step.of_result_bind h
  rw [result_sample, Except.ok.injEq, Prod.mk.injEq] at hsample
  obtain ⟨hsample, rfl⟩ := hsample
  obtain ⟨done, state, hset, hmatch⟩ := Step.of_result_bind hnext
  have hstate : state = sampled := by
    have hset' : (Except.ok ((), sampled) : Except Transcript (Unit × Transcript))
        = .ok (done, state) := hset
    rw [Except.ok.injEq, Prod.mk.injEq] at hset'
    exact hset'.2.symm
  subst hstate
  have hstate : state = sampled16 t bytes := by
    have hfirst : ((t.sample 16).runTables O).1 = bytes := congrArg Prod.fst hsample
    have hsecond : ((t.sample 16).runTables O).2 = state := congrArg Prod.snd hsample
    rw [← hsecond, ← hfirst]
    rfl
  refine ⟨bytes, ?_⟩
  split at hmatch
  · rename_i element rest hdecode
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hmatch
    exact .inl ⟨⟨rest, by rw [hdecode, hmatch.1]⟩, by rw [← hmatch.2, hstate]⟩
  · rename_i hnone
    exact .inr ⟨hnone, hstate ▸ hmatch⟩

/-- One sample of a challenge is recorded, if what follows a sample that is no element is. -/
theorem recorded_sampleOr {otherwise : BitSumcheck.Step Fq2}
    (hother : bitFrame.Recorded otherwise) : bitFrame.Recorded (sampleOr otherwise) := by
  constructor
  · intro O t c last h
    obtain ⟨bytes, ⟨-, rfl⟩ | ⟨-, hrest⟩⟩ := of_sampleOr h
    · exact ⟨rfl, List.prefix_append _ _⟩
    · obtain ⟨hcontext, hprefix⟩ := hother.grows O _ c last hrest
      exact ⟨hcontext, (List.prefix_append _ _).trans hprefix⟩
  · rintro O O' t _ c c' last last' rfl h h' hc
    obtain ⟨bytes, hcase⟩ := of_sampleOr h
    obtain ⟨bytes', hcase'⟩ := of_sampleOr h'
    -- The two samples are the entry after the common history, so they are the same.
    have hfirst : (sampled16 t bytes).history <+: (bitFrame.transcript last).history := by
      rcases hcase with ⟨-, rfl⟩ | ⟨-, hrest⟩
      · exact List.prefix_refl _
      · exact (hother.grows O _ c last hrest).2
    have hfirst' : (sampled16 t bytes').history <+: (bitFrame.transcript last').history := by
      rcases hcase' with ⟨-, rfl⟩ | ⟨-, hrest⟩
      · exact List.prefix_refl _
      · exact (hother.grows O' _ c' last' hrest).2
    have hentries : [Transcript.Entry.sampled bytes.toList] = [.sampled bytes'.toList] :=
      (Comparable.of_prefix hfirst hfirst' hc).append_eq rfl
    have hbytes : bytes = bytes' := by
      rw [List.cons.injEq, Transcript.Entry.sampled.injEq] at hentries
      exact Vector.toList_inj.mp hentries.1
    subst hbytes
    rcases hcase with ⟨⟨rest, hdecode⟩, rfl⟩ | ⟨hnone, hrest⟩
    · rcases hcase' with ⟨⟨rest', hdecode'⟩, rfl⟩ | ⟨hnone', -⟩
      · rw [hdecode, Option.some.injEq, Prod.mk.injEq] at hdecode'
        exact ⟨hdecode'.1, rfl⟩
      · rw [hdecode] at hnone'
        exact absurd hnone' (by simp)
    · rcases hcase' with ⟨⟨rest', hdecode'⟩, -⟩ | ⟨-, hrest'⟩
      · rw [hnone] at hdecode'
        exact absurd hdecode' (by simp)
      · exact hother.same O O' _ _ c c' last last' rfl hrest hrest' hc

/-- **A challenge is recorded**, with the samples that were no element. -/
theorem recorded_challenge (attempts : ℕ) : bitFrame.Recorded (challenge attempts) := by
  induction attempts with
  | zero => exact Frame.Recorded.refuse
  | succ attempts ih => exact recorded_sampleOr ih

/-- **A list of challenges is recorded.** -/
theorem recorded_challenges (attempts count : ℕ) :
    bitFrame.Recorded (challenges attempts count) := by
  induction count with
  | zero => exact Frame.Recorded.pure _
  | succ count ih =>
    exact (recorded_challenge attempts).bind fun first =>
      ih.bind fun rest => Frame.Recorded.pure _

/-! ## Messages and proofs of work -/

/-- Absorbing messages only extends the history. -/
theorem grows_absorbAll (messages : List (List UInt8)) : bitFrame.Grows (absorbAll messages) := by
  intro O t u last h
  have hresult : (absorbAll messages).result O t = .ok ((), t.absorbAll messages) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact ⟨rfl, List.prefix_append _ _⟩

/-- **Two absorbs of as many messages absorbed the same messages**, by their histories. -/
theorem same_absorbAll {messages messages' : List (List UInt8)}
    (hlength : messages.length = messages'.length) :
    bitFrame.Same (fun _ _ => messages = messages') (absorbAll messages)
      (absorbAll messages') := by
  rintro O O' t _ u u' last last' rfl h h' hc
  have hresult : (absorbAll messages).result O t = .ok ((), t.absorbAll messages) := rfl
  have hresult' : (absorbAll messages').result O' t = .ok ((), t.absorbAll messages') := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  rw [hresult', Except.ok.injEq, Prod.mk.injEq] at h'
  rw [← h.2, ← h'.2] at hc ⊢
  have hentries : messages.map Transcript.Entry.absorbed = messages'.map .absorbed :=
    Comparable.append_eq hc (by rw [List.length_map, List.length_map, hlength])
  have hmessages : messages = messages' :=
    List.map_injective_iff.mpr (fun a b hab => by injection hab) hentries
  exact ⟨hmessages, by rw [hmessages]; rfl⟩

/-- **What an accepted proof of work leaves**: the transcript gets the 32 bytes that it
sampled, and then the nonce. -/
theorem of_checkWork {O : blake3.Tables} {nonce : UInt64} {t last : Transcript} {u : Unit}
    (h : (checkWork nonce).result O t = .ok (u, last)) :
    ∃ seed : Vector UInt8 32, last = ⟨t.context,
      t.history ++ [.sampled seed.toList, .absorbed (encodeU64 nonce.toNat)]⟩ := by
  unfold checkWork at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  obtain ⟨checked, state, hlift, hrest⟩ := Step.of_result_bind h
  have hlift' : (Except.ok ((t.checkCircuitWork nonce).runTables O, t)
      : Except Transcript (Option Transcript × Transcript)) = .ok (checked, state) := by
    rw [← hlift]
    exact (Pallas.result_lift (O := O) _ t).symm
  rw [Except.ok.injEq, Prod.mk.injEq] at hlift'
  obtain ⟨hchecked, rfl⟩ := hlift'
  cases checked with
  | some transcript =>
    have hset : (Except.ok ((), transcript) : Except Transcript (Unit × Transcript))
        = .ok (u, last) := hrest
    rw [Except.ok.injEq, Prod.mk.injEq] at hset
    obtain ⟨ht, -, -⟩ := Transcript.of_checkCircuitWork hchecked
    refine ⟨((t.sample 32).runTables O).1, ?_⟩
    rw [← hset.2, ht]
    change (⟨t.context, (t.history ++ [_]) ++ [_]⟩ : Transcript) = _
    rw [List.append_assoc]
    rfl
  | none =>
    obtain ⟨sampled, state', -, hthrow⟩ := Step.of_result_bind hrest
    exact absurd hthrow (by simp [Pallas.result_throw])

/-- A proof of work only extends the history. -/
theorem grows_checkWork (nonce : UInt64) : bitFrame.Grows (checkWork nonce) := by
  intro O t u last h
  obtain ⟨seed, rfl⟩ := of_checkWork h
  exact ⟨rfl, List.prefix_append _ _⟩

/-- **Two proofs of work were on the same nonce**, by their histories. -/
theorem same_checkWork (nonce nonce' : UInt64) :
    bitFrame.Same (fun _ _ => nonce = nonce') (checkWork nonce) (checkWork nonce') := by
  rintro O O' t _ u u' last last' rfl h h' hc
  obtain ⟨seed, rfl⟩ := of_checkWork h
  obtain ⟨seed', rfl⟩ := of_checkWork h'
  have hentries := Comparable.append_eq hc rfl
  rw [List.cons.injEq, List.cons.injEq, Transcript.Entry.sampled.injEq,
    Transcript.Entry.absorbed.injEq] at hentries
  have hseed : seed = seed' := Vector.toList_inj.mp hentries.1
  have hnonce : nonce = nonce' :=
    (afterWork_inj (t := t) (t' := t) (congrArg (fun m => t.absorb m) hentries.2.1)).2
  subst hseed hnonce
  exact ⟨rfl, rfl⟩

/-! ## The rounds and the exchange -/

/-- The rounds only extend the history. -/
theorem grows_rounds (attempts : ℕ) (proof : List BitRound) :
    bitFrame.Grows (rounds attempts proof) := by
  induction proof with
  | nil => exact Frame.Grows.pure _
  | cons round rest ih =>
    exact Frame.Grows.bind (grows_absorbAll _) fun _ =>
      Frame.Grows.bind (grows_checkWork _) fun _ =>
        Frame.Grows.bind (recorded_challenge attempts).grows fun _ =>
          Frame.Grows.bind ih fun _ => Frame.Grows.pure _

/-- **Two runs of the rounds, on as many rounds, sampled the same point and read the same
rounds**, by their histories. -/
theorem same_rounds (attempts : ℕ) :
    ∀ {proof proof' : List BitRound}, proof.length = proof'.length →
      bitFrame.Same (fun point point' => point = point' ∧ proof = proof')
        (rounds attempts proof) (rounds attempts proof')
  | [], [], _ => Frame.Same.pure ⟨rfl, rfl⟩
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | round :: rest, round' :: rest', h => by
    refine Frame.Same.bind (same_absorbAll rfl)
      (fun _ => Frame.Grows.bind (grows_checkWork _) fun _ =>
        Frame.Grows.bind (recorded_challenge attempts).grows fun _ =>
          Frame.Grows.bind (grows_rounds attempts rest) fun _ => Frame.Grows.pure _)
      (fun _ => Frame.Grows.bind (grows_checkWork _) fun _ =>
        Frame.Grows.bind (recorded_challenge attempts).grows fun _ =>
          Frame.Grows.bind (grows_rounds attempts rest') fun _ => Frame.Grows.pure _)
      fun _ _ hmessages => ?_
    rw [List.cons.injEq, List.cons.injEq] at hmessages
    have hconstant : round.constant = round'.constant :=
      encode_inj trivial trivial hmessages.1
    have hquadratic : round.quadratic = round'.quadratic :=
      encode_inj trivial trivial hmessages.2.1
    refine Frame.Same.bind (same_checkWork round.nonce round'.nonce)
      (fun _ => Frame.Grows.bind (recorded_challenge attempts).grows fun _ =>
        Frame.Grows.bind (grows_rounds attempts rest) fun _ => Frame.Grows.pure _)
      (fun _ => Frame.Grows.bind (recorded_challenge attempts).grows fun _ =>
        Frame.Grows.bind (grows_rounds attempts rest') fun _ => Frame.Grows.pure _)
      fun _ _ hnonce => ?_
    have hround : round = round' := by
      cases round
      cases round'
      simp only at hconstant hquadratic hnonce
      rw [hconstant, hquadratic, hnonce]
    refine Frame.Same.bind (recorded_challenge attempts).same
      (fun _ => Frame.Grows.bind (grows_rounds attempts rest) fun _ => Frame.Grows.pure _)
      (fun _ => Frame.Grows.bind (grows_rounds attempts rest') fun _ => Frame.Grows.pure _)
      fun first first' hfirst => ?_
    refine Frame.Same.bind (same_rounds attempts (Nat.succ.inj h))
      (fun _ => Frame.Grows.pure _) (fun _ => Frame.Grows.pure _) fun point point' hpoint => ?_
    exact Frame.Same.pure ⟨by rw [hfirst, hpoint.1], by rw [hround, hpoint.2]⟩

/-- The exchange only extends the history. -/
theorem grows_exchange (attempts columnBits logBits : ℕ) (proof : BitSumcheckProof) :
    bitFrame.Grows (exchange attempts columnBits logBits proof) := by
  unfold exchange
  split
  · exact Frame.Recorded.refuse.grows
  · refine Frame.Grows.bind (grows_absorbAll _) fun _ =>
      Frame.Grows.bind (recorded_challenges attempts 25).grows fun mixes => ?_
    split
    · exact Frame.Recorded.refuse.grows
    · exact Frame.Grows.bind (grows_rounds attempts _) fun _ => Frame.Grows.pure _

/-- A refusal never accepts. -/
theorem refuse_never {α : Type} (O : blake3.Tables) (t : Transcript) (a : α)
    (last : Transcript) : (Step.refuse : BitSumcheck.Step α).result O t ≠ .ok (a, last) := by
  rw [Step.result_refuse]
  simp

/-- If the second of two steps never accepts, they are the same for any relation. -/
theorem same_of_never_right {α α' : Type} {R : α → α' → Prop} {step : BitSumcheck.Step α}
    {step' : BitSumcheck.Step α'}
    (h : ∀ (O : blake3.Tables) (t : Transcript) (a : α') (last : Transcript),
      step'.result O t ≠ .ok (a, last)) : bitFrame.Same R step step' :=
  fun _ O' _ s' _ a' _ last' _ _ hrun' _ => absurd hrun' (h O' s' a' last')

/-- Two steps that refuse on a condition are the same, if they are when neither refuses. -/
theorem same_ite_refuse {α α' : Type} {R : α → α' → Prop} {c c' : Prop} [Decidable c]
    [Decidable c'] {body : BitSumcheck.Step α} {body' : BitSumcheck.Step α'}
    (h : ¬c → ¬c' → bitFrame.Same R body body') :
    bitFrame.Same R (if c then Step.refuse else body) (if c' then Step.refuse else body') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact Frame.Same.of_never refuse_never
  · by_cases hc' : c'
    · simp only [hc', ↓reduceIte]
      exact same_of_never_right refuse_never
    · simp only [hc, hc', ↓reduceIte]
      exact h hc hc'

/-- **Two runs of the exchange sampled the same challenges and read the same proof**, by their
histories: two accepted runs from one transcript, on two proofs and against any oracles, whose
histories at the end are comparable. -/
theorem same_exchange (attempts columnBits logBits : ℕ) (proof proof' : BitSumcheckProof) :
    bitFrame.Same (fun c c' => c = c' ∧ proof = proof')
      (exchange attempts columnBits logBits proof)
      (exchange attempts columnBits logBits proof') := by
  have hgrow : ∀ (p : BitSumcheckProof) (mixes : List Fq2),
      bitFrame.Grows (if p.rounds.length ≠ logBits then Step.refuse
        else rounds attempts p.rounds >>= fun point =>
          (Pure.pure { mixes := mixes, point := point } : BitSumcheck.Step Challenges)) := by
    intro p mixes
    split
    · exact Frame.Recorded.refuse.grows
    · exact Frame.Grows.bind (grows_rounds attempts _) fun _ => Frame.Grows.pure _
  unfold exchange
  refine same_ite_refuse fun _ _ => ?_
  refine Frame.Same.bind
    (same_absorbAll (by rw [List.length_map, List.length_map, Vector.length_toList,
      Vector.length_toList]))
    (fun _ => Frame.Grows.bind (recorded_challenges attempts 25).grows (hgrow proof))
    (fun _ => Frame.Grows.bind (recorded_challenges attempts 25).grows (hgrow proof'))
    fun _ _ hcolumns => ?_
  have hsame : proof.columns = proof'.columns :=
    Vector.toList_inj.mp
      (List.map_injective_iff.mpr (fun a b hab => encode_inj trivial trivial hab) hcolumns)
  refine Frame.Same.bind (recorded_challenges attempts 25).same (hgrow proof) (hgrow proof')
    fun mixes mixes' hmixes => ?_
  refine same_ite_refuse fun hlength hlength' => ?_
  refine Frame.Same.bind
    (same_rounds attempts ((not_not.mp hlength).trans (not_not.mp hlength').symm))
    (fun _ => Frame.Grows.pure _) (fun _ => Frame.Grows.pure _) fun point point' hpoint => ?_
  refine Frame.Same.pure ⟨by rw [hmixes, hpoint.1], ?_⟩
  cases proof
  cases proof'
  simp only at hsame hpoint
  rw [hsame, hpoint.2]

end PQZcash.Hinoki.Composition

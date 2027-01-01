module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.DecodeSwitch
public import PQZcash.Hinoki.Soundness.Composition.Replay
public import PQZcash.Hinoki.Encoding.Bitz

@[expose] public section

/-!
# A run of a lead of the sixth stage, replayed from the entries it added

A run of a lead reads bytes off the front of its stream and adds entries to the history. To
decide whether some run leaves a state, the run is replayed: against the oracles of the state's
history (`canon`), from an exchange whose stream is rebuilt from the entries.

`Plays n consume step`: from an exchange whose transcript has an ordinary context, every
accepted run of the step

* adds `n` entries to the history and keeps the width of a nonce;
* read `consume` of the entries, in that width, off the front of the stream;
* is also the run against `canon hist`, for any history `hist` that the transcript at the end is a
  start of, from the exchange with only those bytes and any rest, which it leaves with that rest.

So it is `Frame.ReplaysFrom` (`Plays.replaysFrom`) and `StreamOf.Consumes` together, with the
bytes that were read named as a function of the entries, which is computed. It passes through
`>>=` (`Plays.bind`, with `Consume.bind`), and holds of the steps of the stage: an absorb, a read,
the nonce of a block of challenges, samples, and the leads of the six families whose run asks
no oracle that the history does not answer.

The weights of the bound bits are answers of the oracle `bindingWeights`, which `canon` answers
with zeros. The leads that run that step absorb a target that depends on them, so they do not
replay in this form: they are not here.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.Encoding (bitzNonce toListLE_ofListLE_encodeU64)
open PQZcash.Hinoki.Bitz (nonceWidth)

variable {α β : Type}

/-! ## The property -/

/-- Read with `first` the bytes of the first `n` entries, and then with `next` those of the
rest, in the width of a nonce. -/
def Consume.bind (n : ℕ) (first next : Bool → List Transcript.Entry → List UInt8) :
    Bool → List Transcript.Entry → List UInt8 :=
  fun compact entries => first compact (entries.take n) ++ next compact (entries.drop n)

/-- No bytes read. -/
def Consume.none : Bool → List Transcript.Entry → List UInt8 := fun _ _ => []

/-- **A step plays back from the entries that it added.** Every accepted run adds `n` entries,
keeps the width of a nonce, and read `consume` of the entries off the front of the stream; and,
from an exchange whose transcript has an ordinary context, it is also the run against the oracles
of any history that its transcript at the end is a start of, or against any oracles that answer
the transcript as those do, from the exchange with those bytes and any rest. -/
def Plays (n : ℕ) (consume : Bool → List Transcript.Entry → List UInt8) (step : Bitz.Step α) :
    Prop :=
  ∀ (O : blake3.Tables) (e : Bitz.Exchange) (a : α) (last : Bitz.Exchange),
    step.result O e = .ok (a, last) →
      ∃ entries : List Transcript.Entry, entries.length = n ∧ Added e last entries
        ∧ last.compactWork = e.compactWork
        ∧ e.bytes = consume e.compactWork entries ++ last.bytes
        ∧ (OrdinaryContext e.transcript.context → ∀ hist : List Transcript.Entry,
          last.transcript.history <+: hist →
          ∀ O' : blake3.Tables, O' .transcript = canon hist .transcript → ∀ rest : List UInt8,
            step.result O' { e with bytes := consume e.compactWork entries ++ rest }
              = .ok (a, { last with bytes := rest }))

/-- A step that plays, with its number of entries written another way. -/
theorem Plays.of_eq {n n' : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {step : Bitz.Step α} (hn : n = n') (h : Plays n consume step) : Plays n' consume step :=
  hn ▸ h

/-- Two steps that leave the same from every exchange play alike. -/
theorem Plays.congr {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {step step' : Bitz.Step α} (h : ∀ O e, step.result O e = step'.result O e)
    (h' : Plays n consume step') : Plays n consume step := by
  intro O e a last hrun
  rw [h] at hrun
  obtain ⟨entries, hlength, hadded, hwidth, hbytes, hreplay⟩ := h' O e a last hrun
  exact ⟨entries, hlength, hadded, hwidth, hbytes, fun hctx hist hprefix O' hO' rest => by
    rw [h]; exact hreplay hctx hist hprefix O' hO' rest⟩

/-- A step that only returns plays: it adds nothing and reads nothing. -/
theorem Plays.pure (a : α) : Plays 0 Consume.none (Pure.pure a : Bitz.Step α) := by
  intro O e b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], rfl, Added.refl e, rfl, rfl, fun _ _ _ _ _ _ => rfl⟩

/-- A refusal, or a step that plays. -/
theorem Plays.refuse_or {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {b : Bitz.Step α} (c : Prop) [Decidable c] (h : Plays n consume b) :
    Plays n consume (if c then Step.refuse else b) := by
  intro O e a last hrun
  split at hrun
  · rw [Step.result_refuse] at hrun
    exact absurd hrun (by simp)
  · obtain ⟨entries, hlength, hadded, hwidth, hbytes, hreplay⟩ := h O e a last hrun
    refine ⟨entries, hlength, hadded, hwidth, hbytes, fun hctx hist hprefix O' hO' rest => ?_⟩
    rw [ite_eq_right (by assumption)]
    exact hreplay hctx hist hprefix O' hO' rest

/-- A step that plays, or a refusal. -/
theorem Plays.or_refuse {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {b : Bitz.Step α} (c : Prop) [Decidable c] (h : Plays n consume b) :
    Plays n consume (if c then b else Step.refuse) := by
  intro O e a last hrun
  split at hrun
  · obtain ⟨entries, hlength, hadded, hwidth, hbytes, hreplay⟩ := h O e a last hrun
    refine ⟨entries, hlength, hadded, hwidth, hbytes, fun hctx hist hprefix O' hO' rest => ?_⟩
    rw [ite_eq_left (by assumption)]
    exact hreplay hctx hist hprefix O' hO' rest
  · rw [Step.result_refuse] at hrun
    exact absurd hrun (by simp)

/-- **Two steps in sequence play**, if each does: the bytes of the first part of the entries,
and then those of the rest. -/
theorem Plays.bind {n m : ℕ} {first next : Bool → List Transcript.Entry → List UInt8}
    {step : Bitz.Step α} {k : α → Bitz.Step β} (hstep : Plays n first step)
    (hk : ∀ x, Plays m next (k x)) : Plays (n + m) (Consume.bind n first next) (step >>= k) := by
  intro O e b last h
  obtain ⟨x, mid, hx, hrest⟩ := Step.of_result_bind h
  obtain ⟨before, hbefore, hadded, hwidth, hbytes, hreplay⟩ := hstep O e x mid hx
  obtain ⟨after, hafter, hadded', hwidth', hbytes', hreplay'⟩ := hk x O mid b last hrest
  refine ⟨before ++ after, by rw [List.length_append, hbefore, hafter], hadded.trans hadded',
    hwidth'.trans hwidth, ?_, fun hctx hist hprefix O' hO' rest => ?_⟩
  · simp only [Consume.bind, List.take_left' hbefore, List.drop_left' hbefore]
    rw [hbytes, hbytes', hwidth, List.append_assoc]
  · simp only [Consume.bind, List.take_left' hbefore, List.drop_left' hbefore]
    have hmid : mid.transcript.history <+: hist := by
      refine List.IsPrefix.trans ?_ hprefix
      rw [hadded'.history]
      exact List.prefix_append _ _
    have hctx' : OrdinaryContext mid.transcript.context := by rw [hadded.context]; exact hctx
    rw [List.append_assoc, Step.result_bind, hreplay hctx hist hmid O' hO']
    dsimp only
    rw [← hwidth]
    exact hreplay' hctx' hist hprefix O' hO' rest

/-! ## The steps of an exchange -/

/-- The bytes of a message that was read: those of the first entry. -/
def readConsume : Bool → List Transcript.Entry → List UInt8 :=
  fun _ entries => (entries.headD (.absorbed [])).payload

/-- **A read plays**: it read the message that the transcript absorbed. -/
theorem plays_read (length : ℕ) : Plays 1 readConsume (Bitz.read length) := by
  intro O e m last h
  unfold Bitz.read at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i message rest hread
    rw [Step.result_bind] at h
    change (Step.result (Pure.pure message) O
      { e with bytes := rest, transcript := e.transcript.absorb message }) = _ at h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbytes, hlength⟩ := eq_append_of_readBytes hread
    refine ⟨[.absorbed message], rfl, ⟨rfl, rfl⟩, rfl, hbytes, fun _ hist _ O' _ rest' => ?_⟩
    show (Bitz.read length).result O' { e with bytes := message ++ rest' } = _
    unfold Bitz.read
    rw [Step.result_bind, Step.result_get]
    dsimp only
    rw [← hlength, readBytes_append]
    rfl
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- The bytes of a field element that was read. -/
def fieldConsume : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind 1 readConsume Consume.none

/-- A field element read plays. -/
theorem plays_field : Plays 1 fieldConsume Bitz.field :=
  Plays.bind (plays_read 16) fun _ => Plays.pure _

/-- **An absorb plays**: it reads nothing. -/
theorem plays_absorb (message : List UInt8) :
    Plays 1 Consume.none (RingSwitch.absorb message) := by
  have hresult : ∀ (O : blake3.Tables) (e : Bitz.Exchange), (RingSwitch.absorb message).result O e
      = .ok ((), { e with transcript := e.transcript.absorb message }) := fun _ _ => rfl
  intro O e u last h
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[.absorbed message], rfl, ⟨rfl, rfl⟩, rfl, rfl, fun _ hist _ O' _ rest => by
    rw [hresult]; rfl⟩

/-- A proof of work asks only the transcript oracle: two oracles that answer it alike pass or
fail it alike. -/
theorem runTables_checkWork_congr {O O' : blake3.Tables} (h : O .transcript = O' .transcript)
    (t : Transcript) (bits : ℕ) (nonce : UInt64) :
    (t.checkWork bits nonce).runTables O = (t.checkWork bits nonce).runTables O' := by
  have hrun : ∀ O'' : blake3.Tables, (t.checkWork bits nonce).runTables O''
      = if bits ≤ Transcript.leadingZeros 8 (O'' .transcript
          (Transcript.workQuery (O'' .transcript t.digestQuery) bits nonce))
        then some (t.absorb (encodeU64 nonce.toNat)) else none := fun _ => rfl
  rw [hrun, hrun, h]

/-- A sample asks only the transcript oracle. -/
theorem runTables_sample_congr {O O' : blake3.Tables} (h : O .transcript = O' .transcript)
    (t : Transcript) (n : ℕ) (hn : n ≤ 64) :
    (t.sample n hn).runTables O = (t.sample n hn).runTables O' := by
  have hrun : ∀ O'' : blake3.Tables, (t.sample n hn).runTables O''
      = (Vector.ofFn fun i : Fin n => (show Block from O'' .transcript (t.sampleQuery n))[i.val],
        { t with history := t.history ++ [.sampled (Vector.ofFn fun i : Fin n =>
          (show Block from O'' .transcript (t.sampleQuery n))[i.val]).toList] }) := fun _ => rfl
  rw [hrun, hrun, h]

/-- Samples ask only the transcript oracle. -/
theorem block_congr {O O' : blake3.Tables} (h : O .transcript = O' .transcript) (count : ℕ) :
    ∀ t : Transcript, blockOf O t count = blockOf O' t count
      ∧ afterBlock O t count = afterBlock O' t count := by
  induction count with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ count ih =>
    intro t
    have hs := runTables_sample_congr h t 16 (by decide)
    obtain ⟨hblock, hafter⟩ := ih ((t.sample 16).runTables O).2
    refine ⟨?_, ?_⟩
    · show fieldOfBlock (O .transcript _) :: blockOf O ((t.sample 16).runTables O).2 count
        = fieldOfBlock (O' .transcript _) :: blockOf O' ((t.sample 16).runTables O').2 count
      rw [hblock, h, hs]
    · show afterBlock O ((t.sample 16).runTables O).2 count
        = afterBlock O' ((t.sample 16).runTables O').2 count
      rw [hafter, hs]

/-- The bytes of a nonce: the absorbed nonce, in the width of the exchange. -/
def nonceConsume : Bool → List Transcript.Entry → List UInt8 :=
  fun compact entries =>
    toListLE (nonceWidth compact) (ofListLE (entries.headD (.absorbed [])).payload)

/-- **The nonce of a block of challenges plays**: it read the bytes that spell, in its width,
the nonce that the transcript absorbed; and the proof of work passes against any oracles of a
history, which answer it with zeros. -/
theorem plays_bitzNonce (bits : ℕ) : Plays 1 nonceConsume (bitzNonce bits) := by
  intro O e u last h
  unfold bitzNonce at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    rw [RingSwitch.result_lift, Except.ok.injEq, Prod.mk.injEq] at hlift
    obtain ⟨hchecked, rfl⟩ := hlift
    cases checked with
    | some t =>
      change (set _ : Bitz.Step PUnit).result O e = _ at h
      have hset : (set { e with bytes := rest, transcript := t } : Bitz.Step PUnit).result O e
          = .ok (⟨⟩, { e with bytes := rest, transcript := t }) := rfl
      rw [hset, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨ht, -, -⟩ := Transcript.of_checkWork hchecked
      obtain ⟨hbytes, hlength⟩ := eq_append_of_readBytes hread
      have hwidth : (if e.compactWork = true then 2 else 8) = nonceWidth e.compactWork := rfl
      have hle : nonce.length ≤ 8 := by
        rw [hlength, hwidth, nonceWidth]
        split <;> norm_num
      have hconsume : nonceConsume e.compactWork
          [.absorbed (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)] = nonce := by
        show toListLE (nonceWidth e.compactWork) _ = nonce
        rw [← hwidth, ← hlength]
        exact toListLE_ofListLE_encodeU64 hle
      refine ⟨[.absorbed (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)], rfl,
        ⟨by rw [ht]; rfl, by rw [ht]; rfl⟩, rfl, by rw [hconsume]; exact hbytes,
        fun _ hist _ O' hO' rest' => ?_⟩
      rw [hconsume]
      unfold bitzNonce
      rw [Step.result_bind, Step.result_get]
      dsimp only
      rw [← hlength, readBytes_append, Step.result_bind, RingSwitch.result_lift,
        runTables_checkWork_congr hO', runTables_checkWork_canon hchecked hist]
      rfl
    | none =>
      rw [RingSwitch.result_throw] at h
      exact absurd h (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **Samples replay** against the oracles of a history that the transcript after them is a
start of, from a transcript of an ordinary context. -/
theorem block_canon {O : blake3.Tables} {hist : List Transcript.Entry} (count : ℕ) :
    ∀ t : Transcript, OrdinaryContext t.context → (afterBlock O t count).history <+: hist →
      blockOf (canon hist) t count = blockOf O t count
        ∧ afterBlock (canon hist) t count = afterBlock O t count := by
  induction count with
  | zero => exact fun _ _ _ => ⟨rfl, rfl⟩
  | succ count ih =>
    intro t hctx hprefix
    have hnext : ((t.sample 16).runTables O).2.history <+: hist := by
      refine List.IsPrefix.trans ?_ hprefix
      show _ <+: (afterBlock O ((t.sample 16).runTables O).2 count).history
      rw [BitzTie.history_afterBlock]
      exact List.prefix_append _ _
    have hs : (t.sample 16).runTables (canon hist) = (t.sample 16).runTables O :=
      runTables_sample_canon (by decide) hctx rfl hnext
    have hctx' : OrdinaryContext ((t.sample 16).runTables O).2.context := hctx
    obtain ⟨hblock, hafter⟩ := ih _ hctx' (by exact hprefix)
    have hrun : ∀ O' : blake3.Tables, ((t.sample 16).runTables O').1
        = firstBytes 16 (by decide) (O' .transcript (t.sampleQuery 16)) := fun _ => rfl
    have hhead : fieldOfBlock (canon hist .transcript (t.sampleQuery 16))
        = fieldOfBlock (O .transcript (t.sampleQuery 16)) := by
      unfold fieldOfBlock
      rw [← hrun (canon hist), ← hrun O, hs]
    refine ⟨?_, ?_⟩
    · show fieldOfBlock _ :: blockOf (canon hist) ((t.sample 16).runTables (canon hist)).2 count
        = fieldOfBlock _ :: blockOf O ((t.sample 16).runTables O).2 count
      rw [hhead, hs, hblock]
    · show afterBlock (canon hist) ((t.sample 16).runTables (canon hist)).2 count
        = afterBlock O ((t.sample 16).runTables O).2 count
      rw [hs, hafter]

/-- **Samples play**: they read nothing, and replay. -/
theorem plays_fields (count : ℕ) : Plays count Consume.none (Bitz.fields count) := by
  intro O e block last h
  rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨(BitzTie.sampledBytes O e.transcript count).map .sampled, ?_,
    ⟨BitzTie.context_afterBlock O _ count, BitzTie.history_afterBlock O _ count⟩, rfl, rfl,
    fun hctx hist hprefix O' hO' rest => ?_⟩
  · rw [List.length_map, BitzTie.length_sampledBytes]
  · obtain ⟨hblock, hafter⟩ := block_canon count e.transcript hctx hprefix
    obtain ⟨hblock', hafter'⟩ := block_congr hO' count e.transcript
    rw [result_fields]
    dsimp only [Consume.none]
    rw [List.nil_append, hblock', hafter', hblock, hafter]

/-- The bytes of a block of challenges: its nonce, and none for an empty block. -/
def challengeConsume (count : ℕ) : Bool → List Transcript.Entry → List UInt8 :=
  if count = 0 then Consume.none else Consume.bind 1 nonceConsume Consume.none

/-- **A block of challenges plays.** -/
theorem plays_challenge (count : ℕ) :
    Plays (challengeEntries count) (challengeConsume count) (Bitz.challenge count) := by
  by_cases hzero : count = 0
  · have hpure : Bitz.challenge count = (Pure.pure [] : Bitz.Step (List F128)) := by
      rw [Bitz.challenge, ite_eq_left hzero]
    rw [hpure, challengeEntries, challengeConsume, ite_eq_left hzero, ite_eq_left hzero]
    exact Plays.pure _
  · rw [challengeEntries, challengeConsume, ite_eq_right hzero, ite_eq_right hzero]
    refine Plays.congr (step' := bitzNonce (arity (3 * count)) >>= fun _ =>
      Bitz.fields count) (fun O e => ?_)
      ((Plays.bind (plays_bitzNonce _) fun _ => plays_fields _).of_eq (by omega))
    unfold Bitz.challenge bitzNonce
    simp only [hzero, ↓reduceIte]
    rw [Step.result_bind, Step.result_get, Step.result_bind, Step.result_bind, Step.result_get]
    dsimp only
    cases readBytes (if e.compactWork = true then 2 else 8) e.bytes with
    | none => rfl
    | some p =>
      obtain ⟨nonce, rest⟩ := p
      simp only [Step.result_bind, RingSwitch.result_lift]
      cases (e.transcript.checkWork (arity (3 * count))
        (UInt64.ofNat (ofListLE nonce))).runTables O <;> rfl

/-- The bytes of one challenge. -/
def scalarConsume : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind 2 (challengeConsume 1) Consume.none

/-- One challenge plays. -/
theorem plays_scalar : Plays 2 scalarConsume Bitz.scalar :=
  Plays.bind ((plays_challenge 1).of_eq (by decide)) fun _ => Plays.pure _

/-- The bytes of a round: its two fields and its challenge. -/
def roundConsume : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind 1 fieldConsume (Consume.bind 1 fieldConsume (Consume.bind 2 scalarConsume
    Consume.none))

/-- A round plays. -/
theorem plays_round : Plays 4 roundConsume Bitz.round :=
  Plays.bind plays_field fun _ => Plays.bind plays_field fun _ =>
    Plays.bind plays_scalar fun _ => Plays.pure _

/-- The bytes of `count` rounds. -/
def roundsConsume : ℕ → Bool → List Transcript.Entry → List UInt8
  | 0 => Consume.none
  | count + 1 =>
    Consume.bind 4 roundConsume (Consume.bind (4 * count) (roundsConsume count) Consume.none)

/-- Rounds play. -/
theorem plays_rounds (count : ℕ) :
    Plays (4 * count) (roundsConsume count) (Bitz.rounds count) := by
  induction count with
  | zero => exact Plays.pure _
  | succ count ih =>
    exact (Plays.bind plays_round fun _ => Plays.bind ih fun _ => Plays.pure _).of_eq
      (by omega)

/-- The bytes of a layer. -/
def layerConsume (count : ℕ) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind (4 * count) (roundsConsume count) (Consume.bind 1 fieldConsume
    (Consume.bind 1 fieldConsume (Consume.bind 2 scalarConsume (Consume.bind 1 fieldConsume
      (Consume.bind 1 fieldConsume (Consume.bind 2 scalarConsume Consume.none))))))

/-- A layer plays. -/
theorem plays_layer (count : ℕ) :
    Plays (4 * count + 8) (layerConsume count) (Bitz.layer count) :=
  Plays.bind (plays_rounds count) fun _ => Plays.bind plays_field fun _ =>
    Plays.bind plays_field fun _ => Plays.bind plays_scalar fun tau =>
      Plays.refuse_or (tau = 0)
        (Plays.bind plays_field fun _ => Plays.bind plays_field fun _ =>
          Plays.bind plays_scalar fun _ => Plays.pure _)

/-- The bytes of the sumcheck over the products. -/
def binaryConsume (gates products : ℕ) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind 1 Consume.none (Consume.bind (challengeEntries (arity gates))
    (challengeConsume (arity gates)) (Consume.bind 1 fieldConsume
      (Consume.bind (4 * arity products + 8) (layerConsume (arity products))
        (Consume.bind (challengeEntries 4) (challengeConsume 4) Consume.none))))

/-- The sumcheck over the products plays. -/
theorem plays_binaryExchange (gates products : ℕ) :
    Plays (binaryEntries gates products) (binaryConsume gates products)
      (binaryExchange gates products) :=
  Plays.bind (plays_absorb _) fun _ => Plays.bind (plays_challenge _) fun _ =>
    Plays.bind plays_field fun _ => Plays.bind (plays_layer _) fun _ =>
      Plays.bind (plays_challenge 4) fun _ => Plays.pure _

/-- The bytes of what leads to the challenge of round `j`. -/
def roundLeadConsume : ℕ → Bool → List Transcript.Entry → List UInt8
  | 0 => Consume.bind 1 fieldConsume (Consume.bind 1 fieldConsume Consume.none)
  | j + 1 =>
    Consume.bind 4 roundConsume (Consume.bind (4 * j + 2) (roundLeadConsume j) Consume.none)

/-- What leads to the challenge of a round plays. -/
theorem plays_roundLead (j : ℕ) : Plays (4 * j + 2) (roundLeadConsume j) (roundLead j) := by
  induction j with
  | zero =>
    exact (Plays.bind plays_field fun _ => Plays.bind plays_field fun _ =>
      Plays.pure _).of_eq (by decide)
  | succ j ih =>
    exact (Plays.bind plays_round fun _ => Plays.bind ih fun _ => Plays.pure _).of_eq
      (by omega)

/-! ## The six leads that replay -/

/-- The bytes of what leads to a round over the products. -/
def productConsume (c : Circuit) (j : ℕ) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind 1 Consume.none (Consume.bind (challengeEntries (arity c.gates))
    (challengeConsume (arity c.gates)) (Consume.bind 1 fieldConsume
      (Consume.bind (4 * j + 2) (roundLeadConsume j) Consume.none)))

/-- The bytes of what leads to the sacrifice. -/
def tauConsume (c : Circuit) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind 1 Consume.none (Consume.bind (challengeEntries (arity c.gates))
    (challengeConsume (arity c.gates)) (Consume.bind 1 fieldConsume
      (Consume.bind (4 * arity c.products) (roundsConsume (arity c.products))
        (Consume.bind 1 fieldConsume (Consume.bind 1 fieldConsume Consume.none)))))

/-- The bytes of what leads to the join. -/
def joinConsume (c : Circuit) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind (tauEntries c) (tauConsume c) (Consume.bind 2 scalarConsume
    (Consume.bind 1 fieldConsume (Consume.bind 1 fieldConsume Consume.none)))

/-- The bytes of what leads to the block of four. -/
def fourConsume (c : Circuit) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind 1 Consume.none (Consume.bind (challengeEntries (arity c.gates))
    (challengeConsume (arity c.gates)) (Consume.bind 1 fieldConsume
      (Consume.bind (4 * arity c.products + 8) (layerConsume (arity c.products))
        Consume.none)))

/-- The bytes of what leads to the seed of the weights. -/
def seedConsume (c : Circuit) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind (binaryEntries c.gates c.products) (binaryConsume c.gates c.products)
    (Consume.bind 1 Consume.none Consume.none)

/-- The tag plays. -/
theorem plays_gatesLead : Plays 1 Consume.none (gatesLead ()) := plays_absorb _

/-- What leads to a round over the products plays. -/
theorem plays_productLead (c : Circuit) (j : ℕ) :
    Plays (productEntries c j) (productConsume c j) (productLead c j ()) :=
  Plays.bind (plays_absorb _) fun _ => Plays.bind (plays_challenge _) fun _ =>
    Plays.bind plays_field fun _ => Plays.bind (plays_roundLead j) fun _ => Plays.pure _

/-- What leads to the sacrifice plays. -/
theorem plays_tauLead (c : Circuit) : Plays (tauEntries c) (tauConsume c) (tauLead c ()) :=
  Plays.bind (plays_absorb _) fun _ => Plays.bind (plays_challenge _) fun _ =>
    Plays.bind plays_field fun _ => Plays.bind (plays_rounds _) fun _ =>
      Plays.bind plays_field fun _ => Plays.bind plays_field fun _ => Plays.pure _

/-- What leads to the join plays. -/
theorem plays_joinLead (c : Circuit) : Plays (joinEntries c) (joinConsume c) (joinLead c ()) :=
  Plays.bind (plays_tauLead c) fun _ => Plays.bind plays_scalar fun _ =>
    Plays.bind plays_field fun _ => Plays.bind plays_field fun _ => Plays.pure _

/-- What leads to the block of four plays. -/
theorem plays_fourLead (c : Circuit) : Plays (fourEntries c) (fourConsume c) (fourLead c ()) :=
  Plays.bind (plays_absorb _) fun _ => Plays.bind (plays_challenge _) fun _ =>
    Plays.bind plays_field fun _ => Plays.bind (plays_layer _) fun _ => Plays.pure _

/-- What leads to the seed of the weights plays: the sumcheck and the tag, before the seed. -/
theorem plays_seedLead (c : Circuit) : Plays (seedEntries c) (seedConsume c) (seedLead c ()) :=
  Plays.bind (plays_binaryExchange _ _) fun _ => Plays.bind (plays_absorb _) fun _ =>
    Plays.pure _

end PQZcash.Hinoki.Composition.RingSwitchTie

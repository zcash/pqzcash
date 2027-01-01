module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Binary

@[expose] public section

/-!
# The state fixes the set, for the families of the sixth stage

A class of blocks has the chance of its term if the state that a block is sampled from fixes
its set (`Blocks.Fixed`). The set of a family is a function of what the lead read and sampled.
So it is enough that the transcript which the lead leaves fixes that. This file proves it for
the nine families of the sixth stage.

## How

Every step of the stage adds a number of entries to the history of the transcript that is the
same for every run: one for a field that is read or a message that is absorbed, the nonce and
the samples for a block of challenges. And what a step returns is spelled by the entries that
it added.

* `Added e last entries`: the transcript of `last` is that of `e` with the entries after its
  history.
* `Adds n step`: every accepted run of the step adds `n` entries.
* `Spelled n steps`, for a family of steps: every accepted run of a step of the family adds `n`
  entries, and returns one function of those entries, the same for the whole family. A family
  is needed because a lead has a parameter, the claim of the BitZ reduction, of which the
  transcript absorbs the target and nothing else.
* It passes through `>>=` (`Spelled.bind`), and through a step whose result the entries do not
  spell, if what follows is spelled whatever that result is (`Spelled.bind_adds`): the weights
  of the bound bits are answers of the keyed oracle, and the transcript holds only their seed.
* The steps of the stage are spelled, and so is each lead.

`fixed_ofWork` and `fixed_ofPlain`: a family whose lead is spelled has `Blocks.Fixed`. Two runs
that leave the same transcript added the same entries, since both added as many, so their leads
returned the same. The run may start from any exchange. For a block behind a proof of work, the
state that it is sampled from fixes the transcript before the nonce (`afterWork_inj`).

## What is proved

`Blocks.Fixed` of the nine families, with no hypothesis: `fixed_gatesBlocks`,
`fixed_productBlocks`, `fixed_tauBlocks`, `fixed_joinBlocks`, `fixed_fourBlocks`,
`fixed_betaBlocks`, `fixed_roundBlocks`, `fixed_deltaBlocks`, `fixed_etaBlocks`.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.Composition.BitzTie (Runs)
open PQZcash.Hinoki.Step (asked)

variable {α β κ κ' ρ δ π : Type}

/-! ## What a step adds to the history -/

/-- **The exchange added entries to the history**: the transcript of `last` has the context of
that of `e`, and its history is that of `e` and then the entries. -/
structure Added (e last : Bitz.Exchange) (entries : List Transcript.Entry) : Prop where
  /-- The context is the same. -/
  context : last.transcript.context = e.transcript.context
  /-- The history is the one before, and then the entries. -/
  history : last.transcript.history = e.transcript.history ++ entries

/-- An exchange that stays where it is added nothing. -/
theorem Added.refl (e : Bitz.Exchange) : Added e e [] := ⟨rfl, (List.append_nil _).symm⟩

/-- Two steps in sequence add the entries of the first and then those of the second. -/
theorem Added.trans {e mid last : Bitz.Exchange} {a b : List Transcript.Entry}
    (h : Added e mid a) (h' : Added mid last b) : Added e last (a ++ b) :=
  ⟨h'.context.trans h.context, by rw [h'.history, h.history, List.append_assoc]⟩

/-- What an exchange added, for an exchange that has a given transcript. -/
theorem Added.of_transcript {e last : Bitz.Exchange} {t : Transcript}
    {entries : List Transcript.Entry} (hlast : last.transcript = t)
    (hcontext : t.context = e.transcript.context)
    (hhistory : t.history = e.transcript.history ++ entries) : Added e last entries :=
  ⟨by rw [hlast, hcontext], by rw [hlast, hhistory]⟩

/-- **A step adds `n` entries**: every accepted run of it does. -/
def Adds (n : ℕ) (step : Bitz.Step α) : Prop :=
  ∀ (O : blake3.Tables) (e : Bitz.Exchange) (a : α) (last : Bitz.Exchange),
    step.result O e = .ok (a, last) →
      ∃ entries : List Transcript.Entry, entries.length = n ∧ Added e last entries

/-- **The entries spell what the steps of a family return**: every accepted run of a step of
the family adds `n` entries, and returns one function of them, the same for every step of the
family. -/
def Spelled (n : ℕ) (steps : κ → Bitz.Step α) : Prop :=
  ∃ spell : List Transcript.Entry → α,
    ∀ (k : κ) (O : blake3.Tables) (e : Bitz.Exchange) (a : α) (last : Bitz.Exchange),
      (steps k).result O e = .ok (a, last) →
        ∃ entries : List Transcript.Entry,
          entries.length = n ∧ Added e last entries ∧ a = spell entries

/-- A step of a spelled family adds as many entries. -/
theorem Spelled.adds {n : ℕ} {steps : κ → Bitz.Step α} (h : Spelled n steps) (k : κ) :
    Adds n (steps k) := by
  obtain ⟨spell, hspell⟩ := h
  intro O e a last hrun
  obtain ⟨entries, hlength, hadded, -⟩ := hspell k O e a last hrun
  exact ⟨entries, hlength, hadded⟩

/-- A spelled family, with its number of entries written another way. -/
theorem Spelled.of_eq {n n' : ℕ} {steps : κ → Bitz.Step α} (hn : n = n')
    (h : Spelled n steps) : Spelled n' steps := hn ▸ h

/-- A step that adds entries, with their number written another way. -/
theorem Adds.of_eq {n n' : ℕ} {step : Bitz.Step α} (hn : n = n') (h : Adds n step) :
    Adds n' step := hn ▸ h

/-- A step that only returns adds nothing, and returns the same in every run. -/
theorem Spelled.pure (a : α) : Spelled 0 fun _ : κ => (Pure.pure a : Bitz.Step α) :=
  ⟨fun _ => a, fun _ O e b last h => by
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[], rfl, h.2 ▸ Added.refl e, h.1.symm⟩⟩

/-- **Two spelled families in sequence are spelled**, if the second is spelled for each result
of the first, with one number of entries. -/
theorem Spelled.bind {n m : ℕ} {a : κ → Bitz.Step α} {f : κ → α → Bitz.Step β}
    (ha : Spelled n a) (hf : ∀ x, Spelled m fun k => f k x) :
    Spelled (n + m) fun k => a k >>= f k := by
  obtain ⟨spell, hspell⟩ := ha
  choose spell' hspell' using hf
  refine ⟨fun entries => spell' (spell (entries.take n)) (entries.drop n),
    fun k O e b last hrun => ?_⟩
  obtain ⟨x, mid, hx, hrest⟩ := Step.of_result_bind hrun
  obtain ⟨first, hfirst, hadded, rfl⟩ := hspell k O e x mid hx
  obtain ⟨rest, hrestLength, hadded', rfl⟩ := hspell' _ k O mid b last hrest
  refine ⟨first ++ rest, by rw [List.length_append, hfirst, hrestLength], hadded.trans hadded',
    ?_⟩
  simp only [List.take_left' hfirst, List.drop_left' hfirst]

/-- **A step whose result is not spelled, and then a spelled family.** If the first step adds
`n` entries, and what follows is spelled as one family over the parameter and the result of the
first step, the sequence is spelled. -/
theorem Spelled.bind_adds {n m : ℕ} {a : κ → Bitz.Step α} {f : κ → α → Bitz.Step β}
    (ha : ∀ k, Adds n (a k)) (hf : Spelled m fun kx : κ × α => f kx.1 kx.2) :
    Spelled (n + m) fun k => a k >>= f k := by
  obtain ⟨spell, hspell⟩ := hf
  refine ⟨fun entries => spell (entries.drop n), fun k O e b last hrun => ?_⟩
  obtain ⟨x, mid, hx, hrest⟩ := Step.of_result_bind hrun
  obtain ⟨first, hfirst, hadded⟩ := ha k O e x mid hx
  obtain ⟨rest, hrestLength, hadded', rfl⟩ := hspell (k, x) O mid b last hrest
  refine ⟨first ++ rest, by rw [List.length_append, hfirst, hrestLength], hadded.trans hadded',
    ?_⟩
  simp only [List.drop_left' hfirst]

/-- A refusal, or a spelled family: the refusal accepts nothing. -/
theorem Spelled.refuse_or {n : ℕ} {b : κ → Bitz.Step α} (c : Prop) [Decidable c]
    (h : Spelled n b) : Spelled n fun k => if c then Step.refuse else b k := by
  obtain ⟨spell, hspell⟩ := h
  refine ⟨spell, fun k O e a last hrun => ?_⟩
  split at hrun
  · rw [Step.result_refuse] at hrun
    exact absurd hrun (by simp)
  · exact hspell k O e a last hrun

/-- A spelled family, or a refusal. -/
theorem Spelled.or_refuse {n : ℕ} {b : κ → Bitz.Step α} (c : Prop) [Decidable c]
    (h : Spelled n b) : Spelled n fun k => if c then b k else Step.refuse := by
  obtain ⟨spell, hspell⟩ := h
  refine ⟨spell, fun k O e a last hrun => ?_⟩
  split at hrun
  · exact hspell k O e a last hrun
  · rw [Step.result_refuse] at hrun
    exact absurd hrun (by simp)

/-! ## The steps of an exchange -/

/-- **A field that is read is spelled**: by the bytes that the transcript absorbed. -/
theorem spelled_field : Spelled 1 fun _ : κ => Bitz.field :=
  ⟨fun entries => Bitz.fieldOfBytes (entries.headD (.absorbed [])).payload,
    fun _ O e x last h => by
      obtain ⟨bytes, -, hx, htranscript, -⟩ :=
        BitzTie.of_field (Q := asked Bitz.field O e) ⟨h, fun _ hx => hx⟩
      exact ⟨[.absorbed bytes], rfl, Added.of_transcript htranscript rfl rfl, hx⟩⟩

/-- The number of entries of a block of `count` challenges behind its proof of work: the nonce
and the samples, and none for an empty block. -/
def challengeEntries (count : ℕ) : ℕ := if count = 0 then 0 else count + 1

/-- **A block of challenges behind its proof of work is spelled**: by the bytes of its
samples, which come after the nonce. -/
theorem spelled_challenge (count : ℕ) :
    Spelled (challengeEntries count) fun _ : κ => Bitz.challenge count := by
  by_cases hcount : count = 0
  · have hpure : (fun _ : κ => Bitz.challenge count)
        = fun _ => (Pure.pure [] : Bitz.Step (List F128)) := by
      funext _
      rw [Bitz.challenge, ite_eq_left hcount]
    rw [hpure, challengeEntries, ite_eq_left hcount]
    exact Spelled.pure []
  · rw [challengeEntries, ite_eq_right hcount]
    refine ⟨fun entries => (entries.drop 1).map fun entry => Bitz.fieldOfBytes entry.payload,
      fun _ O e block last h => ?_⟩
    obtain ⟨nonce, -, hblock, htranscript, -⟩ :=
      BitzTie.of_challenge (Q := asked (Bitz.challenge count) O e) hcount
        ⟨h, fun _ hx => hx⟩
    refine ⟨.absorbed (encodeU64 nonce.toNat)
        :: (BitzTie.sampledBytes O (afterWork e.transcript nonce) count).map .sampled, ?_,
      Added.of_transcript htranscript (BitzTie.context_afterBlock O _ count) ?_, ?_⟩
    · rw [List.length_cons, List.length_map, BitzTie.length_sampledBytes]
    · rw [BitzTie.history_afterBlock]
      simp [afterWork, Transcript.absorb]
    · rw [hblock, BitzTie.blockOf_eq_map]
      simp [Transcript.Entry.payload]

/-- One challenge behind its proof of work is spelled. -/
theorem spelled_scalar : Spelled 2 fun _ : κ => Bitz.scalar :=
  (Spelled.bind (spelled_challenge 1) fun _ => Spelled.pure _).of_eq (by decide)

/-- **A block of samples with no proof of work is spelled**: by the bytes of its samples. -/
theorem spelled_fields (count : ℕ) : Spelled count fun _ : κ => Bitz.fields count := by
  refine ⟨fun entries => entries.map fun entry => Bitz.fieldOfBytes entry.payload,
    fun _ O e block last h => ?_⟩
  rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨(BitzTie.sampledBytes O e.transcript count).map .sampled, ?_,
    Added.of_transcript (t := afterBlock O e.transcript count) (by rw [← h.2])
      (BitzTie.context_afterBlock O _ count) (BitzTie.history_afterBlock O _ count), ?_⟩
  · rw [List.length_map, BitzTie.length_sampledBytes]
  · rw [← h.1, BitzTie.blockOf_eq_map]
    simp [Transcript.Entry.payload]

/-- **An absorbed message adds one entry**, whatever the message is. -/
theorem spelled_absorb (message : κ → List UInt8) :
    Spelled 1 fun k => RingSwitch.absorb (message k) :=
  ⟨fun _ => (), fun k O e u last h => by
    have hresult : (RingSwitch.absorb (message k)).result O e
        = .ok ((), { e with transcript := e.transcript.absorb (message k) }) := rfl
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[.absorbed (message k)], rfl,
      Added.of_transcript (t := e.transcript.absorb (message k)) (by rw [← h.2]) rfl rfl, rfl⟩⟩

/-- A sampled context adds one entry. -/
theorem adds_sampleContext : Adds 1 sampleContext := by
  intro O e bytes last h
  have hresult : sampleContext.result O e
      = .ok (((e.transcript.sample 32).runTables O).1,
        { e with transcript := ((e.transcript.sample 32).runTables O).2 }) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨[.sampled ((e.transcript.sample 32).runTables O).1.toList], rfl,
    Added.of_transcript (t := ((e.transcript.sample 32).runTables O).2) (by rw [← h.2]) rfl
      (Transcript.history_sample O e.transcript 32 (by decide))⟩

/-- A computation that does not touch the exchange adds nothing. -/
theorem adds_lift (comp : Blake3Comp α) : Adds 0 (liftM comp : Bitz.Step α) := by
  intro O e a last h
  have hkept := Keeps.lift comp O e a last h
  have hresult : Step.result (liftM comp : Bitz.Step α) O e = .ok (comp.runTables O, e) := by
    show (((comp >>= fun a => (Pure.pure (Except.ok a) : Blake3Comp (Except Bitz.Exchange α)))
      >>= ExceptT.bindCont fun a =>
        (Pure.pure (a, e) : ExceptT Bitz.Exchange Blake3Comp _).run) : Blake3Comp _).runTables O
      = _
    rw [runTables_bind, runTables_bind, runTables_pure]
    rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨[], rfl, h.2 ▸ Added.refl e⟩

/-- Two steps in sequence add the entries of both. -/
theorem Adds.bind {n m : ℕ} {step : Bitz.Step α} {next : α → Bitz.Step β} (h : Adds n step)
    (hnext : ∀ a, Adds m (next a)) : Adds (n + m) (step >>= next) := by
  intro O e b last hrun
  obtain ⟨a, mid, hstep, hrest⟩ := Step.of_result_bind hrun
  obtain ⟨first, hfirst, hadded⟩ := h O e a mid hstep
  obtain ⟨rest, hrestLength, hadded'⟩ := hnext a O mid b last hrest
  exact ⟨first ++ rest, by rw [List.length_append, hfirst, hrestLength], hadded.trans hadded'⟩

/-- A step that only returns adds nothing. -/
theorem Adds.pure (a : α) : Adds 0 (Pure.pure a : Bitz.Step α) :=
  (Spelled.pure (κ := Unit) a).adds ()

/-- A round is spelled, with four entries. -/
theorem spelled_round : Spelled 4 fun _ : κ => Bitz.round :=
  Spelled.bind spelled_field fun _ => Spelled.bind spelled_field fun _ =>
    Spelled.bind spelled_scalar fun _ => Spelled.pure _

/-- Rounds are spelled, with four entries each. -/
theorem spelled_rounds (count : ℕ) : Spelled (4 * count) fun _ : κ => Bitz.rounds count := by
  induction count with
  | zero => exact Spelled.pure _
  | succ count ih =>
    exact (Spelled.bind spelled_round fun _ => Spelled.bind ih fun _ => Spelled.pure _).of_eq
      (by omega)

/-- A layer is spelled: its rounds, and eight more entries. -/
theorem spelled_layer (count : ℕ) : Spelled (4 * count + 8) fun _ : κ => Bitz.layer count :=
  Spelled.bind (spelled_rounds count) fun _ => Spelled.bind spelled_field fun _ =>
    Spelled.bind spelled_field fun _ => Spelled.bind spelled_scalar fun tau =>
      Spelled.refuse_or (tau = 0)
        (Spelled.bind spelled_field fun _ => Spelled.bind spelled_field fun _ =>
          Spelled.bind spelled_scalar fun _ => Spelled.pure _)

/-- The number of entries of the sumcheck over the products. -/
def binaryEntries (gates products : ℕ) : ℕ :=
  1 + (challengeEntries (arity gates) + (1 + (4 * arity products + 8 + (challengeEntries 4 + 0))))

/-- The sumcheck over the products is spelled. -/
theorem spelled_binaryExchange (gates products : ℕ) :
    Spelled (binaryEntries gates products) fun _ : κ => binaryExchange gates products :=
  Spelled.bind (spelled_absorb _) fun _ => Spelled.bind (spelled_challenge _) fun _ =>
    Spelled.bind spelled_field fun _ => Spelled.bind (spelled_layer _) fun _ =>
      Spelled.bind (spelled_challenge 4) fun _ => Spelled.pure _

/-- The number of entries of the weights of the bound bits: a tag and a seed, for a circuit
that is placed apart. -/
def bindingEntries (c : Circuit) : ℕ := if c.placement.isSome then 2 else 0

/-- The weights of the bound bits add their tag and their seed. Their values are not spelled:
they are answers of the keyed oracle. -/
theorem adds_bindingStep (c : Circuit) : Adds (bindingEntries c) (bindingStep c) := by
  unfold bindingStep bindingEntries
  cases c.placement with
  | none => exact (Adds.pure _).of_eq (by simp)
  | some placement =>
    have hexchange : Adds 2 (bindingExchange c.boundBits) :=
      (Adds.bind
        ((spelled_absorb (κ := Unit)
          fun _ => "Halo2 BitZ binary cell bindings v1".toUTF8.toList).adds ()) fun _ =>
        Adds.bind adds_sampleContext fun _ => Adds.bind (adds_lift _) fun _ =>
          Adds.pure _).of_eq (by decide)
    exact (Adds.bind hexchange fun _ => Adds.pure _).of_eq (by simp)

/-- The values of the trace packing are spelled, one entry each. -/
theorem spelled_traceValues (count : ℕ) : Spelled count fun _ : κ => traceValues count := by
  induction count with
  | zero => exact Spelled.pure _
  | succ count ih =>
    exact (Spelled.bind spelled_field fun value =>
      Spelled.or_refuse (traceZero value = true)
        (Spelled.bind ih fun _ => Spelled.pure _)).of_eq (by omega)

/-- What leads to the challenge of a round is spelled. -/
theorem spelled_roundLead (j : ℕ) : Spelled (4 * j + 2) fun _ : κ => roundLead j := by
  induction j with
  | zero =>
    exact (Spelled.bind spelled_field fun _ => Spelled.bind spelled_field fun _ =>
      Spelled.pure _).of_eq (by decide)
  | succ j ih =>
    exact (Spelled.bind spelled_round fun _ => Spelled.bind ih fun _ => Spelled.pure _).of_eq
      (by omega)

/-! ## The leads -/

/-- The number of entries of the first part of the stage. -/
def firstEntries (setup : Setup) : ℕ :=
  match setup.circuit with
  | none => 0
  | some c => binaryEntries c.gates c.products + (bindingEntries c + (1 + (1 + (1 + 0)) + 0))

/-- **What leads to the end of the first part is spelled**, as one family over the claims of
the BitZ reduction: the entries spell the messages of the sumcheck over the products and the
scalar of the batch. -/
theorem spelled_firstLead (setup : Setup) : Spelled (firstEntries setup) (firstLead setup) := by
  unfold firstLead firstEntries
  cases setup.circuit with
  | none => exact Spelled.pure none
  | some c =>
    exact Spelled.bind (spelled_binaryExchange _ _) fun m =>
      Spelled.bind_adds (fun _ => adds_bindingStep c)
        (Spelled.bind
          (Spelled.bind (spelled_absorb _) fun _ => Spelled.bind (spelled_absorb _) fun _ =>
            Spelled.bind (spelled_fields 1) fun _ => Spelled.pure _)
          fun _ => Spelled.pure _)

/-- What leads to a round of the opening's sumcheck is spelled. -/
theorem spelled_openingRoundLead (setup : Setup) (j : ℕ) :
    Spelled (firstEntries setup + (4 * j + 2 + 0)) (openingRoundLead setup j) :=
  Spelled.bind (spelled_firstLead setup) fun _ =>
    Spelled.bind (spelled_roundLead j) fun _ => Spelled.pure _

/-- What leads to the block of 128 weights is spelled. -/
theorem spelled_deltaLead (setup : Setup) :
    Spelled (firstEntries setup + (4 * setup.grid.logBits + (128 + 0))) (deltaLead setup) :=
  Spelled.bind (spelled_firstLead setup) fun _ => Spelled.bind (spelled_rounds _) fun _ =>
    Spelled.bind (spelled_traceValues 128) fun _ => Spelled.pure _

/-- What leads to the last scalar is spelled. -/
theorem spelled_etaLead (setup : Setup) :
    Spelled (firstEntries setup
      + (4 * setup.grid.logBits + (128 + (challengeEntries 128 + (1 + 0))))) (etaLead setup) :=
  Spelled.bind (spelled_firstLead setup) fun _ => Spelled.bind (spelled_rounds _) fun _ =>
    Spelled.bind (spelled_traceValues 128) fun _ => Spelled.bind (spelled_challenge 128) fun _ =>
      Spelled.bind spelled_field fun _ => Spelled.pure _

/-- The tag is spelled. -/
theorem spelled_gatesLead : Spelled 1 gatesLead := spelled_absorb _

/-- What leads to a round over the products is spelled. -/
theorem spelled_productLead (c : Circuit) (j : ℕ) :
    Spelled (1 + (challengeEntries (arity c.gates) + (1 + (4 * j + 2 + 0)))) (productLead c j) :=
  Spelled.bind (spelled_absorb _) fun _ => Spelled.bind (spelled_challenge _) fun _ =>
    Spelled.bind spelled_field fun _ => Spelled.bind (spelled_roundLead j) fun _ =>
      Spelled.pure _

/-- What leads to the sacrifice is spelled. -/
theorem spelled_tauLead (c : Circuit) :
    Spelled (1 + (challengeEntries (arity c.gates)
      + (1 + (4 * arity c.products + (1 + (1 + 0)))))) (tauLead c) :=
  Spelled.bind (spelled_absorb _) fun _ => Spelled.bind (spelled_challenge _) fun _ =>
    Spelled.bind spelled_field fun _ => Spelled.bind (spelled_rounds _) fun _ =>
      Spelled.bind spelled_field fun _ => Spelled.bind spelled_field fun _ => Spelled.pure _

/-- What leads to the join is spelled. -/
theorem spelled_joinLead (c : Circuit) :
    Spelled (1 + (challengeEntries (arity c.gates)
      + (1 + (4 * arity c.products + (1 + (1 + 0))))) + (2 + (1 + (1 + 0)))) (joinLead c) :=
  Spelled.bind (spelled_tauLead c) fun _ => Spelled.bind spelled_scalar fun _ =>
    Spelled.bind spelled_field fun _ => Spelled.bind spelled_field fun _ => Spelled.pure _

/-- What leads to the block of four is spelled. -/
theorem spelled_fourLead (c : Circuit) :
    Spelled (1 + (challengeEntries (arity c.gates) + (1 + (4 * arity c.products + 8 + 0))))
      (fourLead c) :=
  Spelled.bind (spelled_absorb _) fun _ => Spelled.bind (spelled_challenge _) fun _ =>
    Spelled.bind spelled_field fun _ => Spelled.bind (spelled_layer _) fun _ => Spelled.pure _

/-- What leads to the scalar of the batch is spelled, as one family over the claims of the BitZ
reduction: the entries spell the messages of the sumcheck over the products. -/
theorem spelled_betaLead (setup : Setup) (c : Circuit) :
    Spelled (binaryEntries c.gates c.products + (bindingEntries c + (1 + (1 + 0))))
      (betaLead setup c) :=
  Spelled.bind (spelled_binaryExchange _ _) fun m =>
    Spelled.bind_adds (fun _ => adds_bindingStep c)
      (Spelled.bind (spelled_absorb _) fun _ => Spelled.bind (spelled_absorb _) fun _ =>
        Spelled.pure m)

/-! ## The state fixes the set -/

/-- **Two runs of a spelled lead that leave one transcript return the same.** Both added as
many entries to their histories, so they added the same entries. -/
theorem data_eq_of_spelled {n : ℕ} {lead : π → Bitz.Step δ} (h : Spelled n lead)
    {O O' : blake3.Tables} {p p' : π} {first first' e e' : Bitz.Exchange} {d d' : δ}
    (hrun : (lead p).result O first = .ok (d, e))
    (hrun' : (lead p').result O' first' = .ok (d', e'))
    (htranscript : e.transcript = e'.transcript) : d = d' := by
  obtain ⟨spell, hspell⟩ := h
  obtain ⟨entries, hlength, hadded, rfl⟩ := hspell p O first d e hrun
  obtain ⟨entries', hlength', hadded', rfl⟩ := hspell p' O' first' d' e' hrun'
  have hhistory : first.transcript.history ++ entries
      = first'.transcript.history ++ entries' := by
    rw [← hadded.history, ← hadded'.history, htranscript]
  rw [(List.append_inj' hhistory (hlength.trans hlength'.symm)).2]

/-- **A family of blocks behind a proof of work whose lead is spelled has its sets fixed by
the state.** The state that a block is sampled from fixes the transcript before the nonce. -/
theorem fixed_ofWork {n count : ℕ} {lead : π → Bitz.Step δ} (h : Spelled n lead)
    (Mem : δ → ρ → List F128 → Prop) : (Blocks.ofWork count lead Mem).Fixed := by
  intro i j hstate r block
  have hdata : i.data = j.data :=
    data_eq_of_spelled h i.reaches j.reaches (afterWork_inj hstate).1
  show Mem i.data r block ↔ Mem j.data r block
  rw [hdata]

/-- **A family of blocks with no proof of work whose lead is spelled has its sets fixed by the
state.** -/
theorem fixed_ofPlain {n : ℕ} {lead : π → Bitz.Step δ} (h : Spelled n lead)
    (Mem : δ → ρ → List F128 → Prop) : (Blocks.ofPlain lead Mem).Fixed := by
  intro i j hstate r block
  have hdata : i.data = j.data := data_eq_of_spelled h i.reaches j.reaches hstate
  show Mem i.data r block ↔ Mem j.data r block
  rw [hdata]

/-- The state fixes the set of the point that batches the gates. -/
theorem fixed_gatesBlocks (setup : Setup) (c : Circuit) : (gatesBlocks setup c).Fixed :=
  fixed_ofWork spelled_gatesLead _

/-- The state fixes the set of a round over the products. -/
theorem fixed_productBlocks (setup : Setup) (c : Circuit) (j : ℕ) :
    (productBlocks setup c j).Fixed :=
  fixed_ofWork (spelled_productLead c j) _

/-- The state fixes the set of the sacrifice. -/
theorem fixed_tauBlocks (setup : Setup) (c : Circuit) : (tauBlocks setup c).Fixed :=
  fixed_ofWork (spelled_tauLead c) _

/-- The state fixes the set of the join. -/
theorem fixed_joinBlocks (setup : Setup) (c : Circuit) : (joinBlocks setup c).Fixed :=
  fixed_ofWork (spelled_joinLead c) _

/-- The state fixes the set of the block of four. -/
theorem fixed_fourBlocks (setup : Setup) (c : Circuit) : (fourBlocks setup c).Fixed :=
  fixed_ofWork (spelled_fourLead c) _

/-- The state fixes the set of the scalar of the batch. -/
theorem fixed_betaBlocks (setup : Setup) (c : Circuit) : (betaBlocks setup c).Fixed :=
  fixed_ofPlain (spelled_betaLead setup c) _

/-- The state fixes the set of a round of the opening's sumcheck. -/
theorem fixed_roundBlocks (setup : Setup) (j : ℕ) : (roundBlocks setup j).Fixed :=
  fixed_ofWork (spelled_openingRoundLead setup j) _

/-- The state fixes the set of the 128 weights of the trace packing. -/
theorem fixed_deltaBlocks (setup : Setup) : (deltaBlocks setup).Fixed :=
  fixed_ofWork (spelled_deltaLead setup) _

/-- The state fixes the set of the last scalar. -/
theorem fixed_etaBlocks (setup : Setup) : (etaBlocks setup).Fixed :=
  fixed_ofWork (spelled_etaLead setup) _

end PQZcash.Hinoki.Composition.RingSwitchTie

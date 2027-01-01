module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Blocks
public import PQZcash.Hinoki.Soundness.Join.RingSwitch
import all Init.Data.String.Defs

@[expose] public section

/-!
# The steps of the sixth stage, with their queries and their transcripts

A tie takes three things of the step that samples a challenge: that its queries are queries of
the run, that the transcript which it samples from is valid, and that this transcript extends
the one that the stage started with. This file gives them for the steps of the sixth stage.

* `Kept e last`: the transcript of `last` has the context of the transcript of `e`, its history
  extends that of `e`, and it is valid if that of `e` is. `Keeps step` says this of every
  accepted run of a step. It passes through `>>=` (`Keeps.bind`), and the steps of the stage
  have it: a field, a block of challenges, an absorbed message, a sampled context, the rounds,
  a layer, the sumcheck over the products, the weights of the bound bits, the batch, and the
  values of the trace packing.
* `Asks`: the steps of an accepted stage (`Join.Ran`), with the queries of those that sample a
  challenge among a list `Q`. `asks_of_ringSwitch`: an accepted stage for a key has such steps,
  with `Q` the queries of the stage.
* `firstLead` is what leads to the end of the first part of the stage: the sumcheck over the
  products, the weights of the bound bits and the scalar of the batch, for a setup with a binary
  circuit, and nothing for one without. `firstLead_of_reduces` gives its result for the steps of
  an accepted first part.
* `roundLead j` leads to the challenge of round `j` of a sumcheck's rounds, and `scalar_of_rounds`
  takes the rounds apart at that round.
* `of_traceExchange` takes the trace packing apart at its block of 128 and at its last scalar.

## What is proved

The statements above, for any oracles. Nothing here is about a set or a chance.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open Bitz (fieldBytes length_fieldBytes)
open PQZcash.Hinoki.Composition.BitzTie (Runs)
open PQZcash.Hinoki.Step (asked)

variable {α β : Type} {O : blake3.Tables} {Q : List blake3.Query}

/-! ## What a step keeps of the transcript -/

/-- **The transcript only grew**: the transcript of `last` has the context of the transcript of
`e`, its history extends that of `e`, and it is valid if that of `e` is. -/
structure Kept (e last : Bitz.Exchange) : Prop where
  /-- The context is the same. -/
  context : last.transcript.context = e.transcript.context
  /-- The history was extended. -/
  history : e.transcript.history <+: last.transcript.history
  /-- The transcript is still valid. -/
  valid : e.transcript.Valid → last.transcript.Valid

/-- An exchange keeps its own transcript. -/
theorem Kept.refl (e : Bitz.Exchange) : Kept e e := ⟨rfl, List.prefix_refl _, id⟩

/-- Two steps in sequence keep the transcript. -/
theorem Kept.trans {e mid last : Bitz.Exchange} (h : Kept e mid) (h' : Kept mid last) :
    Kept e last :=
  ⟨h'.context.trans h.context, h.history.trans h'.history, fun hv => h'.valid (h.valid hv)⟩

/-- What a transcript keeps, for an exchange that has it. -/
theorem Kept.of_transcript {e last : Bitz.Exchange} {t : Transcript}
    (hlast : last.transcript = t) (hcontext : t.context = e.transcript.context)
    (hhistory : e.transcript.history <+: t.history) (hvalid : e.transcript.Valid → t.Valid) :
    Kept e last :=
  ⟨by rw [hlast, hcontext], by rw [hlast]; exact hhistory, fun hv => by rw [hlast]; exact hvalid hv⟩

/-- **A step keeps the transcript**: every accepted run of it only extends the transcript. -/
def Keeps (step : Bitz.Step α) : Prop :=
  ∀ (O : blake3.Tables) (e : Bitz.Exchange) (a : α) (last : Bitz.Exchange),
    step.result O e = .ok (a, last) → Kept e last

/-- A step that only returns keeps the transcript. -/
theorem Keeps.pure (a : α) : Keeps (Pure.pure a : Bitz.Step α) := by
  intro O e b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact Kept.refl e

/-- A refusal keeps the transcript: it accepts nothing. -/
theorem Keeps.refuse : Keeps (Step.refuse : Bitz.Step α) := by
  intro O e b last h
  rw [Step.result_refuse] at h
  exact absurd h (by simp)

/-- Two steps in sequence keep the transcript, if each does. -/
theorem Keeps.bind {step : Bitz.Step α} {next : α → Bitz.Step β} (h : Keeps step)
    (hnext : ∀ a, Keeps (next a)) : Keeps (step >>= next) := by
  intro O e b last hrun
  obtain ⟨a, mid, hstep, hrest⟩ := Step.of_result_bind hrun
  exact (h O e a mid hstep).trans (hnext a O mid b last hrest)

/-- A choice between two steps keeps the transcript, if each does. -/
theorem Keeps.ite {c : Prop} [Decidable c] {a b : Bitz.Step α} (ha : Keeps a) (hb : Keeps b) :
    Keeps (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A computation that does not touch the exchange keeps the transcript. -/
theorem Keeps.lift (comp : Blake3Comp α) : Keeps (liftM comp : Bitz.Step α) := by
  intro O e a last h
  have hresult : Step.result (liftM comp : Bitz.Step α) O e = .ok (comp.runTables O, e) := by
    show (((comp >>= fun a => (Pure.pure (Except.ok a) : Blake3Comp (Except Bitz.Exchange α)))
      >>= ExceptT.bindCont fun a =>
        (Pure.pure (a, e) : ExceptT Bitz.Exchange Blake3Comp _).run) : Blake3Comp _).runTables O
      = _
    rw [runTables_bind, runTables_bind, runTables_pure]
    rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact Kept.refl e

/-- The result of two steps in sequence, when the first accepts. -/
theorem result_bind_of {step : Bitz.Step α} {next : α → Bitz.Step β} {e mid : Bitz.Exchange}
    {a : α} (h : step.result O e = .ok (a, mid)) :
    (step >>= next).result O e = (next a).result O mid := by
  rw [Step.result_bind, h]

/-! ## The steps of an exchange keep the transcript -/

/-- A block of samples keeps a transcript valid. -/
theorem valid_afterBlock (O : blake3.Tables) {t : Transcript} (ht : t.Valid) (count : ℕ) :
    (afterBlock O t count).Valid := by
  induction count generalizing t with
  | zero => exact ht
  | succ count ih => exact ih (ht.sample (by decide) O)

/-- A field that is read keeps the transcript. -/
theorem keeps_field : Keeps Bitz.field := by
  intro O e x last h
  obtain ⟨bytes, hlength, -, htranscript, -⟩ :=
    BitzTie.of_field (Q := asked Bitz.field O e) ⟨h, fun _ hx => hx⟩
  exact Kept.of_transcript htranscript rfl (List.prefix_append _ _)
    fun hv => hv.absorb (by rw [hlength]; norm_num)

/-- A block of challenges behind its proof of work keeps the transcript. -/
theorem keeps_challenge (count : ℕ) : Keeps (Bitz.challenge count) := by
  by_cases hcount : count = 0
  · rw [Bitz.challenge, ite_eq_left hcount]
    exact Keeps.pure _
  · intro O e block last h
    obtain ⟨nonce, -, -, htranscript, -⟩ :=
      BitzTie.of_challenge (Q := asked (Bitz.challenge count) O e) hcount
        ⟨h, fun _ hx => hx⟩
    refine Kept.of_transcript htranscript (BitzTie.context_afterBlock O _ count) ?_
      fun hv => valid_afterBlock O (valid_afterWork hv nonce) count
    rw [BitzTie.history_afterBlock]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)

/-- One challenge behind its proof of work keeps the transcript. -/
theorem keeps_scalar : Keeps Bitz.scalar :=
  Keeps.bind (keeps_challenge 1) fun _ => Keeps.pure _

/-- A block of samples with no proof of work keeps the transcript. -/
theorem keeps_fields (count : ℕ) : Keeps (Bitz.fields count) := by
  intro O e block last h
  rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at h
  refine Kept.of_transcript (t := afterBlock O e.transcript count) (by rw [← h.2])
    (BitzTie.context_afterBlock O _ count) ?_ fun hv => valid_afterBlock O hv count
  rw [BitzTie.history_afterBlock]
  exact List.prefix_append _ _

/-- An absorbed message of fewer than `2 ^ 64` bytes keeps the transcript. -/
theorem keeps_absorb {message : List UInt8} (hlength : message.length < 2 ^ 64) :
    Keeps (RingSwitch.absorb message) := by
  intro O e u last h
  have hresult : (RingSwitch.absorb message).result O e
      = .ok ((), { e with transcript := e.transcript.absorb message }) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  exact Kept.of_transcript (t := e.transcript.absorb message) (by rw [← h.2]) rfl
    (List.prefix_append _ _) fun hv => hv.absorb hlength

/-- A sampled context keeps the transcript. -/
theorem keeps_sampleContext : Keeps sampleContext := by
  intro O e bytes last h
  have hresult : sampleContext.result O e
      = .ok (((e.transcript.sample 32).runTables O).1,
        { e with transcript := ((e.transcript.sample 32).runTables O).2 }) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  refine Kept.of_transcript (t := ((e.transcript.sample 32).runTables O).2) (by rw [← h.2]) rfl
    ?_ fun hv => hv.sample (by decide) O
  rw [Transcript.history_sample]
  exact List.prefix_append _ _

/-- A round keeps the transcript. -/
theorem keeps_round : Keeps Bitz.round :=
  Keeps.bind keeps_field fun _ => Keeps.bind keeps_field fun _ =>
    Keeps.bind keeps_scalar fun _ => Keeps.pure _

/-- Rounds keep the transcript. -/
theorem keeps_rounds (count : ℕ) : Keeps (Bitz.rounds count) := by
  induction count with
  | zero => exact Keeps.pure _
  | succ count ih =>
    exact Keeps.bind keeps_round fun _ => Keeps.bind ih fun _ => Keeps.pure _

/-- A layer keeps the transcript. -/
theorem keeps_layer (count : ℕ) : Keeps (Bitz.layer count) :=
  Keeps.bind (keeps_rounds count) fun _ => Keeps.bind keeps_field fun _ =>
    Keeps.bind keeps_field fun _ => Keeps.bind keeps_scalar fun _ =>
      Keeps.ite Keeps.refuse
        (Keeps.bind keeps_field fun _ => Keeps.bind keeps_field fun _ =>
          Keeps.bind keeps_scalar fun _ => Keeps.pure _)

/-- The sumcheck over the products keeps the transcript. -/
theorem keeps_binaryExchange (gates products : ℕ) : Keeps (binaryExchange gates products) :=
  Keeps.bind (keeps_absorb (by decide +kernel)) fun _ => Keeps.bind (keeps_challenge _) fun _ =>
    Keeps.bind keeps_field fun _ => Keeps.bind (keeps_layer _) fun _ =>
      Keeps.bind (keeps_challenge 4) fun _ => Keeps.pure _

/-- The weights of the bound bits keep the transcript. -/
theorem keeps_bindingStep (c : Circuit) : Keeps (bindingStep c) := by
  unfold bindingStep
  split
  · exact Keeps.bind
      (Keeps.bind (keeps_absorb (by decide +kernel)) fun _ =>
        Keeps.bind keeps_sampleContext fun _ => Keeps.bind (Keeps.lift _) fun _ => Keeps.pure _)
      fun _ => Keeps.pure _
  · exact Keeps.pure _

/-- The batch of the two claims keeps the transcript. -/
theorem keeps_batchExchange (arithmetic binary : F128) :
    Keeps (batchExchange arithmetic binary) :=
  Keeps.bind (keeps_absorb (by rw [length_fieldBytes]; norm_num)) fun _ =>
    Keeps.bind (keeps_absorb (by rw [length_fieldBytes]; norm_num)) fun _ =>
      Keeps.bind (keeps_fields 1) fun _ => Keeps.pure _

/-- The values of the trace packing keep the transcript. -/
theorem keeps_traceValues (count : ℕ) : Keeps (traceValues count) := by
  induction count with
  | zero => exact Keeps.pure _
  | succ count ih =>
    exact Keeps.bind keeps_field fun _ =>
      Keeps.ite (Keeps.bind ih fun _ => Keeps.pure _) Keeps.refuse

/-! ## The steps of an accepted stage, with their queries -/

/-- **The steps of an accepted stage, with their queries.** The steps are those of `Join.Ran`,
and the queries of the steps that sample a challenge are among `Q`: the sumcheck over the
products, the weights of the bound bits and the batch, for a key with a binary circuit, the
rounds of the opening's sumcheck, and the trace packing. -/
structure Asks (O : blake3.Tables) (Q : List blake3.Query) (setup : Setup)
    (arithmetic : Bitz.SumClaim) (first : Bitz.Exchange) (output : Output) (s : Steps) :
    Prop where
  /-- The steps are those of an accepted stage. -/
  ran : Ran O setup arithmetic first output s
  /-- The queries of the sumcheck over the products are among `Q`. -/
  sumcheck : ∀ b, s.binary = some b →
    ∀ x ∈ asked (binaryExchange b.circuit.gates b.circuit.products) O first, x ∈ Q
  /-- The queries of the weights of the bound bits are among `Q`. -/
  weights : ∀ b, s.binary = some b →
    ∀ x ∈ asked (bindingStep b.circuit) O b.summed, x ∈ Q
  /-- The queries of the batch are among `Q`. -/
  scalar : ∀ b, s.binary = some b →
    ∀ x ∈ asked (batchExchange arithmetic.target
      (b.claim setup.masks.gkr.words).target) O b.weighed, x ∈ Q
  /-- The queries of the rounds of the opening's sumcheck are among `Q`. -/
  rounds : ∀ x ∈ asked (Bitz.rounds setup.grid.logBits) O s.batched, x ∈ Q
  /-- The queries of the trace packing are among `Q`. -/
  trace : ∀ x ∈ asked traceExchange O s.folded, x ∈ Q

/-- **An accepted first part of the stage ran its steps, with their queries.** -/
theorem reduces_of_runs {setup : Setup} {arithmetic : Bitz.SumClaim} {e last : Bitz.Exchange}
    {reduced : Reduced}
    (h : Runs (reduce (· * ·) setup (setup.answers Circuit.answer) arithmetic) O Q e reduced
      last) :
    ∃ binary, Reduces O setup arithmetic e last reduced binary
      ∧ ∀ b, binary = some b →
        Runs (binaryExchange b.circuit.gates b.circuit.products) O Q e b.messages b.summed
          ∧ Runs (bindingStep b.circuit) O Q b.summed b.weights b.weighed
          ∧ Runs (batchExchange arithmetic.target (b.claim setup.masks.gkr.words).target) O Q
            b.weighed b.beta last := by
  unfold reduce at h
  split at h
  · rename_i hnone
    obtain ⟨hresult, hlast⟩ := h.of_pure
    refine ⟨none, ⟨hnone, hlast.symm, ?_, ?_⟩, fun b hb => by cases hb⟩ <;> rw [← hresult]
  · rename_i c hsome
    obtain ⟨m, summed, hsumcheck, h⟩ := h.of_bind
    split at h
    · exact absurd h Runs.not_refuse
    · rename_i hstop
      obtain ⟨weights, weighed, hweights, h⟩ := h.of_bind
      obtain ⟨beta, after, hbeta, h⟩ := h.of_bind
      obtain ⟨hresult, hlast⟩ := h.of_pure
      -- The constant of the claim is what a pass of the verifier over the circuit gives.
      have hconstant : setup.answers Circuit.answer (.constant (projectionOf (· * ·) m))
          = c.constant (Scale.of (· * ·) (projectionOf (· * ·) m))
            (projectionOf (· * ·) m) := by
        simp [Setup.answers, hsome, Circuit.answer_eq, Circuit.answerBy]
      rw [hconstant] at hbeta hresult
      rw [hlast] at hbeta
      refine ⟨some ⟨c, m, summed, weights, weighed, beta⟩,
        ⟨hsome, Nat.le_of_not_lt hstop, hsumcheck.1, hweights.1, hbeta.1, ?_, ?_⟩, ?_⟩
      · rw [← hresult]
        rfl
      · rw [← hresult]
        rfl
      · intro b hb
        rw [Option.some.injEq] at hb
        rw [← hb]
        exact ⟨hsumcheck, hweights, hbeta⟩

/-- The queries of the stage are those of its first part, and then those of its second part
from the state that the first leaves. -/
theorem queries_run (O : blake3.Tables) (mul : F128 → F128 → F128) (setup : Setup)
    (answer : Query → F128) (frame : Vector UInt8 6) (compactWork : Bool) (proof : Proof)
    (context : Vector UInt8 32) (arithmetic : Bitz.SumClaim) :
    (run mul setup answer frame compactWork proof context arithmetic).queries O
      = asked (reduce mul setup answer arithmetic) O
          (start context proof setup.grid frame compactWork)
        ++ match (reduce mul setup answer arithmetic).result O
            (start context proof setup.grid frame compactWork) with
          | .error _ => []
          | .ok (reduced, state) =>
            asked (switch mul setup answer (dualBasis mul) reduced.batched) O state := by
  unfold run
  rw [queries_bind]
  unfold Step.result asked
  cases ((reduce mul setup answer arithmetic).run
      (start context proof setup.grid frame compactWork)).run.runTables O with
  | error stopped => rfl
  | ok first =>
    obtain ⟨reduced, state⟩ := first
    dsimp only
    rw [queries_bind]
    cases ((switch mul setup answer (dualBasis mul) reduced.batched).run state).run.runTables O
      with
    | error stopped => exact congrArg _ (List.append_nil _)
    | ok second => exact congrArg _ (List.append_nil _)

/-- **An accepted stage ran its steps, with their queries**, which are queries of the stage. -/
theorem asks_of_run {setup : Setup} {frame : Vector UInt8 6} {compactWork : Bool}
    {proof : Proof} {context : Vector UInt8 32} {arithmetic : Bitz.SumClaim} {output : Output}
    (h : (run (· * ·) setup (setup.answers Circuit.answer) frame compactWork proof context
      arithmetic).runTables O = .ok output) :
    ∃ steps, Asks O
      ((run (· * ·) setup (setup.answers Circuit.answer) frame compactWork proof context
        arithmetic).queries O)
      setup arithmetic (start context proof setup.grid frame compactWork) output steps := by
  have hqueries := queries_run O (· * ·) setup (setup.answers Circuit.answer) frame compactWork
    proof context arithmetic
  rw [runTables_run] at h
  split at h
  · exact absurd h (by simp)
  · rename_i reduced state hreduce
    split at h
    · exact absurd h (by simp)
    · rename_i switched last hswitch
      rw [Except.ok.injEq] at h
      rw [hreduce] at hqueries
      dsimp only at hqueries
      rw [hqueries]
      generalize hQ : asked (reduce (· * ·) setup (setup.answers Circuit.answer)
            arithmetic) O (start context proof setup.grid frame compactWork)
          ++ asked (switch (· * ·) setup (setup.answers Circuit.answer)
            (dualBasis (· * ·)) reduced.batched) O state = Q
      have hfirst : Runs (reduce (· * ·) setup (setup.answers Circuit.answer) arithmetic) O Q
          (start context proof setup.grid frame compactWork) reduced state :=
        ⟨hreduce, fun x hx => hQ ▸ List.mem_append_left _ hx⟩
      have hsecond : Runs (switch (· * ·) setup (setup.answers Circuit.answer)
          (dualBasis (· * ·)) reduced.batched) O Q state switched last :=
        ⟨hswitch, fun x hx => hQ ▸ List.mem_append_right _ hx⟩
      obtain ⟨binary, hbinary, hasked⟩ := reduces_of_runs hfirst
      unfold switch at hsecond
      split at hsecond
      · exact absurd hsecond Runs.not_refuse
      · obtain ⟨rounds, folded, hrounds, hsecond⟩ := hsecond.of_bind
        obtain ⟨m, traced, htrace, hsecond⟩ := hsecond.of_bind
        obtain ⟨sampled, final, hcontext, hsecond⟩ := hsecond.of_bind
        obtain ⟨hresult, hfinal⟩ := hsecond.of_pure
        have hsample := hcontext.1
        rw [hfinal] at hsample
        rw [← h, ← hresult]
        exact ⟨⟨binary, state, rounds, folded, traced, last⟩,
          ⟨hbinary, hrounds.1, htrace.1, hsample, rfl, rfl, rfl, rfl, rfl⟩,
          fun b hb => (hasked b hb).1.2, fun b hb => (hasked b hb).2.1.2,
          fun b hb => (hasked b hb).2.2.2, hrounds.2, htrace.2⟩

/-- **An accepted stage for a key ran its steps, with their queries**, which are queries of the
stage for the key. -/
theorem asks_of_ringSwitch {key : Key} {reduction : Bitz.Reduction} {proof : Proof}
    {output : Output} (h : (key.ringSwitch reduction proof).runTables O = some (.ok output)) :
    ∃ setup steps, key.ringSwitchSetup? = some setup
      ∧ Asks O ((key.ringSwitch reduction proof).queries O) setup reduction.claim
        (start reduction.exchange.context proof setup.grid key.frame key.relation.compactWork)
        output steps := by
  cases hsetup : key.ringSwitchSetup? with
  | none =>
    unfold Key.ringSwitch Key.ringSwitchUsing at h
    rw [hsetup] at h
    exact absurd h (by simp [runTables_pure])
  | some setup =>
    have hqueries : (key.ringSwitch reduction proof).queries O
        = (run (· * ·) setup (setup.answers Circuit.answer) key.frame key.relation.compactWork
          proof reduction.exchange.context reduction.claim).queries O := by
      unfold Key.ringSwitch Key.ringSwitchUsing
      rw [hsetup]
      dsimp only
      rw [queries_bind, queries_pure, List.append_nil, run_mulFast]
    rw [Key.ringSwitch, Key.runTables_ringSwitchUsing O hsetup, Option.some.injEq,
      run_mulFast] at h
    obtain ⟨steps, hasks⟩ := asks_of_run h
    exact ⟨setup, steps, rfl, hqueries ▸ hasks⟩

/-! ## What leads to the end of the first part -/

/-- **What leads to the end of the first part of the stage**: the sumcheck over the products,
the weights of the bound bits and the scalar of the batch, for a setup with a binary circuit,
and nothing for one without. It returns the messages of the sumcheck and the scalar. The batch
absorbs the target of the claim `arithmetic`, and nothing else of it goes into the steps. -/
def firstLead (setup : Setup) (arithmetic : Bitz.SumClaim) :
    Bitz.Step (Option (BinaryMessages × F128)) :=
  match setup.circuit with
  | none => Pure.pure none
  | some c =>
    binaryExchange c.gates c.products >>= fun m =>
      bindingStep c >>= fun weights =>
        batchExchange arithmetic.target
            (binaryClaim (· * ·) c setup.masks.gkr.words m
              (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m))
                (projectionOf (· * ·) m)) weights).target >>= fun beta =>
          Pure.pure (some (m, beta))

/-- What leads to the end of the first part keeps the transcript. -/
theorem keeps_firstLead (setup : Setup) (arithmetic : Bitz.SumClaim) :
    Keeps (firstLead setup arithmetic) := by
  unfold firstLead
  split
  · exact Keeps.pure _
  · exact Keeps.bind (keeps_binaryExchange _ _) fun _ => Keeps.bind (keeps_bindingStep _) fun _ =>
      Keeps.bind (keeps_batchExchange _ _) fun _ => Keeps.pure _

/-- **The first part of an accepted stage is a run of what leads to its end**, which returns the
messages of the sumcheck over the products and the scalar of the batch. -/
theorem firstLead_of_reduces {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first last : Bitz.Exchange} {reduced : Reduced} {binary : Option BinarySteps}
    (h : Reduces O setup arithmetic first last reduced binary) :
    (firstLead setup arithmetic).result O first
      = .ok (binary.map fun b => (b.messages, b.beta), last) := by
  cases binary with
  | none =>
    obtain ⟨hnone, hlast, -, -⟩ := h
    unfold firstLead
    rw [hnone, hlast]
    rfl
  | some b =>
    have hran : BinaryRan O setup arithmetic first last reduced b := h
    unfold firstLead
    rw [hran.circuit]
    exact (result_bind_of hran.sumcheck).trans
      ((result_bind_of hran.bindings).trans ((result_bind_of hran.scalar).trans rfl))

/-! ## The rounds of a sumcheck, at one round -/

/-- **The data of the lead of a round of a sumcheck**: the rounds before the round, and the two
masked fields of the round. -/
structure RoundLeadData where
  /-- The rounds before the round. -/
  before : List Bitz.Round
  /-- The masked endpoint of the round. -/
  endpoint : F128
  /-- The masked leading coefficient of the round. -/
  high : F128

/-- **What leads to the challenge of round `j`** of a sumcheck's rounds: the rounds before it,
and the two masked fields of the round. -/
def roundLead : ℕ → Bitz.Step RoundLeadData
  | 0 =>
    Bitz.field >>= fun endpoint => Bitz.field >>= fun high =>
      Pure.pure { before := [], endpoint := endpoint, high := high }
  | j + 1 =>
    Bitz.round >>= fun first => roundLead j >>= fun d =>
      Pure.pure { d with before := first :: d.before }

/-- What leads to the challenge of a round keeps the transcript. -/
theorem keeps_roundLead (j : ℕ) : Keeps (roundLead j) := by
  induction j with
  | zero => exact Keeps.bind keeps_field fun _ => Keeps.bind keeps_field fun _ => Keeps.pure _
  | succ j ih => exact Keeps.bind keeps_round fun _ => Keeps.bind ih fun _ => Keeps.pure _

/-- **The rounds of a sumcheck, at round `j`.** If the rounds run, then what leads to the
challenge of round `j` is accepted, and returns the rounds before it and its two masked fields,
and the challenge of the round is one challenge behind its proof of work, which runs after
it. -/
theorem scalar_of_rounds {count : ℕ} {e last : Bitz.Exchange} {rounds : List Bitz.Round}
    (h : Runs (Bitz.rounds count) O Q e rounds last) {j : ℕ} (hj : j < count) :
    ∃ (round : Bitz.Round) (before after : Bitz.Exchange), rounds[j]? = some round
      ∧ (roundLead j).result O e
        = .ok ({ before := rounds.take j, endpoint := round.endpoint, high := round.high },
          before)
      ∧ Runs Bitz.scalar O Q before round.challenge after := by
  induction count generalizing e rounds j last with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ count ih =>
    rw [Bitz.rounds] at h
    obtain ⟨first, mid, hround, h⟩ := h.of_bind
    obtain ⟨rest, final, hrest, h⟩ := h.of_bind
    obtain ⟨hrounds, -⟩ := h.of_pure
    rw [← hrounds]
    cases j with
    | zero =>
      rw [Bitz.round] at hround
      obtain ⟨endpoint, e₁, hendpoint, hround⟩ := hround.of_bind
      obtain ⟨high, e₂, hhigh, hround⟩ := hround.of_bind
      obtain ⟨challenge, e₃, hchallenge, hround⟩ := hround.of_bind
      obtain ⟨hfirst, -⟩ := hround.of_pure
      rw [← hfirst]
      exact ⟨_, e₂, e₃, rfl,
        (result_bind_of hendpoint.1).trans ((result_bind_of hhigh.1).trans rfl), hchallenge⟩
    | succ j =>
      obtain ⟨round, before, after, hget, hlead, hscalar⟩ := ih hrest (Nat.lt_of_succ_lt_succ hj)
      exact ⟨round, before, after, hget,
        (result_bind_of hround.1).trans ((result_bind_of hlead).trans rfl), hscalar⟩

/-! ## The trace packing, at its challenges -/

/-- **The trace packing, at its block of 128 and at its last scalar.** If the trace packing
runs, its values are read, the block of 128 challenges runs after them, the blinded combination
is read, and the last scalar runs after it. -/
theorem of_traceExchange {e last : Bitz.Exchange} {m : TraceMessages}
    (h : Runs traceExchange O Q e m last) :
    ∃ valued sampled blinded : Bitz.Exchange,
      (traceValues 128).result O e = .ok (m.values, valued)
        ∧ Runs (Bitz.challenge 128) O Q valued m.delta sampled
        ∧ Bitz.field.result O sampled = .ok (m.blinded, blinded)
        ∧ Runs Bitz.scalar O Q blinded m.eta last := by
  rw [traceExchange] at h
  obtain ⟨values, valued, hvalues, h⟩ := h.of_bind
  obtain ⟨delta, sampled, hdelta, h⟩ := h.of_bind
  obtain ⟨blinded, e₃, hblinded, h⟩ := h.of_bind
  obtain ⟨eta, e₄, heta, h⟩ := h.of_bind
  obtain ⟨hm, hlast⟩ := h.of_pure
  rw [← hm]
  rw [hlast] at heta
  exact ⟨valued, sampled, e₃, hvalues.1, hdelta, hblinded.1, heta⟩

end PQZcash.Hinoki.Composition.RingSwitchTie

module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Reads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Contexts

@[expose] public section

/-!
# The claim of the BitZ reduction, asked for from a state of the sixth stage's transcript

The sets of the sixth stage's challenges, from the scalar of the batch on, depend on the claim
that the BitZ reduction left. A tie takes a reading of that claim: a computation with the
oracles, for the log before a query and the state of the sixth stage's transcript that the
query is asked from. This file gives the reading, and proves it right.

## What the sixth stage's transcript holds

The transcript of the ring switch absorbs the header of the reduction's transcript and then
the proof's whole reduction stream (`RingSwitch.start`). The header holds the context that the
*circuit* transcript sampled, after the bit sumcheck. So a state of the sixth stage's
transcript holds all that the fifth stage's exchange starts from (`reductionStart`), and,
through the context, the inputs of the reduction (`BitzTie.inputsAt`).

It holds no challenge of the fifth stage. The challenges are the oracle's answers to the
queries of the reduction's transcript, and the sixth stage's transcript takes no sample from
that transcript: the two are tied only by the header and the stream, which both absorb. The
claim is a function of the messages of the exchange, and those are cut from the stream by
what the challenges are (the primes, and with them the lengths). So the claim is fixed by the
state and by the oracle's answers to the fifth stage's queries, and by no less.

An adversary may ask a challenge of the sixth stage before the challenges of the fifth, for
the same proof. Then the log before the sixth stage's query does not have the answers that fix
the claim. So the claim is not read from that log.

## The reading

`claimAsk` runs the fifth stage's exchange again, from the start that the state holds, against
the oracles themselves, and computes the claim from the messages that it reads. The test of a
block of the sixth stage runs it before it samples the block. The log before gives it only the
inputs of the reduction, through the one sample of the context by the circuit transcript.

* `apart_claimAsk`: the reading asks for no sample of a block of the state. It is cut at the
  first query in the state's own context (`MultiOracleComp.only`), and the exchange of the
  reduction asks none: its queries are in the context of the fp64 reduction or of the proofs of
  work (`stays_exchange`).
* `answers_claimAsk`: against the oracles of an accepted run, the reading returns the claim of
  the run, and asks only queries of the run's reduction, if the log before has the sample of
  the context and no two answers that agree in their first 32 bytes.

## What is proved

`reads_claim`: the reading is right wherever a block of the sixth stage is first touched, or
one of the eight events of two queries happened, or a context was used before it was sampled
(`BitzTie.ContextGuess`). A query that touches a block of the sixth stage holds the context, or
comes after a digest that does. So the circuit transcript's sample of the context is in the
log before it, or the context was used before it was sampled. There is no hypothesis about the
order of the fifth stage's queries and the sixth's.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join

variable {M : StageModel} {prover : Adversary}

variable {key : Key} {A : Adversary}

/-! ## The start of the fifth stage, in a state of the sixth -/

/-- The history of a transcript that extends the start of the sixth stage: the header of the
reduction's transcript, the proof's reduction stream, and what came after. -/
theorem history_of_start {context : Vector UInt8 32} {proof : Proof} {grid : Grid}
    {frame : Vector UInt8 6} {compactWork : Bool} {t : Transcript}
    (hprefix : (start context proof grid frame compactWork).transcript.history <+: t.history) :
    ∃ more : List Transcript.Entry, t.history
      = (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed
        ++ Transcript.Entry.absorbed proof.reduction :: more := by
  obtain ⟨more, hmore⟩ := hprefix
  refine ⟨more, ?_⟩
  rw [← hmore]
  change (([] : List Transcript.Entry)
    ++ (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed)
    ++ [Transcript.Entry.absorbed proof.reduction] ++ more = _
  rw [List.nil_append, List.append_assoc]
  rfl

/-- **The exchange that the fifth stage starts in, read from a state of the sixth stage's
transcript**: the reduction's transcript with the header that the state starts with, on the
stream that the state absorbed after the header. -/
def reductionStart (key : Key) (t : Transcript) : Bitz.Exchange where
  transcript :=
    ⟨.fp64Reduction, t.history.take (BitzTie.headerLength key.relation.compactWork)⟩
  bytes :=
    match t.history.drop (BitzTie.headerLength key.relation.compactWork) with
    | .absorbed stream :: _ => stream
    | _ => []
  compactWork := key.relation.compactWork

/-- **The start that a state of the sixth stage holds is the start of the fifth stage**, for a
state that extends the start of the sixth stage. -/
theorem reductionStart_eq {layout : BitzLayout} {grid : Grid} (hgrid : grid = layout.grid)
    (context : Vector UInt8 32) (proof : Proof) {t : Transcript}
    (hprefix : (start context proof grid key.frame key.relation.compactWork).transcript.history
      <+: t.history) :
    reductionStart key t = BitzTie.startOf key layout proof context := by
  subst hgrid
  obtain ⟨more, hhistory⟩ := history_of_start hprefix
  have hlength : ((Bitz.header context proof layout.grid key.frame
      key.relation.compactWork).map Transcript.Entry.absorbed).length
      = BitzTie.headerLength key.relation.compactWork := by
    rw [List.length_map, BitzTie.length_header]
  unfold reductionStart BitzTie.startOf
  rw [hhistory, List.take_left' hlength, List.drop_left' hlength]
  rfl

/-- A history that extends the start of the sixth stage starts with the context of the
reduction. -/
theorem history_cons_of_start {context : Vector UInt8 32} {proof : Proof} {grid : Grid}
    {frame : Vector UInt8 6} {compactWork : Bool} {t : Transcript}
    (hprefix : (start context proof grid frame compactWork).transcript.history <+: t.history) :
    ∃ tail : List Transcript.Entry, t.history = .absorbed context.toList :: tail := by
  obtain ⟨more, hmore⟩ := history_of_start hprefix
  obtain ⟨tail, htail⟩ := BitzTie.header_cons context proof grid frame compactWork
    (Transcript.Entry.absorbed proof.reduction :: more)
  exact ⟨tail, hmore.trans htail⟩

/-! ## The reading -/

/-- The queries that a reading for the state `t` may ask: every query but those to the
transcript oracle in the context of `t`. A sample of a block of `t` is none of them. -/
def apartFrom (t : Transcript) : blake3.Query → Bool
  | ⟨.transcript, input⟩ => decide (input.1 ≠ t.context)
  | _ => true

/-- A query that a reading for a state may ask is no sample of a block of the state. -/
theorem not_inBlock_of_apartFrom {count : ℕ} {t : Transcript} {x : blake3.Query}
    (h : apartFrom t x = true) : ¬InBlock count t x := by
  rintro ⟨blocks, -, rfl⟩
  have hne : (afterSamples t blocks).context ≠ t.context := of_decide_eq_true h
  exact hne (context_afterSamples t blocks)

/-- **The claim of the BitZ reduction, asked for from the log before a query and a state of the
sixth stage's transcript**: the claim for the messages that the fifth stage's exchange reads
from the start that the state holds, against the oracles, and for the inputs that the log gives
the state's context. The exchange is cut at the first query in the state's own context. The
claim is the empty one if the exchange is cut or refuses. -/
def claimAsk (key : Key) (P : StageParts key) (before : blake3.Log)
    (t : Transcript) : Blake3Comp Bitz.SumClaim :=
  ((((Bitz.exchange Bitz.primeAttempts P.layout
      (Bitz.fits P.layout (BitzTie.inputsAt key P.layout before t))).run
        (reductionStart key t)).run).only (apartFrom t)) >>= fun result =>
    Pure.pure (match result with
      | some (.ok (messages, _)) =>
        Bitz.claim (· * ·) (Bitz.Powers.new (· * ·)) P.layout
          (BitzTie.inputsAt key P.layout before t) messages
      | _ => ⟨0, #[], #[]⟩)

/-- **The reading of the claim asks for no sample of a block of its state.** -/
theorem apart_claimAsk (key : Key) (P : StageParts key) : Apart (claimAsk key P) := by
  intro count before t x hreach
  rcases reaches_bind hreach with h | ⟨result, h⟩
  · exact not_inBlock_of_apartFrom (of_reaches_only h)
  · exact absurd h (not_reaches_pure _ _)

/-- **The reading of the claim is right**, for the stages of an accepted run and a state of the
ring switch's transcript that extends the start of the sixth stage: against the oracles of the
run it returns the claim of the run's reduction, and it asks only queries of that reduction.
The log before has the circuit transcript's sample of the context, with the oracle's answer,
and no two answers that agree in their first 32 bytes. -/
theorem answers_claimAsk (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    {O : blake3.Tables} {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Checked O key M prover publicInputs bytes) {before : blake3.Log}
    (hsample : (⟨⟨.transcript, s.bits.transcript.sampleQuery 32⟩,
      O .transcript (s.bits.transcript.sampleQuery 32)⟩
        : Σ x : blake3.Query, blake3.range x.1) ∈ before)
    (hcollision : ¬before.HasProjCollision .transcript Transcript.half) {t : Transcript}
    (hcontext : t.context = .ringSwitch)
    (hprefix : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
      key.relation.compactWork).transcript.history <+: t.history) :
    (claimAsk key P before t).runTables O = s.reduction.claim
      ∧ ∀ x ∈ (claimAsk key P before t).queries O,
        x ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
          s.bits.transcript).queries O := by
  obtain ⟨hvalid, -, -, hleaves⟩ := BitzTie.circuit_of_run hdomain hrun
  obtain ⟨hsampled, -⟩ := BitzTie.context_of_bitzReduction P.layout_eq hrun.reduction
  have hgrid : P.setup.grid = P.layout.grid := by
    obtain ⟨layout, hlayout, hgrid, -⟩ := Key.of_ringSwitchSetup? P.setup_eq
    rw [P.layout_eq, Option.some.injEq] at hlayout
    rw [hlayout]
    exact hgrid
  -- The log has the sample of the context, so it gives the inputs of the run.
  have hholds : BitzTie.contextOf? t = some s.reduction.exchange.context := by
    obtain ⟨tail, htail⟩ := history_cons_of_start hprefix
    rw [BitzTie.contextOf?, htail]
    exact digest?_toList _
  have hinputs : BitzTie.inputsAt key P.layout before t
      = Bitz.Inputs.of P.layout.grid s.pallas.claim s.bits.terminal s.proof.bits :=
    BitzTie.inputsAt_eq hholds hvalid hsample hsampled.symm hcollision hleaves
  -- The exchange of the run, whose queries are in the contexts of the reduction.
  obtain ⟨last, hresult, hqueries⟩ := BitzTie.runs_of_bitzReduction P.layout_eq hrun.reduction
  have hapart : ∀ x ∈ (((Bitz.exchange Bitz.primeAttempts P.layout
      (Bitz.fits P.layout
        (Bitz.Inputs.of P.layout.grid s.pallas.claim s.bits.terminal s.proof.bits))).run
      (BitzTie.startOf key P.layout s.proof s.reduction.exchange.context)).run).queries O,
      apartFrom t x = true := by
    intro x hx
    obtain ⟨input, rfl, hin⟩ := (stays_exchange _ _ _ O _).1 x hx
    refine decide_eq_true ?_
    rw [hcontext]
    rcases hin with hin | hin
    · rw [hin]
      exact (by decide : Context.fp64Reduction ≠ Context.ringSwitch)
    · rw [hin]
      exact (by decide : Context.openingWork ≠ Context.ringSwitch)
  unfold claimAsk
  rw [hinputs, reductionStart_eq hgrid s.reduction.exchange.context s.proof hprefix,
    runTables_bind, queries_bind, runTables_only O hapart, queries_only O hapart]
  constructor
  · have hok : ((Bitz.exchange Bitz.primeAttempts P.layout
        (Bitz.fits P.layout
          (Bitz.Inputs.of P.layout.grid s.pallas.claim s.bits.terminal s.proof.bits))).run
        (BitzTie.startOf key P.layout s.proof s.reduction.exchange.context)).run.runTables O
        = .ok (s.reduction.exchange.messages, last) := hresult
    rw [hok]
    exact (Bitz.ProductTree.claim_of_bitzReductionWithin P.layout_eq hrun.reduction).symm
  · intro x hx
    rw [queries_pure, List.append_nil] at hx
    exact hqueries x hx

/-! ## The sample of the context is before a query that holds it -/

/-- **The circuit transcript's sample of the context is before a cut**, for the stages of an
accepted run of the game, unless the context was used before it was sampled. The log of the
game that asks for the binding points first is cut at an entry that is no query of the circuit
transcript, such that the entry or one before it holds the context of the reduction. -/
theorem sample_before_cut {O : blake3.Tables} {s : Stages} (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hguess : ¬BitzTie.ContextGuess (M.log key A O))
    {later before : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1}
    (hlog : M.log key A O = later ++ x :: before)
    (hx : ∀ input : Context × List UInt8, x.1 = ⟨.transcript, input⟩ →
      input.1 ≠ .circuitProof)
    {q : Σ x : blake3.Query, blake3.range x.1} (hq : q ∈ x :: before)
    (hholds : BitzTie.contextIn q.1 = some s.reduction.exchange.context) :
    (⟨⟨.transcript, s.bits.transcript.sampleQuery 32⟩,
      O .transcript (s.bits.transcript.sampleQuery 32)⟩
        : Σ x : blake3.Query, blake3.range x.1) ∈ before := by
  obtain ⟨-, hcircuit, -, -⟩ := BitzTie.circuit_of_run hdomain hrun
  obtain ⟨hsampled, hfirst⟩ := BitzTie.context_of_bitzReduction P.layout_eq hrun.reduction
  have hgame : (⟨.transcript, s.bits.transcript.sampleQuery 32⟩ : blake3.Query)
      ∈ (M.game key A).queries O :=
    M.mem_game key A O (BitzTie.mem_queries_verify_of_bitz hrun hfirst)
  have hentry : (⟨⟨.transcript, s.bits.transcript.sampleQuery 32⟩,
      O .transcript (s.bits.transcript.sampleQuery 32)⟩
        : Σ x : blake3.Query, blake3.range x.1) ∈ M.log key A O :=
    (M.ordered key A).mem_logFrom O (M.mem_ordered key A O hgame)
  rw [hlog] at hentry
  rcases List.mem_append.mp hentry with hl | hr
  · exfalso
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hl
    refine hguess ⟨l₁, s.bits.transcript.sampleQuery 32,
      O .transcript (s.bits.transcript.sampleQuery 32), l₂ ++ x :: before, ?_, ?_⟩
    · rw [hlog, hsplit, List.append_assoc, List.cons_append]
    · rw [← hsampled]
      exact List.mem_filterMap.mpr ⟨q, List.mem_append_right _ hq, hholds⟩
  · rcases List.mem_cons.mp hr with heq | hb
    · exact absurd hcircuit (hx _ (congrArg Sigma.fst heq).symm)
    · exact hb

/-! ## The reading is right -/

/-- **The reading of the claim is right where a block of the stage is first touched**, or one
of the events happened: the eight of two queries, and a context that was used before it was
sampled. Take the stages of an accepted run, for a key whose domain is shorter than `2 ^ 64`
bytes, and a transcript `from` of the ring switch that extends the start of the sixth stage.
Then `claimAsk` returns the claim of the run's reduction, and asks only queries of the game,
for the log before the first touch of a block of any valid transcript that extends `from`. -/
theorem reads_claim (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    {O : blake3.Tables} {s : Stages} (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    {from' : Transcript} (hcontext : from'.context = .ringSwitch)
    (hprefix : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
      key.relation.compactWork).transcript.history <+: from'.history) :
    Reads (M.ordered key A) O (claimAsk key P) from' s.reduction.claim
      ∨ ∃ B ∈ pairEvents ++ [BitzTie.ContextGuess], B (M.log key A O) := by
  by_cases hevent : ∃ B ∈ pairEvents ++ [BitzTie.ContextGuess], B (M.log key A O)
  · exact Or.inr hevent
  have hguess : ¬BitzTie.ContextGuess (M.log key A O) := fun h =>
    hevent ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩
  have hgame : ∀ z ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
      s.bits.transcript).queries O, z ∈ (M.ordered key A).queries O := fun z hz =>
    M.mem_ordered key A O
      (M.mem_game key A O (BitzTie.mem_queries_verify_of_bitz hrun hz))
  -- A cut at an entry that is not the circuit's, with the context held at it or before it.
  have hcut : ∀ {after : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1}
      {before : blake3.Log}, M.log key A O = after ++ x :: before →
      (∀ input : Context × List UInt8, x.1 = ⟨.transcript, input⟩ →
        input.1 ≠ .circuitProof) →
      ∀ {q : Σ x : blake3.Query, blake3.range x.1}, q ∈ x :: before →
      BitzTie.contextIn q.1 = some s.reduction.exchange.context →
      ∀ {t : Transcript}, t.context = .ringSwitch →
      (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork).transcript.history <+: t.history →
      Answers (M.ordered key A) O (claimAsk key P before t) s.reduction.claim := by
    intro after x before hlog hx q hq hholds t ht htprefix
    have hsample := sample_before_cut P hdomain hrun hguess hlog hx hq hholds
    have hcollision : ¬before.HasProjCollision .transcript Transcript.half := by
      rintro ⟨a, b, r, r', hne, hf, ha, hb⟩
      refine hevent ⟨_, List.mem_append_left _ List.mem_cons_self, a, b, r, r', hne, hf, ?_, ?_⟩
      · rw [hlog]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
      · rw [hlog]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    obtain ⟨hresult, hqueries⟩ := answers_claimAsk P hdomain hrun hsample hcollision ht htprefix
    exact ⟨hresult, fun z hz => hgame z (hqueries z hz)⟩
  have hring : Context.ringSwitch ≠ Context.circuitProof := by decide
  refine Or.inl ⟨fun t nonce count ht htcontext htprefix after x before hlog htouch => ?_,
    fun u count hu hucontext huprefix after x before hlog hx => ?_⟩
  · have hstate : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork).transcript.history <+: (afterWork t nonce).history :=
      (hprefix.trans htprefix).trans (List.prefix_append _ _)
    rcases htouch with ⟨blocks, -, hquery⟩ | ⟨digest, hdigest, hquery⟩
    · -- The block is first touched by one of its samples, which holds the context.
      obtain ⟨tail, htail⟩ := history_cons_of_start
        (t := afterSamples (afterWork t nonce) blocks)
        (hstate.trans (by rw [history_afterSamples]; exact List.prefix_append _ _))
      refine hcut hlog (BitzTie.not_circuit hquery ?_) List.mem_cons_self
        (by rw [hquery]; exact BitzTie.contextIn_sampleQuery htail 16)
        (htcontext.trans hcontext) hstate
      change (afterSamples (afterWork t nonce) blocks).context ≠ _
      rw [context_afterSamples]
      change t.context ≠ _
      rw [htcontext, hcontext]
      exact hring
    · -- The block is first touched by the work for its digest, which the log has.
      obtain ⟨tail, htail⟩ := history_cons_of_start (hprefix.trans htprefix)
      exact hcut hlog
        (BitzTie.not_circuit hquery (by decide : Context.openingWork ≠ Context.circuitProof))
        (List.mem_cons_of_mem _ hdigest) (BitzTie.contextIn_digestQuery htail)
        (htcontext.trans hcontext) hstate
  · obtain ⟨blocks, -, hquery⟩ := hx
    obtain ⟨tail, htail⟩ := history_cons_of_start (t := afterSamples u blocks)
      ((hprefix.trans huprefix).trans
        (by rw [history_afterSamples]; exact List.prefix_append _ _))
    refine hcut hlog (BitzTie.not_circuit hquery ?_) List.mem_cons_self
      (by rw [hquery]; exact BitzTie.contextIn_sampleQuery htail 16)
      (hucontext.trans hcontext) (hprefix.trans huprefix)
    change (afterSamples u blocks).context ≠ _
    rw [context_afterSamples, hucontext, hcontext]
    exact hring

end PQZcash.Hinoki.Composition.RingSwitchTie

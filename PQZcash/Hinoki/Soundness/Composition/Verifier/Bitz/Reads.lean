module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Context
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.InputsAt
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Stage
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Reading

@[expose] public section

/-!
# The reading of the fifth stage

The ties of the BitZ reduction take a reading of the log before a challenge is first touched:
the bits and the masks of the committed message, and the inputs of the reduction
(`BitzReads`). This file gives the reading and proves that it is right, so that the ties of the
stage take no hypothesis about it.

* `bitzReading M key P before s` reads the bits and the masks from the message of the log
  (`M.read`), and the inputs from the circuit state that the log has the sample of the
  state's context from (`inputsAt`).
* `StageModel.Stable` supplies the message at a transcript query once a sample or
  digest has exposed the proof's commitment. This includes queries after the sample
  that fixed the context. For the original opening, `message_of_sample_before`
  also covers cuts at other kinds of query.
* `reading_at_cut`: for the stages of an accepted run, cut the log at an entry that is no query
  of the circuit transcript, such that the entry or one before it holds the context of the
  reduction. The sample of that context from the circuit transcript is in the log before the
  cut, *or* the context was used before it was sampled (`ContextGuess`). So at such a cut, with
  none of the events, the reading is that of the run (`runReading`).
* `bitzReads`: `BitzReads` for `bitzReading`, with `ContextGuess` for the one event beyond the
  eight. A block that is first touched by one of its samples, a block that is first touched by
  the work for its digest, and the primes are three cuts of that kind.
* `bitzStageWays`: the ties of the fifth stage for the verifier's theorem, with no hypothesis
  about the reading.

## What is proved, and what is not

Proved: `bitzStageWays`, for a key whose domain is shorter than `2 ^ 64` bytes, which is what
makes the circuit transcript valid. That the game asks for the binding points before a digest
is not used: at a cut by a proof of work, the points are before the sample of the context,
which is before the cut.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompElliptic.Fields.Pasta (PallasBaseField)
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {M : StageModel} {scales : ℕ}

variable {key : Key} {A : Adversary}

/-! ## The message before a cut -/

/-- **The message before a cut that is after a sample.** Take a sample of the game from a
valid state that holds the proof's commitment, and cut the log of the game that asks for the
binding points first at any entry after that sample's. Then, for any state that holds the
proof's commitment, *either* the message that the log before the cut gives is the message of
the whole log, *or* one of the eight events of two queries holds of the log. -/
theorem message_of_sample_before {O : blake3.Tables} {policy : Beep.Policy}
    (hpolicy : key.policy? = some policy) {bytes : List UInt8} {proof : Proof}
    (hdecode : key.decodeProof? bytes = some proof) {c : Transcript} (hc : c.Valid) {len : ℕ}
    (hlen : len < 2 ^ 64) (hholds : HoldsProof proof c)
    (hx : (⟨.transcript, c.sampleQuery len⟩ : blake3.Query) ∈ (game scales key A).queries O)
    {later before : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1}
    (hlog : (pointsFirst scales key A).logFrom O [] = later ++ x :: before)
    (hmem : (⟨⟨.transcript, c.sampleQuery len⟩, O .transcript (c.sampleQuery len)⟩
      : Σ x : blake3.Query, blake3.range x.1) ∈ before)
    {s : Transcript} (hs : HoldsProof proof s) :
    messageAt scales key before s
        = Beep.Join.messageOfBytes scales key ((pointsFirst scales key A).logFrom O []) bytes
      ∨ ∃ B ∈ pairEvents, B ((pointsFirst scales key A).logFrom O []) := by
  obtain ⟨mid, older, hbefore⟩ := List.append_of_mem hmem
  have hlog' : (pointsFirst scales key A).logFrom O []
      = (later ++ x :: mid)
        ++ ⟨⟨.transcript, c.sampleQuery len⟩, O .transcript (c.sampleQuery len)⟩ :: older := by
    rw [hlog, hbefore, List.append_assoc, List.cons_append]
  have hanswers := ((pointsFirst scales key A).logFrom_spec O (log := []) fun _ he => by cases
      he).2.2
  rw [hlog'] at hanswers
  have hevents : Beep.Join.Unstable O older ((later ++ x :: mid)
      ++ [(⟨⟨.transcript, c.sampleQuery len⟩, O .transcript (c.sampleQuery len)⟩
        : Σ x : blake3.Query, blake3.range x.1)]) proof.root →
      ∃ B ∈ pairEvents, B ((pointsFirst scales key A).logFrom O []) := fun hunstable => by
    rw [hlog']
    exact events_of_unstable hc hlen hholds hanswers hunstable
  rcases messageAt_eq_or_unstable hpolicy hdecode hc hlen hholds hx hlog' with
    hwhole | hunstable
  swap
  · exact Or.inr (hevents hunstable)
  have hpoints := bindingPoints_before hpolicy hc hlen hholds hx hlog'
  have hold : ∀ e ∈ older, O e.1.1 e.1.2 = e.2 := fun e he =>
    hanswers e (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  have hnew : ∀ e ∈ mid
      ++ [(⟨⟨.transcript, c.sampleQuery len⟩, O .transcript (c.sampleQuery len)⟩
        : Σ x : blake3.Query, blake3.range x.1)], O e.1.1 e.1.2 = e.2 := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact hanswers e (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_of_mem _ he)))
    · rw [List.mem_singleton.mp he]
  have holder : Beep.Join.pointsOf policy older proof.root proof.mixerSeed
      = ((Beep.bindingPoints policy
        (Beep.Join.seededClaim proof.root proof.mixerSeed)).runTables O).points :=
    Beep.Join.pointsOf_eq hold policy (Beep.Join.seededClaim proof.root proof.mixerSeed)
      hpoints
  have hboth : Beep.Join.pointsOf policy
        ((mid ++ [(⟨⟨.transcript, c.sampleQuery len⟩, O .transcript (c.sampleQuery len)⟩
          : Σ x : blake3.Query, blake3.range x.1)]) ++ older) proof.root proof.mixerSeed
      = ((Beep.bindingPoints policy
        (Beep.Join.seededClaim proof.root proof.mixerSeed)).runTables O).points :=
    Beep.Join.pointsOf_eq (fun e he => (List.mem_append.mp he).elim (hnew e) (hold e)) policy
      (Beep.Join.seededClaim proof.root proof.mixerSeed) fun z hz => by
        rw [List.keys_append]
        exact List.mem_append_right _ (hpoints z hz)
  have hsplit : before = (mid
      ++ [(⟨⟨.transcript, c.sampleQuery len⟩, O .transcript (c.sampleQuery len)⟩
        : Σ x : blake3.Query, blake3.range x.1)]) ++ older := by
    rw [hbefore, List.append_assoc, List.singleton_append]
  have hstep : messageAt scales key before s = messageAt scales key older c
      ∨ Beep.Join.Unstable O older (mid
        ++ [(⟨⟨.transcript, c.sampleQuery len⟩, O .transcript (c.sampleQuery len)⟩
          : Σ x : blake3.Query, blake3.range x.1)]) proof.root := by
    rw [messageAt_eq hpolicy hs, messageAt_eq hpolicy hholds, hsplit, Beep.Join.messageOfLog,
      Beep.Join.messageOfLog, holder, hboth]
    exact Beep.Join.messageOf_append_or_unstable O hold hnew policy proof.root proof.mixerSeed
      _ proof.bindingValues
  rcases hstep with hstep | hunstable
  · exact Or.inl (hstep.trans hwhole)
  · refine Or.inr (hevents (hunstable.mono fun z hz => ?_))
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hz ⊢
    tauto

/-! ## The context of the reduction's transcript -/

/-- **The context of an accepted reduction is the circuit transcript's sample**: the first 32
bytes of the answer to the sample of 32 bytes from the circuit transcript, which is a query of
the reduction. -/
theorem context_of_bitzReduction {O : blake3.Tables} {layout : BitzLayout}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {reduction : Bitz.Reduction} (hlayout : key.bitz? = some layout)
    (h : (key.bitzReduction pallas terminal proof circuit).runTables O
      = some (.ok reduction)) :
    reduction.exchange.context = Transcript.half (O .transcript (circuit.sampleQuery 32))
      ∧ (⟨.transcript, circuit.sampleQuery 32⟩ : blake3.Query)
        ∈ (key.bitzReduction pallas terminal proof circuit).queries O := by
  constructor
  · rw [Key.bitzReduction, Key.runTables_bitzReductionWithin O hlayout,
      Bitz.runTables_runExchange] at h
    rw [← sample_half]
    generalize (circuit.sample 32).runTables O = first at h
    obtain ⟨context, sampled⟩ := first
    dsimp only at h ⊢
    split at h
    · simp only [Except.map, Option.some.injEq, Except.ok.injEq] at h
      rw [← h]
    · exact absurd h (by simp [Except.map])
  · unfold Key.bitzReduction Key.bitzReductionWithin Key.bitzReductionUsing
    rw [hlayout]
    dsimp only
    rw [queries_bind, queries_pure, List.append_nil]
    unfold Bitz.runExchange
    rw [queries_bind]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)

/-- A state of the reduction's transcript, after its start, holds the header. -/
theorem state_of_prefix {layout : BitzLayout} {proof : Proof} {context : Digest}
    {state : Transcript} (hcontext : state.context = .fp64Reduction)
    (hprefix : (startOf key layout proof context).transcript.history <+: state.history) :
    ∃ rest : List Transcript.Entry, state = ⟨.fp64Reduction,
      (Bitz.header context proof layout.grid key.frame key.relation.compactWork).map .absorbed
        ++ rest⟩ := by
  obtain ⟨more, hmore⟩ := hprefix
  exact ⟨more, transcript_eq hcontext hmore.symm⟩

/-- The header of the reduction's transcript starts with the context. -/
theorem header_cons (context : Digest) (proof : Proof) (grid : Grid) (frame : Vector UInt8 6)
    (compact : Bool) (rest : List Transcript.Entry) :
    ∃ tail : List Transcript.Entry,
      (Bitz.header context proof grid frame compact).map Transcript.Entry.absorbed ++ rest
        = .absorbed context.toList :: tail :=
  ⟨_, rfl⟩

/-- A query that is a query to the transcript oracle in another context than the circuit's is
no query in the circuit's context. -/
theorem not_circuit {x : blake3.Query} {input₀ : Context × List UInt8}
    (h₀ : x = ⟨.transcript, input₀⟩) (hne : input₀.1 ≠ .circuitProof) :
    ∀ input : Context × List UInt8, x = ⟨.transcript, input⟩ → input.1 ≠ .circuitProof := by
  intro input h
  have hsame : input₀ = input := eq_of_heq (Sigma.mk.inj (h₀.symm.trans h)).2
  rw [← hsame]
  exact hne

/-! ## The reading -/

/-- **The reading of the fifth stage**, from the log before a query and a state of the
reduction's transcript: the bits and the masks of the message that the log gives the state's
commitment, and the inputs of the reduction for the circuit state that the log has the sample
of the state's context from. -/
def bitzReading (M : StageModel) (key : Key) (P : StageParts key) (before : blake3.Log)
    (s : Transcript) : Reading where
  bit := P.bits (M.read key before s)
  masks := RingSwitch.Packing.masksOf P.layout.endWord
    (RingSwitch.Packing.wordOf (M.read key before s))
  inputs := inputsAt key P.layout before s

/-- **The reading at a cut is that of the run.** Take the stages of an accepted run of the
game, for a key whose domain is shorter than `2 ^ 64` bytes, and suppose that none of the
events of two queries holds of the log of the game that asks for the binding points first.
Cut that log at an entry that is no query of the circuit transcript, such that the entry or
one before it holds the context of the reduction. Then for a state of the reduction's
transcript after its start, the reading of the log before the cut is the reading of the run:
the sample of the context is before the cut, so the message is that of the whole log and the
inputs are those of the run. -/
theorem reading_at_cut {O : blake3.Tables} {s : Stages} (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hevent : ¬∃ B ∈ pairEvents ++ [ContextGuess], B ((M.ordered key A).logFrom O []))
    {later before : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1}
    (hlog : (M.ordered key A).logFrom O [] = later ++ x :: before)
    (he : x.1.1 = .transcript)
    (hx : ∀ input : Context × List UInt8, x.1 = ⟨.transcript, input⟩ →
      input.1 ≠ .circuitProof)
    {q : Σ x : blake3.Query, blake3.range x.1} (hq : q ∈ x :: before)
    (hholds : contextIn q.1 = some s.reduction.exchange.context) {state : Transcript}
    (hcontext : state.context = .fp64Reduction)
    (hprefix : (startOf key P.layout s.proof s.reduction.exchange.context).transcript.history
      <+: state.history) :
    bitzReading M key P before state = runReading M key A P O s := by
  obtain ⟨hvalid, hcircuit, hstart, hleaves⟩ := circuit_of_run hdomain hrun
  obtain ⟨hsampled, hfirst⟩ := context_of_bitzReduction P.layout_eq hrun.reduction
  have hgame : (⟨.transcript, s.bits.transcript.sampleQuery 32⟩ : blake3.Query)
      ∈ (M.game key A).queries O :=
    M.mem_game key A O (mem_queries_verify_of_bitz hrun hfirst)
  have hentry := (M.ordered key A).mem_logFrom O (M.mem_ordered key A O hgame)
  -- The sample of the context is before the cut, or the context was used before it.
  have hbefore : (⟨⟨.transcript, s.bits.transcript.sampleQuery 32⟩,
      O .transcript (s.bits.transcript.sampleQuery 32)⟩
        : Σ x : blake3.Query, blake3.range x.1) ∈ before := by
    rw [hlog] at hentry
    rcases List.mem_append.mp hentry with hl | hr
    · exfalso
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hl
      refine hevent ⟨ContextGuess, List.mem_append_right _ (List.mem_singleton_self _), l₁,
        s.bits.transcript.sampleQuery 32, O .transcript (s.bits.transcript.sampleQuery 32),
        l₂ ++ x :: before, ?_, ?_⟩
      · rw [hlog, hsplit, List.append_assoc, List.cons_append]
      · rw [← hsampled]
        exact List.mem_filterMap.mpr ⟨q, List.mem_append_right _ hq, hholds⟩
    · rcases List.mem_cons.mp hr with heq | hb
      · exact absurd hcircuit (hx _ (congrArg Sigma.fst heq).symm)
      · exact hb
  have hcollision : ¬before.HasProjCollision .transcript Transcript.half := by
    rintro ⟨a, b, r, r', hne, hf, ha, hb⟩
    refine hevent ⟨_, List.mem_append_left _ List.mem_cons_self, a, b, r, r', hne, hf, ?_, ?_⟩
    · rw [hlog]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
    · rw [hlog]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  -- The message.
  obtain ⟨rest, hstate⟩ := state_of_prefix hcontext hprefix
  have hs : HoldsProof s.proof state := by
    rw [hstate]
    exact holdsProof_bitz (Or.inl rfl) _ _ _ _ _ rest
  obtain ⟨more, hmore⟩ := hstart
  have hholdsCircuit : HoldsProof s.proof s.bits.transcript := by
    have h := holdsProof_circuit hrun.starts more
    rwa [show (⟨.circuitProof, s.start.history ++ more⟩ : Transcript) = s.bits.transcript from
      transcript_eq hcircuit.symm hmore] at h
  have hmessage : M.read key before state = M.message key A O :=
    (hrun.stable hvalid hholdsCircuit (.inl ⟨32, by norm_num, rfl⟩) hlog he
      (List.mem_cons_of_mem _ hbefore) hs).resolve_right fun ⟨B, hB, hbad⟩ =>
        hevent ⟨B, List.mem_append_left _ hB, hbad⟩
  -- The inputs.
  have hholdsContext : contextOf? state = some s.reduction.exchange.context := by
    obtain ⟨tail, htail⟩ := header_cons s.reduction.exchange.context s.proof P.layout.grid
      key.frame key.relation.compactWork rest
    rw [hstate, contextOf?]
    dsimp only
    rw [htail]
    exact digest?_toList _
  have hinputs := inputsAt_eq (layout := P.layout) hholdsContext hvalid hbefore hsampled.symm
    hcollision hleaves
  unfold bitzReading runReading readingOf
  rw [hmessage, hinputs]

/-! ## The reading is right -/

/-- A history that starts with the history at the start of the reduction starts with the
context. -/
theorem history_cons_of_prefix {layout : BitzLayout} {proof : Proof} {context : Digest}
    {history : List Transcript.Entry}
    (hprefix : (startOf key layout proof context).transcript.history <+: history) :
    ∃ tail : List Transcript.Entry, history = .absorbed context.toList :: tail := by
  obtain ⟨more, hmore⟩ := hprefix
  obtain ⟨tail, htail⟩ := header_cons context proof layout.grid key.frame
    key.relation.compactWork more
  exact ⟨tail, hmore.symm.trans htail⟩

/-- **The reading of the fifth stage is right, or an event of two queries happened.**
`BitzReads` holds of `bitzReading`, for a key whose domain is shorter than `2 ^ 64` bytes, with
the one event `ContextGuess` beyond the eight. A block that is first touched by one of its
samples, a block that is first touched by the work for its digest, and the primes are each a
cut whose query, or the digest before it, holds the context of the reduction. -/
theorem bitzReads (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    BitzReads M key A P (bitzReading M key P) [ContextGuess] where
  blocks := fun O s hrun => by
    by_cases hevent : ∃ B ∈ pairEvents ++ [ContextGuess], B (M.log key A O)
    · exact Or.inr hevent
    refine Or.inl fun t k count hcontext hprefix _ later x before hlog htouch => ?_
    have hstate : (startOf key P.layout s.proof s.reduction.exchange.context).transcript.history
        <+: (afterWork t k).history := hprefix.trans (List.prefix_append _ _)
    rcases htouch with ⟨blocks, -, hquery⟩ | ⟨digest, hdigest, hquery⟩
    · -- The block is first touched by one of its samples, which holds the context.
      obtain ⟨tail, htail⟩ := history_cons_of_prefix
        (history := (afterSamples (afterWork t k) blocks).history)
        (hstate.trans (by rw [history_afterSamples]; exact List.prefix_append _ _))
      refine reading_at_cut P hdomain hrun hevent hlog (by rw [hquery]) (not_circuit hquery ?_)
        List.mem_cons_self (by rw [hquery]; exact contextIn_sampleQuery htail 16) hcontext hstate
      change (afterSamples (afterWork t k) blocks).context ≠ _
      rw [context_afterSamples]
      change t.context ≠ _
      rw [hcontext]
      exact (by decide : Context.fp64Reduction ≠ Context.circuitProof)
    · -- The block is first touched by the work for its digest, which the log has.
      obtain ⟨tail, htail⟩ := history_cons_of_prefix (history := t.history) hprefix
      exact reading_at_cut P hdomain hrun hevent hlog (by rw [hquery])
        (not_circuit hquery (by decide : Context.openingWork ≠ Context.circuitProof))
        (List.mem_cons_of_mem _ hdigest) (contextIn_digestQuery htail) hcontext hstate
  primes := fun O s hrun => by
    by_cases hevent : ∃ B ∈ pairEvents ++ [ContextGuess], B (M.log key A O)
    · exact Or.inr hevent
    refine Or.inl fun t hcontext hprefix _ _ later x before hlog hx _ => ?_
    obtain ⟨more, -, hquery⟩ := hx
    obtain ⟨tail, htail⟩ := history_cons_of_prefix (history := t.history ++ more)
      (hprefix.trans (List.prefix_append _ _))
    refine reading_at_cut P hdomain hrun hevent hlog (by rw [hquery]) (not_circuit hquery ?_)
      List.mem_cons_self (by rw [hquery]; exact contextIn_sampleQuery htail 8) hcontext hprefix
    change t.context ≠ _
    rw [hcontext]
    exact (by decide : Context.fp64Reduction ≠ Context.circuitProof)

/-- **The ties of the fifth stage, for the verifier's theorem**, for a key whose domain is
shorter than `2 ^ 64` bytes: `bitzTies` at the reading `bitzReading`, with the event of a
context that is used before it is sampled. Every class of the stage is tied, and the reading
is proved. -/
noncomputable def bitzStageWays (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A P.counts.bitz (StageModel.bitzWrongOf M key A P) :=
  bitzTies P (bitzReading M key P) [ContextGuess]
    (fun B hB _ hq => by
      rw [List.mem_singleton.mp hB]
      exact contextGuess_le hq)
    (bitzReads P hdomain)

/-- The ways of the fifth stage's ties charge a query of the stage `Counts.bitzError` together,
and any other query nothing. -/
theorem bitzStageWays_charged (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitzStageWays (M := M) (A := A) P hdomain).ChargedBy .fp64Reduction
      P.counts.bitzError :=
  bitzTies_charged P (bitzReading M key P) [ContextGuess] _ (bitzReads P hdomain)

noncomputable def bitzStageTies (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P) :=
  (bitzStageWays (M := .original scales) (A := A) P.toStageParts hdomain).original P

theorem bitzStageTies_charged (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitzStageTies (scales := scales) (A := A) P hdomain).ChargedBy .fp64Reduction P.counts.bitzError :=
  bitzStageWays_charged (M := .original scales) (A := A) P.toStageParts hdomain

end PQZcash.Hinoki.Composition.BitzTie

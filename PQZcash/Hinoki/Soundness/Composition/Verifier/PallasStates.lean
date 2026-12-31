module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitSumcheck

@[expose] public section

/-!
# The states of the third stage's exchange

A challenge of the masked Pallas exchange is sampled from a state of the circuit transcript
(`pallasChallenge_state`, `pallasGrind_state`). This file has what the classes of the
exchange's challenges share: the queries of the exchange, and the datum that a state fixes.

* `mem_queries_game_of_reduce`: a query of the exchange of an accepted run is a query of the
  game.
* `pallasStart_recorded`: the transcript that the exchange starts with fixes the public inputs,
  the verifier's start and the batch of the equations.
* `PallasAt key step k s d` says that the datum `d` is at the state `s`: against some oracles,
  from an accepted start of the verifier, the part `step` of the exchange accepted and returned
  the result of `d`, with the batch and the forms of `d`, and `s` is the transcript that it
  left, with `k` more entries. A state has one datum (`PallasAt.unique`) when the transcript
  records the part (`Frame.Recorded`).
* `pallasSets` are the sets of a state, for a reading of the bits of the committed message
  from the log before: the elements in the set that `S` gives the bits and the datum at the
  state. `pallasWay` is their class, and `pallasWay_le` its chance when a set has at most `n`
  elements.
* `state_of_pallas`: a state of the exchange of an accepted run is valid and holds the proof's
  commitment.
* `pallas_breaks`: in an accepted run, a challenge in the set of its datum, for the bits of
  the committed message of the run, makes the log bad in the class, or one of the eight events
  of two queries happened.
* `pallasState_breaks` is the same for a set that the bits of the message fix, without a
  datum.

## What is proved, and what is not

Proved, for every part of the exchange that the transcript records. Not here: the parts
themselves, and that a challenge of the stage's lemma is the one that such a state gives. Each
class has a file for those.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange)

variable {M : StageModel} {prover : Adversary}

/-! ## The queries of the exchange -/

/-- A query of the exchange of the third stage is a query of the stage. -/
theorem mem_queries_pallasReduction_of_asked {key : Key} {O : blake3.Tables}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript} {x : blake3.Query}
    (hx : x ∈ asked (Pallas.reduce key.relation
        ((key.relation.batch publicInputs t).runTables O).1) O
      (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)) :
    x ∈ (key.pallasReduction publicInputs proof t).queries O := by
  unfold Key.pallasReduction
  rw [queries_bind]
  dsimp only
  rw [queries_bind]
  exact List.mem_append_right _ (List.mem_append_left _ hx)

/-- **A query of the exchange of an accepted run is a query of the game.** -/
theorem mem_queries_game_of_reduce {key : Key} {A : Adversary} {O : blake3.Tables}
    {s : Stages} (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {x : blake3.Query}
    (hx : x ∈ asked (Pallas.reduce key.relation
        ((key.relation.batch (A.runTables O).1 s.start).runTables O).1) O
      (Pallas.startOf key s.proof
        ((key.relation.batch (A.runTables O).1 s.start).runTables O).2)) :
    x ∈ (M.game key A).queries O := by
  refine M.mem_game key A O ?_
  rw [hrun.queries_verify]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_queries_pallasReduction_of_asked hx)))))

/-! ## The start of the exchange -/

/-- The transcript that the exchange starts with has the context of the verifier's start, and
a history that starts with that one's. -/
theorem grows_startOf (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (start : Transcript) :
    (Pallas.startOf key proof
        ((key.relation.batch publicInputs start).runTables O).2).transcript.context
      = start.context
      ∧ start.history <+: (Pallas.startOf key proof
        ((key.relation.batch publicInputs start).runTables O).2).transcript.history := by
  constructor
  · change (Transcript.absorb _ _).context = _
    rw [transcript_batch]
    exact context_afterChallenges _ _
  · change _ <+: (Transcript.absorb _ _).history
    rw [transcript_batch, Transcript.history_absorb, history_afterChallenges, List.append_assoc]
    exact List.prefix_append _ _

/-- **The transcript that the exchange starts with fixes the batch.** Take two accepted starts
of the verifier for one key, against any oracles and on any proofs. If the histories of the
transcripts that the third stage's exchange starts with are prefixes of one list, then the
public inputs, the verifier's start and the batch of the equations are the same. -/
theorem pallasStart_recorded {key : Key} {O O' : blake3.Tables}
    {publicInputs publicInputs' : List (List Fp)} {proof proof' : Proof}
    {start start' : Transcript}
    (hstart : (Verifier.start key.header publicInputs proof).runTables O = some start)
    (hstart' : (Verifier.start key.header publicInputs' proof').runTables O' = some start')
    {whole : List Transcript.Entry}
    (h : (Pallas.startOf key proof
      ((key.relation.batch publicInputs start).runTables O).2).transcript.history <+: whole)
    (h' : (Pallas.startOf key proof'
      ((key.relation.batch publicInputs' start').runTables O').2).transcript.history
        <+: whole) :
    publicInputs = publicInputs' ∧ start = start'
      ∧ (key.relation.batch publicInputs start).runTables O
        = (key.relation.batch publicInputs' start').runTables O' := by
  have hbatch : (afterChallenges start
      (challengeBlocks O start (arity key.relation.equations.size))).history <+: whole := by
    rw [← transcript_batch O key.relation publicInputs start]
    exact (List.prefix_append _ _).trans h
  have hbatch' : (afterChallenges start'
      (challengeBlocks O' start' (arity key.relation.equations.size))).history <+: whole := by
    rw [← transcript_batch O' key.relation publicInputs' start']
    exact (List.prefix_append _ _).trans h'
  have hfirst : start.history <+: whole := by
    refine List.IsPrefix.trans ?_ hbatch
    rw [history_afterChallenges]
    exact List.prefix_append _ _
  have hfirst' : start'.history <+: whole := by
    refine List.IsPrefix.trans ?_ hbatch'
    rw [history_afterChallenges]
    exact List.prefix_append _ _
  obtain ⟨rfl, rfl⟩ := start_eq_of_prefixes hstart hstart' hfirst hfirst'
  have hblocks := blocks_eq_of_prefixes
    ((length_challengeBlocks O start _).trans (length_challengeBlocks O' start _).symm)
    hbatch hbatch'
  exact ⟨rfl, rfl, batch_eq_of_blocks key.relation publicInputs start hblocks⟩

/-! ## The datum at a state -/

/-- What the set of a challenge of the exchange depends on, besides the committed message: the
batch of the equations, what the part of the exchange before the challenge returned, and the
forms that it collected. -/
structure PallasData (α : Type) where
  /-- The batch of the equations. -/
  batch : Pallas.Batch
  /-- What the part of the exchange before the challenge returned. -/
  result : α
  /-- The forms that have to be zero, as the part of the exchange left them. -/
  checks : Array Pallas.Affine

/-- **The datum `d` is at the state `s`**: against some oracles, from an accepted start of the
verifier on some public inputs and some proof, the part `step` of the third stage's exchange
accepted, for the batch of the equations of `d`, and returned the result and left the forms of
`d`, and `s` is the transcript that it left with `k` more entries. -/
def PallasAt {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ)
    (s : Transcript) (d : PallasData α) : Prop :=
  ∃ (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof) (start : Transcript)
    (mid : Exchange) (entries : List Transcript.Entry),
    (Verifier.start key.header publicInputs proof).runTables O = some start
      ∧ (step ((key.relation.batch publicInputs start).runTables O).1).result O
          (Pallas.startOf key proof ((key.relation.batch publicInputs start).runTables O).2)
        = .ok (d.result, mid)
      ∧ entries.length = k
      ∧ s = ⟨mid.transcript.context, mid.transcript.history ++ entries⟩
      ∧ d.batch = ((key.relation.batch publicInputs start).runTables O).1
      ∧ d.checks = mid.checks

/-- **A state has one datum**, for a part of the exchange that the transcript records: the
transcript fixes the batch of the equations, and then what the part read and sampled. -/
theorem PallasAt.unique {α : Type} {key : Key} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ} {s : Transcript}
    {d d' : PallasData α} (h : PallasAt key step k s d) (h' : PallasAt key step k s d') :
    d = d' := by
  obtain ⟨O, publicInputs, proof, start, mid, entries, hstart, hrun, hlength, rfl, hbatch,
    hchecks⟩ := h
  obtain ⟨O', publicInputs', proof', start', mid', entries', hstart', hrun', hlength', hstate,
    hbatch', hchecks'⟩ := h'
  have hhistory : mid.transcript.history ++ entries = mid'.transcript.history ++ entries' :=
    congrArg Transcript.history hstate
  have hsame : mid.transcript.history = mid'.transcript.history :=
    (List.append_inj' hhistory (hlength.trans hlength'.symm)).1
  have hmid : (pallasFrame.transcript mid).history <+: mid.transcript.history :=
    List.prefix_refl _
  have hmid' : (pallasFrame.transcript mid').history <+: mid.transcript.history := by
    rw [hsame]
    exact List.prefix_refl _
  obtain ⟨rfl, rfl, hsameBatch⟩ := pallasStart_recorded hstart hstart'
    (((hstep _).grows O _ _ mid hrun).2.trans hmid)
    (((hstep _).grows O' _ _ mid' hrun').2.trans hmid')
  rw [← hsameBatch] at hrun' hbatch'
  have hagree : pallasFrame.Agree
      (Pallas.startOf key proof ((key.relation.batch publicInputs start).runTables O).2)
      (Pallas.startOf key proof' ((key.relation.batch publicInputs start).runTables O).2) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hresult, hends⟩ := (hstep _).same.of_prefixes hagree hrun hrun' hmid hmid'
  obtain ⟨batch, result, checks⟩ := d
  obtain ⟨batch', result', checks'⟩ := d'
  dsimp only at hbatch hchecks hbatch' hchecks' hresult
  rw [hbatch, hbatch', hchecks, hchecks', hresult, hends.2.2.2.2]

/-! ## The sets and the class of a part of the exchange -/

/-- **The sets of a challenge of the exchange**, for the state that it is sampled from and the
log before its query: the elements in the set that `S` gives the datum at the state and the
bits that `bits` reads from the log and the state. -/
def pallasSets {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ)
    (S : (ℕ → Bool) → PallasData α → Set Fp) (bits : blake3.Log → Transcript → ℕ → Bool)
    (log : blake3.Log) (s : Transcript) : Set Fp :=
  {c | ∃ d : PallasData α, PallasAt key step k s d ∧ c ∈ S (bits log s) d}

/-- The sets of a challenge of the exchange have at most `n` elements, if the transcript
records the part before it and the set of a datum at a state has at most `n`. -/
theorem ncard_pallasSets_le {α : Type} {key : Key} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ}
    {S : (ℕ → Bool) → PallasData α → Set Fp} {n : ℕ}
    (hcard : ∀ bits s d, PallasAt key step k s d → (S bits d).ncard ≤ n)
    (bits : blake3.Log → Transcript → ℕ → Bool) (log : blake3.Log) (s : Transcript) :
    (pallasSets key step k S bits log s).ncard ≤ n :=
  ncard_setOf_exists_le (P := PallasAt key step k s)
    (fun d d' h h' => by rw [PallasAt.unique hstep h h']) fun d hd => hcard _ s d hd

/-- **The class of a challenge of the exchange**, with sets of at most `n` elements. -/
def pallasWay {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ)
    (S : (ℕ → Bool) → PallasData α → Set Fp) (bits : blake3.Log → Transcript → ℕ → Bool)
    (n : ℕ) : Way :=
  Way.ofPallasStates (pallasSets key step k S bits) n

/-- **The chance of a class of the exchange.** If the transcript records the part before the
challenge, and the set of a datum at a state has at most `n` elements, a computation with
`q i` queries to each oracle `i` goes wrong that way with probability at most the number of
its queries times the term `Term.pallas n`. -/
theorem pallasWay_le {α β : Type} {key : Key} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ}
    {S : (ℕ → Bool) → PallasData α → Set Fp} {n : ℕ}
    (hcard : ∀ bits s d, PallasAt key step k s d → (S bits d).ncard ≤ n)
    (bits : blake3.Log → Transcript → ℕ → Bool) {G : Blake3Comp β} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (pallasWay key step k S bits n).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (Term.pallas n).error) :=
  Way.ofPallasStates_le (ncard_pallasSets_le hstep hcard bits) hq

/-! ## A state of an accepted run -/

/-- **A state of the third stage is valid and holds the proof's commitment**: a state with the
context of the verifier's start, whose history starts with that one's and is a start of the
history that the third stage leaves. -/
theorem state_of_pallas {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M prover publicInputs bytes) {t : Transcript}
    (hcontext : t.context = s.start.context) (hfrom : s.start.history <+: t.history)
    (hto : t.history <+: s.pallas.transcript.history) : t.Valid ∧ HoldsProof s.proof t := by
  constructor
  · exact valid_of_prefix hto (valid_of_pallasReduction hdomain hrun.starts hrun.pallas)
  · obtain ⟨seed, hcircuit, -, -⟩ := Verifier.history_of_start hrun.starts
    obtain ⟨rest, hrest⟩ := hfrom
    obtain ⟨context, history⟩ := t
    dsimp only at hcontext hrest
    rw [hcontext, hcircuit, ← hrest]
    exact holdsProof_circuit hrun.starts rest

variable {key : Key} {A : Adversary}

/-- **A challenge of the exchange in its set makes the run go wrong.** In an accepted run,
take a part of the exchange that the transcript records, which accepted and left the exchange
`mid`, and a state `t` that is the transcript of `mid` with `k` more entries, from which the
exchange samples. If the challenge that the answer gives is in the set of what the part
returned, for the bits of the committed message of the run, then *either* the log of the game
that asks for the binding points first is bad in the class, *or* one of the eight events of
two queries happened. -/
theorem pallas_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {α : Type}
    {step : Pallas.Batch → Pallas.Step α} (hstep : ∀ batch, pallasFrame.Recorded (step batch))
    {a : α} {mid : Exchange}
    (hprefix : (step ((key.relation.batch (A.runTables O).1 s.start).runTables O).1).result O
        (Pallas.startOf key s.proof
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).2)
      = .ok (a, mid))
    {entries : List Transcript.Entry} {t : Transcript}
    (ht : t = ⟨mid.transcript.context, mid.transcript.history ++ entries⟩)
    (hto : t.history <+: s.pallas.transcript.history)
    (hasked : (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query)
      ∈ asked (Pallas.reduce key.relation
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).1) O
        (Pallas.startOf key s.proof
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).2))
    {S : (ℕ → Bool) → PallasData α → Set Fp} (n : ℕ)
    (hmem : pallasOfBlock (O .transcript (t.sampleQuery 64))
      ∈ S (P.bits (M.message key A O))
        ⟨((key.relation.batch (A.runTables O).1 s.start).runTables O).1, a, mid.checks⟩) :
    (pallasWay key step entries.length S (bitsAt M key P) n).Bad (M.log key A O)
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨hcontext, hgrows⟩ := (hstep _).grows O _ _ mid hprefix
  obtain ⟨hstartContext, hstartGrows⟩ := grows_startOf key O (A.runTables O).1 s.proof s.start
  have hfrom : s.start.history <+: t.history := by
    rw [ht]
    exact (hstartGrows.trans hgrows).trans (List.prefix_append _ _)
  obtain ⟨hvalid, hholds⟩ := state_of_pallas hdomain hrun
    (by rw [ht]; exact hcontext.trans hstartContext) hfrom hto
  have hquery := mem_queries_game_of_reduce hrun hasked
  rcases StageModel.Stable.sample hrun.stable hvalid (len := 64) (by norm_num) hholds
    hquery with hread | hpair
  · refine .inl (Way.ofStates_bad (M.ordered key A) O hvalid
      (M.mem_ordered key A O hquery) fun after before hlog => ?_)
    refine ⟨⟨((key.relation.batch (A.runTables O).1 s.start).runTables O).1, a, mid.checks⟩,
      ⟨O, (A.runTables O).1, s.proof, s.start, mid, entries, hrun.starts, hprefix, rfl, ht,
        rfl, rfl⟩, ?_⟩
    change _ ∈ S (P.bits (M.read key before t)) _
    rw [hread after before hlog]
    exact hmem
  · exact .inr hpair

/-- Sacrifices have no replay datum. Restrict their tests to the circuit
context explicitly so that binding prefetches cannot start these tests. -/
def circuitPallas (sets : blake3.Log → Transcript → Set Fp)
    (log : blake3.Log) (s : Transcript) : Set Fp :=
  {x | s.context = .circuitProof ∧ x ∈ sets log s}

theorem ncard_circuitPallas_le {sets : blake3.Log → Transcript → Set Fp} {n : ℕ}
    (h : ∀ log t, (sets log t).ncard ≤ n) (log : blake3.Log) (t : Transcript) :
    (circuitPallas sets log t).ncard ≤ n :=
  (Set.ncard_le_ncard (fun _ hx => hx.2) (Set.toFinite (sets log t))).trans (h log t)

/-- **A challenge of the exchange in a set that the message fixes makes the run go wrong.** In
an accepted run, take a state `t` with the context of the verifier's start, whose history
starts with that one's and is a start of the history that the third stage leaves, and from
which the exchange samples. If the challenge that the answer gives is in a set that the bits
of the committed message of the run give, then *either* the log of the game that asks for the
binding points first is bad in the class of those sets, *or* one of the eight events of two
queries happened. -/
theorem pallasState_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {t : Transcript}
    (hcontext : t.context = s.start.context) (hfrom : s.start.history <+: t.history)
    (hto : t.history <+: s.pallas.transcript.history)
    (hasked : (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query)
      ∈ asked (Pallas.reduce key.relation
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).1) O
        (Pallas.startOf key s.proof
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).2))
    {S : (ℕ → Bool) → Set Fp} (n : ℕ)
    (hmem : pallasOfBlock (O .transcript (t.sampleQuery 64))
      ∈ S (P.bits (M.message key A O))) :
    (Way.ofPallasStates (circuitPallas (fun log state => S (bitsAt M key P log state))) n).Bad (M.log
        key A O)
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨hvalid, hholds⟩ := state_of_pallas hdomain hrun hcontext hfrom hto
  have hquery := mem_queries_game_of_reduce hrun hasked
  rcases StageModel.Stable.sample hrun.stable hvalid (len := 64) (by norm_num) hholds
    hquery with hread | hpair
  · refine .inl (Way.ofStates_bad (M.ordered key A) O hvalid
      (M.mem_ordered key A O hquery) fun after before hlog => ?_)
    obtain ⟨_, hcircuit, -, -⟩ := Verifier.history_of_start hrun.starts
    refine ⟨hcontext.trans hcircuit, ?_⟩
    change _ ∈ S (P.bits (M.read key before t))
    rw [hread after before hlog]
    exact hmem
  · exact .inr hpair

end PQZcash.Hinoki.Composition

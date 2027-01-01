module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Shared
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitStates
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStage
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Message

@[expose] public section

/-!
# The ties of the fourth stage

The fourth stage, the fp64 bit sumcheck, has two classes of challenges: the 25 mixes of the
columns, and a challenge for each round. This file ties both to the log of the game that asks
for the binding points first, and so fills the stage's part of the verifier's theorem
(`StageTies`).

* `MixAt key j s d` and `RoundAt key i s d` say that the datum `d` is at the state `s`: some
  accepted third stage and the part of the fourth stage's exchange before the challenge, against
  some oracles, read and sampled `d` and stood at `s`. A datum is what the set of the challenge
  depends on: the weights that the third stage left, the columns, the mixes and the challenges
  before, and for a round the rounds up to its own. A state has one datum (`MixAt.unique`,
  `RoundAt.unique`), because the transcript records the third stage and the exchange.
* `mixSets` and `roundSets` are the sets of a state, for a reading of the bits of the
  committed message from the log before. They have at most 1 and 2 elements. `mixWay` and
  `roundWay` are the classes, with the terms of `Counts.bitSumcheck`. A state with a datum is
  in the context of the circuit proof (`MixAt.context`, `RoundAt.context`), so the classes
  charge only the queries of that context (`mixWay_stage`, `roundWay_stage`).
* The challenge of a round comes behind a proof of work of the circuit transcript, and
  `roundWay` is a class of such challenges (`Way.ofCircuitWorkFq2`): its term has the 10 bits
  of the work. The set of a round is read from the log before the first query that touches the
  round's test: a sample after the work, or the work for the seed that the log has.
  `message_or_pair_of_touchesCircuitWork` is the reading of the committed message there.
* `mix_breaks` and `round_breaks`: in an accepted run, a mix or the challenge of a round in
  its set, for the bits of the committed message of the run, makes the log bad in its class,
  or one of the eight events of two queries happened.
* `bitSumcheckWays` is the `StageTies` of the fourth stage, `bitSumcheckWays_stage` says
  that its ways charge only the queries of the circuit proof, and
  `verify_soundness_tied_bits_prob_le` is the verifier's theorem with it: the ties of the
  other four stages stay hypotheses.

## What is proved, and what is not

The stage's ties hold for every key whose domain is shorter than `2 ^ 64` bytes, every
adversary and all oracles. They add no event of two queries. Nothing here is about the other
stages.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked)

variable {M : StageModel} {prover : Adversary}

/-! ## The queries and the states of the stage -/

/-- The queries of the bit sumcheck for a key are those of its exchange. -/
theorem queries_bitSumcheck (O : blake3.Tables) (key : Key) (words : Array Fp) (proof : Proof)
    (t : Transcript) :
    (key.bitSumcheck words proof t).queries O
      = asked (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits
        key.logBits proof.bits) O t := by
  unfold Key.bitSumcheck Key.bitSumcheckWithin
  rw [queries_bind, queries_pure, List.append_nil]
  rfl

/-- A query of the fourth stage of an accepted run is a query of the game. -/
theorem mem_queries_game_of_bitSumcheck {key : Key} {A : Adversary} {O : blake3.Tables}
    {s : Stages} (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {x : blake3.Query}
    (hx : x ∈ asked (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits
      key.logBits s.proof.bits) O s.pallas.transcript) : x ∈ (M.game key A).queries O := by
  refine M.mem_game key A O ?_
  rw [hrun.queries_verify]
  simp only [List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
  rw [queries_bitSumcheck]
  exact hx

/-- The transcript that the third stage left is of the circuit proof. -/
theorem context_of_pallas {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hrun : s.Checked O key M prover publicInputs bytes) :
    s.pallas.transcript.context = .circuitProof := by
  obtain ⟨seed, hcircuit, -, -⟩ := Verifier.history_of_start hrun.starts
  rw [(grows_of_pallasReduction hrun.pallas).1, hcircuit]

/-- **A transcript that goes on from the third stage holds the proof's commitment**: one whose
context is that of the transcript which the third stage left, and whose history starts with
that transcript's. -/
theorem holdsProof_of_bitSumcheck {key : Key} {O : blake3.Tables}
    {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Checked O key M prover publicInputs bytes) {t : Transcript}
    (hcontext : t.context = s.pallas.transcript.context)
    (hfrom : s.pallas.transcript.history <+: t.history) : HoldsProof s.proof t := by
  obtain ⟨hpallas, hstart⟩ := grows_of_pallasReduction hrun.pallas
  obtain ⟨seed, hcircuit, -, -⟩ := Verifier.history_of_start hrun.starts
  obtain ⟨rest, hrest⟩ := hstart.trans hfrom
  obtain ⟨context, history⟩ := t
  dsimp only at hcontext hrest
  rw [hcontext, hpallas, hcircuit, ← hrest]
  exact holdsProof_circuit hrun.starts rest

/-- **A state of the fourth stage is valid and holds the proof's commitment**: a state whose
context is that of the transcript which the third stage left, and whose history starts with
that transcript's and is a start of the history that the fourth stage leaves. -/
theorem state_of_bitSumcheck {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M prover publicInputs bytes) {c : BitSumcheck.Challenges}
    (hexchange : (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits
      key.logBits s.proof.bits).result O s.pallas.transcript = .ok (c, s.bits.transcript))
    {t : Transcript} (hcontext : t.context = s.pallas.transcript.context)
    (hfrom : s.pallas.transcript.history <+: t.history)
    (hto : t.history <+: s.bits.transcript.history) : t.Valid ∧ HoldsProof s.proof t :=
  ⟨valid_of_prefix hto (valid_exchange _ _ _ _ O _ c _ hexchange
    (valid_of_pallasReduction hdomain hrun.starts hrun.pallas)),
    holdsProof_of_bitSumcheck hrun hcontext hfrom⟩

/-! ## The mixes -/

/-- What the set of a mix depends on, besides the committed message: the weights that the
third stage left, the columns, and the mixes before. -/
structure MixData where
  /-- The weights of the slots that the masked Pallas reduction left. -/
  words : Array Fp
  /-- The columns of the proof. -/
  columns : Vector UInt64 25
  /-- The mixes before this one. -/
  earlier : List Fq2

/-- **The datum of mix `j` is at the state `s`**: some accepted third stage of the key and the
part of the exchange before the mix, against some oracles, left the weights, read the columns
and sampled the earlier mixes of the datum, and `s` is the state after them with samples that
were no element. -/
def MixAt (key : Key) (j : ℕ) (s : Transcript) (d : MixData) : Prop :=
  ∃ (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof) (start : Transcript)
    (pallas : Pallas.Output) (mid : Transcript) (failed : List (List UInt8)),
    (Verifier.start key.header publicInputs proof).runTables O = some start
      ∧ (key.pallasReduction publicInputs proof start).runTables O = .ok pallas
      ∧ (mixPrefix BitSumcheck.sampleAttempts proof.bits j).result O pallas.transcript
        = .ok (d.earlier, mid)
      ∧ s = ⟨mid.context, mid.history ++ failed.map .sampled⟩
      ∧ d.words = pallas.batch.words ∧ d.columns = proof.bits.columns

/-- **A state has one datum of a mix**: the transcript records the third stage and the part of
the exchange before the mix. -/
theorem MixAt.unique {key : Key} {j : ℕ} {s : Transcript} {d d' : MixData}
    (h : MixAt key j s d) (h' : MixAt key j s d') : d = d' := by
  obtain ⟨O, publicInputs, proof, start, pallas, mid, failed, hstart, hpallas, hprefix, rfl,
    hwords, hcolumns⟩ := h
  obtain ⟨O', publicInputs', proof', start', pallas', mid', failed', hstart', hpallas',
    hprefix', hstate, hwords', hcolumns'⟩ := h'
  have hmid : mid.history <+: mid.history ++ failed.map Transcript.Entry.sampled :=
    List.prefix_append _ _
  have hmid' : mid'.history <+: mid.history ++ failed.map Transcript.Entry.sampled := by
    have hhistory := congrArg Transcript.history hstate
    dsimp only at hhistory
    rw [hhistory]
    exact List.prefix_append _ _
  obtain ⟨-, -, -, hbatch, htranscript⟩ := pallasReduction_recorded hstart hstart' hpallas
    hpallas' ((grows_mixPrefix _ _ _ O _ _ mid hprefix).2.trans hmid)
    ((grows_mixPrefix _ _ _ O' _ _ mid' hprefix').2.trans hmid')
  obtain ⟨⟨hearlier, hsame⟩, -⟩ := (same_mixPrefix _ proof.bits proof'.bits j).of_prefixes
    (F := bitFrame) htranscript hprefix hprefix' hmid hmid'
  obtain ⟨words, columns, earlier⟩ := d
  obtain ⟨words', columns', earlier'⟩ := d'
  dsimp only at hwords hcolumns hwords' hcolumns' hearlier
  rw [hwords, hcolumns, hwords', hcolumns', hearlier, hbatch, hsame]

/-- A state with a datum of a mix is in the context of the circuit proof. -/
theorem MixAt.context {key : Key} {j : ℕ} {s : Transcript} {d : MixData}
    (h : MixAt key j s d) : s.context = .circuitProof := by
  obtain ⟨O, publicInputs, proof, start, pallas, mid, failed, hstart, hpallas, hprefix, rfl, -,
    -⟩ := h
  obtain ⟨seed, hcircuit, -, -⟩ := Verifier.history_of_start hstart
  exact ((grows_mixPrefix _ _ _ O _ _ mid hprefix).1.trans
    (grows_of_pallasReduction hpallas).1).trans hcircuit

/-- **The set of mix `j`**, for the state that it is sampled from and the log before its
query: the set of the bridge's lemma (`Bitz.Bridge.mixSet`), for the datum at the state and
the bits that `bits` reads from the log and the state. -/
def mixSets (key : Key) (layout : BitzLayout) (bits : blake3.Log → Transcript → ℕ → Bool)
    (j : ℕ) (log : blake3.Log) (s : Transcript) : Set Fq2 :=
  {c | ∃ d : MixData, MixAt key j s d
    ∧ c ∈ Bitz.Bridge.mixSet
      (Bitz.Bridge.columnErrors key.relation d.words layout (bits log s)
        (d.columns.toList.map (·.toNat)))
      d.earlier}

/-- The set of a mix has at most one element. -/
theorem ncard_mixSets_le (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) (j : ℕ) (log : blake3.Log) (s : Transcript) :
    (mixSets key layout bits j log s).ncard ≤ 1 :=
  ncard_setOf_exists_le (P := MixAt key j s) (fun d d' h h' => by rw [h.unique h'])
    fun _ _ => Bitz.Bridge.ncard_mixSet_le _ _

/-- **The class of mix `j`.** -/
def mixWay (key : Key) (layout : BitzLayout) (bits : blake3.Log → Transcript → ℕ → Bool)
    (j : ℕ) : Way :=
  Way.ofFq2States (mixSets key layout bits j) 1

/-- **The class of a mix charges the queries of the circuit proof**: such a query its term,
and any other query nothing. -/
theorem mixWay_stage (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) (j : ℕ) :
    (mixWay key layout bits j).OfStage .circuitProof :=
  Way.ofFq2States_stage (ncard_mixSets_le key layout bits j) (by decide) (by decide)
    fun _ _ _ ⟨_, hd, _⟩ => hd.context

/-! ## The rounds -/

/-- What the set of a round depends on, besides the committed message: the weights that the
third stage left, the columns, the rounds up to this one, the mixes, and the challenges of the
rounds before. -/
structure RoundData where
  /-- The weights of the slots that the masked Pallas reduction left. -/
  words : Array Fp
  /-- The columns of the proof. -/
  columns : Vector UInt64 25
  /-- The rounds of the proof up to this one. -/
  rounds : List BitRound
  /-- The 25 mixes. -/
  mixes : List Fq2
  /-- The challenges of the rounds before this one. -/
  earlier : List Fq2

/-- **The datum of round `i` is at the state `s`**: some accepted third stage of the key and
the part of the exchange before the round's challenge, against some oracles, left the weights,
read the columns and the rounds up to this one, and sampled the mixes and the earlier
challenges of the datum, and `s` is the state after them with samples that were no element. -/
def RoundAt (key : Key) (i : ℕ) (s : Transcript) (d : RoundData) : Prop :=
  ∃ (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof) (start : Transcript)
    (pallas : Pallas.Output) (work : Transcript) (failed : List (List UInt8)),
    (Verifier.start key.header publicInputs proof).runTables O = some start
      ∧ (key.pallasReduction publicInputs proof start).runTables O = .ok pallas
      ∧ i < proof.bits.rounds.length
      ∧ (roundPrefix BitSumcheck.sampleAttempts proof.bits i).result O pallas.transcript
        = .ok ((d.mixes, d.earlier), work)
      ∧ s = ⟨work.context, work.history ++ failed.map .sampled⟩
      ∧ d.words = pallas.batch.words ∧ d.columns = proof.bits.columns
      ∧ d.rounds = proof.bits.rounds.take (i + 1)

/-- **A state has one datum of a round.** -/
theorem RoundAt.unique {key : Key} {i : ℕ} {s : Transcript} {d d' : RoundData}
    (h : RoundAt key i s d) (h' : RoundAt key i s d') : d = d' := by
  obtain ⟨O, publicInputs, proof, start, pallas, work, failed, hstart, hpallas, hi, hprefix,
    rfl, hwords, hcolumns, hrounds⟩ := h
  obtain ⟨O', publicInputs', proof', start', pallas', work', failed', hstart', hpallas', hi',
    hprefix', hstate, hwords', hcolumns', hrounds'⟩ := h'
  have hwork : work.history <+: work.history ++ failed.map Transcript.Entry.sampled :=
    List.prefix_append _ _
  have hwork' : work'.history <+: work.history ++ failed.map Transcript.Entry.sampled := by
    have hhistory := congrArg Transcript.history hstate
    dsimp only at hhistory
    rw [hhistory]
    exact List.prefix_append _ _
  obtain ⟨-, -, -, hbatch, htranscript⟩ := pallasReduction_recorded hstart hstart' hpallas
    hpallas' ((grows_roundPrefix _ _ _ O _ _ work hprefix).2.trans hwork)
    ((grows_roundPrefix _ _ _ O' _ _ work' hprefix').2.trans hwork')
  obtain ⟨⟨hresult, hsame, htake⟩, -⟩ :=
    (same_roundPrefix _ proof.bits proof'.bits hi hi').of_prefixes (F := bitFrame) htranscript
      hprefix hprefix' hwork hwork'
  rw [Prod.mk.injEq] at hresult
  obtain ⟨words, columns, rounds, mixes, earlier⟩ := d
  obtain ⟨words', columns', rounds', mixes', earlier'⟩ := d'
  dsimp only at hwords hcolumns hrounds hwords' hcolumns' hrounds' hresult
  rw [hwords, hcolumns, hrounds, hwords', hcolumns', hrounds', hresult.1, hresult.2, hbatch,
    hsame, htake]

/-- A state with a datum of a round is in the context of the circuit proof. -/
theorem RoundAt.context {key : Key} {i : ℕ} {s : Transcript} {d : RoundData}
    (h : RoundAt key i s d) : s.context = .circuitProof := by
  obtain ⟨O, publicInputs, proof, start, pallas, work, failed, hstart, hpallas, -, hprefix, rfl,
    -, -, -⟩ := h
  obtain ⟨seed, hcircuit, -, -⟩ := Verifier.history_of_start hstart
  exact ((grows_roundPrefix _ _ _ O _ _ work hprefix).1.trans
    (grows_of_pallasReduction hpallas).1).trans hcircuit

/-- **The set of the challenge of round `i`**, for the state that it is sampled from and the
log before its query: the set of the sumcheck's lemma (`BitSumcheck.roundSet`), for the datum
at the state and the bits that `bits` reads from the log and the state. -/
def roundSets (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) (i : ℕ) (log : blake3.Log) (s : Transcript) :
    Set Fq2 :=
  {c | ∃ d : RoundData, RoundAt key i s d
    ∧ c ∈ (BitSumcheck.roundSet key.relation d.words layout (bits log s)
      { columns := d.columns, rounds := d.rounds } d.mixes d.earlier : Set Fq2)}

/-- The set of a round has at most two elements. -/
theorem ncard_roundSets_le (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) (i : ℕ) (log : blake3.Log) (s : Transcript) :
    (roundSets key layout bits i log s).ncard ≤ 2 := by
  refine ncard_setOf_exists_le (P := RoundAt key i s) (fun d d' h h' => by rw [h.unique h'])
    fun d _ => ?_
  rw [Set.ncard_coe_finset]
  exact BitSumcheck.card_roundSet_le _ _ _ _ _ _ _

/-- **The class of the challenge of round `i`**, behind the round's proof of work: the
challenge is the first of at most `BitSumcheck.sampleAttempts` samples that is an element. -/
def roundWay (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) (i : ℕ) : Way :=
  Way.ofCircuitWorkFq2 (roundSets key layout bits i) BitSumcheck.sampleAttempts 2

/-- **The class of the challenge of a round charges the queries of the circuit proof**: such a
query its term, and any other query nothing. -/
theorem roundWay_stage (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) (i : ℕ) :
    (roundWay key layout bits i).OfStage .circuitProof :=
  Way.ofCircuitWorkFq2_stage (ncard_roundSets_le key layout bits i)
    fun _ _ _ ⟨_, hd, _⟩ => hd.context

/-! ## The ties -/

variable {key : Key} {A : Adversary}

/-- The reading of the bits of the committed message, from the log before a query and the
state that the query samples from. -/
def bitsAt (M : StageModel) (key : Key) (P : StageParts key) (before : blake3.Log)
    (s : Transcript) : ℕ → Bool :=
  P.bits (M.read key before s)

/-- **A mix in its set makes the run go wrong.** In an accepted run, if mix `j` is in the set
of the bridge's lemma for the bits of the committed message of the run, then *either* the log
of the game that asks for the binding points first is bad in the class of the mix, *or* one
of the eight events of two queries happened. -/
theorem mix_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {c : BitSumcheck.Challenges}
    (hexchange : (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits
      key.logBits s.proof.bits).result O s.pallas.transcript = .ok (c, s.bits.transcript))
    {j : ℕ} (hj : j < 25)
    (hmem : c.mixes.getD j 0 ∈ Bitz.Bridge.mixSet
      (Bitz.Bridge.columnErrors key.relation s.pallas.batch.words P.layout
        (P.bits (M.message key A O)) (s.proof.bits.columns.toList.map (·.toNat)))
      (c.mixes.take j)) :
    (mixWay key P.layout (bitsAt M key P) j).Bad (M.log key A O)
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨mid, t, failed, hprefix, ht, hc, hto, hasked⟩ := mix_state hexchange hj
  have hgrows := grows_mixPrefix _ _ _ O _ _ mid hprefix
  have hfrom : s.pallas.transcript.history <+: t.history := by
    rw [ht]
    exact hgrows.2.trans (List.prefix_append _ _)
  obtain ⟨hvalid, hholds⟩ := state_of_bitSumcheck hdomain hrun hexchange
    (by rw [ht]; exact hgrows.1) hfrom hto
  have hquery := mem_queries_game_of_bitSumcheck hrun hasked
  rcases StageModel.Stable.sample hrun.stable hvalid (len := 16) (by norm_num) hholds
    hquery with hread | hpair
  · refine .inl (Way.ofStates_bad (M.ordered key A) O hvalid
      (M.mem_ordered key A O hquery) fun after before hlog => ?_)
    refine ⟨c.mixes.getD j 0, ⟨⟨s.pallas.batch.words, s.proof.bits.columns, c.mixes.take j⟩,
      ⟨O, (A.runTables O).1, s.proof, s.start, s.pallas, mid, failed, hrun.starts, hrun.pallas,
        hprefix, ht, rfl, rfl⟩, ?_⟩, hc⟩
    change _ ∈ Bitz.Bridge.mixSet (Bitz.Bridge.columnErrors key.relation s.pallas.batch.words
      P.layout (P.bits (M.read key before t)) _) _
    rw [hread after before hlog]
    exact hmem
  · exact .inr hpair

/-- **The reading before a challenge behind a proof of work of the circuit transcript is
first touched.** Take a valid transcript all of whose later states hold the proof's commitment,
and cut the log at a query that touches the test behind its proof of work. Then the reading
from the log before the cut, at any state that holds the proof's commitment, is the committed
message of the run, or one of the eight events of two queries happened. -/
theorem message_or_pair_of_touchesCircuitWork {O : blake3.Tables} {proof : Proof}
    (stable : M.Stable key A O proof) {t : Transcript} (ht : t.Valid)
    (hholds : ∀ more : List Transcript.Entry, HoldsProof proof ⟨t.context, t.history ++ more⟩)
    {nonce : UInt64} {after : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1}
    {before : blake3.Log} (hlog : M.log key A O = after ++ x :: before)
    (htouch : TouchesCircuitWork before t nonce x.1) {s : Transcript}
    (hs : HoldsProof proof s) :
    M.read key before s = M.message key A O ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  have hself : HoldsProof proof t := by
    have h := hholds []
    rwa [List.append_nil] at h
  rcases htouch with ⟨seed, outputs, len, hshort, hlen, hquery⟩ | ⟨answer, hseed, hwork⟩
  · -- A sample after the work: its state holds the commitment.
    obtain ⟨z, r⟩ := x
    dsimp only at hquery
    subst hquery
    have hvalid := valid_samples (valid_afterCircuitWork ht seed nonce) hshort
    have hstate : HoldsProof proof ⟨(afterCircuitWork t seed nonce).context,
        (afterCircuitWork t seed nonce).history ++ outputs.map .sampled⟩ := by
      have h := hholds ([.sampled seed.toList, .absorbed (encodeU64 nonce.toNat)]
        ++ outputs.map .sampled)
      rwa [← List.append_assoc] at h
    exact stable hvalid hstate (.inl ⟨len, hlen, rfl⟩) hlog rfl List.mem_cons_self hs
  · exact stable ht hself (.inl ⟨32, by norm_num, rfl⟩) hlog (by rw [hwork])
      (List.mem_cons_of_mem _ hseed) hs

/-- **The challenge of a round in its set makes the run go wrong.** In an accepted run, if
the challenge of round `i` is in the set of the sumcheck's lemma for the bits of the committed
message of the run, then *either* the log of the game that asks for the binding points first
is bad in the class of the round, behind the round's proof of work, *or* one of the eight
events of two queries happened. -/
theorem round_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {c : BitSumcheck.Challenges}
    (hexchange : (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits
      key.logBits s.proof.bits).result O s.pallas.transcript = .ok (c, s.bits.transcript))
    {i : ℕ} (hi : i < c.point.length)
    (hmem : c.point[i] ∈ BitSumcheck.roundSet key.relation s.pallas.batch.words P.layout
      (P.bits (M.message key A O)) s.proof.bits c.mixes (c.point.take i)) :
    (roundWay key P.layout (bitsAt M key P) i).Bad (M.log key A O)
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  by_cases hpair : ∃ B ∈ pairEvents, B (M.log key A O)
  · exact .inr hpair
  have hlength := (BitSumcheck.lengths_of_exchange hexchange).2
  have hi' : i < s.proof.bits.rounds.length := hlength ▸ hi
  obtain ⟨round, base, work, t, failed, hprefix, ht, hto, hbcontext, hbfrom, hwork, hpass,
    hseedAsked, hworkAsked, htest, hqueries⟩ := round_state hexchange hi'
  have hgrows := grows_roundPrefix _ _ _ O _ _ work hprefix
  have hfrom : s.pallas.transcript.history <+: t.history := by
    rw [ht]
    exact hgrows.2.trans (List.prefix_append _ _)
  have hholds := holdsProof_of_bitSumcheck hrun (t := t) (by rw [ht]; exact hgrows.1) hfrom
  -- The state before the work is a state of the stage, and so is every state after it.
  have hbto : base.history <+: s.bits.transcript.history := by
    refine List.IsPrefix.trans ?_ hto
    rw [ht, hwork]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  obtain ⟨hbvalid, -⟩ := state_of_bitSumcheck hdomain hrun hexchange hbcontext hbfrom hbto
  have hlater : ∀ more : List Transcript.Entry,
      HoldsProof s.proof ⟨base.context, base.history ++ more⟩ := fun more =>
    holdsProof_of_bitSumcheck hrun hbcontext (hbfrom.trans (List.prefix_append _ _))
  have hcircuit : base.context ≠ .circuitWork := by
    rw [hbcontext, context_of_pallas hrun]
    decide
  have hgame : ∀ x ∈ asked (BitSumcheck.exchange BitSumcheck.sampleAttempts
      key.relation.columnBits key.logBits s.proof.bits) O s.pallas.transcript,
      x ∈ (M.ordered key A).queries O := fun x hx =>
    M.mem_ordered key A O (mem_queries_game_of_bitSumcheck hrun hx)
  rw [hwork] at htest hqueries
  -- The challenge is in the set of its state, for the log before the test is first touched.
  have hset : ∀ (after : blake3.Log) (e : Σ x : blake3.Query, blake3.range x.1)
      (before : blake3.Log), (M.ordered key A).logFrom O [] = after ++ e :: before →
      TouchesCircuitWork before base round.nonce e.1 →
      c.point.getD i 0 ∈ roundSets key P.layout (bitsAt M key P) i before t := by
    intro after e before hlog htouch
    have hread : M.read key before t = M.message key A O :=
      (message_or_pair_of_touchesCircuitWork hrun.stable hbvalid hlater hlog htouch
        hholds).resolve_right hpair
    refine ⟨⟨s.pallas.batch.words, s.proof.bits.columns, s.proof.bits.rounds.take (i + 1),
        c.mixes, c.point.take i⟩,
      ⟨O, (A.runTables O).1, s.proof, s.start, s.pallas, work, failed, hrun.starts,
        hrun.pallas, hi', hprefix, ht, rfl, rfl, rfl⟩, ?_⟩
    change _ ∈ (BitSumcheck.roundSet key.relation s.pallas.batch.words P.layout
      (P.bits (M.read key before t))
      { columns := s.proof.bits.columns, rounds := s.proof.bits.rounds.take (i + 1) } c.mixes
      (c.point.take i) : Set Fq2)
    rw [hread]
    have htake := BitSumcheck.roundSet_take key.relation s.pallas.batch.words P.layout
      (P.bits (M.message key A O)) s.proof.bits c.mixes (c.point.take i)
    rw [List.length_take, Nat.min_eq_left hi.le] at htake
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact Finset.mem_coe.mpr (htake ▸ hmem)
  rcases Way.ofCircuitWorkFq2_bad (M.ordered key A) O
      (sets := roundSets key P.layout (bitsAt M key P) i) (n := 2) hbvalid hcircuit
      (hgame _ hseedAsked) (hgame _ hworkAsked) hpass htest
      (fun accept x hx => hgame x (hqueries accept x hx)) hset with hbad | hguess | hcollision
  · exact .inl hbad
  · exact .inr ⟨WorkGuess, List.mem_cons_of_mem _ List.mem_cons_self, hguess⟩
  · exact .inr ⟨_, List.mem_cons_self, hcollision⟩

/-! ## The stage's structure -/

/-- **The ties of the fourth stage**: the `StageTies` of the fp64 bit sumcheck, for a key
whose domain is shorter than `2 ^ 64` bytes. The ways are the classes of the 25 mixes and of
the rounds' challenges, with the terms of `Counts.bitSumcheck`: the term of a round has the
work of its proof of work. No event of two queries is added. -/
def bitSumcheckWays (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A P.counts.bitSumcheck (StageModel.bitSumcheckWrongOf M key A P) where
  ways := (List.range 25).map (mixWay key P.layout (bitsAt M key P))
    ++ (List.range P.counts.grid.logBits).map (roundWay key P.layout (bitsAt M key P))
  terms_eq := by
    rw [List.map_append, List.map_map, List.map_map]
    change (List.range 25).map (fun _ => Term.bytes16 1)
      ++ (List.range P.counts.grid.logBits).map
        (fun _ => Term.bytes16 (BitSumcheck.sampleAttempts * 2) 10) = _
    rw [List.map_const', List.map_const', List.length_range, List.length_range]
    simp [Class.terms, Counts.bitSumcheck]
  le w hw q hq := by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
      exact (mixWay_stage key P.layout (bitsAt M key P) j).le hq
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
      exact (roundWay_stage key P.layout (bitsAt M key P) i).le hq
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    obtain ⟨c, hexchange, ⟨i, hi, hmem⟩ | ⟨j, hj, hmem⟩⟩ := hwrong
    · have hrounds : i < P.counts.grid.logBits := by
        have hlength := (BitSumcheck.lengths_of_exchange hexchange).2
        have hproof := (of_exchange hexchange).1
        have hgrid := (RingSwitch.Join.setup_of_bitz? P.setup_eq P.layout_eq).1
        have hbits := Key.logBits_of_bitz? P.layout_eq
        change i < P.setup.grid.logBits
        rw [hgrid, hbits, ← hproof, ← hlength]
        exact hi
      rcases round_breaks P hdomain hrun hexchange hi hmem with hbad | hpair
      · exact .inl ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hrounds, rfl⟩), hbad⟩
      · obtain ⟨B, hB, hevent⟩ := hpair
        exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩
    · rcases mix_breaks P hdomain hrun hexchange hj hmem with hbad | hpair
      · exact .inl ⟨_, List.mem_append_left _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), hbad⟩
      · obtain ⟨B, hB, hevent⟩ := hpair
        exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

/-- **The ways of the fourth stage charge only the queries of the circuit proof**: each
charges such a query its term, and any other query nothing. -/
theorem bitSumcheckWays_stage (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitSumcheckWays (M := M) (A := A) P hdomain).OfStage .circuitProof := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
    exact mixWay_stage key P.layout (bitsAt M key P) j
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact roundWay_stage key P.layout (bitsAt M key P) i

variable {scales : ℕ}

def bitSumcheckTies (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageTies scales key A P.counts.bitSumcheck (bitSumcheckWrongOf scales key A P) :=
  (bitSumcheckWays (M := .original scales) (A := A) P.toStageParts hdomain).original P

theorem bitSumcheckTies_stage (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitSumcheckTies (scales := scales) (A := A) P hdomain).OfStage .circuitProof :=
  bitSumcheckWays_stage (M := .original scales) (A := A) P.toStageParts hdomain

/-- **Soundness with the extractor's message: `verify_soundness_tied_bits_extract_prob_le`**, the
form of `verify_soundness_tied_bits_prob_le` with the message given: the extractor's, read from the
log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses are
those of `verify_soundness_tied_bits_prob_le`. -/
theorem verify_soundness_tied_bits_extract_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (pallas : StageTies scales key A P.counts.pallas (pallasWrongOf scales key A P))
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬relationOf key P y.1.statement
          (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + (pallas.extra.length + bitz.extra.length + ringSwitch.extra.length
          + opening.extra.length))) := by
  have h := verify_soundness_extract_prob_le P pallas (bitSumcheckTies P hdomain) bitz ringSwitch
    opening (bitSumcheckTies_stage P hdomain) hbitz hsixth hkey hrange htest hq
  have hextra : (bitSumcheckTies (scales := scales) (A := A) P hdomain).extra.length = 0 := rfl
  rwa [hextra, Nat.add_zero] at h

/-- **Soundness of Hinoki's verifier, with the fourth stage's ties proved.** As
`verify_soundness_prob_le`, for a key whose domain is shorter than `2 ^ 64` bytes, with the
ties of the fourth stage from `bitSumcheckTies`. The ties of the other four stages stay
hypotheses, with the charges of the fifth and the sixth stage's ways. It follows from
`verify_soundness_tied_bits_extract_prob_le`, whose event contains this one. -/
theorem verify_soundness_tied_bits_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (pallas : StageTies scales key A P.counts.pallas (pallasWrongOf scales key A P))
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + (pallas.extra.length + bitz.extra.length + ringSwitch.extra.length
          + opening.extra.length))) :=
  (PMF.toOuterMeasure_mono _ fun _ hy => And.intro hy.1.1 fun h => hy.1.2 ⟨_, h⟩).trans
    (by apply verify_soundness_tied_bits_extract_prob_le <;> assumption)

end PQZcash.Hinoki.Composition

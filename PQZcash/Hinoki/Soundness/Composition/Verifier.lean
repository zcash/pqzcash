module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Extract
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Steps
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Parts
public import PQZcash.Hinoki.Soundness.KeyConditions
public import PQZcash.Oracle.Logged

@[expose] public section

/-!
# The composition for Hinoki's verifier

One bound for `Key.verify`: an adversary gets the verifier of a key to accept public inputs for
which the statement holds of no message with probability at most
`verifierError key queries budget (pairs + extra)`, under hypotheses that are named, where
`extra` counts the events of two queries that the ties add to the eight of `pairs`. The
statement is
that the equations of the compiled circuit hold of the slots that the message's bits give, with
the public inputs, and that the gates and the bindings of the key's binary circuit hold of the
bits (`relationOf`).

## How it is put together

* `KeyParts key` is what the stages take from a key: the layout of the BitZ reduction, the
  setup of the ring switch, and the policy of the opening. `KeyParts.counts` are the counts of
  the terms for them (`KeyParts.ofKey?_eq`).
* The committed message is `Beep.Join.messageOfBytes`, read from the log of the game that asks
  for the binding points first (`pointsFirst`) and from the bytes of the proof
  (`messageOfRun`). The four claims (`pallasHolds`, `bitSumcheckHolds`, `bitzHolds`,
  `packedHolds`) are those of the stages of an accepted run, of that message.
* `StageTies scales key A classes Wrong` is the ties of one stage: what is not proved here, stage by
  stage. Its docstring says what fills it. The five stages have `pallasWrongOf`,
  `bitSumcheckWrongOf`, `bitzWrongOf`, `ringSwitchWrongOf` and `openingWrongOf` for `Wrong`,
  and the classes `Counts.pallas`, `Counts.bitSumcheck`, `Counts.bitz`, `sixthClasses` and
  `Counts.opening`.
  `StageTies.append` puts the ties of two lists of classes together, and `StageTies.ofImp`
  takes them to a `Wrong` that says no more.
* `Tied scales key A P` is the ties of the five stages together, and `Tied.ofStages` builds it from
  five `StageTies`: a run that went wrong in a stage's classes went wrong in the verifier's
  (`Breaks.mono`).
* `reductions` is `ReductionsAsking` for the verifier: the lemmas of the third to the sixth
  stage are proved from the stages' own lemmas (`Verifier/Steps.lean`) and the ties, and the
  events of two queries are the eight of `pairEvents`, with their proved bounds, and those
  that the ties add.
* `verify_soundness_prob_le` is the bound, from the ties of the five stages.

## The hypotheses

Named, and not proved here:

* The five `StageTies`, which are hypotheses of the theorem here. Each is built in a file of its
  own, and `verify_soundness_tied_prob_le` puts the five in
  (`PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`).
* `Bitz.BasesSuffice`: the seven bases of the test of primality are enough.
* `key.soundnessConditions = true`: three conditions on the key, which are computed for a key
  (`PQZcash/Hinoki/Soundness/KeyConditions.lean`). That the indices of the relation are in
  range is what `Relation.parse` checks.

That the verifier's dual basis is dual is proved (`RingSwitch.Dual.isDual_dualBasis`), and the sixth
stage's lemma uses it. The round-by-round soundness of the opening is proved for the policy of a key
(`Beep.Analysis.roundByRound_of_policy?`), so the opening's ties can use it, and it is not a
hypothesis here.

## The budget

`q i` bounds the queries of the game, the adversary's and the verifier's, to each oracle `i`.
The budget is `∑ i, q i + 2 * q .transcript`: the game that asks for the binding points first
asks two more queries for each query to the transcript oracle. A class of the third stage or
of the opening counts the budget, and so does an event of two queries.

A class of the fourth, the fifth or the sixth stage counts `∑ i, q i`, the queries of the game
itself, and a query counts for one of the three stages. The classes of each of these stages
charge only the queries of the stage (`StageTies.OfStage`): its challenges are sampled in the
context of the stage's transcript, and its sets are empty for a state in another context. The
classes of the fifth stage together charge a query of the stage `Counts.bitzError`
(`StageTies.ChargedBy`), which is less than the sum of their terms: the rounds, the joins and
the last block of the product tree are sampled at different places of the transcript, and a
query is charged for one of them. So the three stages together charge a query the largest of
the three at most (`Counts.stageError`). The binding points are sampled in the context of the
witness binding, so a query of the binding points is charged nothing. `verifierError` is the
bound with the two counts.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNReal NNRat

variable {scales : ℕ}

/-! ## What the stages take from a key -/

/-- The original verifier also obtains the policy from the original frame decoder. -/
structure KeyParts (key : Key) extends StageParts key where
  /-- The policy is the key's. -/
  policy_eq : key.policy? = some policy

variable {key : Key} {A : Adversary}

abbrev KeyParts.counts (P : KeyParts key) := P.toStageParts.counts

/-- The counts of the key are those of its parts. -/
theorem KeyParts.ofKey?_eq (P : KeyParts key) : Counts.ofKey? key = some P.counts := by
  unfold Counts.ofKey?
  rw [P.setup_eq, P.policy_eq]
  rfl

/-! ## The message, the statement and the claims -/

/-- The bits of a message, as the BitZ reduction and the stages before it read them. -/
def bitsOfMessage (P : KeyParts key) (message : List F128) : ℕ → Bool :=
  RingSwitch.Join.bitOf P.layout.endWord message

/-- **The statement holds of a message**: the equations of the key's compiled circuit hold of
the values that the bits of the message give the slots, with the public inputs, and the gates
and the bindings of the key's binary circuit hold of the bits. -/
def relationOf (key : Key) (P : KeyParts key) (publicInputs : List (List Fp))
    (message : List F128) : Prop :=
  Pallas.EquationsHold key.relation publicInputs
      (Bitz.Join.slotValues key.relation (bitsOfMessage P message))
    ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- The packed claim that the ring switch leaves holds of the message, for the stages of an
accepted run against `O`. -/
def packedHolds (scales : ℕ) (key : Key) (A : Adversary) (O : blake3.Tables) (message : List F128)
    : Prop :=
  ∀ s : Stages, s.Run O key scales (A.runTables O).1 (A.runTables O).2 →
    RingSwitch.Packing.PackedHolds s.switched.packed.weights s.switched.packed.target message

/-- The claim that the BitZ reduction leaves holds of the message, and the binary circuit holds
of its bits. -/
def bitzHolds (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key) (O : blake3.Tables)
    (message : List F128) : Prop :=
  ∀ s : Stages, s.Run O key scales (A.runTables O).1 (A.runTables O).2 →
    RingSwitch.Join.BitzHolds P.layout s.reduction.claim message
      ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- What the BitZ reduction establishes about the bit sumcheck holds of the message, and the
binary circuit holds of its bits. -/
def bitSumcheckHolds (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key) (O : blake3.Tables)
    (message : List F128) : Prop :=
  ∀ s : Stages, s.Run O key scales (A.runTables O).1 (A.runTables O).2 →
    Bitz.Join.BitSumcheckClaim P.layout s.pallas.claim s.bits.terminal
        s.proof.bits.columns.toList (bitsOfMessage P message)
      ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- The claim that the masked Pallas reduction leaves holds of the message, and the binary
circuit holds of its bits. -/
def pallasHolds (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key) (O : blake3.Tables)
    (message : List F128) : Prop :=
  ∀ s : Stages, s.Run O key scales (A.runTables O).1 (A.runTables O).2 →
    Bitz.Join.PallasClaim key.relation P.layout s.pallas (bitsOfMessage P message)
      ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- The log of the game that asks for the binding points first, against fixed oracles. -/
def logOf (scales : ℕ) (key : Key) (A : Adversary) (O : blake3.Tables) : blake3.Log :=
  (pointsFirst scales key A).logFrom O []

/-- The committed message of a run against fixed oracles: the message of the bytes that the
adversary output, by the log of the game that asks for the binding points first. -/
def messageOfRun (scales : ℕ) (key : Key) (A : Adversary) (O : blake3.Tables) : List F128 :=
  Beep.Join.messageOfBytes scales key (logOf scales key A O) (A.runTables O).2

/-- **The reading before a sample is that of the committed message of the run, or an event
of two queries happened.** Take a sample of the game from a valid state that holds the
commitment of the proof that the adversary's bytes decode to. *Either* at every cut of the log
at that sample's entry, the message that the log before gives the state is the committed
message of the run, *or* the log has one of the eight events of two queries. This is the
hypothesis about the reading that a tie takes, for the game that asks for the binding points
first. -/
theorem reading_or_pair {O : blake3.Tables} {policy : Beep.Policy}
    (hpolicy : key.policy? = some policy) {proof : Proof}
    (hdecode : key.decodeProof? (A.runTables O).2 = some proof) {t : Transcript}
    (ht : t.Valid) {len : ℕ} (hlen : len < 2 ^ 64) (hholds : HoldsProof proof t)
    (hx : (⟨.transcript, t.sampleQuery len⟩ : blake3.Query) ∈ (game scales key A).queries O) :
    (∀ after before : blake3.Log,
        logOf scales key A O = after
            ++ ⟨⟨.transcript, t.sampleQuery len⟩, O .transcript (t.sampleQuery len)⟩ :: before →
          messageAt scales key before t = messageOfRun scales key A O)
      ∨ ∃ B ∈ pairEvents, B (logOf scales key A O) := by
  by_cases hstable : ∀ after before : blake3.Log,
      logOf scales key A O = after
          ++ ⟨⟨.transcript, t.sampleQuery len⟩, O .transcript (t.sampleQuery len)⟩ :: before →
        messageAt scales key before t = messageOfRun scales key A O
  · exact .inl hstable
  · right
    obtain ⟨after, hstable⟩ := not_forall.mp hstable
    obtain ⟨before, hstable⟩ := not_forall.mp hstable
    obtain ⟨hlog, hne⟩ := Classical.not_imp.mp hstable
    have hunstable := (messageAt_eq_or_unstable hpolicy hdecode ht hlen hholds hx
      hlog).resolve_left hne
    have hanswers : ∀ e ∈ logOf scales key A O, O e.1.1 e.1.2 = e.2 :=
      ((pointsFirst scales key A).logFrom_spec O (log := []) fun _ he => by cases he).2.2
    rw [hlog] at hanswers ⊢
    exact events_of_unstable ht hlen hholds hanswers hunstable

/-! ## A challenge of a stage is in its set, for the committed message of the run -/

/-- A challenge of the third stage is in its set, for the slots and the pads that the
committed message of the run gives. -/
def pallasWrongOf (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  PallasWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Join.slotValues key.relation (bitsOfMessage P (messageOfRun scales key A O)))
    (Bitz.Bridge.pallasPad P.layout (bitsOfMessage P (messageOfRun scales key A O)))

/-- A challenge of the third stage's exchange is in its set, for the slots and the pads that
the committed message of the run gives: the third stage but for the point that batches the
equations. -/
def pallasRestWrongOf (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  PallasRestWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Join.slotValues key.relation (bitsOfMessage P (messageOfRun scales key A O)))
    (Bitz.Bridge.pallasPad P.layout (bitsOfMessage P (messageOfRun scales key A O)))

/-- The classes of the third stage but the first: those of its exchange, without the
coordinates of the point that batches the equations. -/
def pallasRestClasses (c : Counts) : List Class := c.pallas.tail

/-- A challenge of the fourth stage is in its set, for the bits of the committed message. -/
def bitSumcheckWrongOf (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BitSumcheckWrong key P.layout O s (bitsOfMessage P (messageOfRun scales key A O))

/-- A challenge of the fifth stage is in its set, for the bits and the masks of the committed
message. -/
def bitzWrongOf (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BitzWrong P.layout s (bitsOfMessage P (messageOfRun scales key A O))
    (RingSwitch.Packing.masksOf P.layout.endWord
      (RingSwitch.Packing.wordOf (messageOfRun scales key A O)))

/-- A challenge of the sixth stage is in its set, for the committed message. -/
def ringSwitchWrongOf (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  RingSwitchWrong key P.setup O s (messageOfRun scales key A O)

/-- The opening is wrong: the packed claim that the ring switch left does not hold of the
committed message. For the opening this is the stage's whole lemma, since which challenge is
in its set depends on where the log is cut. The lemma takes the round-by-round soundness of
the policy, which is proved for the policy of a key
(`Beep.Analysis.roundByRound_of_policy?`). -/
def openingWrongOf (scales : ℕ) (key : Key) (A : Adversary) (O : blake3.Tables)
    (s : Stages) : Prop :=
  ¬RingSwitch.Packing.PackedHolds s.switched.packed.weights s.switched.packed.target
    (messageOfRun scales key A O)

/-! ## The ties of a stage -/

/-- A run that went wrong among some classes and events went wrong among more. -/
theorem Breaks.mono {classes classes' : List Way} {pairs pairs' : List (blake3.Log → Prop)}
    {log : blake3.Log} (h : Breaks classes pairs log) (hclasses : ∀ w ∈ classes, w ∈ classes')
    (hpairs : ∀ B ∈ pairs, B ∈ pairs') : Breaks classes' pairs' log := by
  rcases h with ⟨w, hw, hbad⟩ | ⟨B, hB, hbad⟩
  · exact .inl ⟨w, hclasses w hw, hbad⟩
  · exact .inr ⟨B, hpairs B hB, hbad⟩

/-- **The ties of one stage**, for a key and an adversary: what the composition takes of the
stage's challenges that is not proved here. `classes` are the stage's classes in the terms of
the key, and `Wrong O s` says that a challenge of the stage is in its set, for the stages `s`
of an accepted run against `O` and the committed message of the run (`messageOfRun`).

To fill it for a stage, supply:

* `ways`: one `Way` for each term of the stage's classes, in the order of
  `Class.terms classes` (`terms_eq`). For the five stages the classes are `Counts.pallas`,
  `Counts.bitSumcheck`, `Counts.bitz`, `sixthClasses` and `Counts.opening` of
  `KeyParts.counts`.
* `le`: the chance of each way in the game that asks for the binding points first. A lemma for any
  computation with a budget gives it at `pointsFirst scales key A`: `Way.ofStates_le` and its two
  forms, `Way.ofWorkBlocks_le`.
* `extra` and `extra_le`: the events of two queries that the ties need beyond the eight of
  `pairEvents`, each with chance at most `pairError` of the budget. `digestGuess_prob_le` gives
  it for a Merkle hash that is a digest read from an earlier query.
* `bad`: for the stages of an accepted run, `Wrong O s` makes the log of the game that asks for the
  binding points first bad in a way of the stage, or one of the events happened. A tie that is
  stated for any computation `G` and a reading as a parameter gives it at `G := pointsFirst scales
  key A`, whose queries hold the verifier's (`mem_queries_game`, then `mem_queries_pointsFirst`),
  and at a reading that is a function of `messageAt scales key before s`. The tie's hypothesis about
  the reading is `messageAt_eq_or_unstable_entry`, for a state that holds the proof's commitment
  (`holdsProof_circuit`, `holdsProof_bitz`) and a cut of the log at a sample from it or at the query
  for its digest: the reading is that of the committed message, or the extraction is unstable, which
  is one of the events of `pairEvents` (`events_of_unstable_entry`). The binding points are before
  such an entry (`bindingPoints_before_entry`). -/
structure StageProof (G : Blake3Comp (Outcome (List (List Fp)) (List UInt8)))
    (run : blake3.Tables → Stages → Prop) (classes : List Class)
    (Wrong : blake3.Tables → Stages → Prop) where
  /-- The ways of going wrong, one for each term of the stage's classes. -/
  ways : List Way
  /-- The terms of the ways are the terms of the stage's classes. -/
  terms_eq : ways.map Way.term = Class.terms classes
  /-- The chance of a way is at most the number of queries times its term. -/
  le : ∀ w ∈ ways, ∀ {q : Blake3Oracle → ℕ}, G.QueryBound q →
    (G.runRandom []).toOuterMeasure {y | w.Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * w.term.error)
  /-- The events of two queries that the stage adds to the eight of `pairEvents`. -/
  extra : List (blake3.Log → Prop)
  /-- The chance of an added event is at most that of two answers that agree. -/
  extra_le : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, G.QueryBound q →
    (G.runRandom []).toOuterMeasure {y | B y.2}
      ≤ bound (pairError (∑ i, q i))
  /-- A challenge of the stage in its set makes the run go wrong. -/
  bad : ∀ (O : blake3.Tables) (s : Stages), run O s →
    Wrong O s → Breaks ways (pairEvents ++ extra) (G.logFrom O [])

abbrev StageTies (scales : ℕ) (key : Key) (A : Adversary) :=
  StageProof (pointsFirst scales key A)
    (fun O s => s.Run O key scales (A.runTables O).1 (A.runTables O).2)

section
variable {G : Blake3Comp (Outcome (List (List Fp)) (List UInt8))}
  {run : blake3.Tables → Stages → Prop}

/-- **The ties of two lists of classes, one after the other.** The ways and the added events
of the first come first, and a challenge of either in its set makes the run go wrong. A stage
whose classes are tied apart is put together with it. -/
def StageProof.append {classes classes' : List Class}
    {Wrong Wrong' : blake3.Tables → Stages → Prop} (T : StageProof G run classes Wrong)
    (T' : StageProof G run classes' Wrong') :
    StageProof G run (classes ++ classes') (fun O s => Wrong O s ∨ Wrong' O s) where
  ways := T.ways ++ T'.ways
  terms_eq := by rw [List.map_append, T.terms_eq, T'.terms_eq, Class.terms_append]
  le w hw q hq := by
    rcases List.mem_append.mp hw with hw | hw
    · exact T.le w hw hq
    · exact T'.le w hw hq
  extra := T.extra ++ T'.extra
  extra_le B hB q hq := by
    rcases List.mem_append.mp hB with hB | hB
    · exact T.extra_le B hB hq
    · exact T'.extra_le B hB hq
  bad O s hrun hwrong := by
    rcases hwrong with hwrong | hwrong
    · refine (T.bad O s hrun hwrong).mono (fun w hw => List.mem_append_left _ hw) fun B hB => ?_
      rcases List.mem_append.mp hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (List.mem_append_left _ hB)
    · refine (T'.bad O s hrun hwrong).mono (fun w hw => List.mem_append_right _ hw)
        fun B hB => ?_
      rcases List.mem_append.mp hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (List.mem_append_right _ hB)

/-- The ties of a stage are ties for the same classes written another way, and for a `Wrong`
that says no more. -/
def StageProof.ofImp {classes classes' : List Class}
    {Wrong Wrong' : blake3.Tables → Stages → Prop} (T : StageProof G run classes Wrong)
    (hclasses : classes' = classes) (himp : ∀ O s, Wrong' O s → Wrong O s) :
    StageProof G run classes' Wrong' where
  ways := T.ways
  terms_eq := by rw [T.terms_eq, hclasses]
  le := T.le
  extra := T.extra
  extra_le := T.extra_le
  bad O s hrun hwrong := T.bad O s hrun (himp O s hwrong)

/-- **The ways of a stage charge only the queries of the stage**, whose transcript has the
context `k`: each way charges such a query its term, and any other query nothing
(`Way.OfStage`). -/
def StageProof.OfStage {classes : List Class} {Wrong : blake3.Tables → Stages → Prop}
    (T : StageProof G run classes Wrong) (k : Context) : Prop :=
  ∀ w ∈ T.ways, w.OfStage k

/-- **The ways of a stage together charge a query of the stage `δ`**, and any other query
nothing, for the stage whose transcript has the context `k`. The sum of the terms is such a
`δ` for ways that charge only the queries of the stage (`Way.charged_of_ofStage`), and a
smaller one serves when the ways have sets for different queries of the stage. -/
def StageProof.ChargedBy {classes : List Class} {Wrong : blake3.Tables → Stages → Prop}
    (T : StageProof G run classes Wrong) (k : Context) (δ : ℚ≥0) : Prop :=
  Charged (fun log => ∃ w ∈ T.ways, w.Bad log) (stageCharge k (bound δ))

end

/-- The bounds of a list of ways for one count add up to the count times the sum of their
terms. -/
theorem sum_bound_ways (n : ℕ) (ways : List Way) :
    (ways.map fun w => bound (n * w.term.error)).sum
      = bound (n * ((ways.map Way.term).map Term.error).sum) := by
  induction ways with
  | nil => simp [bound]
  | cons w ways ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.map_cons, List.sum_cons, mul_add,
      bound_add]

/-! ## The ties of the verifier -/

/-- **The ties of the verifier's challenges**, for a key and an adversary: the ties of the five
stages together. `ways` are the classes, one for each term of `terms key`, and `le` bounds the
chance that the log is bad in one, in the game that asks for the binding points first, by the
verifier's error without the events of two queries. `extra` are the events of
two queries that the ties add to the eight of `pairEvents`. For each stage from the third to
the sixth, a challenge of the stage in its set, for the committed message of the run, makes
the log bad in a class, or is an event of two queries. For the opening, the packed claim holds
of the committed message, or the run went wrong. `Tied.ofStages` builds it from the ties of
the five stages. -/
structure Tied (scales : ℕ) (key : Key) (A : Adversary) (P : KeyParts key) where
  /-- The classes of challenges, each a way for a run to go wrong. -/
  ways : List Way
  /-- The chance that the log is bad in a class is at most the verifier's error for the key,
  without the events of two queries. -/
  le : ∀ {q : Blake3Oracle → ℕ}, (game scales key A).QueryBound q →
    ((pointsFirst scales key A).runRandom []).toOuterMeasure {y | ∃ w ∈ ways, w.Bad y.2}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) 0)
  /-- The events of two queries that the ties add to the eight of `pairEvents`. -/
  extra : List (blake3.Log → Prop)
  /-- The chance of an added event is at most that of two answers that agree. -/
  extra_le : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst scales key A).QueryBound q →
    ((pointsFirst scales key A).runRandom []).toOuterMeasure {y | B y.2}
      ≤ bound (pairError (∑ i, q i))
  /-- The third stage: a challenge in its set makes the run go wrong. -/
  pallas : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key scales (A.runTables O).1 (A.runTables O).2 → pallasWrongOf scales key A P O s →
      Breaks ways (pairEvents ++ extra) (logOf scales key A O)
  /-- The fourth stage. -/
  bitSumcheck : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key scales (A.runTables O).1 (A.runTables O).2 → bitSumcheckWrongOf scales key A P O s →
      Breaks ways (pairEvents ++ extra) (logOf scales key A O)
  /-- The fifth stage. -/
  bitz : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key scales (A.runTables O).1 (A.runTables O).2 → bitzWrongOf scales key A P O s →
      Breaks ways (pairEvents ++ extra) (logOf scales key A O)
  /-- The sixth stage. -/
  ringSwitch : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key scales (A.runTables O).1 (A.runTables O).2 → ringSwitchWrongOf scales key A P O s →
      Breaks ways (pairEvents ++ extra) (logOf scales key A O)
  /-- The opening: the packed claim holds of the committed message, or the run went wrong. -/
  opening : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key scales (A.runTables O).1 (A.runTables O).2 → openingWrongOf scales key A O s →
      Breaks ways (pairEvents ++ extra) (logOf scales key A O)

/-- **The ties of the verifier, from the ties of its five stages.** The ways are the stages'
ways in the order of the stages, and so are the added events. The ways of the fourth, the fifth
and the sixth stage charge only the queries of their own stage (`hbits`, `hbitz`, `hsixth`):
those of the fourth and of the sixth the sum of their terms, and those of the fifth
`Counts.bitzError` together. So together they charge a query of the game the largest of the
three at most (`Counts.stageError`), and a query of a binding point nothing. Those of the
third stage and of the opening count the budget. So the chance that the log is bad in a way is
at most the verifier's error for the key. A run that went wrong in a stage's ways went wrong
in the verifier's. -/
def Tied.ofStages (P : KeyParts key)
    (pallas : StageTies scales key A P.counts.pallas (pallasWrongOf scales key A P))
    (bitSumcheck : StageTies scales key A P.counts.bitSumcheck (bitSumcheckWrongOf scales key A P))
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbits : bitSumcheck.OfStage .circuitProof)
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch) : Tied scales key A P where
  ways := pallas.ways ++ bitSumcheck.ways ++ bitz.ways ++ ringSwitch.ways ++ opening.ways
  le := fun {q} hq => by
    have hfull := queryBound_pointsFirst hq
    -- The ways of the fourth, the fifth and the sixth stage, with the queries of the game: a
    -- query is of one stage at most, and a query of a binding point is of none of the three.
    have hown : ((pointsFirst scales key A).runRandom []).toOuterMeasure
          {y | (∃ w ∈ bitSumcheck.ways, w.Bad y.2)
            ∨ (∃ w ∈ bitz.ways, w.Bad y.2) ∨ ∃ w ∈ ringSwitch.ways, w.Bad y.2}
        ≤ ((∑ i, q i : ℕ) : ℝ≥0∞)
          * max (max (bound ((bitSumcheck.ways.map Way.term).map Term.error).sum)
              (bound P.counts.bitzError))
            (bound ((ringSwitch.ways.map Way.term).map Term.error).sum) :=
      ((Way.charged_of_ofStage hbits).or
        (hbitz.or (Way.charged_of_ofStage hsixth))).prob_le
        (P := Counted)
        (fun log x _ _ _ =>
          stageCharge_add_add_le (by decide) (by decide) (by decide) _ _ _ log x)
        (fun log x _ _ hx => by
          have hstage := stageOf_of_not_counted hx log
          show stageCharge _ _ log x + (stageCharge _ _ log x + stageCharge _ _ log x) = 0
          rw [stageCharge_of_ne hstage (by decide), stageCharge_of_ne hstage (by decide),
            stageCharge_of_ne hstage (by decide), add_zero, add_zero])
        (chargeBound_pointsFirst hq)
    -- The ways of the third stage and of the opening, with the budget.
    have hrest := toOuterMeasure_exists_mem_le ((pointsFirst scales key A).runRandom [])
      (pallas.ways ++ opening.ways)
      (fun w => {y | w.Bad y.2})
      (fun w => bound (((∑ i, q i) + 2 * q .transcript : ℕ) * w.term.error)) fun w hw => by
        have h : ((pointsFirst scales key A).runRandom []).toOuterMeasure {y | w.Bad y.2}
            ≤ bound ((∑ j, (if j = .transcript then 3 * q .transcript else q j) : ℕ)
              * w.term.error) := by
          rcases List.mem_append.mp hw with hw | hw
          · exact pallas.le w hw hfull
          · exact opening.le w hw hfull
        rwa [sum_pointsFirst_budget] at h
    have hsub : {y : Outcome (List (List Fp)) (List UInt8) × blake3.Log |
          ∃ w ∈ pallas.ways ++ bitSumcheck.ways ++ bitz.ways ++ ringSwitch.ways ++ opening.ways,
            w.Bad y.2}
        ⊆ {y | (∃ w ∈ bitSumcheck.ways, w.Bad y.2)
            ∨ (∃ w ∈ bitz.ways, w.Bad y.2) ∨ ∃ w ∈ ringSwitch.ways, w.Bad y.2}
          ∪ {y | ∃ w ∈ pallas.ways ++ opening.ways, y ∈ {y | w.Bad y.2}} := by
      rintro y ⟨w, hw, hbad⟩
      simp only [List.mem_append] at hw
      rcases hw with (((hw | hw) | hw) | hw) | hw
      · exact Or.inr ⟨w, List.mem_append_left _ hw, hbad⟩
      · exact Or.inl (Or.inl ⟨w, hw, hbad⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨w, hw, hbad⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨w, hw, hbad⟩))
      · exact Or.inr ⟨w, List.mem_append_right _ hw, hbad⟩
    have hterms : (pallas.ways ++ opening.ways).map Way.term
        = Class.terms P.counts.thrice := by
      rw [List.map_append, pallas.terms_eq, opening.terms_eq, Counts.thrice,
        Class.terms_append]
    refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
      ((add_le_add hown hrest).trans_eq ?_))
    rw [sum_bound_ways, hterms, bitSumcheck.terms_eq, ringSwitch.terms_eq,
      ← bound_max, ← bound_max, ← bound_natCast (∑ i, q i), ← bound_mul, ← bound_add,
      verifierError_eq P.ofKey?_eq, Counts.error, epsilon]
    simp [Counts.stageError, sixthClasses]
  extra := pallas.extra ++ bitSumcheck.extra ++ bitz.extra ++ ringSwitch.extra ++ opening.extra
  extra_le B hB := by
    simp only [List.mem_append] at hB
    rcases hB with (((hB | hB) | hB) | hB) | hB
    · exact pallas.extra_le B hB
    · exact bitSumcheck.extra_le B hB
    · exact bitz.extra_le B hB
    · exact ringSwitch.extra_le B hB
    · exact opening.extra_le B hB
  pallas O s hrun hwrong :=
    (pallas.bad O s hrun hwrong).mono (fun w hw => by simp [hw])
      (fun B hB => by simp only [List.mem_append] at hB ⊢; tauto)
  bitSumcheck O s hrun hwrong :=
    (bitSumcheck.bad O s hrun hwrong).mono (fun w hw => by simp [hw])
      (fun B hB => by simp only [List.mem_append] at hB ⊢; tauto)
  bitz O s hrun hwrong :=
    (bitz.bad O s hrun hwrong).mono (fun w hw => by simp [hw])
      (fun B hB => by simp only [List.mem_append] at hB ⊢; tauto)
  ringSwitch O s hrun hwrong :=
    (ringSwitch.bad O s hrun hwrong).mono (fun w hw => by simp [hw])
      (fun B hB => by simp only [List.mem_append] at hB ⊢; tauto)
  opening O s hrun hwrong :=
    (opening.bad O s hrun hwrong).mono (fun w hw => by simp [hw])
      (fun B hB => by simp only [List.mem_append] at hB ⊢; tauto)

/-- The events that the ties of the five stages add are as many as the stages add. -/
theorem Tied.length_extra_ofStages (P : KeyParts key)
    (pallas : StageTies scales key A P.counts.pallas (pallasWrongOf scales key A P))
    (bitSumcheck : StageTies scales key A P.counts.bitSumcheck (bitSumcheckWrongOf scales key A P))
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbits : bitSumcheck.OfStage .circuitProof)
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch) :
    (Tied.ofStages P pallas bitSumcheck bitz ringSwitch opening hbits hbitz hsixth).extra.length
      = pallas.extra.length + bitSumcheck.extra.length + bitz.extra.length
        + ringSwitch.extra.length + opening.extra.length := by
  simp only [Tied.ofStages, List.length_append]

/-! ## The reductions of the verifier -/

/-- **The reductions of Hinoki's verifier**, in the game that asks for the binding points
first: `ReductionsAsking` for a key, with the committed message of the opening, the stages'
claims, the classes of the ties, and the eight events of two queries with those that the ties
add. The chance of the classes is the verifier's error for the key without the events of two
queries. The budget is the game's queries, and two more for each of its queries to the
transcript oracle. -/
def reductions (P : KeyParts key) (T : Tied scales key A P)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ReductionsAsking (bindingPre key) scales key A
      (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) 0)
      ((∑ i, q i) + 2 * q .transcript) (List F128) where
  committed log out := Beep.Join.messageOfBytes scales key log out.2
  relation := relationOf key P
  pallasClaim := pallasHolds scales key A P
  bitSumcheckClaim := bitSumcheckHolds scales key A P
  bitzClaim := bitzHolds scales key A P
  packedClaim := packedHolds scales key A
  classes := T.ways
  pairs := pairEvents ++ T.extra
  classes_le := T.le hq
  pairs_le B hB := by
    rcases List.mem_append.mp hB with hB | hB
    · exact pairEvents_le (queryBound_pointsFirst hq) (le_of_eq (sum_pointsFirst_budget q)) B hB
    · have h := T.extra_le B hB (queryBound_pointsFirst hq)
      rwa [sum_pointsFirst_budget] at h
  pallas O haccepts hclaim := by
    obtain ⟨s, -, -, hrun, -⟩ := stages_of_verify haccepts
    obtain ⟨hpallas, hbinary⟩ := hclaim s hrun
    rcases equationsHold_or_pallasWrong hrun.pallas (Key.of_soundnessConditions hkey).1 hrange
        (Key.of_soundnessConditions hkey).2.1 _ _
        (fun i hi => Bitz.Join.slotValues_of_le key.relation _ hi) hpallas with heq | hwrong
    · exact .inl ⟨heq, hbinary⟩
    · exact .inr (T.pallas O s hrun hwrong)
  bitSumcheck O haccepts hclaim := by
    by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf scales key A O)
    · exact .inr hbreaks
    · refine .inl fun s hrun => ?_
      obtain ⟨hfourth, hbinary⟩ := hclaim s hrun
      rcases pallasClaim_or_wrong hrun.reductions P.layout_eq
          ((Key.of_soundnessConditions hkey).2.2 P.layout P.layout_eq) _ hfourth with
        h | hwrong
      · exact ⟨h, hbinary⟩
      · exact absurd (T.bitSumcheck O s hrun hwrong) hbreaks
  bitz O haccepts hclaim := by
    by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf scales key A O)
    · exact .inr hbreaks
    · refine .inl fun s hrun => ?_
      obtain ⟨hbitz, hbinary⟩ := hclaim s hrun
      rcases bitSumcheckClaim_or_wrong htest hrun.reductions P.layout_eq hbitz with h | hwrong
      · exact ⟨h, hbinary⟩
      · exact absurd (T.bitz O s hrun hwrong) hbreaks
  ringSwitch O haccepts hclaim := by
    by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf scales key A O)
    · exact .inr hbreaks
    · refine .inl fun s hrun => ?_
      rcases bitzHolds_or_wrong hrun.reductions P.layout_eq P.setup_eq
          (hclaim s hrun) with h | hwrong
      · exact h
      · exact absurd (T.ringSwitch O s hrun hwrong) hbreaks
  opening O haccepts := by
    by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf scales key A O)
    · exact .inr hbreaks
    · refine .inl fun s hrun => ?_
      by_contra hwrong
      exact hbreaks (T.opening O s hrun hwrong)

/-- **Soundness of Hinoki's verifier with the extractor's message, from the ties of the verifier.**
As `soundness_of_tied_prob_le`, with the message given: the adversary gets the verifier to accept
public inputs for which the statement does not hold of the message that the extractor reads from
the log of the game and the proof's bytes (`Beep.Join.messageOfBytes`), with the same bound. -/
theorem soundness_of_tied_extract_prob_le (P : KeyParts key) (T : Tied scales key A P)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + T.extra.length)) := by
  have h := (reductions P T hkey hrange htest hq).committed_prob_le
  have hpairs : (reductions P T hkey hrange htest hq).pairs.length
      = pairs + T.extra.length := by
    change (pairEvents ++ T.extra).length = _
    rw [List.length_append, length_pairEvents]
    rfl
  rw [hpairs, verifierError_zero_add] at h
  refine (event_prob_le_of_tables_log (pointsFirst scales key A) (game scales key A) fun O hO =>
      ?_).trans h
  have hrun : (pointsFirst scales key A).runTables O = (game scales key A).runTables O :=
    runTables_intercept _ _ _
  rw [game, runTables_soundnessGame] at hO
  have haccepts : Accepts scales key A O := hO.1
  rw [hrun, game, runTables_soundnessGame]
  refine ⟨hO.1, ?_⟩
  change ¬relationOf key P (A.runTables O).1
    (Beep.Join.messageOfBytes scales key ((pointsFirst scales key A).logFrom O []) (A.runTables
        O).2)
  rw [← messageOfBytes_pointsFirst haccepts]
  exact hO.2

/-- **Soundness of Hinoki's verifier, from the ties of the verifier.** As
`verify_soundness_prob_le`, for the ties of the five stages given together. It follows from
`soundness_of_tied_extract_prob_le`, whose event contains this one. -/
theorem soundness_of_tied_prob_le (P : KeyParts key) (T : Tied scales key A P)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + T.extra.length)) :=
  (PMF.toOuterMeasure_mono _ fun _ hy => And.intro hy.1.1 fun h => hy.1.2 ⟨_, h⟩).trans
    (soundness_of_tied_extract_prob_le P T hkey hrange htest hq)

/-- **Soundness of Hinoki's verifier with the extractor's message, under the named hypotheses.** As
`verify_soundness_prob_le`, with the message that the extractor reads from the log of the game
and the proof's bytes (`Beep.Join.messageOfBytes`), and the same bound.

The statement of `verify_soundness_prob_le`: Let the game of an
adversary and the verifier of a key ask at most `q i` queries to each oracle `i`. Then the
adversary gets the verifier to accept public inputs for which the statement holds of no
message with probability at most `verifierError key queries budget (pairs + extra)`, where
the queries are `∑ i, q i`, the budget is `∑ i, q i + 2 * q .transcript`, and `extra` counts
the events of two queries that the ties of the five stages add to the eight of `pairs`.

The ties of each of the five stages (`StageTies`) are hypotheses here, with the charges of the
ways of the fourth, the fifth and the sixth stage (`hbits`, `hbitz`, `hsixth`), and
`verify_soundness_tied_prob_le` puts in the ties that are built. Not proved: that the seven bases of
the test of primality are enough, and the conditions on the key, which are computed for a key. -/
theorem verify_soundness_extract_prob_le (P : KeyParts key)
    (pallas : StageTies scales key A P.counts.pallas (pallasWrongOf scales key A P))
    (bitSumcheck : StageTies scales key A P.counts.bitSumcheck (bitSumcheckWrongOf scales key A P))
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbits : bitSumcheck.OfStage .circuitProof)
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + (pallas.extra.length + bitSumcheck.extra.length + bitz.extra.length
          + ringSwitch.extra.length + opening.extra.length))) := by
  have h := soundness_of_tied_extract_prob_le P
    (Tied.ofStages P pallas bitSumcheck bitz ringSwitch opening hbits hbitz hsixth) hkey hrange
    htest hq
  rwa [Tied.length_extra_ofStages] at h

/-- **Soundness of Hinoki's verifier, under the named hypotheses.** Let the game of an
adversary and the verifier of a key ask at most `q i` queries to each oracle `i`. Then the
adversary gets the verifier to accept public inputs for which the statement holds of no
message with probability at most `verifierError key queries budget (pairs + extra)`, where
the queries are `∑ i, q i`, the budget is `∑ i, q i + 2 * q .transcript`, and `extra` counts
the events of two queries that the ties of the five stages add to the eight of `pairs`.

The ties of each of the five stages (`StageTies`) are hypotheses here, with the charges of the
ways of the fourth, the fifth and the sixth stage (`hbits`, `hbitz`, `hsixth`), and
`verify_soundness_tied_prob_le` puts in the ties that are built. Not proved: that the seven bases of
the test of primality are enough, and the conditions on the key, which are computed for a key. It
follows from `verify_soundness_extract_prob_le`, whose event contains this one. -/
theorem verify_soundness_prob_le (P : KeyParts key)
    (pallas : StageTies scales key A P.counts.pallas (pallasWrongOf scales key A P))
    (bitSumcheck : StageTies scales key A P.counts.bitSumcheck (bitSumcheckWrongOf scales key A P))
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbits : bitSumcheck.OfStage .circuitProof)
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + (pallas.extra.length + bitSumcheck.extra.length + bitz.extra.length
          + ringSwitch.extra.length + opening.extra.length))) :=
  (PMF.toOuterMeasure_mono _ fun _ hy => And.intro hy.1.1 fun h => hy.1.2 ⟨_, h⟩).trans
    (verify_soundness_extract_prob_le P pallas bitSumcheck bitz ringSwitch opening hbits hbitz
      hsixth hkey hrange htest hq)

end PQZcash.Hinoki.Composition

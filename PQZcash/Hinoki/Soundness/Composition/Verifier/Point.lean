module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Model
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Queries
public import PQZcash.Hinoki.Soundness.Composition.Verifier.States
public import PQZcash.Hinoki.Soundness.Pallas.Batch

@[expose] public section

/-!
# The tie of the point that batches the equations

The first challenges of the verifier after its start are the coordinates of the point whose
weights batch the equations of the compiled circuit (`Relation.batch`): one sample of 64 bytes
for each, from the circuit transcript after the first proof of work. The lemma of the batch,
`Pallas.zeroBelow_or_mem_of_batch`, says that a batch of values that is zero has all values
zero, or a coordinate is in a set of at most one element (`Pallas.foldSet`), which the values
and the coordinates before fix. This file ties that class to the log of the game.

* `afterChallenges t blocks` is the transcript after samples of 64 bytes with the answers
  `blocks`, and `challengeBlocks O t count` and `challengeQueries O t count` are the answers
  and the queries of `count` such samples in turn against `O`. `batch_of_challengeBlocks` says
  that the weights of `Relation.batch` are those of the point that these answers give, and
  that these queries are queries of the batch, and `transcript_batch` that the batch leaves the
  transcript after these samples. `pointState O t i` is the state that coordinate `i` is
  sampled from.
* `startState` is the circuit transcript that an accepted start leaves, by its header, the seed
  that the proof of work sampled, and the nonce (`start_eq_startState`), and `inputsMessages`
  is the part of the header that spells the public inputs. `pointData_eq`: the state of a
  coordinate determines the public inputs and the answers before it.
* `pointSets key table i` gives a state the set of coordinate `i`, for values of the equations
  that `table` gives from the log before the query, the state and the public inputs.
  `ncard_pointSets_le`: it has at most one element. `pointWay key table i` is the class, and
  `pointWay_le` bounds its chance by the number of queries times `Term.pallas 1`.
* `pointWay_bad` is the tie for one coordinate: in an accepted run, a coordinate in its set,
  for the values that `table` gives from the log before the coordinate's query, makes the log
  bad in the class of the coordinate. The log is that of any computation that asks the
  verifier's queries, as the game does (`mem_queries_game`) and the game that asks for the
  binding points first.
* `zero_or_mem_of_sampled_batch` is the lemma of the batch at the sampled point: if the batch
  of `values` is zero, then every equation's value is zero, or a coordinate that the answer to
  its sample gives is in its set.

## What is proved, and what is not

The tie holds for every key whose domain is shorter than `2 ^ 64` bytes, every computation
that asks the verifier's queries and every function `table`. Its hypothesis `hmem` is that the
coordinate is in the set for the values that `table` gives from the log before its query. The
lemma of the batch is for any `values`. That they are the values of the equations at a
committed message, and that a message read from the log before a query is that message, is not
proved here: `PQZcash/Hinoki/Soundness/Composition/Verifier/PallasPoint.lean` supplies the `table`
that reads the message from the log (`equationsAt`), and proves the tie for it (`point_breaks`).
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (eqTable foldSet tableAt ZeroBelow)

variable {scales : ℕ} {M : StageModel} {prover : Adversary}

/-! ## Samples of 64 bytes in turn -/

/-- The transcript after a sample of 64 bytes whose query got the answer `block`. -/
def afterChallenge (t : Transcript) (block : Block) : Transcript :=
  { t with history := t.history ++ [.sampled (firstBytes 64 (le_refl 64) block).toList] }

/-- The transcript after samples of 64 bytes whose queries got the answers `blocks`. -/
def afterChallenges (t : Transcript) (blocks : List Block) : Transcript :=
  blocks.foldl afterChallenge t

/-- The answers to the queries of `count` samples of 64 bytes in turn, from the state `t`. -/
def challengeBlocks (O : blake3.Tables) (t : Transcript) : ℕ → List Block
  | 0 => []
  | count + 1 => O .transcript (t.sampleQuery 64)
      :: challengeBlocks O (afterChallenge t (O .transcript (t.sampleQuery 64))) count

/-- The queries of `count` samples of 64 bytes in turn, from the state `t`. -/
def challengeQueries (O : blake3.Tables) (t : Transcript) : ℕ → List blake3.Query
  | 0 => []
  | count + 1 => ⟨.transcript, t.sampleQuery 64⟩
      :: challengeQueries O (afterChallenge t (O .transcript (t.sampleQuery 64))) count

/-- The state that sample `i` is taken from, in samples of 64 bytes in turn from `t`. -/
def pointState (O : blake3.Tables) (t : Transcript) (i : ℕ) : Transcript :=
  afterChallenges t (challengeBlocks O t i)

/-- There is an answer for each sample. -/
theorem length_challengeBlocks (O : blake3.Tables) (t : Transcript) (count : ℕ) :
    (challengeBlocks O t count).length = count := by
  induction count generalizing t with
  | zero => rfl
  | succ count ih => exact congrArg Nat.succ (ih _)

/-- A sample of 64 bytes keeps a transcript valid. -/
theorem valid_afterChallenge {t : Transcript} (ht : t.Valid) (block : Block) :
    (afterChallenge t block).Valid := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · rw [List.mem_singleton.mp he]
    change (firstBytes 64 (le_refl 64) block).toList.length < 2 ^ 64
    rw [Vector.length_toList]
    norm_num

/-- Samples of 64 bytes keep a transcript valid. -/
theorem valid_afterChallenges {t : Transcript} (ht : t.Valid) (blocks : List Block) :
    (afterChallenges t blocks).Valid := by
  induction blocks generalizing t with
  | nil => exact ht
  | cons block blocks ih => exact ih (valid_afterChallenge ht block)

/-- Samples of 64 bytes keep the context. -/
theorem context_afterChallenges (t : Transcript) (blocks : List Block) :
    (afterChallenges t blocks).context = t.context := by
  induction blocks generalizing t with
  | nil => rfl
  | cons block blocks ih => exact ih (afterChallenge t block)

/-- Samples of 64 bytes add their outputs to the history. -/
theorem history_afterChallenges (t : Transcript) (blocks : List Block) :
    (afterChallenges t blocks).history
      = t.history ++ blocks.map fun block =>
        Transcript.Entry.sampled (firstBytes 64 (le_refl 64) block).toList := by
  induction blocks generalizing t with
  | nil => exact (List.append_nil _).symm
  | cons block blocks ih =>
    refine (ih (afterChallenge t block)).trans ?_
    change (t.history ++ [_]) ++ _ = _
    rw [List.append_assoc, List.map_cons, List.singleton_append]

/-- The answer to sample `i` is the answer to the query of a sample from `pointState O t i`. -/
theorem getElem?_challengeBlocks (O : blake3.Tables) (count : ℕ) (t : Transcript) (i : ℕ)
    (hi : i < count) :
    (challengeBlocks O t count)[i]?
      = some (O .transcript ((pointState O t i).sampleQuery 64)) := by
  induction count generalizing t i with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ count ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ i (Nat.lt_of_succ_lt_succ hi)

/-- The first answers of samples in turn are the answers of fewer samples. -/
theorem take_challengeBlocks (O : blake3.Tables) (count : ℕ) (t : Transcript) (i : ℕ)
    (hi : i ≤ count) : (challengeBlocks O t count).take i = challengeBlocks O t i := by
  induction count generalizing t i with
  | zero =>
    rw [Nat.le_zero.mp hi]
    rfl
  | succ count ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (List.cons _) (ih _ i (Nat.le_of_succ_le_succ hi))

/-- The query of sample `i` is among the queries of the samples. -/
theorem mem_challengeQueries (O : blake3.Tables) (count : ℕ) (t : Transcript) (i : ℕ)
    (hi : i < count) :
    (⟨.transcript, (pointState O t i).sampleQuery 64⟩ : blake3.Query)
      ∈ challengeQueries O t count := by
  induction count generalizing t i with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ count ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih _ i (Nat.lt_of_succ_lt_succ hi))

/-! ## The batch of a run -/

/-- **The loop that samples the point.** A loop that takes a sample of 64 bytes at each turn,
and adds the challenge that it gives to an array, leaves the state after the samples, has added
the challenges of the answers in order, and makes the queries of the samples. -/
theorem sampleLoop (O : blake3.Tables) (h64 : 64 ≤ 64) (l : List ℕ) (t : Transcript)
    (point : Array Fp) :
    ((forIn l (t, point) fun (_ : ℕ) (s : Transcript × Array Fp) =>
        (s.1.sample 64 h64 >>= fun x =>
          Pure.pure (ForInStep.yield (x.2, s.2.push (Pallas.challengeOf x.1)))
            : Blake3Comp (ForInStep (Transcript × Array Fp)))).runTables O).1
        = afterChallenges t (challengeBlocks O t l.length)
      ∧ ((forIn l (t, point) fun (_ : ℕ) (s : Transcript × Array Fp) =>
        (s.1.sample 64 h64 >>= fun x =>
          Pure.pure (ForInStep.yield (x.2, s.2.push (Pallas.challengeOf x.1)))
            : Blake3Comp (ForInStep (Transcript × Array Fp)))).runTables O).2.toList
        = point.toList ++ (challengeBlocks O t l.length).map pallasOfBlock
      ∧ (forIn l (t, point) fun (_ : ℕ) (s : Transcript × Array Fp) =>
        (s.1.sample 64 h64 >>= fun x =>
          Pure.pure (ForInStep.yield (x.2, s.2.push (Pallas.challengeOf x.1)))
            : Blake3Comp (ForInStep (Transcript × Array Fp)))).queries O
        = challengeQueries O t l.length := by
  induction l generalizing t point with
  | nil =>
    rw [List.forIn_nil]
    exact ⟨rfl, (List.append_nil _).symm, rfl⟩
  | cons a l ih =>
    obtain ⟨hstate, hpoint, hqueries⟩ := ih (afterChallenge t (O .transcript (t.sampleQuery 64)))
      (point.push (pallasOfBlock (O .transcript (t.sampleQuery 64))))
    rw [List.forIn_cons, runTables_bind, queries_bind]
    refine ⟨hstate, ?_, ?_⟩
    · refine hpoint.trans ?_
      rw [Array.toList_push, List.append_assoc]
      rfl
    · exact congrArg (List.cons _) hqueries

/-- **The batch of a run is at the point of its samples.** Against the functions `O` and from
the state `t`, the weights that `Relation.batch` gives the equations are those of the point
whose coordinates are the challenges of the answers `challengeBlocks O t`, one for each bit of
an equation's index, and the queries of those samples are queries of the batch. -/
theorem batch_of_challengeBlocks (O : blake3.Tables) (r : Relation)
    (publicInputs : List (List Fp)) (t : Transcript) :
    ((r.batch publicInputs t).runTables O).1.equations
        = eqTable ((challengeBlocks O t (arity r.equations.size)).map pallasOfBlock)
      ∧ ∀ x ∈ challengeQueries O t (arity r.equations.size),
        x ∈ (r.batch publicInputs t).queries O := by
  obtain ⟨-, hpoint, hqueries⟩ := sampleLoop O (le_refl 64)
    (List.range' 0 (arity r.equations.size)) t #[]
  rw [List.length_range'] at hpoint hqueries
  constructor
  · unfold Relation.batch
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one, runTables_bind, runTables_pure]
    exact congrArg eqTable hpoint
  · intro x hx
    unfold Relation.batch
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one, queries_bind]
    refine List.mem_append_left _ ?_
    rw [← hqueries] at hx
    exact hx

/-- The transcript that the batch of the equations leaves: the transcript that it took, after
the samples of its point. -/
theorem transcript_batch (O : blake3.Tables) (r : Relation) (publicInputs : List (List Fp))
    (t : Transcript) :
    ((r.batch publicInputs t).runTables O).2
      = afterChallenges t (challengeBlocks O t (arity r.equations.size)) := by
  obtain ⟨hstate, -, -⟩ :=
    sampleLoop O (le_refl 64) (List.range' 0 (arity r.equations.size)) t #[]
  rw [List.length_range'] at hstate
  unfold Relation.batch
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, runTables_bind, runTables_pure]
  exact hstate

/-! ## The state of a coordinate, and what it determines -/

/-- The messages of the public inputs in the header of the circuit transcript: for each
column its length in 8 bytes, and then its cells. -/
def inputsMessages (publicInputs : List (List Fp)) : List (List UInt8) :=
  publicInputs.flatMap fun column => encodeU64 column.length :: column.map Verifier.cellBytes

/-- The circuit transcript that an accepted start leaves: the header, the 32 bytes that the
proof of work sampled, and the nonce. -/
def startState (key : Verifier.KeyHeader) (publicInputs : List (List Fp)) (proof : Proof)
    (seed : Vector UInt8 32) : Transcript :=
  ⟨.circuitProof, (Verifier.header key publicInputs proof).map .absorbed
    ++ [.sampled seed.toList, .absorbed (encodeU64 proof.nonce.toNat)]⟩

/-- The transcript of an accepted start is `startState` of some seed. -/
theorem start_eq_startState {O : blake3.Tables} {key : Verifier.KeyHeader}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript}
    (h : (Verifier.start key publicInputs proof).runTables O = some t) :
    ∃ seed : Vector UInt8 32, t = startState key publicInputs proof seed := by
  obtain ⟨seed, hcontext, hhistory, -⟩ := Verifier.history_of_start h
  refine ⟨seed, ?_⟩
  obtain ⟨context, history⟩ := t
  dsimp only at hcontext hhistory
  rw [hcontext, hhistory]
  rfl

/-- **The state of a coordinate determines the public inputs and the answers before it.** Two
states of the same key that are after the same number of samples from an accepted start, and
that are the same state, have the same public inputs and the same answers. -/
theorem pointData_eq {key : Verifier.KeyHeader} {publicInputs publicInputs' : List (List Fp)}
    {proof proof' : Proof} {seed seed' : Vector UInt8 32} {blocks blocks' : List Block}
    (hlength : blocks.length = blocks'.length)
    (h : afterChallenges (startState key publicInputs proof seed) blocks
      = afterChallenges (startState key publicInputs' proof' seed') blocks') :
    publicInputs = publicInputs' ∧ blocks = blocks' := by
  have hhistory := congrArg Transcript.history h
  rw [history_afterChallenges, history_afterChallenges] at hhistory
  obtain ⟨hstart, hblocks⟩ := List.append_inj' hhistory
    (by rw [List.length_map, List.length_map, hlength])
  obtain ⟨hheader, -⟩ := List.append_inj' (s₁ := (Verifier.header key publicInputs proof).map
    Transcript.Entry.absorbed) (s₂ := (Verifier.header key publicInputs' proof').map
    Transcript.Entry.absorbed) hstart rfl
  have hmessages : Verifier.header key publicInputs proof
      = Verifier.header key publicInputs' proof' :=
    List.map_injective_iff.mpr (fun a b hab => by injection hab) hheader
  refine ⟨(Verifier.header_inj hmessages).2.2.2.2.1, ?_⟩
  refine List.map_injective_iff.mpr (fun b b' hbb => ?_) hblocks
  have hbytes : (firstBytes 64 (le_refl 64) b).toList = (firstBytes 64 (le_refl 64) b').toList := by
    injection hbb
  have hvectors := Vector.toList_inj.mp hbytes
  rwa [firstBytes_all, firstBytes_all] at hvectors

/-! ## The class of a coordinate -/

/-- What gives the state of a coordinate of the point: the public inputs, the proof, the seed
that the first proof of work sampled, and the answers to the samples before the coordinate. -/
structure PointData where
  /-- The public inputs. -/
  publicInputs : List (List Fp)
  /-- The proof, of which the header has the root, the mixer seed and the binding values. -/
  proof : Proof
  /-- The 32 bytes that the first proof of work sampled. -/
  seed : Vector UInt8 32
  /-- The answers to the samples before the coordinate. -/
  blocks : List Block

/-- The state that the coordinate is sampled from, for a key. -/
def PointData.state (d : PointData) (key : Key) : Transcript :=
  afterChallenges (startState key.header d.publicInputs d.proof d.seed) d.blocks

/-- **The set of a coordinate of the point**, for the state that it is sampled from and the
log before its query: the set of `Pallas.zeroBelow_or_mem_of_batch` for coordinate `i`, with
the coordinates before that the state holds, and for the values that `table` gives from the
log, the state and the public inputs that the state holds. A state that is not the state of
coordinate `i` after an accepted start has the empty set. -/
def pointSets (key : Key) (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp) (i : ℕ)
    (log : blake3.Log) (s : Transcript) : Set Fp :=
  {c | ∃ d : PointData, (d.blocks.length = i ∧ d.state key = s)
    ∧ c ∈ (foldSet (arity key.relation.equations.size - i - 1)
      (tableAt (d.blocks.map pallasOfBlock) (table log s d.publicInputs)) : Set Fp)}

/-- **The set of a coordinate has at most one element**: the state determines the public
inputs and the coordinates before, and the set of the lemma has at most one element
(`Pallas.card_foldSet_le_one`). -/
theorem ncard_pointSets_le (key : Key)
    (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp) (i : ℕ) (log : blake3.Log)
    (s : Transcript) : (pointSets key table i log s).ncard ≤ 1 := by
  refine ncard_setOf_exists_le (P := fun d : PointData => d.blocks.length = i ∧ d.state key = s)
    ?_ ?_
  · rintro d d' ⟨hlength, hstate⟩ ⟨hlength', hstate'⟩
    obtain ⟨hinputs, hblocks⟩ := pointData_eq (hlength.trans hlength'.symm)
      (hstate.trans hstate'.symm)
    rw [hinputs, hblocks]
  · intro d _
    rw [Set.ncard_coe_finset]
    exact Pallas.card_foldSet_le_one _ _

/-- **The class of coordinate `i` of the point that batches the equations**: the answers to
the queries of that coordinate's sample that give a challenge in the coordinate's set. -/
def pointWay (key : Key) (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp) (i : ℕ) :
    Way :=
  Way.ofPallasStates (pointSets key table i) 1

/-- **The chance of the class of a coordinate.** A computation with `q j` queries to each
oracle `j` ends with a coordinate `i` in its set with probability at most the number of its
queries times `Term.pallas 1`. -/
theorem pointWay_le {α : Type} (key : Key)
    (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp) (i : ℕ) {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (pointWay key table i).Bad y.2}
      ≤ bound ((∑ j, q j : ℕ) * (Term.pallas 1).error) :=
  Way.ofPallasStates_le (ncard_pointSets_le key table i) hq

/-! ## The tie -/

/-- **A coordinate in its set makes the log bad.** Take the stages of an accepted run of the
verifier, and a computation `G` that asks the verifier's queries, as the game does. Suppose
that coordinate `i` of the point that batches the equations is in the set of the lemma, for the
values that `table` gives from the log of `G` before the coordinate's query. Then the log of
`G` is bad in the class of the coordinate. -/
theorem pointWay_bad {α : Type} {key : Key} (G : Blake3Comp α) {O : blake3.Tables}
    {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64) (hrun : s.Checked O key M prover publicInputs bytes)
    (hqueries : ∀ x ∈ (M.verify key publicInputs
        bytes).queries O, x ∈ G.queries O)
    (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp) {i : ℕ}
    (hi : i < arity key.relation.equations.size)
    (hmem : ∀ after before : blake3.Log,
      G.logFrom O [] = after
          ++ ⟨⟨.transcript, (pointState O s.start i).sampleQuery 64⟩,
            O .transcript ((pointState O s.start i).sampleQuery 64)⟩ :: before →
        pallasOfBlock (O .transcript ((pointState O s.start i).sampleQuery 64))
          ∈ foldSet (arity key.relation.equations.size - i - 1)
            (tableAt ((challengeBlocks O s.start i).map pallasOfBlock)
              (table before (pointState O s.start i) publicInputs))) :
    (pointWay key table i).Bad (G.logFrom O []) := by
  obtain ⟨seed, hstart⟩ := start_eq_startState hrun.starts
  have hvalid : (pointState O s.start i).Valid :=
    valid_afterChallenges (Verifier.valid_of_start hdomain hrun.starts) _
  -- The coordinate's query is a query of the batch, of the reduction, of the verifier and of
  -- the computation.
  have hquery : (⟨.transcript, (pointState O s.start i).sampleQuery 64⟩ : blake3.Query)
      ∈ G.queries O := by
    have hbatch := (batch_of_challengeBlocks O key.relation publicInputs s.start).2 _
      (mem_challengeQueries O _ s.start i hi)
    have hreduction : (⟨.transcript, (pointState O s.start i).sampleQuery 64⟩ : blake3.Query)
        ∈ (key.pallasReduction publicInputs s.proof s.start).queries O := by
      unfold Key.pallasReduction
      rw [queries_bind]
      exact List.mem_append_left _ hbatch
    refine hqueries _ ?_
    rw [hrun.queries_verify]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hreduction))))
  refine Way.ofStates_bad G O hvalid hquery fun after before hlog => ?_
  refine ⟨⟨publicInputs, s.proof, seed, challengeBlocks O s.start i⟩,
    ⟨length_challengeBlocks O s.start i, ?_⟩, hmem after before hlog⟩
  change afterChallenges (startState key.header publicInputs s.proof seed) _ = _
  rw [← hstart]
  rfl

/-- **The query of a coordinate of the point is a query of the verifier**, for the stages of an
accepted run. -/
theorem mem_queries_verify_of_point {key : Key} {O : blake3.Tables}
    {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Checked O key M prover publicInputs bytes) {i : ℕ}
    (hi : i < arity key.relation.equations.size) :
    (⟨.transcript, (pointState O s.start i).sampleQuery 64⟩ : blake3.Query)
      ∈ (M.verify key publicInputs bytes).queries O := by
  have hbatch := (batch_of_challengeBlocks O key.relation publicInputs s.start).2 _
    (mem_challengeQueries O _ s.start i hi)
  have hreduction : (⟨.transcript, (pointState O s.start i).sampleQuery 64⟩ : blake3.Query)
      ∈ (key.pallasReduction publicInputs s.proof s.start).queries O := by
    unfold Key.pallasReduction
    rw [queries_bind]
    exact List.mem_append_left _ hbatch
  rw [hrun.queries_verify]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hreduction))))

/-- **The batch of the equations at the sampled point.** Fix a value for each equation. If the
batch of the values, with the weights that `Relation.batch` gives against the oracles `O`, is
zero, then *either* every equation's value is zero, *or* a coordinate of the sampled point is
in its set, which the values and the coordinates before fix. The coordinate is the challenge
that the answer to its sample gives. -/
theorem zero_or_mem_of_sampled_batch (O : blake3.Tables) (r : Relation)
    (publicInputs : List (List Fp)) (t : Transcript) (values : ℕ → Fp)
    (hsum : ∑ j ∈ Finset.range (2 ^ arity r.equations.size),
      ((r.batch publicInputs t).runTables O).1.equations.getD j 0 * values j = 0) :
    (∀ j < r.equations.size, values j = 0)
      ∨ ∃ i < arity r.equations.size,
        pallasOfBlock (O .transcript ((pointState O t i).sampleQuery 64))
          ∈ foldSet (arity r.equations.size - i - 1)
            (tableAt ((challengeBlocks O t i).map pallasOfBlock) values) := by
  have hlength := length_challengeBlocks O t (arity r.equations.size)
  obtain ⟨point, hpoint⟩ : ∃ point : List Fp, point
      = (challengeBlocks O t (arity r.equations.size)).map pallasOfBlock := ⟨_, rfl⟩
  have hsize : point.length = arity r.equations.size := by
    rw [hpoint, List.length_map, hlength]
  rw [(batch_of_challengeBlocks O r publicInputs t).1, ← hpoint] at hsum
  have hbatch : ∑ j ∈ Finset.range (2 ^ point.length), (eqTable point).getD j 0 * values j
      = 0 := by
    rw [hsize]
    exact hsum
  rcases Pallas.zeroBelow_or_mem_of_batch hbatch with hzero | ⟨i, hi, hmem⟩
  · left
    intro j hj
    refine hzero j (lt_of_lt_of_le hj ?_)
    rw [hsize]
    exact le_two_pow_arity _
  · right
    have hi' : i < arity r.equations.size := hsize ▸ hi
    refine ⟨i, hi', ?_⟩
    obtain ⟨_, hblock⟩ := List.getElem?_eq_some_iff.mp
      (getElem?_challengeBlocks O (arity r.equations.size) t i hi')
    subst hpoint
    rw [List.getElem_map, hblock, hsize, ← List.map_take,
      take_challengeBlocks O _ t i hi'.le] at hmem
    exact hmem

/-- The verifier's queries are queries of the game. -/
theorem mem_queries_game (key : Key) (A : Adversary) (O : blake3.Tables) {x : blake3.Query}
    (hx : x ∈ (key.verifyWithin (SamplingLimits.reading scales) (A.runTables O).1 (A.runTables
        O).2).queries O) :
    x ∈ (game scales key A).queries O := by
  rw [game, queries_soundnessGame]
  exact List.mem_append_right _ hx

end PQZcash.Hinoki.Composition

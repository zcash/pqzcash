module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Shared
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point

@[expose] public section

/-!
# The ties of the fifth stage, for the verifier's theorem

The composition's theorem for `Key.verify` takes the ties of each stage as a structure
(`StageTies`). This file fills the one of the fifth stage, `StageWays M key A P.counts.bitz
(StageModel.bitzWrongOf M key A P)`, from the classes of `bitzWays`, under one named hypothesis about the
reading.

* `map_term_bitzWays`: the terms of the classes of the stage are the terms of `Counts.bitz`,
  for counts with the layout's grid.
* `BitzReads M key A P reading extra` is the hypothesis: for every accepted run, the reading
  gives the bits and the masks of the committed message of the run, and the inputs of the
  reduction, wherever a block of the stage or its primes are first touched, *or* one of the
  events of two queries holds of the log.
* `bitzTies`: under `BitzReads`, the ties of the fifth stage, with every class of the stage
  tied: the three primes, the root point, each round, sacrifice challenge and join of a layer,
  and the last block.
* `bitzTies_charged`: the classes together charge a query of the stage `Counts.bitzError`,
  and any other query nothing (`StageTies.ChargedBy`). So their chance counts the game's own
  queries, and not the queries of the binding points, and a query for the largest of the
  terms of the rounds, the joins and the last block, and not for their sum.

## What is proved, and what is not

Proved: the terms, the charge of the classes together, which is for the queries of the stage
only, and that a challenge of the stage in its set makes the log bad in a class or is an event
of two queries, under `BitzReads`. Not proved here: `BitzReads`, for a reading of the log.
`bitzReads` proves it for the reading `bitzReading`, with one more event of two queries
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Reads.lean`).
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompElliptic.Fields.Pasta (PallasBaseField)
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz.ProductTree

variable {M : StageModel}

variable {compact : Bool} {layout : BitzLayout} {reading : blake3.Log → Transcript → Reading}

/-! ## The terms -/

/-- The classes of the challenges of the layers, for a list of numbers of rounds with their
places. -/
theorem scalars_terms (L : List (ℕ × ℕ)) :
    (L.flatMap fun (count, layer) =>
        (List.range count).map (roundWay compact layout reading layer)
          ++ [tauWay layout reading layer, joinWay compact layout reading layer]).map Way.term
      = List.replicate ((L.map (·.1)).sum + 2 * L.length) (Term.block 1 2) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨count, layer⟩ := p
    rw [List.flatMap_cons, List.map_append, ih]
    have hhead : ((List.range count).map (roundWay compact layout reading layer)
        ++ [tauWay layout reading layer, joinWay compact layout reading layer]).map Way.term
        = List.replicate (count + 2) (Term.block 1 2) := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun t ht => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨round, -, rfl⟩ | rfl | rfl <;> rfl
    rw [hhead, ← List.replicate_add]
    congr 1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **The terms of the classes of the fifth stage are the terms of `Counts.bitz`**, for counts
with the grid of the layout. -/
theorem map_term_bitzWays (compact : Bool) (reading : blake3.Log → Transcript → Reading)
    {c : Counts} (hgrid : c.grid = layout.grid) :
    (bitzWays compact layout reading).map Way.term = Class.terms c.bitz := by
  have hscalars := scalars_terms (compact := compact) (layout := layout) (reading := reading)
    (Bitz.layerRounds layout.grid).zipIdx
  have hsum : (((Bitz.layerRounds layout.grid).zipIdx.map (·.1)).sum
      + 2 * (Bitz.layerRounds layout.grid).zipIdx.length) = c.scalars := by
    rw [Counts.scalars, hgrid]
    simp
  rw [hsum] at hscalars
  rw [bitzWays, treeWays, List.map_cons, List.map_append, List.map_cons, hscalars]
  simp only [Class.terms, Counts.bitz, hgrid, List.flatMap_cons, List.flatMap_nil,
    List.replicate_one, List.append_nil, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  rfl

/-! ## The reading, and the ties -/

variable {key : Key} {A : Adversary}

/-- **What the classes of the fifth stage take, for the stages of a run of the game**: the bits
and the masks of the committed message of the run, and the inputs of the reduction. -/
def runReading (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Reading :=
  readingOf P.layout s (P.bits (M.message key A O))
    (RingSwitch.Packing.masksOf P.layout.endWord
      (RingSwitch.Packing.wordOf (M.message key A O)))

/-- **The reading of the fifth stage is right, or an event of two queries happened.** For the
stages of every accepted run of the game that asks for the binding points first: *either* the
reading gives the bits and the masks of the committed message of the run and the inputs of the
reduction, wherever a block of the stage that the run sampled is first touched (`ReadsAt`),
*or* one of the events holds of the log. The same where the primes of the stage are first
touched (`ReadsPrimesAt`). The events are the eight of `pairEvents` and those of `extra`. -/
structure BitzReads (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (reading : blake3.Log → Transcript → Reading) (extra : List (blake3.Log → Prop)) : Prop where
  /-- The reading where a block behind a proof of work is first touched. -/
  blocks : ∀ (O : blake3.Tables) (s : Stages),
    s.Checked O key M A (A.runTables O).1 (A.runTables O).2 →
    ReadsAt (M.ordered key A) O reading
        (startOf key P.layout s.proof s.reduction.exchange.context).transcript
        (runReading M key A P O s)
      ∨ ∃ B ∈ pairEvents ++ extra, B (M.log key A O)
  /-- The reading where the primes are first touched. -/
  primes : ∀ (O : blake3.Tables) (s : Stages),
    s.Checked O key M A (A.runTables O).1 (A.runTables O).2 →
    ReadsPrimesAt (M.ordered key A) O reading
        (startOf key P.layout s.proof s.reduction.exchange.context).transcript
        (runReading M key A P O s)
      ∨ ∃ B ∈ pairEvents ++ extra, B (M.log key A O)

/-- The grid of the counts of a key is the grid of the layout of its BitZ reduction. -/
theorem grid_counts (P : StageParts key) : P.counts.grid = P.layout.grid := by
  obtain ⟨layout, hlayout, hgrid, -⟩ := Key.of_ringSwitchSetup? P.setup_eq
  rw [P.layout_eq, Option.some.injEq] at hlayout
  rw [hlayout]
  exact hgrid

/-- **The ties of the fifth stage**, under `BitzReads`. The ways are the classes of the stage
(`bitzWays`): the three primes, the root point, each round, sacrifice challenge and join of a
layer, and the last block, with the terms of `Counts.bitz`. The chance of each, in the game
that asks for the binding points first, is at most the number of queries times its term. A
challenge of the stage in its set, for the committed message of an accepted run, makes the log
bad in a class, or one of the events of two queries holds of it. -/
noncomputable def bitzTies (P : StageParts key) (reading : blake3.Log → Transcript → Reading)
    (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (M.ordered key A).QueryBound q →
      ((M.ordered key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (hreads : BitzReads M key A P reading extra) :
    StageWays M key A P.counts.bitz (StageModel.bitzWrongOf M key A P) where
  ways := bitzWays key.relation.compactWork P.layout reading
  terms_eq := map_term_bitzWays _ reading (grid_counts P)
  le := fun w hw _ hq =>
    bitzWays_le _ reading (Bitz.Bridge.keyLayout_of_bitz? P.layout_eq).valid hq w hw
  extra := extra
  extra_le := hextra
  bad := fun O s hrun hwrong => by
    by_cases hevent : ∃ B ∈ pairEvents ++ extra, B (M.log key A O)
    · exact Or.inr hevent
    have hqueries : ∀ x ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
        s.bits.transcript).queries O, x ∈ (M.ordered key A).queries O := fun x hx =>
      M.mem_ordered key A O
        (M.mem_game key A O (mem_queries_verify_of_bitz hrun hx))
    rcases hwrong with hhit | hprimes
    · obtain ⟨w, hw, hbad | hguess | hcollision⟩ := tree_bad_of_bitzReduction P.layout_eq
        hrun.reduction (M.ordered key A) hqueries
        ((hreads.blocks O s hrun).resolve_right hevent) hhit
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, hbad⟩
      · exact Or.inr ⟨WorkGuess, List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self), hguess⟩
      · exact Or.inr ⟨_, List.mem_append_left _ List.mem_cons_self, hcollision⟩
    · exact Or.inl ⟨_, List.mem_cons_self, primes_bad_of_bitzReduction P.layout_eq
        hrun.reduction (M.ordered key A) hqueries
        ((hreads.primes O s hrun).resolve_right hevent) hprimes⟩

/-- **The ways of the fifth stage charge a query of the stage `Counts.bitzError` together.** A
challenge of the stage is sampled in the context of the fp64 reduction, so a query outside the
stage is charged nothing. The rounds, the joins and the last block of the product tree are
sampled at different places of the transcript, so a query of the stage is charged the largest
of their terms, with the terms of the primes, of the root point and of the sacrifice
challenges. -/
theorem bitzTies_charged (P : StageParts key) (reading : blake3.Log → Transcript → Reading)
    (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (M.ordered key A).QueryBound q →
      ((M.ordered key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (hreads : BitzReads M key A P reading extra) :
    (bitzTies P reading extra hextra hreads).ChargedBy .fp64Reduction P.counts.bitzError :=
  bitzWays_charged _ reading (Bitz.Bridge.keyLayout_of_bitz? P.layout_eq).valid (grid_counts P)

end PQZcash.Hinoki.Composition.BitzTie

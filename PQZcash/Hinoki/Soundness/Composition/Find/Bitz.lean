module

public import PQZcash.Hinoki.Soundness.Composition.Find.JoinList
public import PQZcash.Hinoki.Soundness.Composition.Find.Primes
public import PQZcash.Hinoki.Soundness.Composition.Find.StageEvents
public import PQZcash.Hinoki.Soundness.Composition.Find.Work
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.PrimesTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Reads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.WayTests

@[expose] public section

/-!
# The finders of the fifth stage's classes

The ties of the fifth stage (`BitzTie.bitzStageTies`) have the class of the three primes and the
classes of the product tree's challenges (`bitzWays`), and one event, `ContextGuess`. This file
gives each class a finder, from the computed twins of its argument (`primeAcceptTest`,
`blockAccept` with the tests of the sets), for a reading of the log that is a parameter.

* `primesClassFinder` and `blockWayFinder` are the finders of the class of the primes and of a
  class of blocks (`blockWay`). The arguments that are specifications (`primeAccept`, the
  `decide` of `blockWay`) stand only in the property that the finder is for: the finder is
  the search on the twin (`primesFinder`, `workFinder`), moved to the class by `Finder.ofIff`.
* `BitzClass` names the classes of the stage by data: the primes, the root point, each round,
  sacrifice challenge and join of each layer, and the last block. `bitzClasses layout` lists
  them in the order of `bitzWays`, and `map_way_bitzClasses` says that their classes are
  `bitzWays`, in order. `BitzClass.finder` is the finder of each.
* At the stage's reading, `bitzStageTies_extra` says that the stage's ties have the one event
  `ContextGuess`, whose finder is `contextGuessFinder`.
* The stage's two finders, joined (`Placed.ofNames`, `Find/JoinList.lean`): `bitzWaysPlaced`,
  of the classes of `bitzWays` for a reading that is a parameter, and at the stage's ties
  `bitzStageWaysFinder` (at `bitzReading`) and `bitzStageExtraFinder`,
  of its one event.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields
open PQZcash.Oracle

/-! ## The finders of a class of the primes and of a class of blocks -/

/-- **The finder of the class of the three primes**, for a reading: the search on the computed
twin `primeAcceptTest`. -/
def primesClassFinder (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading) :
    Finder (primesClass layout reading).Bad :=
  (primesFinder (primeAcceptTest layout reading) Bitz.primeAttempts).ofIff fun log => by
    have h : primeAcceptTest layout reading = primeAccept layout reading :=
      funext fun before => funext fun s => funext fun p => primeAcceptTest_eq layout reading before s p
    rw [h]
    exact Iff.rfl

open Classical in
/-- **The finder of a class of blocks**, for a test of its sets: the search on the computed twin
`blockAccept`, among the blocks behind a proof of work, in a log where no two digests agree in
their first 32 bytes. -/
def blockWayFinder (sets : blake3.Log → Transcript → List F128 → Set F128) (count n : ℕ)
    (test : blake3.Log → Transcript → List F128 → F128 → Bool)
    (htest : ∀ before s earlier c, test before s earlier c = true ↔ c ∈ sets before s earlier) :
    Finder (blockWay sets count n).Bad :=
  (workFinder (blockAccept test) (arity (3 * count)) count).withoutHalfCollision.ofIff fun log => by
    have h : blockAccept test
        = fun before s block => decide (s.context = .fp64Reduction ∧ Hits (sets before s) block) :=
      funext fun before => funext fun s => funext fun block => blockAccept_eq htest before s block
    rw [h]
    exact Iff.rfl

/-! ## The classes of the stage, by name -/

/-- **A class of the fifth stage, by name**: the three primes, the root point, the round `round`
of the layer `layer`, the sacrifice challenge or the join of a layer, and the last block. -/
inductive BitzClass
  /-- The three primes. -/
  | primes
  /-- The root point. -/
  | root
  /-- The challenge of a round of a layer. -/
  | round (layer round : ℕ)
  /-- The sacrifice challenge of a layer. -/
  | tau (layer : ℕ)
  /-- The challenge that joins the children of a layer. -/
  | join (layer : ℕ)
  /-- The last block. -/
  | batch

/-- The class that a name stands for. -/
noncomputable def BitzClass.way (compact : Bool) (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) : BitzClass → Way
  | .primes => primesClass layout reading
  | .root => rootWay compact layout reading
  | .round layer r => roundWay compact layout reading layer r
  | .tau layer => tauWay layout reading layer
  | .join layer => joinWay compact layout reading layer
  | .batch => batchWay compact layout reading

/-- **The names of the classes of the fifth stage**, in the order of `bitzWays`. -/
def bitzClasses (layout : BitzLayout) : List BitzClass :=
  .primes :: (.root :: ((Bitz.layerRounds layout.grid).zipIdx.flatMap fun (count, layer) =>
      (List.range count).map (BitzClass.round layer) ++ [.tau layer, .join layer])
    ++ [.batch])

/-- **The named classes are the classes of the stage, in order.** -/
theorem map_way_bitzClasses (compact : Bool) (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) :
    (bitzClasses layout).map (BitzClass.way compact layout reading)
      = bitzWays compact layout reading := by
  simp only [bitzClasses, bitzWays, treeWays, List.map_cons, List.map_append, List.map_flatMap,
    List.map_nil, List.map_map, Function.comp_def, BitzClass.way]

/-- **The finder of each class of the fifth stage**, for a reading. -/
def BitzClass.finder (compact : Bool) (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) :
    (c : BitzClass) → Finder (c.way compact layout reading).Bad
  | .primes => primesClassFinder layout reading
  | .root => blockWayFinder _ _ _ _ (fun before s earlier c =>
      rootTargetsTest_iff compact layout reading before s earlier c)
  | .round layer r => blockWayFinder _ _ _ _ (fun before s earlier c =>
      roundTargetsTest_iff compact layout reading layer r before s earlier c)
  | .tau layer => blockWayFinder _ _ _ _ (fun before s earlier c =>
      tauTargetsTest_iff layout reading layer before s earlier c)
  | .join layer => blockWayFinder _ _ _ _ (fun before s earlier c =>
      joinTargetsTest_iff compact layout reading layer before s earlier c)
  | .batch => blockWayFinder _ _ _ _ (fun before s earlier c =>
      batchTargetsTest_iff compact layout reading before s earlier c)

/-! ## The stage's ties -/

variable {scales : ℕ} {key : Key} {A : Adversary}

/-- **The one event of the stage's ties is `ContextGuess`**, whose finder is
`contextGuessFinder`. -/
theorem bitzStageTies_extra (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitzStageTies (scales := scales) (A := A) P hdomain).extra = [ContextGuess] := rfl

/-! ## The stage's two finders -/

/-- **The finder of the classes of the fifth stage**, for a reading: the finders of the named
classes, joined in the order of `bitzClasses`, with the place of a witness at its class. -/
def bitzWaysPlaced (compact : Bool) (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) :
    Placed fun log => ∃ w ∈ bitzWays compact layout reading, w.Bad log :=
  (Placed.ofNames (BitzClass.finder compact layout reading) (bitzClasses layout)).ofIff
    fun log => by
      rw [← map_way_bitzClasses compact layout reading, exists_mem_map_bad]

/-- **The finder of the classes of the stage's ties**, at the stage's reading. -/
def bitzStageWaysFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ w ∈ (bitzStageTies (scales := scales) (A := A) P hdomain).ways,
      w.Bad log :=
  bitzWaysPlaced key.relation.compactWork P.layout (bitzReading (.original scales) key P.toStageParts)

/-- **The finder of the events of the stage's ties**: its one event, `ContextGuess`. -/
def bitzStageExtraFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ B ∈ (bitzStageTies (scales := scales) (A := A) P hdomain).extra, B log :=
  (Placed.one contextGuessFinder).ofIff fun log => by
    rw [bitzStageTies_extra, exists_mem_cons_event]
    simp only [List.not_mem_nil, false_and, exists_false, or_false]

end PQZcash.Hinoki.Composition.BitzTie

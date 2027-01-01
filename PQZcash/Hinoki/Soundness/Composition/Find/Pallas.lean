module

public import PQZcash.Hinoki.Soundness.Composition.Find.JoinList
public import PQZcash.Hinoki.Soundness.Composition.Find.StageData
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasAtReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasSacrificeTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasTies

@[expose] public section

/-!
# The finders of the third stage's classes

The ties of the third stage (`pallasStageTies`) have eight kinds of classes and no event of their
own: the coordinates of the point that batches the equations, the rounds of the gate sumcheck,
the products' own sacrifices, the challenge of the projection, the coordinates of the mix and the
rounds of the check of the products in one batch, the sacrifice of its last product, and the
challenge of the batch of the forms. This file gives each class a finder that is computed, and
joins them into the stage's two.

* A class whose set is read from the datum of a state (`gateWay`, `projectionWay`, `formsWay`,
  `batchMixWay`, `batchRoundWay`) has the finder of `Find/StageData.lean` with the datum found by
  the replay of the stage from the state's history (`pallasAt?`): `gateWayFinder`,
  `projectionWayFinder`, `formsWayFinder`, `batchMixWayFinder`, `batchRoundWayFinder`. The replay
  decides the datum of every state (`pallasAt?_eq_some_iff`), so nothing about the state is
  asked.
* A class whose set needs no datum (`pointWay`, `ownWay`, `batchSacrificeWay`) has the finder of
  the test of its sets: `pointWayFinder`, `ownWayFinder`, `batchSacrificeWayFinder`.
* `PallasClass` names the classes of the stage by data, and `pallasClasses key P` lists the names
  in the order of the stage's ties, with lengths that the key gives. `map_way_pallasClasses` says
  that their classes are the stage's, in order, and `PallasClass.finder` is the finder of each.
* The stage's two finders: `pallasStageWaysFinder`, of its classes, joined in that order with the
  place of a witness at its class (`Placed.ofNames`), and `pallasStageExtraFinder`, of its events,
  of which there are none (`pallasStageTies_extra`).

The classes, the sets and the ties are specifications and are not computed: they stand only in
the properties that the finders are for.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## The finder of each class -/

/-- **The finder of the class of a coordinate of the point that batches the equations**
(`pointWay`), for a reading of the equations' values: the entry of the log whose answer passes
`pointSetsTest` at the state that its query samples from. -/
def pointWayFinder (key : Key) (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp)
    (i : ℕ) : Finder (pointWay key table i).Bad :=
  Finder.ofPallasStates (pointSets key table i) 1 (pointSetsTest key table i)
    fun log s c _ => pointSetsTest_iff key table i log s c

/-- **The finder of the class of a round of the gate sumcheck** (`gateWay`): `gateFinder` with
the datum of a state found by the replay of the exchange before the round's challenge. -/
def gateWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ) :
    Finder (gateWay (.original scales) key P.toStageParts i).Bad :=
  gateFinder scales key P i (pallasAt? key (gatePrefix key.relation i) 2) fun _ _ _ =>
    pallasAt?_eq_some_iff (fun batch => pallasReplays_gatePrefix key.relation i batch)
      fun batch => readsAbsorbed_gatePrefix key.relation i batch

/-- **The finder of the class of a product's own sacrifice** (`ownWay`): the entry of the log
whose answer passes `ownSetsTest` at the state that its query samples from. -/
def ownWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (j : ℕ) :
    Finder (ownWay (.original scales) key P.toStageParts j).Bad :=
  Finder.ofPallasStates (circuitPallas fun log s =>
    ownSets key P.layout j (bitsAt (.original scales) key P.toStageParts log s)) 1
    (fun log s c => decide (s.context = .circuitProof) && ownSetsTest scales key P j log s c)
    fun log s c _ => by
      rw [Bool.and_eq_true, decide_eq_true_eq, ownSetsTest_iff]
      rfl

/-- **The finder of the class of the challenge of the projection** (`projectionWay`):
`projectionFinder` with the datum of a state found by the replay of the exchange before the
challenge. -/
def projectionWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) :
    Finder (projectionWay (.original scales) key P.toStageParts).Bad :=
  projectionFinder scales key P (pallasAt? key (projectionPrefix key.relation) 2) fun _ _ _ =>
    pallasAt?_eq_some_iff (fun batch => pallasReplays_projectionPrefix key.relation batch)
      fun batch => readsAbsorbed_projectionPrefix key.relation batch

/-- **The finder of the class of a coordinate of the mix of the batch of the products**
(`batchMixWay`): `batchMixFinder` with the datum of a state found by the replay of the exchange
before the coordinate. -/
def batchMixWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ) :
    Finder (batchMixWay (.original scales) key P.toStageParts i).Bad :=
  batchMixFinder scales key P i (pallasAt? key (batchPrefix key.relation (batchMix i)) 0)
    fun _ _ _ => pallasAt?_eq_some_iff
      (fun batch => pallasReplays_batchPrefix key.relation (pallasReplays_batchMix i) batch)
      fun batch => readsAbsorbed_batchPrefix key.relation (readsAbsorbed_batchMix i) batch

/-- **The finder of the class of a round of the sumcheck of the batch of the products**
(`batchRoundWay`): `batchRoundFinder` with the datum of a state found by the replay of the
exchange before the round's challenge. -/
def batchRoundWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ) :
    Finder (batchRoundWay (.original scales) key P.toStageParts i).Bad :=
  batchRoundFinder scales key P i
    (pallasAt? key (batchPrefix key.relation (batchRoundPart key.relation.pallasLayout i)) 0)
    fun _ _ _ => pallasAt?_eq_some_iff
      (fun batch => pallasReplays_batchPrefix key.relation
        (pallasReplays_batchRoundPart key.relation.pallasLayout i) batch)
      fun batch => readsAbsorbed_batchPrefix key.relation
        (readsAbsorbed_batchRoundPart key.relation.pallasLayout i) batch

/-- **The finder of the class of the sacrifice of the batch's last product**
(`batchSacrificeWay`): the entry of the log whose answer passes `batchSacrificeSetsTest` at the
state that its query samples from. -/
def batchSacrificeWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) :
    Finder (batchSacrificeWay (.original scales) key P.toStageParts).Bad :=
  Finder.ofPallasStates (circuitPallas fun log s =>
    batchSacrificeSets key P.layout (bitsAt (.original scales) key P.toStageParts log s)) 1
    (fun log s c => decide (s.context = .circuitProof) && batchSacrificeSetsTest scales key P log s c)
    fun log s c _ => by
      rw [Bool.and_eq_true, decide_eq_true_eq, batchSacrificeSetsTest_iff]
      rfl

/-- **The finder of the class of the challenge of the batch of the forms** (`formsWay`):
`formsFinder` with the datum of a state found by the replay of the exchange before the
challenge. -/
def formsWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) :
    Finder (formsWay (.original scales) key P.toStageParts).Bad :=
  formsFinder scales key P (pallasAt? key (formsPrefix key.relation) 2) fun _ _ _ =>
    pallasAt?_eq_some_iff (fun batch => pallasReplays_formsPrefix key.relation batch)
      fun batch => readsAbsorbed_formsPrefix key.relation batch

/-! ## The classes of the stage, by name -/

/-- **A class of the third stage, by name**: a coordinate of the point that batches the
equations, a round of the gate sumcheck, a product's own sacrifice, the projection, a coordinate
of the mix or a round of the check of the products in one batch, the sacrifice of its last
product, and the batch of the forms. -/
inductive PallasClass
  /-- A coordinate of the point that batches the equations. -/
  | point (i : ℕ)
  /-- The challenge of a round of the gate sumcheck. -/
  | gate (i : ℕ)
  /-- The challenge of the sacrifice of a product that has one of its own. -/
  | own (j : ℕ)
  /-- The challenge of the projection. -/
  | projection
  /-- A coordinate of the mix of the batch of the products. -/
  | batchMix (i : ℕ)
  /-- The challenge of a round of the sumcheck of the batch of the products. -/
  | batchRound (i : ℕ)
  /-- The challenge of the sacrifice of the batch's last product. -/
  | batchSacrifice
  /-- The challenge of the batch of the forms. -/
  | forms

/-- The class that a name stands for. -/
def PallasClass.way (scales : ℕ) (key : Key) (P : KeyParts key) :
    PallasClass → Way
  | .point i => pointWay key (equationsAt (.original scales) key P.toStageParts) i
  | .gate i => gateWay (.original scales) key P.toStageParts i
  | .own j => ownWay (.original scales) key P.toStageParts j
  | .projection => projectionWay (.original scales) key P.toStageParts
  | .batchMix i => batchMixWay (.original scales) key P.toStageParts i
  | .batchRound i => batchRoundWay (.original scales) key P.toStageParts i
  | .batchSacrifice => batchSacrificeWay (.original scales) key P.toStageParts
  | .forms => formsWay (.original scales) key P.toStageParts

/-- **The names of the classes of the third stage**, in the order of the stage's ties: the
coordinates of the point, the rounds of the gate sumcheck, the products' own sacrifices, the
projection, the coordinates of the mix and the rounds of the batch of the products, the
sacrifice of its last product if there is a batch, and the batch of the forms. -/
def pallasClasses (key : Key) (P : KeyParts key) : List PallasClass :=
  (List.range (arity key.relation.equations.size)).map .point
    ++ ((List.range key.relation.gateRounds).map .gate
      ++ ((List.range P.counts.ownSacrifices).map .own
        ++ ([.projection]
          ++ (((List.range P.counts.batchRounds).map .batchMix
              ++ ((List.range P.counts.batchRounds).map .batchRound
                ++ (List.range (if P.counts.batched then 1 else 0)).map fun _ => .batchSacrifice))
            ++ [.forms]))))

variable {scales : ℕ} {key : Key} {A : Adversary}

/-- **The named classes are the classes of the stage's ties, in order.** -/
theorem map_way_pallasClasses (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasClasses key P).map (PallasClass.way scales key P)
      = (pallasStageTies (scales := scales) (A := A) P hdomain).ways := by
  simp only [pallasClasses, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, PallasClass.way]
  rfl

/-- **The classes of the stage's ties are the named classes**, in order. -/
theorem pallasStageTies_ways (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasStageTies (scales := scales) (A := A) P hdomain).ways
      = (pallasClasses key P).map (PallasClass.way scales key P) :=
  (map_way_pallasClasses P hdomain).symm

/-- **The stage's ties add no event**: its classes are charged the eight events of `pairEvents`
alone. -/
theorem pallasStageTies_extra (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasStageTies (scales := scales) (A := A) P hdomain).extra = [] :=
  rfl

/-- **The finder of each class of the third stage.** -/
def PallasClass.finder (scales : ℕ) (key : Key) (P : KeyParts key) :
    (c : PallasClass) → Finder (c.way scales key P).Bad
  | .point i => pointWayFinder key (equationsAt (.original scales) key P.toStageParts) i
  | .gate i => gateWayFinder scales key P i
  | .own j => ownWayFinder scales key P j
  | .projection => projectionWayFinder scales key P
  | .batchMix i => batchMixWayFinder scales key P i
  | .batchRound i => batchRoundWayFinder scales key P i
  | .batchSacrifice => batchSacrificeWayFinder scales key P
  | .forms => formsWayFinder scales key P

/-! ## The stage's two finders -/

/-- **The finder of the classes of the third stage's ties**: the finders of the named classes,
joined in the order of `pallasClasses`, with the place of a witness at its class. -/
def pallasStageWaysFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ w ∈ (pallasStageTies (scales := scales) (A := A) P hdomain).ways,
      w.Bad log :=
  (Placed.ofNames (PallasClass.finder scales key P) (pallasClasses key P)).ofIff fun log => by
    rw [pallasStageTies_ways, exists_mem_map_bad]

/-- **The finder of the events of the third stage's ties**: there are none, so it finds nothing
and has no part. -/
def pallasStageExtraFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ B ∈ (pallasStageTies (scales := scales) (A := A) P hdomain).extra,
      B log :=
  Placed.empty fun log => by
    rw [pallasStageTies_extra]
    exact not_exists_mem_nil_event log

end PQZcash.Hinoki.Composition

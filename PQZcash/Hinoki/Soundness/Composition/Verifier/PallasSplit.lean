module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Shared

@[expose] public section

/-!
# The classes of the third stage's exchange, one kind at a time

The third stage's exchange has seven classes of challenges, of five kinds: the rounds of the
gate sumcheck, the products' own sacrifices, the projection, the check of the products in one
batch (its mix, its rounds and its sacrifice), and the batch of the forms. This file splits
the stage's hypothesis about them (`pallasRestClasses`, `StageModel.pallasRestWrongOf`) by kind, so that
each kind is tied apart.

* `gateClasses`, `ownClasses`, `projectionClasses`, `batchClasses` and `formsClasses` are the
  classes of each kind, in the order of the stage's.
* `gateWrongOf`, `ownWrongOf`, `etaWrongOf`, `batchWrongOf` and `formsWrongOf` say that a
  challenge of the kind is in its set, for the slots and the pads that the committed message
  of the run gives.
* `pallasRestTies` builds the ties of the exchange's classes from the ties of the five kinds.
* `batchMixClasses`, `batchRoundClasses` and `batchSacrificeClasses` are the three classes of
  the check of the products in one batch, with `batchMixWrongOf`, `batchRoundWrongOf` and
  `batchSacrificeWrongOf`, and `batchTies` builds the ties of the check from theirs.

## What is proved, and what is not

Only the split. The ties of a kind are proved in its own file, or stay a hypothesis.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {M : StageModel}

variable {key : Key} {A : Adversary}

/-! ## The classes of each kind -/

/-- The class of the rounds of the gate sumcheck. -/
def gateClasses (c : Counts) : List Class := [⟨c.gateRounds, Term.pallas c.gateDegree⟩]

/-- The class of the products' own sacrifices. -/
def ownClasses (c : Counts) : List Class := [⟨c.ownSacrifices, Term.pallas 1⟩]

/-- The class of the challenge of the projection. -/
def projectionClasses (c : Counts) : List Class := [⟨1, Term.pallas c.factors⟩]

/-- The classes of the check of the products in one batch: the coordinates of its mix, its
rounds, and its sacrifice. -/
def batchClasses (c : Counts) : List Class :=
  [⟨c.batchRounds, Term.pallas 1⟩, ⟨c.batchRounds, Term.pallas 2⟩,
    ⟨if c.batched then 1 else 0, Term.pallas 1⟩]

/-- The class of the challenge of the batch of the forms. -/
def formsClasses (c : Counts) : List Class := [⟨1, Term.pallas c.forms⟩]

/-- The classes of the exchange are those of the five kinds, in order. -/
theorem pallasRestClasses_eq (c : Counts) :
    pallasRestClasses c
      = gateClasses c
        ++ (ownClasses c ++ (projectionClasses c ++ (batchClasses c ++ formsClasses c))) :=
  rfl

/-! ## A challenge of a kind in its set, for the committed message of the run -/

/-- The challenge of a round of the gate sumcheck is in its set, for the slots and the pads
that the committed message of the run gives. -/
def gateWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  GateWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Join.slotValues key.relation (P.bits (M.message key A O)))
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- The challenge of a product's own sacrifice is in its set, for the pads that the committed
message of the run gives. -/
def ownWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  OwnWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- The challenge of the projection is in its set, for the slots and the pads that the
committed message of the run gives. -/
def etaWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  EtaWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Join.slotValues key.relation (P.bits (M.message key A O)))
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- A challenge of the check of the products in one batch is in its set, for the pads that
the committed message of the run gives. -/
def batchWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BatchWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- The challenge of the batch of the forms is in its set, for the slots and the pads that the
committed message of the run gives. -/
def formsWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  FormsWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Join.slotValues key.relation (P.bits (M.message key A O)))
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-! ## The ties of the exchange, from those of the kinds -/

/-- **The ties of the third stage's exchange, from those of its five kinds of classes**, in
the order of the stage's classes. -/
def pallasRestTies (P : StageParts key)
    (gate : StageWays M key A (gateClasses P.counts) (gateWrongOf M key A P))
    (own : StageWays M key A (ownClasses P.counts) (ownWrongOf M key A P))
    (projection : StageWays M key A (projectionClasses P.counts) (etaWrongOf M key A P))
    (batch : StageWays M key A (batchClasses P.counts) (batchWrongOf M key A P))
    (forms : StageWays M key A (formsClasses P.counts) (formsWrongOf M key A P)) :
    StageWays M key A (pallasRestClasses P.counts) (StageModel.pallasRestWrongOf M key A P) :=
  (gate.append (own.append (projection.append (batch.append forms)))).ofImp
    (pallasRestClasses_eq P.counts) fun _ _ h => h

/-! ## The check of the products in one batch, class by class -/

/-- The class of the coordinates of the mix of the batch of the products. -/
def batchMixClasses (c : Counts) : List Class := [⟨c.batchRounds, Term.pallas 1⟩]

/-- The class of the rounds of the sumcheck of the batch of the products. -/
def batchRoundClasses (c : Counts) : List Class := [⟨c.batchRounds, Term.pallas 2⟩]

/-- The class of the sacrifice of the last product of the batch. -/
def batchSacrificeClasses (c : Counts) : List Class :=
  [⟨if c.batched then 1 else 0, Term.pallas 1⟩]

/-- The classes of the check of the products in one batch are its three, in order. -/
theorem batchClasses_eq (c : Counts) :
    batchClasses c = batchMixClasses c ++ (batchRoundClasses c ++ batchSacrificeClasses c) :=
  rfl

/-- A coordinate of the mix of the batch of the products is in its set, for the pads that the
committed message of the run gives. -/
def batchMixWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BatchMixWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- The challenge of a round of the sumcheck of the batch of the products is in its set, for
the pads that the committed message of the run gives. -/
def batchRoundWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BatchRoundWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- The challenge of the sacrifice of the last product of the batch is in its set, for the
pads that the committed message of the run gives. -/
def batchSacrificeWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BatchSacrificeWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- **The ties of the check of the products in one batch, from those of its three classes**,
in the order of the stage's classes. -/
def batchTies (P : StageParts key)
    (mix : StageWays M key A (batchMixClasses P.counts) (batchMixWrongOf M key A P))
    (rounds : StageWays M key A (batchRoundClasses P.counts) (batchRoundWrongOf M key A
        P))
    (sacrifice : StageWays M key A (batchSacrificeClasses P.counts)
      (batchSacrificeWrongOf M key A P)) :
    StageWays M key A (batchClasses P.counts) (batchWrongOf M key A P) :=
  (mix.append (rounds.append sacrifice)).ofImp (batchClasses_eq P.counts) fun _ _ h => h

end PQZcash.Hinoki.Composition

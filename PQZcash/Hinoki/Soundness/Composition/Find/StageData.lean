module

public import PQZcash.Hinoki.Soundness.Composition.Find.CircuitWork
public import PQZcash.Hinoki.Soundness.Composition.Find.States
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitMixTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitRoundTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatchTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasEndsTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasGateTest

@[expose] public section

/-!
# The finders of the classes of the third and the fourth stage that have a datum

Seven classes of the third and the fourth stage have sets that are stated with the datum at a
state: the rounds of the gate sumcheck, the projection, the batch of the forms, the mix and the
rounds of the batch of the products, and the mixes and the rounds of the bit sumcheck. Each has
here its finder, from a function `datum?` that gives the datum at a state and the hypothesis
that it gives exactly that datum at every valid state. The function itself is a replay of the
part of the exchange before the challenge, and is not in this file.

* `Finder.ofPallasData`: the finder of a class of the third stage's exchange (`pallasWay`).
* `gateFinder`, `projectionFinder`, `formsFinder`, `batchMixFinder`, `batchRoundFinder`: the
  five classes of the third stage.
* `mixFinder`, `roundFinder`: the two classes of the fourth stage.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Affine)

/-! ## The third stage -/

/-- **The finder of a class of a challenge of the third stage's exchange**, from a function
that gives the datum at every valid state and a test that decides the set of a datum. -/
def Finder.ofPallasData {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ)
    (S : (ℕ → Bool) → PallasData α → Set Fp) (bits : blake3.Log → Transcript → ℕ → Bool)
    (n : ℕ) (datum? : Transcript → Option (PallasData α))
    (test : (ℕ → Bool) → PallasData α → Fp → Bool)
    (hdatum : ∀ s, s.Valid → ∀ d, datum? s = some d ↔ PallasAt key step k s d)
    (htest : ∀ bits d c, test bits d c = true ↔ c ∈ S bits d) :
    Finder (pallasWay key step k S bits n).Bad :=
  Finder.ofPallasStates (pallasSets key step k S bits) n (pallasSetsTest datum? test bits)
    fun log s c hs => pallasSetsTest_iff htest bits log (hdatum s hs) c

/-- **The finder of the class of round `i` of the gate sumcheck** (`gateWay`), from a function
that gives the datum at every valid state. -/
def gateFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ)
    (datum? : Transcript → Option (PallasData ((Affine × Array Fp) × Array Affine)))
    (hdatum : ∀ s, s.Valid →
      ∀ d, datum? s = some d ↔ PallasAt key (gatePrefix key.relation i) 2 s d) :
    Finder (gateWay (.original scales) key P.toStageParts i).Bad :=
  Finder.ofPallasData key (gatePrefix key.relation i) 2 (gateSets key P.layout)
    (bitsAt (.original scales) key P.toStageParts) P.counts.gateDegree datum? (gateSetsTest key P.layout) hdatum
    (gateSetsTest_iff key P.layout)

/-- **The finder of the class of the challenge of the projection** (`projectionWay`), from a
function that gives the datum at every valid state. -/
def projectionFinder (scales : ℕ) (key : Key) (P : KeyParts key)
    (datum? : Transcript → Option (PallasData ProjectionData))
    (hdatum : ∀ s, s.Valid →
      ∀ d, datum? s = some d ↔ PallasAt key (projectionPrefix key.relation) 2 s d) :
    Finder (projectionWay (.original scales) key P.toStageParts).Bad :=
  Finder.ofPallasData key (projectionPrefix key.relation) 2 (projectionSets key P.layout)
    (bitsAt (.original scales) key P.toStageParts) P.counts.factors datum? (projectionSetsTest key P.layout) hdatum
    (projectionSetsTest_iff key P.layout)

/-- **The finder of the class of the challenge of the batch of the forms** (`formsWay`), from a
function that gives the datum at every valid state. -/
def formsFinder (scales : ℕ) (key : Key) (P : KeyParts key)
    (datum? : Transcript → Option (PallasData FormsData))
    (hdatum : ∀ s, s.Valid →
      ∀ d, datum? s = some d ↔ PallasAt key (formsPrefix key.relation) 2 s d) :
    Finder (formsWay (.original scales) key P.toStageParts).Bad :=
  Finder.ofPallasData key (formsPrefix key.relation) 2 (formsSets key P.layout)
    (bitsAt (.original scales) key P.toStageParts) P.counts.forms datum? (formsSetsTest key P.layout) hdatum
    (formsSetsTest_iff key P.layout)

/-- **The finder of the class of coordinate `i` of the mix of the batch** (`batchMixWay`), from
a function that gives the datum at every valid state. -/
def batchMixFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ)
    (datum? : Transcript → Option (PallasData (Array Fp)))
    (hdatum : ∀ s, s.Valid →
      ∀ d, datum? s = some d ↔ PallasAt key (batchPrefix key.relation (batchMix i)) 0 s d) :
    Finder (batchMixWay (.original scales) key P.toStageParts i).Bad :=
  Finder.ofPallasData key (batchPrefix key.relation (batchMix i)) 0 (batchMixSets key P.layout)
    (bitsAt (.original scales) key P.toStageParts) 1 datum? (batchMixSetsTest key P.layout) hdatum
    (batchMixSetsTest_iff key P.layout)

/-- **The finder of the class of round `i` of the batch's sumcheck** (`batchRoundWay`), from a
function that gives the datum at every valid state. -/
def batchRoundFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ)
    (datum? : Transcript → Option (PallasData BatchCheckData))
    (hdatum : ∀ s, s.Valid → ∀ d, datum? s = some d
      ↔ PallasAt key (batchPrefix key.relation (batchRoundPart key.relation.pallasLayout i)) 0
        s d) :
    Finder (batchRoundWay (.original scales) key P.toStageParts i).Bad :=
  Finder.ofPallasData key
    (batchPrefix key.relation (batchRoundPart key.relation.pallasLayout i)) 0
    (batchRoundSets key P.layout) (bitsAt (.original scales) key P.toStageParts) 2 datum?
    (batchRoundSetsTest key P.layout) hdatum (batchRoundSetsTest_iff key P.layout)

/-! ## The fourth stage -/

/-- **The finder of the class of mix `j`** (`mixWay`), from a function that gives the datum at
every valid state. -/
def mixFinder (key : Key) (layout : BitzLayout) (bits : blake3.Log → Transcript → ℕ → Bool)
    (j : ℕ) (datum? : Transcript → Option MixData)
    (hdatum : ∀ s, s.Valid → ∀ d, datum? s = some d ↔ MixAt key j s d) :
    Finder (mixWay key layout bits j).Bad :=
  Finder.ofFq2States (mixSets key layout bits j) 1 (mixSetsTest key layout bits datum?)
    fun log s c hs => mixSetsTest_iff key layout bits log (hdatum s hs) c

/-- **The finder of the class of the challenge of round `i`** (`roundWay`), behind the round's
proof of work, from a function that gives the datum at every valid state. -/
def roundFinder (key : Key) (layout : BitzLayout) (bits : blake3.Log → Transcript → ℕ → Bool)
    (i : ℕ) (datum? : Transcript → Option RoundData)
    (hdatum : ∀ s, s.Valid → ∀ d, datum? s = some d ↔ RoundAt key i s d) :
    Finder (roundWay key layout bits i).Bad :=
  Finder.ofCircuitWorkFq2 (roundSets key layout bits i) BitSumcheck.sampleAttempts 2
    (roundSetsTest key layout bits datum?)
    fun log s c hs => roundSetsTest_iff key layout bits log (hdatum s hs) c

end PQZcash.Hinoki.Composition

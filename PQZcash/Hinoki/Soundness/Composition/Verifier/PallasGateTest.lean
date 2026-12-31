module

public import PQZcash.Hinoki.Soundness.Composition.Find.Datum
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasGate
public import PQZcash.Hinoki.Soundness.Pallas.Coefficients

@[expose] public section

/-!
# A computed test of the sets of the gate sumcheck's rounds, given the datum

The set of a challenge of the third stage's exchange (`pallasSets`) is the set of the datum at
the state. Whether a datum is at a state is another matter (a replay of the part of the
exchange before the challenge); this file has the other half, for the rounds of the gate
sumcheck: the test of the set of a datum.

* `pallasSetsTest`, `pallasSetsTest_iff`: the test of `pallasSets` from a function that gives
  the datum at a state and a test of the set of a datum. It is the same for every class of the
  exchange.
* `gateSetsTest`, `gateSetsTest_iff`: the test of `gateSets`, the set of a round of the gate
  sumcheck for a datum. The polynomial that the round sent and the honest polynomial of the
  gate's tables are compared by their coefficients (`Pallas.agreeCoefficientsTest`), which
  needs no bound on the degree of the gate.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## From the datum at a state to the sets of a class -/

/-- **The test of the sets of a challenge of the exchange**, from a function that gives the
datum at a state and a test of the set of a datum: a state with a datum is tested with it, and
a state without one has an empty set. -/
def pallasSetsTest {α : Type} (datum? : Transcript → Option (PallasData α))
    (test : (ℕ → Bool) → PallasData α → Fp → Bool)
    (bits : blake3.Log → Transcript → ℕ → Bool) (log : blake3.Log) (s : Transcript) (c : Fp) :
    Bool :=
  datumTest (datum? s) fun d => test (bits log s) d c

/-- **The test decides the sets of a challenge of the exchange**, at a state where `datum?`
gives exactly the datum at the state, and for a test that decides the set of a datum. -/
theorem pallasSetsTest_iff {α : Type} {key : Key} {step : Pallas.Batch → Pallas.Step α} {k : ℕ}
    {S : (ℕ → Bool) → PallasData α → Set Fp} {datum? : Transcript → Option (PallasData α)}
    {test : (ℕ → Bool) → PallasData α → Fp → Bool}
    (htest : ∀ bits d c, test bits d c = true ↔ c ∈ S bits d)
    (bits : blake3.Log → Transcript → ℕ → Bool) (log : blake3.Log) {s : Transcript}
    (hdatum : ∀ d, datum? s = some d ↔ PallasAt key step k s d) (c : Fp) :
    pallasSetsTest datum? test bits log s c = true
      ↔ c ∈ pallasSets key step k S bits log s :=
  datumTest_iff hdatum fun d => htest (bits log s) d c

/-! ## The rounds of the gate sumcheck -/

/-- **The test of the set of a round of the gate sumcheck** (`gateSets`), for the bits of the
message and a datum: the datum is of a round of the sumcheck with at most as many coefficients
as the degree, the coefficients of the polynomial that the round sent are not those of the
honest polynomial of the gate's tables, and the two have the same value at the challenge. -/
def gateSetsTest (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ((Pallas.Affine × Array Fp) × Array Pallas.Affine)) (c : Fp) : Bool :=
  decide (d.result.fst.snd.size < key.relation.gateRounds)
    && decide (d.result.snd.size ≤ key.relation.gateDegree)
    && Pallas.agreeCoefficientsTest
      (Pallas.sentCoefficients (d.result.fst.fst.eval (Bitz.Bridge.pallasPad layout bits))
        (d.result.snd.toList.map fun a => a.eval (Bitz.Bridge.pallasPad layout bits)))
      (Pallas.tablesRound key.relation.gateRounds
        (Pallas.gateTables key.relation d.batch.equations
          (Pallas.selectionTables d.batch (Bitz.Join.slotValues key.relation bits))
          (Bitz.Join.slotValues key.relation bits))
        d.result.fst.snd.toList) (key.relation.gateCoordinate c)

/-- **The test decides the set of a round of the gate sumcheck**, for every datum. -/
theorem gateSetsTest_iff (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ((Pallas.Affine × Array Fp) × Array Pallas.Affine)) (c : Fp) :
    gateSetsTest key layout bits d c = true ↔ c ∈ gateSets key layout bits d := by
  have hround := Pallas.ofCoefficients_tablesRound key.relation.gateRounds
    key.relation.gateDegree
    (Pallas.gateTables key.relation d.batch.equations
      (Pallas.selectionTables d.batch (Bitz.Join.slotValues key.relation bits))
      (Bitz.Join.slotValues key.relation bits))
    (Pallas.length_le_gateDegree key.relation d.batch.equations
      (Pallas.selectionTables d.batch (Bitz.Join.slotValues key.relation bits))
      (Bitz.Join.slotValues key.relation bits)) d.result.fst.snd.toList
  unfold gateSetsTest gateSets gateRoundSetAt
  rw [Set.mem_ofPred_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, Pallas.agreeCoefficientsTest_iff, Pallas.ofCoefficients_sent, hround,
    and_assoc]

end PQZcash.Hinoki.Composition

module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasEnds
public import PQZcash.Hinoki.Soundness.Pallas.Coefficients

@[expose] public section

/-!
# Computed tests of the sets of the projection and of the batch of the forms, given the datum

The two challenges at the end of the third stage's exchange, each with the test of the set of
a datum. Both sets are `agreeSet` of polynomials that are given by their coefficients, so the
tests compare the coefficients (`Pallas.agreeCoefficientsTest`).

* `projectionSetsTest`, `projectionSetsTest_iff`: the test of `projectionSets`.
* `formsSetsTest`, `formsSetsTest_iff`: the test of `formsSets`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompElliptic.Fields.Pasta

/-- **The test of the set of the challenge of the projection** (`projectionSets`), for the bits
of the message and a datum: the value of the claim and the values that the gate sumcheck ended
with are not the sum of the slots' values and the values of the gate's tables, and the two
polynomials with these coefficients have the same value at the challenge. -/
def projectionSetsTest (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ProjectionData) (c : Fp) : Bool :=
  Pallas.agreeCoefficientsTest
    (d.result.linear.eval (Bitz.Bridge.pallasPad layout bits)
      :: Pallas.sentValues d.result.factors (Bitz.Bridge.pallasPad layout bits)
        key.relation.gateDegrees.sum)
    (Pallas.wordsValue d.batch.words (Bitz.Join.slotValues key.relation bits)
      :: Pallas.tableValues key.relation d.batch.equations
        (Pallas.selectionTables d.batch (Bitz.Join.slotValues key.relation bits))
        (Bitz.Join.slotValues key.relation bits) d.result.point) c

/-- **The test decides the set of the challenge of the projection**, for every datum. -/
theorem projectionSetsTest_iff (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ProjectionData) (c : Fp) :
    projectionSetsTest key layout bits d c = true ↔ c ∈ projectionSets key layout bits d := by
  unfold projectionSetsTest projectionSets Pallas.projectionSet
  rw [Finset.mem_coe, Pallas.agreeCoefficientsTest_iff]

/-- **The test of the set of the challenge of the batch of the forms** (`formsSets`), for the
bits of the message and a datum: the datum has as many forms as the layout says, the
coefficients of the batch's polynomial are not all zero, and its value at the challenge is
zero. -/
def formsSetsTest (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData FormsData) (c : Fp) : Bool :=
  decide (d.checks.size = Pallas.formCount key.relation.pallasLayout)
    && Pallas.agreeCoefficientsTest
      (((Pallas.project key.relation d.result.projection.point d.result.eta d.batch
            d.result.projection.factors d.result.projection.linear).snd.eval
            (Bitz.Bridge.pallasPad layout bits)
          - Pallas.wordsValue (Pallas.project key.relation d.result.projection.point
            d.result.eta d.batch d.result.projection.factors
            d.result.projection.linear).fst.words
            (Bitz.Join.slotValues key.relation bits))
        :: d.checks.toList.map fun a => a.eval (Bitz.Bridge.pallasPad layout bits)) [] c

/-- **The test decides the set of the challenge of the batch of the forms**, for every
datum. -/
theorem formsSetsTest_iff (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData FormsData) (c : Fp) :
    formsSetsTest key layout bits d c = true ↔ c ∈ formsSets key layout bits d := by
  unfold formsSetsTest formsSets Pallas.batchSet Pallas.batchPolynomial
  rw [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, Pallas.agreeCoefficientsTest_iff]
  rfl

end PQZcash.Hinoki.Composition

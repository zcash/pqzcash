module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PointTest
public import PQZcash.Hinoki.Soundness.Pallas.Coefficients

@[expose] public section

/-!
# Computed tests of the sets of the batch of the products, given the datum

The check of the products in one batch samples the coordinates of a mix and the challenges of
a sumcheck. Each has the test of the set of a datum.

* `batchMixSetsTest`, `batchMixSetsTest_iff`: the test of `batchMixSets`, the set of a
  coordinate of the mix, by the test of a fold (`foldTest`).
* `batchRoundSetsTest`, `batchRoundSetsTest_iff`: the test of `batchRoundSets`, the set of a
  round of the batch's sumcheck. The round's polynomial and the honest polynomial of the
  triples' pads are compared by their coefficients (`Pallas.agreeCoefficientsTest`).
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompElliptic.Fields.Pasta
open Pallas (Affine)

/-- **The test of the set of a coordinate of the mix of the batch** (`batchMixSets`), for the
bits of the message and a datum: the errors of the triples, with the coordinates before, are
not all zero and fold to zero at the challenge. -/
def batchMixSetsTest (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData (Array Fp)) (c : Fp) : Bool :=
  foldTest (arity key.relation.pallasLayout.products - d.result.size - 1)
    (Pallas.tableAt d.result.toList
      (Pallas.tripleErrors key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bits))) c

/-- **The test decides the set of a coordinate of the mix of the batch**, for every datum. -/
theorem batchMixSetsTest_iff (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData (Array Fp)) (c : Fp) :
    batchMixSetsTest key layout bits d c = true ↔ c ∈ batchMixSets key layout bits d := by
  unfold batchMixSetsTest batchMixSets
  rw [Finset.mem_coe, foldTest_iff]

/-- **The test of the set of a round of the batch's sumcheck** (`batchRoundSets`), for the bits
of the message and a datum: the datum is of a round of the sumcheck, the coefficients of the
round's polynomial are not those of the honest polynomial of the triples' pads, and the two
have the same value at the challenge. -/
def batchRoundSetsTest (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData BatchCheckData) (c : Fp) : Bool :=
  decide (d.result.round.earlier.size < d.result.mix.size)
    && Pallas.agreeCoefficientsTest
      (Pallas.quadraticCoefficients
        (d.result.round.claim.eval (Bitz.Bridge.pallasPad layout bits))
        { constant := d.result.round.constant.eval (Bitz.Bridge.pallasPad layout bits),
          quadratic := d.result.round.quadratic.eval (Bitz.Bridge.pallasPad layout bits) })
      (Pallas.productRound d.result.mix.toList.length
        (Pallas.triplePad key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bits) 0)
        (fun j => (Pallas.eqTable d.result.mix.toList).getD j 0
          * Pallas.triplePad key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bits) 1 j)
        d.result.round.earlier.toList) c

/-- **The test decides the set of a round of the batch's sumcheck**, for every datum. -/
theorem batchRoundSetsTest_iff (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData BatchCheckData) (c : Fp) :
    batchRoundSetsTest key layout bits d c = true ↔ c ∈ batchRoundSets key layout bits d := by
  unfold batchRoundSetsTest batchRoundSets batchRoundSetAt
  rw [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, Pallas.agreeCoefficientsTest_iff,
    Pallas.ofCoefficients_quadratic, Pallas.ofCoefficients_productRound]

end PQZcash.Hinoki.Composition

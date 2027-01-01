module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasPoint

@[expose] public section

/-!
# The ties of the third stage

The third stage has eight classes of challenges: the point that batches the equations, the
rounds of the gate sumcheck, the products' own sacrifices, the projection, the mix, the rounds
and the sacrifice of the check of the products in one batch, and the batch of the forms. Each
is tied in its own file. This file puts the ties together.

* `pallasExchangeTies` is the `StageTies` of the seven classes of the exchange, from
  `gateTies`, `ownTies`, `projectionTies`, `batchMixTies`, `batchRoundTies`,
  `batchSacrificeTies` and `formsTies`.
* `pallasStageWays` is the stage's `StageTies`: those and the point's (`pallasTies`). It adds
  no event of two queries (`length_extra_pallasStageWays`).
* `verify_soundness_tied_pallas_prob_le` is the verifier's theorem with the ties of the third
  and of the fourth stage.

## What is proved, and what is not

Proved: the third stage's ties, for every key whose domain is shorter than `2 ^ 64` bytes,
every adversary and all oracles, with no hypothesis about a class. Not proved here: the ties of the
fifth, the sixth and the seventh stage, which are hypotheses of
`verify_soundness_tied_pallas_prob_le`, and a bound on the queries of the game.
`verify_soundness_tied_prob_le` puts the three in
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`).
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {M : StageModel}

variable {key : Key} {A : Adversary}

/-- **The ties of the third stage's exchange**: the `StageTies` of its seven classes, for a
key whose domain is shorter than `2 ^ 64` bytes. -/
def pallasExchangeTies (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (pallasRestClasses P.counts) (StageModel.pallasRestWrongOf M key A P) :=
  pallasRestTies P (gateTies P hdomain) (ownTies P hdomain) (projectionTies P hdomain)
    (batchTies P (batchMixTies P hdomain) (batchRoundTies P hdomain)
      (batchSacrificeTies P hdomain))
    (formsTies P hdomain)

/-- **The ties of the third stage**: the `StageTies` of its eight classes, for a key whose
domain is shorter than `2 ^ 64` bytes. No hypothesis about a class is left. -/
def pallasStageWays (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A P.counts.pallas (StageModel.pallasWrongOf M key A P) :=
  pallasTies P hdomain (pallasExchangeTies P hdomain)

variable {scales : ℕ}

def pallasStageTies (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageTies scales key A P.counts.pallas (pallasWrongOf scales key A P) :=
  (pallasStageWays (M := .original scales) (A := A) P.toStageParts hdomain).original P

/-- The third stage's ties add no event of two queries. -/
theorem length_extra_pallasStageTies (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasStageTies (scales := scales) (A := A) P hdomain).extra.length = 0 :=
  rfl

/-- **Soundness with the extractor's message: `verify_soundness_tied_pallas_extract_prob_le`**, the
form of `verify_soundness_tied_pallas_prob_le` with the message given: the extractor's, read from
the log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses
are those of `verify_soundness_tied_pallas_prob_le`. -/
theorem verify_soundness_tied_pallas_extract_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬relationOf key P y.1.statement
          (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + (bitz.extra.length + ringSwitch.extra.length + opening.extra.length))) := by
  have h := verify_soundness_tied_bits_extract_prob_le P hdomain (pallasStageTies P hdomain) bitz
    ringSwitch opening hbitz hsixth hkey hrange htest hq
  rwa [length_extra_pallasStageTies, Nat.zero_add] at h

/-- **Soundness of Hinoki's verifier, with the ties of the third and of the fourth stage
proved.** As `verify_soundness_prob_le`, for a key whose domain is shorter than `2 ^ 64`
bytes. The hypotheses about the ties are those of the fifth, the sixth and the seventh
stage, with the charges of the fifth and the sixth stage's ways. It follows from
`verify_soundness_tied_pallas_extract_prob_le`, whose event contains this one. -/
theorem verify_soundness_tied_pallas_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (bitz : StageTies scales key A P.counts.bitz (bitzWrongOf scales key A P))
    (ringSwitch : StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P))
    (opening : StageTies scales key A P.counts.opening (openingWrongOf scales key A))
    (hbitz : bitz.ChargedBy .fp64Reduction P.counts.bitzError)
    (hsixth : ringSwitch.OfStage .ringSwitch)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
        (pairs + (bitz.extra.length + ringSwitch.extra.length + opening.extra.length))) :=
  (PMF.toOuterMeasure_mono _ fun _ hy => And.intro hy.1.1 fun h => hy.1.2 ⟨_, h⟩).trans
    (by apply verify_soundness_tied_pallas_extract_prob_le <;> assumption)

end PQZcash.Hinoki.Composition

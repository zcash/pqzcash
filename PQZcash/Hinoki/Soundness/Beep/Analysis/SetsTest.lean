module

public import PQZcash.Hinoki.Soundness.Beep.Analysis.PointsTest

@[expose] public section

/-!
# The tests of the sets of the analysis

`Beep.Analysis.sets` gives each challenge of the opening its set, and each level's queries their
set of positions. This file decides membership in each, by the tests of
`PQZcash/Hinoki/Soundness/Beep/Analysis/Tests.lean`, `DeepTest.lean`, `PointsTest.lean` and
`PQZcash/Hinoki/Soundness/Beep/Tests.lean`: searches through every message, every set of positions
and every element of the field, which are programs and not tests that one could run.

* `Setting.partSetTest`: the set of a part of a fold (`Setting.partSet`).
* `elementsTest`, `positionsTest`: the sets of `sets` (`elementsTest_iff`, `positionsTest_iff`).
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

namespace Setting

variable (s : Setting)

/-- Whether a fold was reached is decided: it compares numbers. -/
instance Reached.decidable (interleaved : Option ℕ) (start : State s) (folds : List Fold)
    (index : ℕ) : Decidable (s.Reached interleaved start folds index) := by
  unfold Reached
  infer_instance

/-- **Whether a block is in the set of a part of a fold**, computed: the fold was reached, and the
block is in the set of its points, of its challenge or of its batch. -/
def partSetTest (interleaved : Option ℕ) (samples : ℕ) (start : State s) (folds : List Fold)
    (index : ℕ) : Part → List F128 → Bool
  | .points, z =>
    decide (s.Reached interleaved start folds index)
      && s.pointsSetTest (s.widthAt index) (s.stateAt interleaved start folds index).word
        (s.deepRow (lanesAt interleaved index) (s.logAt index)) samples z
  | .challenge, z =>
    decide (s.Reached interleaved start folds index)
      && match z with
        | [α] => s.challengeSetTest (s.widthAt index)
            (s.stateAt interleaved start folds index).word
            (s.stateAt interleaved start folds index).weights
            (s.stateAt interleaved start folds index).claim
            ((folds.getD index blank).points.map
              (s.deepRow (lanesAt interleaved index) (s.logAt index)))
            (folds.getD index blank) α
        | _ => false
  | .batch, z =>
    decide (s.Reached interleaved start folds index
        ∧ (folds.getD index blank).evaluations.length
          = 2 * (folds.getD index blank).points.length
        ∧ (folds.getD index blank).points.length = samples)
      && s.listBatchTest (s.widthAt index)
        (foldWord (folds.getD index blank).challenge (s.stateAt interleaved start folds index).word)
        (bindLow (· * ·) (folds.getD index blank).challenge
          (s.stateAt interleaved start folds index).weights)
        (quadratic (folds.getD index blank).constant (folds.getD index blank).leading
          (s.stateAt interleaved start folds index).claim (folds.getD index blank).challenge)
        ((folds.getD index blank).points.map
          (s.deepRow (lanesAt interleaved index) (s.logAt index)))
        (bindLow (· * ·) (folds.getD index blank).challenge (folds.getD index blank).evaluations) z

/-- **The computed test of a part of a fold is membership in `partSet`.** -/
theorem partSetTest_iff (interleaved : Option ℕ) (samples : ℕ) (start : State s)
    (folds : List Fold) (index : ℕ) (part : Part) (z : List F128) :
    s.partSetTest interleaved samples start folds index part z = true
      ↔ z ∈ s.partSet interleaved samples start folds index part := by
  cases part with
  | points =>
    rw [partSetTest, partSet, Bool.and_eq_true, decide_eq_true_eq, pointsSetTest_iff]
    rfl
  | challenge =>
    simp only [partSet, Set.mem_ofPred_eq]
    match z with
    | [] => simp [partSetTest]
    | [α] =>
      rw [partSetTest, Bool.and_eq_true, decide_eq_true_eq, s.challengeSetTest_iff]
      simp only [List.cons.injEq, and_true, exists_eq_right']
      rfl
    | _ :: _ :: _ => simp [partSetTest]
  | batch =>
    rw [partSetTest, partSet, Bool.and_eq_true, decide_eq_true_eq, listBatchTest_iff]
    simp only [Set.mem_ofPred_eq, and_assoc]
    rfl

end Setting

variable (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
  (claim : RingSwitch.PackedClaim) (extended bindingPoints : List F128)

/-- **Whether a block is in the set of a round's challenge**, computed: the test of the set that
`sets` gives the round. -/
def elementsTest (round : Round) (seen : Seen p) (z : List F128) : Bool :=
  match round with
  | .binding => false
  | .batch =>
    listBatchSetTest p word extended claim.target (pins p bindingPoints)
      (bindingClaims claim.bindingValues) z
  | .fold tier index part =>
    (setting p tier).partSetTest (interleavedOf p tier) (tier.samples p index)
      (startOf p word claim extended bindingPoints (secondOf p seen) seen.messages.folded tier)
      (seen.messages.folds tier) index part z
  | .pin =>
    (setting p .second).pinSetTest (2 ^ p.second.lanesLog) (Setting.lanesOf (secondOf p seen))
      ((setting p .second).basis.weights (· * ·) p.secondLog) (pinSamples p) z
  | .queries _ => false
  | .join =>
    joinSetTest p word claim extended bindingPoints (secondOf p seen) seen.messages.folded z

/-- **The computed test of a round's set is membership in the set that `sets` gives it.** -/
theorem elementsTest_iff (round : Round) (seen : Seen p) (z : List F128) :
    elementsTest p word claim extended bindingPoints round seen z = true
      ↔ z ∈ (sets p word claim extended bindingPoints).elements round seen := by
  cases round with
  | binding => simp [elementsTest, sets, setsFor]
  | batch => exact listBatchSetTest_iff _ _ _ _ _
  | fold tier index part => exact Setting.partSetTest_iff _ _ _ _ _ _ _ _
  | pin => exact Setting.pinSetTest_iff _ _ _ _ _ _
  | queries tier => simp [elementsTest, sets, setsFor]
  | join => exact joinSetTest_iff _ _ _ _ _ _ _ _

/-- **Whether a position is in the set of a level's queries**, computed: the test of the set
that `sets` gives the level, with the candidates that it names. -/
def positionsTest (tier : Tier) (seen : Seen p) (x : ℕ) : Bool :=
  match tier with
  | .first =>
    (setting p .first).farSetTest
      (firstEnd p word claim extended bindingPoints seen.messages.folded.batch
        seen.messages.folded.first).word
      (pinnedTest p (secondOf p seen) seen.messages.folded) x
  | .second =>
    (setting p .second).farSetTest
      (secondEnd p word claim extended bindingPoints (secondOf p seen) seen.messages.folded).word
      (fun w => decide (w = seen.messages.folded.final)) x

/-- **The computed test of a level's queries is membership in the set that `sets` gives it.** -/
theorem positionsTest_iff (tier : Tier) (seen : Seen p) (x : ℕ) :
    positionsTest p word claim extended bindingPoints tier seen x = true
      ↔ x ∈ (sets p word claim extended bindingPoints).positions tier seen := by
  cases tier with
  | first => exact Setting.farSetTest_iff _ _ (fun w => pinnedTest_iff _ _ _ w) x
  | second =>
    exact Setting.farSetTest_iff _ _ (fun w => by simp) x

end PQZcash.Hinoki.Beep.Analysis

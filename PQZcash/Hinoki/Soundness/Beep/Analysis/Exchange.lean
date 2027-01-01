module

public import Mathlib.Data.List.GetD
public import PQZcash.Hinoki.Beep.Opening

@[expose] public section

/-!
# How many challenges an accepted exchange sampled

`Beep.Read` (`PQZcash/Hinoki/Beep/Opening.lean`) says what an accepted exchange read and
checked. It does not say how many field elements each of its challenges has, and the round
lemmas of the opening need those numbers: a batch has a challenge for each claim that it joins,
and a fold reads two evaluations for each of its points. This file reads them off the
exchange.

## What is proved

`shape_of_exchange`: an accepted run of `Beep.exchange` has the lengths of `Shape`. The first
batch has a challenge for the claim and one for each binding point. A fold has as many points
as `Security.foldSamples` gives for the message that it folds to, two evaluations for each, and
a challenge of its batch for the claim and one for each point (`FoldShape`). The points that
bind the second level's message are `Security.bindingSamples`, with an evaluation for each, and
the batch between the levels has a challenge for the claim, one for each of those evaluations,
and one for each queried row.

Nothing here is about soundness.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)

/-- Sampled points are as many as were asked for. -/
theorem length_of_points {O : blake3.Tables} :
    ∀ {count : ℕ} {e last : Exchange} {sampled : List F128},
      (points count).result O e = .ok (sampled, last) → sampled.length = count
  | 0, e, last, sampled, h => by
    rw [points, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | count + 1, e, last, sampled, h => by
    rw [points] at h
    obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨⟨bytes, next⟩, state, -, h⟩ := Step.of_result_bind h
    dsimp only at h
    obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, length_of_points hrest]

/-- **The lengths of what a fold read and sampled**, for its number of sampled points: the
points, two evaluations for each, and a challenge of the batch for the claim and one for each
point. -/
structure FoldShape (samples : ℕ) (fold : Fold) : Prop where
  /-- The fold sampled `samples` points. -/
  points : fold.points.length = samples
  /-- It read two evaluations for each point. -/
  evaluations : fold.evaluations.length = 2 * samples
  /-- Its batch has a challenge for the claim and one for each point. -/
  batch : fold.batch.length = samples + 1

/-- A fold that was read has the lengths of its number of sampled points. -/
theorem shape_of_fold {O : blake3.Tables} {foldWork batchWork samples : ℕ} {first : Bool}
    {e last : Exchange} {read : Fold}
    (h : (fold foldWork batchWork samples first).result O e = .ok (read, last)) :
    FoldShape samples read := by
  unfold fold at h
  obtain ⟨deep, state, hdeep, h⟩ := Step.of_result_bind h
  obtain ⟨evaluations, state, hevaluations, h⟩ := Step.of_result_bind h
  obtain ⟨polynomial, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨worked, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨challenge, state, -, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · obtain ⟨worked, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨batch, state, hbatch, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ⟨length_of_points hdeep, of_fields hevaluations, length_of_points hbatch⟩

/-- The folds of a level that were read each have the lengths of their number of sampled
points. -/
theorem shape_of_folds {O : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e last : Exchange} {read : List Fold},
      (folds foldWork batchWork samples first).result O e = .ok (read, last) →
        ∀ (i : ℕ) (found : Fold), read[i]? = some found → FoldShape (samples.getD i 0) found
  | [], first, e, last, read, h, i, found, hfound => by
    rw [folds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hfound
    simp at hfound
  | count :: samples, first, e, last, read, h, i, found, hfound => by
    rw [folds] at h
    obtain ⟨head, state, hhead, h⟩ := Step.of_result_bind h
    obtain ⟨tail, state, htail, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hfound
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hfound
      rw [← hfound]
      exact shape_of_fold hhead
    | succ i =>
      rw [List.getElem?_cons_succ] at hfound
      exact shape_of_folds htail i found hfound

/-- The fold `i` of a level samples as many points as the level's numbers give for the message
that it folds to. -/
theorem getD_foldSamples (security : Security) (log : ℕ) {lanesLog i : ℕ} (hi : i < lanesLog) :
    (foldSamples security log lanesLog).getD i 0 = security.foldSamples (log - 1 - i) := by
  rw [foldSamples, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- **The lengths of what an accepted exchange read and sampled.** -/
structure Shape (p : Policy) (first second : Security) (bindingPoints : List F128)
    (m : Messages) : Prop where
  /-- The first batch has a challenge for the claim and one for each binding point. -/
  batch : m.folded.batch.length = bindingPoints.length + 1
  /-- The first level has a fold for each bit of a lane's index. -/
  first_length : m.folded.first.length = p.first.lanesLog
  /-- A fold of the first level has the lengths of its number of sampled points. -/
  first : ∀ (i : ℕ) (fold : Fold), m.folded.first[i]? = some fold →
    FoldShape (first.foldSamples (p.packedLog - 1 - i)) fold
  /-- The points that bind the second level's message are as many as its numbers give. -/
  pinPoints : m.folded.pinPoints.length = second.bindingSamples p.secondLog
  /-- The prover sent an evaluation for each of them. -/
  pinClaims : m.folded.pinClaims.length = m.folded.pinPoints.length
  /-- The batch between the levels has a challenge for the claim, one for each of those
  evaluations, and one for each queried row. -/
  join : m.folded.join.length
    = 1 + m.folded.pinClaims.length + m.folded.opening.rows.length
  /-- The second level has a fold for each bit of a lane's index. -/
  second_length : m.folded.second.length = p.second.lanesLog
  /-- A fold of the second level has the lengths of its number of sampled points. -/
  second : ∀ (i : ℕ) (fold : Fold), m.folded.second[i]? = some fold →
    FoldShape (second.foldSamples (p.secondLog - 1 - i)) fold

/-- **An accepted exchange has the lengths of `Shape`.** -/
theorem shape_of_exchange {O : blake3.Tables} {mul : F128 → F128 → F128} {attempts : ℕ}
    {p : Policy} {first second : Security} {claim : PackedClaim}
    {extended bindingPoints : List F128} {e last : Exchange} {m : Messages}
    (h : (exchange mul attempts p first second claim extended bindingPoints).result O e
      = .ok (m, last)) :
    Shape p first second bindingPoints m := by
  unfold exchange at h
  dsimp only at h
  obtain ⟨worked, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨batch, state, hbatch, h⟩ := Step.of_result_bind h
  obtain ⟨firstFolds, state, hfirst, h⟩ := Step.of_result_bind h
  obtain ⟨roots, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨pinPoints, state, hpinPoints, h⟩ := Step.of_result_bind h
  obtain ⟨pinClaims, state, hpinClaims, h⟩ := Step.of_result_bind h
  obtain ⟨firstOpening, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨joined, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨join, state, hjoin, h⟩ := Step.of_result_bind h
  obtain ⟨secondFolds, state, hsecond, h⟩ := Step.of_result_bind h
  obtain ⟨final, state, -, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · obtain ⟨secondOpening, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨current, state', -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      have hfirstLength : firstFolds.length = p.first.lanesLog := by
        rw [(of_folds hfirst).1, length_foldSamples]
      have hsecondLength : secondFolds.length = p.second.lanesLog := by
        rw [(of_folds hsecond).1, length_foldSamples]
      exact
        { batch := length_of_points hbatch
          first_length := hfirstLength
          first := fun i fold hfold => by
            have hi : i < p.first.lanesLog := by
              rw [← hfirstLength]
              exact (List.getElem?_eq_some_iff.mp hfold).1
            rw [← getD_foldSamples first p.packedLog hi]
            exact shape_of_folds hfirst i fold hfold
          pinPoints := length_of_points hpinPoints
          pinClaims := of_fields hpinClaims
          join := length_of_points hjoin
          second_length := hsecondLength
          second := fun i fold hfold => by
            have hi : i < p.second.lanesLog := by
              rw [← hsecondLength]
              exact (List.getElem?_eq_some_iff.mp hfold).1
            rw [← getD_foldSamples second p.secondLog hi]
            exact shape_of_folds hsecond i fold hfold }
    · rw [result_refuseFor] at h
      exact absurd h (by simp)

end PQZcash.Hinoki.Beep.Analysis

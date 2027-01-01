module

public import PQZcash.Hinoki.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Pallas

@[expose] public section

/-!
# The queries of the fp64 bit sumcheck

The bit sumcheck asks only the transcript oracle. Its 25 mixes and the challenge of each of its
rounds are each sampled until a sample is an element of the extension, within `attempts`
samples, and each round has a proof of work of the circuit proof's kind.

* `BitSumcheck.within_challenge`: a challenge is at most `attempts` samples.
* `bitSumcheckQueries key attempts` and `queryBound_bitSumcheckWithin`: the stage for a key is
  within `25 * attempts + key.logBits * (3 + attempts)` queries, as a proof with another number
  of rounds than `key.logBits` is refused before its rounds.

## What is proved

The bound, for every key, every bound on the samples, every input and every path of the
oracles' answers. Every challenge is counted at its limit.
-/

namespace PQZcash.Hinoki.OwnQueries

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace BitSumcheck

/-- The invariant of the bit sumcheck's steps: none. -/
abbrev Any (_ : Transcript) : Prop := True

/-- Absorbing messages makes no query. -/
theorem within_absorbAll (messages : List (List UInt8)) :
    Within Any (Hinoki.BitSumcheck.absorbAll messages) 0 fun _ => True :=
  within_modify fun _ _ => trivial

/-- One sample of a challenge, and what follows if it is no element. -/
theorem within_sampleOr {otherwise : Hinoki.BitSumcheck.Step Fields.Fp64.Fq2} {n : ℕ}
    (h : Within Any otherwise (only .transcript n) fun _ => True) :
    Within Any (Hinoki.BitSumcheck.sampleOr otherwise) (only .transcript (1 + n))
      fun _ => True := by
  unfold Hinoki.BitSumcheck.sampleOr
  apply Within.weaken
  · apply within_bind (within_bind within_get fun _ _ =>
      within_lift' (queryBound_sample _ _ _))
    rintro ⟨bytes, sampled⟩ _
    apply within_bind (within_set trivial)
    intro _ _
    show Within _ _ (only .transcript n) _
    split
    · exact within_ret.weaken (by budget)
    · exact h
  · budget

/-- **A challenge is at most `attempts` samples.** -/
theorem within_challenge (attempts : ℕ) :
    Within Any (Hinoki.BitSumcheck.challenge attempts) (only .transcript attempts)
      fun _ => True := by
  induction attempts with
  | zero =>
    rw [Hinoki.BitSumcheck.challenge]
    exact within_refuse
  | succ attempts ih =>
    rw [Hinoki.BitSumcheck.challenge]
    exact (within_sampleOr ih).weaken (by budget)

/-- `count` challenges are at most `count * attempts` samples. -/
theorem within_challenges (attempts count : ℕ) :
    Within Any (Hinoki.BitSumcheck.challenges attempts count)
      (only .transcript (count * attempts)) fun _ => True := by
  induction count with
  | zero => exact within_ret.weaken (by budget)
  | succ count ih =>
    unfold Hinoki.BitSumcheck.challenges
    apply Within.weaken
    · exact within_bind (within_challenge attempts) fun _ _ =>
        within_bind ih fun _ _ => within_ret
    · budget

/-- A proof of work is three queries: the seed and the hash of the work, or the seed and the
hash and the seed again where the work is refused. -/
theorem within_checkWork (nonce : UInt64) :
    Within Any (Hinoki.BitSumcheck.checkWork nonce) (only .transcript 3) fun _ => True := by
  unfold Hinoki.BitSumcheck.checkWork
  apply Within.weaken
  · apply within_bind within_get
    intro t _
    apply within_bind (within_lift' (queryBound_checkCircuitWork _ _))
    intro r _
    show Within _ _ (only .transcript 1) _
    split
    · exact (within_set trivial).weaken (by budget)
    · apply Within.weaken
      · apply within_bind (within_lift' (queryBound_sample _ _ _))
        intro _ _
        exact within_throw (q := 0)
      · budget
  · budget

/-- The rounds are a proof of work and a challenge each. -/
theorem within_rounds (attempts : ℕ) (proof : List BitRound) :
    Within Any (Hinoki.BitSumcheck.rounds attempts proof)
      (only .transcript (proof.length * (3 + attempts))) fun _ => True := by
  induction proof with
  | nil => exact within_ret.weaken (by budget)
  | cons round rest ih =>
    unfold Hinoki.BitSumcheck.rounds
    apply Within.weaken
    · exact within_bind (within_absorbAll _) fun _ _ =>
        within_bind (within_checkWork _) fun _ _ =>
          within_bind (within_challenge attempts) fun _ _ =>
            within_bind ih fun _ _ => within_ret
    · budget

/-- **The exchange of the bit sumcheck**: 25 challenges, and a proof of work and a challenge for
each of `logBits` rounds. A proof with another number of rounds is refused before them. -/
theorem within_exchange (attempts columnBits logBits : ℕ) (proof : BitSumcheckProof) :
    Within Any (Hinoki.BitSumcheck.exchange attempts columnBits logBits proof)
      (only .transcript (25 * attempts + logBits * (3 + attempts))) fun _ => True := by
  unfold Hinoki.BitSumcheck.exchange
  split
  · exact within_refuse
  · apply Within.weaken
    · apply within_bind (within_absorbAll _)
      intro _ _
      apply within_bind (within_challenges attempts 25)
      intro _ _
      show Within _ _ (only .transcript (logBits * (3 + attempts))) _
      split
      · exact within_refuse
      · rename_i hlength
        rw [not_not] at hlength
        apply Within.weaken
        · apply within_bind (within_rounds attempts proof.rounds)
          intro _ _
          exact within_ret
        · rw [hlength]
          budget
    · budget

end BitSumcheck

/-- **The queries of the bit sumcheck for a key**, with `attempts` samples of a challenge at
most: 25 challenges, and a proof of work and a challenge for each round. -/
def bitSumcheckQueries (key : Key) (attempts : ℕ) : ℕ :=
  25 * attempts + key.logBits * (3 + attempts)

/-- **The bit sumcheck for a key is within its count**, for every input. -/
theorem queryBound_bitSumcheckWithin (key : Key) (attempts : ℕ)
    (words : Array CompElliptic.Fields.Pasta.PallasBaseField)
    (proof : Proof) (t : Transcript) :
    (key.bitSumcheckWithin attempts words proof t).QueryBound
      (only .transcript (bitSumcheckQueries key attempts)) := by
  unfold Key.bitSumcheckWithin
  exact queryBound_mono (queryBound_bind
    ((BitSumcheck.within_exchange _ _ _ _).queryBound trivial) fun _ => queryBound_pure _)
    (by unfold bitSumcheckQueries; budget)

end PQZcash.Hinoki.OwnQueries

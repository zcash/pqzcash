module

public import PQZcash.Hinoki.Beep.Limits
public import PQZcash.Hinoki.Soundness.Composition
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Opening
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.RingSwitch

@[expose] public section

/-!
# The verifier's own queries

The top theorems bound the queries of the game, the adversary's and the verifier's together.
This file gives a number for the verifier's: an explicit count from the key, the worst case for
every input, with every sampling loop at its limit.

* `Key.ownQueriesWithin key limits`: the sum of the counts of the stages
  (`PQZcash/Hinoki/Soundness/Composition/Verifier/OwnQueries/`): the start and the masked Pallas
  reduction, the bit sumcheck, the BitZ reduction and the ring switch, which ask the transcript
  oracle and, for the weights of a binary circuit's bound bits, the oracle of the binding
  weights, and the opening, which asks the transcript oracle and the two oracles of the Merkle
  trees. `Key.ownQueries` is the count within the model's limits.
* `Key.queryBound_verifyWithin` and `Key.queryBound_verify`: the verifier is within its count,
  for every public inputs and every bytes.
* `queryBound_game`: an adversary within `qA` makes a game within `qA` and the verifier's count.

## What is proved

The bounds, for every key, every input and every path of the oracles' answers. The count is
computed from the key's compiled circuit, its layouts and its policy, as the stages read them.
`PQZcash/Hinoki/Soundness/Bound/OwnQueries.lean` evaluates its sum at the Recovery key.
-/

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.OwnQueries

variable {scales : ℕ}

/-- **The verifier's own queries, within limits on its samples**: the counts of its stages, the
start and the masked Pallas reduction, the bit sumcheck, the BitZ reduction and the ring switch,
and the opening. -/
def Key.ownQueriesWithin (key : Key) (limits : SamplingLimits) : Blake3Oracle → ℕ :=
  only .transcript (2 + pallasReductionQueries key + bitSumcheckQueries key limits.challenge
      + bitzQueries key limits.prime)
    + ringSwitchQueries key + openingQueries key limits.opening.samples

/-- **The verifier's own queries**: its count within the model's limits. -/
def Key.ownQueries (key : Key) : Blake3Oracle → ℕ :=
  key.ownQueriesWithin SamplingLimits.verifier

/-- **The verifier within limits is within its count**, for every public inputs and every
bytes. -/
theorem Key.queryBound_verifyWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    (key.verifyWithin limits publicInputs bytes).QueryBound (key.ownQueriesWithin limits) := by
  unfold Key.verifyWithin Key.beepOfBytesWithin Key.ringSwitchOfBytesWithin
    Key.bitzOfBytesWithin Key.bitSumcheckOfBytesWithin
  refine queryBound_mono (queryBound_bind (q₂ := 0) ?_ fun _ => queryBound_pure _)
    (le_of_eq (add_zero _))
  refine queryBound_bind (q₂ := openingQueries key limits.opening.samples) ?_ fun r => ?_
  · refine queryBound_bind (q₂ := ringSwitchQueries key) ?_ fun r => ?_
    · refine queryBound_mono (queryBound_bind (q₁ := only .transcript
        (2 + pallasReductionQueries key + bitSumcheckQueries key limits.challenge))
        (q₂ := only .transcript (bitzQueries key limits.prime)) ?_ fun r => ?_) ?_
      · refine queryBound_mono (queryBound_bind (q₂ := only .transcript
          (bitSumcheckQueries key limits.challenge)) (queryBound_pallasOfBytes _ _ _)
          fun r => ?_) (le_of_eq (only_add _ _ _))
        split
        · exact queryBound_mono (queryBound_bind (queryBound_bitSumcheckWithin _ _ _ _ _)
            fun _ => queryBound_pure _) (by budget)
        all_goals exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
      · split
        · split
          · exact queryBound_mono (queryBound_bind (queryBound_bitzReductionUsing _ _ _ _ _ _ _)
              fun _ => queryBound_pure _) (by budget)
          · exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
        all_goals exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
      · rw [only_add]
    · split
      · split
        · exact queryBound_mono (queryBound_bind (queryBound_ringSwitchUsing _ _ _ _)
            fun _ => queryBound_pure _) (by simp)
        all_goals exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
      all_goals exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
  · split
    · split
      · exact queryBound_mono (queryBound_bind (queryBound_beepOpeningWithin _ _ _ _)
          fun _ => queryBound_pure _) (by simp)
      all_goals exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
    all_goals exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _

/-- **The verifier is within its own count**, for every public inputs and every bytes. -/
theorem Key.queryBound_verify (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    (key.verify publicInputs bytes).QueryBound key.ownQueries := by
  rw [Key.verify_eq_verifyWithin]
  exact key.queryBound_verifyWithin _ _ _

/-- **The verifier's own count does not depend on the limit on the reads of a scale**: the
mixer of the mask asks no oracle. -/
theorem Key.ownQueriesWithin_reading (key : Key) (scales : ℕ) :
    key.ownQueriesWithin (SamplingLimits.reading scales) = key.ownQueries :=
  rfl

namespace Composition

variable {scales : ℕ}

/-- **The game's budget from the adversary's**: an adversary within `qA` makes the game of
soundness for a key, with any limit on the reads of a scale, within `qA` and the verifier's own
count. The mixer asks no oracle, so the count does not depend on that limit. -/
theorem queryBound_game {key : Key} {A : Adversary} {qA : Blake3Oracle → ℕ}
    (hA : A.QueryBound qA) : (game scales key A).QueryBound fun i => qA i + key.ownQueries i := by
  unfold game soundnessGame
  refine queryBound_mono (queryBound_bind hA fun out => queryBound_bind
    (key.queryBound_verifyWithin (SamplingLimits.reading scales) out.1 out.2) fun _ =>
      queryBound_pure _) fun j => ?_
  simp [Key.ownQueriesWithin_reading]

end Composition

end PQZcash.Hinoki

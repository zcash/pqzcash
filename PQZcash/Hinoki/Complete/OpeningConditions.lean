module

public import PQZcash.Hinoki.Beep.Limits
public import PQZcash.Hinoki.Complete.OpeningExchange
public import PQZcash.Hinoki.Soundness.Bound.Limits
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Witness
import all Init.Data.Array.Basic

@[expose] public section

/-!
# The conditions of the opening's completeness, for a key

`Complete.Opening.Key.beepOpening_accepts` (`PQZcash/Hinoki/Complete/OpeningExchange.lean`)
takes two conditions about the key that are not about the honest prover. This file says what
gives them.

* **The levels of the policy** (`Policy.levelsCheck`, with `levelsCheck_iff`, in
  `OpeningExchange.lean`): each of the two levels has a power of two of positions and asks for
  one position at least. It is a computed check. The two small keys of the soundness side pass
  it (`smallKey_levelsCheck`,
  `falseKey_levelsCheck`), and so does every key that passes the comparison with the Recovery
  key's numbers (`levelsCheck_of_hasCounts`).
* **The claim's weights extend** (`Mask.extend … = .ok extended`). Besides the scales of the mask
  it asks that the weights have one for each data word and none past them, and that the layout is
  not refused. `extend_of_findsScalesOf` gives it from those and `Key.FindsScalesOf` of the proof's
  bytes, the form that the soundness side has for the limit on a scale.

## What is proved, and what is not

All of the above. That BLAKE3's mixer finds every scale (`Key.FindsScalesOf`) is not proved
here, and the soundness side does not prove it either.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Hinoki.Beep

/-! ## The levels of the policy -/

/-- The small key of the soundness side passes the check of the levels. -/
theorem smallKey_levelsCheck :
    Composition.Witness.smallKey.policy?.map Policy.levelsCheck = some true := by
  decide +kernel

/-- The false key of the soundness side passes the check of the levels. -/
theorem falseKey_levelsCheck :
    Composition.Witness.falseKey.policy?.map Policy.levelsCheck = some true := by
  decide +kernel

/-- **A key that passes the comparison with the Recovery key's numbers passes the check of the
levels**: its policy is the Recovery key's, whose levels have 37 queries among `2 ^ 17` positions
and 28 among `2 ^ 16`. -/
theorem levelsCheck_of_hasCounts {key : Key} (h : Composition.Recovery.hasCounts key = true) :
    key.policy? = some Composition.Recovery.policy
      ∧ Composition.Recovery.policy.levelsCheck = true := by
  refine ⟨Composition.Recovery.policy?_of_hasCounts h, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := Composition.Recovery.levels_eq
  rw [Policy.levelsCheck_iff, h1, h2, h3, h4, Nat.log2_two_pow, Nat.log2_two_pow]
  norm_num

/-! ## The claim's weights extend -/

/-- **The claim's weights extend**, for a proof whose bytes find every scale of the key's mask
(`Key.FindsScalesOf`): if the claim has the proof's seed, a weight for each data word of the
policy and none past them that is not zero, and the policy's layout is not refused, then the
weights extend to the committed message. -/
theorem extend_of_findsScalesOf {key : Key} {bytes : List UInt8} (hfinds : key.FindsScalesOf bytes)
    {p : Policy} (hpolicy : key.policy? = some p) {proof : Proof}
    (hdecode : key.decodeProof? bytes = some proof) {claim : RingSwitch.PackedClaim}
    (hseed : claim.mixerSeed = proof.mixerSeed)
    (hsize : p.maskLayout.active ≤ claim.weights.size)
    (htail : (claim.weights.extract p.maskLayout.active claim.weights.size).any (· != 0) = false)
    (hlayout : Mask.visit p.maskLayout (blake3Mixer proof.mixerSeed) bounds.scales
      ≠ .error .refused) :
    ∃ extended, Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) bounds.scales
      claim.weights = .ok extended := by
  have hbound := hfinds p proof hpolicy hdecode
  rw [hseed]
  unfold Mask.extend
  have hcond : ¬(claim.weights.size < p.maskLayout.active
      ∨ (claim.weights.extract p.maskLayout.active claim.weights.size).any (· != 0)) := by
    rintro (h | h)
    · omega
    · rw [htail] at h
      exact Bool.false_ne_true h
  simp only [hcond, ↓reduceIte]
  cases hvisit : Mask.visit p.maskLayout (blake3Mixer proof.mixerSeed) bounds.scales with
  | error failure =>
    cases failure
    · exact absurd hvisit hlayout
    · exact absurd hvisit hbound
  | ok mixes => exact ⟨_, rfl⟩

end PQZcash.Hinoki.Complete.Opening

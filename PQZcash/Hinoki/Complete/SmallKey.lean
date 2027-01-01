module

public import PQZcash.Hinoki.Complete.HonestProof
public import PQZcash.Hinoki.Complete.OpeningConditions
import all Init.Data.String.Defs
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Extra

@[expose] public section

/-!
# The key's checks of the honest prover's theorem, at the small key

`Complete.Key.verify_accepts_honest` (`PQZcash/Hinoki/Complete/HonestProof.lean`) takes four
checks of the key: the conditions of the soundness lemmas (`Key.soundnessConditions`), the range
of its indices (`Relation.inRange`), the levels of its policy (`Policy.levelsCheck`) and the fit of
its binary circuit (`Setup.circuitCheck`). This file shows that a key meets all four: the small key
of the soundness side (`Composition.Witness.smallKey`, whose statement has a message, unlike the
key whose equation is `1 = 0`), each by evaluation in the kernel (`smallKey_meets`).

## What is proved, and what is not

The checks of the key. The other hypotheses of the theorem are not discharged here for this key:
the conditions of the honest prover's run (the nonces that pass, the challenges that are not
refused, the samples that find their positions) are about the oracles' tables, which are
functions on all queries and which the kernel cannot search.

The theorem also takes that the key's streams fit their 4 bytes of length (`shapeFits`), which the
small key meets too (`smallKey_shapeFits`).
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Hinoki.Composition.Witness

/-- The small key's binary circuit fits the ring switch. -/
theorem smallKey_circuitCheck :
    smallKey.ringSwitchSetup?.map RingSwitch.Setup.circuitCheck = some true := by
  decide +kernel

/-- **The small key passes every check of the key that the honest prover's theorem takes**, for its
parts (`Composition.Witness.smallParts`): the conditions of the soundness lemmas, the range of its
indices, the levels of its policy and the fit of its binary circuit. -/
theorem smallKey_meets :
    smallKey.soundnessConditions = true ∧ smallKey.relation.inRange = true
      ∧ smallParts.policy.levelsCheck = true ∧ smallParts.setup.circuitCheck = true := by
  refine ⟨smallKey_conditions, smallKey_inRange, ?_, ?_⟩
  · have h := Opening.smallKey_levelsCheck
    rw [smallParts.policy_eq, Option.map_some, Option.some.injEq] at h
    exact h
  · have h := smallKey_circuitCheck
    rw [smallParts.setup_eq, Option.map_some, Option.some.injEq] at h
    exact h

/-- **The small key's streams fit their 4 bytes of length** (`shapeFits` of its shape). -/
theorem smallKey_shapeFits : smallKey.proofShape?.map shapeFits = some true := by
  decide +kernel

end PQZcash.Hinoki.Complete

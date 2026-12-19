import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey

/-!
# The model against public inputs that the key does not take

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with one public input
changed: the first limb of the anchor is `2 ^ 128`. The Recovery key declares each limb of the
anchor an unsigned integer of at most 128 bits, so it does not take these public inputs, and the
verifier rejects them before it hashes anything. The run has no transcript, no Merkle check and
no claim.

The key's declaration is in the compiled circuit, which a capture does not hold, so nothing here
checks the bound itself. The run records that the verifier stops at its first stage on these
public inputs. A Lean verifier that has the key has to stop there too.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** There is no transcript to follow, so this says that every
string of the capture is well formed. -/
theorem capture_replays : capture.replays = true := by native_decide

/-- **The run is bound to its statement**: it has no transcript that could start otherwise. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

/-- **The stages agree with the run**: it stopped at the public inputs, with no transcript and no
claim. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- The run ended at the public inputs, before the verifier hashed anything: no transcript, no
Merkle check and no claim. -/
theorem capture_stages :
    capture.rejectedIn = some .publicInputs
      ∧ capture.transcripts.length = 0 ∧ capture.openings.length = 0
      ∧ capture.claims.pallas.isNone = true := by
  decide +kernel

/-- **The refused value.** The first public input is `2 ^ 128`, which is one more than an
unsigned integer of 128 bits can be. -/
theorem capture_refused :
    (capture.publicInputs.head?.bind fun column => (split? 32 (unhex column)).map fun
      (first, _) => leNat first) = some (2 ^ 128) := by
  native_decide

end PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance

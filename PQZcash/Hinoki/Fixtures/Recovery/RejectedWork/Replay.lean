import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey

/-!
# The model against a Recovery proof with a wrong nonce

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with one bit of the
circuit proof's nonce changed. The verifier rejects it at the first proof of work, so the run has
the start of one transcript and nothing else.

The model follows the run to that check and rejects there, on the same hash input.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedWork

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** The model's transcript hashes the bytes that the Rust hashed,
and its proof of work hashes the same input and is rejected. -/
theorem capture_replays : capture.replays = true := by native_decide

/-- **The run is bound to its statement.** The circuit transcript starts with the circuit's
digest, the public inputs and the proof's commitment, and the rejected proof of work is on the
proof's nonce. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

/-- **The stages agree with the run**: it stopped at the circuit's proof of work, which its
transcript ends with. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- The run ended at the first proof of work: one transcript, whose last call is a rejected proof
of work, no Merkle check, and no claim. -/
theorem capture_stages :
    capture.rejectedIn = some .circuitWork
      ∧ capture.transcripts.map (·.domain) = [Context.circuitProof.string]
      ∧ (capture.transcripts.map fun t => t.events.getLast?.map fun
          | .circuitWork _ _ _ accepted => accepted
          | _ => true) = [some false]
      ∧ capture.openings.length = 0 ∧ capture.claims.packed.isNone = true := by
  decide +kernel

end PQZcash.Hinoki.Fixtures.Recovery.RejectedWork

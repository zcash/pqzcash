import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedPallasReduction.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey

/-!
# The model against a Recovery proof with a wrong Pallas message

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with one bit changed in the
first message of the Pallas reduction. The circuit's own proof of work passes. The reduction then
absorbs the changed message, so its first proof of work is on another transcript than the prover's
and fails. The run has the start of one transcript and no claim.

The run stops one check after the run with a wrong nonce, in the same transcript and in the next
stage. It is the fixture that tells the two stages apart: the circuit's proof of work is the first
of its transcript, and the reductions check the later ones.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedPallasReduction

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** The model's transcript hashes the bytes that the Rust hashed,
accepts the circuit's proof of work and rejects the reduction's, each on the same hash input. -/
theorem capture_replays : capture.replays = true := by native_decide

/-- **The run is bound to its statement.** The circuit transcript starts with the header that the
key, the public inputs and the proof give, and its first proof of work is on the proof's nonce. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

/-- **The stages agree with the run**: it stopped in the Pallas reduction, at a proof of work that
is not the first of its transcript, and the reduction handed no claim on. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- The run ended in the Pallas reduction: one transcript, which checked two proofs of work and
whose last call is the second of them, rejected, and no claim. -/
theorem capture_stages :
    capture.rejectedIn = some .pallasReduction
      ∧ capture.transcripts.map (·.domain) = [Context.circuitProof.string]
      ∧ capture.transcripts.map (·.works) = [2]
      ∧ capture.transcripts.map (·.rejectsWork) = [true]
      ∧ capture.claims.pallas.isNone = true := by
  decide +kernel

end PQZcash.Hinoki.Fixtures.Recovery.RejectedPallasReduction

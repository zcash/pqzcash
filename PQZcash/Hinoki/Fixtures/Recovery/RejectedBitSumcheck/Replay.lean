import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedBitSumcheck.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey

/-!
# The model against a Recovery proof with a wrong bit-sumcheck message

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with one bit changed in the
first message of the bit sumcheck. The Pallas reduction passes and hands its claim on. The bit
sumcheck then absorbs the changed message, and its first proof of work fails. The run has the start
of one transcript, and the claim of the Pallas reduction alone.

It is the fixture that ties the claim of the Pallas reduction to the stage after it: the claim is
there because the run went on to the bit sumcheck, which itself handed nothing on.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedBitSumcheck

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** The model's transcript hashes the bytes that the Rust hashed,
accepts every proof of work of the Pallas reduction and rejects the bit sumcheck's, each on the same
hash input. -/
theorem capture_replays : capture.replays = true := by native_decide

/-- **The run is bound to its statement.** The circuit transcript starts with the header that the
key, the public inputs and the proof give, and its first proof of work is on the proof's nonce. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

/-- **The stages agree with the run**: it stopped in the bit sumcheck, at a proof of work, with the
claim of the Pallas reduction and no later one. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- The run ended in the bit sumcheck: one transcript, whose last call is a rejected proof of work,
the claim of the Pallas reduction, and no claim of the bit sumcheck. -/
theorem capture_stages :
    capture.rejectedIn = some .bitSumcheck
      ∧ capture.transcripts.map (·.domain) = [Context.circuitProof.string]
      ∧ capture.transcripts.map (·.rejectsWork) = [true]
      ∧ capture.claims.pallas.isSome = true ∧ capture.claims.bits.isNone = true := by
  decide +kernel

end PQZcash.Hinoki.Fixtures.Recovery.RejectedBitSumcheck

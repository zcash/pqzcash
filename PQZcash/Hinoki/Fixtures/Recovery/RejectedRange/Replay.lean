import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey

/-!
# The model against a Recovery proof with a column that is out of range

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with the top bit of the first
column of the bit sumcheck set. The sumcheck announces each column as 8 bytes and requires it to be
below a power of two that is at most `2 ^ 63`. It checks that before it absorbs any column, so the
run stops in the bit sumcheck with every hash check passed.

The Pallas reduction runs to its end and hands its claim on. No hash check records the refusal, so
the run shows only how far it got: the circuit transcript ends where the Pallas reduction does.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedRange

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** The model's transcript hashes the bytes that the Rust hashed and
accepts every proof of work of the Pallas reduction, each on the same hash input. -/
theorem capture_replays : capture.replays = true := by native_decide

/-- **The run is bound to its statement.** The circuit transcript starts with the header that the
key, the public inputs and the proof give, and its first proof of work is on the proof's nonce. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

/-- **The stages agree with the run**: it stopped in the bit sumcheck with no failed hash check,
with the claim of the Pallas reduction and no later one. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- The run ended in the bit sumcheck before the sumcheck absorbed anything: one transcript, whose
proofs of work all passed, the claim of the Pallas reduction, and no claim of the bit sumcheck. -/
theorem capture_stages :
    capture.rejectedIn = some .bitSumcheck
      ∧ capture.transcripts.map (·.domain) = [Context.circuitProof.string]
      ∧ capture.transcripts.map (·.rejectsWork) = [false]
      ∧ capture.claims.pallas.isSome = true ∧ capture.claims.bits.isNone = true := by
  decide +kernel

/-- **The refused value.** The first column that the bit sumcheck announces is not below `2 ^ 63`,
so it is not below the bound of any key. -/
theorem capture_refused :
    capture.firstColumn?.any (2 ^ 63 ≤ ·) = true := by
  native_decide

end PQZcash.Hinoki.Fixtures.Recovery.RejectedRange

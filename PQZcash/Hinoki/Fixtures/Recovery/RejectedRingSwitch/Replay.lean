import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey

/-!
# The model against a Recovery proof with a wrong ring-switch message

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with one bit changed at the
start of what the ring switch reads. The BitZ reduction passes and hands on its claim, a sum over
the packed witness. The ring switch starts its transcript, absorbs the reduction's messages, and
fails at its first proof of work, before the binary circuit and the batching.

It is the fixture that ties the claim of the BitZ reduction to the stage after it, and the only
rejected run whose sum claim stands alone: the binary and batched claims, the binding weights and
the packed claim all come later in the ring switch.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** The three transcripts of the model hash the bytes that the Rust
hashed. The model accepts every proof of work before the ring switch's and rejects that one, on the
same hash input. -/
theorem capture_replays : capture.replays = true := by native_decide

/-- **The run is bound to its statement.** The circuit transcript starts with the header that the
key, the public inputs and the proof give, and both reductions start with the context that the
circuit transcript sampled last, the proof's commitment and the key's grid and parameters. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

/-- **The stages agree with the run**: it stopped in the ring switch, at a proof of work of the ring
switch's transcript, with the claims of the three stages before it and nothing of the opening. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- **The tables of the sum claim agree with their fingerprints, and the claim with its
evaluation.** The column tables are held in full, and each evaluates to its fingerprint. The
evaluation of the claim is that of its three terms. -/
theorem capture_tablesAgree : capture.tablesAgree = true := by native_decide

/-- The run ended in the ring switch: three transcripts, of which the third ends with a rejected
proof of work, the claim of the BitZ reduction with its three terms, and no packed claim. -/
theorem capture_stages :
    capture.rejectedIn = some .ringSwitch
      ∧ capture.transcripts.map (·.domain) =
        [Context.circuitProof, .fp64Reduction, .ringSwitch].map Context.string
      ∧ capture.transcripts.map (·.rejectsWork) = [false, false, true]
      ∧ capture.claims.arithmetic.isSome = true ∧ capture.claims.packed.isNone = true
      ∧ capture.tables.length = 6 := by
  decide +kernel

end PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch

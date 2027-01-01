module

public import PQZcash.Hinoki.Capture.Blake3
public import PQZcash.Hinoki.Capture.Proof
public import PQZcash.Hinoki.Capture.Replay
public import PQZcash.Hinoki.Capture.Verifier
public import PQZcash.Hinoki.Fixtures.Recovery.RejectedOpening.Fixture
public import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
meta import PQZcash.Hinoki.Capture.Blake3
meta import PQZcash.Hinoki.Capture.Verifier
meta import PQZcash.Hinoki.Fixtures.Recovery.RejectedOpening.Fixture
meta import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
import all Init.Data.String.Defs
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The model against a Recovery proof with a wrong salt

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with one bit of its last
byte changed. That byte is in the salt of the last row that the second level opens, so the
verifier gets through every transcript and the first Merkle check, and rejects the second.

The model follows the whole run, hashes the same leaves and nodes in the second Merkle check, and
rejects it as the Rust did.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedOpening

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** Every transcript of the model hashes the bytes that the Rust
hashed, and the model accepts the first Merkle check and rejects the second, on the same leaves
and nodes. -/
theorem capture_replays : capture.replays = true := by native_decide

/-- **The model replays the run with BLAKE3 itself.** The oracles are answered by `blake3Tables`,
which computes BLAKE3 in the modes and under the context strings of `blake3Input`, where
`capture_replays` reads the answers from the capture. So the model arrives by itself at every
byte that a transcript sampled, and at the decision of every proof of work and of every Merkle
check. `Capture.replaysBlake3_eq` turns the statement into the same replay with the work of each
stream shared, which is what `native_decide` evaluates. -/
theorem capture_replaysBlake3 : capture.replaysWith blake3Tables = true := by
  rw [← replaysBlake3_eq]
  native_decide

/-- **The hashes that the run records are BLAKE3's**: every hash that the capture records for a
proof of work or for a Merkle check, the start of the mixer's stream if the run got to it, and the
point of the table fingerprints. -/
theorem capture_hashesAreBlake3 : capture.hashesAreBlake3 = true := by native_decide

/-- **The key digest is BLAKE3's hash of the run's key**: of the domain, the circuit digest, the
grid and the frame that the capture records. These strings are short, and the kernel checks
it. -/
theorem capture_keyDigest : capture.key.digestIsBlake3 = true := by decide +kernel

/-- **The proof decodes** by the layout of a proof, at the shape that the Recovery key fixes: the
rounds of its bit sumcheck, the lengths of its Pallas stream and of its BitZ reduction stream, and
the lengths of the opening stream that the key takes. So its bytes are the encoding of the proof
that they decode to (`Proof.decode?_eq_some_iff`), and what the other checks read at fixed
offsets are that proof's parts (`Capture.readers_of_decodedProof?`). -/
theorem capture_proofDecodes : capture.proofDecodes proofShape = true := by native_decide

/-- **The run is bound to its statement.** As for the accepted run: the change is in a salt, which
no transcript's start depends on. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

/-- The run is ready for the start of the verifier: its key's digest and frame have their lengths,
its public inputs are canonical, and the header of its circuit transcript is shorter than `2 ^ 64`
bytes. The kernel checks it. -/
theorem capture_startReady : capture.startReady = true := by decide +kernel

/-- **The verifier's start agrees with the run.** On the run's key, public inputs and decoded
proof, and with BLAKE3 for the oracles, the Lean verifier accepts the first proof of work, as the
Rust did. The transcript that it leaves has the bytes that the Rust had hashed, and its work hash
takes the input that the run records. This is not run: it follows from the replay against BLAKE3,
from the binding to the statement and from the decoding of the proof. -/
theorem capture_start : capture.startAgrees proofShape = true :=
  Capture.startAgreesWith_of_replaysWith capture_replaysBlake3 capture_bindsStatement
    capture_proofDecodes capture_startReady

/-- **The verifier's check of the public inputs agrees with the run.** The Recovery key takes the
public inputs of this run, which got past its first stage. The kernel checks it. -/
theorem capture_instance : capture.instanceAgrees instanceColumns instanceRule = true := by
  decide +kernel

/-- **The stages agree with the run**: it stopped in the opening, at a Merkle check. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- **The tables of the sum claims agree with their fingerprints, and the arithmetic claim with its
evaluation.** -/
theorem capture_tablesAgree : capture.tablesAgree = true := by native_decide

/-- **The batched claim is the arithmetic claim plus the binary one**, scaled by the challenge that
the ring switch sampled, as in the accepted run. -/
theorem capture_batchAgrees : capture.batchAgrees = true := by native_decide

/-- The run ended at the second Merkle check, with every transcript and claim that the accepted
run has. -/
theorem capture_stages :
    capture.rejectedIn = some .opening
      ∧ capture.transcripts.map (·.domain) =
        [Context.circuitProof, .fp64Reduction, .ringSwitch, .opening, .witnessBinding].map
          Context.string
      ∧ capture.openings.map (·.accepted) = [true, false]
      ∧ capture.claims.levels.length = 2 := by
  decide +kernel

end PQZcash.Hinoki.Fixtures.Recovery.RejectedOpening

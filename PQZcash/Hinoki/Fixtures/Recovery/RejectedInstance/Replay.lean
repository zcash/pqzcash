module

public import PQZcash.Hinoki.Capture.Blake3
public import PQZcash.Hinoki.Capture.Proof
public import PQZcash.Hinoki.Capture.Replay
public import PQZcash.Hinoki.Capture.Verifier
public import PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance.Fixture
public import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
meta import PQZcash.Hinoki.Capture.Blake3
meta import PQZcash.Hinoki.Capture.Verifier
meta import PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance.Fixture
meta import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
import all Init.Data.String.Defs
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The model against public inputs that the key does not take

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with one public input
changed: the first limb of the anchor is `2 ^ 128`. The Recovery key declares each limb of the
anchor an unsigned integer of at most 128 bits, so it does not take these public inputs, and the
verifier rejects them before it hashes anything. The run has no transcript, no Merkle check and
no claim.

The key's declaration is in the compiled circuit, which a capture does not hold.
`Recovery/PinnedKey.lean` gives it, and the key check compares it with the key. `capture_instance`
says that it refuses these public inputs, as the run records that the verifier stops at its first
stage on them.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** There is no transcript to follow, so this says that every
string of the capture is well formed. -/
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
    (capture.publicInputs.head?.bind fun column => (readBytes 32 (unhex column)).map fun
      (first, _) => leNat first) = some (2 ^ 128) := by
  native_decide

/-- **The verifier's check of the public inputs agrees with the run.** The Recovery key refuses the
public inputs of this run, which stopped at its first stage: the first one is `2 ^ 128`, where the
key declares an integer of 128 bits. The kernel checks it. -/
theorem capture_instance : capture.instanceAgrees instanceColumns instanceRule = true := by
  decide +kernel

end PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance

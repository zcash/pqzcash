module

public import PQZcash.Hinoki.Capture.Blake3
public import PQZcash.Hinoki.Capture.Proof
public import PQZcash.Hinoki.Capture.Replay
public import PQZcash.Hinoki.Capture.Verifier
public import PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding.Fixture
public import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
public import CompElliptic.Fields.Pasta
meta import PQZcash.Hinoki.Capture.Blake3
meta import PQZcash.Hinoki.Capture.Verifier
meta import PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding.Fixture
meta import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
import all Init.Data.String.Defs
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The model against a Recovery proof with a field element that is not canonical

`Fixture.lean` is the Rust verifier's run on the stored Recovery proof with the top bit of the first
field element of the Pallas reduction set. The 32 bytes of the element then spell an integer above
the modulus of the Pallas base field. The reduction refuses the element as it decodes it, before it
absorbs it, so the run stops in the Pallas reduction with every hash check passed.

A proof with such an element is not the encoding of any proof that the verifier accepts, and a Lean
verifier has to refuse it too. No hash check records the refusal, so the run shows only how far it
got: the circuit transcript ends with the tag of the reduction, and absorbs none of its messages.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** The model's transcript hashes the bytes that the Rust hashed and
accepts the circuit's proof of work on the same hash input. -/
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

/-- **The run is bound to its statement.** The circuit transcript starts with the header that the
key, the public inputs and the proof give, and its proof of work is on the proof's nonce. -/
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

/-- **The stages agree with the run**: it stopped in the Pallas reduction with no failed hash check,
and the reduction handed no claim on. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- The run ended in the Pallas reduction: one transcript, whose only proof of work passed, and
no claim. -/
theorem capture_stages :
    capture.rejectedIn = some .pallasReduction
      ∧ capture.transcripts.map (·.domain) = [Context.circuitProof.string]
      ∧ capture.transcripts.map (·.works) = [1]
      ∧ capture.transcripts.map (·.rejectsWork) = [false]
      ∧ capture.claims.pallas.isNone = true := by
  decide +kernel

/-- The reduction absorbed nothing of its own before it stopped: the last message that the circuit
transcript absorbed is the reduction's tag. -/
theorem capture_lastAbsorbed :
    (capture.transcript? .circuitProof).bind (·.absorbedLast?) =
      some "masked Pallas circuit reduction v2".toUTF8.toList := by
  native_decide

/-- **The refused value.** The first field element of the Pallas reduction is not canonical: its 32
bytes spell an integer that is not below the modulus of the Pallas base field. -/
theorem capture_refused :
    capture.firstPallasElement?.any (CompElliptic.Fields.Pasta.PALLAS_BASE_CARD ≤ ·) = true := by
  native_decide

end PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding

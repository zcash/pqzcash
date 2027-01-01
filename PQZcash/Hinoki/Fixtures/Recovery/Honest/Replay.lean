module

public import PQZcash.Hinoki.Capture.Blake3
public import PQZcash.Hinoki.Capture.Proof
public import PQZcash.Hinoki.Capture.Replay
public import PQZcash.Hinoki.Capture.Verifier
public import PQZcash.Hinoki.Fixtures.Recovery.Honest.Fixture
public import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
public import CompElliptic.Fields.Pasta
meta import PQZcash.Hinoki.Capture.Blake3
meta import PQZcash.Hinoki.Capture.Verifier
meta import PQZcash.Hinoki.Fixtures.Recovery.Honest.Fixture
meta import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
import all Init.Data.String.Defs
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The model against an accepted Recovery proof

`Fixture.lean` is the Rust verifier's run on the Recovery proof that orchard stores as a test
case, which the verifier accepts. The run has five transcripts, two Merkle checks, the stream of
the binding weights, and the claims of every stage down to the packed claim that BEEP opens.

The theorems here run the checks of `PQZcash/Hinoki/Capture/Replay.lean` on it, and those of
`PQZcash/Hinoki/Capture/Blake3.lean`, which compute BLAKE3. The facts about the stages of the run
and about its key digest are proved by `decide`, in the kernel. The others decode the whole capture
and are proved by `native_decide`, which `TrustBoundary.lean` in this directory accounts for.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.Honest

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The run is of the pinned Recovery key. -/
theorem capture_key : capture.key.keyDigest = pinnedKeyDigest := rfl

/-- **The model replays the run.** Every transcript of the model hashes the bytes that the Rust
hashed, every proof of work and Merkle check hashes the same inputs and is decided the same way,
and the binding weights are read the same way. -/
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

/-- **The run is bound to its statement.** The circuit transcript starts with the circuit's
digest, the public inputs and the proof's commitment, and absorbs nothing else before its first
challenge. Each transcript of the opening starts with the context that the one before it sampled
last, and the two reductions with the key's grid and parameters. The mixer and the binding weights
expand the seeds that the proof and the ring switch give, and the Merkle checks are against the
roots and at the positions of the levels' claims. -/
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

/-- **The stages agree with the run**: its transcripts and its claims are those of the stages
that it entered. -/
theorem capture_stagesAgree : capture.stagesAgree = true := by decide +kernel

/-- **The tables of the sum claims agree with their fingerprints, and the arithmetic claim with its
evaluation.** The column tables are held in full, and each evaluates to its fingerprint. The
evaluation of the arithmetic claim is that of its three terms. -/
theorem capture_tablesAgree : capture.tablesAgree = true := by native_decide

/-- **The batched claim is the arithmetic claim plus the binary one**, scaled by the challenge that
the ring switch sampled after it absorbed their two targets: in the target, the evaluation and the
mask weights. The binary claim has no table, so the batched claim has the terms of the arithmetic
one. -/
theorem capture_batchAgrees : capture.batchAgrees = true := by native_decide

/-- The run got to the end: every stage, the five transcripts in the verifier's order, and two
Merkle checks that both accepted. -/
theorem capture_stages :
    capture.stages = Stage.all
      ∧ capture.transcripts.map (·.domain) =
        [Context.circuitProof, .fp64Reduction, .ringSwitch, .opening, .witnessBinding].map
          Context.string
      ∧ capture.openings.map (·.accepted) = [true, true] := by
  decide +kernel

/-- The first field element of the Pallas reduction is canonical: its 32 bytes spell an integer
below the modulus of the Pallas base field. `RejectedEncoding` is the run with that element
changed. -/
theorem capture_canonical :
    capture.firstPallasElement?.any (· < CompElliptic.Fields.Pasta.PALLAS_BASE_CARD) = true := by
  native_decide

/-- The first column that the bit sumcheck announces is below `2 ^ 63`. `RejectedRange` is the
run with that column changed. -/
theorem capture_inRange : capture.firstColumn?.any (· < 2 ^ 63) = true := by native_decide

/-- The ring switch absorbs one run of 128 values of 16 bytes, its trace packing, and each of
them has trace zero. `RejectedTrace` is the run with the first of them changed. -/
theorem capture_traceZero :
    ((capture.transcript? .ringSwitch).bind (·.run? 16 128)).map (fun values =>
      values.all (traceOf? · == some 0)) = some true := by
  native_decide

/-- BEEP opens a claim with a weight for each of the `2 ^ 15` words of the committed message. -/
theorem capture_openedWeights : capture.openedWeights.length = 2 ^ 15 := by native_decide

end PQZcash.Hinoki.Fixtures.Recovery.Honest

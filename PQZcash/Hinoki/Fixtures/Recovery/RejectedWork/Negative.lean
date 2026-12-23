import PQZcash.Hinoki.Capture.Blake3
import PQZcash.Hinoki.Capture.Proof
import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.Fixture

/-!
# The checks refuse changes to a transcript

`Capture.replays`, `Capture.bindsStatement` and the checks against BLAKE3 hold of the capture in
`Fixture.lean`. These theorems change that capture in one place and show that the check then
fails, so the checks do not hold of every capture. The capture is small, which keeps each of these
cheap.

The oracle of `replays` answers from the capture, so `replays` does not refuse a changed absorbed
byte with the lengths unchanged (`changed_message_replays`). What it refuses is a change to the
framing, to the calls, or to what a proof of work hashes and decides. `bindsStatement` refuses a
change to the bytes that the statement gives.

The replay against BLAKE3 itself does refuse the changed byte, and it refuses another context
string for the transcript. `hashesAreBlake3` refuses a changed hash.

Every captured proof decodes, since the exporter decodes a proof before it runs the verifier. So
the last tests here are on `Proof.decode?` itself. They change the proof, or the lengths that the
key fixes, and show what decoding refuses: bytes left over, a part that is short, a stream of
another length than the key's, and a coefficient that is not canonical.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedWork

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- With the tag of the first frame changed, the model's bytes are not the stream. -/
theorem changed_frame_not_replays :
    (capture.mapFirstTranscript fun t => { t with stream := flipDigit t.stream 1 }).replays =
      false := by
  native_decide

/-- With a call left out, the model does not account for the stream. -/
theorem missing_call_not_replays :
    (capture.mapFirstTranscript fun t => { t with events := t.events.drop 1 }).replays =
      false := by
  native_decide

/-- With another nonce in the call, the model hashes another input than the Rust did. -/
theorem changed_nonce_not_replays :
    (capture.mapFirstTranscript fun t => t.mapCircuitWork fun nonce input hash accepted =>
      .circuitWork (nonce + 1) input hash accepted).replays = false := by
  native_decide

/-- With another recorded input, the model's input is not the recorded one. -/
theorem changed_input_not_replays :
    (capture.mapFirstTranscript fun t => t.mapCircuitWork fun nonce input hash accepted =>
      .circuitWork nonce (flipDigit input 0) hash accepted).replays = false := by
  native_decide

/-- The model rejects this proof of work, so the run does not replay as an accepted one. -/
theorem changed_decision_not_replays :
    (capture.mapFirstTranscript fun t => t.mapCircuitWork fun nonce input hash _ =>
      .circuitWork nonce input hash true).replays = false := by
  native_decide

/-- With one digit of a public input changed, the circuit transcript does not start with the
statement. -/
theorem changed_public_input_not_bound :
    ({ capture with
        publicInputs := capture.publicInputs.modifyHead (flipDigit · 0) }).bindsCircuit =
      false := by
  native_decide

/-- With another circuit digest in the key, the circuit transcript does not start with the
statement. -/
theorem changed_digest_not_bound :
    ({ capture with key := { capture.key with
        circuitDigest := flipDigit capture.key.circuitDigest 0 } }).bindsCircuit = false := by
  native_decide

/-- With another nonce in the proof, the proof of work is not on the proof's nonce. Byte 96 of
the proof is the first byte of the nonce. -/
theorem changed_proof_nonce_not_bound :
    ({ capture with proof := flipDigit capture.proof (2 * 96 + 1) }).bindsCircuit = false := by
  native_decide

/-- The capture with an empty message absorbed after the header: the 9 bytes of its frame go into
the stream after the 754 bytes of the header, and its call before the proof of work. -/
def addedMessage : Capture :=
  capture.mapFirstTranscript fun t =>
    let digits := t.stream.toList
    { t with
      stream := String.ofList
        (digits.take (2 * 754) ++ List.replicate 18 '0' ++ digits.drop (2 * 754))
      events :=
        t.events.takeWhile (·.isAbsorb) ++ [.absorb 0] ++ t.events.dropWhile (·.isAbsorb) }

/-- The header is all that the circuit transcript absorbs before its proof of work. With one more
message absorbed there, the transcript is not bound to the statement. -/
theorem added_message_not_bound : addedMessage.bindsCircuit = false := by native_decide

/-- The transcript with one more message still starts with the header, so `added_message_not_bound`
fails for the count of the absorbed messages and not for their bytes. -/
theorem added_message_starts_with_header :
    (addedMessage.transcript? .circuitProof).map
      (·.startsWith addedMessage.circuitHeader) = some true := by
  native_decide

/-- The capture with one byte of an absorbed message changed and every length unchanged. Digit 19
of the stream is in the first byte of the first message, after the 9 bytes of its frame. -/
def changedMessage : Capture :=
  capture.mapFirstTranscript fun t => { t with stream := flipDigit t.stream 19 }

/-- The capture with a changed message replays against its own answers: `replays` reads every
hash from the capture, and the changed capture is consistent with itself. -/
theorem changed_message_replays : changedMessage.replays = true := by native_decide

/-- With BLAKE3 computed, the changed message is refused: the model samples another seed than the
one that the proof of work hashed. -/
theorem changed_message_not_replaysBlake3 :
    changedMessage.replaysWith blake3Tables = false := by
  native_decide

/-- Under another context string for the circuit transcript, the model does not replay the run:
it samples another seed than the one that the proof of work hashed. So the replay depends on the
string. -/
theorem renamed_context_not_replaysBlake3 :
    capture.replaysWith (tablesWithContext .circuitProof "Halo2 BitZ circuit proof v2") =
      false := by
  native_decide

/-- With one digit of the hash that the proof of work records changed, the hash is not BLAKE3's
of the recorded input. -/
theorem changed_hash_not_blake3 :
    (capture.mapFirstTranscript fun t => t.mapCircuitWork fun nonce input hash accepted =>
      .circuitWork nonce input (flipDigit hash 0) accepted).hashesAreBlake3 = false := by
  native_decide

/-- The proof of this capture, as bytes. `capture_proofDecodes` says that it decodes at `shape`. -/
def proofBytes : List UInt8 := unhex capture.proof

/-- The shape of a proof for the Recovery key. -/
def shape : ProofShape := capture.proofShape pallasLength reductionLength

/-- With a byte after it, the proof is refused: bytes are left over. -/
theorem trailing_byte_not_decodes :
    (Proof.decode? shape (proofBytes ++ [0])).isSome = false := by
  native_decide

/-- With its last byte left out, the proof is refused: its last stream is short. -/
theorem short_proof_not_decodes : (Proof.decode? shape proofBytes.dropLast).isSome = false := by
  native_decide

/-- For a key with another length of the Pallas stream, the proof is refused. -/
theorem other_pallas_length_not_decodes :
    (Proof.decode? { shape with pallas := shape.pallas + 1 } proofBytes).isSome = false := by
  native_decide

/-- For a key with another length of the BitZ reduction stream, the proof is refused. -/
theorem other_reduction_length_not_decodes :
    (Proof.decode? { shape with reduction := shape.reduction + 1 } proofBytes).isSome = false := by
  native_decide

/-- The proof with the first coordinate of the bit sumcheck's first coefficient set to `value`.
The coordinate is the 8 bytes from byte 4572 of the proof: after the 104 bytes of the root, the
mixer seed, the binding values and the nonce, the 4 and the 4264 bytes of the Pallas stream, and
the 200 bytes of the columns. -/
def withCoordinate (value : ℕ) : List UInt8 :=
  proofBytes.take 4572 ++ CompPoly.Bytes.toListLE 8 value ++ proofBytes.drop 4580

/-- With a coordinate equal to the modulus of the fp64 field, the proof is refused: the
coefficient is not canonical. -/
theorem noncanonical_coordinate_not_decodes :
    (Proof.decode? shape (withCoordinate Fields.Fp64.modulus)).isSome = false := by
  native_decide

/-- With that coordinate one less, the largest value below the modulus, the proof decodes: only
its being canonical was refused. -/
theorem largest_coordinate_decodes :
    (Proof.decode? shape (withCoordinate (Fields.Fp64.modulus - 1))).isSome = true := by
  native_decide

/-- A run that its circuit's proof of work rejected did not stop in the Pallas reduction. -/
theorem changed_stage_not_agrees :
    ({ capture with stages := [.publicInputs, .circuitWork, .pallasReduction] }).stagesAgree =
      false := by
  decide +kernel

/-- The stages run in the verifier's order. -/
theorem reordered_stages_not_agree :
    ({ capture with stages := [.circuitWork, .publicInputs] }).stagesAgree = false := by
  decide +kernel

end PQZcash.Hinoki.Fixtures.Recovery.RejectedWork

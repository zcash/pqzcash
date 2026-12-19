import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.Fixture

/-!
# The checks refuse changes to a transcript

`Capture.replays` and `Capture.bindsStatement` hold of the capture in `Fixture.lean`. These
theorems change that capture in one place and show that the check then fails, so the checks do
not hold of every capture. The capture is small, which keeps each of these cheap.

The oracle of a replay answers from the capture, so a changed absorbed byte with the lengths
unchanged is not refused by `replays`: nothing here computes BLAKE3. What `replays` refuses is a
change to the framing, to the calls, or to what a proof of work hashes and decides.
`bindsStatement` refuses a change to the bytes that the statement gives.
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

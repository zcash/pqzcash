import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
import CompElliptic.Fields.Pasta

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

/-- **The run is bound to its statement.** The circuit transcript starts with the header that the
key, the public inputs and the proof give, and its proof of work is on the proof's nonce. -/
theorem capture_bindsStatement : capture.bindsStatement = true := by native_decide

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

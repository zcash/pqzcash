import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.Fixture

/-!
# The checks refuse changes to a run that stopped in the ring switch

`Capture.bindsStatement` and `Capture.stagesAgree` hold of the capture in `Fixture.lean`. These
theorems change that capture in one place and show that the check then fails. The changes are to
what a run has between the circuit transcript and the opening: the headers of the two reductions
and what they absorb next, the claims that the stages hand on, and the list of the transcripts.
`RejectedWork/Negative.lean` changes the circuit transcript, and `Honest/Negative.lean` the
opening.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- With another number of bits in the key's grid, the reductions do not start with the grid that
the key gives. -/
theorem changed_grid_not_bound :
    ({ capture with
        key := { capture.key with logBits := capture.key.logBits + 1 } }).bindsOpening = false := by
  native_decide

/-- With a key that says its proofs of work are not compact, the reductions' header has no tag
for them, and the reductions do not start with it. -/
theorem changed_flag_not_bound :
    ({ capture with key := { capture.key with compactWork := false } }).bindsOpening = false := by
  native_decide

/-- With one character of a tag changed, the ring switch does not start with its header. Byte 199
of its stream is the first character of the first tag: it follows four messages of 32 bytes, the
grid and the parameters of the opening, each behind the 9 bytes of its frame, and the frame of the
tag. -/
theorem changed_tag_not_bound :
    ({ capture with
        transcripts := capture.transcripts.modify 2 fun t =>
          { t with stream := flipDigit t.stream (2 * 199) } }).bindsOpening = false := by
  native_decide

/-- With another first byte in the BitZ reduction's part of the proof, the BitZ reduction did not
absorb the first message of that part after its header. The part's bytes start at byte 5456 of
this proof: after the 108 bytes before the Pallas reduction's part, the 4264 bytes of that part,
the 1080 bytes of the bit sumcheck, and the 4 bytes of the part's own length. The ring switch's
transcript is left out here, so that only the BitZ reduction's is checked. -/
theorem changed_reduction_start_not_bound :
    ({ capture with
        proof := flipDigit capture.proof (2 * 5456)
        transcripts := capture.transcripts.take 2 }).bindsOpening = false := by
  native_decide

/-- With another byte further into that part of the proof, the ring switch did not absorb the
part after its header. -/
theorem changed_reduction_not_bound :
    ({ capture with proof := flipDigit capture.proof (2 * (5456 + 5000)) }).bindsOpening =
      false := by
  native_decide

/-- The capture without the claim of the BitZ reduction. -/
def missingClaim : Capture :=
  let claims : Claims := capture.claims
  { capture with claims := { claims with arithmetic := none } }

/-- A run that entered the ring switch had the claim of the BitZ reduction handed on. -/
theorem missing_claim_not_agrees : missingClaim.stagesAgree = false := by decide +kernel

/-- The capture with a packed claim, which only a run that got to the opening has. -/
def earlyClaim : Capture :=
  let claims : Claims := capture.claims
  { capture with claims := { claims with packed := some ⟨"", "", 0, ""⟩ } }

/-- A run that stopped in the ring switch left no packed claim for BEEP to open. -/
theorem early_claim_not_agrees : earlyClaim.stagesAgree = false := by decide +kernel

/-- A second transcript of a context that the run already has is not one of the verifier's. -/
theorem repeated_transcript_not_agrees :
    ({ capture with
        transcripts := capture.transcripts ++ capture.transcripts.take 1 }).stagesAgree =
      false := by
  decide +kernel

/-- The capture with half a byte more in the value of the bit sumcheck's claim. -/
def changedClaim : Capture :=
  let claims : Claims := capture.claims
  let bits : Option BitsClaim := claims.bits.map fun (bits : BitsClaim) =>
    { bits with value := bits.value ++ "0" }
  { capture with claims := { claims with bits := bits } }

/-- A claim whose string is not whole field elements is not well formed. -/
theorem changed_claim_not_wellFormed : changedClaim.WellFormed = false := by native_decide

/-- So the run with that claim does not replay: `replays` asks for a well-formed capture first. -/
theorem changed_claim_not_replays : changedClaim.replays = false :=
  replays_eq_false_of_not_wellFormed changedClaim changed_claim_not_wellFormed

end PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch

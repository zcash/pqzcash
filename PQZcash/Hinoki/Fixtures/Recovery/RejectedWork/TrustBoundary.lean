import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.Negative
import PQZcash.Meta.AxiomCheck

/-!
# Checked trust boundary of the Recovery run with a wrong nonce

`assert_axioms` (from `PQZcash.Meta.AxiomCheck`) bounds the trusted base of every theorem about
this capture at the standard tier, walking the whole elaborated dependency graph. `+native` names
exactly the declarations that may spend compiler trust: each is a `native_decide` over the
capture, which evaluates the checks of `PQZcash/Hinoki/Capture/Replay.lean` and of
`PQZcash/Hinoki/Capture/Blake3.lean` in compiled code.

The facts about the stages of the run and about its key digest have no such entry: `decide`
proves them, and the kernel alone evaluates them. The other checks decode the capture's
hexadecimal and replay its transcripts over megabytes of it, each as one `native_decide` of one
fact. `PQZcash/Hinoki/Fixtures/README.md` says why.
-/

-- The mode that the generated fixture proves of itself.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_rejected

-- The checks of the model against the capture.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_key
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_keyDigest
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_proofDecodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_proofDecodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_replaysBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_replaysBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_hashesAreBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_hashesAreBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_bindsStatement +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_bindsStatement)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_stages
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.capture_stagesAgree

-- The checks refuse a changed capture (`Negative.lean`), so they do not hold of every capture.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_frame_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_frame_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.missing_call_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.missing_call_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_nonce_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_nonce_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_input_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_input_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_decision_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_decision_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_public_input_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_public_input_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_digest_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_digest_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_proof_nonce_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_proof_nonce_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.added_message_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.added_message_not_bound)
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.added_message_starts_with_header +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.added_message_starts_with_header)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_message_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_message_replays)
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_message_not_replaysBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_message_not_replaysBlake3)
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.renamed_context_not_replaysBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.renamed_context_not_replaysBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_hash_not_blake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_hash_not_blake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.trailing_byte_not_decodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.trailing_byte_not_decodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.short_proof_not_decodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.short_proof_not_decodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.other_pallas_length_not_decodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.other_pallas_length_not_decodes)
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.other_reduction_length_not_decodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.other_reduction_length_not_decodes)
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.noncanonical_coordinate_not_decodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.noncanonical_coordinate_not_decodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.largest_coordinate_decodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.largest_coordinate_decodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.changed_stage_not_agrees
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.reordered_stages_not_agree

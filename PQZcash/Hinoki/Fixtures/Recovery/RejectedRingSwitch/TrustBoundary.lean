import PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.Replay
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.Negative
import PQZcash.Meta.AxiomCheck

/-!
# Checked trust boundary of the Recovery run with a wrong ring-switch message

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
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_rejected

-- The checks of the model against the capture.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_key
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_keyDigest
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_proofDecodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_proofDecodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_startReady
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_instance
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_start +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_replaysBlake3,
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_bindsStatement,
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_proofDecodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_replaysBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_replaysBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_hashesAreBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_hashesAreBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_bindsStatement +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_bindsStatement)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_stagesAgree
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_tablesAgree +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_tablesAgree)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.capture_stages

-- The checks refuse a changed capture (`Negative.lean`), so they do not hold of every capture.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_grid_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_grid_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_flag_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_flag_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_tag_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_tag_not_bound)
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_reduction_start_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_reduction_start_not_bound)
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_reduction_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_reduction_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.missing_claim_not_agrees
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.early_claim_not_agrees
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.repeated_transcript_not_agrees
assert_axioms
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_claim_not_wellFormed +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_claim_not_wellFormed)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_claim_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.changed_claim_not_wellFormed)

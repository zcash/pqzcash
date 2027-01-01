module

public import PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.Replay
public import PQZcash.Meta.AxiomCheck
import all PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.Replay

@[expose] public section

/-!
# Checked trust boundary of the Recovery run with a column that is out of range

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
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_rejected

-- The checks of the model against the capture.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_key
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_keyDigest
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_proofDecodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_proofDecodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_startReady
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_instance
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_start +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_replaysBlake3,
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_bindsStatement,
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_proofDecodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_replaysBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_replaysBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_hashesAreBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_hashesAreBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_bindsStatement +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_bindsStatement)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_stagesAgree
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_stages
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_refused +native(
  PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.capture_refused)

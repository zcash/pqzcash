module

public import PQZcash.Hinoki.Fixtures.Recovery.Honest.Replay
public import PQZcash.Hinoki.Fixtures.Recovery.Honest.Negative
public import PQZcash.Meta.AxiomCheck
import all PQZcash.Hinoki.Fixtures.Recovery.Honest.Replay

@[expose] public section

/-!
# Checked trust boundary of the accepted Recovery run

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
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_accepted

-- The checks of the model against the capture.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_key
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_keyDigest
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_proofDecodes +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_proofDecodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_startReady
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_instance
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_start +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_replaysBlake3,
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_bindsStatement,
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_proofDecodes)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_replaysBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_replaysBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_hashesAreBlake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_hashesAreBlake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_bindsStatement +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_bindsStatement)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_stages
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_stagesAgree
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_tablesAgree +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_tablesAgree)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_batchAgrees +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_batchAgrees)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_canonical +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_canonical)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_inRange +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_inRange)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_traceZero +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_traceZero)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_openedWeights +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.capture_openedWeights)

-- The checks refuse a changed capture (`Negative.lean`), so they do not hold of every capture.
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_mixer_not_agrees
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_witness_binding_not_agrees
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_levels_not_agree

import PQZcash.Hinoki.Fixtures.Recovery.Honest.Replay
import PQZcash.Hinoki.Fixtures.Recovery.Honest.Negative
import PQZcash.Meta.AxiomCheck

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
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_sibling_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_sibling_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_row_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_row_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_decision_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_decision_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.renamed_node_context_not_replays +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.renamed_node_context_not_replays)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_leaf_not_blake3 +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_leaf_not_blake3)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_context_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_context_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_root_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_root_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_root_not_bound_opening +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_root_not_bound_opening)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_column_not_agrees +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_column_not_agrees)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_mixer_seed_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_mixer_seed_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_binding_seed_not_bound +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_binding_seed_not_bound)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.short_proof_has_no_element +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.short_proof_has_no_element)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.short_proof_has_no_column +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.short_proof_has_no_column)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.short_proof_has_no_reduction +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.short_proof_has_no_reduction)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_mixer_not_agrees
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_witness_binding_not_agrees
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_levels_not_agree
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_evaluation_not_agrees +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_evaluation_not_agrees)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_row_fingerprint_not_agrees +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_row_fingerprint_not_agrees)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.short_point_not_agrees +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.short_point_not_agrees)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_binary_evaluation_not_batched +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_binary_evaluation_not_batched)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_batched_target_not_batched +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_batched_target_not_batched)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_mask_weight_not_batched +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_mask_weight_not_batched)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.added_term_not_batched +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.added_term_not_batched)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_arithmetic_target_not_batched +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.changed_arithmetic_target_not_batched)
assert_axioms PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_binary_not_batched +native(
  PQZcash.Hinoki.Fixtures.Recovery.Honest.missing_binary_not_batched)

# Checking a Hinoki success capture

[CaptureRefinement and its proof](Release.lean) cover the serial JS2 Recovery and
key switch authorization provers. The [composition proof](Internal/Bundle.lean)
also proves acceptance in the reverse direction for canonical records satisfying
these same equations.

For JS2, [preprocessing](../Spec/Keygen/Measure.lean) reads the supplied relation,
checks its expansion and dimensions, and derives the pinned key with 30,887 active
words. The [assignment](../Spec/Prover/WitnessProgram.lean) starts at selected advice,
binary inputs, the public instance and the supplied slot program. Lean checks
[every constraint](../Spec/Prover/Execution.lean) and uses the same packed grid
for [the successful run](../Spec/Prover/HonestRun.lean). It reconstructs the
commitments, reduction tables, work, transcript and [published bytes](../Spec/Prover/Public.lean).
For KS authorization the checker derives 3,665 active words and 53 occupied
blocks from the supplied key inputs.

The theorem starts at decoded records. File I/O, recorder fidelity, native Lean
execution and the reported production verifier outcome remain trusted. Lean
implements the underlying hashes and arithmetic. Acceptance gives no compiler
equivalence, failure or distributional guarantee. See [coverage and limits](STATUS.md) for the
measured key geometry and the checks performed at each stage. For the separate
zero-knowledge results, start with the [model guide](../ZK/PLAN.md).

## Following the seven steps in Lean

The step numbers follow “The protocol” in the
[Hinoki writeup](https://github.com/zakura-core/common/blob/a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6/crates/hinoki/docs/writeup.pdf). Start with the [witness grid](../Spec/Prover/WitnessProgram.lean).
The equations read slots and bits from it, while the commitment sees packed words.
The reductions explain how to check both kinds of equations with one opening.

**Step 1** [packs the witness](../Spec/Prover/WitnessPacking.lean) and
[commits to the masked message](../Spec/Prover/BeepCommitment.lean).
Both pinned circuits use
[fixed placement](../Spec/Keygen/FixedMask.lean) with an eight-lane second fold,
as implemented in [Rust](https://github.com/zakura-core/common/blob/2e9acf38ad5385820af123b284ded865e596f3e2/crates/hinoki/src/pcs/beep/fixed_mask.rs).

**Steps 2–4** start with the [Pallas sumcheck](../Spec/Prover/PallasSumcheck.lean).
Its output is linear in slots. The [limb bridge](../Spec/Prover/LimbBridge.lean)
rewrites it in terms of the bits in those slots. [BitZ](../Spec/Prover/BitZ.lean)
expresses the integer folds as products so [GKR](../Spec/Prover/ProductGKR.lean)
can reduce them over the same binary field used by the commitment. Both GKR
profiles and the JS2 Pallas reduction batch their multiplication triples with
BBCGI19. Lean reconstructs the product pads, the two evaluations at the
sampled point, and their contributions to the opening claim. The single-product
KS Pallas reduction and both binary gate reductions use a sacrifice triple.

**Step 5** reduces the [binary gates](../Spec/Prover/BinarySumcheck.lean) and
[projects their operands](../Spec/Prover/BinaryProjection.lean) onto the grid.
After adding the bit equalities, [both claims](../Spec/Prover/ClaimBatch.lean)
now have one coefficient per bit and can be combined.

**Steps 6–7** close the gap between bits and words. The
[ring switch](../Spec/Prover/RingSwitch.lean) uses field traces to turn the bit
claim into a [packed inner product](../Spec/Prover/PackedWeights.lean).
[BEEP](../Spec/Prover/BeepFolds.lean) folds that claim against the message
committed in Step 1. [Transcript replay](../Spec/Prover/TranscriptReplay.lean)
reconstructs the challenges across all seven steps. The v3 key digest binds the bridge,
the upper-limb Pallas challenge format and the [DKT26 policy](../Spec/Keygen/BeepPolicy.lean).
The ring switch starts from the digest of the completed BitZ reduction.
The first-level Merkle siblings appear only in the proof bytes. Lean derives
their count from the sampled positions and checks the path against the first root.
After the last query, the recorder supplies full rows, siblings and salts for
Merkle verification. Those three records are outside the transcript. The wire
omits one recoverable lane from each terminal row.

The schema 2 recorder exports only distinct advice reads from the witness program,
in physical cell order, even with debug copy checks enabled. The checker replays
the nested BEEP binding independently and requires an empty tag 4 to resume the
opening. This marker is outside the hash and the serialized proof.

For JS2 the [block checker](../Spec/Keygen/BinaryBlocks.lean) expands each committed
shape at its recorded placement and matches the gate and derived-cell lists
byte for byte. For KS the [binary reader](../Spec/Keygen/BinaryRelation.lean)
checks the lists against their own chunk digests. Both checks run at keygen.

## Reproduce

From the pqzcash root, set `COMMON` to a clean checkout of
[Common](https://github.com/zakura-core/common) at the revision printed by
`python3 scripts/check_hinoki_traces.py --print-revision`. Build the serial
Orchard example and replay one JS2 proof.

```sh
(cd "$COMMON" && cargo build --locked --release -p zakura-orchard \
  --example hinoki-trace --no-default-features --features hinoki-trace)
lake build PQZcash.Hinoki.TraceRefinement.Release hinoki-check
d=$(mktemp -d)
"$COMMON/target/release/examples/hinoki-trace" bundle --circuit js2 --case synthetic-01 --tape 1 --compare-sink --out "$d/js2"
.lake/build/bin/hinoki-check bundle --key "$d/js2" --run "$d/js2"
```

An accepted partial capture reports 34,048 occupied words and 2,082 live pads.
Keep the synthetic secrets private. For both keys, pinned variations and mutations,
run `python3 scripts/check_hinoki_traces.py "$COMMON/target/release/examples/hinoki-trace"`
with Python 3.11 or newer. Add `--fresh` to randomize the alternate case and tape.
`.lake/build/bin/hinoki-check relation --key "$d/js2"` reads the relation of a key into the
record of [Relation.lean](../Spec/Keygen/Relation.lean) and tests its bounds and dimensions
(`Spec.checkRelation`). It then lists the groups of rows of the gate of the model
([RelationGateRows](../Spec/Keygen/RelationGateRows.lean)) and rejects if their degrees,
numbers of rows and rounds are not those of the record and of the profile, or if there are
bit products and no first group of degree 2 (`bitRowsOk`). That rejection is a consistency
check of the compiled code against proved statements: once `checkRelation` accepts at the
JS2 or the KS profile it cannot fire (`gateShape_eq`, `bitRowsOk_of_groups`). It also prints
three tests of the slots of the optional section (`extraBits`, `subsetsOk`, `unitOk`) and
does not reject on them; no bound uses them. The script runs it on the key bundle of each
circuit, in its pinned
run and not again with `--fresh`, and fails if it rejects. It is a separate check by a trusted
reader: `hinoki-check bundle` does not call it, so acceptance of a bundle by the checker does
not depend on it, and no theorem ties its result to `Preprocesses` or to the key digest.
`.lake/build/bin/hinoki-check holds --key "$d/js2" --run "$d/js2"` evaluates that record on
the grid and the instance of a run ([RelationEval](../Spec/Keygen/RelationEval.lean)), next to
the satisfaction check of the specification on the same run, and accepts when both accept.
The evaluator is proved to decide `RelationModel.Holds`, which leaves out the bit products
and the selection of JS2. For JS2 the equations are evaluated with those terms by
`Relation.evalFieldExtra`, which is proved to decide `RelationModel.PallasHoldsExtra` and to
accept what the field check of the specification accepts; the gate `gateExtra` of the model
has the rows of those terms and its gate sum follows from `PallasHoldsExtra`
([RelationGateExtra](../ZK/RelationGateExtra.lean)); the JS2 bounds of
[ComposedSatisfiesJs2](Internal/ComposedSatisfiesJs2.lean) are stated with that gate.
The script calls the mode on the pinned run of each
circuit, and not again with `--fresh`.
`.lake/build/bin/hinoki-check tables --key "$d/js2" --run "$d/js2"` compares, on the grid and
the instance of a run, every entry of the tables of the field sumcheck that the prover of the
specification builds (`PallasRun.readGates`, `PallasRun.readExtra`) with the factors of the
rows of the gate of the model ([RelationGateEval](../Spec/Keygen/RelationGateEval.lean)),
at two choices of weights that the checker fixes, and accepts when the field check of the
specification accepts the run and nothing differs. The factors it computes are proved to be
the entries of `Gate.table` of the gate
([RelationGateTables](../ZK/RelationGateTables.lean)); the loop is not verified. It
evaluates the conclusion of the proposition `ExtraTablesFromSpec` on one run and is not
a proof of it (the proposition is proved for a record with no bit product and no selection,
[RelationTablesPlain](../ZK/RelationTablesPlain.lean), and open for the others). The
weights are not those of the transcript of the run. The script does not call this mode.
`.lake/build/bin/hinoki-check tie --key "$d/js2"` evaluates on one key bundle, separately,
the digest part of the key check, the header test `Admissible`, `measure` against the
expected dimensions and `checkRelation`. It returns 1 when the header test and the
dimensions hold and `checkRelation` rejects. That would be a counterexample to a statement
stronger than the open proposition `Spec.RelationOfKey`
([RelationKey](../Spec/Keygen/RelationKey.lean)), which says that sections passing the key
check are read into a record: the mode does not ask for the pinned digest, which an altered
bundle does not have. It is a test of that stronger statement on one bundle, pinned or
altered, and proves nothing. The script does not call it.
The modes `relation`, `holds` and `tables` first check that the
bundle is the pinned key (`checkKey`), and `holds` and `tables` that the run names its
digest; `--unpinned` skips both, for runs on altered sections, and then the last line of the output
says that the result is not about the pinned key. That a run accepted by the specification
is accepted by the evaluator is proved ([RelationSatisfies](../ZK/RelationSatisfies.lean),
[RelationSatisfiesExtra](../ZK/RelationSatisfiesExtra.lean)): for the equations of every
record, with its bit products and selections if it has them, and for the gates and the
bindings of every record. The theorem is about the record that `Spec.parse` returns for any
sections; the run is what evaluates it on the sections of a key.
`.lake/build/bin/hinoki-check layout --key "$d/ks" --run "$d/ks" --shape FILE` aligns the
events of a run with a transcript shape of the zero-knowledge model, written by
`lake env lean --run scripts/hinoki_layout_shape.lean ks first-upper`, and prints where the
kinds and lengths agree and differ ([Check/Layout](Check/Layout.lean)). It compares
bytes only for the first root and for the context that a chain absorbs. The script writes
nine shapes. `pinned` is the layout of the pinned key endpoints of the model and `first-upper`
is the layout of the endpoint of its circuit in the order of the Rust (`ksFirstUpper_layout`,
`js2FirstUpper_layout`); `first` and `upper` are layouts that no endpoint at a profile names.
`rust-opening` is `first-upper` with the first opening as the Rust framed it before #1511, one
string for the rows and one for the siblings. `rust` has in addition every header string and
every string before a step by its length, read from captures of the Rust before #1474 and
#1511, and no place; `rust-context` is `rust` with the context sample of the ring switch.
`first-upper-point` is `first-upper` at the profile with the layers of the product trees
checked at one point (#1474; at JS2 a hybrid, whose Pallas products keep their product
sumcheck), and `first-upper-point-rows` is that with the first opening as one string of rows,
as the Rust frames it at `2e9acf38a` (#1511). The mode is a report: it
exits with `0` on any difference of kinds and lengths, and with `1` if it cannot read a file,
if the shape is for another circuit, if the run does not have the eleven transcripts of a
shape of five chains, or if a domain label of one of them is not the label of the model. No
other mode calls it, and the script does not run it. The
[note on the layout replay](../ZK/notes/layout-replay.md) has the results.
To inspect the general theorem independently of any
generator, use this Lean buffer.

```lean
import PQZcash.Hinoki.TraceRefinement.Release
#print PQZcash.Hinoki.TraceRefinement.CaptureRefinement
#print axioms PQZcash.Hinoki.TraceRefinement.capture_refines
```

## Detecting upstream changes

The [trace workflow](../../../.github/workflows/hinoki-traces.yml) tests the exact
recorder pin on ready PRs touching the checker, weekly and on manual dispatch.
The weekly and manual runs also compare `common/main` with that pin across
Hinoki, Orchard (including the recorder) and the workspace Cargo files.
A change in those paths triggers a fresh bundle for each circuit at the
observed main revision. The job flags the diff even if both samples pass.
After reviewing the changes, update `COMMON_REV` in the
[replay driver](../../../scripts/check_hinoki_traces.py) and the
[coverage notes](STATUS.md). Changes outside the watched paths and behavior
on other inputs still need separate review.

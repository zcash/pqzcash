# Reading the Hinoki ZK notes

Start with the [model and theorem guide](../PLAN.md) for [#100](https://github.com/zcash/pqzcash/pull/100).
The [prover handoff](../PROVER-REFINEMENT.md) explains what the
[trace checker in #140](https://github.com/zcash/pqzcash/pull/140) establishes.
The [premise ledger](../../TraceRefinement/STATUS.md) tracks what remains
before the model results could apply to the Rust prover.
To ask whether a result survives a change of parameters, start with
[What if a parameter changes?](what-if.md)

## Which layout does a note describe?

The [fixed-placement note](fixed-placement.md) describes the seven profile
theorems. KS and the [recorder](https://github.com/zakura-core/common/pull/1483)
now use the same 53 blocks. References to a proposed 59-block floor in
earlier studies concern the old five-point schedule. All seven profiles now use
the DKT26 sampling schedule: JS2 and KS as their trace captures record it, and
OrchardRecovery, SaplingRecovery, JS5, the Orchard key switch and the key switch
validity as key probes at common `a71b2fe4` measured it (section 3 of the
fixed-placement note).

Three production keys have 16 lanes at level 1. The key switch validity key is the
seventh profile, the only one with 16 lanes. The two Bonsai payment keys are not
among the profiles. [The note on 16 lanes](sixteen-lanes.md) says which conditions
and bounds the library has for the three keys, what the key switch validity has
beyond them, and what is missing at the payments.
The two payments also run a masked sumcheck for their temporary products before the
opening. [The note on temporary products](temporary-products.md) describes that layer,
says why it adds steps and data words and no new kind of disclosure, and lists what
the library proves about it and what it assumes.

The [3,072-pad study](s-3072.md) and the [zero-suffix design](s-trailing-zero.md)
explain the earlier choices that led to this layout. The [profile measurements](key-profiles-3072.md)
give the source revisions and distinguish measured values from calculations.
For the two pinned capture recipes, use the [checked geometry](../../TraceRefinement/STATUS.md#identities-and-geometry).

Two studies measure the Rust prover at common `a71b2fe4` on local research branches that are
not published. The [exact-coverage study](exact-coverage.md) asks how often the pads fail to
cover the data at JS2 and KS; its KS case was later proved in Lean. The
[second-tree salt study](second-tree-salt.md) asks what hides a closed leaf of the second
Merkle tree if its salts are removed; its KS case was later proved in Lean in the interactive
model only (its §8.1), the hashed protocol without those salts is open, and nothing else in it
is machine-checked. Each says which of its
statements are measured, argued on paper or conjectured.

The [relation note](relation-ast.md) describes the compiled relation of a key as a Lean
record, which hypotheses of the circuit records are proved from it for JS2 and KS, and the
statements that are still to be proved before a circuit record holds for a key.

The [note on the message before the search](message-before-search.md) describes the two
parameters of the proofs of work, the framer and the due rounds, says which statements hold in
the order of the Rust and which endpoints are still stated in the model's order, and lists
the other differences that keep `Matches` false.

The [note on the round challenge of the Pallas gate](gate-round-challenge.md) describes the
coin code of the gate rounds and the two decoders that read it, from 64 bytes in the pinned
endpoints and from 16 bytes as the Rust does, says which endpoints are stated with the Rust's
reading, and where the number of values of the challenge enters a bound.

The [note on the layout replay](layout-replay.md) measures the differences between the
transcript of the model and that of the Rust: the layout that the endpoints name is evaluated
to a list of kinds and lengths and aligned with the events of captured proofs of KS and JS2.
It says which of the listed differences the captures show, which one was not on the list and
is now removed, and what a comparison of lengths cannot see. The first root and the context
are the only strings matched by their bytes. Of the four layouts that are evaluated two are
layouts of an endpoint at a key: the pinned one, and for the key switch the one in the order
of the Rust with the short round challenge. The others are named by no endpoint at a profile
yet.

## How to read the earlier work

The [simulator tutorial](../simulator.typ) motivates the two calls to the opening
on an earlier geometry. The [assembly note](assembly.md) connects the stages,
and the [first-tree note](drop-salts-lean.md) explains the move to unsalted
leaves at level zero. The [review of the game definitions](review15.md) records
the assumptions a reviewer should check when moving to a new implementation.

These are historical design and review records. Branch names, source lines,
measurements and open questions refer to the snapshots each note identifies.
In particular, `fv-zk` was the local development branch. The current PR branch
is `fv-hinoki-zk`, based on `hinoki-refinement`. Earlier numerical examples and
experiments are evidence for their own configurations only. The Lean statements
and the linked ledger define the current scope.

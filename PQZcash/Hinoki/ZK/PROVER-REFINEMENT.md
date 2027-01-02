# Hinoki prover refinement handoff

The trace checker covers successful serial runs of the stock Ironwood 2×2 JoinSplit
Recovery prover (`js2`) and key switch authorization prover (`ks-auth`). The
checker and specifications live on `hinoki-refinement` in [pqzcash #140](https://github.com/zcash/pqzcash/pull/140).
[PR #100](https://github.com/zcash/pqzcash/pull/100) adds the [ZK model](PLAN.md) and
its connections to the checker on `fv-hinoki-zk`, based on `hinoki-refinement`.

## What acceptance establishes

For any decoded key and run accepted by `checkCapture`, Lean derives the pinned
key from the supplied compiled sections and expansion and checks the structural
comparison with the assembly record. The supplied slot program, selected advice,
binary inputs and public instance determine a checked witness grid. That same
grid satisfies the checked constraints and supplies the honest prover equations.
The checker reconstructs the commitments, reductions, work and transcript and
checks that the published bytes encode the normalized observation. The public
statement lists each premise and conclusion. [Release theorem](../TraceRefinement/Release.lean)

File loading, native evaluation, recorder fidelity and the reported production
verifier outcome remain trusted. The reader’s guide gives the checker commands
for a concrete capture and the Lean commands for inspecting the general theorem.
[Reproduction and theorem inspection](../TraceRefinement/README.md#reproduce)

## Pinned implementation and model geometry

The recorder is pinned to common `2e9acf38ad5385820af123b284ded865e596f3e2`, which includes
the recorder of [common #1483](https://github.com/zakura-core/common/pull/1483) and
[common #1431](https://github.com/zakura-core/common/pull/1431). The pin is the constant
`COMMON_REV` of `scripts/check_hinoki_traces.py`.
Both profiles use fixed placement. A change to the pin requires checking the
transcript labels, wire format, key identity and measured geometry again.

| Profile | Active words | Occupied blocks of 128 words | Queries by level |
| --- | ---: | ---: | ---: |
| JS2 at the recorder pin | 30,887 | 266 | 32 / 25 |
| Key switch at the recorder pin | 3,665 | 53 | 54 / 32 |

The model profiles without the flag `Profile.pointwise` commit 30,918 and 3,692 words at
the pinned keys' witness words (30,916 at the old JS2 key's 30,047): their mask words are
those of the product trees checked with sacrifices, and their Pallas pad words those of
the sacrifice (one product, KS) or of the product sumcheck (twelve products, JS2), both of
which [common #1474](https://github.com/zakura-core/common/pull/1474) replaced by a check
at one point. At KS the model with the layers of the product trees checked at one point
(`Profile.atPoint`, [PointKeys](PointKeys.lean)) commits 3,665 words, the key's, and
`accepted_profile` ties #140's KS key to it. At JS2 no model has the Pallas products at
one point: the hybrid with the trees at one point commits 30,887 words but 143 Pallas pad
words where the key has 144. The occupied blocks, queries and disclosures are the same at
both pins.

OrchardRecovery, SaplingRecovery, JS5, the Orchard key switch and key switch
validity have no capture. Their model profiles use the DKT26 geometry that key
probes at common `a71b2fe4` printed ([fixed placement](notes/fixed-placement.md),
section 3; [sixteen lanes](notes/sixteen-lanes.md), section 7), so no checked
trace premise covers them. The probes were not repeated at the recorder pin.

The 53-block KS policy now instantiates the
[grouped proof](KeyOpeningSwitch.lean) directly. The two pins and 1,193 later
disclosures use 1,624 live pad draws. [Accepted KS room](../TraceRefinement/Internal/ZK.lean)
identifies the recorded geometry, work widths and tree sizes. The
[degree and retry results](KeyOpeningSwitchDegree.lean) apply to the checked
model under its stated assumptions. They do not describe a retry loop in Rust.

For JS2 the checked policy now uses the same 1,009 disclosures, tree sizes and
18 work widths as the real and simulated games. The final rounds use 46 of 80
and 63 of 88 dimensions. The updated proof keeps the existing ROM bound.
[Geometry and premise ledger](../TraceRefinement/STATUS.md)

## One attempt without a production rank check

The [release comparison](Release.lean) keeps the public check in a reference
game. It charges the full probability of a checked rejection. The proof
does not ask Rust to check rank, condition on success or retry. It retains
the model's profile hypotheses. The resulting [one-attempt bounds](PLAN.md#start-with-one-publication)
are too loose for a negligible-error claim. They bound how often the model's
conservative test rejects, not a leak.

The check is a parameter, [PublicCheck](RecoveryRom.lean). [Check/Release](Check/Release.lean)
states the comparison for any check and for the exact check, which decides
coverage itself. At JS2 the proved numerals of the exact check are those of
the conservative test, and a smaller error follows only from the statement
`ExactCoverageRare`, open there with a small bound and a named hypothesis of
the theorems whose names contain `exact_coverage`. At KS it is proved for
every pattern of positions, and [KeySwitchFree](Check/KeySwitchFree.lean)
bounds one release against the exact check by 2 / 10³⁰ + 2⁻¹⁵¹, under the
same premises, including agreement. [The statements side by side](PLAN.md#the-public-check-is-a-parameter)

[MatchesPublication](../TraceRefinement/Internal/Publication.lean) states the
byte equality required for every successful model script at fixed effects.
The same file proves the one-seed game law and derives observer agreement from
that equality. [SharedOracle](SharedOracle.lean) justifies sharing an oracle
cache even when the programs issue different queries.

[Composed](../TraceRefinement/Internal/Composed.lean) states the result for a byte
prover, once per profile. [ComposedCheck](../TraceRefinement/Internal/ComposedCheck.lean)
does the same for any `PublicCheck`. The table says what happened to each
hypothesis of the release theorems.

| Hypothesis | State | Where |
| --- | --- | --- |
| Pallas pad order of the Rust, JS2 | Bound proved at `joinSplit2RustOrder`. That this is the Rust's order is a reading | [ReleaseRustOrder](ReleaseRustOrder.lean) |
| Pallas pad order of the Rust, KS | The Lean `rustOrder` is the order of the draws (`keySwitchKey_rustOrder`); that it is the Rust's order is a reading | [KeyProfilesOrder](KeyProfilesOrder.lean) |
| Header reading and encoding lengths | Discharged, for an empty header and strings cut below 2⁶⁴ bytes | [ReleaseInstances](ReleaseInstances.lean) |
| Trace-dual basis | Proved at the Rust's basis, `RustBasis.dualBasis`. The Lean specification of the Rust function returns it, `traceBasis_eq`. That the specification is the Rust is a reading | [RustBasis](RustBasis.lean), [RustBasisSpec](RustBasisSpec.lean) |
| Limbs, gate and circuit | Bundled in `JoinSplit2CircuitFacts` and `KeySwitchKeyCircuitFacts`. Proved for no Hinoki circuit | [ReleaseInstances](ReleaseInstances.lean) |
| The same, from the relation as data | Reduced. For a record `R` with `Spec.checkRelation c s e = .ok R`, the dimension hypotheses are theorems; at KS the other two follow from `RelationModel.Holds`, and at JS2 from `RelationModel.HoldsExtra` for the gate `gateExtra` (the two JS2 `_of_satisfies` bounds; their model prover computes with the tables of that gate, and that the Rust prover has the same tables is open). `checkRelation … = .ok R` is evaluated by `hinoki-check relation` on a capture and proved for no key; `Holds` follows from `Spec.Satisfies` for a record with `Spec.parse s e = .ok R` and `R.plain`, which is KS on the capture (`holds_of_satisfies`: the equations by `pallasHolds_of_satisfies`, the gates and bindings by `binaryHolds_of_satisfies`, which needs no `R.plain` and so also holds at JS2). The sections are tied to the key digest by no theorem, and the maps from a statement and a witness to the bytes of `Spec.Satisfies` are parameters; `parse` is trusted for the sections of a key | [RelationFacts](RelationFacts.lean), [RelationSatisfies](RelationSatisfies.lean), [ComposedRelation](../TraceRefinement/Internal/ComposedRelation.lean), [ComposedSatisfies](../TraceRefinement/Internal/ComposedSatisfies.lean), [ComposedSatisfiesJs2](../TraceRefinement/Internal/ComposedSatisfiesJs2.lean), [note](notes/relation-ast.md) |
| Agreement on checked successes | Reduced to `Matches`. Proved for no prover | [Composed](../TraceRefinement/Internal/Composed.lean) |
| Satisfying witness and observer budgets | Kept: `Satisfies x w` and the query budgets of the two observer phases remain hypotheses | [Composed](../TraceRefinement/Internal/Composed.lean) |

`…_at_rustBasis` in [ReleaseRustBasis](ReleaseRustBasis.lean) restates the two
theorems of `Release.lean` at the Rust's basis. The composed theorems keep the
basis inside the circuit record, where `RustBasis.dualBasis` can supply it.

## Remaining obligations

* **Compiler and circuit.** Preprocessing starts from a supplied compiled
  relation. Proving the compiler boundary requires validating the lowering
  steps and assignment maps from assembly to those sections. Correspondence to
  Orchard transaction semantics is a further obligation.
* **Relation as data.** `Spec.parse` and `Relation.wf` are a second, trusted reading of
  the compiled sections. Three statements would replace that trust and discharge the circuit
  records for JS2 and KS, and none is proved in full: sections that pass the key check are
  read into a record that passes the test; `Spec.Satisfies` gives `RelationModel.Holds`;
  and, for JS2, the gate with bit products and selections.
  [The relation note](notes/relation-ast.md) states them. The first is the open proposition
  `Spec.RelationOfKey`. As first planned, from `measure` alone, it is false: `measure` does
  not test the row count of the header (`Admissible` does). So `RelationOfKey` assumes
  `Preprocesses`. `measure` also accepts a slot of width zero beyond the arithmetic columns,
  which `Relation.wf` rejected and the Rust, by reading, ignores; `wf` was weakened to
  accept it too. `hinoki-check tie` tests on key bundles, pinned and altered, the stronger
  statement with `Admissible` and `measure` in place of `Preprocesses` (an altered bundle
  does not have the pinned digest, so `RelationOfKey` itself says nothing of it; §7 of the
  note); `RelationOfKey` is not proved.
  The second is proved for a record with `Spec.parse s e = .ok R` and `R.plain = true`,
  which is KS on the capture (`holds_of_satisfies`): what `Spec.checkField` accepts
  satisfies the equations that `parse` stores (`pallasHolds_of_satisfies`), and what
  `Spec.Binary.evaluate` accepts satisfies the gates and the bindings that `parse` stores
  (`binaryHolds_of_satisfies`, for every record, so also at JS2). No converse is proved, and
  the first and the third statements are open. In the bounds stated from it, the maps from
  a statement and a witness to the instance bytes and the packed grid are parameters: that
  the grid which the Rust prover builds satisfies `Spec.Satisfies` is checked on captures
  only. `Relation.eval` decides `Holds`
  (`eval_iff`), and `hinoki-check holds` runs it on a captured run next to the satisfaction
  check: both accept one KS run. At JS2 the binary half accepts one run, and so does
  `Relation.evalFieldExtra`, the evaluator of the equations with the bit products and the
  selection. It decides `PallasHoldsExtra`, which follows from `Spec.Satisfies`
  (`pallasHoldsExtra_of_parse`). The gate `gateExtra` of the model has the rows of those
  terms, and `hrel` at JS2 follows for it (`gateSum_gateExtra`,
  `joinSplit2RelationFacts_of_holdsExtra`). The two JS2 bounds
  `joinSplit2_rust_publication_finite_security_of_satisfies` and
  `joinSplit2_rust_publication_exact_finite_security_of_satisfies` are stated with that
  gate. Their hypotheses are `Spec.checkRelation .js2 s e = .ok R`, `Spec.Satisfies` for the
  pair, the query budgets and `Matches`. What separates them from a statement about the
  pinned key and the Rust prover: the sections are parameters; the maps from a statement and
  a witness to bytes are parameters; `Matches`, which is false for a byte prover that
  follows the Rust as the transcript of the model stands ("Model connection" below); the
  record is related to the specification one way only, so what `parse` dropped or weakened
  is not caught, and the `index` of each gate and the `slot` of each product are by reading;
  the order of the rows of the gate is by reading; the tables for the optional rows (next
  item); and the counts
  of the bound are those of the transcript of the model at the JS2 profile (716 samples in
  its step list, 15 rounds), not of the transcript of the Rust prover
  ([the relation note](notes/relation-ast.md), §6, "The JS2 bounds from `Spec.Satisfies`").
* **The tables of the optional rows (JS2), open.** The gate is a free parameter of the
  `_of_relation` theorems, and the prover of the model computes with it; in the JS2
  `_of_satisfies` bounds it is `gateExtra`. So the prover of the model computes its
  round polynomials from `Gate.table` of `gateExtra`, whose rows for the bit products and
  the selection are the linear forms of the terminal claim: every entry of a side of a
  selection row enters. The Rust prover builds its tables for these rows from fewer slots
  (`weighted_bit_sum`, and entry 0 and the single-bit entries of a side in
  `lookup_selection.rs`), and so does the specification (`PallasRun.readExtra`,
  `subsetBits`). That the two tables are equal on an honest witness is not needed for the
  zero-knowledge bound of the model. It is part of byte equality with the Rust prover
  (`Matches`), in two steps. That the tables of the prover of the specification are those
  of `gateExtra` is stated as the proposition `RelationModel.ExtraTablesFromSpec`, not
  proved for a record with these rows and used by no bound (for a record without them, so
  for the record of the pinned key switch key, which the checker finds plain, it is proved:
  `RelationModel.extraTablesFromSpec_of_plain`),
  for the record that `Spec.checkRelation` returns for the
  sections when four executable tests of the record return `true`. That the Rust prover
  builds the tables of the specification is by reading, and no proposition states it.
  `ExtraTablesFromSpec` also covers the rows of the products and the order of the rows. It
  should follow from `PallasHoldsExtra` and three conditions on the record
  (sufficient as read, not all necessary), each an executable test that
  `hinoki-check relation` evaluates to `true` on the pinned JS2 key: `Relation.extraBits`
  (the slots are single bits), `Relation.subsetsOk` (each multi-bit entry is defined by a
  bit product of two smaller entries) and `Relation.unitOk` (entry 0 is fixed to one). Only
  the first has a theorem (`extraBits_le_one`). Its conclusion is evaluated on a run by
  `hinoki-check tables`: `Relation.rowValue`, which is proved to be the entry of `Gate.table`
  of the gate (`table_gateOfExtra_rowValue`), is compared with every entry of the tables
  that the prover of the specification builds on the same grid, at two choices of weights
  fixed by the checker. On the pinned JS2 run the 199,123 factors agree, and on the pinned KS
  run the 4,016. On an altered JS2 key whose selection rows name a wrong entry they differ.
  These are evaluations, not a proof. The tables of the Rust prover are not an input of the
  comparison, and both sides read the selection table from the same bytes, so it tests how
  the rows are built, not the contents of the table.
* **Control flow.** The checker covers one successful attempt. Failed witness
  construction, fatal errors, caller exhaustion and scripted failure captures
  remain open. The pinned production recipes run a single attempt, with no
  rank or coverage check, and nothing re-runs them (upstream #1489, a check with
  retries, was closed unmerged). They reject zero challenges at level zero. The
  model's public check and its retries are proof devices and reference
  instances, not a design of the Rust; the statements about the Rust are the
  one-attempt ones (`Release.simulation`). A tight production bound still needs a proof covering
  the paths the reference check would reject, or a sufficiently small bound
  on the probability of those paths. See [common #1386](https://github.com/zakura-core/common/issues/1386).
* **Model connection.** Applying the fixed-effects observation result requires
  model inputs, a proof of the model steps and aligned public message grouping,
  including the upper-limb Pallas draws and the BitZ digest handoff. At these and
  other steps the model transcript differs from the Rust's, so `Matches` is false
  for a byte prover that follows the Rust. At KS, at the context record and the
  rows-only first opening of the Rust after #1511 (`rustRowsOpeningEntries`), four
  differences of the transcript remain (prime sampling, Fp64 sampling, the digest
  handed to the ring switch, the strings that are no message, narrowed to lengths)
  and the search caps, which at KS are the model's alone. The flag-on statements
  (`keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security` and the
  others at the flag, which go through `Recovery.Decoder.rounds`) publish and hash
  the two evaluations of the product trees as the weight `l_M(ρ)` times their
  record, the Rust's `(u, v)` by reading (`Recovery.Decoder.sendMap`,
  `Recovery.Decoder.shown_evals`), where they published and hashed
  `(u, v) / l_M(ρ)`: that difference is removed there, and stays at the
  interactive capstones of `PointKeys.lean`, which publish the divided record.
  Besides these: the flag-off publication pair
  (`keySwitchKey_rustRowsContext_publication_…`) checks the products as before #1474
  (3,692 words where the key has 3,665), so its games, the protocol before #1474 with
  the first opening after #1511, are a combination that no pin of the Rust has. One
  more flag-on statement
  (`keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security`) has a round
  that asks the digest handed to the ring switch. At that statement the digest is not
  a difference of the queries, and prime sampling, Fp64 sampling, the strings that are
  no message and the search caps remain; after that
  round the chain of the model holds one sampled entry that the Rust transcript lacks
  and that no later query reads (`keySwitchKeyPointDigest_last`). This was read from both sources
  and is not a theorem. The model transcript has to change before `Matches` can be
  proved. Universal table facts, agreement at arbitrary challenges, joint oracle and
  randomness laws, and the games’ good events and caps remain open.
* **Randomness and relation.** The byte prover of `Matches` receives the model's
  uniform coins, while the Rust derives keyed BLAKE2 streams from seeds. The checker
  identifies the production relation only through the digest of its key. Neither
  gap can be closed by a proof about the present statement.
* **Rust execution.** Transferring a model ZK bound to the implementation
  requires a separate Rust refinement and distributional argument. The Rust is
  reached only through the trace checker, on captures of JS2 and KS.

For changes to the checker or recorder, regenerate both circuits with synthetic
inputs, compare runs with the sink enabled and disabled, and run the variation
and mutation checks. Keep synthetic secrets out of published artifacts.
[Two-circuit test driver](../../../scripts/check_hinoki_traces.py)

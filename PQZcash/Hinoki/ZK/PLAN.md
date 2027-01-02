# Zero knowledge for Hinoki

The Lean model proves that an observer sees nearly the same distribution when
the modeled prover uses a satisfying witness as when a simulator uses only the
public input. The comparison covers one publication, including exhaustion of
the prover's attempts, in a programmable classical random-oracle model (ROM).
The theorems apply to seven fixed profiles under explicit circuit and encoding
hypotheses. Transferring them to an execution of the pinned Rust prover remains
open. The section [What is not proved](#what-is-not-proved) lists every gap in one place.
[Profile theorems](KeyProfilesRom.lean) · [Trace premises](../TraceRefinement/STATUS.md) ·
[What if a parameter changes](notes/what-if.md)

[PR #100](https://github.com/zcash/pqzcash/pull/100) (`fv-hinoki-zk`) builds on
[the checker in #140](https://github.com/zcash/pqzcash/pull/140) (`hinoki-refinement`).
The [Rust recorder](https://github.com/zakura-core/common/pull/1483) is merged and pinned at
common `2e9acf38a`; it uses [fixed pad placement](https://github.com/zakura-core/common/pull/1431).
The citations of Rust lines in this library are at `2b8f971e4` unless they name another
revision. At the previous pin `2aba31a01` the recorder wrote the same bytes as the adapter
`808eeca8` that the measurements in the notes used (a replay, not a theorem). The model is of
the protocol before the pin `2e9acf38a`: it checks the products of the GKR trees with the
sacrifices of the earlier Rust, and the products of the Pallas reduction with a sacrifice (one
product: KS, SaplingRecovery) or with the product sumcheck (twelve products: JS2, JS5,
OrchardRecovery, the Orchard key switch, the key switch validity), where the Rust now checks
them at one point ([common #1474](https://github.com/zakura-core/common/pull/1474)); and the
first opening of its headline statements absorbs the siblings that the Rust no longer absorbs
([common #1511](https://github.com/zakura-core/common/pull/1511)). So the headline theorems,
and every statement without the flag `Profile.pointwise`, describe the protocol before #1474.
The exception is KS: there the model with the layers of the product trees checked at one point
(`Profile.atPoint`, [PointKeys](PointKeys.lean)) is the profile of #140's pinned key
(`accepted_profile`, 3,665 words), and the flag-on statements at KS are the ones about the
protocol of `main`; they are success-only hashed statements
([PointKeysRom](PointKeysRom.lean), [PointKeysRomSpare](PointKeysRomSpare.lean)), the closest
being `Recovery.keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security`, with the
first opening absorbing its rows alone as the Rust does after #1511
(`rustRowsOpeningEntries`), and
`Recovery.keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security`
([PointKeysRomDigest](PointKeysRomDigest.lean)), which is that statement with one more round,
for the digest that the Rust hands to the ring switch. No release, publication or composed statement is at the flag. At
JS2 and the other keys with twelve Pallas products the Rust batches those products at one
point, which no model has.

**The retry and pruned-check endpoints are frozen.** The Rust prover makes one attempt, with
no rank or coverage check, and nothing re-runs it (upstream #1489, a check with retries, was
closed unmerged). The statements with an attempt count `c`, the exhaustion bounds
`(p)ᶜ + ε`, the pruned check `PublicCheck.pruned` (`goodCheckPruned`) and its numerals are
proof devices and reference instances, not a design of the Rust; the statements about the
Rust are the one-attempt ones (the `Release.simulation` form). These endpoints are kept and
pinned, and not extended; they will be removed in one cleanup after the one-attempt theorem at
KS lands.

## Start with one publication

[Release.simulation](Release.lean) compares one proposed release with the
public-input simulator. The intermediate prover runs the model's public
check once. Keep its pass bit private. If the check passes, the proposed
release must give the observer the same answer. Otherwise the release can
do anything. Erasing the bit recovers the checked game, so every observer
event differs from simulation by at most the checked game's privacy error
plus its rejection probability.

The last two theorems in that file instantiate the comparison with the
model games. With the profile hypotheses and agreement on checked
successes, the one-attempt bounds are 101 / 10⁶ + 2⁻¹⁴⁸ for JS2 and
2601 / 10⁴ + 2⁻¹⁵¹ for KS. Each includes two ROM terms because the rejection
estimate already includes one. These conservative bounds do not establish
negligible error for an unchecked release. They make no prediction about observed
failure rates. The smaller ε values below concern the checked game.

The pinned Rust prover makes one attempt and runs no rank check (read from the Rust). It can
publish where the reference game rejects, and the comparison pays for every such run. The
terms 101 / 10⁶ and 2601 / 10⁴ bound how often the model's conservative test rejects. They
do not measure a leak. At KS the comparison against the game that checks exact coverage has
the bound 2 / 10³⁰ + 2⁻¹⁵¹ instead, see [below](#the-public-check-is-a-parameter).

A third instance is at the Orchard key switch, the production key `KeySwitchOrchardKey`:
`keySwitchOrchard_release_finite_security` has the bound 44 / 10⁶ + 2⁻¹⁴⁸
([release](KeySwitchOrchard/Release.lean)), also at the Rust's pad order and at the Rust's
basis ([order](KeySwitchOrchard/ReleaseOrder.lean) ·
[basis](KeySwitchOrchard/ReleaseRustBasis.lean)). It is stated for the pruned check only,
with the same premises, and no capture of that key exists.

A fourth instance is at the key switch validity, the production key `KeySwitchValidityKey`,
the one profile whose opening has 16 lanes at the second level:
`keySwitchValidity_release_finite_security` has the bound 183 / 10⁶ + 2⁻¹⁴⁸
([release](KeySwitchValidity/Release.lean)), also at the Rust's pad order and at the Rust's
basis ([order](KeySwitchValidity/ReleaseOrder.lean) ·
[basis](KeySwitchValidity/ReleaseRustBasis.lean)). It is stated for the pruned check only,
with the same premises, and no capture of that key exists. The term 183 / 10⁶ bounds how
often the model's conservative test rejects at that key; it is not a measured rate.

JS2 has the same bound with the Pallas pads in the Rust's order,
`joinSplit2_rust_release_finite_security` ([Rust order](ReleaseRustOrder.lean)). At KS the
Rust order is the order of the draws (`keySwitchKey_rustOrder`). That these Lean orders are
the Rust's is a reading of the Rust at `8fd5d966`.

### The public check is a parameter

A [PublicCheck](RecoveryRom.lean) is any public test whose success implies coverage, the
property explained in the next section. `PublicCheck.pruned` is the computable rank test
`Prune.goodCheckPruned`, which the bounds above use. `PublicCheck.exact` decides coverage
itself, classically. It passes whenever any other `PublicCheck` passes (`chk_le_exact`), and
its games are laws, not programs. A name with `Chk` or `_chk` is stated for any check, and a
name with `exact` for the exact check, and a name with `level₀` for the test of level 0
(`PublicCheck.level₀`). A name with none of these is the pruned case.

[Check/Release](Check/Release.lean) states the one-attempt comparison for JS2
(`joinSplit2_release_…`) and KS (`keySwitchKey_release_…`), and
[Check/ReleaseRustOrder](Check/ReleaseRustOrder.lean) for JS2 at the Rust's pad order
(`joinSplit2_rust_release_…`). Here ROM is 2⁻¹⁴⁹ for JS2 and 2⁻¹⁵² for KS.

| Name ends in | Check | Error |
| --- | --- | --- |
| `chk_finite_security` | any | Pr[one reference attempt publishes nothing] + ROM |
| `rare_chk_finite_security` | any, with a bound `CheckFailsRare` | pₛ + 2 / 10³⁰ + 2 ROM |
| `exact_finite_security` | exact | 101 / 10⁶ + 2 ROM, or 2601 / 10⁴ + 2 ROM |
| `exact_coverage_finite_security` | exact, **conditional** | pₛ + η + 2 / 10³⁰ + 2 ROM |
| `exact_lanePads_finite_security` | exact, KS only | 2 / 10³⁰ + 2 ROM |
| `level₀_finite_security` | test of level 0, KS only | 2 / 10³⁰ + 2 ROM |

In the third row the exact check does not improve the numerals, because the bound used for
its failure is inherited from the pruned test. The last row assumes
[ExactCoverageRare](Check/GoodProbAssembled.lean): for position patterns outside a set of
probability at most pₛ, coverage fails or one of nine coins (`H0'`) is zero with probability
at most η. **This statement is proved at KS and open, with small pₛ + η, at the other six
profiles.**

**KS without a charge for the positions.** The fixed placement at KS has no block-pad block:
each of the 53 occupied blocks of the folded message has a pad for each of its 8 cells
(`keySwitchS_blockBlocks`). For every placement of that kind, coverage follows from
conditions on level 0 alone (`LanePads.coversS_lanePads`, [LanePadsCover](LanePadsCover.lean)).
Their test fails on no whole pattern of opened positions: its rank part reads the positions of
level 0 only through their points, and its failure bound holds for every pattern. So
`keySwitch_exactCoverageRare` proves `ExactCoverageRare` at KS for every pattern of
positions, with η = 57 / 2¹²⁸ + 30 · 6784 / 2¹²⁸, and
`keySwitchKey_release_exact_lanePads_finite_security` bounds one release against the game
that checks exact coverage by 2 / 10³⁰ + 2 ROM, in place of 2601 / 10⁴ + 2 ROM. The term
2 / 10³⁰ is the bound of `keySwitchKey_profile_exhaustion_chk_prob_le` on one reference
attempt that publishes nothing, which absorbs η. The same bound holds against a computable test of level 0 only
(`PublicCheck.level₀`, `keySwitchKey_release_level₀_finite_security`), and for a byte prover
in [ComposedFree](../TraceRefinement/Internal/ComposedFree.lean). The bounds
2601 / 10⁴ + 2 ROM and 2 / 10³⁰ + 2 ROM are also stated for the games with the message
absorbed before the nonce search and the round challenge of the Pallas gate read from 16
bytes, as the Rust transcript has them, for a release
([ReleaseFirstUpper](ReleaseFirstUpper.lean)) and for a byte prover
([ComposedFirstUpper](../TraceRefinement/Internal/ComposedFirstUpper.lean)).
[Any placement](Check/LanePads.lean) · [Key switch](Check/KeySwitchFree.lean)

The hypotheses of these theorems are those of the other release theorems. The reference game
still rejects on a zero among the coins of `H0` other than the four fold challenges of level
0, and on the capped searches, which the Rust does not. Agreement with a release is still a
premise proved for no release. These are statements about the model, not about an execution
of the Rust prover.

JS2, JS5, OrchardRecovery, SaplingRecovery, the Orchard key switch and the key switch validity
have block-pad blocks from block 88 on, and the argument does not apply. *Measured*: on the
real prover at common `a71b2fe4`, exact coverage was never observed to fail at JS2 or KS, and
the known failing patterns of the conservative test are redundancies among sent values, not
leaks. *Paper, not Lean*: at JS2 coverage reduces to a conjecture on the first 88 final words.
[Note](notes/exact-coverage.md)

### From the model proof to published bytes

[SharedOracle](SharedOracle.lean) proves that running both observer programs
against the same lazy oracle preserves each marginal distribution, even if
their queries differ. [Publication](../TraceRefinement/Internal/Publication.lean)
reduces agreement to a concrete goal. For every supported state and salt seed,
and every fixed table on which the checked attempt succeeds, prove that the
byte prover publishes the grouped model proof. This uses the model's coin law.
A capture can witness the bytes for one aligned execution. It cannot establish
this universal statement or the Rust coin law.

[Composed](../TraceRefinement/Internal/Composed.lean) puts the pieces into one statement per
profile: `joinSplit2_rust_publication_finite_security_of_facts` and
`keySwitchKey_publication_finite_security_of_facts`. The observer of the byte prover's
output is within the bound above of the observer of the simulated proof, encoded to bytes.
The hypotheses are:

* a circuit record, `JoinSplit2CircuitFacts` or `KeySwitchKeyCircuitFacts`, **proved for no
  Hinoki circuit**;
* `Satisfies x w`, and at most 2⁶⁴ queries per oracle in each observer phase;
* `Matches`, the universal byte equality above, **proved for no prover**.

**At the key switch the circuit record is reduced to three hypotheses about the compiled
relation.**
[ComposedRelation](../TraceRefinement/Internal/ComposedRelation.lean) restates the KS
statements (`keySwitchKey_publication_finite_security_of_holds` and the exact-check variant).
Before, they assumed the record: ten facts about limbs, a gate and a circuit that were free
parameters. Now the limbs, the gate and the circuit are computed from a record `R` of the
compiled relation, and the statements assume instead:

* `Spec.checkRelation .ks s e = .ok R`: the trusted reader `parse` returns `R` for the
  sections, and `R` passes an executable test. It is run on one key bundle per circuit, by
  `hinoki-check relation`; it is proved in the kernel for no key, and no theorem ties it to
  `Preprocesses` or to the key digest;
* `R.plain = true`, that the record has no optional section, checked by the same run (it
  follows from `s.optional.size = 0`, `plain_of_optional_empty`);
* `RelationModel.Holds`: the equations, gates and bindings of `R` hold on the bits
  `data x w` of every satisfying pair. **Proved for the relation of no key**, and in these
  bounds not derived from `Spec.Satisfies`: their `Satisfies` is abstract (the paragraph
  after this list has the bounds where it is derived). The only instance in the library is
  a hand-made relation at a toy profile (`toy_wf`, `toy_holds`), which shows that the test
  and `Holds` can be met together and nothing about a key. An executable evaluator,
  `Relation.eval`, is proved to return `true` exactly when `Holds` holds (`eval_iff`), and
  `hinoki-check holds` found it true on one captured KS run that the specification accepts.
  That is an evaluation on one input, not the implication;
* as before, `Satisfies x w`, the query budgets, and `Matches`, **proved for no prover**.

**`Holds` is now derived from the satisfaction predicate of the specification, at KS.**
[ComposedSatisfies](../TraceRefinement/Internal/ComposedSatisfies.lean) states the two KS
bounds once more (`keySwitchKey_publication_finite_security_of_satisfies` and the exact-check
variant) with `Spec.Satisfies .ks s e` on the bytes of the pair in place of the abstract
`Satisfies`, the bits of the packed grid for `data`, and the public cells of the instance for
`pub`. The hypothesis `Holds` is gone from them. Its equations are a theorem: what
`Spec.checkField` accepts satisfies the equations that `Spec.parse` stores, for a record with
no optional section (`evalField_of_checkField`, `pallasHolds_of_satisfies`). Its gates and
bindings are a theorem too: what `Spec.Binary.evaluate` accepts satisfies the gates and the
bindings that `Spec.parse` stores, at the addresses it stores, for every record
(`evalBinary_of_evaluate`, `binaryFromSpec_of_parse`, `binaryHolds_of_satisfies`). Both go in
one direction only: no converse is proved. So these two bounds assume
`Spec.checkRelation .ks s e = .ok R`, `R.plain = true`, `Spec.Satisfies` for the pair, the
query budgets and `Matches`; the first is proved for the sections of no key, and `Matches`
for no prover.

Three things separate them from a statement about the pinned key. The sections `s` and the
expansion `e` are parameters: `Spec.checkRelation` is tied to `Preprocesses` and to the key
digest by no theorem. The maps `inst`, `inputs`, `grid`, `values` from a statement and a
witness to bytes are parameters that nothing ties to the Rust prover. And `Matches`, which
is not merely unproved: for a byte prover that follows the Rust it is false as the
transcript of the model stands ("`Matches`" under "What is not proved").

So the KS statement still applies to no Hinoki key. What changed is that its circuit
hypotheses are now statements about named data of the key, not about parameters. At JS2 the
dimension facts are proved the same way, `hcirc` follows from `BinaryHolds`
(`joinSplit2_hcirc_of_binaryHolds`), and `hrel` follows from the equations with the bit
products and the selection, for the gate `gateExtra` that has their rows
(`joinSplit2RelationFacts_of_holdsExtra`).

**The JS2 bounds from the satisfaction predicate of the specification.**
[ComposedSatisfiesJs2](../TraceRefinement/Internal/ComposedSatisfiesJs2.lean) states the JS2
bound and its exact-check variant
(`joinSplit2_rust_publication_finite_security_of_satisfies`,
`joinSplit2_rust_publication_exact_finite_security_of_satisfies`) with
`Spec.Satisfies .js2 s e` on the bytes of the pair, the bits of the packed grid for `data`,
and the gate `gateExtra` at the public cells of the instance. Their hypotheses are
`Spec.checkRelation .js2 s e = .ok R`, `Spec.Satisfies` for the pair, the query budgets and
`Matches`. There is no hypothesis on the optional section. The first is proved for the
sections of no key, and `Matches` for no prover.

The gate is not a label in these statements: it is a free parameter of the `_of_relation`
theorem, and the model prover computes its linear message, its round messages and its
terminal factors from it (`Gate.linear`, `Gate.table`). With `gateExtra` the model prover is
a prover whose tables for the bit products and the selection are linear forms in every entry
of a side. The prover of the specification builds those tables from fewer slots, and so, by
reading, does the Rust prover. That the tables of the specification's prover are the tables
of `gateExtra` is open (`ExtraTablesFromSpec`, a proposition about the readers of the
specification, proved only for a record with no such rows, which the checker finds the
record of the pinned key switch key to be: `extraTablesFromSpec_of_plain`); that the Rust
prover builds the tables of the specification is by reading. Both are part of `Matches`.

Six things separate the two JS2 bounds from a statement about the pinned key and the Rust
prover: the three of the KS bounds above (the sections are parameters; the maps to bytes are
parameters; `Matches`, which is false for a byte prover that follows the Rust as the
transcript of the model stands, see "`Matches`" below), and three of JS2. The order of the
rows of the gate is by reading. The agreement of the tables is open: `hinoki-check tables`
compares the tables of the prover of the specification with those of the gate and finds no
difference on the pinned run, which is an evaluation; it does not look at the tables of the
Rust prover, and that the Rust prover builds the tables of the specification is by reading.
And the counts and constants of the bound are those of
the transcript of the model at the JS2 profile (716 samples in its step list, 15 rounds, groups
`[2, 3, 4, 5, 3]`), not those of the transcript of the Rust prover
([the relation note](notes/relation-ast.md), §6). As at KS, the record is related to the
specification in one direction only: a bit product, a selection row, a gate or a binding
that `parse` dropped or weakened is not caught, and the `index` of each gate and the `slot`
of each product, by which the circuit of the headline is numbered, are by reading
("Circuit facts" below).

[ReleaseInstances](ReleaseInstances.lean) discharges the hypotheses on the header and the
encodings, by fixing an empty header and cutting every serialized string below 2⁶⁴ bytes. It
proves each circuit record satisfiable at an empty circuit with the relation `True`, a
consistency check only. [ComposedCheck](../TraceRefinement/Internal/ComposedCheck.lean) has
the same statements for the four rows of the table.

The circuit records include the hypothesis `DualBasis`, that the basis of trace packing is
trace-dual. `RustBasis.dualBasis` proves it for the bit basis and the dual words of
[RustBasis](RustBasis.lean). `RustBasisSpec.traceBasis_eq` proves that the Lean
specification `Spec.RingSwitch.traceBasis` returns those words. That the specification is
the Rust function is a reading. The two theorems `…_at_rustBasis` in
[ReleaseRustBasis](ReleaseRustBasis.lean) are the bounds of `Release.lean` at this basis
without that hypothesis, and a third in
[KeySwitchOrchard/ReleaseRustBasis](KeySwitchOrchard/ReleaseRustBasis.lean) is the bound of
`KeySwitchOrchard/Release.lean` at it, and a fourth in
[KeySwitchValidity/ReleaseRustBasis](KeySwitchValidity/ReleaseRustBasis.lean) that of
`KeySwitchValidity/Release.lean`. Their other hypotheses remain.

## How the simulation works

1. **Replay the masked reductions.** The Pallas and binary reductions end
   after trace packing in a single linear claim about the committed data.
   The early opening discloses two binding values (the pins). The public
   transcript then determines the opening query and its target. The ideal
   prefix game makes the pins uniform and supplies an opaque commitment handle.
   Under its honest-step and header hypotheses, `Schedule.simulated` proves
   equality of prefix distributions and validity of the final claim.
   [Ideal game](Ideal.lean) · [Schedule proof](Schedule.lean)
2. **Account for the pins and opened rows together.** The same pads mask both.
   Coverage means that for every change in data that preserves the public
   claim, a change in pads can cancel its effect on *all* disclosed values.
   The fixed placement and any `PublicCheck`, here `goodCheckPruned`, provide
   this coverage when the check passes. With ideal private coins,
   `joinSplit2_successOnly_checked_hvzk_capstone` proves exact equality for
   the algebraic publication game. Its result is the first successful view
   or exhaustion. [Coverage](Covers.lean) · [Per-key hiding](KeyOpeningHiding.lean)
3. **Include the hash queries.** `keyPlainRealGame` and `keyPlainSimGame`
   give the observer oracle access before and after publication. The first
   Merkle tree hashes columns without salts. Each attempt draws one seed for
   the second tree's salts. The fixed placement leaves enough randomness in
   closed first-tree columns to prove the leaf hypotheses used by
   `joinSplit2_plain_rom_close` and its six siblings. The real game takes
   the witness and the simulator has no witness argument.
   [Games](KeyPlainRom.lean) · [Per-key proofs](PlainColumnKeys.lean) ·
   [Orchard key switch](KeySwitchOrchard/PlainRom.lean) ·
   [Key switch validity](KeySwitchValidity/PlainRom.lean) · [ROM bound](KeyOpeningRomPlain.lean)

## Reading the numerical results

For a satisfying witness, the profile theorems bound the difference in the
probability of **every observer event** by ε. Each observer phase may make up
to 2⁶⁴ queries to each oracle, and the model's prover may make `c ≤ 2¹⁰` attempts (a proof
device: the Rust makes one, see [above](#zero-knowledge-for-hinoki)).
The separate exhaustion theorem bounds the probability that the real game
publishes no proof. Both results retain the hypotheses on the model inputs.
[EventClose](Game.lean) · [Profile statements](KeyProfilesRom.lean) · [Key switch exhaustion](KeyProfilesSwitchDegree.lean)

| Modeled profile | ε | Probability of exhaustion, at most |
| --- | ---: | --- |
| IronwoodJoinSplit 2×2 | 2⁻¹⁴⁹ | (101 / 10⁶)ᶜ + ε |
| IronwoodJoinSplit 5×5 | 2⁻¹⁴⁹ | (30 / 10⁶)ᶜ + ε |
| OrchardRecovery | 2⁻¹⁴⁹ | (115 / 10⁶)ᶜ + ε |
| SaplingRecovery | 2⁻¹⁴⁹ | (160 / 10⁶)ᶜ + ε |
| Orchard key switch (`KeySwitchOrchardKey`) | 2⁻¹⁴⁹ | (44 / 10⁶)ᶜ + ε |
| Key switch validity (`KeySwitchValidityKey`), 16 lanes at level 1 | 2⁻¹⁴⁹ | (183 / 10⁶)ᶜ + ε |
| Key switch authorization, 53 blocks | 2⁻¹⁵² | (2601 / 10⁴)ᶜ + ε |

The exhaustion column is about the pruned check, a reference instance of `PublicCheck` that
the Rust does not run. For JS2 and KS the ε column also holds for
any `PublicCheck` (`joinSplit2_profile_rom_chk_finite_security`,
`keySwitchKey_profile_rom_chk_finite_security`).

The row of the Orchard key switch is in its own directory, with the same chain of files as
the other rows: [opening](KeySwitchOrchard/Opening.lean) ·
[profile](KeySwitchOrchard/Profile.lean) · [profile statements](KeySwitchOrchard/ProfileRom.lean).
Its statements at the Rust's pad order are in
[ProfileOrder](KeySwitchOrchard/ProfileOrder.lean). Its variants for wider search caps and
for another `PublicCheck` are not stated.

The row of the key switch validity has the same chain in its own directory:
[opening](KeySwitchValidity/Opening.lean) · [profile](KeySwitchValidity/Profile.lean) ·
[profile statements](KeySwitchValidity/ProfileRom.lean) ·
[ProfileOrder](KeySwitchValidity/ProfileOrder.lean). Its geometry, placement and room
conditions are with those of the other keys with 16 lanes,
[below](#openings-with-16-lanes-at-level-1). The same variants are not stated, and neither are
the sharper retry estimates under `CoinFreeIndepPruned`.

For one key, read `joinSplit2_profile_rom_finite_security` alongside
`joinSplit2_profile_exhaustion_prob_le`. The latter accounts for the public
check, zero challenges and capped searches. The bounds above use the proved
position estimates. Sharper retry estimates assume `CoinFreeIndepPruned`,
which remains open. The model also has variants for Pallas pad order and for
wider search caps. [Recovery retry](KeyOpeningRomComplete.lean) ·
[Pad order](KeyProfilesOrder.lean) · [Wider caps](KeyProfilesUncapped.lean)

### Openings with 16 lanes at level 1

Three production keys fold four variables at the second level, so a block has 256 words and
16 lanes: the Bonsai payments 2×2 and 5×5 and the key switch validity. For all three the library
has the placement family for any number of lanes at level 1 ([FamilyL](LayoutSFamilyLanes.lean)),
the room conditions, a lower bound on the rank of a closed first-tree column modulo the view, and
a bound on how often the pruned check fails: 727, 149 and 182 per million for the positions, plus
coin terms, for one header and without the zero-coin rule
([rooms and bounds](KeyOpeningWideRoom.lean)). The [geometries](KeyOpeningWide.lean) are literals
copied from a key probe at common `a71b2fe4`; the Lean policy written for four folds gives the
same numbers at the measured data words ([policy](../TraceRefinement/Internal/ZKWide.lean)).

**The key switch validity is the seventh profile.** It has no temporary products and no fold
raise, so its prefix is the one the model has. [KeySwitchValidity/](KeySwitchValidity/Opening.lean)
carries it through the whole chain: hiding given the check, the games with an unsalted first
tree, ε = 2⁻¹⁴⁹, the retry bound and one publication, with the numerals of the table and of the
first section. No step failed at 16 lanes and no general theorem was rewritten: the games, the
ROM bound, the retry bound and the release comparison take any geometry. Two statements that
fixed blocks of 128 words or three folds now have a form for any size, with the old statement
as its case (`KeyOpening.fit_of_occupied_block`, `traceWorkWidthsLanes`). Its profile was
measured on one build and its searches on one honest proof, as at the Orchard key switch.

**The two payments are not among the profiles.** For them the library has **no game, no ROM
bound, no release theorem and no profile**. The two payments run a
layer of temporary products before the opening. The library has the
[step list with such layers](TemporaryProducts.lean) and its join with the opening, as a case of
the [join for any step list](StepListOpening.lean). It assumes the obligations of the honest
prover on that list, which no model of a prover discharges: there is no replay and no prover
model with layers ([note](notes/temporary-products.md)). The payment 5×5 is also made with a
fold raise, which the policy of the model does not take. All three placements have block-pad
blocks, so exact coverage is open there as at JS2. The coverage theorem for placements without
block pads has one member with 16 lanes in the library, a
[what-if with 16 home blocks](Check/LanePadsFamily.lean) that is not the placement of any key.
[Note](notes/sixteen-lanes.md)

## What connects to the Rust prover

The trace checker covers successful decoded captures for IronwoodJoinSplit 2×2
and key switch authorization. `capture_refines` connects acceptance to the
supplied compiled sections, key preprocessing, a satisfying encoded witness,
an honest success under the Lean specification and the serialized public
result. The recorder, its inputs and the reported Rust verifier outcome have
separate provenance. [Release theorem](../TraceRefinement/Release.lean) ·
[Prover refinement](PROVER-REFINEMENT.md)

| Opening | Active words | Occupied 128-word blocks | Queries at levels 0 / 1 | Disclosed words including both pins |
| --- | ---: | ---: | ---: | ---: |
| IronwoodJoinSplit 2×2, checked and modeled | 30,887 checked, 30,918 modeled (30,916 at the old key) | 266 | 32 / 25 | 1,009 |
| Key switch authorization, checked and modeled | 3,665 checked, 3,692 modeled, 3,665 with the flag | 53 | 54 / 32 | 1,195 |

The profile hypotheses have example instances on empty circuits. Establishing
them for the intended Orchard circuits is a separate obligation.

For KS the DKT26 schedule has 51 functionals in the last grouped round, so the
proof fits the 53 blocks that the Rust uses. The model uses this geometry for
the degree count, retry bound and conditional ROM theorem. JS2 uses its DKT26
schedule throughout. Its 1,007 later disclosures and two pins fit the 266-block
placement. The 18 work widths cap the modeled attempt at 130,811,017 blocks
with the full prefix budget. OrchardRecovery, SaplingRecovery and
IronwoodJoinSplit 5×5 also use the DKT26 schedule. A key probe at common
`a71b2fe4` measured them, without a trace capture: 34,525, 51,932 and 69,332
active words in 294, 430 and 566 blocks, 33 / 26, 36 / 28 and 33 / 26 queries,
DEEP counts 3,3,3,3 / 3,3,3 and 1,064, 1,262 and 1,336 disclosed words. Their
18 work widths cap an attempt at 111,543,463, 111,871,159 and 113,575,113
blocks. The Orchard key switch was measured the same way: 125,201 active words
in 1,003 blocks, 37 / 28 queries, the same DEEP counts, 1,851 disclosed words
and a cap of 114,427,094 blocks
([policy](../TraceRefinement/Internal/ZKKeySwitchOrchard.lean)). So was the key switch
validity, with blocks of 256 words: 115,377 active words in 463 blocks, 37 / 28 queries,
DEEP counts 3,3,3,3 / 3,3,3,3, 1,543 disclosed words, 20 work widths and a cap of
113,968,368 blocks
([policy](../TraceRefinement/Internal/ZKKeySwitchValidity.lean)). The ε and
exhaustion bounds in the table above are at these geometries.
[Key probe](notes/fixed-placement.md) ·
[Grouped proof](KeyOpeningSwitch.lean) · [Accepted policy](../TraceRefinement/Internal/ZK.lean)

## What is not proved

* **A small rejection term outside KS.** `ExactCoverageRare` with small pₛ + η is proved at
  KS and open at JS2, JS5, OrchardRecovery, SaplingRecovery, the Orchard key switch and the
  key switch validity. So is `CoinFreeIndepPruned`,
  which the sharper retry estimates assume; those estimates are not stated at the key switch
  validity.
* **Circuit facts.** The circuit records, and the same hypotheses of the other five
  profiles, are proved for no Hinoki circuit. Table facts for all satisfying assignments and
  the correspondence between the compiler and the intended circuit are open.
  For JS2 and KS the records are reduced, not discharged
  ([the relation note](notes/relation-ast.md)). `Spec.parse` reads the sections of a key into
  a record `Relation`, and for a record that passes the executable test `Relation.WF` the
  basis and the seven dimension hypotheses are theorems
  (`keySwitchKeyCircuitFacts_of_relation`, `joinSplit2CircuitFacts_of_relation`). At KS the
  other two follow from `RelationModel.Holds`, a statement that the equations, gates and
  bindings of the record hold on the bits of a satisfying witness
  (`keySwitchKeyRelationFacts_of_holds`,
  `keySwitchKey_publication_exact_lanePads_finite_security_of_holds`). `Holds` is derived
  from `Spec.Satisfies` for a record `R` with `Spec.parse s e = .ok R` and `R.plain = true`
  (`holds_of_satisfies`; the gates and bindings for every record, so also at JS2,
  `binaryHolds_of_satisfies`). These stay hypotheses: that `Spec.checkRelation` returns the
  record for the sections of the key, which the compiled checker evaluates on a capture and
  no theorem proves; `R.plain = true` at KS, evaluated by the same run, and which follows
  from `s.optional.size = 0`, a test of the sections (`plain_of_optional_empty`); the key
  check implies neither. At JS2 both facts
  now follow too, for the gate `gateExtra`, which has the rows of the bit products and of
  the selection: the equations with those terms (`PallasHoldsExtra`) follow from
  `Spec.Satisfies` for every record (`pallasHoldsExtra_of_parse`), the gate sum `hrel`
  follows from them and the test of the record (`gateSum_gateExtra`), and
  `joinSplit2RelationFacts_of_holdsExtra` gives the record. The two JS2 `_of_satisfies`
  bounds are stated with this gate and assume `Spec.checkRelation .js2 s e = .ok R` in
  place of the record. The
  maps `inst`, `inputs`, `grid`, `values` from a statement and a witness to bytes are
  parameters: that the grid and the instance which the Rust prover builds satisfy
  `Spec.Satisfies` is checked on captures only. `parse` is trusted executable specification:
  no theorem relates it to `measure` or `Preprocesses`. The statement that would is stated
  and open (`Spec.RelationOfKey`: sections that pass the key check are read by
  `checkRelation` into a record). A proof of it was started and parked: the field section,
  the derived wires and, at key switch, the alignment, the gates and their numbering were
  reduced to reads that the key check makes, on a branch that is not in this pull request;
  what is left is estimated at 2,000 to 2,500 lines at key switch and 1,500 to 2,500 more
  at join-split, and a proof would replace one executable check of the bundle by another
  ([the relation note](notes/relation-ast.md), §7, "The proof was started, and is parked").
  For the statement the test `fieldOk` was weakened, so that it no
  longer places a slot of width zero inside the arithmetic columns, which neither the key
  check nor the Rust does. That changed the body of a definition and the statement of a
  theorem after they were pushed (`Relation.fieldOk`, `slot_bounds`: an exception to the
  rule, listed at the pin of `slot_bounds` in `TrustBoundary.lean` and in
  [the relation note](notes/relation-ast.md), "The test of empty slots, weakened"), and
  `checkRelation` alone now accepts more sections that the key check rejects (53 of the
  altered bundles, 47 before: a slot emptied and moved). The tests of `parse` and `wf` were
  compared with the key check one by one by reading, and `hinoki-check tie` tests on key
  bundles, pinned and altered, the stronger statement with `Admissible` and `measure` in
  place of `Preprocesses` (§7 of the note). It is related to `Satisfies` in one
  direction (what the specification accepts satisfies what `parse` stores of the equations,
  the bit products, the selections, the gates, the addresses and the bindings). That does not
  constrain: whether something was dropped or weakened; the `index` of each gate and the
  `slot` of each product, by which the circuit of the model is numbered; `stop`, the header
  and the region bounds; the word additions and the binary inputs. It also does not say that
  the slots of the optional section are 0 or 1, or that the entries of a selection row are
  the subset monomials of its index bits. The gate sum needs neither; the tables that the
  prover of the specification builds for those rows (and, by reading, the Rust prover)
  assume both, and that they are the tables of `gateExtra`, with which the model prover of
  the JS2 bounds computes, is an open proposition about the readers of the specification
  (`ExtraTablesFromSpec`; proved for a record without these rows, so for the record of the
  pinned key switch key, which the checker finds plain, and open for the join-split
  record). Its evidence on the pinned key is three executable tests of the
  record and a comparison of the tables of the specification's prover with those of the
  gate on one run, which finds no difference (`hinoki-check tables`;
  [the relation note](notes/relation-ast.md), §6). The tables of the Rust prover are not an
  input of that comparison.
* **`Matches`.** It is proved for no byte prover. For a prover that follows the Rust
  transcript it is **false** against the model at this revision (read from both sources, not
  a theorem).
  They differ in the Pallas round challenges, the digest handed to the ring switch, a context
  sample, the order of message and nonce search, the sampling of primes and Fp64 elements, the
  strings that the chains absorb besides the messages (labels of items, headers, values that the
  verifier computes) and the framing of the first opening. The domain labels of the five chains
  are not among them: the model has those of the Rust, and `hinoki-check layout` compares them.
  The model transcript has to be reworked first. Satisfiability of `Matches` is not shown
  either: no theorem exhibits a byte prover and grouping for which it holds, alone or jointly
  with the circuit record and `Satisfies x w`.
  Besides the transcript, `Matches` needs the content of every message. The specification
  has no prover function to state it for: it checks a recorded run against a recomputation
  and reads the challenges from the record, with the concrete BLAKE2s. The decision taken
  is that the byte prover is written in this library, as an oracle computation with no
  BLAKE2s inside, from the arithmetic and the serialization of the specification, and that
  `Matches` is proved for it at the key switch authorization first. The byte prover is not
  written. What exists is the programs over a transcript state that both halves are to be
  compared with ([TranscriptScript](TranscriptScript.lean)) and, for a sample of at most 64
  bytes and a search of the circuit proof, that a step of the chain machine of the model is
  one operation of the transcript on every table
  ([TranscriptScriptChain](TranscriptScriptChain.lean)), given that the blocks of the
  rounds of the chain are the answers of the table to its queries. For the circuit chain
  of the first stage at the key switch authorization this is derived from a run of the
  model attempt and composed: on every table on which the attempt runs its three stages,
  the script of the chain has the steps that the blocks give the chain
  ([TranscriptScriptSegment](TranscriptScriptSegment.lean),
  [ComposedFirstUpperScript](../TraceRefinement/Internal/ComposedFirstUpperScript.lean)).
  It is to have a transcript of its own: a program in the order of the Rust on the
  transcript operations of [Blake2sTranscript](Blake2sTranscript.lean), which does not
  mention the layout of the model. So `Matches` has two halves, and both are theorems to
  prove: on every table the byte prover asks the oracle where the chains of the model do,
  and its values are the model's. The transcript of the specification cannot serve: it is
  a BLAKE2s state driven by the frames of a recorded run, and the hash is not a parameter.
  The plan is in [the relation note](notes/relation-ast.md), §9: its type and coins, what
  of the specification is reused stage by stage, the target theorem, the value that the
  byte prover forces for each free parameter of the statement, the order and the sizes
  (about 20,000 to 22,500 lines, a guess), and the three things that stay outside every
  theorem: the hash, the randomness and the execution of the Rust. The equality of the
  queries as a statement, and what the games must deliver for it, is in
  [a contract note](notes/byte-prover-contract.md). The caps of the searches and of the
  loops of rejection are arguments of the byte prover and a difference of their own from
  the production prover, which has none; the same note has what is by reading and what is
  bounded.
  The content is a list of equalities between the values of the model and those of the
  specification. Three messages of the first stage are proved, for a record with no bit
  product and no selection (the checker finds the record of the pinned key switch key to be
  one): the tables that the prover of the specification reads are `Gate.table` of the gate of the
  record (`RelationModel.table_readGates_of_plain`), and the three messages of the Pallas
  gate sumcheck that depend on the gate (the linear message, the coefficients of a round,
  the factors at the end) are, in the model, the casts of what the specification computes
  on the same grid, weights and challenges (`RelationModel.clearOf_readGates_of_plain`,
  with `PallasSpec.coeffs_sentRound`, `PallasSpec.entry_foldAll` and
  `PallasSpec.weights_eqWeight`). That the program `PallasRun.rounds` of the specification
  passes these values on is by reading: the groups after the challenges are a function
  written here as a copy of its loop variable. The theorem is at the integers of the slots
  on the grid (`slotInts R grid`); the model prover of a bound computes with
  `slotVal 20 (data x w) (limbs R)`, and no lemma joins the two. The product operands, the
  sacrifice, the masks, and every later stage are stated in Lean nowhere.
* **The order of message and nonce search.** The library has the order of the Rust up to the key
  layer, and at the seven measured profiles as success-only zero knowledge: the key games and
  the closed form of their distance are proved for any due rounds and any valid layout
  (`Recovery.key_rom_successOnlyAt_chk_finite_security`), and each profile is stated in that
  order with the short round challenge: the key switch authorization by its own statements
  (`Recovery.keySwitchKey_firstUpper_profile_rom_chk_finite_security`, `1 / 2 ^ 152`), and the
  other six as instances of one statement generic in the profile
  (`Recovery.key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security`;
  `Recovery.joinSplit2_firstUpper_profile_rom_chk_finite_security` and the five like it,
  `1 / 2 ^ 149`). Each number is that of the pinned statement of its profile. The proofs of work
  are proved for any rounds at which the prover sends its message (`due`) and any strings that
  the transcript absorbs at the first round of a step (a framer). Every other endpoint above is
  the instance at the gates, where the message follows the search. In the order of the Rust
  (`firstAt`, `L.atFirst`) the library has the interactive statement with searches, its
  Fiat–Shamir bound and the endpoint of the table model
  (`Recovery.recovery_model_rom_atFirst_work_run_successOnly_finite_security`), all
  success-only. At key switch authorization the retry policy is bounded in that order too, with
  the constant of the pinned statement
  (`Recovery.keySwitchKey_firstUpper_profile_exhaustion_prob_le`,
  `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, for the pruned check; `…_exhaustion_chk_prob_le` from a
  bound on the test of any `PublicCheck`), and **one publication is stated in that order**: the
  release statements (`Release.keySwitchKey_firstUpper_release_finite_security` and the form at
  the exact check, [ReleaseFirstUpper](ReleaseFirstUpper.lean)) and the publication statements
  for a byte prover, with the circuit side from the specification
  ([ComposedFirstUpper](../TraceRefinement/Internal/ComposedFirstUpper.lean)):
  `Fixed.keySwitchKey_firstUpper_publication_finite_security_of_satisfies`, within
  `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` at the pruned check, and
  `Fixed.keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_satisfies`,
  within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` at the exact check. The constants are those
  of the pinned statements. These are the publication statements whose model transcript is the
  shape that the layout measurement compares with captures. `Matches` stays a hypothesis, and
  stays false for a byte prover that follows the Rust by the six differences that remain: prime
  sampling, the context sample, the framing of the first opening, the digest handed to the ring
  switch, Fp64 sampling, the absorbs that are not messages. At the other six profiles the
  completeness bounds, the release and the publication endpoints are not restated in that order,
  so this difference too still separates them from the Rust.
  **The framing of the first opening is a parameter at that key.** The games of the key switch
  authorization in the order of the Rust, the zero-knowledge statement, the bound on the retry
  policy, the release and the publication statements are also stated for any entries `enc` that
  the first opening adds to the transcript, with short strings
  (`WorkChainLayout.plainRulesEnc`; the names have `Enc`, up to
  `Fixed.keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies` and the form at
  the exact check), with the same constants; the statements above are the case
  `plainOpeningEntries` and are proved from them. `rustOpeningEntries`
  ([Blake2sPlainOpen](Blake2sPlainOpen.lean)) is the framing of the Rust before #1511, the
  opened rows as one string and the siblings as one, and the two publication statements are
  stated at it by name (`Fixed.keySwitchKey_rustOpening_publication_finite_security_of_satisfies`
  and the form at the exact check). At it five differences remain (prime sampling, the context
  sample, the digest handed to the ring switch, Fp64 sampling, the absorbs that are not
  messages), and the search caps are the model's, so `Matches` stays false there for a byte
  prover that follows the Rust. Nothing says that the prover of the Rust absorbs
  `rustOpeningEntries`; the layout measurement at the instance `rust-opening` matched its two
  strings by kind and by a multiple of the length of an element on four captures of the Rust
  before #1511 ([note](notes/layout-replay.md)). At `2e9acf38a` the Rust absorbs the rows
  alone (`pcs/beep/mod.rs:1143`, `:1849`; the siblings and the salts are on the wire only),
  which is `rustRowsOpeningEntries`; the statements at it are below, with the context sample.
  **The absorbs that are not messages have lengths at that key.** `Framer.cuts`
  ([FramerCuts](FramerCuts.lean)) is the framer that cuts the message of a step into strings
  of the lengths of a table, short for every table, and
  `Fixed.keySwitchKey_rustStrings_publication_finite_security_of_satisfies` with the form at
  the exact check
  ([ComposedRustStrings](../TraceRefinement/Internal/ComposedRustStrings.lean)) are the
  publication statements at `rustOpeningEntries` and the framers `LayoutReplay.ksCuts₁`,
  `ksCuts₂`, `ksCuts₃`, whose lengths are those of the strings that captures of the Rust prover
  have at each step. With headers of the measured lengths the shape of these games, the
  instance `rust`, has no place, and on four captures every event outside prime sampling and
  the context sample is matched by kind and length. This is weaker than it reads: the lengths
  are read from captures and not from the source, what each string is is not recorded, the
  headers stay parameters of the statements, and nothing gives a serialisation with which the
  message of a step is the strings of the Rust. So this difference is narrowed and not
  removed, and four others stand (prime sampling, the context sample, the digest handed to
  the ring switch, Fp64 sampling).
  **The context sample of the ring switch is in the games at that key.** The Rust ends the
  ring switch with a sample of 32 bytes, the context that the opening absorbs
  (`pcs/mod.rs:719-723`, called at `:445`, at common `2aba31a01`). The statements above are
  restated for a first stage with *spare blocks*, blocks of the game that no coin of the
  designed prover reads (the names have `Spare`, from
  [KeyPlainRomSpare](KeyPlainRomSpare.lean) up to
  [ComposedFirstUpperSpare](../TraceRefinement/Internal/ComposedFirstUpperSpare.lean)), with
  the spare blocks and the sites of the step list as parameters, and the same constants. At
  the record `Recovery.keySwitchContext` ([KeySwitchContext](KeySwitchContext.lean)), one
  spare block after the last round of the step list and sites with a sample of 32 bytes at
  the end of the ring-switch chain, the opening chain absorbs the bytes of that sample as its
  context. The numbers at that record, next to those without the sample: `604` blocks of
  streams of the step list for `603`; the hypothesis `R₀.nh + 604 ≤ 2 ^ 16` for
  `R₀.nh + 603 ≤ 2 ^ 16`
  (`Recovery.keySwitchKey_firstUpperContext_profile_rom_chk_finite_security`); three more
  blocks of the transcript oracle in an attempt, under the same bound on the blocks; and the
  same bounds, `1 / 2 ^ 152` for zero knowledge and, for one publication
  (`Fixed.keySwitchKey_rustContext_publication_finite_security_of_satisfies` and the form at
  the exact check,
  [ComposedRustContext](../TraceRefinement/Internal/ComposedRustContext.lean)),
  `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` and `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152`.
  On four captures the instance `rust-context` of the layout measurement matches the sample;
  on one of them (KS, tape 1) the events of the run alone were checked to be those of prime
  sampling. What this does not give: that
  the spare block is the block of the new site is by the order of two lists and by no lemma;
  the statements with `Enc` are kept and are not proved from those with `Spare`; four of
  the listed differences remain (prime sampling, the digest handed to the ring switch, Fp64
  sampling, and the absorbs that are not messages, narrowed to lengths as above), and the
  search caps are the model's, so `Matches` stays false there for a byte prover that follows
  the Rust.
  **The first opening of the Rust after #1511 is in the games at that key.** The two
  publication statements at the context record are stated again at `rustRowsOpeningEntries`,
  the opened rows as one string and nothing else
  (`Fixed.keySwitchKey_rustRowsContext_publication_finite_security_of_satisfies` and the form
  at the exact check), with the same bounds; they are at the profile without the flag, so their
  games are the protocol before #1474 with the first opening after #1511. At the flag,
  `Recovery.keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security` has the
  success-only hashed bound `1 / 2 ^ 152` at the context sample and these entries, for one
  attempt. **The differences at KS that remain, at `main`**, where four are those of the
  transcript (prime sampling, Fp64 sampling by rejection, the digest handed to the ring switch,
  and the strings that are no message, narrowed to lengths at the framers of the context record
  and parameters at the flag): at the flag-on statement, these four and the search caps (the
  two evaluations of the product trees are no longer one: the rounds of the step list send
  the weight `l_M(ρ)` times their record, which is the Rust's `(u, v)` by reading, where the
  model published and hashed `(u, v) / l_M(ρ)`; `Recovery.Decoder.sendMap`,
  `Recovery.Decoder.shown_evals` in [PointEvalsRounds](PointEvalsRounds.lean); this holds for
  the statements in the random-oracle model, which go through `Recovery.Decoder.rounds`, and
  not for the interactive capstones of [PointKeys](PointKeys.lean), which still publish the
  divided record); at the flag-off pair, these four, the product checks
  of #1474 (its games check them with sacrifices and commit 3,692 words where the key has
  3,665) and the search caps. The context sample is modelled, and the first opening's entries
  are the Rust's at these statements, by reading and below the cut at `2 ^ 64 - 1` bytes.
  **The digest handed to the ring switch is in the games of one flag-on statement.**
  `Recovery.keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security`
  ([PointKeysRomDigest](PointKeysRomDigest.lean)) is the flag-on statement above with a digest
  round at the end of the reduction chain (`Site.digest`: a round whose query is
  `Transcript.digestQuery` of the chain, `WStage.queryC_digest`) and a second spare block for
  it, within the same `1 / 2 ^ 152`, for one attempt. At that statement the digest is not a
  difference of the queries, and the ones that remain are prime sampling, Fp64 sampling by
  rejection, the strings that are no message (parameters there), and the search caps. What it
  does not give: after the
  round the chain of the model holds one `.sampled` entry that the transcript of the Rust
  lacks, which no later query reads (`keySwitchKeyPointDigest_last`; the Rust drops that
  transcript after the digest); the header that absorbs the digest is the parameter `hdr`;
  and no capture shows the round, since the recorder writes no event for a digest.
  **Every search cap at KS is the model's alone**:
  the Rust caps a search only at a key with compact opening work, a key with selections
  (`circuit/relation/mod.rs:1566`, `pcs/mod.rs:680-689` at `2e9acf38a`), which KS is not
  (its nonces are 8 bytes on the wire); JS2 is such a key. The instance `first-upper-point-rows`
  of the layout measurement is the shape of the games at the flag and these entries, without
  the context sample; on the KS capture of `2e9acf38a` the first opening has no difference
  there ([note](notes/layout-replay.md)).
  **Open: IronwoodJoinSplit with two inputs in that order.** Its pinned publication statements
  with the circuit side from the specification (`Fixed.joinSplit2_rust_publication_…`,
  [ComposedSatisfiesJs2](../TraceRefinement/Internal/ComposedSatisfiesJs2.lean)) are at the
  Pallas pad order of the Rust (`Recovery.joinSplit2OrderRealGameChk`,
  [KeyProfilesOrder](KeyProfilesOrder.lean)), and
  `Recovery.joinSplit2_firstUpper_profile_rom_chk_finite_security` is at the default pad order.
  So one publication of this profile in the order of the Rust needs four pieces: (1) the
  pad-order layer for the games of that order, as a zero-knowledge statement and a bound on the
  retries; (2) the bounds on one attempt at `RustDecoder.upperDecoder` for this geometry and
  its profile numbers, for the pruned check and for any `PublicCheck`; (3) the release
  statements; (4) the attempt and the publication statements, with the extra gate of this
  circuit. Estimated at two checkpoints of the size of the two that did it for the key switch
  authorization; piece (1) is not sized, since the pad-order layer has not been read against
  the games of that order.
  [Note](notes/message-before-search.md)
* **The round challenge of the Pallas gate.** The library has the reading of the Rust at ten
  zero-knowledge statements that end at a named model or profile, listed below. At one profile,
  key switch authorization, the retry policy is bounded at that reading too, for the pruned
  check and from a bound on the test of any `PublicCheck`, with the bounds on one attempt and on
  the stops of the step list that it is built from; the release and the publication statements
  of that profile in the order of the Rust are at that reading as well. The gate rounds have a
  coin code of their own. The decoder of every pinned endpoint reads it from 64 bytes, as
  before; a second decoder (`RustDecoder.upperDecoder`) reads it from 16 bytes, the low 126 bits
  times `2⁻¹²⁸`, as the Rust does for a round of degree at most `256`, which covers the seven
  profiles. At that decoder the library has the endpoint of the table model in both orders of
  message and search
  (`Recovery.recovery_model_rom_atFirst_work_upper_run_successOnly_finite_security`) and the
  Pallas endpoint of the Recovery key, with the bound of the pinned statement at one block fewer
  for each gate round. No hiding bound and no bound on the stops of the step list uses the
  number of values of the challenge; the library has no soundness statement for the gate. The
  key layer is proved for any codes of the decoder, and the seven measured profiles are stated
  at the second decoder as success-only zero knowledge, each with its count of samples of the
  step list (`603` for `614` at the key switch authorization, `701` for `716` at
  IronwoodJoinSplit with two inputs, and so on). The retry policy at key switch authorization is
  bounded there with the constant of the pinned statement, and one publication at that profile
  is compared with its simulator there, with the constants of the pinned statements. The layouts
  built from the sites of the Rust and, at the other six profiles, the completeness, the release
  and the publication theorems are not restated. [Note](notes/gate-round-challenge.md)
* **The differences from the Rust transcript are measured, not only read.** The layout of the
  key endpoints is evaluated (`LayoutReplay.shape`) and aligned with the events of captured
  proofs of KS and JS2 (`hinoki-check layout`, a report that accepts and rejects nothing). The
  comparison is of kinds and lengths, and of bytes for the first root and the context. In the
  order of the Rust and with the second decoder, which is the layout of the endpoint of each
  circuit in that order (`ksFirstUpper_layout`, `js2FirstUpper_layout`), every fixed string and
  sample of the model outside the first opening is matched in order by an event of the run of
  the same kind and length: 1185 events for KS and 1290 for JS2. A further 763 and 984 events
  are strings in places that the theorems leave free (headers and framings; the two strings with
  which the run frames the first opening fall there too), and are not compared. The remaining 24
  and 26 events of the run are samples of the loop of prime sampling beyond the three of the
  model, and the context sample, which the model does not have. The string in the role of the
  context of the opening is found by the bytes of that sample, so there only its place agrees.
  Four of the five domain labels of the model were older than the Rust's, which no list had;
  `Context.label` now has the labels of the Rust, and the mode fails if a label of a run is not
  the model's. The digest handed to the ring switch and the absorbs that are not messages are
  among the strings that are not compared. Agreement on four captures is not
  `MatchesPublication`. The publication statements of KS in the order of the Rust are at the
  measured shape (`ksFirstUpper_layout`); JS2 has none in that order. Two later instances of
  the measurement narrow this: at `rust` no event falls in a place (the strings have lengths
  read from captures), and at `rust-context` the model has the context sample, so that the
  events of the run alone are those of prime sampling, 23 and 22 for KS and 25 and 80 for
  JS2 on the four captures.
  [Note](notes/layout-replay.md)
* **Two gaps that no proof here can close**, which a final statement must name.
  *Randomness*: the byte prover receives the model's uniform coins, while the Rust expands
  seeds with keyed BLAKE2 streams. *Relation*: the trace checker identifies the production
  relation only through the digest of its key.
* **One attempt.** The Rust has no rank check, so the bound pays for the probability that
  one reference attempt publishes nothing. At KS, against the exact check or the test of
  level 0, that is at most 2 / 10³⁰. At JS2 the proved bound is 101 / 10⁶; only a proof of
  `ExactCoverageRare` with small pₛ + η would make it small. Agreement remains a premise.
* **Five profiles without a capture.** OrchardRecovery, SaplingRecovery, IronwoodJoinSplit
  5×5, the Orchard key switch and the key switch validity rest on the key probe. The first
  three have no release or composed theorem of their own. The Orchard key switch and the key
  switch validity have the release theorem of the model games, with agreement as a premise,
  and no composed theorem.
  The profile of each was measured on one build and its searches on one honest proof; the
  order of its step sites was compared with that proof for the searches only, by a script.
  The trace checker was never run at blocks of 256 words.
* **Keys outside the seven profiles.** The Bonsai payments 2×2 and 5×5
  have [conditions and bounds only](#openings-with-16-lanes-at-level-1): no game, ROM bound,
  release theorem, profile or capture. For the temporary products of the two payments the
  library has a [step list with layers](TemporaryProducts.lean), hiding given the check for it
  under `Temporary.Obligations` and a unit word of the query, and the
  [algebra of one level](TemporaryTable.lean). It has no replay, no claim chain and no prover
  model with layers, so the obligations, which include the final claim, are proved only for a
  degenerate model that sends zeros. That the list is the Rust's order is a reading of
  `a71b2fe4` ([note](notes/temporary-products.md)). Six of the seven profiles are the keys
  that compile with three folds at level 1 (8 lanes), by a reading of the key types at common
  `a71b2fe4`; the seventh is the one key with four folds that has no temporary products.
* **Rust execution.** It is reached only through the trace checker, on captures of JS2 and
  KS, with a trusted recorder. In the opening the Rust rejects a zero only at the four
  first-level folds.
  The model rejects every zero fold challenge and batching scalar and caps its searches.
* **Concrete hashes.** The ROM theorems bound games with ideal oracles. A claim about
  concrete BLAKE2s or end-to-end Orchard privacy needs further results.
* **An unsalted second tree.** Every random-oracle game here hashes the second Merkle tree with
  salts. For a placement with no block-pad block (KS), the interactive model has the statement
  without them: the view with the columns of the second tree at all positions in the clear has
  the law of a simulator without witness
  (`Recovery.keySwitch_bare_successOnly_checked_hvzk_capstone`, `FoldedKeySwitch.lean`, for the
  pruned check of the existing theorems; the variant without `checked` retries on the test of
  level 0), from coverage with the whole folded message in the view
  (`Release.keySwitch_foldedCoverageRare`: `57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`, every pattern
  of positions), and a closed column of the first tree keeps its guess bound given that view
  (`FoldedLeaf.lean`). The coins there are drawn, not hashed: a game in the random-oracle model
  without those salts is not defined, and its bound is not proved. In the hashed protocol the
  second root must be hard to find before it is sent; that statement is open
  ([note](notes/second-tree-salt.md) §8.1), so this does not yet justify removing the salts.
  At JS2 and the other block-pad keys a [study](notes/second-tree-salt.md) only measures
  enough entropy in the closed leaves. That study ran JS2 and KS and says nothing of the
  Orchard key switch or of the key switch validity; both have block-pad blocks, so the
  theorems for KS do not apply there either.

[Premise ledger](../TraceRefinement/STATUS.md) · [Prover handoff](PROVER-REFINEMENT.md)

## Earlier designs

The original tutorial developed the ideal-prefix and two-call opening
argument on an earlier Recovery geometry. The 2¹⁵-word, two-salted-tree
theorem preserves that stage. The seven profile statements use a fixed
placement without a public seed, a 3,072-word pad region, a zero suffix and
an unsalted first tree. The tutorial and design notes explain how the
construction evolved. [Tutorial](simulator.typ) · [Earlier Recovery theorem](RecoveryFinal.lean) · [Design notes](notes/README.md)

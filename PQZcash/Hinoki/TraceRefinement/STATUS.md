# Hinoki trace coverage and theorem premises

The release quantifies over accepted decoded records. A successful native run
is an evaluation of that predicate. It does not create a kernel theorem about
the contents of a directory. The recorder is a separate Rust program with its
own provenance and synthetic inputs.

## Identities and geometry

The recorder is pinned to [Common `2e9acf38a`](https://github.com/zakura-core/common/commit/2e9acf38ad5385820af123b284ded865e596f3e2).
For synthetic case 1 and tape 1 the serial recorder produces a 58,164-byte
JS2 proof and a 54,502-byte KS authorization proof. Each matches the same
production recipe run with recording disabled.
The key probes behind the five ZK profiles without a capture ran at `a71b2fe4` (#1431)
and were not repeated at this pin.

[PR #100](https://github.com/zcash/pqzcash/pull/100) adds the [model](../ZK/PLAN.md)
and the results connecting it to [the checker in #140](https://github.com/zcash/pqzcash/pull/140).
See the [prover handoff](../ZK/PROVER-REFINEMENT.md) for the outstanding assumptions.

The earlier verifier reader at `7dc1a629` uses different hashing. The new
[section derivation](../Spec/Keygen/Preprocess.lean) reconstructs the personalized
64 KiB chunks, section order, placement, instance shape, relation digest,
key digest and independent Orchard pin. It checks the six-byte frame separately.

| Quantity | JS2 | KS authorization |
| --- | ---: | ---: |
| Field bits | 3,792,238 | 357,139 |
| Rows log, grid log, binary start | 16, 22, 2,168,353 | 14, 20, 189,084 |
| Equation log, degree, gate rounds | 15, 5, 15 | 11, 2, 11 |
| Pallas factor groups | 2, 3, 4, 5, 3 | 2 |
| Column bits, folds, fold bits | 58, 74, 80 | 55, 32, 78 |
| Binary gate log, product log, temporary layers | 21, 21, 0 | 18, 17, 0 |
| Witness words, binary masks including trace packing | 30,049 + 838 | 2,941 + 724 |
| Active, commitment size, occupied | 30,887 / 65,536 / 34,048 | 3,665 / 8,192 / 6,784 |
| Occupied blocks of 128, payload start | 266 / 3,161 | 53 / 3,119 |
| Live draws, copy groups | 2,082 / 690 | 1,624 / 232 |
| Frame in decimal | 240 18 4 118 3 56 | 237 13 4 84 3 55 |
| Positions, queries, binding samples at level 0 | 262,144 / 32 / 2 | 8,192 / 54 / 2 |
| Positions, queries, binding samples at level 1 | 131,072 / 25 / 2 | 8,192 / 32 / 2 |
| DEEP counts by fold | 3 3 3 3 / 3 2 2 | 3 3 3 3 / 2 2 2 |
| Fold, batch, query bits | 15 13 18 / 15 9 18 | 13 10 13 / 12 9 13 |
| Disclosed words | 1,009 | 1,195 |

[accepted_policy](Internal/ZK.lean) connects preprocessing acceptance to the
opening comparison for both keys. [accepted_profile](Internal/ZK.lean) connects
it to the profile, pad offsets and logical length for KS only, at the profile
with the product-tree layers checked at one point (#1474): 2,941 + 724 = 3,665
words, with 594 mask words where the model without the point has 621. For JS2
it is not stated. Its twelve Pallas products are also checked at one point,
which no model has yet: the key has 144 Pallas pad words where the model has
143, so the last two pad offsets differ, and 30,887 active words where the
model has 30,918 (30,887 with the layers at one point and the Pallas products
as before, a hybrid of the two protocols). The parameter for unused committed
random bits remains free.
[Placement](../Spec/Keygen/FixedMask.lean) constructs every copy triple and
live source index, with no public seed. KS uses the same 53-block opening throughout.
[Accepted KS room](Internal/ZK.lean) connects the recorded policy to the model
geometry, all 18 work widths and the grouped room proof at the recorded tree
sizes. The right-aligned payload starts at 3,119, with 47 filler words after
the reserve. [Measured](Internal/Measured.lean) uses that same family for
[packed words](Internal/Packed.lean), where XOR implements F128 addition.

[Accepted JS2 room](Internal/ZK.lean) connects the same quantities for JS2.
The real and simulated games use 1,009 disclosures, including the two pins.
The three stages use 35, 66 and 119 squeezes. The 18 work widths give an
upper bound of 130,811,017 blocks at the full prefix budget.

### Keys without a capture

The recorder produces captures of JS2 and KS authorization only. Five other modeled
profiles have none: OrchardRecovery, SaplingRecovery, IronwoodJoinSplit 5×5, the
Orchard key switch (`KeySwitchOrchardKey`) and the key switch validity
(`KeySwitchValidityKey`). Nothing in this directory is checked on an
execution of these keys, and no premise of the ledger below is proved or checked for them.
[ZK](Internal/ZK.lean), [ZKKeySwitchOrchard](Internal/ZKKeySwitchOrchard.lean),
[ZKWide](Internal/ZKWide.lean) and [ZKKeySwitchValidity](Internal/ZKKeySwitchValidity.lean)
evaluate the Lean policy at data words that a key probe of common `a71b2fe4` measured, and
compare the result with the literals of the model. These are equalities between Lean
definitions.
For the Orchard key switch a second probe printed the profile of the relation, with the key
checked against its pinned digest by the Rust test that builds it, and the searches of one
honest proof: 125,201 active words, 1,003 occupied blocks, 37 / 28 queries, 1,851 disclosed
words, 395 compact and 44 circuit searches. The probe is a local patch that prints; no
checker read its output, and it is not a capture.

The key switch validity is the one modeled profile with four folds at level 1, so with
blocks of 256 words. Key probes of the same kind printed its numbers: 115,377 active words, 463
occupied blocks of 256, 37 / 28 queries, 1,543 disclosed words, 395 compact and 44 circuit
searches and 20 searches of the opening. The policy record for it is `policyLanes` with
four folds, which is `Spec.policy` at three folds by definition; that the Rust computes
this record at four folds is a reading. The checker of this directory was not run at
blocks of 256, and no capture of a key with four folds exists.

## Premise ledger

“Proved” means a general Lean statement. “Checked” means a concrete equation
evaluated by the checker on a supplied execution. An open premise cannot be
discharged by collecting more successful traces.

| Premise | JS2 | KS authorization |
| --- | --- | --- |
| Supplied compiled relation and key | Proved from checked sections, expansion and explicit profile | Proved at the same boundary |
| Compiler | Structural HAS1 comparison checked, lowering open | Structural HAS1 comparison checked, lowering open |
| Cm and data embedding | [Packed words](Internal/Packed.lean), [pad law](Internal/PadLaw.lean) and [dual extension](Internal/WeightLaw.lean) proved at the measured geometry | Same proofs using the 53-block model placement |
| Trace-packing basis | `DualBasis` proved at the Rust's basis, [RustBasis](../ZK/RustBasis.lean). The Lean specification of the Rust function returns it, [`traceBasis_eq`](../ZK/RustBasisSpec.lean). Specification against Rust is a reading | Same |
| M₀ | Concrete table and transition checks. Universal model instantiation open | Same, with one unbatched product |
| Src and compiled functions | Derived Pallas and binary projections, GKR factors, trace basis and ring weights checked. Agreement with arbitrary model challenges open | Same, with listed binary gates |
| Sat | Satisfying witness from input program checked. Orchard synthesis assumed | Same boundary |
| TableFacts | Open for all satisfying assignments | Open for all satisfying assignments |
| Limbs, gates and circuit | Named as one record, `JoinSplit2CircuitFacts`. Proved for no Hinoki circuit. [Reduced](../ZK/notes/relation-ast.md) to `checkRelation .js2 s e = .ok R`, `hcirc` and `hrel`; the first accepted by `hinoki-check relation` on one capture, and `BinaryHolds`, which gives `hcirc`, derived from `Spec.Satisfies` (`binaryHolds_of_satisfies`) and evaluated true by `hinoki-check holds` on one run; the field side (`hrel`) is derived for the gate `gateExtra`, which has the rows of the bit products and the selection (`gateSum_gateExtra`, `joinSplit2RelationFacts_of_holdsExtra`), from the equations with those terms (`PallasHoldsExtra`), which are derived from `Spec.Satisfies` (`pallasHoldsExtra_of_parse`) and were evaluated true on one run by `Relation.evalFieldExtra`. The two JS2 `_of_satisfies` bounds are stated with that gate ([ComposedSatisfiesJs2](Internal/ComposedSatisfiesJs2.lean)): they assume `checkRelation .js2 s e = .ok R`, `Spec.Satisfies`, the query budgets and `Matches`, and nothing about the optional section. Their model prover computes with the tables of `gateExtra`. That the tables of the prover of the specification for those rows are the tables of `gateExtra` is open (`ExtraTablesFromSpec`, about the readers of the specification); `hinoki-check tables` finds no difference between these two sets of tables on one run, at weights fixed by the checker, and does not look at the tables of the Rust prover. That the Rust prover builds the tables of the specification is by reading. The order of the rows of the gate is by reading, and the counts of the bound are those of the transcript of the model (716 samples in its step list), not of the Rust prover. The record is related to the specification one way only: what `parse` dropped or weakened is not caught, and the `index` of each gate and the `slot` of each product, by which the circuit of the bound is numbered, are by reading. `Matches` is false for a byte prover that follows the Rust transcript (last row). The sections are tied to the key digest by no theorem (`Spec.RelationOfKey`, open, would do it; `hinoki-check tie` tests on bundles the stronger statement with `Admissible` and `measure` in place of `Preprocesses`), and the maps from a statement and a witness to bytes are parameters ([note](../ZK/notes/relation-ast.md), §6, "The JS2 bounds from `Spec.Satisfies`") | Named as `KeySwitchKeyCircuitFacts`. Proved for no Hinoki circuit. [Reduced](../ZK/notes/relation-ast.md) to `checkRelation .ks s e = .ok R`, `R.plain` and `RelationModel.Holds`; the first two accepted by `hinoki-check relation` on one capture, the third evaluated true by `hinoki-check holds` on one run. The third is derived from the first two and `Spec.Satisfies` (`holds_of_satisfies`), so the `_of_satisfies` bounds do not assume it. `R.plain` follows from `s.optional.size = 0`, a test of the sections (`plain_of_optional_empty`). In those bounds the sections are tied to the key digest by no theorem (the statement that would, `Spec.RelationOfKey`, is open; `hinoki-check tie` tests on bundles the stronger statement with `Admissible` and `measure` in place of `Preprocesses`), the maps from a statement and a witness to the bytes of `Spec.Satisfies` are parameters, and `Matches` is false for a byte prover that follows the Rust transcript (last row) ([note](../ZK/notes/relation-ast.md), §6, "Three things") |
| Profile and ordered sites | Profile, tree sizes, opening geometry and BEEP widths agree with the JS2 model of the protocol before #1474 at the old key (30,047 witness words); at the pinned key they do not (`accepted_profile` is not stated for JS2, above). One-attempt bound proved at `joinSplit2RustOrder`. That this is the Rust's pad order is a reading | Profile, tree sizes, opening geometry and BEEP widths agree with the KS model at the profile with the product-tree layers checked at one point (`accepted_profile`, 3,665 words). The composed, release and publication bounds of this file are at the profile without it (3,692 words), the protocol before #1474; only the success-only hashed statements of `PointKeysRom*.lean` are at the flag. The Lean `rustOrder` is the order of the draws (`keySwitchKey_rustOrder`); that it is the Rust's order is a reading |
| Header and serializers | Length and header hypotheses of the model discharged for an empty header and strings cut below 2⁶⁴ bytes, [ReleaseInstances](../ZK/ReleaseInstances.lean). Concrete initialization and wire checked. [Normalized observation](Internal/Public.lean) proved. Model message grouping open | Same, with full-width reduction nonces |
| Byte equality, `Matches` | Open for every prover. False, by reading, for a prover that follows the Rust transcript, until the model transcript is reworked. The content of the messages is compared with the specification for no message; the specification has no prover function to state `Matches` for, and a byte prover is planned in this library and not built ([note](../ZK/notes/relation-ast.md), §9) | Same, except that three messages of the first stage are proved, for a record with no bit product and no selection: the tables that the prover of the specification reads are the tables of the gate of the record (`table_readGates_of_plain`, [RelationTablesPlain](../ZK/RelationTablesPlain.lean)), and the linear message, the coefficients of a round and the factors at the end of the Pallas gate sumcheck are, in the model, the casts of what the specification computes on the same grid, weights and challenges (`clearOf_readGates_of_plain`, [RelationMessagesPlain](../ZK/RelationMessagesPlain.lean)). That the program `PallasRun.rounds` passes these values on is by reading. The theorem is at the integers of the slots on the grid (`slotInts R grid`); the model prover of a bound computes with `slotVal 20 (data x w) (limbs R)`, and no lemma joins the two. The product operands and the sacrifice of that stage and every other message are sized in the note, §9, and stated in Lean nowhere |
| Oracle and randomness | Concrete BLAKE2s, seed expansion and successful searches checked. Uniform raw-tape restriction proved. Joint laws open | Same restriction proved at 53 blocks. Joint laws open |
| Good events and caps | Room and model retry bounds proved. Exact check: same one-attempt bound proved; retry bound only from a `CheckFailsRare` bound; `ExactCoverageRare` open (JS2 has block-pad blocks). Production control flow and search caps differ | Grouped room and degree bounds proved at 53 blocks. Exact check: `ExactCoverageRare` proved for every pattern of positions (`keySwitch_exactCoverageRare`), one-attempt bound 2 / 10³⁰ + 2 ROM (`keySwitchKey_release_exact_lanePads_finite_security`). Production has no public rank check or retry loop |
| Rust execution | Trusted recorder, native input and verifier report. Rust refinement open | Same |

That the grid and the instance which the Rust prover builds satisfy the specification
(`Spec.Satisfies`) is checked on captures only, by `hinoki-check bundle` and
`hinoki-check holds`. No theorem states it: in the bounds from `Spec.Satisfies` the maps
from a statement and a witness to those bytes are parameters.

The v3 key binds the upper-limb Pallas challenge format. The grouped BitZ
announcements and the digest handed to the ring switch are checked on the
actual transcript. Terminal rows, siblings and salts are capture-only data.
The model still needs a proof relating its ideal sampling and framing to
these observations, including the distribution of upper-limb challenges.

## One-attempt comparison

Every composed, release and publication bound of this section is at the profile
without the flag `Profile.pointwise`, so it describes the protocol before #1474:
at KS 3,692 words and 603 or 604 samples of the step list, where the pinned key
has 3,665. At KS the statements at the flag are the success-only hashed ones of
`PointKeysRom.lean` and `PointKeysRomSpare.lean`; none of them is a release,
publication or composed statement. JS2 and the other keys with twelve Pallas
products batch those products at one point at `2e9acf38a`, which no model has.

[Publication](Internal/Publication.lean) shows that the length-one seeded
game has the law of the fixed observer program run with the model's state,
an independent salt seed and lazy random oracles. [SharedOracle](../ZK/SharedOracle.lean)
couples two such programs on the same tables. If the proposed prover meets
`MatchesPublication` on every checked success, the observers meet the
agreement premise of [Release.simulation](../ZK/Release.lean). The proof
charges all checked rejections, including the public rank test. The resulting
[conditional bounds](../ZK/PLAN.md#start-with-one-publication) are loose.

[Composed](Internal/Composed.lean) composes these steps into one statement per
profile, for the pruned check. [ComposedCheck](Internal/ComposedCheck.lean) covers
any `PublicCheck` and the exact check. With the fixed choices of
[ReleaseInstances](../ZK/ReleaseInstances.lean) the remaining premises are a
circuit record, a witness in the relation, the observer's query budgets and
`Matches`. No Hinoki circuit has a proof of the record, and no prover has a
proof of `Matches`; for a prover that follows the Rust transcript `Matches` is
false, by reading, as the transcript of the model stands. The `_of_satisfies`
bounds that replace the record by the satisfaction predicate of the
specification exist at JS2 and KS only; for the five other profiles (JS5,
OrchardRecovery, SaplingRecovery, the Orchard key switch, key switch validity)
there is nothing of that kind. The statements that contain `exact_coverage` assume
`ExactCoverageRare` as well, which is open at JS2. The `rare_chk` statements also
assume a bound `CheckFailsRare`, and the `exact_coverage` statements a bound pₛ on
the excluded position patterns. At KS
[ComposedFree](Internal/ComposedFree.lean) states the publication bound
2 / 10³⁰ + 2⁻¹⁵¹ against the exact check without either, from
`keySwitch_exact_checkFailsRare_lanePads` (the test of level 0 at KS, whose
coverage proof also gives `keySwitch_exactCoverageRare`); its other premises are
the same.

[ComposedFirstUpper](Internal/ComposedFirstUpper.lean) states the two KS
bounds again, 2601 / 10⁴ + 2⁻¹⁵¹ for the pruned check and 2 / 10³⁰ + 2⁻¹⁵¹
for the exact check, for the model games with the message absorbed before the
nonce search and the round challenge of the Pallas gate read from 16 bytes.
Their layout is the shape `first-upper` that the layout replay compares with
captures. The replay compares kinds and lengths only, on four captures, and is
no evidence for `Matches`. `Matches` is still a premise, and still false for a
prover that follows the Rust transcript: prime sampling, the context sample,
the framing of the first opening, the digest handed to the ring switch, Fp64
sampling and the absorbs that are not messages differ. The framers and the
headers of the model are parameters of these statements, and none that gives
the strings of the Rust is written. The caps of the searches are the model's.
The same file states both bounds for any entries that the first opening adds
to the transcript (the names with `Enc`); the statements above are the case of
one string for each element. The entries `rustOpeningEntries`, the rows as one
string and the siblings as one, are the framing of the Rust before #1511; at
`2e9acf38a` the Rust absorbs the rows alone (`pcs/beep/mod.rs:1143`, `:1849`),
which is `rustRowsOpeningEntries`. So at `rustOpeningEntries` the framing of
the first opening is still a difference, and at `rustRowsOpeningEntries` it is
not. Nothing says that the Rust prover absorbs either list of entries.
[ComposedRustStrings](Internal/ComposedRustStrings.lean) states both bounds
once more at framers that cut each message into strings of the lengths that
captures of the Rust prover have at that step. The lengths are read from
captures and not from the Rust source, the headers stay parameters, and
nothing gives the strings themselves, so the absorbs that are not messages
are matched by length on four captures and still differ as a premise.
[ComposedRustContext](Internal/ComposedRustContext.lean) states both bounds
at those framers for games whose ring-switch chain ends with a sample of 32
bytes, which the opening chain absorbs as its context, as the Rust transcript
has it. The block of that sample is a block of the game that no coin of the
designed prover reads; the bounds do not move. With it the context sample is
not a difference, by reading both sources and by a comparison of kinds and
lengths on four captures. The same file states both bounds at the entries
`rustRowsOpeningEntries` (`keySwitchKey_rustRowsContext_publication_…`), and
`keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security`
([PointKeysRomSpare](../ZK/PointKeysRomSpare.lean)) has the success-only
hashed bound `1 / 2 ^ 152` at the flag, the context sample and these entries,
for one attempt. Four differences of the transcript remain at both (prime
sampling, Fp64 sampling, the digest handed to the ring switch, and the absorbs
that are not messages, matched by length only at the framers of
`ComposedRustContext` and parameters at the flag), and the search caps, which at
KS are the model's alone. At the flag-on statements the two evaluations of the
product trees are no longer a difference: the rounds of the step list send the
weight `l_M(ρ)` times their record, the Rust's `(u, v)` by reading, where the
model published and hashed `(u, v) / l_M(ρ)` (`Recovery.Decoder.sendMap`;
`Recovery.Decoder.shown_evals` in
[PointEvalsRounds](../ZK/PointEvalsRounds.lean)). This is so for the statements
in the random-oracle model, which go through `Recovery.Decoder.rounds`; the
interactive capstones of [PointKeys](../ZK/PointKeys.lean) still publish the
divided record. The flag-off pair checks the products of #1474 with
sacrifices (3,692 words for the key's 3,665), a combination that no pin of the
Rust has. One more flag-on statement,
`keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security`
([PointKeysRomDigest](../ZK/PointKeysRomDigest.lean)), has a round that asks
the digest of the reduction transcript, which the ring switch absorbs, with
the same bound for one attempt. At that statement the digest is not a
difference of the queries; prime sampling, Fp64 sampling, the absorbs that are
not messages and the search caps remain.
After that round the chain of the model holds one sampled entry that the Rust
transcript lacks and that no later query reads
(`keySwitchKeyPointDigest_last`). `Matches` is still a premise and still false
for a prover that follows the Rust transcript.

If the caller retries after an error, [ReleaseRetries](../ZK/ReleaseRetries.lean)
answers with one corollary, `Release.retries`: `k` independent attempts of any
one-attempt statement, the caller's view holding every error and the first proof, cost
`k` times its bound (`k / 2 ^ 152` at the flag-on KS statement above); each attempt
has its own oracle and observer, and attempts on one oracle with an observer that
sees the errors have no statement.

`capture_bytes` proves one byte equality given acceptance, model steps and
alignment. It imposes no concrete BLAKE2s condition on arbitrary oracle
tables. The universal byte equality and the correspondence between Rust
randomness and the model draws remain open.

## The implementation boundary of the byte prover

A byte prover is planned in this library and not built ([note](../ZK/notes/relation-ast.md),
§9): an oracle computation from the arithmetic and the serialization of the
specification, with a transcript of its own in the order of the Rust, and with
`Matches` to be proved for it at the key switch authorization. That the chains
of the model hash what its transcript hashes is then half of that theorem, not
a convention ([contract](../ZK/notes/byte-prover-contract.md)). `Matches` is
proved for no byte prover.

What exists of it: the programs over a transcript state that both halves are
to be compared with, and their run on a table
([TranscriptScript](../ZK/TranscriptScript.lean)); and, for two kinds of step
of the chain machine of the model, that a step is one operation of the
transcript on every table: a sample of at most 64 bytes and a search of the
circuit proof ([TranscriptScriptChain](../ZK/TranscriptScriptChain.lean),
`WStage.sample_of_coin`, `WStage.sample_of_coin_two`,
`WStage.circuitGrind_of_work`, `WStage.round_of_work_coin`). These take as a
hypothesis that the blocks of the rounds of one chain are the answers of the
table to the queries of that chain (a stage has several chains, each with its
context, gate and header). No lemma covers a search that reached its cap.

For one chain of one stage the hypotheses are derived from a run of the model
and the steps are composed
([TranscriptScriptSegment](../ZK/TranscriptScriptSegment.lean),
[ComposedFirstUpperScript](Internal/ComposedFirstUpperScript.lean)): on every
table on which the model attempt of the games at key switch authorization in the
order of the Rust runs its three stages, the script of a first part of the
circuit chain, run on that table from the transcript of the chain with its
header, does not fail and has the steps that the blocks of the first stage give
the chain (`keySwitchKeyFirstUpperEncAttempt_circuit_script`; all 119 sites of
the chain are covered, the first 53 are the Pallas stage). The script absorbs
what the framer of the layout gives at the messages of the model prover; that
these and the header are the strings of the Rust is not stated. The other four
chains of the first stage, the second and the third stage are not covered, and
no byte prover uses any of this.

When the theorem exists, three things stay outside it, and each is an
assumption or a reading:

1. **The hash.** The theorem is for an oracle: equal bytes on every table. That
   BLAKE2s, in the domains and the transcript construction of the Rust, may
   stand for the oracle is an assumption. No statement relates a table to
   BLAKE2s. That the operations of `ZK.Transcript` at the table of the concrete
   BLAKE2s (`ZK.blake2sTable`, [Blake2sTable](../ZK/Blake2sTable.lean)) are the
   transcript of the Rust is tested on the captures of both keys at common
   `2e9acf38a`, not proved. The test is `hinoki-transcript --key KEY --run RUN`
   ([Check/Transcript](Check/Transcript.lean)), an executable of its own that CI
   does not build (`lake build hinoki-transcript`). It replays the five transcripts
   of the prover through `ZK.Script` at that table, starting each at the context
   of its recorded domain label. It compares every sample with the recorded
   bytes and runs every search with the cap one past the recorded nonce,
   comparing the nonce that it finds. It also looks for the digest of the
   reduction transcript among the strings that the ring switch absorbs. KS:
   1,923 events, 842 samples, 338 searches; JS2: 2,201 events, 852 samples,
   399 searches; 0 differences on both, and both digests found. This is a test
   on two runs: it says nothing about another run or another key. It does not
   replay the leaves, the nodes or the salts of the table, nor the verifier's
   transcripts, which `Spec.checkEvents` checks are the prover's byte for byte.
2. **The randomness.** The coins are the typed coins of the model, with exact
   uniform laws. The Rust draws bytes from a generator and derives the pads from
   a seed: an expansion by a hash, 64 bytes reduced modulo the Pallas base field
   for a Pallas word, rejection for a pair of Fp64, 16 bytes for a binary word,
   a product pad from two others. That this gives the laws of the model is an
   assumption. For 64 bytes modulo the field it is false as an equality of
   laws, and no bound has a term for the distance. The order and the number of
   draws when a sample is redrawn belong here.
3. **The execution.** That the Rust prover computes the byte prover is by
   reading. The evidence planned is an executable beside `hinoki-transcript`
   that runs the byte prover at BLAKE2s on the coins of a capture and compares with the captured
   proof bytes. A capture records the tape of the capture driver, from which the
   specification derives every seed and pad, so the comparison can cover every
   byte of the proof on the pinned captures. It covers the driver's tape only:
   the output of the production generator is compared by nothing. It says
   nothing on another table.

The caps are a difference of their own, next to those of the transcript (at
the context record and the entries `rustRowsOpeningEntries` four: prime
sampling, the digest handed to the ring switch, Fp64 sampling, the absorbs that
are not messages; elsewhere also the context sample and the framing of the
first opening):

* The production prover has no cap where the byte prover has one: the search of
  the circuit proof (`proof/reductions/sumcheck.rs:91`), the search of the
  transcript over the `2 ^ 64` nonces of a `u64` (`transcript/mod.rs:167`), the
  loop of an Fp64 sample (`fp64_field.rs:137`) and the loop of a prime
  (`pcs/bitz/prime_fingerprints.rs:17`), read at `2aba31a01`. The searches of
  the challenges of an `Exchange` have a cap in the Rust only at a key with
  compact opening work, a key with selections
  (`Relation::compact_opening_work`, `circuit/relation/mod.rs:1566` at
  `2e9acf38a`): there the nonce is written in 2 bytes and the prover returns
  nothing if it does not fit (`pcs/mod.rs:680-689` at `2e9acf38a`,
  `:671-674` at `2aba31a01`). JS2 is such a key; KS authorization is not: its
  nonces are 8 bytes on the wire and it absorbs no label `compact opening work
  v1`. So at KS every search cap is the model's alone, a difference, including
  the cap `2 ^ 16` of the model on the searches that it calls those of the
  compact proof (300 at the profile without the flag, 286 with it).
* The caps of the byte prover are its arguments, and every theorem about it is
  for every cap.
* The byte prover with caps is the production prover on every run in which no
  search and no loop needs more tries than its cap. This is by reading. On
  another run the production prover publishes and the byte prover does not, and
  no statement is about what is published.
* What is proved of the probability of a cap is about the model, not about a
  run of a byte prover on a random table. `weave_dead_prob_le`: for one stage
  and any blocks of its `coin` rounds, over a uniform tape for its searches,
  the stage ends at a cap with probability at most the sum over its searches of
  the probability that `cap` uniform answers are all refused (`overflowBound`).
  `search_overflow_prob_le`: the sum of these over the three stages is at most
  `cb.length / 2 ^ 184 + (nb + nc) / 2 ^ m`, the first term for the searches of
  the model's compact proof at the cap `2 ^ 16` and the second for the caps of
  the model on the others; at KS all of these caps are the model's. For the two
  loops nothing is bounded by a theorem, and the games have no such loop yet;
  the redraw step planned for the games will give the terms (below `2 ^ (-57)`
  for each Fp64 draw, a density of at least `1 / 49` for the primes).

## Exact limits

* [Assembly](../Spec/Keygen/Assembly.lean) checks HAS1 syntax, dimensions, fixed
  dictionaries, lookups, permutations, delegated cells and binding candidates.
  Row specialization, alias resolution, advice elimination and reverse maps,
  inlining, product factoring, lookup conversion, assignment program generation,
  slot allocation, gate generation, separated placement synthesis and fallback
  recompilation have no compiler proof. Placement and expanded gates are
  validated as supplied inputs. [The allocation check](../Spec/Keygen/Intervals.lean)
  derives the union of the field views, the bound region, the word-addition extent,
  row rounding and the binary-only suffix. It reconciles the wire intervals in
  both binding lists. No high-level transaction semantics are claimed.
* The success predicate checks one attempt. It rejects malformed records and
  unsupported paths. It does not classify failed witness construction, fatal
  errors or exhausted callers. The production recipes do not retry. [Capacity](Internal/Policy.lean)
  reserves 16 words at key construction. Each first-level BEEP fold rejects a
  zero challenge. The second level has no such guard. Circuit work uses u64 nonces.
  Only JS2 encodes the BitZ and ring-switch work nonces in two bytes. Concrete prime
  rejection and fp64 rejection sampling are checked. Controlled tests exercise
  coordinate redraws, exhaustion, the zero guard, omitted lanes and the first
  valid nonce rule. Scripted failure captures are open.
* [Fixed effects](Internal/Fixed.lean) proves ordered queries and the three
  stages of one `honestTry₃` for `plainLayoutProver` under one set of oracle
  functions. It characterizes success in both directions. [Attempts](Internal/Attempts.lean)
  proves that `honestLoop₃` keeps the first successful result and all queries
  through that attempt. It exhausts exactly when every model attempt fails.
  [Seeded](Internal/Seeded.lean) shows the salt queries in order and specializes
  the fixed execution to the `workProver₃` of `keyPlainRealGame` with its decoder,
  column code, stop rules and default shadow tapes. The observer before the
  attempt and the observer of its public bytes use the same oracle tables.
  Applying `key_observation` still requires the model inputs, a proof of
  `Steps` and an `Aligned` public grouping. The normalized proof carries the
  derived omitted lane in message metadata and the original rows. The encoder
  removes that metadata and lane for the wire. Grouping cannot replace roots,
  rows, siblings or salts. No equality with the model's raw search messages
  is asserted. [RecoverySites](../ZK/RecoverySites.lean) documents differences
  in work ordering, context squeezes, caps, headers and rejections. The model
  also treats cell-binding weights and salt generation differently.
* No command establishes recorder completeness, the relation-to-Orchard
  correspondence, a joint implementation and model oracle law, uniformity
  of a seeded stream or an implementation ZK bound. The theorem uses the Lean
  primitive implementations. Native evaluations also trust code generation,
  the runtime and directory loader. Transport hashes support reproducibility only.

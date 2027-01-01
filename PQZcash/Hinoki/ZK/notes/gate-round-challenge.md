# The round challenge of the Pallas gate

The Rust prover reads the challenge of a round of the Pallas gate sumcheck from a sample of 16
bytes. The model of the pinned theorems reads it from a sample of 64 bytes, as every other
Pallas challenge. This is one of the differences that make `Matches` false for the model
([What is not proved](../PLAN.md#what-is-not-proved)). This note says what the library proves
with the Rust's reading, and what it does not. The
[note on the message before the search](message-before-search.md) has the list of all the
differences.

## What the Rust does

In a round of the gate the prover sends the masked coefficients, searches for the nonce of the
round, and then draws the challenge
(`proof/reductions/pallas_gate_sumcheck/mod.rs:432-446`, at `2b8f971e4`). For a round of degree
at most `256` the challenge is `grind_upper_limb` (`proof/reductions/masked_pallas.rs:243-258`):
16 sampled bytes, read as two little-endian words `lo` and `hi`, and
`Fp::from_upper_limbs(lo, hi)`. That function of `pasta_curves` keeps the low 62 bits of `hi`
and writes the two words to the upper limbs of the Montgomery form. So the challenge is the
integer of the low 126 bits of the sample, times `2⁻¹²⁸`. It takes `2 ^ 126` values.

The Rust cites Dao, Biswas, Eagen, Milson, Papini and Thaler
([ePrint 2026/762](https://eprint.iacr.org/2026/762), Section 5) for this set of challenges,
at `grind_upper_limb` (`proof/reductions/masked_pallas.rs:236-237`) and at
`Fp::from_upper_limbs` (`crates/pasta_curves/src/fields/fp.rs:488-493` of the same repository).
The second comment says that the set is an injective uniform subset of size `2 ^ 126`. The
library uses nothing of the paper beyond what these comments state.

The bound `256` is `1 << (UPPER_LIMB_BITS + WORK_BITS - 128)` with `UPPER_LIMB_BITS = 126` and
`WORK_BITS = 10`. Above it the Rust draws the challenge from 64 bytes, as every other Pallas
challenge. No other challenge of the proof uses the short form. The comment of the Rust gives
the reason for the bound (`proof/reductions/pallas_gate_sumcheck/mod.rs:29-35`): a round of
degree `d` errs on at most `d / 2 ^ 126` of the challenges and an attempt costs
`2 ^ WORK_BITS` hashes, so the round stays within `2 ^ -128` only while
`d ≤ 2 ^ (WORK_BITS - 2)`.

The executable specification has the same value
(`upperLimbChallenge`, [PallasSumcheck](../../Spec/Prover/PallasSumcheck.lean)).

## One coin code, two decoders

A decoder (`Recovery.Decoder`, [RecoveryRom](../RecoveryRom.lean)) says from how many samples
a coin is read and how. It decides both by the coin code of the step alone. The gate rounds
have a code of their own, `CoinCode.pallasGate`, whose coins are those of `pallas`
([Prefix](../Prefix.lean)). The other Pallas challenges have the code `pallas`, five steps
among them with one challenge as a round of the gate has, and the Rust reads those from 64
bytes.

**The decoder of the pinned endpoints** is `RustDecoder.rustDecoder`
([RustDecoder](../RustDecoder.lean)). It reads a coin of the code `pallasGate` exactly as one
of the code `pallas`: two blocks, and the reduction of their 64 bytes (`rustCnt_pallasGate`,
`rustDec_pallasGate`, `rustDecoder_laws_pallasGate`). Every pinned statement keeps its text,
and the game that it names is the game that it named before the code was split.

**The decoder with the Rust's reading** is `RustDecoder.upperDecoder`
([RustDecoderUpper](../RustDecoderUpper.lean)). It is `rustDecoder` except at the code
`pallasGate`: one block for each challenge, and the challenge
`BlockField.pallasUpperOfBlock` of its first 16 bytes. The laws of the header coins and of
every other coin, and the frame of the opening, are those of `rustDecoder`
(`upperDecoder_laws_header`, `upperDecoder_laws_coin`, `upperDecoder_frame`). The round
challenge has the law `BlockField.upperLimbLaw`, a uniform integer below `2 ^ 126` times
`2⁻¹²⁸` (`upperDecoder_laws_pallasGate_one`).

`upperDecoder` reads the short challenge at every profile. The Rust does so when the degree of
the round is at most `256`. The seven profiles of the keys and the profile of Recovery have
the degrees `5` and `2` (`Recovery.keyProfiles_degree_le`,
[RecoveryRomUpper](../RecoveryRomUpper.lean)), so no modelled key has a round above the bound.

## What holds with the Rust's reading

Three endpoints of Recovery are stated for any decoder: the table model with proofs of work,
the table model with the message before the search, and the Recovery key with the Pallas side
modelled. The library has each of them at `upperDecoder`
([RecoveryRomUpper](../RecoveryRomUpper.lean)):

* `Recovery.recovery_model_rom_full_work_upper_run_successOnly_finite_security`: the endpoint
  of the table model with proofs of work;
* `Recovery.recovery_model_rom_atFirst_work_upper_run_successOnly_finite_security`: the same
  with the message absorbed before the search, so with both orders of the Rust;
* `Recovery.recovery_key_pallas_rom_full_work_upper_run_successOnly_finite_security`: the
  endpoint at the Recovery key with the Pallas side modelled, where the facts of the table
  model are theorems and no hypothesis is about a reachable state.

The bound of each is the bound of its statement at `rustDecoder`, as a formula. It has no term
for the law of a coin of the step list. It is taken at the numbers of blocks of this decoder:
the step list has one sample fewer for each round of the gate
(`nRounds_upperCnt_schedule`, for every profile). IronwoodJoinSplit with two inputs has `701`
samples for `716`, and the key switch authorization `603` for `614`
(`Recovery.joinSplit2_upper_nRounds`, `Recovery.keySwitchKey_upper_nRounds`, and one theorem
for each other profile).

Seven more statements end at a profile. The key games, their two inputs and the closed form of
their distance are proved for any codes of the decoder (`RustDecoder.codedDecoder`;
`upperDecoder` is the case `upperCnt`, `upperDec`), so the zero-knowledge statement at a key
holds for any codes, with the same bound ([KeyOpeningRomPlain](../KeyOpeningRomPlain.lean),
`key_rom_successOnlyAt_chk_finite_security`). It is parametric, not free of the decoder: the
facts on the table model are a hypothesis at the laws of the decoder with these codes, and only
the form with the check of a `PublicCheck` is stated. The seven measured profiles are stated at
`upperDecoder`, with the message before the search: the key switch authorization
(`keySwitchKey_firstUpper_profile_rom_chk_finite_security`,
[KeyRomFirstUpper](../KeyRomFirstUpper.lean)), within `1 / 2 ^ 152`, for a step list of `603`
samples where the pinned one has `614`; and the other six
([KeyRomFirstUpperProfiles](../KeyRomFirstUpperProfiles.lean)), within `1 / 2 ^ 149`, as
instances of one statement generic in the profile
(`key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security`). Each number is that of
the pinned statement of its profile. The counts of samples are `701` for `716`
(IronwoodJoinSplit with two inputs), `717` for `732` (OrchardRecovery), `703` for `720`
(SaplingRecovery), `747` for `764` (IronwoodJoinSplit with five inputs) and `751` for `768` (the
key switch validity and the Orchard key switch). The statement of the key switch authorization
is not an instance of the generic one; it is proved by its own statements.

So ten zero-knowledge statements at `upperDecoder` end at a named model or profile: the table
model in both orders of message and search, the Recovery key with the Pallas side modelled, and
the seven measured profiles in the order of the Rust. One profile has more at this decoder: at
the key switch authorization the retry policy is bounded, in the order of the Rust, by the
constant of the pinned statement (`keySwitchKey_firstUpper_profile_exhaustion_prob_le`,
[KeyRomFirstUpperComplete](../KeyRomFirstUpperComplete.lean), for the pruned check;
[the form from a bound on the test](../Check/KeyRomFirstUpperComplete.lean) for any
`PublicCheck`), and the release and the publication statements are stated
([ReleaseFirstUpper](../ReleaseFirstUpper.lean),
[ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean)). The bound on one
attempt does not read the number of bytes of a round challenge of the gate: the pin solve and
the public check read the header coins and the frame of the opening, and the step list stops at
a sacrifice only (`RustDecoder.upperDecoder_key_attempt_fail_prob_le`).

## Where the number of values of the challenge enters

**Hiding.** Nowhere. The simulation of the step list is exact for any laws of the coins, and
the laws of the hashed verifier are those of the decoded blocks whatever the decoder. The
challenge of 64 bytes of the pinned model is not uniform on the field either
(`BlockField.map_pallasOfBlocks`).

**The stops of the step list.** Nowhere. The step list stops at a zero challenge of a
sacrifice. A round of the gate has no stop rule, and the sacrifices keep the code `pallas` and
their law. The bound on the probability of a stop at `upperDecoder` is the bound at
`rustDecoder`, for every profile: as the union bound over the sacrifices
(`upperDecoder_stepStop_prob_le`), and in the closed form `stepStopBound p` under the same
conditions on the field (`upperDecoder_stepStop_card_prob_le`).

**The public check and the failure of the pins.** Nowhere. The bounds on their failure are
stated for any decoder, with hypotheses on the law of the header coins and on the frame of the
opening, and they count bad coins of the binary field. The header coins and the frame of
`upperDecoder` are those of `rustDecoder`. These bounds are not restated at `upperDecoder`.

**Soundness.** The library has no statement about the soundness of the Pallas gate sumcheck,
so nothing moves. The count that such a statement would use is proved: a nonzero polynomial of
degree `d` vanishes at the round challenge with probability at most `d / 2 ^ 126`
(`BlockField.upperLimbLaw_root_le`), where a challenge of 64 bytes gives `d` over the number
of elements of the field, up to the error of the reduction. The polynomial is fixed before the
challenge is drawn, so this is the count for one round, not a bound for the hashed protocol.

## What does not hold there

* At each of the seven profiles the success-only zero-knowledge statement with the check of a
  `PublicCheck` is at `upperDecoder`, and at the key switch authorization the bound on the retry
  policy, the release and the publication statements, as new theorems beside the pinned ones
  ([ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean) has the
  publication statements, with the circuit side from the specification). The pruned wrappers,
  the instance theorems, the uncapped forms and, at the other six profiles, the completeness,
  the release and the composed theorems are stated at `rustDecoder` only. Their statements name
  the decoder, the numbers of samples and the layouts of chains, and each would change.
* The layouts of chains built from the sites of the Rust (`rustWorkChains`,
  `recoveryWorkChains`) have a sample of 64 bytes at a round of the gate.
  `Recovery.labelSitesUpper` is the table of sites with one sample of 16 bytes there, and
  `StepSites.ofProfileUpper` the sites of a profile by it. The layout of the key switch is
  built from it (`keySwitchKeyUpperSites`, with its sizes `keySwitchKeyUpperSites_sized`); no
  statement about the sites of another profile is restated.
* The endpoint of the Recovery key with the Pallas side modelled is stated with the message at
  the `coin` step.
* In the two endpoints of the table model, `TableFacts` is a hypothesis at the laws of
  `upperDecoder`. No lemma derives it from `TableFacts` at the laws of `rustDecoder`.
* Completeness. Of the statements on the probability that an attempt fails, only the bound on
  the stops of the step list is restated at `upperDecoder`.
* The branch of the Rust for a degree above `256` is not a case of `upperDecoder`. A profile
  with such a round would need `rustDecoder`.
* That `pallasUpperOfBlock` is `Fp::from_upper_limbs` on the sampled bytes is a reading of
  `pasta_curves`, not a theorem.

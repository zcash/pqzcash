# Zero knowledge for Hinoki

The Lean model proves that an observer sees nearly the same distribution when
the modeled prover uses a satisfying witness as when a simulator uses only the
public input. The comparison covers one publication, including exhaustion of
the prover's attempts, in a programmable classical random-oracle model (ROM).
The theorems apply to five fixed profiles under explicit circuit and encoding
hypotheses. Transferring them to an execution of the pinned Rust prover remains
open. [Profile theorems](KeyProfilesRom.lean) · [Trace premises](../TraceRefinement/STATUS.md)

[PR #100](https://github.com/zcash/pqzcash/pull/100) (`fv-hinoki-zk`) builds on
[the checker in #140](https://github.com/zcash/pqzcash/pull/140) (`hinoki-refinement`).
The [Rust recorder](https://github.com/zakura-core/common/pull/1483) at `bd795501`
uses [fixed pad placement](https://github.com/zakura-core/common/pull/1431) at `a71b2fe4`.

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

[SharedOracle](SharedOracle.lean) proves that running both observer programs
against the same lazy oracle preserves each marginal distribution, even if
their queries differ. [Publication](../TraceRefinement/Internal/Publication.lean)
reduces agreement to a concrete goal. For every supported state and salt seed,
and every fixed table on which the checked attempt succeeds, prove that the
byte prover publishes the grouped model proof. This uses the model's coin law.
A capture can witness the bytes for one aligned execution. It cannot establish
this universal statement or the Rust coin law.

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
   The fixed placement and the public test `goodCheckPruned` provide this
   coverage when the check passes. With ideal private coins,
   `joinSplit2_successOnly_checked_hvzk_capstone` proves exact equality for
   the algebraic publication game. Its result is the first successful view
   or exhaustion. [Coverage](Covers.lean) · [Per-key hiding](KeyOpeningHiding.lean)
3. **Include the hash queries.** `keyPlainRealGame` and `keyPlainSimGame`
   give the observer oracle access before and after publication. The first
   Merkle tree hashes columns without salts. Each attempt draws one seed for
   the second tree's salts. The fixed placement leaves enough randomness in
   closed first-tree columns to prove the leaf hypotheses used by
   `joinSplit2_plain_rom_close` and its four siblings. The real game takes
   the witness and the simulator has no witness argument.
   [Games](KeyPlainRom.lean) · [Per-key proofs](PlainColumnKeys.lean) · [ROM bound](KeyOpeningRomPlain.lean)

## Reading the numerical results

For a satisfying witness, the profile theorems bound the difference in the
probability of **every observer event** by ε. Each observer phase may make up
to 2⁶⁴ queries to each oracle, and the prover may make `c ≤ 2¹⁰` attempts.
The separate exhaustion theorem bounds the probability that the real game
publishes no proof. Both results retain the hypotheses on the model inputs.
[EventClose](Game.lean) · [Profile statements](KeyProfilesRom.lean) · [Key switch exhaustion](KeyProfilesSwitchDegree.lean)

| Modeled profile | ε | Probability of exhaustion, at most |
| --- | ---: | --- |
| IronwoodJoinSplit 2×2 | 2⁻¹⁴⁹ | (101 / 10⁶)ᶜ + ε |
| IronwoodJoinSplit 5×5 | 2⁻¹⁴⁹ | (30 / 10⁶)ᶜ + ε |
| OrchardRecovery | 2⁻¹⁴⁹ | (115 / 10⁶)ᶜ + ε |
| SaplingRecovery | 2⁻¹⁴⁹ | (160 / 10⁶)ᶜ + ε |
| Key switch authorization, 53 blocks | 2⁻¹⁵² | (2601 / 10⁴)ᶜ + ε |

For one key, read `joinSplit2_profile_rom_finite_security` alongside
`joinSplit2_profile_exhaustion_prob_le`. The latter accounts for the public
check, zero challenges and capped searches. The bounds above use the proved
position estimates. Sharper retry estimates assume `CoinFreeIndepPruned`,
which remains open. The model also has variants for Pallas pad order and for
wider search caps. [Recovery retry](KeyOpeningRomComplete.lean) ·
[Pad order](KeyProfilesOrder.lean) · [Wider caps](KeyProfilesUncapped.lean)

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
| IronwoodJoinSplit 2×2, checked and modeled | 30,916 | 266 | 32 / 25 | 1,009 |
| Key switch authorization, checked and modeled | 3,692 | 53 | 54 / 32 | 1,195 |

The profile hypotheses have example instances on empty circuits. Establishing
them for the intended Orchard circuits is a separate obligation.

For KS the DKT26 schedule reduces the last grouped round from 57 functionals
to 51. The proof now fits the 53 blocks that Rust actually uses. The model
uses this geometry for the degree count, retry bound and conditional ROM
theorem. JS2 uses its DKT26 schedule throughout. Its 1,007 later disclosures
and two pins fit the 266-block placement. The 18 work widths cap the modeled
attempt at 130,811,017 blocks with the full prefix budget. OrchardRecovery,
SaplingRecovery and IronwoodJoinSplit 5×5 also use the DKT26 schedule. A key
probe at common `a71b2fe4` measured them, without a trace capture: 34,525,
51,932 and 69,332 active words in 294, 430 and 566 blocks, the queries of the
earlier schedule, DEEP counts 3,3,3,3 / 3,3,3 and 1,064, 1,262 and 1,336
disclosed words. Their 18 work widths cap an attempt at 111,543,463,
111,871,159 and 113,575,113 blocks. The ε and exhaustion bounds above did not
change. [Key probe](notes/fixed-placement.md)
[Grouped proof](KeyOpeningSwitch.lean) · [Accepted policy](../TraceRefinement/Internal/ZK.lean)

Even where geometry agrees, the application still needs circuit and table
facts for all satisfying assignments, correspondence between the compiler and
the intended circuit, agreement of model and wire observations, and a joint
law for randomness and oracle effects. The pinned production recipes make
one attempt and reject zero challenges at every first-level fold. The model's public check,
additional zero rejections and retry and search caps are further differences.
The ROM theorem bounds games with ideal oracles. A claim about concrete
BLAKE2s or end-to-end Orchard privacy would require additional results.
[Premise ledger](../TraceRefinement/STATUS.md)

## Earlier designs

The original tutorial developed the ideal-prefix and two-call opening
argument on an earlier Recovery geometry. The 2¹⁵-word, two-salted-tree
theorem preserves that stage. The five profile statements use a fixed
placement without a public seed, a 3,072-word pad region, a zero suffix and
an unsalted first tree. The tutorial and design notes explain how the
construction evolved. [Tutorial](simulator.typ) · [Earlier Recovery theorem](RecoveryFinal.lean) · [Design notes](notes/README.md)

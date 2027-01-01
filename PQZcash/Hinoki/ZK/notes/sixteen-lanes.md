# The keys with 16 lanes at level 1

Three production keys fold four variables at the second BEEP level, so both levels have 16 lanes:
the Bonsai payment 2×2, the Bonsai payment 5×5 and the key switch validity. Six of the seven
modeled profiles have 8 lanes at level 1. The seventh is the key switch validity, which has the
chain of theorems of a profile since [section 7](#7-the-key-switch-validity-the-seventh-profile);
the two payments have conditions and bounds only. This note answers two questions about the three
keys. Do the pads
hide the closed columns of the first Merkle tree when its leaves have no salts? Is joint hiding of
all disclosed values proved with the fixed placement and no runtime check?

Lean paths are relative to `PQZcash/Hinoki/ZK/`. The Rust is `zakura-core/common` at `a71b2fe4`.

* **LIBRARY**: a declaration of this repository, pinned in `PQZcash/TrustBoundary.lean`.
* **SCRATCH**: elaborated in a scratch file that is not in the repository. Not a library theorem.
* **MEASURED**: printed by a probe of the Rust (section 2). **READ**: read in a source.
* **INFERRED**: an argument or an estimate, not machine-checked.

## 1. Answers

| Key | First tree without salts | Joint hiding without a check |
| --- | --- | --- |
| payment 2×2 | The room holds, 43 of 80, and a closed column has rank at least `8 − coinHits` modulo the view [LIBRARY]. No game in the library | **Not proved.** A sufficient test fails with probability at most `727 / 10^6` plus coin terms [LIBRARY] |
| payment 5×5 | The same, 41 of 80 [LIBRARY] | **Not proved.** The same with `149 / 10^6` [LIBRARY] |
| key switch validity | The same, 43 of 80 [LIBRARY]. The games with an unsalted first tree are within `1 / 2^149` in the random-oracle model, under the hypotheses of section 7 [LIBRARY] | **Not proved.** The same with `182 / 10^6` [LIBRARY]. In the model, with agreement on checked successes as a premise and under the hypotheses of section 7, one publication is within `183 / 10^6 + 2^-148` of the simulated game, a bound that pays for every run on which that test fails [LIBRARY] |

**Strongest caveat.** Nothing here says that a production proof with 16 lanes at level 1 hides its
witness without a check. The numbers 727, 149 and 182 per million bound how often a sufficient test
fails, one that the Rust does not run. They do not measure how often coverage fails or a leak, and
they are not hiding statements. The geometries are literals copied from a probe, and no theorem equates them
with the Rust. For the two payments the library has no game, no bound in the random-oracle model,
no release theorem and no profile. They also use a layer of temporary products. The library has
a step list with such layers, and no replay or prover model on it
([`temporary-products.md`](temporary-products.md)). For the key switch validity the library has
all four (section 7), and the term `183 / 10^6` of its one-attempt bound is this rejection bound:
it is not small, and only a proof of exact coverage with block-pad blocks would make it small.

**First tree.** `LeafRank.LeafRoom` asks `q₀ + pins + deep₀[0] + 1 ≤ 2^lanes₁ · C`. The reserve of
1,280 words is `C = 5` blocks of 256, so a lane of level 0 has `16 · 5 = 80` cube coefficients, as
it has with `8 · 10`. The rank bound holds for all coins, at a position that is not opened, for
query weights that vanish on the cube words. It is linear algebra about the pads, not a hiding
statement.

**Joint hiding.** The status is that of JS2. The theorem that needs no check,
`FamilyL.exactCoverageRare_lanePads`, takes a placement without block-pad blocks. The three keys
have 161, 306 and 375 of them, so it applies to none. Exact coverage is open there.

## 2. The three keys [MEASURED]

A local patch added prints to the policy, the layout and the relation at common `a71b2fe4`. The
patch and its logs are not in the repository. The prints ran inside the existing tests
`keys_match_the_pinned_digests` (both payments) and `key_matches_the_pinned_digest` (key switch
validity). These build the production key and assert its pinned digest [READ], and they passed.
There is no trace capture of these keys.

| | payment 2×2 | payment 5×5 | key switch validity |
| --- | ---: | ---: | ---: |
| Rust key | `BonsaiJoinSplitKey<2>` | `BonsaiJoinSplitKey<5>` | `KeySwitchValidityKey` |
| Fold raise | 0 | 64 | 0 |
| Data words | 60,579 | 97,561 | 115,377 |
| Packed words | 2^16 | 2^17 | 2^17 |
| Occupied words | 63,744 | 100,864 | 118,528 |
| Occupied blocks of 256, `F` | 249 | 394 | 463 |
| Positions at levels 0 / 1 | 2^18 / 2^16 | 2^19 / 2^17 | 2^19 / 2^17 |
| Queries at levels 0 / 1 | 37 / 28 | 35 / 27 | 37 / 28 |
| DEEP points by fold | 3,3,3,3 / 3,3,2,2 | 3,3,3,3 / 3,3,3,3 | 3,3,3,3 / 3,3,3,3 |
| Binding samples | 2 / 2 | 2 / 2 | 2 / 2 |
| Fold work at levels 0 / 1 | 14 / 13 | 14 / 12 | 14 / 11 |
| Batch work at levels 0 / 1 | 13 / 9 | 13 / 9 | 13 / 9 |
| Disclosed values, `view_count` | 1,325 | 1,427 | 1,543 |
| **Block-pad blocks** | **161** | **306** | **375** |
| Copied pads, of 1,680 home slots | 1,377 | 1,522 | 1,591 |
| Live pads | 2,769 | 2,914 | 2,983 |
| Temporary-product layers | 1 | 1 | 0 |

All three have the ladder `beep-mask-pallas-compact:6-8~14-10`, row log 16, 18 bits of query work, a
pad region of 3,072 words with a reserve of 1,280, and first block pad 88. Level 0 is unsalted and
level 1 is salted.

Two side findings:

* `KeySwitchOrchardKey` is a production key with **8 lanes at level 1** that this probe also
  measured. It has 125,201 data words, 1,003 occupied blocks of 128, 37 / 28 queries, DEEP counts
  3,3,3,3 / 3,3,3, 2,819 pads, 1,851 disclosed values, 915 block-pad blocks and no temporary
  products [MEASURED]. It is the sixth modeled profile: `KeySwitchOrchard/` has its
  opening, its profile and the chain of theorems of the Recovery keys, up to the bound in the
  random-oracle model and the comparison of one publication [LIBRARY]. A second probe measured the
  profile of its relation and the searches of one honest proof [MEASURED]. No condition fails at
  it. There is no trace capture of this key.
* The test `pinned_keys_place_every_pad_and_preserve_the_opening` in `fixed_mask.rs` uses 61,776 and
  100,352 words for the two payments, with 1,382 and 1,532 copied pads [READ]. The production keys at
  the same commit have 60,579 and 97,561 data words and 1,377 and 1,522 copied pads [MEASURED]. The
  sizes in the test are not those of the pinned keys.

The Lean policy returns the measured schedule at the three data lengths [LIBRARY].
`Spec.policy` fixes three folds and blocks of 128 at level 1, so
[`../TraceRefinement/Internal/ZKWide.lean`](../../TraceRefinement/Internal/ZKWide.lean) writes it
with the number of folds of level 1 as an argument: `policyLanes`, which is `Spec.policy` at three
folds by definition (`policyLanes_three`). `policy_payment2`, `policy_payment5` and
`policy_key_switch_validity` evaluate it at the measured data words with four folds, and
`payment2_geometry`, `payment5_geometry` and `keySwitchValidity_geometry` say that the record gives
the geometry literals of section 4: occupied words, final words, queries, binding samples,
disclosed values and DEEP counts. `payment2_pad_count` and its two siblings do the same for the
pads. The records also have the positions and the fold and batch work of the table above. Two
things stay outside the theorems: the data words are measured, and that the Rust computes this
record at four folds is a reading of `view_count` in `pcs/beep/mod.rs` [READ]. The copied pads
(`Spec.copiedPads` with blocks of 256) and the 20 work widths are compared with the model at the
key switch validity [LIBRARY]: `keySwitchValidity_fixedMask` and `keySwitchValidity_work_widths`
in [`ZKKeySwitchValidity.lean`](../../TraceRefinement/Internal/ZKKeySwitchValidity.lean). At the
two payments they are compared in a scratch file only [SCRATCH].

## 3. What was already generic in the number of lanes

`Family`, `CheckRoom` and `CheckRoomHalf` have a field `lanes₁ : G.lanes₁ = 3`. At
`Geometry.payment2` the first has no member and the other two are false [SCRATCH].

| Class | Statements | Evidence |
| --- | --- | --- |
| Already generic | `Geometry`, `Placement`, `DataLayout`, `KeyOpening`; `LeafRoom` and its rank and guess bounds | used at the three keys [LIBRARY] |
| Already generic | Hiding given the pruned check, `opening_successOnly_checked_hvzk_capstone` | takes any `KeyOpening`; instantiated at payment 2×2 [SCRATCH] and at the key switch validity [LIBRARY] |
| Already generic | Coverage without block pads: `exactCoverageRare_lanePads`, `checkFailsRare_level₀`, `checkFailsRare_exact_lanePads` | the first and last restated for `FamilyL` [LIBRARY] |
| Already generic | The bounds below the room structure: `level₁CheckPruned_fail_prob_le`, `goodCheckPruned_fail_pins_prob_le`, `rankCheckPruned_fail_posOf_pins_prob_le`, `coinFreeBad_prob_le`, `coinFreeBadPruned_tier2_prob_le` | used by the `checkRoomL_…` bounds of `KeyOpeningComplete.lean` [LIBRARY] |
| Already generic | The degree count, `coinFreeBadPruned_degree_prob_le` | at payment 2×2 [SCRATCH], weaker there than the two tiers |
| Already generic | The bound in the random-oracle model, `opening_rom_successOnly_finite_security` | at payment 2×2 [SCRATCH], hypotheses in section 6 |
| Already generic | The games with an unsalted first tree and their bound, `key_rom_successOnly_finite_security`; one attempt, `key_attempt_fail_prob_le`, `key_sim_attempt_fail_prob_le`; `key_rom_exhaustion_prob_le`; the facts from a compiled circuit, `pallas_tableFacts_of_data`; `Release.simulation`; the sizes of the searches, `OpenSized`, which counts `2 · lanes₀ + 2 · lanes₁ + 4` of them; the zero suffix for any final domain | used at the key switch validity [LIBRARY] |
| Already generic | The profile of the relation, its step sites and its schedule: `Profile`, `StepSites.ofProfile`, `nRounds`. They describe the reductions before the opening and do not mention the lanes of BEEP | used at the key switch validity [LIBRARY] |
| Mechanical, done | The occupancy equation of a layout, `KeyOpening.fit_of_occupied_block` and `dataStart_of_occupied_block`, for blocks of any size; the statements for blocks of 128 are their case | [LIBRARY] |
| Mechanical, done | The grind widths of a policy record in opening order for any number of folds at level 1, `traceWorkWidthsLanes`; at three folds it is `traceWorkWidths` by definition | [LIBRARY] |
| Mechanical, done | `Family` to `FamilyL`, `CheckRoom` to `CheckRoomL`, 28 to 120 pairs of positions in a block. Each proof of a bound is written once, without the number of lanes, and the statement for 8 lanes is its case. The exception is `Family`, which keeps its own proofs and is linked by `Family.toFamilyL_placement` | [LIBRARY] |
| New fact, done | A value of level 0 equal to a column of level 1 on the reached vectors is equal to it everywhere. It rests on an inequality of `F128`, checked by the kernel at four twists | `coincide_ne_beta128_four` [LIBRARY] |
| Not done, not needed here | `CheckRoomHalf` for 16 lanes; which singles `Prune.prune` drops (`beta128_mem_prune_iff`) | `RoomL` holds at the three keys [LIBRARY] |
| **Open** | Exact coverage with block-pad blocks | as at JS2 |
| **Not modeled** | The fold raise as a parameter | the raise leaves the queries unchanged and is bound in the transcript [READ] |
| **A step list only** | The layer of temporary products of the payments | `Temporary.schedule` and its join with the opening, under hypotheses that no model of a prover discharges [LIBRARY]; [`temporary-products.md`](temporary-products.md) |

## 4. What the library now has

Existing statements are unchanged. Where a statement for 8 lanes had a proof that did not need the
number of lanes, the proof now lives in the statement for any number of lanes and the old statement
is its case.

* [`LayoutSFamilyLanes.lean`](../LayoutSFamilyLanes.lean): `FamilyL`, the placement family for 16
  lanes at level 0 and any `lanes₁`, with `FamilyL.placement`, `.data`, `.cube_first`,
  `.lowFinal_of_low`, `.blockBlocks_eq_zero_iff`, `.card_padIdx_eq` and `.card_padIdx_le_region`.
  `Family.toFamilyL` keeps the numbers, and `Family.toFamilyL_placement` says that at 8 lanes the
  placement is that of `LayoutSFamily.lean`. `Family` itself is not rebuilt on `FamilyL`.
* [`KeyOpeningWide.lean`](../KeyOpeningWide.lean): `Geometry.payment2`, `.payment5` and
  `.keySwitchValidity`, literals copied from the probe; their `FamilyL` members `(5, 7, 88)`; the
  placements `payment2S`, `payment5S`, `keySwitchValidityS`; and the openings
  `KeyOpening.payment2`, `.payment5`, `.keySwitchValidity`. Theorems per key: `…_laterCount`,
  `…S_blockBlocks`, `…_words`, `…_occupied`, `…_card_padIdx`.
* [`CoinFreeCoincide.lean`](../CoinFreeCoincide.lean) and
  [`PruneStructAny.lean`](../PruneStructAny.lean): `CoincideNe`, the inequality of `F128` for `L`
  twists; `coincide_ne_beta128` (three) and `coincide_ne_beta128_four`; the lemmas
  `row_eq_value_beta128_of_ne`, `typeVal_eq_of_shatVal_beta128_of_lt`, `beta128_row_eq_value_of_ne`
  and `Prune.beta128_value_eq_row_full_of_ne` for any `L` with `CoincideNe L`, and
  `Prune.beta128_value_eq_row_full_four`. The statements for three twists are proved from them.
* [`KeyOpeningRoom.lean`](../KeyOpeningRoom.lean): `CheckRoomL`, the conditions of `CheckRoom`
  without `lanes₁ = 3`, and `CheckRoom.toL`. [`KeyOpeningComplete.lean`](../KeyOpeningComplete.lean):
  `Prune.checkRoomL_…` for the bounds on the pruned check; the `Prune.checkRoom_…` bounds are
  proved from them. The case of 16 lanes is
  `Prune.checkRoomL_coinFreeBadPruned_tier2_four_prob_le`. `CheckRoomL.level₀` is in
  [`Check/LanePads.lean`](../Check/LanePads.lean).
* [`KeyOpeningWideRoom.lean`](../KeyOpeningWideRoom.lean), per key: `…_checkRoomL`,
  `…_checkRoom₀`, `…_level₀Bound`, `Prune.…_coinFreeBadPruned_tier2_prob_le`,
  `Prune.…_goodCheckPruned_fail_pins_tier2_prob_le`, `LeafRank.…_leafRoom`,
  `LeafRank.…_leaf_rank_capstone`, `LeafRank.…_leaf_guess_prob_le`.
* [`Check/LanePadsFamily.lean`](../Check/LanePadsFamily.lean): `FamilyL.checkRoom₀`,
  `FamilyL.exactCoverageRare_lanePads`, `FamilyL.checkFailsRare_exact_lanePads`, all for a member
  given by its numbers. The last two assume `laneEnd = finalWords`, which no key here satisfies.
  The file also has one member with 16 lanes that does satisfy it, the what-if of section 5.
* [`../TraceRefinement/Internal/ZKWide.lean`](../../TraceRefinement/Internal/ZKWide.lean): the
  policy with four folds at the three keys (section 2).
* [`KeySwitchValidity/`](../KeySwitchValidity/Opening.lean): the chain of a profile at the key
  switch validity (section 7).

### Numerals [LIBRARY]

| | payment 2×2 | payment 5×5 | key switch validity |
| --- | --- | --- | --- |
| Closed column, `LeafRoom.room` | 43 of 80 | 41 of 80 | 43 of 80 |
| Level-0 room, last round | 51 of 80 | 49 of 80 | 51 of 80 |
| Level-1 room, last round | 71 of 88 | 70 of 88 | 73 of 88 |
| Low coordinates, `q₀ + q₁` | 65 of 88 | 62 of 88 | 65 of 88 |
| Positions bound, one tier | 1036 / 65509 | 945 / 131046 | 1036 / 131045 |
| Positions bound, two tiers | 727 / 10^6 | 149 / 10^6 | 182 / 10^6 |
| Count of level 1 | 247,261 | 428,918 | 503,998 |

The positions bounds are about the part of the level-1 test that reads no coin
(`Prune.coinFreeBadPruned`), over uniform patterns of opened positions. The bound on the whole
pruned check is for one header, with binding points outside `HeaderBad`, under `coinLawPins`. At the
payment 2×2, `Prune.payment2_goodCheckPruned_fail_pins_tier2_prob_le` states

```text
Pr[goodCheckPruned = false] ≤ 727 / 10^6 + (57 / 2^128 + (30 · 63744 / 2^128 + 247261 / 2^128))
```

The other two have `149`, `100864`, `428918` and `182`, `118528`, `503998` in the same places.

These bounds are for the pruned check without the zero-coin rule. The designed prover also rejects
an attempt in which a fold challenge or a batching scalar is zero; that adds `h0ExtraCount / 2^128`,
which is 72, 72 and 74 over `2^128` at the three keys (`GoodProb.payment2_h0ExtraCount` and its
siblings). No theorem at these keys adds that term.

## 5. What if there were no block pads?

With lane pads on every block after the home blocks, `FamilyL.exactCoverageRare_lanePads` applies.
Every such block needs 16 home slots, so the home region grows with the data. The reserve stays at 5
blocks. None of these members is the placement of a key of the Rust. The member of the payment 2×2
is in the library, as a witness that the theorem applies to a member with 16 lanes
(`FamilyL.whatIfPayment2` on `Geometry.whatIfPayment2`, with `whatIfPayment2_checkRoom₀`,
`whatIfPayment2_level₀Bound` and `whatIfPayment2_exactCoverageRare`) [LIBRARY]. The other two are
in a scratch file [SCRATCH].

| | payment 2×2 | payment 5×5 | key switch validity |
| --- | --- | --- | --- |
| Data blocks of 256 | 237 | 382 | 451 |
| Least home blocks, now 7 | 16 | 26 | 31 |
| Occupied blocks | 258 | 413 | 487 |
| Pad words, now 3,072 | 5,376 | 7,936 | 9,216 |
| Occupied words | 66,048 | 105,728 | 124,672 |

At these members `ExactCoverageRare` holds with no excepted pattern of positions and
`η = level₀Bound`. At the payment 2×2 that is `57 / 2^128 + 30 · 66048 / 2^128`
(`whatIfPayment2_exactCoverageRare`). Two limits:

* **The payment 2×2 no longer fits its domain.** Its 258 blocks are 66,048 words, more than the
  `2^16 = 65,536` packed words of the production key.
* The theorems keep the production queries, DEEP counts and tree sizes. The policy was not evaluated
  at the new block counts.

## 6. What a full profile theorem still needs

**The key switch validity has it** (section 7), at the sizes the table below estimated. Every row
but the last four was done there by following the pattern named in the row, with no new general
theorem. In the row of the one-attempt release that is the release only: the variants of
`Check/` and the wider caps were not done. What follows is what the two payments still lack.

At the payment 2×2 the generic bound in the random-oracle model elaborates with the inputs about the
opening discharged [SCRATCH]. Its remaining hypotheses are `TableFacts`, reachable headers, the
sizes of the step list, the searches and the encodings, the query budgets and a satisfying witness.
It is not a statement about a payment proof, because it is for the Recovery step list, which has
no temporary products.

The sizes below are estimates [INFERRED] from the text per key of the existing profiles.

| Item | Pattern to follow | Size |
| --- | --- | --- |
| Bits of the 20 searches. The policy record for blocks of 256 and four folds is done (`ZKWide.lean`) | `RecoveryPolicyBits.lean` | ~50 lines |
| Squeezes, `OpenSized`, loop caps | `KeyOpeningRust.lean`, `KeyOpeningSites.lean` | ~60 lines per key |
| Profile literal and `KeyNumbers`, after a probe of the circuit numbers | `KeyProfiles.lean` | ~140 lines per key |
| Games and the bound in the random-oracle model | `KeyOpeningRomPlain.lean`, `KeyOpeningRomPallas.lean`, `KeyProfilesRom.lean` | ~1,500 lines per key, mechanical |
| Completeness of the retry policy and exhaustion | `KeyOpeningRomComplete.lean`, `KeyOpeningInstance.lean` | ~870 lines per key |
| Order of the Pallas pad words | `KeyOpeningRomOrder.lean`, `KeyProfilesOrder.lean` | ~570 lines per key |
| One-attempt release and wider caps | `Release.lean`, `Check/Release.lean`, `KeyProfilesUncapped.lean` | medium. It would pay 727, 149 or 182 per million. The release is done at the key switch validity; the variants of `Check/` and the wider caps are stated at no key with 16 lanes |
| Trace refinement at blocks of 256 | `../TraceRefinement/Internal/`, `../Spec/Keygen/FixedMask.lean` | medium to large. `SupportedBlock` admits 256 [READ], and the functions of `FixedMask.lean` take the block as an argument and give the measured numbers at the key switch validity [LIBRARY]. The checker was not examined, and there is no capture |
| Fold raise (payment 5×5) | `Spec.KeyPolicy.level` and the header reading | small to medium |
| **Temporary products** (both payments) | The step list with layers, its join with the opening and the algebra of a level are in the library. A replay, the claim chain and a prover model with layers are not ([`temporary-products.md`](temporary-products.md#5-what-is-not-proved-and-why-it-is-not-small)). `../Spec/Keygen/BinaryBlocks.lean` supports the profile without them [READ] | **large**, along the files of the Recovery list; no new masking or coverage argument |
| **Exact coverage with block-pad blocks** | [`exact-coverage.md`](exact-coverage.md) | **open research**, or a change of placement (section 5) |

The key switch validity was the natural first key, since it has no temporary products and no fold
raise. It is done (section 7).

## 7. The key switch validity, the seventh profile

[`KeySwitchValidity/`](../KeySwitchValidity/Opening.lean) has one file for each file of
`KeySwitchOrchard/`, the template of a profile with 8 lanes, except `Complete` and `LeafRank`:
what those two state was already in `KeyOpeningWideRoom.lean` for this key (see `Opening.lean`).
That is 15 files against 17. **No step of the chain failed at 16
lanes, and none needed a new idea.** Every general theorem it uses takes any geometry, and the
number of lanes enters only through the geometry literal, the room conditions of section 4 and the
count of the searches.

### What was measured [MEASURED]

A second probe at common `a71b2fe4`, a local patch that only prints, ran in the test
`key_matches_the_pinned_digest` of the key and in an added test that makes and verifies one honest
proof. It printed the profile of the relation and the searches of that proof.

| | |
| --- | --- |
| Relation | 14,567,633 witness bits, `2^15` rows, 70,012 equations (`eq_log` 17) |
| Gate | degree 5, 17 rounds, groups of 2, 3, 4 and 5 factors, one selection, 12 terminal products |
| Pallas reduction | 103 messages, 4 batch rounds, 153 pad words |
| Binary side | `gate_log` 23, `product_log` 23, **no temporary products** |
| Opening of the circuit side | `2^16` rows, `2^8` columns, 126 data columns, 252 folds of 80 bits |
| Words | 114,432 witness, 815 mask, 130 of trace packing, 115,377 committed |
| Layout | region 3,072 words, 76 lane-pad blocks, 375 block-pad blocks, data start 3,151 |
| One honest proof | 74,468 bytes, verified; 395 searches of the compact proof (390 of 2 bits, one each of 4, 5, 7, 8, 9), 44 of the circuit transcript, 20 of the opening |
| Widths of the 20 searches | `13,14,13,14,13,14,13,14,13,18,9,11,9,11,9,11,9,11,9,18` |

The relation is an IronwoodJoinSplit with 10 inputs and 2 outputs and the opening of a key
commitment, compiled with four folds at level 1 [READ]. It verifies no proof: the Rust function
that verifies a key switch checks a proof of this key beside the others [READ].

Against the Lean [LIBRARY unless tagged]: the model's functions at the measured profile give the
115,377 committed words (`keySwitchValidity_dataWords`), the starts of the pad regions
(`keySwitchValidityAddresses_starts`), the 153 pad words (`keySwitchValidity_padTotal`), and a
step list whose searches are the 395 and 44 above with the same bits
(`keySwitchValiditySites_sized`, checked by the kernel, up to order). A script outside the Lean
compared the 439 searches of the circuit transcript and the compact proof of the one proof with
those of the model's table, in order: they agree [SCRIPT]. The samples between them were not
compared. The policy with four folds gives the 20 widths (`policyBits_keySwitchValidity`,
`keySwitchValidity_work_widths`).

### What holds [LIBRARY]

| Step | Declaration | Numeral |
| --- | --- | --- |
| Hiding given the check, exact | `keySwitchValidity_successOnly_checked_hvzk_capstone` | no error term |
| Sizes of the opening | `keySwitchValidity_openSized`, `keySwitchValidity_squeezes`, `keySwitchValidity_keyBlocks` | 20 searches; 35, 66 and 136 squeezes; an attempt of at most 113,968,368 blocks |
| First tree without salts | `keySwitchValidity_plain_rom_close`, from `keySwitchValidity_leafRoom` | |
| Zero knowledge in the random-oracle model | `keySwitchValidity_profile_rom_finite_security` | `1 / 2^149`, for `c ≤ 2^10` attempts and `2^64` queries to each oracle in each phase |
| One attempt of the designed prover fails | `keySwitchValidity_attempt_fail_tier2_prob_le` | at most `182 / 10^6` plus a rest of at most `10^-30` |
| No proof after `c` attempts | `keySwitchValidity_profile_exhaustion_prob_le` | `(183 / 10^6)^c + 1 / 2^149` |
| The simulator returns a view | `keySwitchValidity_profile_sim_view_exists` | an attempt fails with probability at most `183 / 10^6` |
| The hypotheses hold together | `exists_keySwitchValidity_profile_instance` | at an empty circuit, a consistency check only |
| One publication | `keySwitchValidity_release_finite_security` | `183 / 10^6 + 1 / 2^149 + 1 / 2^149` |
| The same at the Rust's pad order and basis | `keySwitchValidity_rust_release_finite_security`, `keySwitchValidity_release_finite_security_at_rustBasis` | the same |
| Zero suffix | `keySwitchValidity_finalWords_le_domain` | 463 blocks in a final domain of `2^9` |

The hypotheses are those of the other profiles: the facts on the compiled circuit, proved for no
circuit of Hinoki; the header and the encodings; a satisfying witness; the budgets; and, for the
release, agreement of the published proof with the model on checked successes, proved for no
prover.

### What was generalized in the number of lanes for this key

Two statements fixed blocks of 128 words or three folds. Each now has a form for any size, and
the old statement is its case with name, statement and pin unchanged.

* `KeyOpening.fit_of_occupied` and `dataStart_of_occupied` (blocks of 128) are the case `b = 128`
  of `fit_of_occupied_block` and `dataStart_of_occupied_block`.
* `traceWorkWidths` (three folds, 18 widths) is `traceWorkWidthsLanes 3` by definition
  (`traceWorkWidthsLanes_three`).

Everything else was already stated for any geometry, or had been generalized for the bounds of
section 4 (`FamilyL`, `CheckRoomL`, 120 pairs in a block, `policyLanes`).

### What is not stated, and the caveats

* **Exact coverage is open**, with 375 block-pad blocks. So `183 / 10^6` is the rejection bound of
  a conservative test that the Rust does not run. It says nothing on how often the Rust's single
  attempt would fail that test in practice, which was not measured at this key.
* **No capture.** `TraceRefinement/` has no statement about an execution of this key. The geometry
  and the profile are literals of one build and one proof.
* The conditional bounds under `CoinFreeIndepPruned` (theorems named `_indep_` at the keys with 8
  lanes) are not stated. The sets of patterns and their bound take the number of lanes, so no
  general theorem is missing. They are left out because the hypothesis is proved nowhere and was
  tried numerically at 8 lanes only.
* The variants of `Check/` (another `PublicCheck`, the exact check) and those for wider search
  caps are not stated, as at the Orchard key switch.
* The 9 bits of a search of the compact proof hold for the one measured proof. Key validation
  admits up to 11.

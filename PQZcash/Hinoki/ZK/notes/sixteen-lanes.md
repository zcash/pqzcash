# The keys with 16 lanes at level 1

Three production keys fold four variables at the second BEEP level, so both levels have 16 lanes:
the Bonsai payment 2×2, the Bonsai payment 5×5 and the key switch validity. The six modeled
profiles have 8 lanes at level 1. This note answers two questions about the three keys. Do the pads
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
| key switch validity | The same, 43 of 80 [LIBRARY] | **Not proved.** The same with `182 / 10^6` [LIBRARY] |

**Strongest caveat.** Nothing here says that a production proof with 16 lanes at level 1 hides its
witness without a check. The numbers 727, 149 and 182 per million bound how often a sufficient test
fails, one that the Rust does not run. They do not measure how often coverage fails or a leak, and
they are not hiding statements. The geometries are literals copied from a probe, and no theorem equates them
with the Rust. The library has no game, no bound in the random-oracle model, no release theorem and
no profile for these keys. The two payments also use a layer of temporary products. The library has
a step list with such layers, and no replay or prover model on it
([`temporary-products.md`](temporary-products.md)).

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

* `KeySwitchOrchardKey` is a production key that was **outside the five profiles modeled when this
  probe ran**. It has 8 lanes at level 1, 125,201 data words, 1,003 occupied blocks of 128, 37 / 28
  queries, DEEP counts 3,3,3,3 / 3,3,3, 2,819 pads, 1,851 disclosed values, 915 block-pad blocks and
  no temporary products [MEASURED]. It is now the sixth profile: `KeySwitchOrchard/` has its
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
(`Spec.copiedPads` with blocks of 256) are compared in a scratch file only [SCRATCH].

## 3. What was already generic in the number of lanes

`Family`, `CheckRoom` and `CheckRoomHalf` have a field `lanes₁ : G.lanes₁ = 3`. At
`Geometry.payment2` the first has no member and the other two are false [SCRATCH].

| Class | Statements | Evidence |
| --- | --- | --- |
| Already generic | `Geometry`, `Placement`, `DataLayout`, `KeyOpening`; `LeafRoom` and its rank and guess bounds | used at the three keys [LIBRARY] |
| Already generic | Hiding given the pruned check, `opening_successOnly_checked_hvzk_capstone` | takes any `KeyOpening`; instantiated at payment 2×2 [SCRATCH] |
| Already generic | Coverage without block pads: `exactCoverageRare_lanePads`, `checkFailsRare_level₀`, `checkFailsRare_exact_lanePads` | the first and last restated for `FamilyL` [LIBRARY] |
| Already generic | The bounds below the room structure: `level₁CheckPruned_fail_prob_le`, `goodCheckPruned_fail_pins_prob_le`, `rankCheckPruned_fail_posOf_pins_prob_le`, `coinFreeBad_prob_le`, `coinFreeBadPruned_tier2_prob_le` | used by the `checkRoomL_…` bounds of `KeyOpeningComplete.lean` [LIBRARY] |
| Already generic | The degree count, `coinFreeBadPruned_degree_prob_le` | at payment 2×2 [SCRATCH], weaker there than the two tiers |
| Already generic | The bound in the random-oracle model, `opening_rom_successOnly_finite_security` | at payment 2×2 [SCRATCH], hypotheses in section 6 |
| Already generic | `key_rom_exhaustion_prob_le`, `Release.simulation` | signatures only [READ] |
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
| One-attempt release and wider caps | `Release.lean`, `Check/Release.lean`, `KeyProfilesUncapped.lean` | medium. It would pay 727, 149 or 182 per million |
| Trace refinement at blocks of 256 | `../TraceRefinement/Internal/`, `../Spec/Keygen/FixedMask.lean` | medium to large. `SupportedBlock` admits 256 [READ], the rest was not examined |
| Fold raise (payment 5×5) | `Spec.KeyPolicy.level` and the header reading | small to medium |
| **Temporary products** (both payments) | The step list with layers, its join with the opening and the algebra of a level are in the library. A replay, the claim chain and a prover model with layers are not ([`temporary-products.md`](temporary-products.md#5-what-is-not-proved-and-why-it-is-not-small)). `../Spec/Keygen/BinaryBlocks.lean` supports the profile without them [READ] | **large**, along the files of the Recovery list; no new masking or coverage argument |
| **Exact coverage with block-pad blocks** | [`exact-coverage.md`](exact-coverage.md) | **open research**, or a change of placement (section 5) |

The key switch validity is the natural first key, since it has no temporary products [INFERRED].

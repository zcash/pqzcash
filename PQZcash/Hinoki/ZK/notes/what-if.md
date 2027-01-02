# What if a parameter changes?

This note says how to use the Lean development to answer "does zero knowledge still hold if we
change X" for the Hinoki/BEEP opening. It lists the parameters, what each one moves, how to test a
change, and the changes already studied. Lean paths are relative to `PQZcash/Hinoki/ZK/`.

It speaks only for the seven modeled openings: JS2, OrchardRecovery, SaplingRecovery, JS5, the
Orchard key switch (KSO, the key `KeySwitchOrchardKey`), key switch authorization (KS) and the key
switch validity (KSV, the key `KeySwitchValidityKey`). "The four Recovery keys" below are the
first four; KSO has the same member of the placement family and the same conditions, in its own
directory `KeySwitchOrchard/`. KSV is the one modeled opening with 16 lanes at level 1: its
conditions are those of `FamilyL` and `CheckRoomL`, and its chain of theorems is in
`KeySwitchValidity/`. For the two Bonsai payment keys, which also have 16 lanes at level 1, the
library has a placement, the room conditions, a rank bound on closed first-tree columns and a
bound on the failure of the pruned check. It has no game, no bound in the random-oracle model and
no profile for them ([`sixteen-lanes.md`](sixteen-lanes.md)). The two
payments also run a layer of temporary products before the opening. The library has the step list
with such layers and its join with the opening, under hypotheses that no model of the prover
discharges ([`temporary-products.md`](temporary-products.md)).

## What "still holds" means

There are three layers. A change can break one and leave the others.

The public check of layers 1 and 2 is a proof device of the model: the Rust prover makes one
attempt, with no rank or coverage check and no retry. Layer 2 matters because it bounds the
probability that the one reference attempt publishes nothing, which the one-attempt comparison
pays; the retry bounds and the pruned check are kept as reference instances. The openings and
profiles of this note are those of the protocol before the pin `2e9acf38a` (before #1474),
except where a row names the flag `Profile.pointwise`.

1. **Hiding given the check.** If the public check passes, the published view has the law of a
   simulator without the witness. `opening_successOnly_checked_hvzk_capstone`
   (`KeyOpeningHiding.lean`) states it for every `KeyOpening` whose words hold the data, for the
   pruned check, assuming the step facts of the clear prover (`StepFacts`) and that every header
   is possible. It has no room condition.
2. **The check passes often enough.** This needs `GoodProb.CheckRoom` (`KeyOpeningRoom.lean`) at the
   four Recovery keys and at KSO (`KeySwitchOrchard/Opening.lean`), `GoodProb.CheckRoomL` at KSV
   (`KeyOpeningWideRoom.lean`), and `GoodProb.CheckRoomHalf` (`KeyOpeningSwitch.lean`) with a
   degree count (`CoinFreeDegree.lean`) at KS.
3. **The random-oracle bound and the one-attempt comparison.** The generic bound
   `key_rom_successOnly_chk_finite_security` (`KeyOpeningRomPlain.lean`) needs `LeafRank.LeafRoom`
   (`LeafRankMembers.lean`), sizes and caps, but neither room condition of layer 2. It also takes
   `TableFacts`, that every header is reachable (`hall₀`), bounds on the encoding lengths and a
   satisfying witness. The release theorems (`Release.lean`, `Check/Release.lean`) also pay the
   rejection probability of layer 2.

All three layers keep the hypotheses on the model inputs (circuit and table facts, header,
encodings, a satisfying witness); they are proved for no Hinoki circuit.

So a variant fails in one of three ways:

* **No placement.** `Family.slots` is false. The model has no object to talk about.
* **No room at level 0.** Layer 1 is still a theorem, but the check asks for more independent
  functionals than the cube holds, so by counting it should never pass [INFERRED].
* **No room at level 1.** Layer 1 holds and the check may pass, but no rejection bound is proved.

**A failure here means that this proof does not cover the variant. It does not mean that the
variant leaks.**

## The parameters

Write `q₀, q₁` for the queries, `deep₀, deep₁` for the DEEP counts per round, `F` for the occupied
blocks of 128 words (`finalWords`), and `(C, H, m₁)` for the member of the placement family: cube
blocks, home blocks, first block-pad block. In the Rust's terms `C = reserve / 128`,
`H = (pad words − reserve) / 128` and `m₁ = min(F, 88)`.

| Parameter | Where in Lean | Present value |
| --- | --- | --- |
| Geometry: lanes, `F`, queries, DEEP counts, pins | `Geometry` (`Disclosures.lean`), one literal per key in `KeyOpening.lean` and `KeySwitchOrchard/Opening.lean` | [table](fixed-placement.md#3-the-keys-computed) |
| Pad placement | `LayoutS.Family` (`LayoutSFamily.lean`), members `Family.joinSplit2`, … (`KeyOpening.lean`) | `(10, 14, 88)`, KS `(10, 14, 53)` |
| Reserve, the words with fresh pads only | `Family.cube` | 1,280 words |
| Pad words | `Family.region = 128 (C + H)`. The live pads are `120 C + 7 m₁ + F` (`card_padIdx_eq`) | 3,072 words |
| Schedule policy: queries, DEEP counts, work bits | `Spec.KeyPolicy.level`, `policy_*` (`../Spec/Keygen/BeepPolicy.lean`), `policyBits_*` (`RecoveryPolicyBits.lean`) | DKT26, query work 18, KS 13 |
| Salts | the game, see below | second tree only |
| Public check | `PublicCheck` (`RecoveryRom.lean`) | `.pruned`, also `.exact` |
| Zero-coin rule of the model | `CompactS.zeroBad` (`PlacementSRounds.lean`) | every coin of `LayoutS.H0` |
| Basis of trace packing | parameters `coord basis dual rho` with `DualBasis` | the Rust's is in `RustBasis.lean` |
| Basis of the code | `Novel.beta128` (`Novel.lean`) | bit basis of `F128` |

**Salts.** `keyPlainRealGame` (`KeyPlainRom.lean`) hashes the first tree without salts and the second
with salts from one seed per attempt. All seven profile theorems use it. That the unsalted first tree
hides its closed columns rests on `LeafRank.leaf_rank_novel_capstone` (`LeafRankNovel.lean`) and on
the inputs proved in `PlainColumnKeys.lean`. `keyRealGame` (`KeyOpeningRom.lean`) and `finalRealGame`
(`RecoveryFinal.lean`) salt both trees and model older revisions. No theorem here covers a second
tree without salts.

## The conditions

For 16 and 8 lanes, two pins and two switch pins:

| Condition | Formula | Lean |
| --- | --- | --- |
| A placement exists | `C + H ≤ m₁ ≤ F` and `8 (m₁ − C − H) + (F − m₁) ≤ 120 H` | `Family.cube_home_le`, `.laneEnd_le`, `.slots` |
| Closed first-tree columns hide | `q₀ + 2 + deep₀[0] + 1 ≤ 8 C` | `LeafRoom.room` |
| Room at level 0, last round | `q₀ + 2 + Σ deep₀ ≤ 8 C` | `CheckRoom.room₀` |
| Room at level 1, last round | `q₀ + q₁ + deep₁[1] + deep₁[2] + 2 ≤ m₁` | `CheckRoom.room₁` |
| The same at KS | `⌊q₀/4⌋` in place of `q₀` | `CheckRoomHalf.room₁` |
| Low coordinates | `q₀ + q₁ ≤ m₁` (KS: some `d` with `2 q₀ ≤ 8 d`, `d + q₁ ≤ m₁`) | `CheckRoom.queries_low`, `coinFreeBadPruned_degree_prob_le` |
| DEEP counts | `deep₀[0] ≥ 1`, `deep₀[2] ≥ 2` | `CheckRoom.deep_first`, `.deep_fold` |

With 16 lanes at level 1 the blocks have 256 words. `FamilyL.slots` has 16 and 240 in place of 8
and 120, the level-0 rooms have `16 C` in place of `8 C`, and the last round of level 1 reads
`deep₁[2] + deep₁[3]`.

The room predicates also contain the earlier rounds. At each of the six modeled keys with 8 lanes
at level 1 the last round of level 1 is the tightest there.

## What moves with each parameter

| Change | Stays without edits | Numerals that move | What can become open |
| --- | --- | --- | --- |
| `F` (data length) | generic theorems of layers 1–3 | `*_laterCount`, pad counts, `*_goodCount`, coin terms, and the schedule if the policy crosses a step | `hblocks` of the per-key theorems is false until `finalWords` is updated |
| `(C, H, m₁)`, reserve, pad words | generic theorems. If `F` is unchanged, also squeeze and block counts | pad counts, slack of the rooms. New pad words also change `F` | layers 2 and 3 at a key whose room fails |
| `q₀`, `q₁` | generic theorems | the per-key positions bound (100, 114, 159, 29 per million, 43 at KSO, 182 at KSV, 13/50 at KS), exhaustion and release bounds, `laterCount`, squeezes, loop caps | layer 2 when a room fails |
| `deep₀`, `deep₁` | generic theorems, positions bounds, pad counts | `laterCount`, coin counts, squeezes, work bits, block budgets | layer 2 when a room fails |
| 16 lanes at level 1 | the generic theorems listed in [`sixteen-lanes.md`](sixteen-lanes.md#3-what-was-already-generic-in-the-number-of-lanes): hiding given the check, `LeafRoom` and its bounds, coverage without block pads, the generic bound in the random-oracle model | `FamilyL` and `CheckRoomL` in place of `Family` and `CheckRoom`, which fix `lanes₁ = 3`. The second tier counts 120 pairs of positions in a block, not 28. The layout has blocks of 256 words (`KeyOpening.fit_of_occupied_block`), the opening has 20 searches in place of 18, and the policy record is `policyLanes 4` with the widths `traceWorkWidthsLanes 4` | exact coverage with block-pad blocks. At the two payments, every per-key game and the profile, and a replay and a prover model with their layer of temporary products. KSV has the games, the profile and the release theorem (`KeySwitchValidity/`): nothing became open there that is not open at JS2 |
| Layers of temporary products before the opening | the masking argument and the opening layer: `StepList.opening_successOnly_checked_hvzk_capstone` (`StepListKeyOpening.lean`) takes any step list, and `Temporary.schedule` (`TemporaryProducts.lean`) is the list with `k` layers | the committed words, 51 more for a layer of 22 rounds, and through them `F` and the schedule; the coordinates of the batch challenge, `4 (k + 1)` | `Schedule.Honest` for the new list: the final claim through the layers needs a replay and a prover model with layers. Every file written for the Recovery list: the claim chain, the hash layer, the games |
| Products checked together at one point of an interpolation, in place of one sacrifice each ([common#1474](https://github.com/zakura-core/common/pull/1474)) | the opening layer: hiding given the check and the bound on the check are stated for any committed words and any weights of the claim, and the conditions read the geometry only. The masking lemma of the new message, `Interpolated.stage_hvzk` (`InterpolatedProducts.lean`), and hiding given the check for the step list of the variant under its obligations, `Interpolated.opening_successOnly_checked_hvzk_capstone` (`InterpolatedSteps.lean`) | the committed words, 27 to 31 fewer, and with them `F` at KSO, 1003 to 1002; the samples, 56 to 80 fewer; the searches and their bits; the stop term; the Pallas pad words, 143 → 144 and 153 → 154 | For the product trees, nothing at the interactive layer: `Recovery.schedule` reads the flag `Profile.pointwise` there, and the replay, the claim chain and the table model have the new steps, so the step facts follow from `TableFacts` as before (`PointKeys.lean` states it at the two keys with one Pallas product). At the key switch authorization the hashed zero-knowledge statement is an instance as well (`PointKeysRom.lean`). Still to redo: the Pallas products of the five keys with twelve, whose list with the flag is a hybrid and not the pull request's; the Pallas rows for them; the batched binary reduction at the two payment keys, where the binary gates and the layers of temporary products are one reduction with `M = 2`; the hashed games and the numerals of the other six profiles, and completeness, release and publication with the flag at all seven ([section below](#products-checked-together-at-one-point-of-an-interpolation)) |
| Query work | as for `q₀`, `q₁` | the policy decides which counts move | the same |
| Salts on the first tree too | layers 1 and 2 | the hashing term | a bound at the production keys: `keyRealGame` is defined for them, but the theorem for two salted trees is at `2 ^ 15` words only (`RecoveryFinal.lean`) |
| No salts on the second tree | layers 1 and 2. Without block-pad blocks (KS), layer 1 also with the whole folded message, or the columns of the second tree at all positions, in the view (`FoldedHiding.lean`), and the bound on a closed first-tree column given that view (`FoldedLeaf.lean`) | none yet | the whole of layer 3: no game hashes the second tree without salts. With block-pad blocks a new leaf argument is needed as well ([`second-tree-salt.md`](second-tree-salt.md)) |
| Public check | the generic bound of layer 3, for any `PublicCheck`. Layer 1 is stated for checks that imply `Prune.GoodSPruned` | the rejection term | a bound `CheckFailsRare` for the new check. For `.exact` a small one is `ExactCoverageRare`, proved for placements with no block-pad block (KS) and open otherwise |
| Trace-packing basis | all theorems, they take any `DualBasis` | none | `DualBasis` for the new basis |
| Code basis | layer 1 | the positions bounds | the position facts of `beta128`, and layer 3, which is stated at `beta128`. `CoinFreeCantor.lean` studies a basis equal to its own twist |

"Generic theorems" are those stated for a parameter `G`, `S` or `O`:
`opening_successOnly_checked_hvzk_capstone`, `Prune.checkRoom_coinFreeBadPruned_tier2_prob_le`,
`DegreeCount.coinFreeBadPruned_degree_prob_le`, `key_plainLeafLaw`, `key_plainColumnGuess_holds`,
`key_rom_successOnly_chk_finite_security`, `key_rom_exhaustion_prob_le`, `Release.simulation`. The
literals of a key enter in the theorems whose names begin with that key.

## Recipe

1. **Get the schedule.** Evaluate `Spec.KeyPolicy.level` at the new data length, pad words and work
   bits. If the Rust policy itself changed, change the Lean policy first.
2. **Test the conditions in a scratch file**, before editing the library. Both examples below
   elaborate at the present branch.

   ```lean
   import PQZcash.Hinoki.ZK.KeyOpeningSwitch
   open PQZcash.Hinoki.ZK Disclosures LayoutS GoodProb

   -- 2,048 pad words, reserve 1,280, m₁ = 88, at JS2: 258 blocks and too few home slots.
   example : ¬ ∃ A : Family { Geometry.joinSplit2 with finalWords := 258 },
       A.cube = 10 ∧ A.home = 6 ∧ A.laneEnd = 88 := by
     rintro ⟨A, hc, hh, hl⟩
     have h := A.slots
     rw [hc, hh, hl] at h
     exact absurd h (by decide)

   -- Reserve 1,024 at KS: a lane of the cube has 64 coefficients, the last round needs 68.
   example : ¬ Room Geometry.keySwitch.queries₀ (2 ^ 3 * 8) Geometry.keySwitch.deep₀
       Geometry.keySwitch.pins 0 :=
     fun h => absurd h.2.2.2.1 (by decide)
   ```

3. **Edit the literals.** `KeyOpening.lean` has the `Geometry` and `Family` of each key. Commit
   `4f30ef3b` ("use the DKT26 schedule at the Orchard, Sapling and JS5 profiles") is a template for
   a schedule change. After `KeyOpening.lean` come, in the order of the proof, `KeyOpeningRoom`,
   `KeyOpeningComplete`, `LeafRankMembers`, `RecoveryPolicyBits`, `KeyOpeningRust`,
   `KeyOpeningSites`, `KeyPlainRom`, `PlainColumnKeys`, `KeyOpeningRomPlain`, `KeyOpeningRomPallas`,
   `KeyOpeningRomComplete` and `KeyProfilesUncapped`. A new pad region or reserve also changes
   `../Spec/Keygen/FixedMask.lean` and `../TraceRefinement/Internal/{Measured,ZK}.lean`.

   **A new key with 8 lanes at level 1** does not need an edit of these files. `KeySwitchOrchard/`
   is the template: one file for each file of the list, with the literals of the key, then
   `Profile`, `ProfileRom` and `Release` once the profile of the relation is measured, and the
   policy record in `../Spec/Keygen/BeepPolicy.lean` with its comparison in
   `../TraceRefinement/Internal/ZKKeySwitchOrchard.lean`. What to measure at key generation and
   on one honest proof: the data words and the policy record; the profile of the relation
   (`KeySwitchOrchard/Profile.lean` has the list); the number and the bits of the searches. Each
   numeral of a bound is then forced by the build, as in step 5.

   **A new key with 16 lanes at level 1** and no temporary products follows `KeySwitchValidity/`
   in the same way. Its geometry, its member of `FamilyL`, the rooms `CheckRoomL` and `LeafRoom`
   and the bound on the pruned check go beside those of the three keys in `KeyOpeningWide.lean`
   and `KeyOpeningWideRoom.lean`; its policy record is `policyLanes 4` in
   `../TraceRefinement/Internal/ZKWide.lean`; `hblocks` counts blocks of 256 words. No general
   theorem needs an edit. A key with temporary products or a fold raise is not covered by this.
4. **Rebuild** with `lake build PQZcash MetaCheck CensusCheck --wfail`.
5. **Read the first failure.**
   * `Family.*`, field `slots`, `cube_home_le` or `laneEnd_le`: there is no placement.
   * `*_leafRoom`: the unsalted first tree loses its argument, and with it layer 3.
   * `*_room_pins`: no room at level 0. `*_roomL`, `keySwitch_roomH`: no room at level 1.
   * `*_laterCount`, `*_goodCount`, `*_squeezes`, `*_keyBlocks`: a literal to update, not a problem.
   * `*_tier2_prob_le`, `*_degree_prob_le` at the numeral step: the bound is weaker than the
     stated numeral. State the new one, and follow it into the exhaustion and release bounds.
6. **Check the statement, not only the build.** The numerals of `Release.lean`, `PLAN.md` and
   `TrustBoundary.lean` must say the same.

## Changes already studied

The study (2027-01-01) used scratch Lean files that are **not in the library**. Marks:

* **PROVED**: elaborated in such a file against this development, with no `sorry`. The
  statements below elaborate at `995f89f8`. They prove the conditions, not a full set of per-key
  theorems.
* **COMPUTED**: integer arithmetic outside Lean. **EVAL**: the value of a Lean definition by `#eval`.
* **READ**: read in the Rust at common `a71b2fe4`. **INFERRED**: an argument, not machine-checked.
* **MEASURED**: counted in runs of the exact-coverage harness on the Rust at common `a71b2fe4`
  ([`exact-coverage.md`](exact-coverage.md)), or of the second-tree salt harness built on it
  ([`second-tree-salt.md`](second-tree-salt.md)); not a proof.

"Holds" means that the conditions of layers 2 and 3 above hold at that member and schedule. The
study was made at the five keys of `KeyOpening.lean`; only the row that names KSO speaks for it.

| What if | Answer | Status |
| --- | --- | --- |
| 2,048 pad words, reserve 1,280, `m₁ = 88` as at `a71b2fe4` | No key is covered. The four Recovery keys have no placement: 746, 774, 910 and 1,046 copied pads for 720 home slots. KS has a placement, but level 1 needs 50 blocks and has 45 | PROVED |
| 2,048 pad words, reserve 1,024 | The four Recovery keys hold at `m₁ = 75` (any of 71 to 75). At `m₁ = 88` JS5 has 86 slots too few. KS fails | PROVED |
| Least pad words for KS | 2,816, for example with reserve 1,152 or 1,280 | member PROVED, that no smaller region works COMPUTED |
| Reserve 1,024 with 3,072 pad words | Holds at the four Recovery keys, level-0 slack 18, 17, 14 and 17. KS fails: it needs 68 coefficients of 64 | PROVED |
| Reserve 1,152 with 3,072 pad words | Holds at all five keys studied, KS with 68 of 72. The Rust at `a71b2fe4` asks for a multiple of 256, so 1,280 is the least reserve that it can express and the model accepts at KS | PROVED, the multiple is READ |
| Is the Rust's own guard enough (disclosed values + 16 ≤ pads)? | No. The room conditions imply it. KS with reserve 1,024 passes it and fails level-0 room | PROVED |
| More queries at KS, placement and DEEP counts fixed | Room for 9 more at level 0, or 2 more at level 1, or 1 more at each | PROVED at the edges |
| More DEEP points at KS level 1 | `3, 3, 3` fits with no slack | PROVED |
| One more query at a Recovery key | Room is left, but the per-key positions numeral (100, 114, 159 or 29 per million) has to be restated | PROVED |
| Query work 17 instead of 18 | The queries and DEEP counts stay at OrchardRecovery, SaplingRecovery and JS5. JS2 moves to 33 / 26 queries and `3,3,3` at level 1, with positions bound 113.6 per million. Every condition holds | schedule PROVED from `Spec.KeyPolicy.level`, rooms and bound COMPUTED |
| Data grows or shrinks by one block | JS2 (`F = 266`) and KS (`F = 53`) change schedule at once. The schedule is constant for `F` in 268–304 (Orchard), 426–451 (Sapling), 535–605 (JS5), 963–1007 (KSO, `F = 1003`; its 2¹⁷ packed words hold 1,024 blocks) | EVAL |
| Is the Orchard key switch, `KeySwitchOrchardKey`, covered as the Recovery keys are? | Yes, at the production constants (3,072 pad words, reserve 1,280, `m₁ = 88`) and the DKT26 schedule (37 / 28 queries). Every condition holds: 1,427 copied pads for 1,680 home slots, 51 of 80 at level 0, 73 of 88 at level 1, 43 of 80 for a closed column. Positions bound 43 per million, games within 2⁻¹⁴⁹, exhaustion (44 / 10⁶)ᶜ + 2⁻¹⁴⁹, one publication 44 / 10⁶ + 2⁻¹⁴⁸. The variants of the rows above (other pad words, reserves, query work) were not studied at this key | PROVED, in the library (`KeySwitchOrchard/`); the geometry and the profile MEASURED at `a71b2fe4` and copied |
| Is the key switch validity, `KeySwitchValidityKey`, which has 16 lanes at level 1, covered as the keys with 8 lanes are? | Yes, at the production constants (3,072 pad words, reserve 1,280, first block-pad block 88, blocks of 256 words) and the DKT26 schedule with four folds at level 1 (37 / 28 queries). Every condition holds: 1,591 copied pads for 1,680 home slots, 51 of 80 at level 0, 73 of 88 at level 1, 43 of 80 for a closed column. Positions bound 182 per million, games within 2⁻¹⁴⁹, exhaustion (183 / 10⁶)ᶜ + 2⁻¹⁴⁹, one publication 183 / 10⁶ + 2⁻¹⁴⁸. No step failed or needed a new idea at 16 lanes. Exact coverage is open, with 375 block-pad blocks, so the 183 per million is the rejection bound of the conservative test. The conditional bounds under `CoinFreeIndepPruned` and the variants of the rows above were not studied at this key | PROVED, in the library (`KeySwitchValidity/`); the geometry and the profile MEASURED at `a71b2fe4` and copied |
| Which nonzero coins does the coverage proof use? | 15 at 16 and 8 lanes: every fold challenge and weight scalar of both levels (8 and 6), and the scalar at the switch | that a passing pruned check makes them all nonzero is PROVED, that the proof uses each is by reading it |
| Which does the Rust at `a71b2fe4` reject? | 4, the fold challenges of level 0. The other 11 are zero with probability at most 11 / 2¹²⁸. With one draw at a time set to zero, at one position pattern each of JS2 and KS, only a zero fold challenge of level 0 leaked; no other single zero did ([`exact-coverage.md`](exact-coverage.md) §5.4, §7). That measures single zeros at two keys; it is not a proof | READ, COMPUTED; the zeros MEASURED |
| Lane pads on every occupied block at JS2, so that nothing is charged for the positions | With 14 home blocks there is no such placement: 1,936 copied pads for 1,680 home slots. With 17 home blocks (a pad region of 27 blocks, 3,456 words, and `F = 269`) `ExactCoverageRare` holds for every pattern of positions with `η = 57 / 2¹²⁸ + 30 · 34,432 / 2¹²⁸`. Supplied: the `Family` record and `CheckRoom₀`. No release theorem was instantiated, and the schedule at 269 blocks was not re-evaluated | PROVED from `exactCoverageRare_lanePads`; the schedule INFERRED |
| First tree without salts at the three keys with 16 lanes at level 1 | The room for a closed column holds, 43, 41 and 43 of 80 at the payments 2×2 and 5×5 and the key switch validity, and with it the rank bound. At the key switch validity the games with an unsalted first tree are in the library and are within 2⁻¹⁴⁹ (`KeySwitchValidity/PlainRom.lean`, `ProfileRom.lean`). No game at the two payments is in the library. The generic bound in the random-oracle model was instantiated at the opening of the payment 2×2 in a scratch file, with `TableFacts` and the sizes as hypotheses, and it does not cover temporary products ([`sixteen-lanes.md`](sixteen-lanes.md)) | room and rank PROVED, in the library; the games at the key switch validity PROVED, in the library; the instance at the payment 2×2 PROVED in a scratch file at `75c8186f` |
| Temporary-product layers: the masked product sumcheck that the two payments run for their temporary products, one layer of 22 rounds each | No new kind of disclosure was found. Each message of a layer is the verifier's coin or a clear value plus a committed mask word that masks nothing else, in the kinds of the ordinary gate sumcheck. The words are data words of the opening, not pad words, and the opening is changed only through the number of committed words. In the model, hiding given the check holds for the step list with any number of layers, at any opening that holds the committed words, and at the measured openings of the two payments. It assumes the obligations of the honest prover on that list, which include the final claim, and the unit word of the query. Both are proved for no model of a prover, since no replay or prover model with layers exists; a degenerate model that sends zeros shows that they hold together. The identity that moves a claim through one level and through all levels, and the verifier's invariant through one level, are proved on their own ([`temporary-products.md`](temporary-products.md)) | the join and the algebra PROVED, in the library; the description of the layer READ at `a71b2fe4`; the counts printed by the key probe of [`sixteen-lanes.md`](sixteen-lanes.md#2-the-three-keys-measured), which is not one of the two harnesses that MEASURED names here; the claim along a run INFERRED; a payment proof is not covered |
| Lane pads on every occupied block at the same three keys | With the present 7 home blocks there is no such placement. With 16, 26 and 31 home blocks (5,376, 7,936 and 9,216 pad words, `F` = 258, 413 and 487) `ExactCoverageRare` holds for every pattern of positions with `η = level₀Bound`, at the production queries, DEEP counts and tree sizes. At the payment 2×2 the 258 blocks are 66,048 words, more than its 2¹⁶ packed words | PROVED in the library at the payment 2×2, as a what-if member that is not the placement of any key (`whatIfPayment2_exactCoverageRare`, `Check/LanePadsFamily.lean`), and in a scratch file at the other two; that the domain is exceeded COMPUTED; the schedule at the new `F` not evaluated |
| Does the rank bound on the closed first-tree columns need a guard? | No. `leaf_rank_novel_capstone`, a lower bound on the rank of a closed column of level 0 modulo the view, holds for all coins. It is a rank bound, not a hiding statement | PROVED, in the library |
| Drop the second-tree salt | KS: for every pattern of opened positions, the sent values together with the whole folded message, and so every leaf input of the second tree, have a law that does not depend on the witness, outside an event of the field coins of probability at most 57 / 2¹²⁸ + 30 · 6,784 / 2¹²⁸ (`Release.keySwitch_foldedCoverageRare`, `Check/FoldedCover.lean`). The general-position condition follows from the predicate of level 0 that coverage already used (`LayoutS.level0ForcedRel_of_h`, `GoodS.lean`). In the interactive model, what the retrying prover of `keySwitch_successOnly_checked_hvzk_capstone` publishes, with the columns of the second tree at all positions in the clear, has the law of a simulator without witness (`Recovery.keySwitch_bare_successOnly_checked_hvzk_capstone`, `FoldedKeySwitch.lean`; the variant without `checked` is for a prover that retries on the test of level 0 only), and a closed column of the first tree keeps the guess bound \|F128\|^-(8 − j) given that view (`keySwitch_leaf_bare_guess_prob_le`, `FoldedLeaf.lean`). These hold for every placement with no block-pad block. **No game in the random-oracle model hashes the second tree without salts**: the coins of these theorems are drawn, not hashed, and layer 3 is open for such a game. In the hashed protocol the second root must be hard to find before it is sent, which is an open statement, so these theorems do not yet justify removing the salt; the remaining steps and that statement are in [`second-tree-salt.md`](second-tree-salt.md) §8.1. Block-pad keys (JS2 and the other three Recovery keys; KSO and KSV also have block-pad blocks and were not studied): every closed leaf measured keeps `t₁ = 7` field elements of entropy, except on a structural family of positions of probability 2⁻⁷²·⁸ at JS2. That nothing else lowers a leaf rests on a conjecture about two curves, with no proof | KS: coverage, hiding in the interactive model and the first-tree bound PROVED, in the library; the game in the random-oracle model not written; MEASURED in 214 openings. Block-pad keys MEASURED at JS2 only, the family's probability COMPUTED from a measured law |
| Check all masked products of a reduction at one point of an interpolation, as [common#1474](https://github.com/zakura-core/common/pull/1474) does for the product trees and for the Pallas products | Covered at the interactive layer and the opening layer, under the obligations of an honest prover, which are proved for no model of a prover of the variant: the step list is `Interpolated.schedule`, simulated by `Interpolated.simulated`, with hiding given the check by `Interpolated.opening_successOnly_checked_hvzk_capstone`. No kind of step is added: the record of the two evaluations is the pair divided by a public weight. No leak was found. The two evaluations are uniform whatever the masks of the products are, at every point that the Rust does not reject, and their view is that of an ordinary masked message; the honest committed products pass the new check at every point. The opening layer is not touched: the policy record is the same at six openings, and at KSO one occupied block goes and every condition holds. For the product trees the Recovery list itself has the change behind the flag `Profile.pointwise`, with its replay, claim chain and table model, and at the key switch authorization and SaplingRecovery, where that is the whole change, hiding given the check holds for the table model under `TableFacts`, which today's hashed key statements rest on (they derive it from assumed facts on the compiled circuit) (`keySwitch_atPoint_successOnly_checked_hvzk_capstone`, `saplingRecovery_atPoint_successOnly_checked_hvzk_capstone`). At the key switch authorization the hashed zero-knowledge statement holds as well, with the bound of today (`PointKeysRom.lean`). The Pallas products of the other five keys, the hashed games of the other six profiles and their numerals are not stated ([section below](#products-checked-together-at-one-point-of-an-interpolation)) | the masking lemma, the identities of the checks and the two theorems of the list PROVED, in the library (`InterpolatedProducts.lean`, `InterpolatedChecks.lean`, `InterpolatedSteps.lean`); the step READ at common `3d36b750e`; the policy records EVAL; the conditions at KSO PROVED in a scratch file at `56d1a472`; the data words and samples EVAL on a modified count, the other counts COMPUTED; at KS the committed words, the searches with their bits and the 56 fewer samples MEASURED on one honest proof at `3d36b750e` ([below](#measured-at-the-pull-request)); that a prover of the variant meets the obligations INFERRED; no other key was run |

What binds: KS is the tight key in both room conditions. It leaves 2 blocks at level 1 (51 of 53)
and 12 coefficients at level 0 (68 of 80). The tightest key with `CheckRoom` is KSO, with 73 of 88
and 51 of 80 (`KeySwitchOrchard/Opening.lean`), and KSV has the same two numbers under
`CheckRoomL` (`KeyOpeningWideRoom.lean`); SaplingRecovery has 72 of 88 and 50 of 80
(`KeyOpeningRoom.lean`). The home slots bind the other way: KS copies 232 pads into the 1,680 home
slots, JS5 990 and KSO 1,427.

## A variant with no charge for the positions

`exactCoverageRare_lanePads` (`Check/LanePads.lean`) is the one result here that asks nothing of
the opened positions. It applies to every placement with no block-pad block, `m₁ = F`
(`Family.blockBlocks_eq_zero_iff`), and needs only the level-0 half of the room conditions,
`CheckRoom₀`. KS is such a placement. For another geometry, give the `Family` member and
`CheckRoom₀`:

```lean
import PQZcash.Hinoki.ZK.Check.KeySwitchFree
import PQZcash.Hinoki.ZK.KeyOpeningRoom
open PQZcash.Hinoki.ZK Recovery LayoutS Disclosures GoodProb NovelCoins

def G269 : Geometry := { Geometry.joinSplit2 with finalWords := 269 }
def A : Family G269 where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 17
  laneEnd := 269
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

theorem room : CheckRoom₀ G269 A.placement (2 ^ 18) where
  lanes₀ := by decide
  final_pos := by decide
  words := by decide
  cube_first := A.cube_first
  room₀ := ⟨by decide, by decide, by decide, by decide, trivial⟩
  queries_pins := by decide
  deep_first := by decide
  queries₀_le := by decide
  size₀ := by decide

example {ι : Type} [Fintype ι] [DecidableEq ι] (D : LayoutS.DataLayout A.placement ι) :
    ExactCoverageRare D Novel.beta128 (2 ^ 18) (2 ^ 17) ⟨0, by decide⟩ ⟨1, by decide⟩ ∅
      (level₀Bound G269) :=
  exactCoverageRare_lanePads ((Family.blockBlocks_eq_zero_iff A).mpr rfl) room D (2 ^ 17) _ _
    (by decide)
```

The family needs `8 (F − C − H) ≤ 120 H` for such a member, so the pad region grows with the
data: about `1,280 + 128 ⌈8 (F − C − H) / 120⌉` words.

Not answered here: whether a variant that fails a condition leaks. That is the question of exact
coverage. [`exact-coverage.md`](exact-coverage.md) measures it at the present geometry of JS2 and KS.

## Products checked together at one point of an interpolation

Studied 2027-01-02. The Rust is [common#1474](https://github.com/zakura-core/common/pull/1474) at
`3d36b750e`, read; it was run at the key switch authorization only, with print probes
([below](#measured-at-the-pull-request)). Source paths are relative to `crates/hinoki/src`. The
marks are those of [the section above](#changes-already-studied), with READ at that revision
and MEASURED for a number that a probe printed. The scratch
file elaborates at `56d1a472` and is not in the library. The numbers of committed words are the
measured ones of the seven profiles, so they speak for the keys at common `a71b2fe4` (`main`,
five commits after the base `82058d492` of the pull request; the sources of the pull request
merge into it without conflict). The numbers are for the change applied to that revision.

The pull request was merged into `main` as the squash `5b9a89a25`. In the Hinoki sources it
differs from the studied `3d36b750e` only by an explicit rejection of `rho <= 2m` on the Pallas
side (`proof/reductions/masked_pallas.rs`), a comment, the chunk size of a parallel loop, and
tests, fixtures and docs. This was checked by reading the two patches, not by a build or a run.

### What changes

A masked product sends its operands as `l + a` and `r + b`, with committed masks `a`, `b` and
their committed product `c`. Before the change each product also had a second committed triple
`(a', b', c')` and sent two differences after a challenge `τ` (`Triple.lean`). After it, `M ≥ 2`
products of one reduction share one check [READ]:

* The masks are `a₀ … a_M`, `b₀ … b_M`: one pair for each product and one more pair that masks no
  operand. `A` and `B` are the polynomials of degree at most `M` through them at the nodes
  `0 … M` (the field elements with these bits in `F128`, these integers in the Pallas field).
* The committed products are `c_j = A(j) B(j)` for `j = 0 … 2M`. For `j < M` that is `a_j b_j`.
  The prover draws all words and overwrites these (`Layout::prepare`,
  `pcs/gkr/transcript_masks.rs:198-214`, `proof/reductions/masked_pallas.rs:165-183`).
* After the last product the verifier's point `ρ` is sampled, and the proof stops if `ρ` is one
  of the nodes `0 … 2M`. The binary field has a test for it (`transcript_masks.rs:372-374`).
  On the Pallas side it is a side effect: the weights are not defined at a node
  (`masked_pallas.rs:428-429`). Then the prover sends `u = A(ρ)` and `v = B(ρ)`. Nothing else
  is sent.
* The verifier records three forms that are linear in the committed words: `u` and `v` against
  the masks with the weights of the nodes at `ρ`, and `u v` against the `c_j` with the weights
  of the `2M + 1` nodes (`transcript_masks.rs:388-395`, `masked_pallas.rs:447-470`). They join
  the final claim with the product checks, as the checks of a sacrifice did.

Where it applies at the seven openings [READ, with the profiles of `KeyProfiles.lean`]:

| Reduction | `M` | Before | After |
| --- | --- | --- | --- |
| Product trees | `rowsLog + 1`: 17, and 15 at KS | a sacrifice for each layer | one check at `ρ`, sampled after a search of 7 bits |
| Pallas products, JS2, JS5, OrchardRecovery, KSO, KSV | 12 | a product sumcheck of 4 rounds and one sacrifice | one check at `ρ`, sampled with no search |
| Pallas product, SaplingRecovery, KS | 1 | its own sacrifice | the same |
| Binary gates | 1 | its own sacrifice | the same |

With temporary products the binary gates and their layers are one reduction
(`binary_sumcheck.rs:105-106`, `:244-251`, `:330-331`), so the two payments have `M = 2` there.
At the seven openings this reduction never checks at a point.

For `M` products:

| | Words | Fresh | Derived | Sent | Challenges |
| --- | --- | --- | --- | --- | --- |
| A sacrifice each | `6M` | `4M` | `2M` | `4M` | `M` |
| Product sumcheck, `r = ⌈log₂ M⌉` (Pallas, `M ≥ 4`) | `3M + 2r + 6` | `2M + 2r + 4` | `M + 2` | `2M + 2r + 4` | `2r + 1` |
| One point | `4M + 3` | `2M + 2` | `2M + 1` | `2M + 2` | 1 |

In each row the field elements sent are as many as the fresh words. No row has a spare word.

### Why the new message hides

`u` is a combination of masks that earlier messages have read, plus `a_M` times the weight of
node `M` at `ρ`. That weight is zero exactly when `ρ` is one of the nodes `0 … M - 1`
(`Interpolated.weight_ne_zero_iff`), and the Rust rejects those points before `u` is sent. So
`(u, v)` is an ordinary masked message whose pad is `(a_M, b_M)` scaled by a public nonzero
scalar:

* `Interpolated.map_uniform_valueAt_pair`: the pair is uniform when `(a_M, b_M)` is, whatever
  the other masks are [PROVED, in the library].
* `Interpolated.evaluations_hvzk_capstone` and `Interpolated.stage_hvzk`: its view is that of
  `Mask.simLaw`, for every private state, at every public state whose point is outside the
  first `M` nodes. It is `Mask.mask_hvzk_capstone` with a homomorphism of the pad that is read
  from the public state [PROVED, in the library].
* `Interpolated.valueAt_products`: the committed `c_j` interpolate to `u v` at every `ρ`. So
  the third form vanishes for the honest words, and its outcome says nothing [PROVED, in the
  library].
* `Interpolated.valueAt_node`: at a node `j < M` the evaluation is `a_j`, which with the masked
  operand gives the operand of product `j`. That is the case that the rejection excludes
  [PROVED, in the library].

The `c_j` with `j > M` are functions of all the masks and are never sent. They are committed
data words, as `c` and `c'` were, and reach the view through the final claim and the opening
only. Within the reductions `(a_M, b_M)` is read by `u`, `v` and the `c_j` and by nothing else
[READ]. Like every pad it is a committed word, so it also enters the final claim and the
opening. A stop at a node depends on public values of the transcript only, and the crate does
not retry.

### Which conditions it touches

* **Layer 1.** `StepList.opening_successOnly_checked_hvzk_capstone` is for any list of steps of
  `Schedule.Kind`, any committed words and any query. The new message is not a step of
  `Schedule.Kind` as the Rust sends it: `Kind.mask` fixes the identity where the new message
  has the weight, and `ProverModel.data` cannot read `ρ` to take the scaled pad as the
  committed word. `InterpolatedSteps.lean` has the list without a new kind: the point is a
  `coins` step and the two evaluations are a `mask` step of two elements. The list fixes the
  kinds only. The rule of the point and the clear values of the evaluations belong to the
  replay and to the prover model, which are parameters of its theorems. The intended ones are
  the rule `Interpolated.pointRule`, which stops at a node, and the clear values
  `Interpolated.normal`: then the record is the pair divided by the weight, a public nonzero
  scalar past the point, with the last pair of factors as its pad
  (`Interpolated.sent_evaluations`, `announce_eq_smul_normal`). Only the model of
  `InterpolatedAlone.lean` has this rule and these clear values. The theorem at this list is
  `Interpolated.opening_successOnly_checked_hvzk_capstone` [PROVED, in the library]. Its
  hypotheses are those of the list with temporary products: the obligations of an honest
  prover on the new list, which are proved for no model of a prover of that list, and the
  unit word of the query, which trace packing gives and the change does not touch.
  For the product trees the Recovery list has the change behind a flag of the profile
  (`Profile.pointwise`, read through `Profile.pointTrees`): the layers send masked children
  with no sacrifice, and the trees close with the point, the two evaluations and the batch
  weights. The rule of the point is `Interpolated.pointRule`, a stop without a reason: a
  `coins` step may now stop with or without one (`Kind.Rule`, `Kind.Stopped`). The replay
  records the check of each product and the three forms at the point, the mask words are the
  factors and then the values of the product at the nodes (`treeMaskWords`), the invariant of
  the claim chain holds at the new steps (`inv_gkrKids`, `inv_gkrEvals`,
  `inv_gkrFinishPoint`), and the table model sends `Interpolated.normal` of the factors for
  the two evaluations. `TableFacts` does not mention the new steps and
  `TableFacts.stepFacts` proves their facts, so `StepFacts`, and with it the obligations of
  an honest prover, follow from `TableFacts` for a profile with the flag as without it. At
  the key switch authorization and SaplingRecovery, which have one Pallas product, the list
  with the flag is the whole step list of the pull request (`PointKeys.lean`), and hiding
  given the check there holds for the table model, with the bound on the committed words,
  `TableFacts` and every header possible [PROVED, in the library, on the study branch].
  Today's hashed key statements rest on `TableFacts` too, derived from assumed facts on the
  compiled circuit; today's interactive theorem is wider, since it takes `StepFacts` for any
  prover model. At the other five keys
  the list with the flag is a hybrid that is no protocol of the Rust, since the pull request
  also checks their twelve Pallas products at one point.
  For the new steps by themselves the obligations are proved: `InterpolatedAlone.lean` has `n`
  masked pairs of factors with public products, the point, the two evaluations and the batch
  weights, a prover that commits the `4n + 3` words and a verifier whose claim batches the
  `n` product checks and the three forms, and `Interpolated.Alone.honest` proves
  `Schedule.Honest` for them, so `Interpolated.Alone.simulated` assumes nothing about the
  prover [PROVED, in the library]. It is over the binary field and is not a prover of Hinoki.
* **Layer 2.** `CheckFailsRare` is a bound for every weight functional, and `CheckRoom`,
  `CheckRoomL`, `CheckRoomHalf`, `LeafRoom` and `Family` read the geometry. The policy record
  but for the data words is the same at JS2, OrchardRecovery, SaplingRecovery, JS5, KS and KSV
  [EVAL]. At KSO the 125,172 words occupy 978 blocks in place of 979, so `F`, the number of
  occupied blocks of 128 words, is 1002 for 1003. The margin is 12 words: the count is 12
  below the boundary 125,184, and a relation 13 words larger keeps `F = 1003`. At `F = 1002`: 914
  block-pad blocks, 2,818 live pads, 1,850 views, the same queries, DEEP counts and search
  widths [EVAL]; the placement `(10, 14, 88)` exists (1,426 copied pads for 1,680 slots) and
  both rooms hold as before, 51 of 80 and 73 of 88 [PROVED in a scratch file]. The hypothesis
  `hblocks` of the KSO theorems, 979 data blocks, is false for the new count.
* **Layer 3.** The games hash the Recovery step list, and their statements are for every
  profile: the chains, the sites and the bound read the profile through its step list and
  take the numbers of samples and of searches as hypotheses. At the key switch authorization
  the statement with the flag is an instance, with the number `1 / 2 ^ 152` of today's
  (`keySwitchKey_atPoint_firstUpper_profile_rom_chk_finite_security`, `PointKeysRom.lean`)
  [PROVED, in the library, on the study branch]. No statement of this layer needed a second
  form for the flag; the numerals are new. The record of the two evaluations is the pair
  `(u, v)` of the Rust divided by the weight `l_M(ρ)` of the last node. The statements in
  the random-oracle model publish and hash the weight times the record, the pair itself by
  reading: the rounds of the step list apply a public map to the message of the round after
  the point, which reads `ρ` from the verifier's coins, in the real and in the simulated
  game alike (`Recovery.Decoder.sendMap`, `RecoveryRom.lean`; `Recovery.Decoder.shown_evals`,
  `PointEvalsRounds.lean`). A framer could not do this: it decides only what the transcript
  absorbs, and the published messages are `ser` of the round messages, which does not see
  `ρ`. The interactive capstones of `PointKeys.lean` do not go through these rounds and
  still publish the record. None is stated at another key.

### Numerals that move

The data words are `dataWords` with `4M + 3` for `6M` in the mask words of the product trees
[EVAL]; the keys with 12 Pallas products also gain one Pallas pad word, which is two witness
words [COMPUTED from the layout of the Rust]. The samples are `nRounds` of the step list with the
kinds of the changed steps replaced: no challenge at a layer of the product trees, `1 + (M + 3)`
elements at `gkrFinish`, and one Pallas element for the steps of the product sumcheck [EVAL; the
replacement is a reading]. The searches are [COMPUTED] from `labelSites` and `work_bits`.

| Opening | Data words | `F` | Samples, `rustCnt` | Samples, `upperCnt` | Searches of the compact proof |
| --- | --- | --- | --- | --- | --- |
| JS2 | 30,916 → 30,887 | 266 | 716 → 636 | 701 → 621 | 357 → 341 |
| OrchardRecovery | 34,525 → 34,496 | 294 | 732 → 652 | 717 → 637 | 369 → 353 |
| SaplingRecovery | 51,932 → 51,901 | 430 | 720 → 656 | 703 → 639 | 370 → 354 |
| JS5 | 69,332 → 69,303 | 566 | 764 → 684 | 747 → 667 | 394 → 378 |
| KS | 3,692 → 3,665 | 53 | 614 → 558 | 603 → 547 | 300 → 286 |
| KSO | 125,201 → 125,172 | 1003 → 1002 | 768 → 688 | 751 → 671 | 395 → 379 |
| KSV | 115,377 → 115,348 | 463 | 768 → 688 | 751 → 671 | 395 → 379 |

* The data words of KS and SaplingRecovery are proved for the witness words of today's keys
  (`keySwitchKey_atPoint_dataWords`, `saplingRecovery_atPoint_dataWords`). At KS the `3,665`,
  the `286` searches with their bits and the `56` fewer samples are [MEASURED]
  ([below](#measured-at-the-pull-request)), and `558` and `547` are proved for the step list
  (`keySwitchKey_atPoint_nRounds`, `keySwitchKey_atPoint_upper_nRounds`). The other rows are
  not measured with the change applied.
* The search for `ρ` of the product trees has 7 bits where each `τ` had 2, and the search of
  the batch challenge 6 bits where it had 8: it has `M + 3` coordinates in place of `4M`. No
  search is wider than the 9 bits of trace packing, as before.
* The Pallas pad words are 144 for 143 (JS2, OrchardRecovery) and 154 for 153 (JS5, KSO, KSV):
  `4 · 12 + 3 = 51` words for the products where the product sumcheck had 50.
* A stop of the step list was a zero `τ`. It is now a `ρ` among `2M + 1` nodes: at most
  `36 / 2 ^ 128` in `F128` where the bound had 18 (32 for 16 at KS), and 25 points of the
  Pallas field where it had one zero. For the product trees the counts are proved at the two
  keys with one Pallas product (`keySwitchKey_atPoint_stopCounts`,
  `saplingRecovery_atPoint_stopCounts`): `f128StopCount` counts one stop for each node, and
  `f128Zero` is the largest probability of one value of a challenge, which is `1 / 2 ^ 128`
  for the decoder of the Rust as before.
* The round challenges of the Pallas gate are not touched: the rounds, their degrees 5 and 2,
  their searches and the short challenge stay. `ρ` of the Pallas side is a sample of 64 bytes
  with no search, as `τ` was. The bound 256 of the short challenge is on the degree of a gate
  round and meets none of the new numbers.

### What a full treatment needs

1. Done without a new kind (`InterpolatedSteps.lean`): the step list for every profile, its
   simulation and hiding given the check, under the obligations of an honest prover; and the
   obligations themselves for the new steps alone (`InterpolatedAlone.lean`). A
   constructor of `Schedule.Kind` for a pad scaled by a scalar of the log would put the pair
   itself into the record. It needs a case in about 55 match arms of 11 files and buys no law.
2. Done for the product trees, by the flag (above): the replay with the three new forms, the
   claim chain, the layout of the mask words, the stops and the searches of the new steps.
   Left: the Pallas products, which need the Pallas rows without the product sumcheck and
   the Pallas pad words, and the decoders. As first written, for a prover of the list: the
   replay with the three new forms, the claim chain
   (`Interpolated.valueAt_products` is its identity, as in `Alone.claim_of_lists`), the layout
   of the mask words and of the Pallas pad words, the Pallas rows without the product
   sumcheck, the stops, the sites and the decoders. These files are written for
   `Recovery.kind p` and `Recovery.schedule p`, not for a list: only the `StepList` theorems
   are generic. So the variant needs either the stack restated for `Interpolated.schedule`,
   or the Recovery list itself made to depend on a flag of the profile, which changes pinned
   definitions. 31 files name a step or a count that changes.
3. The numerals of the seven profiles, and `KeySwitchOrchard/` at 1,002 blocks. Done at KS
   for the zero-knowledge statement (`PointKeysRom.lean`).
4. The executable specification of the prover and the two captures, which are in the old wire
   format.

This is the size of the change that gave the keys with one product their branch
([`key-profiles.md`](key-profiles.md), section 5), on both reductions.

### Measured at the pull request

At the key switch authorization only. The sources of the pull request at `3d36b750e`, and of
its base `82058d492`, were copied to a scratch folder (`git archive`), and print statements
were added there: the layouts of the mask words and the policy at key generation, and in a
proof each search (its kind, its bits, the number of coordinates) and each sample (its
bytes). No source of the protocol was changed otherwise and nothing was merged. The example
that records a trace is on `main` after the base and is not in the pull request, so it was
not used. The run is one test of the crate:

```
cargo test --offline --release -p zakura-orchard --features recovery-circuit,test-rigidity \
  --lib --no-run
<test binary> --exact pq_shielded::key_switch::authorization::tests::proves_each_vector \
  --test-threads 1 --nocapture
```

The numbers of a proof are those of the prover of the first vector. The head was run three
times. The probe patch and the scripts that printed and compared these numbers are not in
the repository.

| | Base `82058d492` | Head `3d36b750e` | In the model with the flag |
| --- | --- | --- | --- |
| Committed words (`data_words` of the policy) | 3,692 | 3,665 | `keySwitchKey_atPoint_dataWords` |
| Witness words | 2,941 | 2,941 | the same |
| Mask words of the product trees; checks | 540; 60 | 513; 18 | `Profile.gkrWords`; `M + 3` |
| Mask words of the binary gates; checks | 41; 4 | 41; 4 | not touched |
| Mask words of the claim, with the two of each of 20 rounds | 621 | 594 | 594 |
| Pad addresses, 31 Pallas pad words, one Pallas product | | the same | `keySwitchKeyAddresses` |
| Policy but for the data words | | the same | the geometry |
| Searches of the compact proof | 300: 295 of 2 bits, then 4, 5, 6, 8, 9 | 286: 280 of 2 bits, then 4, 5, 6, 6, 7, 9 | `keySwitchKeyPointCompactBits` |
| Searches of the circuit transcript; of the opening | 34; 18 | 34; 18 | 34; the opening is not touched |
| Samples of 16 bytes in the product trees | | 56 fewer | `614 → 558`, `603 → 547` |

All rows are [MEASURED] in the two middle columns. "The compact proof" is the model's name for
the searches of the challenges of an `Exchange`; the key switch authorization has no compact
opening work in the Rust (no selections, `circuit/relation/mod.rs:1566` at `2e9acf38a`), so
its nonces there are 8 bytes and no search is capped: the model's cap `2 ^ 16` on these
searches is the model's alone [READ]. Between base and head the events before
the opening differ in one place: 15 searches of 2 bits with one sample each and a search of
8 bits with 60 samples become a search of 7 bits with one sample and a search of 6 bits with
18 samples. The site lists of the model without and with the flag
(`keySwitchKeyUpperSites`, `keySwitchKeyPointUpperSites`) differ in the same place by the
same events [COMPUTED, by a script on the printed lists].

The order: the 320 searches before the opening, with their kinds and bits, are those of
`keySwitchKeyPointUpperSites` in order, and the numbers of samples of 16 bytes between two
searches agree in 319 of the 321 gaps. The Rust has two more before the first search and two
more after the last, as at the base, where the same comparison gives 334 searches in order
and the same two gaps [COMPUTED, by a script, on one proof; no theorem states it].

Not measured: the numbers `558` and `547` themselves, since the Rust draws samples that are
not steps of the list (those four, a sample of 32 bytes before each search of the circuit
transcript, and samples of 8 bytes whose number varies between runs); the number of samples
of the opening, which varies by one between runs; SaplingRecovery and the other five keys;
the proof size (the fixtures of the test are proofs of different sizes for reasons that are
not the change alone).

Not examined: soundness of the new check; the two payments; any key but the key switch
authorization with the change applied.

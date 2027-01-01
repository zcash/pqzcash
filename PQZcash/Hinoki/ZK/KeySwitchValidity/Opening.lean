module

public import PQZcash.Hinoki.ZK.KeyOpeningWideRoom

@[expose] public section

/-!
# The opening of the key switch validity: where its geometry, placement and rooms are

The key switch validity, the production key `KeySwitchValidityKey` of zakura-core/common
(`crates/orchard/src/circuit/halo2/pq_shielded/key_switch/validity.rs`), folds four variables at
the second level, so both levels of its opening have 16 lanes and its blocks have 256 words. It
is the first key of this kind with the chain of theorems of the keys with 8 lanes at level 1;
this directory has that chain, one file for each file of `KeySwitchOrchard/` except `Complete`
and `LeafRank`, whose statements for this key are in `KeyOpeningWideRoom.lean` (next paragraph).

The statements that `KeySwitchOrchard/Opening.lean`, `Complete.lean` and `LeafRank.lean` have at
the Orchard key switch were stated at this key, and at the two payments, before this directory
existed. They are not repeated here:

| Statement | Where |
| --- | --- |
| `Geometry.keySwitchValidity`, `FamilyL.keySwitchValidity`, `keySwitchValidityS` | `…Wide` |
| `KeyOpening.keySwitchValidity`, `…_occupied`, `…_card_padIdx`, `…S_blockBlocks` | `…Wide` |
| `GoodProb.keySwitchValidity_checkRoomL`, the rooms and the counts | `…WideRoom` |
| `Prune.keySwitchValidity_goodCheckPruned_fail_pins_…`, `…_coinFreeBadPruned_…` | `…WideRoom` |
| `LeafRank.keySwitchValidity_leafRoom`, `…_leaf_rank_capstone`, `…_leaf_guess_prob_le` | same |

`…Wide` is `KeyOpeningWide.lean` and `…WideRoom` is `KeyOpeningWideRoom.lean`.

## The opening

| Opening | Data | Words `E` | Final | Queries | DEEP counts | `C, H, m₁` | Pads | Later |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| this key | 115377 | 118528 | 463 | 37, 28 | `3,3,3,3`; `3,3,3,3` | 5, 7, 88 | 2983 | 1541 |

The region is the Rust's 3072 pad words, 12 blocks of 256: the cube is its first 1280 words, 5
blocks, and the 7 blocks after it are home blocks. The lane-pad blocks run up to block 88, and
the 375 blocks from 88 on are block-pad blocks (`keySwitchValidityS_blockBlocks`). The 1591
copied pads, `16 · 76 + 375`, use 1591 of the 1680 home slots. So the coverage theorem for
placements without block pads (`Check/LanePads.lean`) does not apply, as at the four Recovery
keys and the Orchard key switch, and the numeral of one attempt at this key is the bound on the
pruned check.

| Trees | `h2Count deep₀ 0` | `scalarCount` | Level 1 | `h0Count`, extra | Level 0 | Level 1 |
| --- | --- | --- | --- | --- | --- | --- |
| `2 ^ 19`, `2 ^ 17` | 30 | 57 | 503998 | 83, 74 | 51 of 80 | 73 of 88 |

The tree of level 1 has `2 ^ 17` columns, half of the `2 ^ 18` of the Orchard key switch at the
same `2 ^ 17` packed words, because a column of level 1 has 16 words here. The bound on the
positions is `182 / 10 ^ 6` here and `43 / 10 ^ 6` there, which has the same queries, for two
reasons: the tree of level 1 has half as many columns, and a block of level 0 holds 16
positions, so 120 pairs of them in place of 28, in half as many blocks.

## Where the numbers come from

Measured, with no trace capture: key probes of common `a71b2fe4` (print statements in `Policy`
and `Layout`, run in the test `key_matches_the_pinned_digest` of `key_switch/validity.rs` and in
a test that makes and verifies one honest proof) built the production key, compared its digest
with the pinned one and printed the policy and the layout: 115377 data words, `message_end`
118528, 463 final words, 37 and 28 queries, the DEEP points `3, 3, 3, 3` at both levels, 2983
pads, 1591 copied pads, 375 block-pad blocks and `view_count` 1543. The literals of
`KeyOpeningWide.lean` copy those numbers. That is a modeling choice. No theorem derives them
from the Rust.

Proved: the counts follow from the literals, and the Lean policy with four folds at level 1 at
115377 data words gives the geometry and the pads
(`TraceRefinement.Internal.keySwitchValidity_geometry`, `keySwitchValidity_pad_count`). That the
Lean policy is the Rust's is a reading.

## What this file adds

* `GoodProb.keySwitchValidity_headerCount`, the count of the binding points that the bounds on
  one attempt exclude.
* `Disclosures.keySwitchValidity_finalWords_le_domain`: the 463 occupied blocks fit in the final
  domain `2 ^ (17 - 8)` of the Rust's message. `Disclosures.finalWords_le_domain` has this fact
  at the keys with blocks of 128 words, with the domain `2 ^ (n - 7)`. The theory of the zero
  suffix (`ZeroSuffix.lean`, `ZeroSuffixRows.lean`, `ZeroSuffixHiding.lean`) takes the final
  domain `f` as an argument and any geometry, so it applies at this key with `f = 2 ^ 9`.

Neither says anything about hiding, and neither is a probability.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open Disclosures

/-- The count of the binding points that the bounds exclude at the key switch validity, for a
tree of `2 ^ 19` positions: `2 · 2 + 1 + 2 · 2 ^ 19`. -/
theorem keySwitchValidity_headerCount :
    Geometry.keySwitchValidity.pins * Geometry.keySwitchValidity.pins + 1 +
      Geometry.keySwitchValidity.pins * 2 ^ 19 = 5 + 2 ^ 20 := by
  decide

end PQZcash.Hinoki.ZK.GoodProb

namespace PQZcash.Hinoki.ZK.Disclosures

/-- **The occupied blocks of the key switch validity fit in its final domain**: 463 of
`2 ^ (17 - 8) = 512`. The message has `2 ^ 17` words and a block has `2 ^ 8` of them, four folds
at each level. So `extendWords Geometry.keySwitchValidity (2 ^ (17 - 8))` maps the model of this
key into its message, as `finalWords_le_domain` says for the keys with blocks of 128 words. That
the Rust's final domain at this key has `2 ^ 9` words is a reading of its fold schedule, not a
theorem. -/
theorem keySwitchValidity_finalWords_le_domain :
    Geometry.keySwitchValidity.finalWords ≤ 2 ^ (17 - 8) := by
  decide

end PQZcash.Hinoki.ZK.Disclosures

module

public import PQZcash.Hinoki.ZK.KeyOpening
public import PQZcash.Hinoki.ZK.LayoutSFamilyLanes

@[expose] public section

/-!
# The openings with 16 lanes at level 1: the two payments and the key switch validity

`KeyOpening.lean` has the openings of the keys whose second fold has three variables, 8 lanes at
level 1. Three production keys fold four variables at the second level, so that both levels
have 16 lanes: the payment of 2 notes, the payment of 5 notes and the key switch validity
(`WIDE_FOLD_PROFILE` and `RAISED_FOLD_PROFILE` of zakura-core/common,
`crates/orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/proof/mod.rs`). This file
states their geometries and their members of the family of `LayoutSFamilyLanes.lean`.

## The fixed placement with blocks of 256 words

The Rust's layout (`pcs/beep/fixed_mask.rs` at common `a71b2fe4`) takes its block from the
final fold: 256 words here. The pad region is the same 3072 words, now 12 blocks: the reserve of
1280 words is the 5 cube blocks, and the 1792 words after it are the 7 home blocks, with
`15 · 16 · 7 = 1680` home slots. The lane-pad blocks run up to block 88, and every later block
is a block-pad block. So the member is `(C, H, m₁) = (5, 7, 88)`. A lane of level 0 has
`16 · 5 = 80` coefficients on the cube, as with 8 lanes and 10 cube blocks.

## The openings

| Opening | Data | Words `E` | Final | Queries | DEEP counts | Pads | Later | Block pads |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `payment2` | 60579 | 63744 | 249 | 37, 28 | `3,3,3,3`; `3,3,2,2` | 2769 | 1323 | 161 |
| `payment5` | 97561 | 100864 | 394 | 35, 27 | `3,3,3,3`; `3,3,3,3` | 2914 | 1425 | 306 |
| `keySwitchValidity` | 115377 | 118528 | 463 | 37, 28 | `3,3,3,3`; `3,3,3,3` | 2983 | 1541 | 375 |

All three have more than 88 occupied blocks, so all three have block-pad blocks
(`payment2S_blockBlocks`, `payment5S_blockBlocks`, `keySwitchValidityS_blockBlocks`). The
coverage theorem for placements without block pads (`Check/LanePads.lean`) applies to none of
them.

## Where the numbers come from

Measured, with no trace capture: a key probe of common `a71b2fe4` (print statements in
`Policy` and `Layout`, run in the tests `keys_match_the_pinned_digests` of the payment keys and
`key_matches_the_pinned_digest` of the key switch validity key) built each production key,
checked its pinned digest and printed the policy and the layout: the data words, `message_end`,
the final words, the queries, the DEEP points of each fold, the pads and `view_count` 1325, 1427
and 1543. The literals below copy those numbers. That is a modeling choice. No theorem derives
them from the Rust.

The Lean policy gives the same numbers. `Spec.policy` fixes three folds and blocks of 128 words
at the second level; `TraceRefinement/Internal/ZKWide.lean` writes it with the number of folds
as an argument (`policyLanes`, equal to `Spec.policy` at three folds by definition) and
evaluates it at the measured data words: `payment2_geometry`, `payment5_geometry` and
`keySwitchValidity_geometry` give the occupied words, the final words, the queries, the binding
samples, the views and the DEEP counts of the three geometries, and `payment2_pad_count` and its
siblings the pads. The data words stay measured, and that the Rust computes that policy at four
folds is a reading of `pcs/beep/mod.rs`.

Proved: the counts of this file follow from the literals. `payment2_laterCount` and its two
siblings give `view_count` less the two binding evaluations, the `card_padIdx` theorems give the
Rust's `pads`, and the occupancy theorems give the data lengths each opening serves, which
contain the measured ones.

## What is not modeled

The key of the payment of 5 notes is made with an explicit raise of the agreement of the folds
of level 0 (`fold_raise = 64`). The Rust accepts a raise only if it leaves the number of queries
unchanged, and binds it in the transcript. The geometry has the measured queries and DEEP counts,
and the raise is not a parameter here. The two payments use one layer of temporary products in
the binary circuit. The step list of this development has no such layer, so no statement about a
prover in rounds here is about a payment proof.

This file says nothing about hiding or about how often the public check passes. At the three
openings `KeyOpeningWideRoom.lean` has room conditions, bounds on a sufficient test that the Rust
does not run, and the rank of a closed column of the first tree. For the two payments the
library has no reference game, no simulator, no bound in the random-oracle model and no profile.
For the key switch validity it has them in `KeySwitchValidity/`, the first opening with 16 lanes
at level 1 with the chain of theorems of a profile.
-/

namespace PQZcash.Hinoki.ZK

open Disclosures

namespace Disclosures.Geometry

/-- The geometry of the payment of 2 notes, `2 ^ 16` words: 16 lanes at both levels, 249 final
words (the occupied blocks of 256 words), DEEP counts `3, 3, 3, 3` and `3, 3, 2, 2`, 37 and 28
queries. Measured by the key probe of common `a71b2fe4` at 60579 data words; a modeling choice
here. The Lean policy with four folds at that number of data words gives the same numbers
(`TraceRefinement.Internal.payment2_geometry`). -/
def payment2 : Geometry where
  lanes₀ := 4
  lanes₁ := 4
  finalWords := 249
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 3, 2, 2]
  queries₀ := 37
  queries₁ := 28
  pins := 2
  switchPins := 2

/-- The geometry of the payment of 5 notes, `2 ^ 17` words: 16 lanes at both levels, 394 final
words (the occupied blocks of 256 words), DEEP counts `3, 3, 3, 3` at both levels, 35 and 27
queries. Measured by the key probe of common `a71b2fe4` at 97561 data words, with the fold raise
of 64; a modeling choice here. The Lean policy with four folds at that number of data words,
which has no argument for the explicit raise, gives the same numbers
(`TraceRefinement.Internal.payment5_geometry`). -/
def payment5 : Geometry where
  lanes₀ := 4
  lanes₁ := 4
  finalWords := 394
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 3, 3, 3]
  queries₀ := 35
  queries₁ := 27
  pins := 2
  switchPins := 2

/-- The geometry of the key switch validity, `2 ^ 17` words: 16 lanes at both levels, 463 final
words (the occupied blocks of 256 words), DEEP counts `3, 3, 3, 3` at both levels, 37 and 28
queries. Measured by the key probe of common `a71b2fe4` at 115377 data words; a modeling choice
here. The Lean policy with four folds at that number of data words gives the same numbers
(`TraceRefinement.Internal.keySwitchValidity_geometry`). -/
def keySwitchValidity : Geometry where
  lanes₀ := 4
  lanes₁ := 4
  finalWords := 463
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 3, 3, 3]
  queries₀ := 37
  queries₁ := 28
  pins := 2
  switchPins := 2

/-- An opening of the payment of 2 notes discloses `1323` values after the two pins: the Rust's
`view_count` 1325 less the two binding evaluations. -/
theorem payment2_laterCount : payment2.laterCount = 1323 := by decide

/-- An opening of the payment of 5 notes discloses `1425` values after the two pins
(`view_count` 1427). -/
theorem payment5_laterCount : payment5.laterCount = 1425 := by decide

/-- An opening of the key switch validity discloses `1541` values after the two pins
(`view_count` 1543). -/
theorem keySwitchValidity_laterCount : keySwitchValidity.laterCount = 1541 := by decide

end Disclosures.Geometry

namespace LayoutS

/-- The opening of a member of the family for any number of lanes at level 1: its placement,
`16 * 2 ^ lanes₁` words for each final word, and the cube and home blocks before the data. -/
def FamilyL.opening {G : Geometry} (A : FamilyL G) : KeyOpening where
  G := G
  S := A.placement
  words := A.words
  region := A.region
  tail := A.data

/-! ## The members of the fixed placement -/

/-- The member of the fixed placement at the payment of 2 notes: 5 cube blocks, 7 home blocks,
lane-pad blocks up to block 88, block-pad blocks up to the last occupied block 248. -/
def FamilyL.payment2 : FamilyL Geometry.payment2 where
  lanes₀ := rfl
  cube := 5
  home := 7
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the fixed placement at the payment of 5 notes: 5 cube blocks, 7 home blocks,
lane-pad blocks up to block 88. -/
def FamilyL.payment5 : FamilyL Geometry.payment5 where
  lanes₀ := rfl
  cube := 5
  home := 7
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the fixed placement at the key switch validity: 5 cube blocks, 7 home blocks,
lane-pad blocks up to block 88. -/
def FamilyL.keySwitchValidity : FamilyL Geometry.keySwitchValidity where
  lanes₀ := rfl
  cube := 5
  home := 7
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The fixed placement at the payment of 2 notes: blocks `0..4` cube, `5..11` home, `12..87`
lane-pad, `88..248` block-pad. -/
def payment2S : Placement Geometry.payment2 := FamilyL.payment2.placement

/-- The fixed placement at the payment of 5 notes: blocks `0..4` cube, `5..11` home, `12..87`
lane-pad, `88..393` block-pad. -/
def payment5S : Placement Geometry.payment5 := FamilyL.payment5.placement

/-- The fixed placement at the key switch validity: blocks `0..4` cube, `5..11` home, `12..87`
lane-pad, `88..462` block-pad. -/
def keySwitchValidityS : Placement Geometry.keySwitchValidity :=
  FamilyL.keySwitchValidity.placement

/-- The fixed placement at the payment of 2 notes has `161` block-pad blocks, so the coverage
theorem for placements without block pads does not apply to it. -/
theorem payment2S_blockBlocks : payment2S.blockBlocks = 161 := rfl

/-- The fixed placement at the payment of 5 notes has `306` block-pad blocks. -/
theorem payment5S_blockBlocks : payment5S.blockBlocks = 306 := rfl

/-- The fixed placement at the key switch validity has `375` block-pad blocks. -/
theorem keySwitchValidityS_blockBlocks : keySwitchValidityS.blockBlocks = 375 := rfl

namespace KeyOpening

/-- The opening of the payment of 2 notes: 63744 occupied words, region 3072. -/
def payment2 : KeyOpening := FamilyL.payment2.opening

/-- The opening of the payment of 5 notes: 100864 occupied words, region 3072. -/
def payment5 : KeyOpening := FamilyL.payment5.opening

/-- The opening of the key switch validity: 118528 occupied words, region 3072. -/
def keySwitchValidity : KeyOpening := FamilyL.keySwitchValidity.opening

/-- The words and the region of the opening of the payment of 2 notes: the Rust's `message_end`
and `PAD_WORDS`. -/
theorem payment2_words : payment2.words = 63744 ∧ payment2.region = 3072 := ⟨rfl, rfl⟩

/-- The words and the region of the opening of the payment of 5 notes. -/
theorem payment5_words : payment5.words = 100864 ∧ payment5.region = 3072 := ⟨rfl, rfl⟩

/-- The words and the region of the opening of the key switch validity. -/
theorem keySwitchValidity_words :
    keySwitchValidity.words = 118528 ∧ keySwitchValidity.region = 3072 := ⟨rfl, rfl⟩

/-- **The opening of the payment of 2 notes serves exactly the data of 60417 to 60672 words**:
for these, and only these, the region and the data rounded up to blocks of 256 occupy its 249
blocks. The measured 60579 data words are in this range. -/
theorem payment2_occupied (n : ℕ) :
    payment2.region + 256 * ((n + 255) / 256) = payment2.words ↔ 60416 < n ∧ n ≤ 60672 := by
  change 16 * 2 ^ 4 * (5 + 7) + 256 * ((n + 255) / 256) = 16 * 2 ^ 4 * 249 ↔ _
  omega

/-- **The opening of the payment of 5 notes serves exactly the data of 97537 to 97792 words**,
which occupy its 394 blocks. The measured 97561 data words are in this range. -/
theorem payment5_occupied (n : ℕ) :
    payment5.region + 256 * ((n + 255) / 256) = payment5.words ↔ 97536 < n ∧ n ≤ 97792 := by
  change 16 * 2 ^ 4 * (5 + 7) + 256 * ((n + 255) / 256) = 16 * 2 ^ 4 * 394 ↔ _
  omega

/-- **The opening of the key switch validity serves exactly the data of 115201 to 115456
words**, which occupy its 463 blocks. The measured 115377 data words are in this range. -/
theorem keySwitchValidity_occupied (n : ℕ) :
    keySwitchValidity.region + 256 * ((n + 255) / 256) = keySwitchValidity.words ↔
      115200 < n ∧ n ≤ 115456 := by
  change 16 * 2 ^ 4 * (5 + 7) + 256 * ((n + 255) / 256) = 16 * 2 ^ 4 * 463 ↔ _
  omega

/-- The fixed placement at the payment of 2 notes has `2769` pads, the Rust's `pads`. -/
theorem payment2_card_padIdx : Fintype.card payment2S.PadIdx = 2769 :=
  FamilyL.payment2.card_padIdx_eq

/-- The fixed placement at the payment of 5 notes has `2914` pads. -/
theorem payment5_card_padIdx : Fintype.card payment5S.PadIdx = 2914 :=
  FamilyL.payment5.card_padIdx_eq

/-- The fixed placement at the key switch validity has `2983` pads. -/
theorem keySwitchValidity_card_padIdx : Fintype.card keySwitchValidityS.PadIdx = 2983 :=
  FamilyL.keySwitchValidity.card_padIdx_eq

end KeyOpening

end LayoutS

end PQZcash.Hinoki.ZK

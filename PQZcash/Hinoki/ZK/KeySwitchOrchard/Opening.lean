module

public import PQZcash.Hinoki.ZK.KeyOpeningRoom

@[expose] public section

/-!
# The opening of the Orchard key switch: geometry, placement and room

`KeyOpening.lean` has the openings of five production keys with 8 lanes at level 1. A sixth
production key has 8 lanes there: `KeySwitchOrchardKey` of zakura-core/common, the statement with
which a key switch spends notes of the closed Orchard pool
(`crates/orchard/src/circuit/halo2/pq_shielded/key_switch/orchard/proof.rs`). This file states its
geometry, its member of the family of `LayoutSFamily.lean` and the conditions on sizes
`GoodProb.CheckRoom` of `KeyOpeningRoom.lean`, as that file does for the four Recovery keys.

It is not the key switch authorization (`Geometry.keySwitch`, 53 occupied blocks, no block-pad
block) and not the key switch validity (`Geometry.keySwitchValidity` of `KeyOpeningWide.lean`, 16
lanes at level 1). It uses the opening profile of the Recovery keys, `PROFILE` of
`ironwood_joinsplit/proof/mod.rs`: the ladder `6-8~14-10`, three folds at level 1 and 18 bits of
query work.

## The opening

| Opening | Data | Words `E` | Final | Queries | DEEP counts | `C, H, m₁` | Pads | Later |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| this key | 125201 | 128384 | 1003 | 37, 28 | `3,3,3,3`; `3,3,3` | 10, 14, 88 | 2819 | 1849 |

The member is that of the four Recovery keys: the region is the Rust's 3072 pad words, 24 blocks
of 128; the cube is its first 1280 words; the 14 blocks after it are home blocks; the lane-pad
blocks run up to block 88; and the 915 blocks from 88 on are block-pad blocks
(`keySwitchOrchardS_blockBlocks`). The 1427 copied pads use 1427 of the 1680 home slots. So the
coverage theorem for placements without block pads (`Check/LanePads.lean`) does not apply, as at
the four Recovery keys.

| Trees | `h2Count deep₀ 0` | `scalarCount` | Level 1 | `h0Count`, extra | Level 0 | Level 1 |
| --- | --- | --- | --- | --- | --- | --- |
| `2 ^ 19`, `2 ^ 18` | 30 | 57 | 417416 | 78, 69 | 51 of 80 | 73 of 88 |

The last two columns are the last rounds of `Room` at level 0 and of `RoomL` at level 1. The
columns before them are those of the table of `KeyOpeningRoom.lean`.

## Where the numbers come from

Measured, with no trace capture: a key probe of common `a71b2fe4` (print statements in `Policy`
and `Layout`, run in the test `key_matches_the_pinned_digest` of
`key_switch/orchard/proof.rs`) built the production key, compared its digest with the pinned one
and printed the policy and the layout: 125201 data words, `message_end` 128384, 1003 final words,
37 and 28 queries, the DEEP points `3, 3, 3, 3` and `3, 3, 3`, 2819 pads, 1427 copied pads, 915
block-pad blocks and `view_count` 1851. The literals below copy those numbers. That is a modeling
choice. No theorem derives them from the Rust.

Proved: the counts of this file follow from the literals, and the DKT26 policy of
`Spec/Keygen/BeepPolicy.lean` at 125201 data words gives the geometry and the pads
(`TraceRefinement.Internal.keySwitchOrchard_geometry`, `keySwitchOrchard_pad_count`). That the
Lean policy is the Rust's is a reading.

## What this file does not say

Nothing about hiding, and no probability. The bounds that use these conditions are in
`KeySwitchOrchard/Complete.lean`.
-/

namespace PQZcash.Hinoki.ZK

open Disclosures

namespace Disclosures.Geometry

/-- The geometry of the Orchard key switch, `2 ^ 17` words: 16 and 8 lanes, 1003 final words (the
occupied blocks), DEEP counts `3, 3, 3, 3` and `3, 3, 3` (the DKT26 schedule), 37 and 28 queries.
Measured, with no trace capture: the key probe of common `a71b2fe4` printed these numbers for the
production key `KeySwitchOrchardKey` at 125201 data words. Proved: the DKT26 policy at these data
words gives them (`TraceRefinement.Internal.keySwitchOrchard_geometry`). -/
def keySwitchOrchard : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 1003
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 3, 3]
  queries₀ := 37
  queries₁ := 28
  pins := 2
  switchPins := 2

/-- An opening of the Orchard key switch discloses `1849` values after the two pins (`view_count`
1851). -/
theorem keySwitchOrchard_laterCount : keySwitchOrchard.laterCount = 1849 := by decide

end Disclosures.Geometry

namespace LayoutS

/-- The member of the fixed placement at the Orchard key switch: 10 cube blocks, 14 home blocks,
lane-pad blocks up to block 88, block-pad blocks up to the last occupied block 1002. The slots
inequality reads `8 · 64 + 915 = 1427 ≤ 1680`. -/
def Family.keySwitchOrchard : Family Geometry.keySwitchOrchard where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 14
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The fixed placement at the Orchard key switch: blocks `0..9` cube, `10..23` home, `24..87`
lane-pad, `88..1002` block-pad. -/
def keySwitchOrchardS : Placement Geometry.keySwitchOrchard := Family.keySwitchOrchard.placement

namespace KeyOpening

/-- The opening of the Orchard key switch: 128384 occupied words, region 3072. -/
def keySwitchOrchard : KeyOpening := Family.keySwitchOrchard.opening

/-- **The opening of the Orchard key switch serves exactly the data of 125185 to 125312 words**,
which occupy its 1003 blocks. The measured 125201 data words are in this range. -/
theorem keySwitchOrchard_occupied (n : ℕ) :
    keySwitchOrchard.region + 128 * ((n + 127) / 128) = keySwitchOrchard.words ↔
      125184 < n ∧ n ≤ 125312 := by
  change 128 * (10 + 14) + 128 * ((n + 127) / 128) = 128 * 1003 ↔ _
  omega

/-- The fixed placement at the Orchard key switch has `2819` pads, the Rust's `pads`. -/
theorem keySwitchOrchard_card_padIdx : Fintype.card keySwitchOrchardS.PadIdx = 2819 :=
  Family.keySwitchOrchard.card_padIdx_eq

end KeyOpening

/-- **The fixed placement at the Orchard key switch has `915` block-pad blocks**, the blocks `88`
to `1002`. So it is not a placement with lane pads on every occupied block, and the theorems of
`Check/LanePads.lean` do not apply to it. -/
theorem keySwitchOrchardS_blockBlocks : keySwitchOrchardS.blockBlocks = 915 := rfl

end LayoutS

namespace GoodProb

open PQZcash.Fields LinearMap Module Level LayoutS

/-- At the Orchard key switch the rounds of level 0 have `3 + 6 + 9 + 12 = 30` functionals with
a coin, when the binding points are given. -/
theorem keySwitchOrchard_h2Count_zero : h2Count Geometry.keySwitchOrchard.deep₀ 0 = 30 := by
  decide

/-- At the Orchard key switch the cube of 80 coefficients holds the opened lanes, the binding
points and the DEEP points of every round of level 0. At the last round they are `51` of `80`. -/
theorem keySwitchOrchard_room_pins :
    Room Geometry.keySwitchOrchard.queries₀ 80 Geometry.keySwitchOrchard.deep₀
      Geometry.keySwitchOrchard.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `keySwitchOrchardS` the cube blocks are the first blocks of the final
index. -/
theorem keySwitchOrchardS_cube_first (s : Fin keySwitchOrchardS.homeBlocks ⊕
    Fin keySwitchOrchardS.laneBlocks ⊕ Fin keySwitchOrchardS.blockBlocks) :
    keySwitchOrchardS.cubeBlocks ≤ (keySwitchOrchardS.blk (.inr s) : ℕ) :=
  Family.keySwitchOrchard.cube_first s

/-- At the Orchard key switch, `lowFinal` contains the final vectors supported on the first `88`
coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem keySwitchOrchard_lowFinal_of_low (u : Final F128 Geometry.keySwitchOrchard)
    (hu : ∀ i : Fin Geometry.keySwitchOrchard.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal keySwitchOrchardS :=
  Family.keySwitchOrchard.lowFinal_of_low u hu

/-- At the Orchard key switch the blocks before the block pads hold the opened lanes of level 1,
the singles of level 0 and the points of every round of level 1. At the last round they are `73`
of `88`. -/
theorem keySwitchOrchard_roomL :
    RoomL Geometry.keySwitchOrchard.queries₁ 88 Geometry.keySwitchOrchard.queries₀
      Geometry.keySwitchOrchard.deep₁
      (Geometry.keySwitchOrchard.switchPins + Geometry.keySwitchOrchard.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- At the Orchard key switch the count of the scalar conditions is `57`. -/
theorem keySwitchOrchard_scalarCount : scalarCount Geometry.keySwitchOrchard = 57 := by decide

/-- At the Orchard key switch the count of the test of level 1 is `417416`. -/
theorem keySwitchOrchard_goodCount :
    4 + goodCount
      (2 ^ (Geometry.keySwitchOrchard.lanes₁ + 1) * Geometry.keySwitchOrchard.finalWords)
      (2 ^ Geometry.keySwitchOrchard.lanes₁) Geometry.keySwitchOrchard.queries₀
      Geometry.keySwitchOrchard.deep₁ (Geometry.keySwitchOrchard.switchPins +
        Geometry.keySwitchOrchard.deep₀ ⟨3, by decide⟩) = 417416 := by
  decide

/-- `H0` tests `78` coins at the Orchard key switch. -/
theorem keySwitchOrchard_h0Count : h0Count Geometry.keySwitchOrchard = 78 := by decide

/-- `69` of the `78` coins of `H0` at the Orchard key switch are not tested by `H0'`. -/
theorem keySwitchOrchard_h0ExtraCount : h0ExtraCount Geometry.keySwitchOrchard = 69 := by decide

/-- The count of the binding points that the bounds exclude at the Orchard key switch, for a
tree of `2 ^ 19` positions: `2 · 2 + 1 + 2 · 2 ^ 19`. -/
theorem keySwitchOrchard_headerCount :
    Geometry.keySwitchOrchard.pins * Geometry.keySwitchOrchard.pins + 1 +
      Geometry.keySwitchOrchard.pins * 2 ^ 19 = 5 + 2 ^ 20 := by
  decide

/-- **The conditions of completeness hold at the Orchard key switch**, for trees of `2 ^ 19` and
`2 ^ 18` positions and the first `88` coordinates. -/
theorem keySwitchOrchard_checkRoom :
    CheckRoom Geometry.keySwitchOrchard keySwitchOrchardS (2 ^ 19) (2 ^ 18) 88 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := keySwitchOrchardS_cube_first
  room₀ := keySwitchOrchard_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact keySwitchOrchard_roomL
  low := keySwitchOrchard_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

end GoodProb

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.Check.LanePads
public import PQZcash.Hinoki.ZK.KeyOpeningComplete
public import PQZcash.Hinoki.ZK.KeyOpeningWide
public import PQZcash.Hinoki.ZK.LeafRankMembers

@[expose] public section

/-!
# The room conditions at the openings with 16 lanes at level 1

`KeyOpeningWide.lean` states the openings of the payment of 2 notes, the payment of 5 notes and
the key switch validity, with the fixed placement `(C, H, m₁) = (5, 7, 88)` on blocks of 256
words. This file proves at each of them the conditions on sizes that the bounds of this
development read, and instantiates the bounds that take them.

## Results

| Opening | Trees | `h2Count deep₀ 0` | `scalarCount` | Level 1 | `h0Count`, extra |
| --- | --- | --- | --- | --- | --- |
| `payment2` | `2 ^ 18`, `2 ^ 16` | 30 | 57 | 247261 | 81, 72 |
| `payment5` | `2 ^ 19`, `2 ^ 17` | 30 | 57 | 428918 | 81, 72 |
| `keySwitchValidity` | `2 ^ 19`, `2 ^ 17` | 30 | 57 | 503998 | 83, 74 |

"Level 1" is the count of the test of level 1, `4 + goodCount …`, and "extra" is `h0ExtraCount`.

| Opening | Room, level 0 | Room, level 1 | Closed column | Positions | Two tiers |
| --- | --- | --- | --- | --- | --- |
| `payment2` | 51 of 80 | 71 of 88 | 43 of 80 | `1036 / 65509` | `727 / 10 ^ 6` |
| `payment5` | 49 of 80 | 70 of 88 | 41 of 80 | `945 / 131046` | `149 / 10 ^ 6` |
| `keySwitchValidity` | 51 of 80 | 73 of 88 | 43 of 80 | `1036 / 131045` | `182 / 10 ^ 6` |

The rooms are the last rounds of `Room` and of `RoomL`. "Closed column" is the room of
`LeafRank.LeafRoom`. "Positions" is the bound `queries₀ · queries₁ / (N₁ + 1 - queries₁)` on the
patterns at which the part of the test of level 1 without a coin fails, and "Two tiers" the bound
of `Prune.checkRoomL_coinFreeBadPruned_tier2_four_prob_le`.

Per opening:

* `…_checkRoomL`: `GoodProb.CheckRoomL` (`KeyOpeningRoom.lean`), with `d = 88`.
  `…_checkRoom₀`: the conditions of the test of level 0. `…_level₀Bound`: the bound of that
  test.
* `Prune.…_goodCheckPruned_fail_pins_struct_prob_le`, `…_coinFreeBadPruned_prob_le`,
  `…_coinFreeBadPruned_tier2_prob_le`, `…_goodCheckPruned_fail_pins_tier2_prob_le`:
  completeness of the pruned check for one header.
* `LeafRank.…_leafRoom`, `…_leaf_rank_capstone`, `…_leaf_guess_prob_le`: the room for a closed
  column of level 0; its rank modulo the view, at least `8 - coinHits`, for all coins; and the
  bound `|F128| ^ -(8 - j)` on a guess of it from the view of the compact game.

## What this says and what it does not

The first tree without salts. `LeafRoom` holds at the three openings, so every statement of
`LeafRankMembers.lean` that takes `LeafRoom` applies: the rank of a closed column
(`LeafRoom.leaf_rank_capstone`) and the bounds on a guess, a value and a pair
(`LeafRoom.leaf_guess_prob_le`, `leaf_value_prob_le`, `leaf_pair_prob_le`). These are statements
of linear algebra about the pads. No game without salts is stated at these openings here; the
key switch validity has one in `KeySwitchValidity/PlainRom.lean`, from `keySwitchValidity_leafRoom`.

The pads against the disclosed values. All three placements have block-pad blocks. The pruned
check of this development is a sufficient test of coverage, and the bounds here say how often it
fails. They do not say that the pads cover the data whenever the Rust publishes: exact coverage
for every pattern of positions is proved for placements without block pads only
(`Check/LanePads.lean`), and is open here as at the four Recovery keys.

**The check here is the pruned check without the zero-coin rule.** Every event of the bounds of
completeness in this file is `{raw | goodCheckPruned … = false}`. The designed prover also
rejects an attempt in which a fold challenge or a batching scalar is zero
(`CompactS.zeroBad`); that adds `h0ExtraCount G / 2 ^ 128`
(`Prune.goodCheckPruned_h0_fail_pins_prob_le`, `GoodProbRom.lean`): `72`, `72` and `74` over
`2 ^ 128` at the three openings (`payment2_h0ExtraCount`, `payment5_h0ExtraCount`,
`keySwitchValidity_h0ExtraCount`). No theorem of this file adds that term.

**No game, no bound in the random-oracle model and no profile in this file.** The
statements here are the room conditions and bounds over the model law of the coins
(`coinLawPins`). For the two payments the library has no reference game, no simulator, no step
list and no profile, so no theorem about a hashed prover or about hiding is about those keys.
For the key switch validity the directory `KeySwitchValidity/` has the games, the bound in the
random-oracle model, the retry bound, the profile and the comparison of one publication, built
on the conditions of this file. The Rust at common `a71b2fe4` does not run `goodCheckPruned`:
it publishes with the fixed placement and no check, so a bound on how often this test fails is a
statement about the model's check, not about a prover of the Rust.

The geometries are the measured ones of `KeyOpeningWide.lean`, a modeling choice. The trees have
the measured numbers of positions. Nothing here is about a prover in rounds, a hash or the
Rust.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Fields LinearMap Module Level Disclosures LayoutS

/-! ## The payment of 2 notes -/

/-- At the payment of 2 notes the rounds of level 0 have `3 + 6 + 9 + 12 = 30` functionals with a
coin, when the binding points are given. -/
theorem payment2_h2Count_zero : h2Count Geometry.payment2.deep₀ 0 = 30 := by
  decide

/-- At the payment of 2 notes the cube of 80 coefficients holds the opened lanes, the binding points
and the DEEP points of every round of level 0. At the last round they are `51` of `80`. -/
theorem payment2_room_pins :
    Room Geometry.payment2.queries₀ 80 Geometry.payment2.deep₀ Geometry.payment2.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `payment2S` the cube blocks are the first blocks of the final index. -/
theorem payment2S_cube_first (s : Fin payment2S.homeBlocks ⊕
    Fin payment2S.laneBlocks ⊕ Fin payment2S.blockBlocks) :
    payment2S.cubeBlocks ≤ (payment2S.blk (.inr s) : ℕ) :=
  FamilyL.payment2.cube_first s

/-- At the payment of 2 notes, `lowFinal` contains the final vectors supported on the first `88`
coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem payment2_lowFinal_of_low (u : Final F128 Geometry.payment2)
    (hu : ∀ i : Fin Geometry.payment2.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal payment2S :=
  FamilyL.payment2.lowFinal_of_low u hu

/-- At the payment of 2 notes the blocks before the block pads hold the opened lanes of level 1, the
singles of level 0 and the points of each of the four rounds of level 1. At the last round they are
`71` of `88`. -/
theorem payment2_roomL :
    RoomL Geometry.payment2.queries₁ 88 Geometry.payment2.queries₀ Geometry.payment2.deep₁
      (Geometry.payment2.switchPins + Geometry.payment2.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- At the payment of 2 notes the count of the scalar conditions is `57`. -/
theorem payment2_scalarCount : scalarCount Geometry.payment2 = 57 := by decide

/-- At the payment of 2 notes the count of the test of level 1 is `247261`. -/
theorem payment2_goodCount :
    4 + goodCount (2 ^ (Geometry.payment2.lanes₁ + 1) * Geometry.payment2.finalWords)
      (2 ^ Geometry.payment2.lanes₁) Geometry.payment2.queries₀ Geometry.payment2.deep₁
      (Geometry.payment2.switchPins + Geometry.payment2.deep₀ ⟨3, by decide⟩) = 247261 := by
  decide

/-- `H0` tests `81` coins at the payment of 2 notes. It is the number of the table of the module
docstring; no theorem of this file uses it. -/
theorem payment2_h0Count : h0Count Geometry.payment2 = 81 := by decide

/-- `72` of the `81` coins of `H0` at the payment of 2 notes are not tested by `H0'`. This is the
count of the zero-coin rule: the check of the designed prover adds `72 / 2 ^ 128` to the bounds of
completeness of this file, which are stated without that rule. No theorem here adds it. -/
theorem payment2_h0ExtraCount : h0ExtraCount Geometry.payment2 = 72 := by decide

/-- **The conditions of completeness hold at the payment of 2 notes**, for trees of `2 ^ 18` and
`2 ^ 16` positions and the first `88` coordinates. The opened positions of both levels are `65` of
these `88`. -/
theorem payment2_checkRoomL :
    CheckRoomL Geometry.payment2 payment2S (2 ^ 18) (2 ^ 16) 88 where
  lanes₀ := by decide
  words := by decide
  cube_first := payment2S_cube_first
  room₀ := payment2_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact payment2_roomL
  low := payment2_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-- **The conditions of the test of level 0 hold at the payment of 2 notes**, for a tree of `2 ^ 18`
positions at level 0. They are the conditions that `LanePads.level₀Check_fail_posOf_pins_prob_le`
takes. No theorem of this file uses them: the test of level 0 gives coverage only for a placement
without block pads (`Check/LanePads.lean`), and this one has `161`. -/
theorem payment2_checkRoom₀ : CheckRoom₀ Geometry.payment2 payment2S (2 ^ 18) :=
  payment2_checkRoomL.level₀

/-- At the payment of 2 notes the bound of the test of level 0 is
`57 / 2 ^ 128 + 30 * 63744 / 2 ^ 128`: `57` scalar conditions, and `30` functionals with a coin at
each of the `63744` words of the occupied prefix. It is the bound of the test of level 0 at this
opening, stated with `payment2_checkRoom₀`; no theorem of this file uses it. -/
theorem payment2_level₀Bound :
    level₀Bound Geometry.payment2 = 57 / 2 ^ 128 + 30 * 63744 / 2 ^ 128 := by
  have e : h2Count Geometry.payment2.deep₀ 0 *
      (2 ^ Geometry.payment2.lanes₀ * (2 ^ Geometry.payment2.lanes₁ *
        Geometry.payment2.finalWords)) = 30 * 63744 := by
    rw [payment2_h2Count_zero]
    rfl
  rw [level₀Bound, payment2_scalarCount, e]
  norm_num

/-! ## The payment of 5 notes -/

/-- At the payment of 5 notes the rounds of level 0 have `3 + 6 + 9 + 12 = 30` functionals with a
coin, when the binding points are given. -/
theorem payment5_h2Count_zero : h2Count Geometry.payment5.deep₀ 0 = 30 := by
  decide

/-- At the payment of 5 notes the cube of 80 coefficients holds the opened lanes, the binding points
and the DEEP points of every round of level 0. At the last round they are `49` of `80`. -/
theorem payment5_room_pins :
    Room Geometry.payment5.queries₀ 80 Geometry.payment5.deep₀ Geometry.payment5.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `payment5S` the cube blocks are the first blocks of the final index. -/
theorem payment5S_cube_first (s : Fin payment5S.homeBlocks ⊕
    Fin payment5S.laneBlocks ⊕ Fin payment5S.blockBlocks) :
    payment5S.cubeBlocks ≤ (payment5S.blk (.inr s) : ℕ) :=
  FamilyL.payment5.cube_first s

/-- At the payment of 5 notes, `lowFinal` contains the final vectors supported on the first `88`
coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem payment5_lowFinal_of_low (u : Final F128 Geometry.payment5)
    (hu : ∀ i : Fin Geometry.payment5.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal payment5S :=
  FamilyL.payment5.lowFinal_of_low u hu

/-- At the payment of 5 notes the blocks before the block pads hold the opened lanes of level 1, the
singles of level 0 and the points of each of the four rounds of level 1. At the last round they are
`70` of `88`. -/
theorem payment5_roomL :
    RoomL Geometry.payment5.queries₁ 88 Geometry.payment5.queries₀ Geometry.payment5.deep₁
      (Geometry.payment5.switchPins + Geometry.payment5.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- At the payment of 5 notes the count of the scalar conditions is `57`. -/
theorem payment5_scalarCount : scalarCount Geometry.payment5 = 57 := by decide

/-- At the payment of 5 notes the count of the test of level 1 is `428918`. -/
theorem payment5_goodCount :
    4 + goodCount (2 ^ (Geometry.payment5.lanes₁ + 1) * Geometry.payment5.finalWords)
      (2 ^ Geometry.payment5.lanes₁) Geometry.payment5.queries₀ Geometry.payment5.deep₁
      (Geometry.payment5.switchPins + Geometry.payment5.deep₀ ⟨3, by decide⟩) = 428918 := by
  decide

/-- `H0` tests `81` coins at the payment of 5 notes. It is the number of the table of the module
docstring; no theorem of this file uses it. -/
theorem payment5_h0Count : h0Count Geometry.payment5 = 81 := by decide

/-- `72` of the `81` coins of `H0` at the payment of 5 notes are not tested by `H0'`. This is the
count of the zero-coin rule: the check of the designed prover adds `72 / 2 ^ 128` to the bounds of
completeness of this file, which are stated without that rule. No theorem here adds it. -/
theorem payment5_h0ExtraCount : h0ExtraCount Geometry.payment5 = 72 := by decide

/-- **The conditions of completeness hold at the payment of 5 notes**, for trees of `2 ^ 19` and
`2 ^ 17` positions and the first `88` coordinates. The opened positions of both levels are `62` of
these `88`. -/
theorem payment5_checkRoomL :
    CheckRoomL Geometry.payment5 payment5S (2 ^ 19) (2 ^ 17) 88 where
  lanes₀ := by decide
  words := by decide
  cube_first := payment5S_cube_first
  room₀ := payment5_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact payment5_roomL
  low := payment5_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-- **The conditions of the test of level 0 hold at the payment of 5 notes**, for a tree of `2 ^ 19`
positions at level 0. They are the conditions that `LanePads.level₀Check_fail_posOf_pins_prob_le`
takes. No theorem of this file uses them: the test of level 0 gives coverage only for a placement
without block pads (`Check/LanePads.lean`), and this one has `306`. -/
theorem payment5_checkRoom₀ : CheckRoom₀ Geometry.payment5 payment5S (2 ^ 19) :=
  payment5_checkRoomL.level₀

/-- At the payment of 5 notes the bound of the test of level 0 is
`57 / 2 ^ 128 + 30 * 100864 / 2 ^ 128`: `57` scalar conditions, and `30` functionals with a coin at
each of the `100864` words of the occupied prefix. It is the bound of the test of level 0 at this
opening, stated with `payment5_checkRoom₀`; no theorem of this file uses it. -/
theorem payment5_level₀Bound :
    level₀Bound Geometry.payment5 = 57 / 2 ^ 128 + 30 * 100864 / 2 ^ 128 := by
  have e : h2Count Geometry.payment5.deep₀ 0 *
      (2 ^ Geometry.payment5.lanes₀ * (2 ^ Geometry.payment5.lanes₁ *
        Geometry.payment5.finalWords)) = 30 * 100864 := by
    rw [payment5_h2Count_zero]
    rfl
  rw [level₀Bound, payment5_scalarCount, e]
  norm_num

/-! ## The key switch validity -/

/-- At the key switch validity the rounds of level 0 have `3 + 6 + 9 + 12 = 30` functionals with a
coin, when the binding points are given. -/
theorem keySwitchValidity_h2Count_zero : h2Count Geometry.keySwitchValidity.deep₀ 0 = 30 := by
  decide

/-- At the key switch validity the cube of 80 coefficients holds the opened lanes, the binding
points and the DEEP points of every round of level 0. At the last round they are `51` of `80`. -/
theorem keySwitchValidity_room_pins :
    Room Geometry.keySwitchValidity.queries₀ 80 Geometry.keySwitchValidity.deep₀
      Geometry.keySwitchValidity.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `keySwitchValidityS` the cube blocks are the first blocks of the final index.
-/
theorem keySwitchValidityS_cube_first (s : Fin keySwitchValidityS.homeBlocks ⊕
    Fin keySwitchValidityS.laneBlocks ⊕ Fin keySwitchValidityS.blockBlocks) :
    keySwitchValidityS.cubeBlocks ≤ (keySwitchValidityS.blk (.inr s) : ℕ) :=
  FamilyL.keySwitchValidity.cube_first s

/-- At the key switch validity, `lowFinal` contains the final vectors supported on the first `88`
coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem keySwitchValidity_lowFinal_of_low (u : Final F128 Geometry.keySwitchValidity)
    (hu : ∀ i : Fin Geometry.keySwitchValidity.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal keySwitchValidityS :=
  FamilyL.keySwitchValidity.lowFinal_of_low u hu

/-- At the key switch validity the blocks before the block pads hold the opened lanes of level 1,
the singles of level 0 and the points of each of the four rounds of level 1. At the last round they
are `73` of `88`. -/
theorem keySwitchValidity_roomL :
    RoomL Geometry.keySwitchValidity.queries₁ 88 Geometry.keySwitchValidity.queries₀
      Geometry.keySwitchValidity.deep₁
      (Geometry.keySwitchValidity.switchPins + Geometry.keySwitchValidity.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- At the key switch validity the count of the scalar conditions is `57`. -/
theorem keySwitchValidity_scalarCount : scalarCount Geometry.keySwitchValidity = 57 := by decide

/-- At the key switch validity the count of the test of level 1 is `503998`. -/
theorem keySwitchValidity_goodCount :
    4 + goodCount
      (2 ^ (Geometry.keySwitchValidity.lanes₁ + 1) * Geometry.keySwitchValidity.finalWords)
      (2 ^ Geometry.keySwitchValidity.lanes₁) Geometry.keySwitchValidity.queries₀
      Geometry.keySwitchValidity.deep₁
      (Geometry.keySwitchValidity.switchPins + Geometry.keySwitchValidity.deep₀ ⟨3, by decide⟩) =
        503998 := by
  decide

/-- `H0` tests `83` coins at the key switch validity. It is the number of the table of the module
docstring; no theorem of this file uses it. -/
theorem keySwitchValidity_h0Count : h0Count Geometry.keySwitchValidity = 83 := by decide

/-- `74` of the `83` coins of `H0` at the key switch validity are not tested by `H0'`. This is the
count of the zero-coin rule: the check of the designed prover adds `74 / 2 ^ 128` to the bounds of
completeness of this file, which are stated without that rule. No theorem here adds it. -/
theorem keySwitchValidity_h0ExtraCount : h0ExtraCount Geometry.keySwitchValidity = 74 := by decide

/-- **The conditions of completeness hold at the key switch validity**, for trees of `2 ^ 19` and
`2 ^ 17` positions and the first `88` coordinates. The opened positions of both levels are `65` of
these `88`. -/
theorem keySwitchValidity_checkRoomL :
    CheckRoomL Geometry.keySwitchValidity keySwitchValidityS (2 ^ 19) (2 ^ 17) 88 where
  lanes₀ := by decide
  words := by decide
  cube_first := keySwitchValidityS_cube_first
  room₀ := keySwitchValidity_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact keySwitchValidity_roomL
  low := keySwitchValidity_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-- **The conditions of the test of level 0 hold at the key switch validity**, for a tree of
`2 ^ 19` positions at level 0. They are the conditions that
`LanePads.level₀Check_fail_posOf_pins_prob_le` takes. No theorem of this file uses them: the test of
level 0 gives coverage only for a placement without block pads (`Check/LanePads.lean`), and this one
has `375`. -/
theorem keySwitchValidity_checkRoom₀ :
    CheckRoom₀ Geometry.keySwitchValidity keySwitchValidityS (2 ^ 19) :=
  keySwitchValidity_checkRoomL.level₀

/-- At the key switch validity the bound of the test of level 0 is
`57 / 2 ^ 128 + 30 * 118528 / 2 ^ 128`: `57` scalar conditions, and `30` functionals with a coin at
each of the `118528` words of the occupied prefix. It is the bound of the test of level 0 at this
opening, stated with `keySwitchValidity_checkRoom₀`; no theorem of this file uses it. -/
theorem keySwitchValidity_level₀Bound :
    level₀Bound Geometry.keySwitchValidity = 57 / 2 ^ 128 + 30 * 118528 / 2 ^ 128 := by
  have e : h2Count Geometry.keySwitchValidity.deep₀ 0 *
      (2 ^ Geometry.keySwitchValidity.lanes₀ * (2 ^ Geometry.keySwitchValidity.lanes₁ *
        Geometry.keySwitchValidity.finalWords)) = 30 * 118528 := by
    rw [keySwitchValidity_h2Count_zero]
    rfl
  rw [level₀Bound, keySwitchValidity_scalarCount, e]
  norm_num

end PQZcash.Hinoki.ZK.GoodProb

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb GoodCheck CoinFreeBound

open scoped ENNReal

attribute [local instance] zmodModule128

/-! ## The payment of 2 notes -/

/-- **Completeness of the pruned check at the payment of 2 notes for one header.** For binding
points `z` outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`,
under `coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 63744 / 2 ^ 128 + 247261 / 2 ^ 128`. The trees have `2 ^ 18` and
`2 ^ 16` positions, and `63744` is the number of words of the model. The check is the pruned check
without the zero-coin rule; that rule adds `72 / 2 ^ 128` (`payment2_h0ExtraCount`), which is not in
this bound. -/
theorem payment2_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.payment2))
    (z : Fin Geometry.payment2.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.payment2.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 18) Geometry.payment2.queries₀ ×
      PosSet (2 ^ 16) Geometry.payment2.queries₁))
    (hcf : coinFreeBadPruned beta128 payment2S (2 ^ 18) (2 ^ 16) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned payment2S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 18) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 63744 / 2 ^ 128 + 247261 / 2 ^ 128)) := by
  have h := checkRoomL_goodCheckPruned_fail_pins_struct_prob_le payment2_checkRoomL
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.payment2.deep₀ 0 *
      (2 ^ Geometry.payment2.lanes₀ * (2 ^ Geometry.payment2.lanes₁ *
        Geometry.payment2.finalWords)) = 30 * 63744 := by
    rw [payment2_h2Count_zero]
    rfl
  rw [payment2_scalarCount, e₃, payment2_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At the payment of 2 notes the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `1036 / 65509`** (about `1.58 / 10 ^ 2`) over the opened
positions: `37 · 28` over `2 ^ 16 - 27`. No hypothesis on the positions. -/
theorem payment2_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.payment2) (2 ^ 18) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 payment2S (2 ^ 18) (2 ^ 16)) ≤
      1036 / 65509 := by
  refine (checkRoomL_coinFreeBadPruned_prob_le payment2_checkRoomL).trans_eq ?_
  have e1 : Geometry.payment2.queries₀ * Geometry.payment2.queries₁ = 1036 := by decide
  have e2 : 2 ^ 16 + 1 - Geometry.payment2.queries₁ = 65509 := by decide
  rw [e1, e2]
  norm_num

/-- **At the payment of 2 notes the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `503496 / 4291494590 + 37 · (756 / 4291494590)` for two
columns closed together or a value that needs two columns, plus
`2618818560 / 68700865772 · (1036 / 65509)` for two positions of level 0 in one block of sixteen.**
It is `checkRoomL_coinFreeBadPruned_tier2_four_prob_le` with `2 ^ 14` blocks. No hypothesis on the
positions. -/
theorem payment2_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.payment2) (2 ^ 18) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 payment2S (2 ^ 18) (2 ^ 16)) ≤
      (503496 / 4291494590 + 37 * (756 / 4291494590)) +
        2618818560 / 68700865772 * (1036 / 65509) := by
  have h := checkRoomL_coinFreeBadPruned_tier2_four_prob_le payment2_checkRoomL rfl
    (nb := 2 ^ 14) (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.payment2.queries₀ = 37 := by decide
  have e₁ : Geometry.payment2.queries₁ = 28 := by decide
  have n1 : Nat.choose 37 2 * (28 * (28 - 1)) = 503496 := by decide
  have n2 : 1 * (28 * (28 - 1)) = 756 := by decide
  have n3 : (2 ^ 16 + 1 - 28) * (2 ^ 16 + 2 - 28) = 4291494590 := by decide
  have n4 : 2 ^ 14 * 120 * (37 * (37 - 1)) = 2618818560 := by decide
  have n5 : (2 ^ 18 + 1 - 37) * (2 ^ 18 + 2 - 37) = 68700865772 := by decide
  have n6 : 37 * 28 = 1036 := by decide
  have n7 : 2 ^ 16 + 1 - 28 = 65509 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At the payment of 2 notes the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `727 / 10 ^ 6`** over the opened positions. No hypothesis.
The value of the bound of `payment2_coinFreeBadPruned_tier2_split_prob_le` is about
`726.7 / 10 ^ 6`. -/
theorem payment2_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.payment2) (2 ^ 18) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 payment2S (2 ^ 18) (2 ^ 16)) ≤
      727 / 10 ^ 6 := by
  refine payment2_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (727 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at the payment of 2 notes fails with probability at most
`727 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 63744 / 2 ^ 128 + 247261 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. It
bounds the failure of a sufficient test, without the zero-coin rule. It does not measure how often
coverage fails, and it is not a hiding statement. -/
theorem payment2_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.payment2))
    (z : Fin Geometry.payment2.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.payment2.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned payment2S (novelCoins beta128 raw) ℓ' = false} ≤
      727 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 63744 / 2 ^ 128 + 247261 / 2 ^ 128)) :=
  (payment2_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left payment2_coinFreeBadPruned_tier2_prob_le _)

/-! ## The payment of 5 notes -/

/-- **Completeness of the pruned check at the payment of 5 notes for one header.** For binding
points `z` outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`,
under `coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 100864 / 2 ^ 128 + 428918 / 2 ^ 128`. The trees have `2 ^ 19` and
`2 ^ 17` positions, and `100864` is the number of words of the model. The check is the pruned check
without the zero-coin rule; that rule adds `72 / 2 ^ 128` (`payment5_h0ExtraCount`), which is not in
this bound. -/
theorem payment5_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.payment5))
    (z : Fin Geometry.payment5.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.payment5.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 19) Geometry.payment5.queries₀ ×
      PosSet (2 ^ 17) Geometry.payment5.queries₁))
    (hcf : coinFreeBadPruned beta128 payment5S (2 ^ 19) (2 ^ 17) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned payment5S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 19) (2 ^ 17) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 100864 / 2 ^ 128 + 428918 / 2 ^ 128)) := by
  have h := checkRoomL_goodCheckPruned_fail_pins_struct_prob_le payment5_checkRoomL
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.payment5.deep₀ 0 *
      (2 ^ Geometry.payment5.lanes₀ * (2 ^ Geometry.payment5.lanes₁ *
        Geometry.payment5.finalWords)) = 30 * 100864 := by
    rw [payment5_h2Count_zero]
    rfl
  rw [payment5_scalarCount, e₃, payment5_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At the payment of 5 notes the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `945 / 131046`** (about `0.72 / 10 ^ 2`) over the opened
positions: `35 · 27` over `2 ^ 17 - 26`. No hypothesis on the positions. -/
theorem payment5_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.payment5) (2 ^ 19) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 payment5S (2 ^ 19) (2 ^ 17)) ≤
      945 / 131046 := by
  refine (checkRoomL_coinFreeBadPruned_prob_le payment5_checkRoomL).trans_eq ?_
  have e1 : Geometry.payment5.queries₀ * Geometry.payment5.queries₁ = 945 := by decide
  have e2 : 2 ^ 17 + 1 - Geometry.payment5.queries₁ = 131046 := by decide
  rw [e1, e2]
  norm_num

/-- **At the payment of 5 notes the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `417690 / 17173185162 + 35 · (702 / 17173185162)` for two
columns closed together or a value that needs two columns, plus
`4679270400 / 274842780770 · (945 / 131046)` for two positions of level 0 in one block of sixteen.**
It is `checkRoomL_coinFreeBadPruned_tier2_four_prob_le` with `2 ^ 15` blocks. No hypothesis on the
positions. -/
theorem payment5_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.payment5) (2 ^ 19) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 payment5S (2 ^ 19) (2 ^ 17)) ≤
      (417690 / 17173185162 + 35 * (702 / 17173185162)) +
        4679270400 / 274842780770 * (945 / 131046) := by
  have h := checkRoomL_coinFreeBadPruned_tier2_four_prob_le payment5_checkRoomL rfl
    (nb := 2 ^ 15) (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.payment5.queries₀ = 35 := by decide
  have e₁ : Geometry.payment5.queries₁ = 27 := by decide
  have n1 : Nat.choose 35 2 * (27 * (27 - 1)) = 417690 := by decide
  have n2 : 1 * (27 * (27 - 1)) = 702 := by decide
  have n3 : (2 ^ 17 + 1 - 27) * (2 ^ 17 + 2 - 27) = 17173185162 := by decide
  have n4 : 2 ^ 15 * 120 * (35 * (35 - 1)) = 4679270400 := by decide
  have n5 : (2 ^ 19 + 1 - 35) * (2 ^ 19 + 2 - 35) = 274842780770 := by decide
  have n6 : 35 * 27 = 945 := by decide
  have n7 : 2 ^ 17 + 1 - 27 = 131046 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At the payment of 5 notes the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `149 / 10 ^ 6`** over the opened positions. No hypothesis.
The value of the bound of `payment5_coinFreeBadPruned_tier2_split_prob_le` is about
`148.5 / 10 ^ 6`. -/
theorem payment5_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.payment5) (2 ^ 19) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 payment5S (2 ^ 19) (2 ^ 17)) ≤
      149 / 10 ^ 6 := by
  refine payment5_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (149 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at the payment of 5 notes fails with probability at most
`149 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 100864 / 2 ^ 128 + 428918 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. It
bounds the failure of a sufficient test, without the zero-coin rule. It does not measure how often
coverage fails, and it is not a hiding statement. -/
theorem payment5_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.payment5))
    (z : Fin Geometry.payment5.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.payment5.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned payment5S (novelCoins beta128 raw) ℓ' = false} ≤
      149 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 100864 / 2 ^ 128 + 428918 / 2 ^ 128)) :=
  (payment5_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left payment5_coinFreeBadPruned_tier2_prob_le _)

/-! ## The key switch validity -/

/-- **Completeness of the pruned check at the key switch validity for one header.** For binding
points `z` outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`,
under `coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 118528 / 2 ^ 128 + 503998 / 2 ^ 128`. The trees have `2 ^ 19` and
`2 ^ 17` positions, and `118528` is the number of words of the model. The check is the pruned check
without the zero-coin rule; that rule adds `74 / 2 ^ 128` (`keySwitchValidity_h0ExtraCount`), which
is not in this bound. -/
theorem keySwitchValidity_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitchValidity))
    (z : Fin Geometry.keySwitchValidity.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.keySwitchValidity.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 19) Geometry.keySwitchValidity.queries₀ ×
      PosSet (2 ^ 17) Geometry.keySwitchValidity.queries₁))
    (hcf : coinFreeBadPruned beta128 keySwitchValidityS (2 ^ 19) (2 ^ 17) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned keySwitchValidityS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 19) (2 ^ 17) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 118528 / 2 ^ 128 + 503998 / 2 ^ 128)) := by
  have h := checkRoomL_goodCheckPruned_fail_pins_struct_prob_le keySwitchValidity_checkRoomL
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.keySwitchValidity.deep₀ 0 *
      (2 ^ Geometry.keySwitchValidity.lanes₀ * (2 ^ Geometry.keySwitchValidity.lanes₁ *
        Geometry.keySwitchValidity.finalWords)) = 30 * 118528 := by
    rw [keySwitchValidity_h2Count_zero]
    rfl
  rw [keySwitchValidity_scalarCount, e₃, keySwitchValidity_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At the key switch validity the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `1036 / 131045`** (about `0.79 / 10 ^ 2`) over the opened
positions: `37 · 28` over `2 ^ 17 - 27`. No hypothesis on the positions. -/
theorem keySwitchValidity_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.keySwitchValidity) (2 ^ 19) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 keySwitchValidityS (2 ^ 19) (2 ^ 17)) ≤
      1036 / 131045 := by
  refine (checkRoomL_coinFreeBadPruned_prob_le keySwitchValidity_checkRoomL).trans_eq ?_
  have e1 : Geometry.keySwitchValidity.queries₀ * Geometry.keySwitchValidity.queries₁ = 1036 := by
    decide
  have e2 : 2 ^ 17 + 1 - Geometry.keySwitchValidity.queries₁ = 131045 := by decide
  rw [e1, e2]
  norm_num

/-- **At the key switch validity the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `503496 / 17172923070 + 37 · (756 / 17172923070)` for two
columns closed together or a value that needs two columns, plus
`5237637120 / 274840683756 · (1036 / 131045)` for two positions of level 0 in one block of
sixteen.** It is `checkRoomL_coinFreeBadPruned_tier2_four_prob_le` with `2 ^ 15` blocks. No
hypothesis on the positions. -/
theorem keySwitchValidity_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.keySwitchValidity) (2 ^ 19) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 keySwitchValidityS (2 ^ 19) (2 ^ 17)) ≤
      (503496 / 17172923070 + 37 * (756 / 17172923070)) +
        5237637120 / 274840683756 * (1036 / 131045) := by
  have h := checkRoomL_coinFreeBadPruned_tier2_four_prob_le keySwitchValidity_checkRoomL rfl
    (nb := 2 ^ 15) (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.keySwitchValidity.queries₀ = 37 := by decide
  have e₁ : Geometry.keySwitchValidity.queries₁ = 28 := by decide
  have n1 : Nat.choose 37 2 * (28 * (28 - 1)) = 503496 := by decide
  have n2 : 1 * (28 * (28 - 1)) = 756 := by decide
  have n3 : (2 ^ 17 + 1 - 28) * (2 ^ 17 + 2 - 28) = 17172923070 := by decide
  have n4 : 2 ^ 15 * 120 * (37 * (37 - 1)) = 5237637120 := by decide
  have n5 : (2 ^ 19 + 1 - 37) * (2 ^ 19 + 2 - 37) = 274840683756 := by decide
  have n6 : 37 * 28 = 1036 := by decide
  have n7 : 2 ^ 17 + 1 - 28 = 131045 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At the key switch validity the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `182 / 10 ^ 6`** over the opened positions. No hypothesis.
The value of the bound of `keySwitchValidity_coinFreeBadPruned_tier2_split_prob_le` is about
`181.6 / 10 ^ 6`. -/
theorem keySwitchValidity_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.keySwitchValidity) (2 ^ 19) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 keySwitchValidityS (2 ^ 19) (2 ^ 17)) ≤
      182 / 10 ^ 6 := by
  refine keySwitchValidity_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (182 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at the key switch validity fails with probability at most
`182 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 118528 / 2 ^ 128 + 503998 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. It
bounds the failure of a sufficient test, without the zero-coin rule. It does not measure how often
coverage fails, and it is not a hiding statement. -/
theorem keySwitchValidity_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitchValidity))
    (z : Fin Geometry.keySwitchValidity.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.keySwitchValidity.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned keySwitchValidityS (novelCoins beta128 raw) ℓ' = false} ≤
      182 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 118528 / 2 ^ 128 + 503998 / 2 ^ 128)) :=
  (keySwitchValidity_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left keySwitchValidity_coinFreeBadPruned_tier2_prob_le _)

end PQZcash.Hinoki.ZK.Prune

namespace PQZcash.Hinoki.ZK.LeafRank

open PQZcash.Oracle PQZcash.Fields LinearMap Module Submodule Level Disclosures LayoutS Novel
  NovelCoins GoodProb Fibre
open scoped ENNReal

attribute [local instance] zmodModule128

/-! ## A closed column of level 0 -/

/-- **The room at the payment of 2 notes**: 43 of 80. The opened positions, the binding points, the
DEEP points of the first round and one closed position fit on the cube of a lane, which has
`16 · 5 = 80` coefficients. -/
theorem payment2_leafRoom : LeafRoom Geometry.payment2 payment2S where
  lanes₀ := rfl
  cube_first := payment2S_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **At the payment of 2 notes, a closed column of level 0 has rank at least `8 - coinHits` modulo
the view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for `A`. For all
coins, with no public check. Here `pins + deep₀ 0 = 2 + 3 = 5` is the most `coinHits` can be, so at
least three dimensions remain even when all five points coincide with the position. -/
theorem payment2_leaf_rank_capstone (raw : Raw F128 Geometry.payment2)
    (ℓ' : Dual F128 (Words F128 Geometry.payment2))
    (hℓ' : ∀ v ∈ cubeWords payment2S, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P payment2S)).map
        (columnAt beta128 x ∘ₗ P payment2S)) :=
  payment2_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **The room at the payment of 5 notes**: 41 of 80. The opened positions, the binding points, the
DEEP points of the first round and one closed position fit on the cube of a lane, which has
`16 · 5 = 80` coefficients. -/
theorem payment5_leafRoom : LeafRoom Geometry.payment5 payment5S where
  lanes₀ := rfl
  cube_first := payment5S_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **At the payment of 5 notes, a closed column of level 0 has rank at least `8 - coinHits` modulo
the view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for `A`. For all
coins, with no public check. Here `pins + deep₀ 0 = 2 + 3 = 5` is the most `coinHits` can be, so at
least three dimensions remain even when all five points coincide with the position. -/
theorem payment5_leaf_rank_capstone (raw : Raw F128 Geometry.payment5)
    (ℓ' : Dual F128 (Words F128 Geometry.payment5))
    (hℓ' : ∀ v ∈ cubeWords payment5S, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P payment5S)).map
        (columnAt beta128 x ∘ₗ P payment5S)) :=
  payment5_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **The room at the key switch validity**: 43 of 80. The opened positions, the binding points, the
DEEP points of the first round and one closed position fit on the cube of a lane, which has
`16 · 5 = 80` coefficients. -/
theorem keySwitchValidity_leafRoom : LeafRoom Geometry.keySwitchValidity keySwitchValidityS where
  lanes₀ := rfl
  cube_first := keySwitchValidityS_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **At the key switch validity, a closed column of level 0 has rank at least `8 - coinHits` modulo
the view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for `A`. For all
coins, with no public check. Here `pins + deep₀ 0 = 2 + 3 = 5` is the most `coinHits` can be, so at
least three dimensions remain even when all five points coincide with the position. -/
theorem keySwitchValidity_leaf_rank_capstone (raw : Raw F128 Geometry.keySwitchValidity)
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitchValidity))
    (hℓ' : ∀ v ∈ cubeWords keySwitchValidityS, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P keySwitchValidityS)).map
        (columnAt beta128 x ∘ₗ P keySwitchValidityS)) :=
  keySwitchValidity_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At the payment of 2 notes, a guess of a closed column of level 0 from the view of the compact
game is right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E` of the view
on which `x` is closed and at most `j` field coins fall on `x`. It is `LeafRoom.leaf_guess_prob_le`
at this opening. With `j = 5`, the most at this opening, the bound is `|F128| ^ -3`. The view
here is the pins and the rows `LmapC`: no game without salts on the first tree is stated at this
opening. -/
theorem payment2_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.payment2 →ₗ[F128] (Fin Geometry.payment2.pins → F128))
    (raw : (Fin Geometry.payment2.pins → F128) → Raw F128 Geometry.payment2)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.payment2.pins → F128) → Dual F128 (Words F128 Geometry.payment2))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords payment2S, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.payment2.pins → F128) × (Fin Geometry.payment2.laterCount → F128) →
      Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.payment2)
    (g : (Fin Geometry.payment2.pins → F128) × (Fin Geometry.payment2.laterCount → F128) →
      Tab Geometry.payment2.lanes₀ F128) :
    (uniform (payment2S.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P payment2S) w₀ p) ∧
          columnAt beta128 x (w₀ + P payment2S p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P payment2S) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (payment2S.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P payment2S) w₀ p)} :=
  payment2_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At the payment of 5 notes, a guess of a closed column of level 0 from the view of the compact
game is right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E` of the view
on which `x` is closed and at most `j` field coins fall on `x`. It is `LeafRoom.leaf_guess_prob_le`
at this opening. With `j = 5`, the most at this opening, the bound is `|F128| ^ -3`. The view
here is the pins and the rows `LmapC`: no game without salts on the first tree is stated at this
opening. -/
theorem payment5_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.payment5 →ₗ[F128] (Fin Geometry.payment5.pins → F128))
    (raw : (Fin Geometry.payment5.pins → F128) → Raw F128 Geometry.payment5)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.payment5.pins → F128) → Dual F128 (Words F128 Geometry.payment5))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords payment5S, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.payment5.pins → F128) × (Fin Geometry.payment5.laterCount → F128) →
      Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.payment5)
    (g : (Fin Geometry.payment5.pins → F128) × (Fin Geometry.payment5.laterCount → F128) →
      Tab Geometry.payment5.lanes₀ F128) :
    (uniform (payment5S.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P payment5S) w₀ p) ∧
          columnAt beta128 x (w₀ + P payment5S p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P payment5S) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (payment5S.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P payment5S) w₀ p)} :=
  payment5_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At the key switch validity, a guess of a closed column of level 0 from the view of the compact
game is right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E` of the view
on which `x` is closed and at most `j` field coins fall on `x`. It is `LeafRoom.leaf_guess_prob_le`
at this opening. With `j = 5`, the most at this opening, the bound is `|F128| ^ -3`. The view
here is the pins and the rows `LmapC`. The game without salts on the first tree at this opening
is in `KeySwitchValidity/PlainRom.lean`, which uses `keySwitchValidity_leafRoom`. -/
theorem keySwitchValidity_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.keySwitchValidity →ₗ[F128]
      (Fin Geometry.keySwitchValidity.pins → F128))
    (raw : (Fin Geometry.keySwitchValidity.pins → F128) → Raw F128 Geometry.keySwitchValidity)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.keySwitchValidity.pins → F128) →
      Dual F128 (Words F128 Geometry.keySwitchValidity))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords keySwitchValidityS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.keySwitchValidity.pins → F128) ×
      (Fin Geometry.keySwitchValidity.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.keySwitchValidity)
    (g : (Fin Geometry.keySwitchValidity.pins → F128) ×
      (Fin Geometry.keySwitchValidity.laterCount → F128) →
      Tab Geometry.keySwitchValidity.lanes₀ F128) :
    (uniform (keySwitchValidityS.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P keySwitchValidityS) w₀ p) ∧
          columnAt beta128 x (w₀ + P keySwitchValidityS p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P keySwitchValidityS) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (keySwitchValidityS.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P keySwitchValidityS) w₀ p)} :=
  keySwitchValidity_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

end PQZcash.Hinoki.ZK.LeafRank

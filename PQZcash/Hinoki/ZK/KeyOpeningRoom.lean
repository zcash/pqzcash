module

public import PQZcash.Hinoki.ZK.GoodProbFinal
public import PQZcash.Hinoki.ZK.GoodProbLevelNovel
public import PQZcash.Hinoki.ZK.GoodProbScalarBound
public import PQZcash.Hinoki.ZK.KeyOpening

@[expose] public section

/-!
# The room conditions of completeness, for the opening of any key

The bounds on how often the public check rejects an honest attempt
(`PruneComplete.lean`, `PruneStruct.lean`, `CoinFreeBound.lean`) take a geometry and a placement
with hypotheses on sizes: the dimension of the tables holds the opened lanes and the points of
each round (`Room`, `RoomL`), the cube blocks come first, and the final vectors that the pads
reach contain the first `d` coordinates. This file collects them in one statement,
`CheckRoom G S N₀ N₁ d`, and proves it at the four Recovery keys of `KeyOpening.lean`, with the
fixed placement and `d = 88`. It has no probability.

`CheckRoom` has the field `G.lanes₁ = 3`, 8 lanes at level 1. `CheckRoomL` is the same statement
without that field, and `CheckRoom.toL` gives it. The consequences of the conditions that the
bounds read (`low_pos`, `finalWords_pos`, `lanes₀_le`, `words₁`, `low_le_pow`) do not need the
number three: they are proved for `CheckRoomL`, and those of `CheckRoom` are their cases.
`KeyOpeningWideRoom.lean` proves `CheckRoomL` at the openings with 16 lanes at level 1.

## Results

| Opening | Trees | `h2Count deep₀ 0` | `scalarCount` | Level 1 | `h0Count`, extra | Last round |
| --- | --- | --- | --- | --- | --- | --- |
| `recovery15` | `2 ^ 17`, `2 ^ 16` | 57 | 74 | 155822 | 94, 85 | 61 of 64 |
| `joinSplit2` | `2 ^ 18`, `2 ^ 17` | 30 | 57 | 98040 | 71, 62 | 46 of 80 |
| `orchardRecovery` | `2 ^ 18`, `2 ^ 17` | 30 | 57 | 122460 | 74, 65 | 47 of 80 |
| `saplingRecovery` | `2 ^ 18`, `2 ^ 17` | 30 | 57 | 179045 | 77, 68 | 50 of 80 |
| `joinSplit5` | `2 ^ 19`, `2 ^ 18` | 30 | 57 | 235612 | 74, 65 | 47 of 80 |
| key switch | `CheckRoom` false | 30 | 57 | | 92, 83 | 68 of 80 |

"Level 1" is the count of the test of level 1, `4 + goodCount …`; "extra" is `h0ExtraCount`;
the last round is that of `Room` at level 0. The header count is `5 + 2 * N₀`. The column of
`2 ^ 15` is in `GoodProbFinal.lean`, `GoodProbScalarBound.lean`, `GoodProbHeader.lean` and
`PruneComplete.lean`, except `recovery15_checkRoom`.

**The counts read the occupied prefix.** The table of level 1 has `2 ^ 4 * finalWords`
coordinates, so the count of level 1 grows with the occupied blocks of the key. The level-0 term
of the bounds, `h2Count deep₀ 0` times the words of the model, reads them too
(`KeyOpeningComplete.lean`).

**The key switch.** It is the opening `keySwitch` of `KeyOpening.lean`, 53 occupied blocks.
`Room` holds at level 0 (`keySwitch_room_pins`). `RoomL` does not hold at level 1: it counts the
54 singles of level 0 as fixed at every round, and at the second round
`32 · 2 + 54 + 6 = 124` is more than `2 · 53` (`keySwitch_not_roomL`). So `CheckRoom` is false
there for every size of trees and every `d` (`keySwitch_not_checkRoom`), and the bounds of
completeness that take `CheckRoom` say nothing about the key switch. `KeyOpeningSwitch.lean`
has the room condition with the carried singles counted by halves, which holds there.
Hiding does not need them.

The conditions here do not read the number of home blocks; they read the 10 cube blocks,
`m₁ = 88` (53 at the key switch) and the geometry.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Fields LinearMap Module Level Disclosures LayoutS

/-- **The conditions on sizes under which the bounds of completeness hold**, for a geometry
`G`, a placement `S`, trees of `N₀` and `N₁` positions and a number `d` of low coordinates.
All but `cube_first` and `low` are inequalities of integers. `cube_first` and `low` are facts
of the placement; for the family of `LayoutSFamily.lean` they hold with `d = m₁`
(`Family.cube_first`, `Family.lowFinal_of_low`). -/
structure CheckRoom (G : Geometry) (S : Placement G) (N₀ N₁ d : ℕ) : Prop where
  /-- Level 0 has at least three rounds. -/
  lanes₀ : 3 ≤ G.lanes₀
  /-- Level 1 has three rounds: the facts on the basis `beta128` are for the basis twisted
  three times. -/
  lanes₁ : G.lanes₁ = 3
  /-- The positions of the words of the model, the occupied prefix of the message, have field
  elements of the basis. -/
  words : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ 128
  /-- The cube blocks are the first blocks of the final index. -/
  cube_first : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)
  /-- Level 0: the cube holds the opened lanes, the binding points and the DEEP points of
  every round. -/
  room₀ : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0
  queries_pins : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The first round of level 0 has a DEEP point. -/
  deep_first : ∀ k : Fin G.lanes₀, (k : ℕ) = 0 → 0 < G.deep₀ k
  /-- The round of level 0 before the last has two DEEP points. -/
  deep_fold : ∀ k : Fin G.lanes₀, (k : ℕ) + 2 = G.lanes₀ → 2 ≤ G.deep₀ k
  /-- Level 1: the blocks before the block pads hold the opened lanes, the singles of level 0
  and the points of every round. -/
  room₁ : ∀ k : Fin G.lanes₀, (k : ℕ) + 1 = G.lanes₀ →
    RoomL G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.queries₀ G.deep₁
      (G.switchPins + G.deep₀ k)
  /-- The pads reach the final vectors supported on the first `d` coordinates. -/
  low : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S
  low_le : d ≤ G.finalWords
  queries_low : G.queries₀ + G.queries₁ ≤ d
  queries₀ : 2 ≤ G.queries₀
  queries₁ : 2 ≤ G.queries₁
  queries₀_le : G.queries₀ ≤ N₀
  queries₁_le : G.queries₁ ≤ N₁
  size₀ : N₀ ≤ 2 ^ 128
  size₁ : N₁ ≤ 2 ^ 128

/-- **The conditions on sizes under which the bounds of completeness hold, for any number of
lanes at level 1.** The fields of `CheckRoom` without `G.lanes₁ = 3`. The bounds of
`KeyOpeningComplete.lean` are proved from this statement; `CheckRoom` is kept for the keys with
8 lanes at level 1, where it also gives the statements that say which singles `Prune.prune`
drops. -/
structure CheckRoomL (G : Geometry) (S : Placement G) (N₀ N₁ d : ℕ) : Prop where
  /-- Level 0 has at least three rounds. -/
  lanes₀ : 3 ≤ G.lanes₀
  /-- The positions of the words of the model, the occupied prefix of the message, have field
  elements of the basis. -/
  words : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ 128
  /-- The cube blocks are the first blocks of the final index. -/
  cube_first : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)
  /-- Level 0: the cube holds the opened lanes, the binding points and the DEEP points of
  every round. -/
  room₀ : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0
  queries_pins : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The first round of level 0 has a DEEP point. -/
  deep_first : ∀ k : Fin G.lanes₀, (k : ℕ) = 0 → 0 < G.deep₀ k
  /-- The round of level 0 before the last has two DEEP points. -/
  deep_fold : ∀ k : Fin G.lanes₀, (k : ℕ) + 2 = G.lanes₀ → 2 ≤ G.deep₀ k
  /-- Level 1: the blocks before the block pads hold the opened lanes, the singles of level 0
  and the points of every round. -/
  room₁ : ∀ k : Fin G.lanes₀, (k : ℕ) + 1 = G.lanes₀ →
    RoomL G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.queries₀ G.deep₁
      (G.switchPins + G.deep₀ k)
  /-- The pads reach the final vectors supported on the first `d` coordinates. -/
  low : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S
  low_le : d ≤ G.finalWords
  queries_low : G.queries₀ + G.queries₁ ≤ d
  queries₀ : 2 ≤ G.queries₀
  queries₁ : 2 ≤ G.queries₁
  queries₀_le : G.queries₀ ≤ N₀
  queries₁_le : G.queries₁ ≤ N₁
  size₀ : N₀ ≤ 2 ^ 128
  size₁ : N₁ ≤ 2 ^ 128

/-- `CheckRoom` gives `CheckRoomL`: it has every field of it. The lemmas of `CheckRoom` below
and the bounds `Prune.checkRoom_…` of `KeyOpeningComplete.lean` are proved through it. -/
theorem CheckRoom.toL {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}
    (R : CheckRoom G S N₀ N₁ d) : CheckRoomL G S N₀ N₁ d where
  lanes₀ := R.lanes₀
  words := R.words
  cube_first := R.cube_first
  room₀ := R.room₀
  queries_pins := R.queries_pins
  deep_first := R.deep_first
  deep_fold := R.deep_fold
  room₁ := R.room₁
  low := R.low
  low_le := R.low_le
  queries_low := R.queries_low
  queries₀ := R.queries₀
  queries₁ := R.queries₁
  queries₀_le := R.queries₀_le
  queries₁_le := R.queries₁_le
  size₀ := R.size₀
  size₁ := R.size₁

namespace CheckRoomL

variable {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}

/-- At least four low coordinates: two opened positions at each level fit in them
(`queries_low`). `KeyOpeningComplete` needs `3 ≤ d` to apply the facts on `beta128`. -/
theorem low_pos (R : CheckRoomL G S N₀ N₁ d) : 4 ≤ d := by
  have := R.queries_low
  have := R.queries₀
  have := R.queries₁
  omega

/-- At least four final words, since the low coordinates are among them. Gives the positive
`finalWords` that `lanes_le` and the bounds of `KeyOpeningComplete` need. -/
theorem finalWords_pos (R : CheckRoomL G S N₀ N₁ d) : 4 ≤ G.finalWords :=
  R.low_pos.trans R.low_le

/-- The two levels have at most `128` rounds together: the positions of the words are field
elements of the basis (`words`). -/
theorem lanes_le (R : CheckRoomL G S N₀ N₁ d) : G.lanes₀ + G.lanes₁ ≤ 128 := by
  have h : 2 ^ (G.lanes₀ + G.lanes₁) ≤ 2 ^ 128 :=
    (Nat.le_mul_of_pos_right _ (by have := R.finalWords_pos; omega)).trans R.words
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- Level 0 has at most `128` rounds. This is the side condition on the number of rounds of
`rankCheckPruned_fail_posOf_pins_prob_le` in `KeyOpeningComplete`. -/
theorem lanes₀_le (R : CheckRoomL G S N₀ N₁ d) : G.lanes₀ ≤ 128 :=
  (Nat.le_add_right _ _).trans R.lanes_le

/-- Level 1 has fewer than `128` rounds. The bounds of `KeyOpeningComplete` read the number of
rounds of level 1 through this, except the bound with two tiers. -/
theorem lanes₁_lt (R : CheckRoomL G S N₀ N₁ d) : G.lanes₁ < 128 := by
  have := R.lanes_le
  have := R.lanes₀
  omega

/-- The words of level 1 have field elements of the basis. -/
theorem words₁ (R : CheckRoomL G S N₀ N₁ d) : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ 128 :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by have := R.lanes₀; omega))).trans
    R.words

/-- The low coordinates have field elements of the basis twisted `lanes₁` times. -/
theorem low_le_pow (R : CheckRoomL G S N₀ N₁ d) : d ≤ 2 ^ (128 - G.lanes₁) := by
  have hl := R.lanes₁_lt
  have e : (2 : ℕ) ^ 128 = 2 ^ G.lanes₁ * 2 ^ (128 - G.lanes₁) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : 2 ^ G.lanes₁ * d ≤ 2 ^ G.lanes₁ * 2 ^ (128 - G.lanes₁) := by
    rw [← e]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.le_succ _)) R.low_le).trans R.words₁
  exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)

end CheckRoomL

namespace CheckRoom

variable {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}

/-- At least four low coordinates: two opened positions at each level fit in them
(`queries_low`). `KeyOpeningComplete` needs `3 ≤ d` to apply the facts on `beta128`. -/
theorem low_pos (R : CheckRoom G S N₀ N₁ d) : 4 ≤ d :=
  R.toL.low_pos

/-- At least four final words, since the low coordinates are among them. Gives the positive
`finalWords` that `lanes₀_le` and the bounds of `KeyOpeningComplete` need. -/
theorem finalWords_pos (R : CheckRoom G S N₀ N₁ d) : 4 ≤ G.finalWords :=
  R.toL.finalWords_pos

/-- Level 0 has at most `128` rounds: its positions are field elements of the basis
(`words`). This is the side condition on the number of rounds of
`rankCheckPruned_fail_posOf_pins_prob_le` in `KeyOpeningComplete`. -/
theorem lanes₀_le (R : CheckRoom G S N₀ N₁ d) : G.lanes₀ ≤ 128 :=
  R.toL.lanes₀_le

/-- The words of level 1 have field elements of the basis. -/
theorem words₁ (R : CheckRoom G S N₀ N₁ d) : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ 128 :=
  R.toL.words₁

/-- The low coordinates have field elements of the basis twisted `lanes₁` times. -/
theorem low_le_pow (R : CheckRoom G S N₀ N₁ d) : d ≤ 2 ^ (128 - G.lanes₁) :=
  R.toL.low_le_pow

end CheckRoom

/-! ## `2 ^ 15` words -/

/-- At `2 ^ 15` words the blocks before the block pads hold the opened lanes of level 1, the
singles of level 0 and the points of every round of level 1. At the last round they are `77`
of `80`. -/
theorem recovery15_roomL :
    RoomL Geometry.recovery.queries₁ 80 Geometry.recovery.queries₀ Geometry.recovery.deep₁
      (Geometry.recovery.switchPins + Geometry.recovery.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- **The conditions of completeness hold at `2 ^ 15` words**, for trees of `2 ^ 17` and
`2 ^ 16` positions and the first `80` coordinates. -/
theorem recovery15_checkRoom :
    CheckRoom Geometry.recovery recoveryS (2 ^ 17) (2 ^ 16) 80 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := recoveryS_cube_first
  room₀ := recovery_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact recovery15_roomL
  low u hu i := hu _ (by
    have h := recoveryBlk_block (i : Fin 176)
    change 80 ≤ ((recoveryBlk (.inr (.inr (.inr i))) : Fin Geometry.recovery.finalWords) : ℕ)
    omega)
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## IronwoodJoinSplit with two inputs -/

/-- At IronwoodJoinSplit with two inputs the rounds of level 0 have `3 + 6 + 9 + 12 = 30`
functionals with a coin, when the binding points are given. -/
theorem joinSplit2_h2Count_zero : h2Count Geometry.joinSplit2.deep₀ 0 = 30 := by
  decide

/-- At IronwoodJoinSplit with two inputs the cube of 80 coefficients holds the opened lanes, the
binding points and the DEEP points of every round of level 0. At the last round they are `46` of
`80`. -/
theorem joinSplit2_room_pins :
    Room Geometry.joinSplit2.queries₀ 80 Geometry.joinSplit2.deep₀
      Geometry.joinSplit2.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `joinSplit2S` the cube blocks are the first blocks of the final index. -/
theorem joinSplit2S_cube_first (s : Fin joinSplit2S.homeBlocks ⊕
    Fin joinSplit2S.laneBlocks ⊕ Fin joinSplit2S.blockBlocks) :
    joinSplit2S.cubeBlocks ≤ (joinSplit2S.blk (.inr s) : ℕ) :=
  Family.joinSplit2.cube_first s

/-- At IronwoodJoinSplit with two inputs, `lowFinal` contains the final vectors supported on the
first `88` coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem joinSplit2_lowFinal_of_low (u : Final F128 Geometry.joinSplit2)
    (hu : ∀ i : Fin Geometry.joinSplit2.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal joinSplit2S :=
  Family.joinSplit2.lowFinal_of_low u hu

/-- At IronwoodJoinSplit with two inputs the blocks before the block pads hold the opened lanes of
level 1, the singles of level 0 and the points of every round of level 1. At the last round they are
`63` of `88`. -/
theorem joinSplit2_roomL :
    RoomL Geometry.joinSplit2.queries₁ 88 Geometry.joinSplit2.queries₀
      Geometry.joinSplit2.deep₁
      (Geometry.joinSplit2.switchPins + Geometry.joinSplit2.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- At IronwoodJoinSplit with two inputs the count of the scalar conditions is `57`. -/
theorem joinSplit2_scalarCount : scalarCount Geometry.joinSplit2 = 57 := by decide

/-- At IronwoodJoinSplit with two inputs the count of the test of level 1 is `98040`. -/
theorem joinSplit2_goodCount :
    4 + goodCount (2 ^ (Geometry.joinSplit2.lanes₁ + 1) * Geometry.joinSplit2.finalWords)
      (2 ^ Geometry.joinSplit2.lanes₁) Geometry.joinSplit2.queries₀
      Geometry.joinSplit2.deep₁ (Geometry.joinSplit2.switchPins +
        Geometry.joinSplit2.deep₀ ⟨3, by decide⟩) = 98040 := by
  decide

/-- `H0` tests `71` coins at IronwoodJoinSplit with two inputs. -/
theorem joinSplit2_h0Count : h0Count Geometry.joinSplit2 = 71 := by decide

/-- `62` of the `71` coins of `H0` at IronwoodJoinSplit with two inputs are not tested by `H0'`. -/
theorem joinSplit2_h0ExtraCount : h0ExtraCount Geometry.joinSplit2 = 62 := by decide

/-- The count of the binding points that the bounds exclude at IronwoodJoinSplit with two inputs,
for a tree of `2 ^ 18` positions: `2 · 2 + 1 + 2 · 2 ^ 18`. -/
theorem joinSplit2_headerCount :
    Geometry.joinSplit2.pins * Geometry.joinSplit2.pins + 1 +
      Geometry.joinSplit2.pins * 2 ^ 18 = 5 + 2 ^ 19 := by
  decide

/-- **The conditions of completeness hold at IronwoodJoinSplit with two inputs**, for trees of
`2 ^ 18` and `2 ^ 17` positions and the first `88` coordinates. -/
theorem joinSplit2_checkRoom :
    CheckRoom Geometry.joinSplit2 joinSplit2S (2 ^ 18) (2 ^ 17) 88 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := joinSplit2S_cube_first
  room₀ := joinSplit2_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact joinSplit2_roomL
  low := joinSplit2_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## OrchardRecovery -/

/-- At OrchardRecovery the rounds of level 0 have `3 + 6 + 9 + 12 = 30` functionals with a coin,
when the binding points are given. -/
theorem orchardRecovery_h2Count_zero : h2Count Geometry.orchardRecovery.deep₀ 0 = 30 := by
  decide

/-- At OrchardRecovery the cube of 80 coefficients holds the opened lanes, the binding points and
the DEEP points of every round of level 0. At the last round they are `47` of `80`. -/
theorem orchardRecovery_room_pins :
    Room Geometry.orchardRecovery.queries₀ 80 Geometry.orchardRecovery.deep₀
      Geometry.orchardRecovery.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `orchardRecoveryS` the cube blocks are the first blocks of the final index. -/
theorem orchardRecoveryS_cube_first (s : Fin orchardRecoveryS.homeBlocks ⊕
    Fin orchardRecoveryS.laneBlocks ⊕ Fin orchardRecoveryS.blockBlocks) :
    orchardRecoveryS.cubeBlocks ≤ (orchardRecoveryS.blk (.inr s) : ℕ) :=
  Family.orchardRecovery.cube_first s

/-- At OrchardRecovery, `lowFinal` contains the final vectors supported on the first `88`
coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem orchardRecovery_lowFinal_of_low (u : Final F128 Geometry.orchardRecovery)
    (hu : ∀ i : Fin Geometry.orchardRecovery.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal orchardRecoveryS :=
  Family.orchardRecovery.lowFinal_of_low u hu

/-- At OrchardRecovery the blocks before the block pads hold the opened lanes of level 1, the
singles of level 0 and the points of every round of level 1. At the last round they are `67` of
`88`. -/
theorem orchardRecovery_roomL :
    RoomL Geometry.orchardRecovery.queries₁ 88 Geometry.orchardRecovery.queries₀
      Geometry.orchardRecovery.deep₁
      (Geometry.orchardRecovery.switchPins + Geometry.orchardRecovery.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- At OrchardRecovery the count of the scalar conditions is `57`. -/
theorem orchardRecovery_scalarCount : scalarCount Geometry.orchardRecovery = 57 := by decide

/-- At OrchardRecovery the count of the test of level 1 is `122460`. -/
theorem orchardRecovery_goodCount :
    4 + goodCount (2 ^ (Geometry.orchardRecovery.lanes₁ + 1) * Geometry.orchardRecovery.finalWords)
      (2 ^ Geometry.orchardRecovery.lanes₁) Geometry.orchardRecovery.queries₀
      Geometry.orchardRecovery.deep₁ (Geometry.orchardRecovery.switchPins +
        Geometry.orchardRecovery.deep₀ ⟨3, by decide⟩) = 122460 := by
  decide

/-- `H0` tests `74` coins at OrchardRecovery. -/
theorem orchardRecovery_h0Count : h0Count Geometry.orchardRecovery = 74 := by decide

/-- `65` of the `74` coins of `H0` at OrchardRecovery are not tested by `H0'`. -/
theorem orchardRecovery_h0ExtraCount : h0ExtraCount Geometry.orchardRecovery = 65 := by decide

/-- The count of the binding points that the bounds exclude at OrchardRecovery, for a tree of
`2 ^ 18` positions: `2 · 2 + 1 + 2 · 2 ^ 18`. -/
theorem orchardRecovery_headerCount :
    Geometry.orchardRecovery.pins * Geometry.orchardRecovery.pins + 1 +
      Geometry.orchardRecovery.pins * 2 ^ 18 = 5 + 2 ^ 19 := by
  decide

/-- **The conditions of completeness hold at OrchardRecovery**, for trees of `2 ^ 18` and `2 ^ 17`
positions and the first `88` coordinates. -/
theorem orchardRecovery_checkRoom :
    CheckRoom Geometry.orchardRecovery orchardRecoveryS (2 ^ 18) (2 ^ 17) 88 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := orchardRecoveryS_cube_first
  room₀ := orchardRecovery_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact orchardRecovery_roomL
  low := orchardRecovery_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## SaplingRecovery -/

/-- At SaplingRecovery the rounds of level 0 have `3 + 6 + 9 + 12 = 30` functionals with a coin,
when the binding points are given. -/
theorem saplingRecovery_h2Count_zero : h2Count Geometry.saplingRecovery.deep₀ 0 = 30 := by
  decide

/-- At SaplingRecovery the cube of 80 coefficients holds the opened lanes, the binding points and
the DEEP points of every round of level 0. At the last round they are `50` of `80`. -/
theorem saplingRecovery_room_pins :
    Room Geometry.saplingRecovery.queries₀ 80 Geometry.saplingRecovery.deep₀
      Geometry.saplingRecovery.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `saplingRecoveryS` the cube blocks are the first blocks of the final index. -/
theorem saplingRecoveryS_cube_first (s : Fin saplingRecoveryS.homeBlocks ⊕
    Fin saplingRecoveryS.laneBlocks ⊕ Fin saplingRecoveryS.blockBlocks) :
    saplingRecoveryS.cubeBlocks ≤ (saplingRecoveryS.blk (.inr s) : ℕ) :=
  Family.saplingRecovery.cube_first s

/-- At SaplingRecovery, `lowFinal` contains the final vectors supported on the first `88`
coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem saplingRecovery_lowFinal_of_low (u : Final F128 Geometry.saplingRecovery)
    (hu : ∀ i : Fin Geometry.saplingRecovery.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal saplingRecoveryS :=
  Family.saplingRecovery.lowFinal_of_low u hu

/-- At SaplingRecovery the blocks before the block pads hold the opened lanes of level 1, the
singles of level 0 and the points of every round of level 1. At the last round they are `72` of
`88`. -/
theorem saplingRecovery_roomL :
    RoomL Geometry.saplingRecovery.queries₁ 88 Geometry.saplingRecovery.queries₀
      Geometry.saplingRecovery.deep₁
      (Geometry.saplingRecovery.switchPins + Geometry.saplingRecovery.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- At SaplingRecovery the count of the scalar conditions is `57`. -/
theorem saplingRecovery_scalarCount : scalarCount Geometry.saplingRecovery = 57 := by decide

/-- At SaplingRecovery the count of the test of level 1 is `179045`. -/
theorem saplingRecovery_goodCount :
    4 + goodCount (2 ^ (Geometry.saplingRecovery.lanes₁ + 1) * Geometry.saplingRecovery.finalWords)
      (2 ^ Geometry.saplingRecovery.lanes₁) Geometry.saplingRecovery.queries₀
      Geometry.saplingRecovery.deep₁ (Geometry.saplingRecovery.switchPins +
        Geometry.saplingRecovery.deep₀ ⟨3, by decide⟩) = 179045 := by
  decide

/-- `H0` tests `77` coins at SaplingRecovery. -/
theorem saplingRecovery_h0Count : h0Count Geometry.saplingRecovery = 77 := by decide

/-- `68` of the `77` coins of `H0` at SaplingRecovery are not tested by `H0'`. -/
theorem saplingRecovery_h0ExtraCount : h0ExtraCount Geometry.saplingRecovery = 68 := by decide

/-- The count of the binding points that the bounds exclude at SaplingRecovery, for a tree of
`2 ^ 18` positions: `2 · 2 + 1 + 2 · 2 ^ 18`. -/
theorem saplingRecovery_headerCount :
    Geometry.saplingRecovery.pins * Geometry.saplingRecovery.pins + 1 +
      Geometry.saplingRecovery.pins * 2 ^ 18 = 5 + 2 ^ 19 := by
  decide

/-- **The conditions of completeness hold at SaplingRecovery**, for trees of `2 ^ 18` and `2 ^ 17`
positions and the first `88` coordinates. -/
theorem saplingRecovery_checkRoom :
    CheckRoom Geometry.saplingRecovery saplingRecoveryS (2 ^ 18) (2 ^ 17) 88 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := saplingRecoveryS_cube_first
  room₀ := saplingRecovery_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact saplingRecovery_roomL
  low := saplingRecovery_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## IronwoodJoinSplit with five inputs -/

/-- At IronwoodJoinSplit with five inputs the rounds of level 0 have `3 + 6 + 9 + 12 = 30`
functionals with a coin, when the binding points are given. -/
theorem joinSplit5_h2Count_zero : h2Count Geometry.joinSplit5.deep₀ 0 = 30 := by
  decide

/-- At IronwoodJoinSplit with five inputs the cube of 80 coefficients holds the opened lanes, the
binding points and the DEEP points of every round of level 0. At the last round they are `47` of
`80`. -/
theorem joinSplit5_room_pins :
    Room Geometry.joinSplit5.queries₀ 80 Geometry.joinSplit5.deep₀
      Geometry.joinSplit5.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `joinSplit5S` the cube blocks are the first blocks of the final index. -/
theorem joinSplit5S_cube_first (s : Fin joinSplit5S.homeBlocks ⊕
    Fin joinSplit5S.laneBlocks ⊕ Fin joinSplit5S.blockBlocks) :
    joinSplit5S.cubeBlocks ≤ (joinSplit5S.blk (.inr s) : ℕ) :=
  Family.joinSplit5.cube_first s

/-- At IronwoodJoinSplit with five inputs, `lowFinal` contains the final vectors supported on the
first `88` coordinates: the block-pad blocks are the coordinates from `88` on. -/
theorem joinSplit5_lowFinal_of_low (u : Final F128 Geometry.joinSplit5)
    (hu : ∀ i : Fin Geometry.joinSplit5.finalWords, 88 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal joinSplit5S :=
  Family.joinSplit5.lowFinal_of_low u hu

/-- At IronwoodJoinSplit with five inputs the blocks before the block pads hold the opened lanes of
level 1, the singles of level 0 and the points of every round of level 1. At the last round they are
`67` of `88`. -/
theorem joinSplit5_roomL :
    RoomL Geometry.joinSplit5.queries₁ 88 Geometry.joinSplit5.queries₀
      Geometry.joinSplit5.deep₁
      (Geometry.joinSplit5.switchPins + Geometry.joinSplit5.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- At IronwoodJoinSplit with five inputs the count of the scalar conditions is `57`. -/
theorem joinSplit5_scalarCount : scalarCount Geometry.joinSplit5 = 57 := by decide

/-- At IronwoodJoinSplit with five inputs the count of the test of level 1 is `235612`. -/
theorem joinSplit5_goodCount :
    4 + goodCount (2 ^ (Geometry.joinSplit5.lanes₁ + 1) * Geometry.joinSplit5.finalWords)
      (2 ^ Geometry.joinSplit5.lanes₁) Geometry.joinSplit5.queries₀
      Geometry.joinSplit5.deep₁ (Geometry.joinSplit5.switchPins +
        Geometry.joinSplit5.deep₀ ⟨3, by decide⟩) = 235612 := by
  decide

/-- `H0` tests `74` coins at IronwoodJoinSplit with five inputs. -/
theorem joinSplit5_h0Count : h0Count Geometry.joinSplit5 = 74 := by decide

/-- `65` of the `74` coins of `H0` at IronwoodJoinSplit with five inputs are not tested by `H0'`. -/
theorem joinSplit5_h0ExtraCount : h0ExtraCount Geometry.joinSplit5 = 65 := by decide

/-- The count of the binding points that the bounds exclude at IronwoodJoinSplit with five inputs,
for a tree of `2 ^ 19` positions: `2 · 2 + 1 + 2 · 2 ^ 19`. -/
theorem joinSplit5_headerCount :
    Geometry.joinSplit5.pins * Geometry.joinSplit5.pins + 1 +
      Geometry.joinSplit5.pins * 2 ^ 19 = 5 + 2 ^ 20 := by
  decide

/-- **The conditions of completeness hold at IronwoodJoinSplit with five inputs**, for trees of
`2 ^ 19` and `2 ^ 18` positions and the first `88` coordinates. -/
theorem joinSplit5_checkRoom :
    CheckRoom Geometry.joinSplit5 joinSplit5S (2 ^ 19) (2 ^ 18) 88 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := joinSplit5S_cube_first
  room₀ := joinSplit5_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact joinSplit5_roomL
  low := joinSplit5_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## The key switch -/

/-- At the key switch the rounds of level 0 have `3 + 6 + 9 + 12 = 30` functionals with a
coin, when the binding points are given. -/
theorem keySwitch_h2Count_zero : h2Count Geometry.keySwitch.deep₀ 0 = 30 := by
  decide

/-- At the key switch the cube of 80 coefficients holds the opened lanes, the binding points
and the DEEP points of every round of level 0. At the last round they are `68` of `80`. -/
theorem keySwitch_room_pins :
    Room Geometry.keySwitch.queries₀ 80 Geometry.keySwitch.deep₀ Geometry.keySwitch.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `keySwitchS` the cube blocks are the first blocks of the final index. -/
theorem keySwitchS_cube_first (s : Fin keySwitchS.homeBlocks ⊕
    Fin keySwitchS.laneBlocks ⊕ Fin keySwitchS.blockBlocks) :
    keySwitchS.cubeBlocks ≤ (keySwitchS.blk (.inr s) : ℕ) :=
  Family.keySwitch.cube_first s

/-- At the key switch the count of the scalar conditions is `57`. -/
theorem keySwitch_scalarCount : scalarCount Geometry.keySwitch = 57 := by decide

/-- `H0` tests `92` coins at the key switch. -/
theorem keySwitch_h0Count : h0Count Geometry.keySwitch = 92 := by decide

/-- `83` of the `92` coins of `H0` at the key switch are not tested by `H0'`. -/
theorem keySwitch_h0ExtraCount : h0ExtraCount Geometry.keySwitch = 83 := by decide

/-- **At the key switch the room condition of level 1 fails.** With the 54 singles of level 0
fixed, the second round of level 1 has `32 · 2 + 54 + (2 + 2 + 2) = 124` vectors in a
dimension of `2 · 53`. -/
theorem keySwitch_not_roomL :
    ¬ RoomL Geometry.keySwitch.queries₁ 53 Geometry.keySwitch.queries₀ Geometry.keySwitch.deep₁
      (Geometry.keySwitch.switchPins + Geometry.keySwitch.deep₀ ⟨3, by decide⟩) :=
  fun h => absurd h.2.1 (by decide)

/-- **The conditions of completeness do not hold at the key switch**, for any size of trees
and any number of low coordinates: `keySwitch_not_roomL`. The bounds of completeness that take
`CheckRoom` say nothing there. -/
theorem keySwitch_not_checkRoom (N₀ N₁ d : ℕ) :
    ¬ CheckRoom Geometry.keySwitch keySwitchS N₀ N₁ d :=
  fun R => keySwitch_not_roomL (R.room₁ ⟨3, by decide⟩ rfl)

end PQZcash.Hinoki.ZK.GoodProb

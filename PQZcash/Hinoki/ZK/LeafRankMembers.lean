module

public import PQZcash.Hinoki.ZK.KeyOpeningRoom
public import PQZcash.Hinoki.ZK.LeafRankNovel

@[expose] public section

/-!
# A closed column of level 0 at the six openings

`LeafRankNovel.lean` bounds the rank of a closed column of level 0 modulo the view, and the
probability of a guess of the column, for a placement with room on its cube. This file states the
room as `LeafRoom`, gives the bounds over `F128` with the basis `beta128` for every geometry
and placement with that room, and shows the room at six openings: `2 ^ 15` words with
`recoveryS`; and the four Recovery keys and the key switch of `KeyOpening.lean` with the fixed
placement (`joinSplit2S`, `orchardRecoveryS`, `saplingRecoveryS`, `joinSplit5S`, `keySwitchS`).

## The room

A lane of level 0 has `2 ^ lanes₁ * C` coefficients on the `C` cube blocks. The opening at
`2 ^ 15` words has 64 coefficients per lane. Each fixed placement has 80. One closed column
needs one coefficient in addition to those used by the opened positions, the binding points
and the first round’s DEEP points.

| Opening | Opened | Binding | DEEP | Room |
| --- | --- | --- | --- | --- |
| `2 ^ 15` words | 37 | 2 | 6 | 46 of 64 |
| IronwoodJoinSplit with two inputs | 32 | 2 | 3 | 38 of 80 |
| OrchardRecovery | 33 | 2 | 3 | 39 of 80 |
| SaplingRecovery | 36 | 2 | 3 | 42 of 80 |
| IronwoodJoinSplit with five inputs | 33 | 2 | 3 | 39 of 80 |
| key switch | 54 | 2 | 3 | 60 of 80 |

## Results

* `LeafRoom.leaf_rank_capstone`: the column at a closed position has rank at least
  `8 - coinHits` on the pads modulo the view, for all coins.
* `LeafRoom.leaf_guess_prob_le`: **a guess of the column from the view of the compact game is
  right with probability at most `2 ^ -(128 * (8 - j))`** relative to an event on which the
  position is closed and at most `j` field coins fall on it.
* `LeafRoom.leaf_value_prob_le`, `LeafRoom.leaf_pair_prob_le`: with nothing conditioned on, a
  column has a fixed value, and two columns are equal, with probability at most `|F128| ^ -16`.
* `recovery15_leafRoom`, `joinSplit2_leafRoom`, `orchardRecovery_leafRoom`,
  `saplingRecovery_leafRoom`, `joinSplit5_leafRoom`, `keySwitch_leafRoom`: the room at the six
  openings. `recovery15_leaf_rank_capstone`, …, `keySwitch_leaf_rank_capstone` and
  `recovery15_leaf_guess_prob_le`, …, `keySwitch_leaf_guess_prob_le` are the rank and the guess
  there.

## What is not shown

These statements say what the pads leave of a column and mention no game; the game without salts at
level 0 uses `LeafRoom.leaf_value_prob_le` and `LeafRoom.leaf_pair_prob_le` in
`PlainColumnKeys.lean`. The maximum `pins + deep₀ 0` for `coinHits` is 8 at `2 ^ 15` words and
5 at the five fixed-placement openings. At those five openings at least three dimensions remain
even when all five points coincide with the position. The weights must vanish on the cube words (`hℓ'`), which
holds for the weights `DataLayout.extend` of a placement of the family of `LayoutS.lean` (S, and the
fixed placement on the occupied prefix). The earlier seeded witness masking
puts weight on the pad words, and nothing here covers it. `LeafView.lean` ties the coins and the
view to the prover in rounds of the endpoints, for fixed challenges.
-/

namespace PQZcash.Hinoki.ZK.LeafRank

open PQZcash.Oracle PQZcash.Fields LinearMap Module Submodule Level Disclosures LayoutS Novel
  NovelCoins GoodProb Fibre
open scoped ENNReal

attribute [local instance] zmodModule128

/-- **The room for a closed column of level 0.** Level 0 has 16 lanes; the cube blocks are the
first blocks of the final index; a lane has room on the cube for the opened positions, the
binding points, the DEEP points of the first round and one position more; and the cube
coefficients of a lane have field elements of the basis. -/
structure LeafRoom (G : Geometry) (S : Placement G) : Prop where
  /-- Level 0 has 16 lanes. -/
  lanes₀ : G.lanes₀ = 4
  /-- The cube blocks are the first blocks of the final index. -/
  cube_first : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)
  /-- The cube of a lane holds the opened positions, the binding points, the DEEP points of the
  first round and one more. -/
  room : ∀ k₀ : Fin G.lanes₀, (k₀ : ℕ) = 0 →
    G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The cube of a lane holds two coefficients, for two positions. -/
  pair : 2 ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The cube coefficients of a lane have field elements of the basis. -/
  size : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ 128

namespace LeafRoom

variable {G : Geometry} {S : Placement G}

/-- **The rank of a closed column of level 0 modulo the view is at least `8 - coinHits`**, for all
coins `raw`, every `x` that is not an opened position (`hx`), every weight `ℓ'` that vanishes
on the cube, and every linear map `A` of the words that vanishes where the view and the message
of level 1 both do. -/
theorem leaf_rank_capstone (R : LeafRoom G S) (raw : Raw F128 G) (ℓ' : Dual F128 (Words F128 G))
    (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0) (x : F128)
    (hx : ∀ a, raw.pos₀ a ≠ x) {O : Type*} [AddCommGroup O] [Module F128 O]
    (A : Words F128 G →ₗ[F128] O)
    (hA : ker (view (novelCoins beta128 raw) ℓ') ⊓ ker (fold₀ (novelCoins beta128 raw)) ≤ ker A) :
    8 ≤ coinHits raw k₀ x +
      finrank F128 ↥((ker (A ∘ₗ P S)).map (columnAt beta128 x ∘ₗ P S)) := by
  have h := leaf_rank_novel_capstone beta128 linearIndependent_beta128 S R.cube_first raw ℓ' hℓ'
    k₀ hk₀ (R.room k₀ hk₀) R.size x hx A hA
  have e : 2 ^ (G.lanes₀ - 1) = 8 := by rw [R.lanes₀]; rfl
  rwa [e] at h

/-- **A guess of a closed column of level 0 from the view of the compact game.** The view is the
pins `J₀` of the word and then the rows `LmapC` for the coins `raw h` and the weights `ℓ' h`
that the pins `h` choose. Let `E` be an event of the view on which `x` is not an opened
position of level 0 and at most `j` field coins fall on `x` (`hE`). For fixed data `w₀` and
uniform pads, `Pr[E ∧ the guess is right] ≤ |F128| ^ -(8 - j) · Pr[E]`. -/
theorem leaf_guess_prob_le (R : LeafRoom G S) (J₀ : Words F128 G →ₗ[F128] (Fin G.pins → F128))
    (raw : (Fin G.pins → F128) → Raw F128 G) (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin G.pins → F128) → Dual F128 (Words F128 G))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords S, ℓ' h v = 0) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (x : F128) (j : ℕ) (E : (Fin G.pins → F128) × (Fin G.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω → (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) k₀ x ≤ j)
    (w₀ : Words F128 G)
    (g : (Fin G.pins → F128) × (Fin G.laterCount → F128) → Tab G.lanes₀ F128) :
    (uniform (S.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h)) (P S) w₀ p) ∧
          columnAt beta128 x (w₀ + P S p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h)) (P S) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (S.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h)) (P S)
            w₀ p)} := by
  have h := leaf_staged_guess_prob_le beta128 linearIndependent_beta128 S R.cube_first J₀ raw hJ
    ℓ' hℓ' k₀ hk₀ (R.room k₀ hk₀) R.size x j E hE w₀ g
  have e : 2 ^ (G.lanes₀ - 1) = 8 := by rw [R.lanes₀]; rfl
  rwa [e] at h

/-- **With nothing conditioned on, a column of level 0 has a fixed value with probability at most
`|F128| ^ -16`**, for fixed data and uniform pads. This is the bound for a column of an attempt of
which nothing is shown. -/
theorem leaf_value_prob_le (R : LeafRoom G S) (x : F128) (w₀ : Words F128 G)
    (y : Tab G.lanes₀ F128) :
    (uniform (S.PadIdx → F128)).toOuterMeasure {p | columnAt beta128 x (w₀ + P S p) = y} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16 := by
  have h := LeafRank.leaf_value_prob_le beta128 S R.cube_first (le_trans one_le_two R.pair) x
    w₀ y
  have e : 2 ^ G.lanes₀ = 16 := by rw [R.lanes₀]; rfl
  rwa [e] at h

/-- **With nothing conditioned on, the columns of level 0 at two positions are equal with
probability at most `|F128| ^ -16`**, for fixed data and uniform pads. -/
theorem leaf_pair_prob_le (R : LeafRoom G S) {x x' : F128} (hxx : x ≠ x')
    (w₀ : Words F128 G) :
    (uniform (S.PadIdx → F128)).toOuterMeasure
        {p | columnAt beta128 x (w₀ + P S p) = columnAt beta128 x' (w₀ + P S p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16 := by
  have h := LeafRank.leaf_pair_prob_le beta128 linearIndependent_beta128 S R.cube_first
    R.pair R.size hxx w₀
  have e : 2 ^ G.lanes₀ = 16 := by rw [R.lanes₀]; rfl
  rwa [e] at h

end LeafRoom

/-! ## The six openings -/

/-- **The room at `2 ^ 15` words**: 46 of 64. The opened positions, the binding points, the DEEP
points of the first round and one closed position fit on the cube of a lane. -/
theorem recovery15_leafRoom : LeafRoom Geometry.recovery recoveryS where
  lanes₀ := rfl
  cube_first := recoveryS_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **The room at IronwoodJoinSplit with two inputs**: 38 of 80. The opened positions, the binding
points, the DEEP points of the first round and one closed position fit on the cube of a lane. -/
theorem joinSplit2_leafRoom : LeafRoom Geometry.joinSplit2 joinSplit2S where
  lanes₀ := rfl
  cube_first := joinSplit2S_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **The room at OrchardRecovery**: 39 of 80. The opened positions, the binding points, the DEEP
points of the first round and one closed position fit on the cube of a lane. -/
theorem orchardRecovery_leafRoom : LeafRoom Geometry.orchardRecovery orchardRecoveryS where
  lanes₀ := rfl
  cube_first := orchardRecoveryS_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **The room at SaplingRecovery**: 42 of 80. The opened positions, the binding points, the DEEP
points of the first round and one closed position fit on the cube of a lane. -/
theorem saplingRecovery_leafRoom : LeafRoom Geometry.saplingRecovery saplingRecoveryS where
  lanes₀ := rfl
  cube_first := saplingRecoveryS_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **The room at IronwoodJoinSplit with five inputs**: 39 of 80. The opened positions, the binding
points, the DEEP points of the first round and one closed position fit on the cube of a lane. -/
theorem joinSplit5_leafRoom : LeafRoom Geometry.joinSplit5 joinSplit5S where
  lanes₀ := rfl
  cube_first := joinSplit5S_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **The room at the key switch**: 60 of 80. The opened positions, the binding points, the DEEP
points of the first round and one closed position fit on the cube of a lane. -/
theorem keySwitch_leafRoom : LeafRoom Geometry.keySwitch keySwitchS where
  lanes₀ := rfl
  cube_first := keySwitchS_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **At `2 ^ 15` words, a closed column of level 0 has rank at least `8 - coinHits` modulo the
view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for `A`. -/
theorem recovery15_leaf_rank_capstone (raw : Raw F128 Geometry.recovery)
    (ℓ' : Dual F128 (Words F128 Geometry.recovery))
    (hℓ' : ∀ v ∈ cubeWords recoveryS, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P recoveryS)).map
        (columnAt beta128 x ∘ₗ P recoveryS)) :=
  recovery15_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At IronwoodJoinSplit with two inputs, a closed column of level 0 has rank at least
`8 - coinHits` modulo the view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view
itself for `A`. -/
theorem joinSplit2_leaf_rank_capstone (raw : Raw F128 Geometry.joinSplit2)
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit2))
    (hℓ' : ∀ v ∈ cubeWords joinSplit2S, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P joinSplit2S)).map
        (columnAt beta128 x ∘ₗ P joinSplit2S)) :=
  joinSplit2_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At OrchardRecovery, a closed column of level 0 has rank at least `8 - coinHits` modulo the
view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for `A`. -/
theorem orchardRecovery_leaf_rank_capstone (raw : Raw F128 Geometry.orchardRecovery)
    (ℓ' : Dual F128 (Words F128 Geometry.orchardRecovery))
    (hℓ' : ∀ v ∈ cubeWords orchardRecoveryS, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P orchardRecoveryS)).map
        (columnAt beta128 x ∘ₗ P orchardRecoveryS)) :=
  orchardRecovery_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At SaplingRecovery, a closed column of level 0 has rank at least `8 - coinHits` modulo the
view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for `A`. -/
theorem saplingRecovery_leaf_rank_capstone (raw : Raw F128 Geometry.saplingRecovery)
    (ℓ' : Dual F128 (Words F128 Geometry.saplingRecovery))
    (hℓ' : ∀ v ∈ cubeWords saplingRecoveryS, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P saplingRecoveryS)).map
        (columnAt beta128 x ∘ₗ P saplingRecoveryS)) :=
  saplingRecovery_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At IronwoodJoinSplit with five inputs, a closed column of level 0 has rank at least `8 -
coinHits` modulo the view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for
`A`. -/
theorem joinSplit5_leaf_rank_capstone (raw : Raw F128 Geometry.joinSplit5)
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit5))
    (hℓ' : ∀ v ∈ cubeWords joinSplit5S, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P joinSplit5S)).map
        (columnAt beta128 x ∘ₗ P joinSplit5S)) :=
  joinSplit5_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At the key switch, a closed column of level 0 has rank at least `8 - coinHits` modulo the
view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for `A`. -/
theorem keySwitch_leaf_rank_capstone (raw : Raw F128 Geometry.keySwitch)
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitch))
    (hℓ' : ∀ v ∈ cubeWords keySwitchS, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P keySwitchS)).map
        (columnAt beta128 x ∘ₗ P keySwitchS)) :=
  keySwitch_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At `2 ^ 15` words, a guess of a closed column of level 0 from the view of the compact game is
right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E` of the view on which
`x` is closed and at most `j` field coins fall on `x`. It is `LeafRoom.leaf_guess_prob_le` at this
opening. -/
theorem recovery15_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.recovery →ₗ[F128] (Fin Geometry.recovery.pins → F128))
    (raw : (Fin Geometry.recovery.pins → F128) → Raw F128 Geometry.recovery)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.recovery.pins → F128) →
      Dual F128 (Words F128 Geometry.recovery))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords recoveryS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.recovery.pins → F128) ×
      (Fin Geometry.recovery.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.recovery)
    (g : (Fin Geometry.recovery.pins → F128) ×
      (Fin Geometry.recovery.laterCount → F128) → Tab Geometry.recovery.lanes₀ F128) :
    (uniform (recoveryS.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P recoveryS) w₀ p) ∧
          columnAt beta128 x (w₀ + P recoveryS p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P recoveryS) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (recoveryS.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P recoveryS) w₀ p)} :=
  recovery15_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At IronwoodJoinSplit with two inputs, a guess of a closed column of level 0 from the view of
the compact game is right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E`
of the view on which `x` is closed and at most `j` field coins fall on `x`. It is
`LeafRoom.leaf_guess_prob_le` at this opening. -/
theorem joinSplit2_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.joinSplit2 →ₗ[F128] (Fin Geometry.joinSplit2.pins → F128))
    (raw : (Fin Geometry.joinSplit2.pins → F128) → Raw F128 Geometry.joinSplit2)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.joinSplit2.pins → F128) →
      Dual F128 (Words F128 Geometry.joinSplit2))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords joinSplit2S, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.joinSplit2.pins → F128) ×
      (Fin Geometry.joinSplit2.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.joinSplit2)
    (g : (Fin Geometry.joinSplit2.pins → F128) ×
      (Fin Geometry.joinSplit2.laterCount → F128) → Tab Geometry.joinSplit2.lanes₀ F128) :
    (uniform (joinSplit2S.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P joinSplit2S) w₀ p) ∧
          columnAt beta128 x (w₀ + P joinSplit2S p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P joinSplit2S) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (joinSplit2S.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P joinSplit2S) w₀ p)} :=
  joinSplit2_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At OrchardRecovery, a guess of a closed column of level 0 from the view of the compact game is
right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E` of the view on which
`x` is closed and at most `j` field coins fall on `x`. It is `LeafRoom.leaf_guess_prob_le` at this
opening. -/
theorem orchardRecovery_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.orchardRecovery →ₗ[F128] (Fin Geometry.orchardRecovery.pins → F128))
    (raw : (Fin Geometry.orchardRecovery.pins → F128) → Raw F128 Geometry.orchardRecovery)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.orchardRecovery.pins → F128) →
      Dual F128 (Words F128 Geometry.orchardRecovery))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords orchardRecoveryS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.orchardRecovery.pins → F128) ×
      (Fin Geometry.orchardRecovery.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.orchardRecovery)
    (g : (Fin Geometry.orchardRecovery.pins → F128) ×
      (Fin Geometry.orchardRecovery.laterCount → F128) → Tab Geometry.orchardRecovery.lanes₀ F128) :
    (uniform (orchardRecoveryS.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P orchardRecoveryS) w₀ p) ∧
          columnAt beta128 x (w₀ + P orchardRecoveryS p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P orchardRecoveryS) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (orchardRecoveryS.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P orchardRecoveryS) w₀ p)} :=
  orchardRecovery_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At SaplingRecovery, a guess of a closed column of level 0 from the view of the compact game is
right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E` of the view on which
`x` is closed and at most `j` field coins fall on `x`. It is `LeafRoom.leaf_guess_prob_le` at this
opening. -/
theorem saplingRecovery_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.saplingRecovery →ₗ[F128] (Fin Geometry.saplingRecovery.pins → F128))
    (raw : (Fin Geometry.saplingRecovery.pins → F128) → Raw F128 Geometry.saplingRecovery)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.saplingRecovery.pins → F128) →
      Dual F128 (Words F128 Geometry.saplingRecovery))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords saplingRecoveryS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.saplingRecovery.pins → F128) ×
      (Fin Geometry.saplingRecovery.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.saplingRecovery)
    (g : (Fin Geometry.saplingRecovery.pins → F128) ×
      (Fin Geometry.saplingRecovery.laterCount → F128) → Tab Geometry.saplingRecovery.lanes₀ F128) :
    (uniform (saplingRecoveryS.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P saplingRecoveryS) w₀ p) ∧
          columnAt beta128 x (w₀ + P saplingRecoveryS p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P saplingRecoveryS) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (saplingRecoveryS.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P saplingRecoveryS) w₀ p)} :=
  saplingRecovery_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At IronwoodJoinSplit with five inputs, a guess of a closed column of level 0 from the view of
the compact game is right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E`
of the view on which `x` is closed and at most `j` field coins fall on `x`. It is
`LeafRoom.leaf_guess_prob_le` at this opening. -/
theorem joinSplit5_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.joinSplit5 →ₗ[F128] (Fin Geometry.joinSplit5.pins → F128))
    (raw : (Fin Geometry.joinSplit5.pins → F128) → Raw F128 Geometry.joinSplit5)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.joinSplit5.pins → F128) →
      Dual F128 (Words F128 Geometry.joinSplit5))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords joinSplit5S, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.joinSplit5.pins → F128) ×
      (Fin Geometry.joinSplit5.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.joinSplit5)
    (g : (Fin Geometry.joinSplit5.pins → F128) ×
      (Fin Geometry.joinSplit5.laterCount → F128) → Tab Geometry.joinSplit5.lanes₀ F128) :
    (uniform (joinSplit5S.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P joinSplit5S) w₀ p) ∧
          columnAt beta128 x (w₀ + P joinSplit5S p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P joinSplit5S) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (joinSplit5S.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P joinSplit5S) w₀ p)} :=
  joinSplit5_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At the key switch, a guess of a closed column of level 0 from the view of the compact game is
right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E` of the view on which
`x` is closed and at most `j` field coins fall on `x`. It is `LeafRoom.leaf_guess_prob_le` at this
opening. -/
theorem keySwitch_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.keySwitch →ₗ[F128] (Fin Geometry.keySwitch.pins → F128))
    (raw : (Fin Geometry.keySwitch.pins → F128) → Raw F128 Geometry.keySwitch)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.keySwitch.pins → F128) →
      Dual F128 (Words F128 Geometry.keySwitch))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords keySwitchS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.keySwitch.pins → F128) ×
      (Fin Geometry.keySwitch.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.keySwitch)
    (g : (Fin Geometry.keySwitch.pins → F128) ×
      (Fin Geometry.keySwitch.laterCount → F128) → Tab Geometry.keySwitch.lanes₀ F128) :
    (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P keySwitchS) w₀ p) ∧
          columnAt beta128 x (w₀ + P keySwitchS p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P keySwitchS) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P keySwitchS) w₀ p)} :=
  keySwitch_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

end PQZcash.Hinoki.ZK.LeafRank

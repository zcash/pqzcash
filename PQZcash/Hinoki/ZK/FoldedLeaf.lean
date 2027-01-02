module

public import PQZcash.Hinoki.ZK.FoldedHiding
public import PQZcash.Hinoki.ZK.LeafRankMembers

@[expose] public section

/-!
# A closed column of the first tree, given the whole folded message

`LeafRankNovel.lean` bounds the rank of a closed column of level 0 on the pads modulo the view,
and the probability that a guess of the column from the view is right. Its rank statement
`leaf_rank_novel_capstone` holds modulo **any** linear map of the word that vanishes where the
view and the message of level 1 both do. The proof changes the cube words of one lane inside
the kernel of the folds, so it never needed the folded message to be hidden.

This file states the consequence: the bounds hold when the view holds, beside the pins and the
later disclosures, **every coordinate of the folded message**, and so every leaf input of a
second tree that is hashed without salts. In this linear-algebra model, a view that holds every
leaf input of an unsalted second tree costs the closed leaves of the first tree nothing, at any
key with the room `LeafRoom`, block pads or not. It is a statement about rank and about one
guess at fixed coins. It is not a statement about the hashed protocol, and it does not say that
the salts of the second tree can be removed.

## Results

* `leaf_folded_rank_capstone`: the rank of a closed column of level 0 on the pads modulo
  `LanePads.foldedView` is at least `2 ^ (lanes₀ - 1) - coinHits`.
* `leaf_folded_fibre_prob_le`, `leaf_folded_guess_prob_le`: for fixed coins, fixed data and
  uniform pads, a guess of the column from the pins, the later disclosures and the folded
  message is right with probability at most `|B|` to the power minus that rank. The first is
  a named result with no use in the library, stated beside `leaf_fibre_prob_le`.
* `leaf_folded_staged_guess_prob_le`: the same for the view of `CompactS.foldedLayout`: the
  pins, then the rows `LmapC` and the folded message for coins and weights that the pins
  choose.
* `LeafRoom.leaf_folded_guess_prob_le`, `LeafRoom.leaf_bare_guess_prob_le`: with 16 lanes at
  level 0 the bound is `|F128| ^ -(8 - j)`; the second is for a guess from the pins, the later
  rows and the columns of the second tree at all positions.
* `keySwitch_leaf_folded_rank_capstone`, `keySwitch_leaf_folded_guess_prob_le`,
  `keySwitch_leaf_bare_guess_prob_le`: at the key switch.

## What is not shown

The scope is that of `LeafRankNovel.lean`: linear algebra about the designed prover of a
placement, for fixed data and uniform pads, with coins that may depend on the pins only. No
statement here is about a game or a hash. These bounds are for one closed column of the
**first** tree. The leaves of the second tree are in the view here; that they disclose nothing
is `FoldedHiding.lean`, and that holds only without block-pad blocks. The random-oracle games
of the library salt the leaves of both trees, and so does the Rust at common `a71b2fe4`.
-/

namespace PQZcash.Hinoki.ZK.LeafRank

open PQZcash.Oracle PQZcash.Fields LinearMap Module Submodule Fold Peel Level Disclosures LayoutS
  Novel NovelRows NovelCoins GoodProb Fibre CompactS
open scoped ENNReal

section Generic

variable {B : Type*} [Field B] {G : Geometry}

/-- The view with the folded message vanishes exactly where the view and the message of level 1
both do. This is the premise `hA` of `leaf_rank_novel_capstone` for `LanePads.foldedView`. -/
theorem ker_inf_ker_le_ker_foldedView (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    ker (view κ ℓ') ⊓ ker (fold₀ κ) ≤ ker (LanePads.foldedView κ ℓ') :=
  fun _ hw => LinearMap.mem_ker.mpr
    (Prod.ext (LinearMap.mem_ker.mp hw.1) (LinearMap.mem_ker.mp hw.2))

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **The rank of a closed column of level 0 modulo the view with the folded message.** Under
the hypotheses of `leaf_rank_novel_capstone`, for all coins `raw` and every `x` that is not an
opened position of level 0, the column at `x` has rank at least
`2 ^ (lanes₀ - 1) - coinHits raw k₀ x` on the pads that the pins, the later disclosures and the
whole folded message do not see. It is `leaf_rank_novel_capstone` at `LanePads.foldedView`. No
public check is used, and the placement may have block-pad blocks. -/
theorem leaf_folded_rank_capstone (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (raw : Raw B G)
    (ℓ' : Dual B (Words B G)) (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (hx : ∀ a, raw.pos₀ a ≠ x) :
    2 ^ (G.lanes₀ - 1) ≤ coinHits raw k₀ x +
      finrank B ↥((ker (LanePads.foldedView (novelCoins β raw) ℓ' ∘ₗ P S)).map
        (columnAt β x ∘ₗ P S)) :=
  leaf_rank_novel_capstone β hβ S hS raw ℓ' hℓ' k₀ hk₀ hroom hn x hx _
    (ker_inf_ker_le_ker_foldedView _ _)

variable [Fintype B]

/-- **A closed column of level 0 has a fixed value, given the view and the folded message, with
probability at most `|B| ^ -(2 ^ (lanes₀ - 1) - coinHits)`.** The data `w₀` are fixed and the
pads `p` uniform. Under the hypotheses of `leaf_rank_novel_capstone`, for every column `y` and
every value `v` of the pins, the later disclosures and the folded message,
`Pr[column at x = y ∧ folded view = v] ≤ |B| ^ -(…) · Pr[folded view = v]`. -/
theorem leaf_folded_fibre_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (raw : Raw B G)
    (ℓ' : Dual B (Words B G)) (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (hx : ∀ a, raw.pos₀ a ≠ x)
    (w₀ : Words B G) (y : Tab G.lanes₀ B)
    (v : ((Fin G.pins → B) × (Fin G.laterCount → B)) × Mid B G) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | columnAt β x (w₀ + P S p) = y ∧
          LanePads.foldedView (novelCoins β raw) ℓ' (w₀ + P S p) = v} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - coinHits raw k₀ x) *
        (uniform (S.PadIdx → B)).toOuterMeasure
          {p | LanePads.foldedView (novelCoins β raw) ℓ' (w₀ + P S p) = v} :=
  affine_fibre_prob_le _ _ _ _ (Nat.sub_le_iff_le_add'.mpr
    (leaf_folded_rank_capstone β hβ S hS raw ℓ' hℓ' k₀ hk₀ hroom hn x hx)) w₀ y v

/-- **A guess of a closed column of level 0 from the view and the folded message is right with
probability at most `|B| ^ -(2 ^ (lanes₀ - 1) - coinHits)`**, for fixed coins, fixed data `w₀`
and uniform pads. The guess `g` is any function of the pins, the later disclosures and the
whole folded message, so of every leaf of an unsalted second tree. -/
theorem leaf_folded_guess_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (raw : Raw B G)
    (ℓ' : Dual B (Words B G)) (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (hx : ∀ a, raw.pos₀ a ≠ x)
    (w₀ : Words B G)
    (g : ((Fin G.pins → B) × (Fin G.laterCount → B)) × Mid B G → Tab G.lanes₀ B) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | columnAt β x (w₀ + P S p) =
          g (LanePads.foldedView (novelCoins β raw) ℓ' (w₀ + P S p))} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - coinHits raw k₀ x) :=
  affine_guess_prob_le _ _ _ _ (Nat.sub_le_iff_le_add'.mpr
    (leaf_folded_rank_capstone β hβ S hS raw ℓ' hℓ' k₀ hk₀ hroom hn x hx)) w₀ g

/-- **The same for the view of the compact game with the folded message, relative to an event
of the view.** The view is the pins `J₀` of the word and then the rows `LmapC` **and the folded
message** for the coins `raw h` and the weights `ℓ' h` that the pins `h` choose: the later
disclosures of `CompactS.foldedLayout`. Let `E` be an event of the view on which `x` is not an
opened position of level 0 and at most `j` field coins fall on `x` (`hE`). Then a guess `g` of
the column at `x` from the view satisfies
`Pr[E ∧ the guess is right] ≤ |B| ^ -(2 ^ (lanes₀ - 1) - j) · Pr[E]`. The bound is that of
`leaf_staged_guess_prob_le`: the folded message in the view costs nothing. -/
theorem leaf_folded_staged_guess_prob_le [DecidableEq B] (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (J₀ : Words B G →ₗ[B] (Fin G.pins → B)) (raw : (Fin G.pins → B) → Raw B G)
    (hJ : ∀ h, J (novelCoins β (raw h)) = J₀)
    (ℓ' : (Fin G.pins → B) → Dual B (Words B G)) (hℓ' : ∀ h, ∀ v ∈ cubeWords S, ℓ' h v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (j : ℕ)
    (E : (Fin G.pins → B) × ((Fin G.laterCount → B) × Mid B G) → Prop)
    (hE : ∀ ω, E ω → (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) k₀ x ≤ j)
    (w₀ : Words B G)
    (g : (Fin G.pins → B) × ((Fin G.laterCount → B) × Mid B G) → Tab G.lanes₀ B) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => (LmapC (novelCoins β (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins β (raw h)))) (P S) w₀ p) ∧
          columnAt β x (w₀ + P S p) =
            g (stagedView J₀ (fun h => (LmapC (novelCoins β (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins β (raw h)))) (P S) w₀ p)} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - j) *
        (uniform (S.PadIdx → B)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => (LmapC (novelCoins β (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins β (raw h)))) (P S) w₀ p)} := by
  refine staged_guess_prob_le _ _ _ _ E _ (fun ω hω => ?_) w₀ g
  obtain ⟨hx, hj⟩ := hE ω hω
  have hA : ker (view (novelCoins β (raw ω.1)) (ℓ' ω.1)) ⊓ ker (fold₀ (novelCoins β (raw ω.1))) ≤
      ker (J₀.prod ((LmapC (novelCoins β (raw ω.1)) (ℓ' ω.1)).prod
        (fold₀ (novelCoins β (raw ω.1))))) := by
    intro w hw
    have h2 := Prod.ext_iff.mp (LinearMap.mem_ker.mp hw.1)
    refine LinearMap.mem_ker.mpr (Prod.ext ?_
      (Prod.ext (LmapC_eq_zero_of_Lmap _ _ h2.2) (LinearMap.mem_ker.mp hw.2)))
    rw [← hJ ω.1]
    exact h2.1
  have h := leaf_rank_novel_capstone β hβ S hS (raw ω.1) (ℓ' ω.1) (hℓ' ω.1) k₀ hk₀ hroom hn x
    hx _ hA
  omega

end Generic

attribute [local instance] zmodModule128

namespace LeafRoom

variable {G : Geometry} {S : Placement G}

/-- **A guess of a closed column of level 0 from the view of the compact game with the folded
message.** The view is the pins `J₀` of the word and then the rows `LmapC` and the whole folded
message for the coins `raw h` and the weights `ℓ' h` that the pins `h` choose. Let `E` be an
event of the view on which `x` is not an opened position of level 0 and at most `j` field
coins fall on `x` (`hE`). For fixed data `w₀` and uniform pads,
`Pr[E ∧ the guess is right] ≤ |F128| ^ -(8 - j) · Pr[E]`, the bound of
`LeafRoom.leaf_guess_prob_le` without the folded message. -/
theorem leaf_folded_guess_prob_le (R : LeafRoom G S)
    (J₀ : Words F128 G →ₗ[F128] (Fin G.pins → F128))
    (raw : (Fin G.pins → F128) → Raw F128 G) (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin G.pins → F128) → Dual F128 (Words F128 G))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords S, ℓ' h v = 0) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (x : F128) (j : ℕ)
    (E : (Fin G.pins → F128) × ((Fin G.laterCount → F128) × Mid F128 G) → Prop)
    (hE : ∀ ω, E ω → (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) k₀ x ≤ j)
    (w₀ : Words F128 G)
    (g : (Fin G.pins → F128) × ((Fin G.laterCount → F128) × Mid F128 G) →
      Tab G.lanes₀ F128) :
    (uniform (S.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins beta128 (raw h)))) (P S) w₀ p) ∧
          columnAt beta128 x (w₀ + P S p) =
            g (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins beta128 (raw h)))) (P S) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (S.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins beta128 (raw h)))) (P S) w₀ p)} := by
  have h := leaf_folded_staged_guess_prob_le beta128 linearIndependent_beta128 S R.cube_first J₀
    raw hJ ℓ' hℓ' k₀ hk₀ (R.room k₀ hk₀) R.size x j E hE w₀ g
  have e : 2 ^ (G.lanes₀ - 1) = 8 := by rw [R.lanes₀]; rfl
  rwa [e] at h

/-- **A guess of a closed column of the first tree from the sent values and every leaf input of
an unsalted second tree.** `K` is any column code. The observer sees the pins `J₀` of the word,
the rows `LmapC`, and the columns `K.column₁` of the second tree at **all** positions
(`CompactS.bareOut` of the later rows and the folded message), for the coins `raw h` and the
weights `ℓ' h` that the pins `h` choose. Let `E` be an event of what it sees on which `x` is not
an opened position of level 0 and at most `j` field coins fall on `x` (`hE`). For fixed data
`w₀` and uniform pads, `Pr[E ∧ the guess is right] ≤ |F128| ^ -(8 - j) · Pr[E]`.

It is `leaf_folded_guess_prob_le` for a guess that reads the folded message through the
columns. No salt of the second tree occurs, and the placement may have block-pad blocks. It is
one closed column, fixed data and uniform pads: not a game and not a hash. -/
theorem leaf_bare_guess_prob_le (R : LeafRoom G S) {Hd OC : Type*} {m₁ m₂ : ℕ}
    (K : ColumnCode F128 G Hd OC m₁ m₂) (J₀ : Words F128 G →ₗ[F128] (Fin G.pins → F128))
    (raw : (Fin G.pins → F128) → Raw F128 G) (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin G.pins → F128) → Dual F128 (Words F128 G))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords S, ℓ' h v = 0) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (x : F128) (j : ℕ)
    (E : (Fin G.pins → F128) × ((Fin G.laterCount → F128) × (Fin m₂ → List F128)) → Prop)
    (hE : ∀ ω, E ω → (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) k₀ x ≤ j)
    (w₀ : Words F128 G)
    (g : (Fin G.pins → F128) × ((Fin G.laterCount → F128) × (Fin m₂ → List F128)) →
      Tab G.lanes₀ F128) :
    (uniform (S.PadIdx → F128)).toOuterMeasure
        {p | E (Prod.map id (bareOut K)
              (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
                (fold₀ (novelCoins beta128 (raw h)))) (P S) w₀ p)) ∧
          columnAt beta128 x (w₀ + P S p) =
            g (Prod.map id (bareOut K)
              (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
                (fold₀ (novelCoins beta128 (raw h)))) (P S) w₀ p))} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (S.PadIdx → F128)).toOuterMeasure
          {p | E (Prod.map id (bareOut K)
              (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
                (fold₀ (novelCoins beta128 (raw h)))) (P S) w₀ p))} :=
  R.leaf_folded_guess_prob_le J₀ raw hJ ℓ' hℓ' k₀ hk₀ x j
    (fun ω => E (Prod.map id (bareOut K) ω)) (fun _ hω => hE _ hω) w₀
    (fun ω => g (Prod.map id (bareOut K) ω))

end LeafRoom

/-! ## The key switch -/

/-- **At the key switch, a closed column of level 0 has rank at least `8 - coinHits` modulo the
view with the whole folded message.** For all coins, every weight that vanishes on the cube and
every `x` that is not an opened position of level 0: on the pads that the pins, the later
disclosures and all `8 * 53` cells of the folded message do not see, the column at `x` has rank
at least `8 - coinHits`. `LeafRoom.leaf_rank_capstone` at `keySwitch_leafRoom` (60 of 80), with
`LanePads.foldedView` for `A`. -/
theorem keySwitch_leaf_folded_rank_capstone (raw : Raw F128 Geometry.keySwitch)
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitch))
    (hℓ' : ∀ v ∈ cubeWords keySwitchS, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (LanePads.foldedView (novelCoins beta128 raw) ℓ' ∘ₗ
        P keySwitchS)).map (columnAt beta128 x ∘ₗ P keySwitchS)) :=
  keySwitch_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _
    (ker_inf_ker_le_ker_foldedView _ _)

/-- **At the key switch, a guess of a closed column of level 0 from the view of the compact game
with the whole folded message is right with probability at most `|F128| ^ -(8 - j)`**, relative
to an event `E` of the view on which `x` is closed and at most `j` field coins fall on `x`. It
is `LeafRoom.leaf_folded_guess_prob_le` at this opening, and the bound is that of
`keySwitch_leaf_guess_prob_le`. -/
theorem keySwitch_leaf_folded_guess_prob_le
    (J₀ : Words F128 Geometry.keySwitch →ₗ[F128] (Fin Geometry.keySwitch.pins → F128))
    (raw : (Fin Geometry.keySwitch.pins → F128) → Raw F128 Geometry.keySwitch)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.keySwitch.pins → F128) →
      Dual F128 (Words F128 Geometry.keySwitch))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords keySwitchS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.keySwitch.pins → F128) ×
      ((Fin Geometry.keySwitch.laterCount → F128) × Mid F128 Geometry.keySwitch) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.keySwitch)
    (g : (Fin Geometry.keySwitch.pins → F128) ×
      ((Fin Geometry.keySwitch.laterCount → F128) × Mid F128 Geometry.keySwitch) →
        Tab Geometry.keySwitch.lanes₀ F128) :
    (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins beta128 (raw h)))) (P keySwitchS) w₀ p) ∧
          columnAt beta128 x (w₀ + P keySwitchS p) =
            g (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins beta128 (raw h)))) (P keySwitchS) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
              (fold₀ (novelCoins beta128 (raw h)))) (P keySwitchS) w₀ p)} :=
  keySwitch_leafRoom.leaf_folded_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

/-- **At the key switch, a guess of a closed column of the first tree from the sent values and
every leaf input of an unsalted second tree is right with probability at most
`|F128| ^ -(8 - j)`**, relative to an event `E` of what the observer sees on which `x` is closed
and at most `j` field coins fall on `x`. The observer sees the pins, the rows `LmapC` and the
columns `K.column₁` of the second tree at all positions. It is
`LeafRoom.leaf_bare_guess_prob_le` at this opening. One closed column, fixed data, uniform
pads: not a game and not a hash. -/
theorem keySwitch_leaf_bare_guess_prob_le {Hd OC : Type*} {m₁ m₂ : ℕ}
    (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂)
    (J₀ : Words F128 Geometry.keySwitch →ₗ[F128] (Fin Geometry.keySwitch.pins → F128))
    (raw : (Fin Geometry.keySwitch.pins → F128) → Raw F128 Geometry.keySwitch)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.keySwitch.pins → F128) →
      Dual F128 (Words F128 Geometry.keySwitch))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords keySwitchS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.keySwitch.pins → F128) ×
      ((Fin Geometry.keySwitch.laterCount → F128) × (Fin m₂ → List F128)) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.keySwitch)
    (g : (Fin Geometry.keySwitch.pins → F128) ×
      ((Fin Geometry.keySwitch.laterCount → F128) × (Fin m₂ → List F128)) →
        Tab Geometry.keySwitch.lanes₀ F128) :
    (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
        {p | E (Prod.map id (bareOut K)
              (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
                (fold₀ (novelCoins beta128 (raw h)))) (P keySwitchS) w₀ p)) ∧
          columnAt beta128 x (w₀ + P keySwitchS p) =
            g (Prod.map id (bareOut K)
              (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
                (fold₀ (novelCoins beta128 (raw h)))) (P keySwitchS) w₀ p))} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
          {p | E (Prod.map id (bareOut K)
              (stagedView J₀ (fun h => (LmapC (novelCoins beta128 (raw h)) (ℓ' h)).prod
                (fold₀ (novelCoins beta128 (raw h)))) (P keySwitchS) w₀ p))} :=
  keySwitch_leafRoom.leaf_bare_guess_prob_le K J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

end PQZcash.Hinoki.ZK.LeafRank

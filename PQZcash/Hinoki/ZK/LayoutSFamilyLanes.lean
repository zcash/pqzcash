module

public import PQZcash.Hinoki.ZK.LayoutSFamily

@[expose] public section

/-!
# The placement S as a function of its block counts, for any number of lanes at level 1

`LayoutSFamily.lean` builds the placement S from three numbers, the cube blocks `C`, the home
blocks `H` and the first block-pad block `m₁`, for the geometries with 16 lanes at level 0 and
8 at level 1. This file builds the same placement for every geometry with 16 lanes at level 0
and any number `2 ^ lanes₁` of lanes at level 1. With 16 lanes at level 1 it is the layout of
the keys whose second fold has four variables (`KeyOpeningWide.lean`).

Write `W = 2 ^ lanes₁`. A block has `16 W` words, and the word with flat index
`n = j + 16 j' + 16 W B` is at lane `j` of level 0, lane `j'` of level 1 and block `B`.

| Blocks | A word holds |
| --- | --- |
| `B < C` | a fresh pad |
| `C ≤ B < C + H`, `j = 15` | a fresh pad `r` |
| `C ≤ B < C + H`, `j < 15` | the copied pad with home slot here, if any |
| `C + H ≤ B < m₁` | data and the copied pad of its lane `j'` and block |
| `m₁ ≤ B` | data and the copied pad of its block |

The copied pad number `σ` has its home slot at lane `σ mod 15`, lane `(σ / 15) mod W` and home
block `σ / (15 W)`: flat index `σ mod 15 + 16 (σ / 15)` in the home blocks. A home block has
`15 W` home slots, a lane-pad block has `W` copied pads, and a block-pad block has one.

## What depends on the number of lanes

The shape of a home group, 15 home slots and one fresh pad, is that of the 16 lanes of level 0
and does not move. The numbers that read `W` are the words of a block (`16 W`), the copied pads
of a lane-pad block (`W`), the home slots of a home block (`15 W`), and through them the
condition `slots` and the number of pads, `15 W C + (W - 1) m₁ + finalWords`.

## What is proved

* `FamilyL.placement`, `FamilyL.data`: the placement, and the data layout of every tail of the
  words from the region on. `KeyOpeningWide.lean` makes a `KeyOpening` of them.
* `FamilyL.cube_first`, `FamilyL.lowFinal_of_low`: the two facts of the placement that the room
  conditions read.
* `FamilyL.card_padIdx`, `FamilyL.card_padIdx_eq`, `FamilyL.card_padIdx_le_region`: the number
  of pads, and that they fit in the region of `16 W (C + H)` words before the data.
* `FamilyL.blockBlocks_eq_zero_iff`: there is no block-pad block exactly when `m₁` is the number
  of final words.
* `Family.toFamilyL`, `Family.toFamilyL_placement`: a member of the family of
  `LayoutSFamily.lean` gives a member here with the same numbers, and the two placements are
  equal. So at 8 lanes this file defines the placement of `LayoutSFamily.lean` again, and a
  statement about `A.toFamilyL.placement` is one about `A.placement`.

This file is definitions and counting. It says nothing about hiding. That the layout of a key in
the Rust is a member with given numbers is a reading of `pcs/beep/fixed_mask.rs`, not a theorem.

`LayoutSFamily.lean` is not rebuilt on this file. Its definitions are trusted ones with the
numerals `8` and `120` in their statements (`Family.lane₁ : Lane₁ G ≃ Fin 8`, `Family.slots`,
`Family.words`), and the theorems at the keys with 8 lanes unfold them. `Family.toFamilyL_placement`
is the proved link between the two.
-/

namespace PQZcash.Hinoki.ZK.LayoutS

open Module Disclosures

/-- A number is determined by its remainder modulo `a`, the remainder of its quotient modulo `W`
and its quotient by `a W`: Mathlib's `Nat.ext_div_mod`, twice. Used for the home slot of a copied
pad (`a = 15`) and for the position of a word (`a = 16`). -/
theorem eq_of_mod_div_mod {a W x y : ℕ} (h1 : x % a = y % a) (h2 : x / a % W = y / a % W)
    (h3 : x / (a * W) = y / (a * W)) : x = y :=
  Nat.ext_div_mod
    (Nat.ext_div_mod (by rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]) h2) h1

/-- A member of the family of placements S on a geometry with 16 lanes at level 0 and
`2 ^ lanes₁` lanes at level 1: the numbers of cube and home blocks, the first block-pad block,
and the conditions under which they give a placement. `slots` says that the copied pads,
`2 ^ lanes₁` for each lane-pad block and one for each block-pad block, are at most the
`15 * 2 ^ lanes₁` home slots of each home block. -/
structure FamilyL (G : Geometry) where
  lanes₀ : G.lanes₀ = 4
  /-- The number of cube blocks, the note's `C`. -/
  cube : ℕ
  /-- The number of home blocks, the note's `H`. -/
  home : ℕ
  /-- The first block-pad block, the note's `m₁`. -/
  laneEnd : ℕ
  cube_home_le : cube + home ≤ laneEnd
  laneEnd_le : laneEnd ≤ G.finalWords
  slots : 2 ^ G.lanes₁ * (laneEnd - (cube + home)) + (G.finalWords - laneEnd) ≤
    15 * (2 ^ G.lanes₁ * home)

namespace FamilyL

variable {G : Geometry} (A : FamilyL G)

/-- The lanes of level 0, numbered by their bits, lowest first. -/
def lane₀ : Lane₀ G ≃ Fin 16 :=
  ((finCongr A.lanes₀).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

/-- The lanes of level 1, numbered by their bits, lowest first. The member is not read: it is an
argument so that the name is the one of `Family.lane₁`. -/
def lane₁ (_ : FamilyL G) : Lane₁ G ≃ Fin (2 ^ G.lanes₁) := finFunctionFinEquiv

/-- The top lane of level 0, all bits set, is lane `15`. `homeSlot_ne` uses it: a home slot sits at
lane `σ mod 15 < 15`, never at the top lane, which holds fresh pads. -/
theorem lane₀_top : A.lane₀ (top G) = 15 := by
  have h : ((finCongr A.lanes₀).arrowCongr (Equiv.refl (Fin 2))) (top G) = fun _ => 1 := rfl
  change finFunctionFinEquiv (((finCongr A.lanes₀).arrowCongr (Equiv.refl (Fin 2))) (top G)) = 15
  rw [h]
  decide

/-- The blocks of the placement: `C` cube blocks, then `H` home blocks, then the lane-pad
blocks up to `m₁`, then the block-pad blocks. -/
def blk : Fin A.cube ⊕ Fin A.home ⊕ Fin (A.laneEnd - (A.cube + A.home)) ⊕
    Fin (G.finalWords - A.laneEnd) ≃ Fin G.finalWords :=
  ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv).trans
    (finCongr (by have := A.cube_home_le; have := A.laneEnd_le; omega))

/-- Home block `i` is block `C + i`. Used by `cube_first`. -/
theorem blk_home (i : Fin A.home) : (A.blk (.inr (.inl i)) : ℕ) = A.cube + i := rfl

/-- Lane-pad block `i` is block `C + H + i`. Used by `cube_first` and `pad_lane`. -/
theorem blk_lane (i : Fin (A.laneEnd - (A.cube + A.home))) :
    (A.blk (.inr (.inr (.inl i))) : ℕ) = A.cube + A.home + i := by
  change A.cube + (A.home + (i : ℕ)) = A.cube + A.home + i
  omega

/-- Block-pad block `i` is block `m₁ + i`. Used by `cube_first`, `lowFinal_of_low` and
`pad_block`. -/
theorem blk_block (i : Fin (G.finalWords - A.laneEnd)) :
    (A.blk (.inr (.inr (.inr i))) : ℕ) = A.laneEnd + i := by
  have := A.cube_home_le
  change A.cube + (A.home + (A.laneEnd - (A.cube + A.home) + (i : ℕ))) = A.laneEnd + i
  omega

/-- The number `σ` of a copied pad: `j' + W (B - C - H)` for the pad of lane `j'` of lane-pad
block `B`, and `W (m₁ - C - H) + (B - m₁)` for the pad of block-pad block `B`. -/
def padNum : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd) → ℕ
  | .inl n => A.lane₁ n.1 + 2 ^ G.lanes₁ * n.2
  | .inr i => 2 ^ G.lanes₁ * (A.laneEnd - (A.cube + A.home)) + i

/-- A lane-pad number is below the first block-pad number. -/
theorem padNum_lane_lt (j' : Lane₁ G) (i : Fin (A.laneEnd - (A.cube + A.home))) :
    (A.lane₁ j' : ℕ) + 2 ^ G.lanes₁ * i <
      2 ^ G.lanes₁ * (A.laneEnd - (A.cube + A.home)) := by
  have h1 := (A.lane₁ j').isLt
  have h2 : 2 ^ G.lanes₁ * ((i : ℕ) + 1) ≤ 2 ^ G.lanes₁ * (A.laneEnd - (A.cube + A.home)) :=
    Nat.mul_le_mul_left _ i.isLt
  rw [Nat.mul_succ] at h2
  omega

/-- Every copied pad number is below `15 W H`, the number of home slots. This is where the
condition `slots` enters, and it makes the home block of `homeSlot` a home block. -/
theorem padNum_lt
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    A.padNum σ < 15 * 2 ^ G.lanes₁ * A.home := by
  have hs := A.slots
  rw [Nat.mul_assoc]
  rcases σ with ⟨j', i⟩ | i
  · have h := A.padNum_lane_lt j' i
    simp only [padNum]
    omega
  · have h2 := i.isLt
    simp only [padNum]
    omega

/-- Distinct copied pads get distinct numbers: lane-pad numbers `j' + W i` are below
`W (m₁ - C - H)` and block-pad numbers start there. The step to `homeSlot_injective`. -/
theorem padNum_injective : Function.Injective A.padNum := by
  have hW : 0 < 2 ^ G.lanes₁ := Nat.two_pow_pos _
  rintro (⟨j', i⟩ | i) (⟨k', l⟩ | l) h <;> simp only [padNum] at h
  · have h1 := (A.lane₁ j').isLt
    have h2 := (A.lane₁ k').isLt
    have hm := congrArg (fun t => t % 2 ^ G.lanes₁) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    have hd := congrArg (fun t => t / 2 ^ G.lanes₁) h
    simp only [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
      zero_add] at hd
    rw [A.lane₁.injective (Fin.ext hm), Fin.ext hd]
  · have h1 := A.padNum_lane_lt j' i
    omega
  · have h1 := A.padNum_lane_lt k' l
    omega
  · have e : i = l := Fin.ext (by omega)
    rw [e]

/-- The home slot of the copied pad number `σ`: lane `σ mod 15`, lane `(σ / 15) mod W`, home
block `σ / (15 W)`. -/
def homeSlot
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    Lane₀ G × Lane₁ G × Fin A.home :=
  (A.lane₀.symm ⟨A.padNum σ % 15, by omega⟩,
    A.lane₁.symm ⟨A.padNum σ / 15 % 2 ^ G.lanes₁, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    ⟨A.padNum σ / (15 * 2 ^ G.lanes₁), Nat.div_lt_of_lt_mul (A.padNum_lt σ)⟩)

/-- Distinct copied pads have distinct home slots, since `σ` is recovered from `σ mod 15`,
`(σ / 15) mod W` and `σ / (15 W)`. This is the field `home_injective` of `placement`. -/
theorem homeSlot_injective : Function.Injective A.homeSlot := by
  intro σ τ h
  simp only [homeSlot, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact A.padNum_injective (eq_of_mod_div_mod h1 h2 h3)

/-- No home slot is at the top lane of level 0, which holds the fresh pads `r` of the home blocks.
This is the field `home_ne` of `placement`. -/
theorem homeSlot_ne
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    (A.homeSlot σ).1 ≠ top G := by
  intro h
  have h1 := congrArg A.lane₀ h
  rw [A.lane₀_top] at h1
  simp only [homeSlot, Equiv.apply_symm_apply, Fin.ext_iff] at h1
  change A.padNum σ % 15 = 15 at h1
  omega

/-- The placement S with `C` cube blocks, `H` home blocks and block-pad blocks from `m₁` on. -/
def placement : Placement G where
  cubeBlocks := A.cube
  homeBlocks := A.home
  laneBlocks := A.laneEnd - (A.cube + A.home)
  blockBlocks := G.finalWords - A.laneEnd
  blk := A.blk
  home := A.homeSlot
  home_injective := A.homeSlot_injective
  home_ne := A.homeSlot_ne

/-- In a placement of the family the cube blocks are the first blocks of the final index. -/
theorem cube_first
    (s : Fin A.home ⊕ Fin (A.laneEnd - (A.cube + A.home)) ⊕ Fin (G.finalWords - A.laneEnd)) :
    A.placement.cubeBlocks ≤ (A.placement.blk (.inr s) : ℕ) := by
  have hle := A.cube_home_le
  rcases s with i | i | i
  · exact (Nat.le_add_right _ _).trans_eq (A.blk_home i).symm
  · have h := A.blk_lane i
    change A.cube ≤ (A.blk (.inr (.inr (.inl i))) : ℕ)
    omega
  · have h := A.blk_block i
    change A.cube ≤ (A.blk (.inr (.inr (.inr i))) : ℕ)
    omega

/-- A final vector supported on the first `m₁` coordinates vanishes on the block-pad blocks:
these are the coordinates from `m₁` on. -/
theorem lowFinal_of_low {B : Type*} [Field B] (u : Final B G)
    (hu : ∀ i : Fin G.finalWords, A.laneEnd ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal A.placement := fun i =>
  hu _ (by
    have h := A.blk_block i
    change A.laneEnd ≤ ((A.blk (.inr (.inr (.inr i))) : Fin G.finalWords) : ℕ)
    omega)

/-- A member has no block-pad block exactly when `m₁` is the number of final words: every block
after the home blocks then has a pad for each lane of level 1. -/
theorem blockBlocks_eq_zero_iff : A.placement.blockBlocks = 0 ↔ A.laneEnd = G.finalWords := by
  have h := A.laneEnd_le
  change G.finalWords - A.laneEnd = 0 ↔ _
  omega

/-- Every word of the lane-pad block `C + H + i` at lane `j'` of level 1 carries the copied pad
`(j', i)`. Used by `data` to give the pad of each data word. -/
theorem pad_lane (j : Lane₀ G) (j' : Lane₁ G) (b : Fin G.finalWords)
    (i : Fin (A.laneEnd - (A.cube + A.home))) (hb : (b : ℕ) = A.cube + A.home + i) :
    A.placement.pad (j, j', b) = some (.inl (j', i)) := by
  have h : b = A.placement.blk (.inr (.inr (.inl i))) := Fin.ext (hb.trans (A.blk_lane i).symm)
  rw [h, Placement.pad_blk]
  rfl

/-- Every word of the block-pad block `m₁ + i` carries the copied pad `i` of its block. Used by
`data` with `pad_lane`. -/
theorem pad_block (j : Lane₀ G) (j' : Lane₁ G) (b : Fin G.finalWords)
    (i : Fin (G.finalWords - A.laneEnd)) (hb : (b : ℕ) = A.laneEnd + i) :
    A.placement.pad (j, j', b) = some (.inr i) := by
  have h : b = A.placement.blk (.inr (.inr (.inr i))) := Fin.ext (hb.trans (A.blk_block i).symm)
  rw [h, Placement.pad_blk]
  rfl

/-! ## The data -/

/-- The number of words of the model, `16 * 2 ^ lanes₁` for each final word. Under the zero-suffix
layout these are the occupied prefix of the message; the zero suffix after them is outside the
model. -/
def words (_ : FamilyL G) : ℕ := 16 * 2 ^ G.lanes₁ * G.finalWords

/-- The words before the data: the cube blocks and the home blocks, `16 W (C + H)` words. -/
def region : ℕ := 16 * 2 ^ G.lanes₁ * (A.cube + A.home)

/-- The block of a word at or after the region is at or after the home blocks. -/
theorem block_ge {n : ℕ} (h : 16 * 2 ^ G.lanes₁ * (A.cube + A.home) ≤ n) :
    A.cube + A.home ≤ n / (16 * 2 ^ G.lanes₁) :=
  (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.two_pow_pos _))).mpr
    (by rwa [Nat.mul_comm])

/-- The position of the word with flat index `n = j + 16 j' + 16 W B`. -/
def pos (n : ℕ) (hn : n < 16 * 2 ^ G.lanes₁ * G.finalWords) : Pos G :=
  (A.lane₀.symm ⟨n % 16, Nat.mod_lt _ (by decide)⟩,
    A.lane₁.symm ⟨n / 16 % 2 ^ G.lanes₁, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    (⟨n / (16 * 2 ^ G.lanes₁), Nat.div_lt_of_lt_mul hn⟩ : Fin G.finalWords))

/-- The copied pad at the word with flat index `n` at or after the region. -/
def copy (n : ℕ) (hn : n < 16 * 2 ^ G.lanes₁ * G.finalWords)
    (h : 16 * 2 ^ G.lanes₁ * (A.cube + A.home) ≤ n) : A.placement.HPad :=
  if hm : n / (16 * 2 ^ G.lanes₁) < A.laneEnd then
    .inl (A.lane₁.symm ⟨n / 16 % 2 ^ G.lanes₁, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      (⟨n / (16 * 2 ^ G.lanes₁) - (A.cube + A.home), by have := A.block_ge h; omega⟩ :
        Fin (A.laneEnd - (A.cube + A.home))))
  else .inr (⟨n / (16 * 2 ^ G.lanes₁) - A.laneEnd, by
    have := Nat.div_lt_of_lt_mul hn; omega⟩ : Fin (G.finalWords - A.laneEnd))

/-- The data of a placement of the family: the words with flat index `start` and above, for
`start` at or after the region. Each sits in a lane-pad or a block-pad block. -/
def data (start : ℕ) (hs : A.region ≤ start) (hs' : start ≤ A.words) :
    DataLayout A.placement (Fin (A.words - start)) where
  pos d := A.pos (start + d) (by have := d.isLt; unfold words at hs' this; omega)
  pos_injective := by
    intro d e h
    have h1 := congrArg (fun n : Pos G => (A.lane₀ n.1 : ℕ)) h
    have h2 := congrArg (fun n : Pos G => (A.lane₁ n.2.1 : ℕ)) h
    have h3 := congrArg (fun n : Pos G => (n.2.2 : ℕ)) h
    simp only [pos, Equiv.apply_symm_apply] at h1 h2 h3
    have e := eq_of_mod_div_mod h1 h2 h3
    exact Fin.ext (by omega)
  copy d := A.copy (start + d) (by have := d.isLt; unfold words at hs' this; omega)
    (by unfold region at hs; omega)
  pad_pos d := by
    unfold copy pos
    have hd := d.isLt
    unfold words at hs' hd
    unfold region at hs
    have hge := A.block_ge (n := start + d) (by omega)
    split_ifs with hm
    · refine A.pad_lane _ _ _ _ ?_
      change (start + d) / (16 * 2 ^ G.lanes₁) =
        A.cube + A.home + ((start + d) / (16 * 2 ^ G.lanes₁) - (A.cube + A.home))
      omega
    · refine A.pad_block _ _ _ _ ?_
      change (start + d) / (16 * 2 ^ G.lanes₁) =
        A.laneEnd + ((start + d) / (16 * 2 ^ G.lanes₁) - A.laneEnd)
      omega

/-! ## The number of pads -/

/-- A placement of the family has `16 W C` cube pads, `W H` pads `r`, `W` copied pads for each
lane-pad block and one for each block-pad block. -/
theorem card_padIdx :
    Fintype.card A.placement.PadIdx =
      16 * (2 ^ G.lanes₁ * A.cube) + (2 ^ G.lanes₁ * A.home +
        (2 ^ G.lanes₁ * (A.laneEnd - (A.cube + A.home)) + (G.finalWords - A.laneEnd))) := by
  have h₀ : Fintype.card (Lane₀ G) = 16 := by
    rw [Fintype.card_congr A.lane₀, Fintype.card_fin]
  have h₁ : Fintype.card (Lane₁ G) = 2 ^ G.lanes₁ := by
    rw [Fintype.card_congr A.lane₁, Fintype.card_fin]
  change Fintype.card ((Lane₀ G × Lane₁ G × Fin A.cube) ⊕ (Lane₁ G × Fin A.home) ⊕
    ((Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd))) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h₀, h₁]

/-- The number of pads in the note's form: `15 m₀ + (W - 1) m₁ + finalWords` with `m₀ = W C` the
cube coefficients of a lane of level 0. The number of home blocks cancels. -/
theorem card_padIdx_eq :
    Fintype.card A.placement.PadIdx =
      15 * (2 ^ G.lanes₁ * A.cube) + (2 ^ G.lanes₁ - 1) * A.laneEnd + G.finalWords := by
  have h1 := A.cube_home_le
  have h2 := A.laneEnd_le
  have hW : 0 < 2 ^ G.lanes₁ := Nat.two_pow_pos _
  have e1 : 2 ^ G.lanes₁ * (A.laneEnd - (A.cube + A.home)) =
      2 ^ G.lanes₁ * A.laneEnd - (2 ^ G.lanes₁ * A.cube + 2 ^ G.lanes₁ * A.home) := by
    rw [Nat.mul_sub, Nat.mul_add]
  have e2 : (2 ^ G.lanes₁ - 1) * A.laneEnd = 2 ^ G.lanes₁ * A.laneEnd - A.laneEnd := by
    rw [Nat.sub_mul, Nat.one_mul]
  have h3 : 2 ^ G.lanes₁ * A.cube + 2 ^ G.lanes₁ * A.home ≤ 2 ^ G.lanes₁ * A.laneEnd := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ h1
  have h4 : A.laneEnd ≤ 2 ^ G.lanes₁ * A.laneEnd := Nat.le_mul_of_pos_left _ hW
  rw [A.card_padIdx, e1, e2]
  omega

/-- The pads fit in the region before the data. -/
theorem card_padIdx_le_region : Fintype.card A.placement.PadIdx ≤ A.region := by
  have := A.slots
  rw [A.card_padIdx, region, Nat.mul_assoc, Nat.mul_add]
  omega

end FamilyL

/-- A member of the family with 8 lanes at level 1 is a member of the family for any number of
lanes, with the same three numbers: `8 = 2 ^ 3` copied pads for a lane-pad block and
`120 = 15 * 2 ^ 3` home slots for a home block. `Family.toFamilyL_placement`: it has the same
placement. -/
def Family.toFamilyL {G : Geometry} (A : Family G) : FamilyL G where
  lanes₀ := A.lanes₀
  cube := A.cube
  home := A.home
  laneEnd := A.laneEnd
  cube_home_le := A.cube_home_le
  laneEnd_le := A.laneEnd_le
  slots := by
    have h := A.slots
    rw [A.lanes₁]
    omega

namespace Family

variable {G : Geometry} (A : Family G)

/-- The two numberings of the lanes of level 1 agree: both read the bits, lowest first. -/
theorem toFamilyL_lane₁ (j : Lane₁ G) : (A.toFamilyL.lane₁ j : ℕ) = (A.lane₁ j : ℕ) := by
  simp only [FamilyL.lane₁, lane₁, Equiv.trans_apply, finFunctionFinEquiv_apply]
  exact Fintype.sum_equiv (finCongr A.lanes₁) (fun i => (j i : ℕ) * 2 ^ (i : ℕ))
    (fun i => (j ((finCongr A.lanes₁).symm i) : ℕ) * 2 ^ (i : ℕ)) fun i => rfl

/-- The copied pads have the same numbers in the two families. -/
theorem toFamilyL_padNum
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    A.toFamilyL.padNum σ = A.padNum σ := by
  have e : 2 ^ G.lanes₁ = 8 := by rw [A.lanes₁]; rfl
  rcases σ with ⟨j', i⟩ | i
  · change (A.toFamilyL.lane₁ j' : ℕ) + 2 ^ G.lanes₁ * i = (A.lane₁ j' : ℕ) + 8 * i
    rw [A.toFamilyL_lane₁, e]
  · change 2 ^ G.lanes₁ * (A.laneEnd - (A.cube + A.home)) + i =
      8 * (A.laneEnd - (A.cube + A.home)) + i
    rw [e]

/-- **For a member with 8 lanes at level 1, the placement of this file is the placement of
`LayoutSFamily.lean`**: the same blocks, and each copied pad at the same home slot. So every
statement about `A.toFamilyL.placement` is a statement about `A.placement`. -/
theorem toFamilyL_placement : A.toFamilyL.placement = A.placement := by
  have e : 2 ^ G.lanes₁ = 8 := by rw [A.lanes₁]; rfl
  have h : A.toFamilyL.homeSlot = A.homeSlot := funext fun σ => by
    have hp := A.toFamilyL_padNum σ
    refine Prod.ext (congrArg A.lane₀.symm (Fin.ext ?_)) (Prod.ext ?_ (Fin.ext ?_))
    · change A.toFamilyL.padNum σ % 15 = A.padNum σ % 15
      rw [hp]
    · refine (Equiv.symm_apply_eq _).mpr (Fin.ext ?_)
      refine Eq.trans ?_ (A.toFamilyL_lane₁ _).symm
      change A.toFamilyL.padNum σ / 15 % 2 ^ G.lanes₁ =
        ((A.lane₁ (A.lane₁.symm ⟨A.padNum σ / 15 % 8, by omega⟩) : Fin 8) : ℕ)
      rw [Equiv.apply_symm_apply, e, hp]
    · change A.toFamilyL.padNum σ / (15 * 2 ^ G.lanes₁) = A.padNum σ / 120
      rw [e, hp]
  unfold FamilyL.placement Family.placement
  congr 1

end Family

end PQZcash.Hinoki.ZK.LayoutS

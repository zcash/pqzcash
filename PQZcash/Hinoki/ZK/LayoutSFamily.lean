module

public import PQZcash.Hinoki.ZK.LayoutS

@[expose] public section

/-!
# The placement S as a function of its block counts

`RecoveryS.lean` builds the placement S for one geometry, with 8 cube blocks, 8 home blocks and
lane-pad blocks up to block 80 of 256. This file builds the same placement for every geometry
with 16 lanes at level 0 and 8 at level 1, from three numbers: the cube blocks `C`, the home
blocks `H` and the first block-pad block `m₁`. The number of final words is that of the
geometry, and the words of a member are its `128 * finalWords` words. The members for the
production keys are in `KeyOpening.lean`: the fixed placement, whose region is the Rust's 3072
pad words with `C = 10` (the first 1280 words, which hold fresh pads only), `H = 14` and
`m₁ = 88`, or every occupied block when there are fewer (`notes/fixed-placement.md`).

## The words are the occupied prefix

Under the zero-suffix layout of the Rust the message has `2 ^ n` words, of which only a prefix
is occupied: the pad region, then the data rounded up to whole blocks of 128 words. The words
after it are zero, carry no data and no pad, and are not sent. A member of the family on a
geometry whose `finalWords` is the number of occupied blocks is the placement S′ of
`notes/s-trailing-zero.md`: its words are the occupied prefix, and the zero suffix is outside the
model (`KeyOpening.lean`, `ZeroSuffix.lean`). The fixed placement is one member of it per key.

## Objects

A `Family G` holds `C`, `H`, `m₁` and the conditions under which they give a placement:
`C + H ≤ m₁ ≤ finalWords`, and at most as many copied pads as home slots. The word with flat
index `n = j + 16 j' + 128 B` is at lane `j`, lane `j'` and block `B`.

| Blocks | A word holds |
| --- | --- |
| `B < C` | a fresh pad |
| `C ≤ B < C + H`, `j = 15` | a fresh pad `r` |
| `C ≤ B < C + H`, `j < 15` | the copied pad with home slot here, if any |
| `C + H ≤ B < m₁` | data and the copied pad of its lane `j'` and block |
| `m₁ ≤ B` | data and the copied pad of its block |

The copied pad number `σ` has its home slot at lane `σ mod 15`, lane `(σ / 15) mod 8` and home
block `σ / 120`. This is the table of `notes/coverage-general.md`, section 1.2, and the layout
`Structured` of the measurement harness that the note describes, whose field `home` is the block
`C + H` where the home blocks end.

## What is proved

* `Family.placement`: the placement. `Family.data`: for `128 (C + H) ≤ start` the words from
  `start` on form a `DataLayout`.
* `Family.cube_first`: the cube blocks are the first blocks of the final index.
* `Family.lowFinal_of_low`: a final vector supported on the first `m₁` coordinates vanishes on
  the block-pad blocks.
* `Family.card_padIdx`, `Family.card_padIdx_le_region`: there are
  `120 C + 7 m₁ + finalWords` pads, and they fit in the region of `128 (C + H)` words before
  the data.

Only geometries with 16 and 8 lanes are covered: every key of `KeyOpening.lean` has them, and
with these numbers fixed each side condition is linear arithmetic. The keys with 16 lanes at
level 1 are in `LayoutSFamilyLanes.lean`.
-/

namespace PQZcash.Hinoki.ZK.LayoutS

open Module Disclosures

/-- A member of the family of placements S on a geometry with 16 lanes at level 0 and 8 at
level 1: the numbers of cube and home blocks, the first block-pad block, and the conditions
under which they give a placement. `slots` says that the copied pads, 8 for each lane-pad block
and one for each block-pad block, are at most the `120` home slots of each home block. -/
structure Family (G : Geometry) where
  lanes₀ : G.lanes₀ = 4
  lanes₁ : G.lanes₁ = 3
  /-- The number of cube blocks, the note's `C`. -/
  cube : ℕ
  /-- The number of home blocks, the note's `H`. -/
  home : ℕ
  /-- The first block-pad block, the note's `m₁`. -/
  laneEnd : ℕ
  cube_home_le : cube + home ≤ laneEnd
  laneEnd_le : laneEnd ≤ G.finalWords
  slots : 8 * (laneEnd - (cube + home)) + (G.finalWords - laneEnd) ≤ 120 * home

namespace Family

variable {G : Geometry} (A : Family G)

/-- The lanes of level 0, numbered by their bits, lowest first. -/
def lane₀ : Lane₀ G ≃ Fin 16 :=
  ((finCongr A.lanes₀).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

/-- The lanes of level 1, numbered by their bits, lowest first. -/
def lane₁ : Lane₁ G ≃ Fin 8 :=
  ((finCongr A.lanes₁).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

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

/-- Cube block `i` is block `i` of the final index. Stated with `blk_home`, `blk_lane` and
`blk_block` to give the block numbers of the table in the module docstring; no proof in this file
needs it. -/
theorem blk_cube (i : Fin A.cube) : (A.blk (.inl i) : ℕ) = i := rfl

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

/-- The number `σ` of a copied pad: `j' + 8 (B - C - H)` for the pad of lane `j'` of lane-pad
block `B`, and `8 (m₁ - C - H) + (B - m₁)` for the pad of block-pad block `B`. -/
def padNum : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd) → ℕ
  | .inl n => A.lane₁ n.1 + 8 * n.2
  | .inr i => 8 * (A.laneEnd - (A.cube + A.home)) + i

/-- Every copied pad number is below `120 H`, the number of home slots. This is where the condition
`slots` enters, and it makes the home block `σ / 120` of `homeSlot` a home block. -/
theorem padNum_lt
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    A.padNum σ < 120 * A.home := by
  have hs := A.slots
  rcases σ with ⟨j', i⟩ | i
  · have h1 := (A.lane₁ j').isLt
    have h2 := i.isLt
    simp only [padNum]
    omega
  · have h2 := i.isLt
    simp only [padNum]
    omega

/-- Distinct copied pads get distinct numbers: lane-pad numbers `j' + 8 i` are below
`8 (m₁ - C - H)` and block-pad numbers start there. The step to `homeSlot_injective`. -/
theorem padNum_injective : Function.Injective A.padNum := by
  rintro (⟨j', i⟩ | i) (⟨k', l⟩ | l) h <;> simp only [padNum] at h
  · have h1 := (A.lane₁ j').isLt
    have h2 := (A.lane₁ k').isLt
    have e1 : A.lane₁ j' = A.lane₁ k' := Fin.ext (by omega)
    have e2 : i = l := Fin.ext (by omega)
    rw [A.lane₁.injective e1, e2]
  · have h1 := (A.lane₁ j').isLt
    have h2 := i.isLt
    omega
  · have h1 := (A.lane₁ k').isLt
    have h2 := l.isLt
    omega
  · have e : i = l := Fin.ext (by omega)
    rw [e]

/-- The home slot of the copied pad number `σ`: lane `σ mod 15`, lane `(σ / 15) mod 8`, home
block `σ / 120`. -/
def homeSlot
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    Lane₀ G × Lane₁ G × Fin A.home :=
  (A.lane₀.symm ⟨A.padNum σ % 15, by omega⟩, A.lane₁.symm ⟨A.padNum σ / 15 % 8, by omega⟩,
    ⟨A.padNum σ / 120, by have := A.padNum_lt σ; omega⟩)

/-- Distinct copied pads have distinct home slots, since `σ` is recovered from `σ mod 15`,
`(σ / 15) mod 8` and `σ / 120`. This is the field `home_injective` of `placement`. -/
theorem homeSlot_injective : Function.Injective A.homeSlot := by
  intro σ τ h
  simp only [homeSlot, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact A.padNum_injective (by omega)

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

/-- The number of words of the model, 128 for each final word. Under the zero-suffix layout
these are the occupied prefix of the message; the zero suffix after them is outside the model. -/
def words (_ : Family G) : ℕ := 128 * G.finalWords

/-- The words before the data: the cube blocks and the home blocks, `128 (C + H)` words. -/
def region : ℕ := 128 * (A.cube + A.home)

/-- The position of the word with flat index `n = j + 16 j' + 128 B`. -/
def pos (n : ℕ) (hn : n < 128 * G.finalWords) : Pos G :=
  (A.lane₀.symm ⟨n % 16, by omega⟩, A.lane₁.symm ⟨n / 16 % 8, by omega⟩,
    (⟨n / 128, by omega⟩ : Fin G.finalWords))

/-- The copied pad at the word with flat index `n` at or after the region. -/
def copy (n : ℕ) (hn : n < 128 * G.finalWords) (h : 128 * (A.cube + A.home) ≤ n) :
    A.placement.HPad :=
  if hm : n / 128 < A.laneEnd then
    .inl (A.lane₁.symm ⟨n / 16 % 8, by omega⟩,
      (⟨n / 128 - (A.cube + A.home), by omega⟩ : Fin (A.laneEnd - (A.cube + A.home))))
  else .inr (⟨n / 128 - A.laneEnd, by omega⟩ : Fin (G.finalWords - A.laneEnd))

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
    exact Fin.ext (by omega)
  copy d := A.copy (start + d) (by have := d.isLt; unfold words at hs' this; omega)
    (by unfold region at hs; omega)
  pad_pos d := by
    unfold copy pos
    have hd := d.isLt
    unfold words at hs' hd
    unfold region at hs
    split_ifs with hm
    · refine A.pad_lane _ _ _ _ ?_
      change (start + d) / 128 = A.cube + A.home + ((start + d) / 128 - (A.cube + A.home))
      omega
    · refine A.pad_block _ _ _ _ ?_
      change (start + d) / 128 = A.laneEnd + ((start + d) / 128 - A.laneEnd)
      omega

/-! ## The number of pads -/

/-- A placement of the family has `128 C` cube pads, `8 H` pads `r`, 8 copied pads for each
lane-pad block and one for each block-pad block. -/
theorem card_padIdx :
    Fintype.card A.placement.PadIdx =
      128 * A.cube + (8 * A.home +
        (8 * (A.laneEnd - (A.cube + A.home)) + (G.finalWords - A.laneEnd))) := by
  have h₀ : Fintype.card (Lane₀ G) = 16 := by
    rw [Fintype.card_congr A.lane₀, Fintype.card_fin]
  have h₁ : Fintype.card (Lane₁ G) = 8 := by
    rw [Fintype.card_congr A.lane₁, Fintype.card_fin]
  change Fintype.card ((Lane₀ G × Lane₁ G × Fin A.cube) ⊕ (Lane₁ G × Fin A.home) ⊕
    ((Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd))) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h₀, h₁]
  omega

/-- The number of pads in the note's form: `15 m₀ + 7 m₁ + finalWords` with `m₀ = 8 C`. The
number of home blocks cancels. -/
theorem card_padIdx_eq :
    Fintype.card A.placement.PadIdx = 15 * (8 * A.cube) + 7 * A.laneEnd + G.finalWords := by
  have := A.cube_home_le
  have := A.laneEnd_le
  rw [A.card_padIdx]
  omega

/-- The pads fit in the region before the data. -/
theorem card_padIdx_le_region : Fintype.card A.placement.PadIdx ≤ A.region := by
  have := A.slots
  rw [A.card_padIdx, region]
  omega

end Family

end PQZcash.Hinoki.ZK.LayoutS

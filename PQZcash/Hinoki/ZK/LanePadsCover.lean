module

public import PQZcash.Hinoki.ZK.LayoutSFamily
public import PQZcash.Hinoki.ZK.PruneCheck

@[expose] public section

/-!
# Coverage of a placement S without block pads, from level 0 alone

A placement S has four kinds of blocks (`LayoutS.lean`). A lane-pad block holds one copied pad
for each of its lanes of level 1. A block-pad block holds one copied pad for the whole block.
`Prune.coversSPruned` proves coverage from the public predicate `Prune.GoodSPruned`, whose last
part is a rank condition at level 1 on the opened positions of both levels. That part is needed
because of the block-pad blocks: after the folds of level 0 the pads reach only the messages of
level 1 that are constant along the lanes there.

This file treats the placements with no block-pad block, `S.blockBlocks = 0`. Then the pads
reach every message of level 1 after the folds of level 0, and coverage follows from the part of
the predicate about level 0. The fixed placement at the key switch is such a placement
(`keySwitchS_blockBlocks`): its lane-pad blocks run to the last of its 53 occupied blocks
(`laneEnd = finalWords`).

## The argument

`Peel.covers_of_peeling_capstone` with two stages in place of the three of `coversSPruned`. It
is written once, in `coversS_lanePads_of_forced_with`, for the view with a linear function `X`
of the folded message added; the statements of this file are the case `X = 0`.

1. A disclosed functional that vanishes on the cube is a multiple of the extended weights plus
   a functional of the folded words. `LayoutS.Level0Forced` implies it, and is proved from
   `H0'`, `H1`, `H2` and `H3` as before (`level0Forced_extend`).
2. A functional of the folded words that vanishes on all pads is zero, because the pads reach
   every folded word (`fold₀_step`, from `LayoutS.exists_pads_foldN`).

Nothing is asked of the rows, DEEP values and final words of level 1, of the opened positions
of level 1, or of the coins of level 1.

## Results

* `GoodS₀`: the predicates `H0'`, `H1`, `H2`, `H3` on the coins of level 0.
* `coversS_lanePads_of_forced_with`: for `S.blockBlocks = 0` and nonzero fold challenges of
  level 0, `Covers` for the view with a linear function `X` of the folded message added, from
  the exact condition on level 0 relative to the cube words that `X` does not see.
  `FoldedCover.lean` has the case `X = id`, the whole folded message.
* `coversS_lanePads_of_forced`: for `S.blockBlocks = 0`, nonzero fold challenges of level 0
  and the exact condition on level 0 imply `Covers`. The case `X = 0`.
* `coversS_lanePads`: for `S.blockBlocks = 0`, `GoodS₀` implies `Covers`, for every query.
* `level₀Check`: the computable test of `GoodS₀`, the factors of `Prune.goodCheckPruned` other
  than its test of level 1. `goodS₀_of_level₀Check` is its soundness, and
  `level₀Check_of_goodCheckPruned` says that it passes whenever the pruned check does.
* `Family.blockBlocks_eq_zero_iff`: a member `(C, H, m₁)` of the family has no block-pad block
  exactly when `m₁` is the number of final words.

## What `GoodS₀` reads

`H0'` asks that the fold challenges of level 0, the scalars of its weights and the scalar of
the weights at the switch are nonzero. `H1` and `H3` are conditions on field coins of level 0.
`H2` is a rank condition on the cube that reads the opened positions of level 0 through their
points. None reads the query weights or a coin of level 1.

The statements are exact and algebraic. They do not say how often `GoodS₀` holds
(`Check/LanePads.lean` does), and they are not zero-knowledge statements.
-/

namespace PQZcash.Hinoki.ZK.LanePads

open LinearMap Module Submodule Fold Peel Level Disclosures LayoutS GoodCheck GoodProb

/-! ## The pads reach every folded word -/

section Reach

variable {B : Type*} [Field B] {G : Geometry}

/-- **Without block pads the pads reach every message of level 1.** If the placement has no
block-pad block and the product of the fold challenges of level 0 is nonzero, every message of
level 1 is the fold of a vector of pads. `LayoutS.exists_pads_foldN`, whose condition on the
block-pad blocks is then empty. -/
theorem map_fold₀_range_P [CharP B 2] (S : Placement G) (hS : S.blockBlocks = 0)
    (x : Fin G.lanes₀ → B) (hx : ∏ k, x k ≠ 0) :
    (range (P S)).map (foldN x : Words B G →ₗ[B] Mid B G) = ⊤ := by
  refine eq_top_iff.mpr fun T _ => ?_
  obtain ⟨p, hp⟩ := exists_pads_foldN S x hx T fun i => (Fin.cast hS i).elim0
  exact ⟨P S p, ⟨p, rfl⟩, hp⟩

/-- A functional of the folded words that vanishes on the pads is zero, for a placement with no
block-pad block. `LayoutS.final_step` one fold level earlier. -/
theorem fold₀_step [CharP B 2] (S : Placement G) (hS : S.blockBlocks = 0) (κ : Coins B G)
    (hx : ∏ k, κ.x₀ k ≠ 0) :
    range (fold₀ κ).dualMap ⊓ (range (P S)).dualAnnihilator ≤ ⊥ := by
  rintro _ ⟨⟨χ, rfl⟩, hann⟩
  have hχ : χ = 0 := by
    refine LinearMap.ext fun T => ?_
    have hT : T ∈ (range (P S)).map (foldN κ.x₀ : Words B G →ₗ[B] Mid B G) := by
      rw [map_fold₀_range_P S hS κ.x₀ hx]
      exact Submodule.mem_top
    obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hT
    exact (mem_dualAnnihilator _).mp hann (P S p) ⟨p, rfl⟩
  rw [hχ, map_zero]
  exact zero_mem _

end Reach

/-! ## Coverage from the predicates of level 0 -/

section Covers

variable {B : Type*} [Field B] {G : Geometry} {ι : Type*}

/-- The public predicate of level 0, for the placement `S` and the coins `κ`: `H0'`, `H1`,
`H2` and `H3` of `GoodS.lean`. It is `Prune.GoodSPruned` without its part for level 1, and it
does not read the query weights. -/
def GoodS₀ (S : Placement G) (κ : Coins B G) : Prop :=
  H0' κ ∧ H1 κ ∧ H2 S κ ∧ H3 κ

/-- The public predicate with pruned singles implies the predicate of level 0. -/
theorem GoodS₀.of_goodSPruned {S : Placement G} {κ : Coins B G} {ℓ' : Dual B (Words B G)}
    (h : Prune.GoodSPruned S κ ℓ') : GoodS₀ S κ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Coverage of a placement S without block pads, with a linear function of the message of
level 1 in the view.** Let `X` be any linear map of the message of level 1, the folded message
`fold₀ κ` of the word. If the placement has no block-pad block (`hS`), the fold challenges of
level 0 are nonzero (`hx`), and every disclosed functional that vanishes on the cube words that
`X ∘ fold₀ κ` does not see is a multiple of the extended weights plus a functional of the folded
words (`h₀`), the pads cover the data against the pins, the later disclosures and
`X ∘ fold₀ κ` together.

With `X = 0` the condition `h₀` is the one of `coversS_lanePads_of_forced`, on the whole cube.
With `X = id` it is the condition on the cube words that fold to zero, and the view holds the
whole folded message (`coversS_folded_of_forced`, `FoldedCover.lean`). The condition grows with
what `X` shows: the one for `X = id` implies the one for every `X`.

The proof is `Peel.covers_of_peeling_capstone` with two stages. The first peels with the cube
words in the kernel of `X ∘ fold₀ κ`, where the functionals of `X ∘ fold₀ κ` vanish. The second
is `fold₀_step`: the pads reach every folded word. It is exact and algebraic, says nothing about
how often `h₀` holds, and does not apply to a placement with block-pad blocks. -/
theorem coversS_lanePads_of_forced_with [CharP B 2] [Fintype ι] [DecidableEq ι]
    {S : Placement G} {Ob : Type*} [AddCommGroup Ob] [Module B Ob] (X : Mid B G →ₗ[B] Ob)
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (hx : ∏ k, κ.x₀ k ≠ 0)
    (h₀ : rowSpace κ (D.extend ℓ) ⊓ (cubeWords S ⊓ ker (X ∘ₗ fold₀ κ)).dualAnnihilator ≤
      range (fold₀ κ).dualMap ⊔ span B {D.extend ℓ}) :
    Covers ℓ D.E (P S) (((J κ).prod (Lmap κ (D.extend ℓ))).prod (X ∘ₗ fold₀ κ)) := by
  refine covers_of_peeling_capstone (D.extend ℓ) (D.extend_comp_E ℓ) (D.extend_comp_P ℓ) 2
    (fun t => match t with
      | 0 => rowSpace κ (D.extend ℓ) ⊔ range (X ∘ₗ fold₀ κ).dualMap
      | 1 => range (fold₀ κ).dualMap
      | _ => ⊥)
    (fun t => match t with
      | 0 => cubeWords S ⊓ ker (X ∘ₗ fold₀ κ)
      | _ => range (P S)) ?_ ?_ ?_ bot_le
  · rw [range_dualMap_prod, range_dualMap_prod]
    exact sup_le_sup_right (sup_le (range_dualMap_J_le κ _) (range_dualMap_Lmap_le κ _)) _
  · intro t ht
    match t, ht with
    | 0, _ => exact inf_le_left.trans (cubeWords_le_range_P S)
    | 1, _ => exact le_rfl
    | t + 2, ht => exact absurd ht (by omega)
  · intro t ht
    match t, ht with
    | 0, _ =>
      rintro φ ⟨hφ, hann⟩
      obtain ⟨r, hr, _, ⟨y, rfl⟩, rfl⟩ := mem_sup.mp hφ
      -- A functional of `X ∘ fold₀ κ` vanishes on the kernel of `X ∘ fold₀ κ`.
      have hy : (X ∘ₗ fold₀ κ).dualMap y ∈
          (cubeWords S ⊓ ker (X ∘ₗ fold₀ κ)).dualAnnihilator :=
        (mem_dualAnnihilator _).mpr fun w hw => by
          rw [LinearMap.dualMap_apply, LinearMap.mem_ker.mp hw.2, map_zero]
      have hr' : r ∈ (cubeWords S ⊓ ker (X ∘ₗ fold₀ κ)).dualAnnihilator := by
        have h := sub_mem hann hy
        rwa [add_sub_cancel_right] at h
      exact add_mem (h₀ ⟨hr, hr'⟩) (mem_sup_left ⟨y ∘ₗ X, rfl⟩)
    | 1, _ => exact (fold₀_step S hS κ hx).trans bot_le
    | t + 2, ht => exact absurd ht (by omega)

/-- **Coverage of a placement S without block pads, from the exact condition on level 0.** If
the placement has no block-pad block (`hS`), the fold challenges of level 0 are nonzero (`hx`),
and every disclosed functional that vanishes on the cube is a multiple of the extended weights
plus a functional of the folded words (`h₀`), the pads cover the data for the query `ℓ`. `h₀`
is implied by `LayoutS.Level0Forced`. It asks nothing of level 1. It is
`coversS_lanePads_of_forced_with` with nothing of the folded message in the view (`X = 0`); the
two stages are in the module docstring. -/
theorem coversS_lanePads_of_forced [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (hx : ∏ k, κ.x₀ k ≠ 0)
    (h₀ : rowSpace κ (D.extend ℓ) ⊓ (cubeWords S).dualAnnihilator ≤
      range (fold₀ κ).dualMap ⊔ span B {D.extend ℓ}) :
    Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ))) :=
  (coversS_lanePads_of_forced_with (0 : Mid B G →ₗ[B] B) hS D κ ℓ hx
    (by rwa [LinearMap.zero_comp, LinearMap.ker_zero, inf_top_eq])).of_ker_le
    fun _ _ hw => congrArg Prod.fst hw

/-- **Coverage of a placement S without block pads, from the predicate of level 0.** If the
placement has no block-pad block (`hS`) and `GoodS₀` holds for the coins `κ`, the pads cover
the data against the pins and the later disclosures, for every query `ℓ`. `GoodS₀` gives the
two conditions of `coversS_lanePads_of_forced`. This is exact and conditional on `GoodS₀`. It
does not say how often `GoodS₀` holds, and it is not a zero-knowledge statement. -/
theorem coversS_lanePads [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (h : GoodS₀ S κ) : Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ))) :=
  coversS_lanePads_of_forced hS D κ ℓ (Finset.prod_ne_zero_iff.mpr fun k _ => (h.1.1 k).1)
    ((level0Forced_extend D κ ℓ h.1 h.2.1 h.2.2.1 h.2.2.2).trans
      (sup_le_sup_right LinearMap.map_le_range _))

end Covers

/-! ## The computable test -/

section Check

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry}

/-- The test of the predicate of level 0: the scalar tests `GoodCheck.scalarCheck` of `H0'`,
`H1` and `H3`, and the rank test `GoodProb.h2Check` of `H2` on the cube. These are the factors
of `Prune.goodCheckPruned` other than its test of level 1. -/
def level₀Check (S : Placement G) (κ : Coins B G) : Bool :=
  scalarCheck κ && h2Check S κ

/-- **Soundness of the test of level 0.** If `level₀Check S κ = true`, the predicate `GoodS₀`
holds for the coins `κ`. -/
theorem goodS₀_of_level₀Check (S : Placement G) (κ : Coins B G)
    (h : level₀Check S κ = true) : GoodS₀ S κ := by
  simp only [level₀Check, scalarCheck, h2Check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, hs⟩, h1⟩, h3⟩, h2⟩ := h
  exact ⟨⟨nonzero_of_nonzeroCheck _ h0, hs⟩,
    deltaNonzero_of_deltaCheck _ (pinBatch κ) _ List.mem_finRange h1,
    indep_of_indepLevelCheck (cubeMid (B := B) S) (sep_tabUnits (sep_finalUnits _))
      (tabUnits_mem_cube _ (cubeFinalUnits_mem S)) _ _ (pinBatch κ) _ List.mem_finRange h2,
    rigid_of_rigidCheck _ (pinBatch κ) _ h3⟩

/-- The pruned check is the test of level 0 and the pruned test of level 1. -/
theorem goodCheckPruned_eq_level₀ (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) :
    Prune.goodCheckPruned S κ ℓ' = (level₀Check S κ && Prune.level₁CheckPruned S κ ℓ') := by
  rw [Prune.goodCheckPruned_eq, level₀Check, Bool.and_assoc]

/-- The test of level 0 passes whenever the pruned check does. -/
theorem level₀Check_of_goodCheckPruned (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (h : Prune.goodCheckPruned S κ ℓ' = true) :
    level₀Check S κ = true := by
  rw [goodCheckPruned_eq_level₀, Bool.and_eq_true] at h
  exact h.1

end Check

end PQZcash.Hinoki.ZK.LanePads

namespace PQZcash.Hinoki.ZK.LayoutS

open Disclosures

/-- A member `(C, H, m₁)` of the family has no block-pad block exactly when `m₁` is the number
of final words: every block after the home blocks then has a pad for each lane of level 1. -/
theorem Family.blockBlocks_eq_zero_iff {G : Geometry} (A : Family G) :
    A.placement.blockBlocks = 0 ↔ A.laneEnd = G.finalWords := by
  have h := A.laneEnd_le
  change G.finalWords - A.laneEnd = 0 ↔ _
  omega

end PQZcash.Hinoki.ZK.LayoutS

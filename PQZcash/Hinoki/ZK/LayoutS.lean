module

public import PQZcash.Hinoki.ZK.Disclosures

@[expose] public section

/-!
# The structured placement S of the pads

The placement of notes/coverage.md, section 4.3: where the pads and the data sit in the physical
words, without a seed. It is stated for any geometry and any split of the final index into four
kinds of blocks, so that a variant costs the choice of the split.

## Objects

A word has a position `(j, j', b)`: its lane of level 0, its lane of level 1 and its block
(`Pos`). A `Placement` splits the blocks into cube blocks, home blocks, lane-pad blocks and
block-pad blocks. Every word of a cube block holds a fresh pad. A lane-pad block holds one pad
`h` per lane of level 1, copied onto all lanes of level 0. A block-pad block holds one pad `h`,
copied onto all its words. In a home block the words of the last lane of level 0 hold fresh
pads `r`, and the other words are home slots: `home` puts every pad `h` in one of them, alone.
`P` writes the pads. A `DataLayout` places the data on words of lane-pad and block-pad blocks,
`E` writes them, and `extend` is the weight vector `ℓ'` of the `extend_weights` analogue.

## What is proved

* `extend_comp_E`, `extend_comp_P`: `ℓ' ∘ E = ℓ` and, in characteristic two, `ℓ' ∘ P = 0`.
* `cubeWords_le_range_P`, `extend_apply_of_mem_cubeWords`: the pads reach every vector
  supported on the cube blocks, and `ℓ'` vanishes there. The note calls this F0.
* `exists_pads_foldN`: if the product of the fold challenges of level 0 is nonzero, the pads
  reach, after the folds of level 0, every message of level 1 that is constant along the lanes
  on the block-pad blocks. So they reach every message supported off the block-pad blocks
  (`cube_lowFinal_le_map_range_P`, F1) and every final message (`map_fold_range_P`, F2).
-/

namespace PQZcash.Hinoki.ZK.LayoutS

open LinearMap Module Submodule Fold Peel Level Disclosures

/-- A lane of level 0. -/
abbrev Lane₀ (G : Geometry) := Fin G.lanes₀ → Fin 2

/-- A lane of level 1. -/
abbrev Lane₁ (G : Geometry) := Fin G.lanes₁ → Fin 2

/-- The position of a word: its lane of level 0, its lane of level 1 and its block. The note
writes the index `j + 16 j' + 128 B`. -/
abbrev Pos (G : Geometry) := Lane₀ G × Lane₁ G × Fin G.finalWords

/-- The last lane of level 0, with all bits set. -/
def top (G : Geometry) : Lane₀ G := fun _ => 1

/-- A placement: the numbers of cube, home, lane-pad and block-pad blocks, how they make up the
final index, and the home slot of every copied pad. No home slot is in the last lane of level 0,
which holds the pads `r`. -/
structure Placement (G : Geometry) where
  /-- The number of cube blocks. -/
  cubeBlocks : ℕ
  /-- The number of home blocks. -/
  homeBlocks : ℕ
  /-- The number of lane-pad blocks. -/
  laneBlocks : ℕ
  /-- The number of block-pad blocks. -/
  blockBlocks : ℕ
  /-- The blocks of each kind in the final index. -/
  blk : Fin cubeBlocks ⊕ Fin homeBlocks ⊕ Fin laneBlocks ⊕ Fin blockBlocks ≃ Fin G.finalWords
  /-- The home slot of each copied pad. -/
  home : (Lane₁ G × Fin laneBlocks) ⊕ Fin blockBlocks → Lane₀ G × Lane₁ G × Fin homeBlocks
  home_injective : Function.Injective home
  home_ne : ∀ σ, (home σ).1 ≠ top G

variable {G : Geometry}

namespace Placement

/-- The kinds of blocks. -/
abbrev Blocks (S : Placement G) :=
  Fin S.cubeBlocks ⊕ Fin S.homeBlocks ⊕ Fin S.laneBlocks ⊕ Fin S.blockBlocks

/-- The copied pads `h`: one per lane of level 1 and lane-pad block, one per block-pad block. -/
abbrev HPad (S : Placement G) := (Lane₁ G × Fin S.laneBlocks) ⊕ Fin S.blockBlocks

/-- All pads: the cube pads, the pads `r` and the copied pads `h`. -/
abbrev PadIdx (S : Placement G) :=
  (Lane₀ G × Lane₁ G × Fin S.cubeBlocks) ⊕ (Lane₁ G × Fin S.homeBlocks) ⊕ S.HPad

/-- The copied pad of a word in a lane-pad or block-pad block. -/
def padOf (S : Placement G) : S.Blocks → Lane₁ G → Option S.HPad
  | .inr (.inr (.inl i)), j' => some (.inl (j', i))
  | .inr (.inr (.inr i)), _ => some (.inr i)
  | _, _ => none

/-- The copied pad at a position, if its block is a lane-pad or a block-pad block. -/
def pad (S : Placement G) (n : Pos G) : Option S.HPad := S.padOf (S.blk.symm n.2.2) n.2.1

/-- The position of the home slot of a copied pad. -/
def homePos (S : Placement G) (σ : S.HPad) : Pos G :=
  ((S.home σ).1, (S.home σ).2.1, S.blk (.inr (.inl (S.home σ).2.2)))

/-- The copied pad at a position in block `S.blk s` is `S.padOf s j'`: it depends on the block
kind and the lane of level 1, not on the lane of level 0. -/
theorem pad_blk (S : Placement G) (j : Lane₀ G) (j' : Lane₁ G) (s : S.Blocks) :
    S.pad (j, j', S.blk s) = S.padOf s j' := by
  simp [pad]

/-- The home slot of a copied pad holds no copied pad: home slots sit in home blocks. -/
theorem pad_homePos (S : Placement G) (σ : S.HPad) : S.pad (S.homePos σ) = none := by
  simp [pad, homePos, padOf]

/-- A word with a copied pad is not in a cube block. -/
theorem exists_blk_of_pad (S : Placement G) {n : Pos G} {σ : S.HPad} (h : S.pad n = some σ) :
    ∃ s, n.2.2 = S.blk (.inr s) := by
  rcases hs : S.blk.symm n.2.2 with i | s
  · simp [pad, hs, padOf] at h
  · exact ⟨s, by rw [← hs, Equiv.apply_symm_apply]⟩

end Placement

section Field

variable {B : Type*} [Field B] (S : Placement G)

/-- The word at a position, as a functional of the physical words. -/
def wordAt (n : Pos G) : Dual B (Words B G) where
  toFun v := v n.1 n.2.1 n.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `wordAt n` reads the physical word at the position `n`. -/
@[simp] theorem wordAt_apply (n : Pos G) (v : Words B G) : wordAt n v = v n.1 n.2.1 n.2.2 := rfl

/-- One pad, as a functional of the pads. -/
def coord (i : S.PadIdx) : Dual B (S.PadIdx → B) := (LinearMap.proj i : (S.PadIdx → B) →ₗ[B] B)

/-- `coord S i` reads the pad `i`. -/
@[simp] theorem coord_apply (i : S.PadIdx) (p : S.PadIdx → B) : coord S i p = p i := rfl

/-- What a word of lane `j`, lane `j'` and a block of the given kind holds, as a functional of
the pads. -/
def padFun (j : Lane₀ G) (j' : Lane₁ G) : S.Blocks → Dual B (S.PadIdx → B)
  | .inl i => coord S (.inl (j, j', i))
  | .inr (.inl i) =>
      (if j = top G then (1 : B) else 0) • coord S (.inr (.inl (j', i))) +
        ∑ σ, (if S.home σ = (j, j', i) then (1 : B) else 0) • coord S (.inr (.inr σ))
  | .inr (.inr (.inl i)) => coord S (.inr (.inr (.inl (j', i))))
  | .inr (.inr (.inr i)) => coord S (.inr (.inr (.inr i)))

/-- The pads in the physical words. -/
def P : (S.PadIdx → B) →ₗ[B] Words B G :=
  LinearMap.pi fun j => LinearMap.pi fun j' => LinearMap.pi fun b => padFun S j j' (S.blk.symm b)

/-- The word of `P S p` at lanes `j`, `j'` and word `b` is `padFun` of the block kind of `b`. -/
theorem P_apply (p : S.PadIdx → B) (j : Lane₀ G) (j' : Lane₁ G) (b : Fin G.finalWords) :
    P S p j j' b = padFun S j j' (S.blk.symm b) p := rfl

/-- `P_apply` with the word given as the block `S.blk s`. -/
theorem P_apply_blk (p : S.PadIdx → B) (j : Lane₀ G) (j' : Lane₁ G) (s : S.Blocks) :
    P S p j j' (S.blk s) = padFun S j j' s p := by
  rw [P_apply, Equiv.symm_apply_apply]

/-- A word of a lane-pad or block-pad block holds its copied pad. -/
theorem wordAt_P_of_pad {n : Pos G} {σ : S.HPad} (h : S.pad n = some σ) (p : S.PadIdx → B) :
    wordAt n (P S p) = p (.inr (.inr σ)) := by
  rw [wordAt_apply, P_apply]
  rcases hs : S.blk.symm n.2.2 with i | i | i | i
  · simp [Placement.pad, hs, Placement.padOf] at h
  · simp [Placement.pad, hs, Placement.padOf] at h
  · simp only [Placement.pad, hs, Placement.padOf, Option.some.injEq] at h
    rw [← h]
    rfl
  · simp only [Placement.pad, hs, Placement.padOf, Option.some.injEq] at h
    rw [← h]
    rfl

/-- The home slot of a copied pad holds that pad. -/
theorem wordAt_P_homePos (σ : S.HPad) (p : S.PadIdx → B) :
    wordAt (S.homePos σ) (P S p) = p (.inr (.inr σ)) := by
  rw [wordAt_apply]
  simp only [Placement.homePos]
  rw [P_apply_blk]
  simp only [padFun, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, coord_apply,
    smul_eq_mul, ite_eq_right (S.home_ne σ), zero_mul, zero_add]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    rw [ite_eq_right fun h => hτ (S.home_injective h), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The cube -/

/-- The words supported on the cube blocks. -/
def cubeWords : Submodule B (Words B G) where
  carrier := {v | ∀ j j' (s : Fin S.homeBlocks ⊕ Fin S.laneBlocks ⊕ Fin S.blockBlocks),
    v j j' (S.blk (.inr s)) = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hv hw j j' s := by
    change _ + _ = (0 : B)
    rw [hv j j' s, hw j j' s, add_zero]
  smul_mem' a _ hv j j' s := by
    change a * _ = (0 : B)
    rw [hv j j' s, mul_zero]

/-- The pads reach every vector supported on the cube blocks. -/
theorem cubeWords_le_range_P : cubeWords (B := B) S ≤ range (P S) := by
  intro v hv
  refine ⟨Sum.elim (fun n => v n.1 n.2.1 (S.blk (.inl n.2.2))) fun _ => 0, ?_⟩
  funext j j' b
  obtain ⟨s, rfl⟩ := S.blk.surjective b
  rw [P_apply_blk]
  rcases s with i | i | i | i
  · rfl
  · rw [hv j j' (.inl i)]
    simp only [padFun, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      coord_apply, Sum.elim_inr, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · rw [hv j j' (.inr (.inl i))]
    rfl
  · rw [hv j j' (.inr (.inr i))]
    rfl

/-! ## The data and the extended weights -/

variable {ι : Type*}

/-- A data layout: an injective placement of the data words on words of lane-pad and block-pad
blocks, with the copied pad of each. -/
structure DataLayout (S : Placement G) (ι : Type*) where
  /-- The position of each data word. -/
  pos : ι → Pos G
  pos_injective : Function.Injective pos
  /-- The copied pad at each data word. -/
  copy : ι → S.HPad
  pad_pos : ∀ d, S.pad (pos d) = some (copy d)

variable {S} [Fintype ι] [DecidableEq ι] (D : DataLayout S ι)

/-- The data in the physical words, without pads. -/
def DataLayout.E : (ι → B) →ₗ[B] Words B G :=
  LinearMap.pi fun j => LinearMap.pi fun j' => LinearMap.pi fun b =>
    ∑ d, (if D.pos d = (j, j', b) then (1 : B) else 0) • (LinearMap.proj d : (ι → B) →ₗ[B] B)

omit [DecidableEq ι] in
/-- The word of `D.E v` at a position `n` is the sum of the data placed at `n`. The lemmas below
specialise it to a data position and to the home slot of a copied pad. -/
theorem DataLayout.wordAt_E (n : Pos G) (v : ι → B) :
    wordAt n (D.E v) = ∑ d, (if D.pos d = n then (1 : B) else 0) * v d := by
  simp only [DataLayout.E, wordAt_apply, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

omit [DecidableEq ι] in
/-- A data word sits at its position. -/
theorem DataLayout.wordAt_E_pos (d : ι) (v : ι → B) : wordAt (D.pos d) (D.E v) = v d := by
  rw [D.wordAt_E, Finset.sum_eq_single d]
  · simp
  · intro d' _ h
    rw [ite_eq_right fun e => h (D.pos_injective e), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
/-- No data word sits in a home slot. -/
theorem DataLayout.wordAt_E_homePos (σ : S.HPad) (v : ι → B) :
    wordAt (S.homePos σ) (D.E v) = 0 := by
  rw [D.wordAt_E]
  refine Finset.sum_eq_zero fun d _ => ?_
  have h : D.pos d ≠ S.homePos σ := fun e => by
    have h1 := D.pad_pos d
    rw [e, S.pad_homePos] at h1
    exact absurd h1 (by simp)
  rw [ite_eq_right h, zero_mul]

/-- The extended weights `ℓ'`: the weight of each data word at its position and, once more, at
the home slot of its pad. This is the analogue of `extend_weights`
(zakura-core `common/crates/hinoki/src/pcs/beep/compact_mask.rs:81-95`) with scale `1`. -/
def DataLayout.extend (ℓ : Dual B (ι → B)) : Dual B (Words B G) :=
  ∑ d, ℓ (fun j => if d = j then 1 else 0) • (wordAt (D.pos d) + wordAt (S.homePos (D.copy d)))

/-- The extended weights read the data as `ℓ` does. -/
theorem DataLayout.extend_comp_E (ℓ : Dual B (ι → B)) : D.extend ℓ ∘ₗ D.E = ℓ := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.pi_apply_eq_sum_univ ℓ v]
  simp only [DataLayout.extend, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, D.wordAt_E_pos, D.wordAt_E_homePos, add_zero, smul_eq_mul]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

/-- The extended weights do not see the pads: each copy of a pad is cancelled by its home slot. -/
theorem DataLayout.extend_comp_P [CharP B 2] (ℓ : Dual B (ι → B)) : D.extend ℓ ∘ₗ P S = 0 := by
  refine LinearMap.ext fun p => ?_
  simp only [DataLayout.extend, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, wordAt_P_of_pad S (D.pad_pos _), wordAt_P_homePos,
    CharTwo.add_self_eq_zero, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

/-- The extended weights vanish on the cube. -/
theorem DataLayout.extend_apply_of_mem_cubeWords (ℓ : Dual B (ι → B)) {v : Words B G}
    (hv : v ∈ cubeWords S) : D.extend ℓ v = 0 := by
  simp only [DataLayout.extend, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  obtain ⟨s, hs⟩ := S.exists_blk_of_pad (D.pad_pos d)
  have h1 : wordAt (D.pos d) v = 0 := by
    rw [wordAt_apply, hs]
    exact hv _ _ s
  have h2 : wordAt (S.homePos (D.copy d)) v = 0 := hv _ _ _
  rw [h1, h2, add_zero, smul_zero]

end Field

/-! ## What the pads reach after the folds -/

section Reach

variable {B : Type*} [Field B] (S : Placement G)

/-- The weight of the top lane in the fold of level 0 is the product of the fold challenges.
`exists_pads_foldN` divides by it, hence its hypothesis that the product is nonzero. -/
theorem eqTable_top (x : Fin G.lanes₀ → B) : eqTable x (top G) = ∏ k, x k := by
  simp [eqTable, top]

/-- The fold of level 0 of the pads at lane `j'` and block `S.blk s` is the sum over the lanes
`j` of level 0 of their weight `eqTable x j` times `padFun S j j' s p`. -/
theorem foldN_P_apply (x : Fin G.lanes₀ → B) (p : S.PadIdx → B) (j' : Lane₁ G) (s : S.Blocks) :
    (foldN x : Words B G →ₗ[B] Mid B G) (P S p) j' (S.blk s) =
      ∑ j, eqTable x j * padFun S j j' s p := by
  rw [foldN_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P_apply_blk]

/-- **What the pads reach at level 1.** If the product of the fold challenges of level 0 is
nonzero, every message of level 1 that is constant along the lanes on the block-pad blocks is
the fold of a vector of pads. -/
theorem exists_pads_foldN [CharP B 2] (x : Fin G.lanes₀ → B) (hx : ∏ k, x k ≠ 0) (T : Mid B G)
    (hT : ∀ (i : Fin S.blockBlocks) (j' j'' : Lane₁ G),
      T j' (S.blk (.inr (.inr (.inr i)))) = T j'' (S.blk (.inr (.inr (.inr i))))) :
    ∃ p : S.PadIdx → B, (foldN x : Words B G →ₗ[B] Mid B G) (P S p) = T := by
  let hval : S.HPad → B := Sum.elim (fun n => T n.1 (S.blk (.inr (.inr (.inl n.2)))))
    fun i => T (fun _ => 0) (S.blk (.inr (.inr (.inr i))))
  let rest : Lane₁ G × Fin S.homeBlocks → B := fun n =>
    ∑ j, eqTable x j * ∑ σ, (if S.home σ = (j, n.1, n.2) then (1 : B) else 0) * hval σ
  refine ⟨Sum.elim (fun n => T n.2.1 (S.blk (.inl n.2.2)))
    (Sum.elim (fun n => (∏ k, x k)⁻¹ * (T n.1 (S.blk (.inr (.inl n.2))) - rest n)) hval), ?_⟩
  funext j' b
  obtain ⟨s, rfl⟩ := S.blk.surjective b
  rw [foldN_P_apply]
  rcases s with i | i | i | i
  · simp only [padFun, coord_apply, Sum.elim_inl]
    rw [← Finset.sum_mul, sum_eqTable, one_mul]
  · simp only [padFun, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      coord_apply, smul_eq_mul, Sum.elim_inr, Sum.elim_inl, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ j, eqTable x j * ((if j = top G then (1 : B) else 0) *
        ((∏ k, x k)⁻¹ * (T j' (S.blk (.inr (.inl i))) - rest (j', i)))) =
        T j' (S.blk (.inr (.inl i))) - rest (j', i) := by
      rw [Finset.sum_eq_single (top G)]
      · rw [ite_eq_left rfl, one_mul, eqTable_top, mul_inv_cancel_left₀ hx]
      · intro j _ hj
        rw [ite_eq_right hj, zero_mul, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h1]
    exact sub_add_cancel _ _
  · simp only [padFun, coord_apply, Sum.elim_inr, Sum.elim_inl, hval]
    rw [← Finset.sum_mul, sum_eqTable, one_mul]
  · simp only [padFun, coord_apply, Sum.elim_inr, hval]
    rw [← Finset.sum_mul, sum_eqTable, one_mul]
    exact hT i _ _

/-- The final vectors that vanish on the block-pad blocks. -/
def lowFinal : Submodule B (Final B G) where
  carrier := {t | ∀ i : Fin S.blockBlocks, t (S.blk (.inr (.inr (.inr i)))) = 0}
  zero_mem' _ := rfl
  add_mem' hv hw i := by
    change _ + _ = (0 : B)
    rw [hv i, hw i, add_zero]
  smul_mem' a _ hv i := by
    change a * _ = (0 : B)
    rw [hv i, mul_zero]

/-- The pads reach, after the folds of level 0, every message of level 1 supported off the
block-pad blocks. The note calls this F1. -/
theorem cube_lowFinal_le_map_range_P [CharP B 2] (x : Fin G.lanes₀ → B) (hx : ∏ k, x k ≠ 0) :
    cube (lowFinal (B := B) S) G.lanes₁ ≤
      (range (P S)).map (foldN x : Words B G →ₗ[B] Mid B G) := by
  intro T hT
  have h0 : ∀ (i : Fin S.blockBlocks) (j' : Lane₁ G), T j' (S.blk (.inr (.inr (.inr i)))) = 0 :=
    fun i j' => Submodule.mem_pi.mp hT j' trivial i
  obtain ⟨p, hp⟩ := exists_pads_foldN S x hx T fun i j' j'' => by rw [h0, h0]
  exact ⟨P S p, ⟨p, rfl⟩, hp⟩

/-- The pads reach every final message. The note calls this F2. -/
theorem map_fold_range_P [CharP B 2] (x : Fin G.lanes₀ → B) (hx : ∏ k, x k ≠ 0)
    (y : Fin G.lanes₁ → B) :
    (range (P S)).map ((foldN y : Mid B G →ₗ[B] Final B G) ∘ₗ
      (foldN x : Words B G →ₗ[B] Mid B G)) = ⊤ := by
  refine eq_top_iff.mpr fun t _ => ?_
  obtain ⟨p, hp⟩ := exists_pads_foldN S x hx (fun _ => t) fun _ _ _ => rfl
  refine ⟨P S p, ⟨p, rfl⟩, ?_⟩
  rw [LinearMap.comp_apply, hp]
  exact foldN_replicated y fun _ => rfl

end Reach

end PQZcash.Hinoki.ZK.LayoutS

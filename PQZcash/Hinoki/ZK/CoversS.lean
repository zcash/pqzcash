module

public import PQZcash.Hinoki.ZK.LayoutS

@[expose] public section

/-!
# Coverage of the placement S: the hypothesis on level 0 and the last step

The pads of the placement S cover the data against the disclosure map of the opening, for the
coins and query weights that satisfy a public predicate. This is Theorem S of
notes/coverage.md, section 4.3. `Prune.coversSPruned` (`PruneGood.lean`) proves it by peeling
in three steps. This file states the first step and proves the last.

* `Level0Forced`: a disclosed functional that vanishes on the cube is a multiple of the
  extended weights plus a generator of level 1 on the folded words. This is the conclusion of
  the note's Lemma L and of its peeling at depths 0 to 3. It is a definition here.
  `level0Forced_of_h` of `GoodS.lean` derives it from the note's hypotheses H0 to H3.
* `final_step`: a functional of the final message that vanishes on the pads is zero, when the
  product of the fold challenges of level 0 is nonzero.

The step between them, at level 1, is `Prune.level₁_step_pruned`. The statements are exact and
algebraic. They say nothing about how often a predicate holds for honest coins, and they are
not zero-knowledge statements.
-/

namespace PQZcash.Hinoki.ZK.LayoutS

open LinearMap Module Submodule Fold Peel Level Disclosures

variable {B : Type*} [Field B] {G : Geometry} {ι : Type*}

/-- The hypothesis on level 0: a disclosed functional that vanishes on the cube is a multiple of
the extended weights `ℓ'` plus a generator of level 1 on the folded words. -/
def Level0Forced (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Prop :=
  rowSpace κ ℓ' ⊓ (cubeWords S).dualAnnihilator ≤
    (Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ)).map (fold₀ κ).dualMap ⊔ span B {ℓ'}

/-- A functional of the final message that vanishes on the pads is zero, because the pads reach
every final message. -/
theorem final_step [CharP B 2] (S : Placement G) (κ : Coins B G) (hx : ∏ k, κ.x₀ k ≠ 0) :
    range (fold₁ κ ∘ₗ fold₀ κ).dualMap ⊓ (range (P S)).dualAnnihilator ≤ ⊥ := by
  rintro _ ⟨⟨χ, rfl⟩, hann⟩
  have hχ : χ = 0 := by
    refine LinearMap.ext fun t => ?_
    have ht : t ∈ (range (P S)).map ((foldN κ.level₁.x : Mid B G →ₗ[B] Final B G) ∘ₗ
        (foldN κ.x₀ : Words B G →ₗ[B] Mid B G)) := by
      rw [map_fold_range_P S κ.x₀ hx]
      exact Submodule.mem_top
    obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := ht
    exact (mem_dualAnnihilator _).mp hann (P S p) ⟨p, rfl⟩
  rw [hχ, map_zero]
  exact zero_mem _

end PQZcash.Hinoki.ZK.LayoutS

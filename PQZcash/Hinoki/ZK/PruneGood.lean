module

public import PQZcash.Hinoki.ZK.GoodS
public import PQZcash.Hinoki.ZK.PruneGen

@[expose] public section

/-!
# Coverage of the placement S from the public predicate with pruned singles

`GoodSPruned` is the public predicate of the placement S: the predicate that the public check
of the prover implies (`Prune.goodSPruned_of_goodCheckPruned`). Its parts are the predicates
`H0'` to `H3` of `GoodS.lean` on the coins of level 0, and `Level.Good` at level 1 for the
singles whose value functional is not an opened column of level 1 (`Prune.prune`). This file
proves that under `GoodSPruned` the pads of the placement S cover the data against the pins
and the later disclosures, with all the singles disclosed, the dropped ones too.

The statements here are exact and algebraic. They do not say how often the predicate holds,
and they are not zero-knowledge statements.

## Why the dropped singles need no pad

A dropped single is still disclosed. Its functional is a combination of the opened lanes of
one column of level 1 on every table, so it is in the span `Level.Gen` of the generators without
it (`Prune.gen_prune`). `Level.level_peel` reads the singles only through that span, so the
step of Theorem S at level 1 holds as before (`level₁_step_pruned`). Level 0 does not read the
singles of level 1 except through the same span (`LayoutS.Level0Forced`), and is proved from
`H0'` to `H3` as before.

## Results

* `level₁_step_pruned`: the step of the peeling at level 1, from `Level.Good` for the pruned
  singles: a generator of level 1 on the folded words that vanishes on the pads is a
  functional of the final message.
* `coversSPruned`: `GoodSPruned` implies `Covers`.
-/

namespace PQZcash.Hinoki.ZK.Prune

open LinearMap Module Submodule Fold Peel Level Disclosures LayoutS

variable {B : Type*} [Field B] {G : Geometry} {ι : Type*}

/-- The public predicate with pruned singles, for the placement `S`, the coins `κ` and the
extended weights `ℓ'`: `H0'`, `H1`, `H2`, `H3` for level 0, and `Level.Good` for level 1 on the
singles whose value functional is not an opened column of level 1, `prune κ.column₁ (singles₁ κ)`.
It is the predicate that the public check `Prune.goodCheckPruned` implies. -/
def GoodSPruned (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Prop :=
  H0' κ ∧ H1 κ ∧ H2 S κ ∧ H3 κ ∧
    Good (lowFinal S) κ.column₁ κ.level₁ (weight₁ κ ℓ') (prune κ.column₁ (singles₁ κ))

/-- **The step of Theorem S at level 1, from `Level.Good` for the pruned singles.** A
generator of level 1 on the folded words, with all the singles `singles₁ κ`, that vanishes on
the pads which fold, at level 0, to a message supported off the block-pad blocks and, at
level 1, to zero, is a functional of the final message. The hypothesis `h₁` is `Level.Good`
for the singles whose value functional is not an opened column. -/
theorem level₁_step_pruned [CharP B 2] (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (hx : ∏ k, κ.x₀ k ≠ 0)
    (h₁ : Good (lowFinal S) κ.column₁ κ.level₁ (weight₁ κ ℓ') (prune κ.column₁ (singles₁ κ))) :
    (Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ)).map (fold₀ κ).dualMap ⊓
        (range (P S) ⊓ (cube (lowFinal S) G.lanes₁ ⊓ ker (fold₁ κ)).comap (fold₀ κ)).dualAnnihilator
      ≤ range (fold₁ κ ∘ₗ fold₀ κ).dualMap := by
  rintro _ ⟨⟨ψ, hψ, rfl⟩, hann⟩
  have hψann : ψ ∈ (cube (lowFinal S) G.lanes₁ ⊓ ker (foldN κ.level₁.x)).dualAnnihilator := by
    refine (mem_dualAnnihilator _).mpr fun u hu => ?_
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := cube_lowFinal_le_map_range_P S κ.x₀ hx hu.1
    have hmem : P S p ∈ range (P S) ⊓
        (cube (lowFinal S) G.lanes₁ ⊓ ker (fold₁ κ)).comap (fold₀ κ) := by
      refine ⟨⟨p, rfl⟩, ?_⟩
      change foldN κ.x₀ (P S p) ∈ cube (lowFinal S) G.lanes₁ ⊓ ker (fold₁ κ)
      rw [hp]
      exact hu
    have h0 := (mem_dualAnnihilator _).mp hann _ hmem
    rw [← hp]
    exact h0
  -- `M` is given: inferred from `lowFinal S`, its instances cost a timeout.
  obtain ⟨χ, rfl⟩ := level_peel_prune (M := Final B G) (lowFinal S) κ.column₁ κ.level₁ _ _
    (singles₁_finite κ) h₁
    ⟨hψ, hψann⟩
  exact ⟨χ, rfl⟩

/-- **Coverage of the placement S from the public predicate with pruned singles.** If
`GoodSPruned` holds for the coins `κ` and the extended weights of `ℓ`, the pads cover the data
against the pins and the later disclosures. The disclosures are those of the opening (`J`
and `Lmap`): every single is disclosed, the pruned ones too. This is exact and conditional on
`GoodSPruned`. It does not say how often `GoodSPruned` holds, and it is not a zero-knowledge
statement. -/
theorem coversSPruned [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (h : GoodSPruned S κ (D.extend ℓ)) :
    Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ))) := by
  have hx : ∏ k, κ.x₀ k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => (h.1.1 k).1
  have h₀ : Level0Forced S κ (D.extend ℓ) := level0Forced_extend D κ ℓ h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have h₁ := h.2.2.2.2
  refine covers_prod_of_peeling (D.extend ℓ) (D.extend_comp_E ℓ) (D.extend_comp_P ℓ) 3
    (fun t => match t with
      | 0 => rowSpace κ (D.extend ℓ)
      | 1 => (Gen κ.column₁ κ.level₁ (weight₁ κ (D.extend ℓ)) (singles₁ κ)).map (fold₀ κ).dualMap
      | 2 => range (fold₁ κ ∘ₗ fold₀ κ).dualMap
      | _ => ⊥)
    (fun t => match t with
      | 0 => cubeWords S
      | 1 => range (P S) ⊓ (cube (lowFinal S) G.lanes₁ ⊓ ker (fold₁ κ)).comap (fold₀ κ)
      | _ => range (P S))
    (range_dualMap_J_le κ _) (range_dualMap_Lmap_le κ _) ?_ ?_ bot_le
  · intro t ht
    match t, ht with
    | 0, _ => exact cubeWords_le_range_P S
    | 1, _ => exact inf_le_left
    | 2, _ => exact le_rfl
    | t + 3, ht => exact absurd ht (by omega)
  · intro t ht
    match t, ht with
    | 0, _ => exact h₀
    | 1, _ => exact (level₁_step_pruned S κ _ hx h₁).trans le_sup_left
    | 2, _ => exact (final_step S κ hx).trans bot_le
    | t + 3, ht => exact absurd ht (by omega)

end PQZcash.Hinoki.ZK.Prune

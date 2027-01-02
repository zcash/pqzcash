module

public import PQZcash.Hinoki.ZK.Level0
public import PQZcash.Hinoki.ZK.RecoveryS

@[expose] public section

/-!
# Level 0 of the placement S is forced by public checks

The coverage of the placement S (`Prune.coversSPruned`, `PruneGood.lean`) uses `Level0Forced`
(`CoversS.lean`), a statement about all disclosed functionals. This file proves `Level0Forced`
from four public predicates on the coins, the note's H0 to H3 (notes/coverage.md, section 4.3).
So every part of the public predicate `Prune.GoodSPruned` is a check on public data: the coins
and, in its part for level 1, the query weights.

## The predicates

They are the predicates of `Level0.lean` for the level `level₀ κ`, the binding points as the
batched vectors (`pinBatch`), the opened columns of level 0, and the messages of level 1 supported
on the cube blocks (`cubeMid`).

* `H0'`: every fold challenge of level 0 and every scalar that multiplies its weights is
  nonzero, and so is the scalar of the weights in the batch at the switch.
* `H0`: every fold challenge and every batching scalar of the opening is nonzero. It implies
  `H0'` (`H0.h0'`). The coverage argument uses `H0'` only.
* `H1`: `δ ≠ 0` for every batched vector at every round of level 0 after it was batched.
* `H2`: at every round of level 0 the distinct upper functionals of the opened lanes and DEEP
  points, and those of all batched vectors, are linearly independent on the cube.
* `H3`: level 0 has a round, and the linear system `Level0.Link` on the scalars of the sumcheck
  coefficients has no solution besides the claim update.

None of them mentions the query weights. `Prune.GoodSPruned` adds `Level.Good` for level 1,
which does: the note's H4 with equal upper functionals grouped, on the singles whose value
functional is not an opened column of level 1.

The coins are those of `Disclosures.Coins`: the batching scalars of the binding points
(`pcs/beep/mod.rs:773-782` at `aebabca8`) and the challenges and scalars of the rounds
(`:796-857`). The Rust tests fewer coins than `H0'`: at `aebabca8` only the challenge of the first
fold (`:839-841`), and at common `a71b2fe4` the four fold challenges of level 0 (`:1446`). It
tests no batching scalar and no coin of level 1. The designed prover rejects every zero coin of
`H0` (`CompactS.zeroBad`). How often the predicates hold is not addressed in this file.

## What is proved

* `level0Forced_of_h`: H0 to H3 imply `Level0Forced`, for all weights that vanish on the cube.
* `Level0ForcedRel`, `level0ForcedRel_of_h`: H0 to H3 imply the same conclusion for every
  disclosed functional that vanishes on the cube words **that fold to zero**, a weaker premise.
  It is the condition of coverage with the whole message of level 1 in the view
  (`FoldedCover.lean`). `Level0ForcedRel.level0Forced`: it implies `Level0Forced`, and
  `level0Forced_of_h` is proved that way: one proof for the two.
* `level0Forced_extend`, `level0ForcedRel_extend`: so they imply them for the extended weights
  of every query.

These are exact algebraic statements. They do not say how often the predicates hold for
honest coins, and they are not zero-knowledge statements.
-/

namespace PQZcash.Hinoki.ZK.Level

open LinearMap Module Submodule Fold Peel

variable {B M ι : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- What the rounds of a level disclose lies in the span of its generators. -/
theorem mem_Gen_of_mem_foldRows (ρ : ι → Dual B M) : ∀ {L : ℕ} {deep : Fin L → ℕ}
    (c : Coins B M L deep) (h : Dual B (Tab L M)) (S : Set (Point B M L))
    {φ : Dual B (Tab L M)}, φ ∈ foldRows c h → φ ∈ Gen ρ c h S
  | 0, _, _, _, _, _, _ => Submodule.mem_top
  | L + 1, _, c, h, S, φ, hφ => by
      rcases List.mem_append.mp hφ with hφ | hφ
      · refine mem_sup_left (subset_span ?_)
        rcases List.mem_append.mp hφ with hφ | hφ
        · obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp hφ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨(m, 0), rfl⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨(m, 1), rfl⟩))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · obtain ⟨φ', hφ', rfl⟩ := List.mem_map.mp hφ
        exact mem_sup_right (mem_map_of_mem (mem_Gen_of_mem_foldRows ρ c.tail _ _ hφ'))

/-- Every functional of the folded table is a generator of the level. -/
theorem comp_foldN_mem_Gen (ρ : ι → Dual B M) : ∀ {L : ℕ} {deep : Fin L → ℕ}
    (c : Coins B M L deep) (h : Dual B (Tab L M)) (S : Set (Point B M L)) (ψ : Dual B M),
    ψ ∘ₗ foldN c.x ∈ Gen ρ c h S
  | 0, _, _, _, _, _ => Submodule.mem_top
  | L + 1, _, c, h, S, ψ => by
      rw [foldN_eq_comp_fold1, ← LinearMap.comp_assoc]
      exact mem_sup_right (mem_map_of_mem (comp_foldN_mem_Gen ρ c.tail _ _ ψ))

end PQZcash.Hinoki.ZK.Level

namespace PQZcash.Hinoki.ZK.LayoutS

open LinearMap Module Submodule Fold Peel Level Disclosures

variable {B : Type*} [Field B] {G : Geometry} {ι : Type*}

/-! ## The cube as tables -/

/-- The final vectors supported on the cube blocks. -/
def cubeFinal (S : Placement G) : Submodule B (Final B G) where
  carrier := {t | ∀ s : Fin S.homeBlocks ⊕ Fin S.laneBlocks ⊕ Fin S.blockBlocks,
    t (S.blk (.inr s)) = 0}
  zero_mem' _ := rfl
  add_mem' hv hw s := by
    change _ + _ = (0 : B)
    rw [hv s, hw s, add_zero]
  smul_mem' a _ hv s := by
    change a * _ = (0 : B)
    rw [hv s, mul_zero]

/-- The messages of level 1 supported on the cube blocks: the values of the cube tables. -/
def cubeMid (S : Placement G) : Submodule B (Mid B G) := cube (cubeFinal S) G.lanes₁

/-- The words supported on the cube blocks are the tables with entries in `cubeMid`. -/
theorem cubeWords_eq (S : Placement G) :
    cubeWords (B := B) S = cube (cubeMid S) G.lanes₀ := by
  ext v
  constructor
  · intro hv
    exact Submodule.mem_pi.mpr fun j _ => Submodule.mem_pi.mpr fun j' _ s => hv j j' s
  · intro hv j j' s
    exact Submodule.mem_pi.mp (Submodule.mem_pi.mp hv j trivial) j' trivial s

/-! ## The public predicates of level 0 -/

/-- The binding points as the vectors batched before the first round: their scalars are the
`pinCoeff`, and all are fresh. -/
def pinBatch (κ : Coins B G) : Level0.Batch B (Mid B G) G.lanes₀ where
  Q := Fin G.pins
  pt := fun i => (κ.pinDir i, evalPt (κ.pinMid i))
  wt := κ.pinCoeff
  link := fun _ => 0
  fresh := fun _ => True

/-- The opened positions of level 0, as functionals of a message of level 1. -/
def rho₀ (κ : Coins B G) : Fin G.queries₀ → Dual B (Mid B G) := fun a => evalPt (κ.column₀ a)

/-- The part of the note's H0 that level 0 needs: the fold challenges of level 0 and the scalars
that multiply its weights are nonzero, and so is the scalar of the weights at the switch. -/
def H0' (κ : Coins B G) : Prop := Level0.Nonzero (level₀ κ) ∧ κ.switchScale ≠ 0

/-- The note's H0 in full: no fold challenge and no batching scalar of the opening is zero. The
fold challenges are those of the rounds of both levels. The batching scalars are those of the
first batch, of each round of both levels, and of the batch at the switch. The binding points,
the DEEP points and the opened positions are not tested. This is the test of the designed
prover; the Rust at common `a71b2fe4` rejects a zero only among the four fold challenges of
level 0 (`pcs/beep/mod.rs:1446`). -/
structure H0 (κ : Coins B G) : Prop where
  /-- The first batch: the scalars of the claim and of each binding point. -/
  pin : κ.pinScale ≠ 0 ∧ ∀ i, κ.pinCoeff i ≠ 0
  /-- A round of level 0: its fold challenge, the scalar of the weights and the scalar of each
  DEEP point. -/
  fold₀ : ∀ k, κ.x₀ k ≠ 0 ∧ κ.scale₀ k ≠ 0 ∧ ∀ m, κ.coeff₀ k m ≠ 0
  /-- The batch at the switch: the scalars of the claim, of each binding point and of each
  opened column of level 0. -/
  switch : κ.switchScale ≠ 0 ∧ (∀ i, κ.switchCoeff i ≠ 0) ∧ ∀ a, κ.columnCoeff a ≠ 0
  /-- A round of level 1, as `fold₀`. -/
  fold₁ : ∀ k, κ.level₁.x k ≠ 0 ∧ κ.level₁.scale k ≠ 0 ∧ ∀ m, κ.level₁.coeff k m ≠ 0

/-- `H0` implies `H0'`, its part that the step of level 0 uses. -/
theorem H0.h0' {κ : Coins B G} (h : H0 κ) : H0' κ :=
  ⟨fun k => ⟨(h.fold₀ k).1, (h.fold₀ k).2.1⟩, h.switch.1⟩

/-- The note's H1 at level 0: `Fold.delta ≠ 0` for every binding point and DEEP point of
level 0, at every round of level 0 after it was batched. -/
def H1 (κ : Coins B G) : Prop := Level0.DeltaNonzero (level₀ κ) (pinBatch κ)

/-- The note's H2: at every round of level 0 the distinct upper functionals of the opened lanes
and of the DEEP points, and the upper functionals of the binding points and of the earlier DEEP
points, are linearly independent on the cube tables. Functionals are grouped when they are
equal on the whole table, not only on the cube. -/
def H2 (S : Placement G) (κ : Coins B G) : Prop :=
  Level0.Indep (cubeMid S) (rho₀ κ) (level₀ κ) (pinBatch κ)

/-- The note's H3 as a rank condition: level 0 has a round, and the system `Level0.Link` of
level 0 has no solution besides the claim update. -/
def H3 (κ : Coins B G) : Prop := 0 < G.lanes₀ ∧ Level0.Rigid (level₀ κ) (pinBatch κ)

/-! ## Level 0 is forced -/

/-- The functionals left after level 0 are generators of level 1. Uses that the scalar of the
weights at the switch is nonzero. -/
theorem out_le_Gen (κ : Coins B G) (ℓ' : Dual B (Words B G)) (h0 : 0 < G.lanes₀)
    (hs : κ.switchScale ≠ 0) :
    Level0.Out (rho₀ κ) (endWeight (level₀ κ) (weight₀ κ ℓ')) (level₀ κ) (pinBatch κ) ≤
      Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ) := by
  refine (Level0.out_le _ _ _ _ h0).trans (span_le.mpr ?_)
  have hrow : ∀ a, evalPt (κ.column₀ a) ∈ Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ) :=
    fun a => evalPt_mem_Gen _ _ _ _ _ (Or.inl (Or.inr ⟨a, rfl⟩))
  have hpin : ∀ i, evalPt (κ.switchPin i) ∈ Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ) :=
    fun i => evalPt_mem_Gen _ _ _ _ _ (Or.inl (Or.inl ⟨i, rfl⟩))
  rintro ψ ((hψ | ⟨a, rfl⟩) | ⟨k, m, hk, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hψ]
    have h : endWeight (level₀ κ) (weight₀ κ ℓ') = κ.switchScale⁻¹ • (weight₁ κ ℓ' -
        ∑ i, κ.switchCoeff i • evalPt (κ.switchPin i) -
        ∑ a, κ.columnCoeff a • evalPt (κ.column₀ a)) := by
      have e : weight₁ κ ℓ' - ∑ i, κ.switchCoeff i • evalPt (κ.switchPin i) -
          ∑ a, κ.columnCoeff a • evalPt (κ.column₀ a) =
          κ.switchScale • endWeight (level₀ κ) (weight₀ κ ℓ') := by
        rw [weight₁]
        abel
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [h]
    exact smul_mem _ _ (sub_mem (sub_mem (weight_mem_Gen _ _ _ _)
      (sum_mem fun i _ => smul_mem _ _ (hpin i))) (sum_mem fun a _ => smul_mem _ _ (hrow a)))
  · exact hrow a
  · exact evalPt_mem_Gen _ _ _ _ _ (Or.inr ⟨k, m, hk, rfl⟩)

/-- Every disclosed functional is a combination of the binding points and of the rows of
level 0, plus a generator of level 1 on the folded words. -/
theorem rowSpace_le (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    rowSpace κ ℓ' ≤
      (span B (Set.range fun q => evalPt ((pinBatch κ).pt q)) ⊔
          Level0.rows (rho₀ κ) (level₀ κ) (weight₀ κ ℓ')) ⊔
        (Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ)).map (fold₀ κ).dualMap := by
  refine span_le.mpr ?_
  rintro φ (⟨i, rfl⟩ | hφ)
  · exact mem_sup_left (mem_sup_left (subset_span ⟨i, rfl⟩))
  · rcases (mem_laterRows κ ℓ').mp hφ with hφ | hφ | hφ | hφ | hφ | hφ
    · exact mem_sup_left (mem_sup_right (subset_span (Or.inl hφ)))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
      exact mem_sup_right (mem_map_of_mem
        (evalPt_mem_Gen _ _ _ _ _ (Or.inl (Or.inl ⟨i, rfl⟩))))
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hφ
      obtain ⟨lam, -, rfl⟩ := List.mem_map.mp ha
      exact mem_sup_left (mem_sup_right (subset_span (Or.inr ⟨(a, lam), rfl⟩)))
    · obtain ⟨φ', hφ', rfl⟩ := List.mem_map.mp hφ
      exact mem_sup_right (mem_map_of_mem (mem_Gen_of_mem_foldRows _ _ _ _ hφ'))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
      exact mem_sup_right
        ⟨_, comp_foldN_mem_Gen κ.column₁ κ.level₁ _ _ (LinearMap.proj i), rfl⟩
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hφ
      obtain ⟨lam, -, rfl⟩ := List.mem_map.mp ha
      exact mem_sup_right (mem_map_of_mem (openColumn_mem_Gen _ _ _ _ a lam))

/-- **The general-position condition on level 0 for folded coverage** ((G0) of
`notes/second-tree-salt.md`, in rank form): a disclosed functional that vanishes on the cube
words **that the folds of level 0 send to zero** is a multiple of the extended weights `ℓ'`
plus a generator of level 1 on the folded words. It is `Level0Forced` with a weaker premise on
the functional, so it is the stronger statement (`Level0ForcedRel.level0Forced`). The four
public predicates of this file imply it (`level0ForcedRel_of_h`). -/
def Level0ForcedRel (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Prop :=
  rowSpace κ ℓ' ⊓ (cubeWords S ⊓ ker (fold₀ κ)).dualAnnihilator ≤
    (Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ)).map (fold₀ κ).dualMap ⊔ span B {ℓ'}

/-- The relative condition implies `Level0Forced`: a functional that vanishes on the cube
vanishes on the cube words that fold to zero. -/
theorem Level0ForcedRel.level0Forced {S : Placement G} {κ : Coins B G}
    {ℓ' : Dual B (Words B G)} (h : Level0ForcedRel S κ ℓ') : Level0Forced S κ ℓ' :=
  (inf_le_inf_left _ (dualAnnihilator_anti inf_le_left)).trans h

/-- **Level 0 is forced onto the claim, relative to the cube words that fold to zero.** Under
the public predicates `H0'`, `H1`, `H2` and `H3`, a disclosed functional that vanishes on the
cube words that fold to zero is a multiple of the weights `ℓ'` plus a generator of level 1 on
the folded words. The only hypothesis on `ℓ'` is that it vanishes on the cube.

`Level0.forced` is stated for the cube tables that fold to zero, and the part of the functional
that comes from level 1 vanishes on every word that folds to zero. `level0Forced_of_h` is the
consequence for the functionals that vanish on the whole cube. The predicates are those of
coverage without the folded message; nothing is added. -/
theorem level0ForcedRel_of_h [CharP B 2] (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (hℓ : ℓ' ∈ (cubeWords S).dualAnnihilator) (h0 : H0' κ)
    (h1 : H1 κ) (h2 : H2 S κ) (h3 : H3 κ) : Level0ForcedRel S κ ℓ' := by
  rintro φ ⟨hφ, hann⟩
  obtain ⟨u, hu, τ, hτ, rfl⟩ := mem_sup.mp (rowSpace_le κ ℓ' hφ)
  obtain ⟨ψ, hψ, rfl⟩ := hτ
  have hlam : κ.pinScale • ℓ' ∈ (cube (cubeMid S) G.lanes₀).dualAnnihilator := by
    rw [← cubeWords_eq]
    exact smul_mem _ _ hℓ
  -- The part from level 0 vanishes on the cube tables that the level folds to zero.
  have hu' : u ∈ (cube (cubeMid S) G.lanes₀ ⊓ ker (foldN (level₀ κ).x)).dualAnnihilator := by
    refine (mem_dualAnnihilator _).mpr fun y hy => ?_
    have hy1 : y ∈ cubeWords S := by
      rw [cubeWords_eq]
      exact hy.1
    have hy2 : fold₀ κ y = 0 := LinearMap.mem_ker.mp hy.2
    have h := (mem_dualAnnihilator _).mp hann y ⟨hy1, LinearMap.mem_ker.mpr hy2⟩
    rwa [LinearMap.add_apply, LinearMap.dualMap_apply, hy2, map_zero, add_zero] at h
  have hforced := Level0.forced (cubeMid S) (rho₀ κ) (level₀ κ) (pinBatch κ) (κ.pinScale • ℓ')
    hlam h0.1 h1 h2 h3.2 (fun _ => trivial) ⟨hu, hu'⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_sup.mp hforced
  obtain ⟨χ, hχ, rfl⟩ := hv
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
  have hχ' := out_le_Gen κ ℓ' h3.1 h0.2 hχ
  rw [add_right_comm]
  refine add_mem (mem_sup_left (add_mem (mem_map_of_mem hχ') (mem_map_of_mem hψ)))
    (mem_sup_right ?_)
  rw [smul_smul]
  exact smul_mem _ _ (mem_span_singleton_self ℓ')

/-- **Level 0 is forced onto the claim (the note's Lemma L with its peeling).** Under the
public predicates `H0'`, `H1`, `H2` and `H3`, a disclosed functional that vanishes on the cube
is a multiple of the weights `ℓ'` plus a generator of level 1 on the folded words. The only
hypothesis on `ℓ'` is that it vanishes on the cube. It is `level0ForcedRel_of_h` for the
functionals that vanish on the whole cube. -/
theorem level0Forced_of_h [CharP B 2] (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (hℓ : ℓ' ∈ (cubeWords S).dualAnnihilator) (h0 : H0' κ)
    (h1 : H1 κ) (h2 : H2 S κ) (h3 : H3 κ) : Level0Forced S κ ℓ' :=
  (level0ForcedRel_of_h S κ ℓ' hℓ h0 h1 h2 h3).level0Forced

/-- `level0Forced_of_h` for the extended weights of a data layout, which vanish on the cube. So
the step at level 0 does not depend on the query weights `ℓ`. -/
theorem level0Forced_extend [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B)) (h0 : H0' κ) (h1 : H1 κ)
    (h2 : H2 S κ) (h3 : H3 κ) : Level0Forced S κ (D.extend ℓ) :=
  level0Forced_of_h S κ _
    ((mem_dualAnnihilator _).mpr fun _ hv => D.extend_apply_of_mem_cubeWords ℓ hv) h0 h1 h2 h3

/-- `level0ForcedRel_of_h` for the extended weights of a data layout, which vanish on the cube.
So the condition does not depend on the query weights `ℓ`. -/
theorem level0ForcedRel_extend [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B)) (h0 : H0' κ) (h1 : H1 κ)
    (h2 : H2 S κ) (h3 : H3 κ) : Level0ForcedRel S κ (D.extend ℓ) :=
  level0ForcedRel_of_h S κ _
    ((mem_dualAnnihilator _).mpr fun _ hv => D.extend_apply_of_mem_cubeWords ℓ hv) h0 h1 h2 h3

end PQZcash.Hinoki.ZK.LayoutS

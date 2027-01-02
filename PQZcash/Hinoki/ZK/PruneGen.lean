module

public import PQZcash.Hinoki.ZK.CoinFreeTensor

@[expose] public section

/-!
# Singles whose value functional is an opened column add no generator

A single of a level is a tensor point `(a, ψ)`. This file proves that the span `Level.Gen` of
the generators of a level is the same with and without the singles whose value functional `ψ`
is one of the opened columns `ρ i`, equal as functionals of all the values. So the conclusion of
`Level.level_peel` holds for all the singles when `Level.Good` holds for the others only.

This is why the public predicate `Prune.GoodSPruned` asks `Level.Good` at level 1 only for
the singles that are left. The statement is exact and algebraic. It says nothing about how
often a predicate holds.

## The rule

`prune ρ S` keeps the singles `p` of `S` with `p.2 ∉ Set.range ρ`. The comparison is equality
of functionals on all the values, not on the values that the pads reach.

## Why the generators are the same

* The functional of a single `(a, ρ i)` is a combination of the opened lanes of column `i`
  (`evalPt_mem_span_openColumn`). It is equal to one lane only when its lane weights are a unit
  vector, which is the case that `Level.uppers` groups already.
* The single without its lowest bit has the same value functional, so the same holds at every
  later round.
* A single that is carried only because of a pruned single has the upper functional of that
  single, hence its value functional (`snd_eq_of_evalPt_eq`), and is pruned too.

## Results

* `gen_eq_of_subset`: `Gen ρ c h S' = Gen ρ c h S` when `S' ⊆ S` and every single of `S` that
  is not in `S'` has a column as its value functional.
* `gen_prune`: `Gen ρ c h (prune ρ S) = Gen ρ c h S`.
* `level_peel_prune`: the conclusion of `Level.level_peel` for `S`, from `Good` for
  `prune ρ S`.
-/

namespace PQZcash.Hinoki.ZK.Prune

open LinearMap Module Submodule Fold Peel Level NovelRows GoodProb CoinFreeBound

variable {B M ι : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- The singles of `S` whose value functional is not one of the columns `ρ`, as functionals of
all the values. -/
def prune (ρ : ι → Dual B M) {L : ℕ} (S : Set (Point B M L)) : Set (Point B M L) :=
  {p | p ∈ S ∧ p.2 ∉ Set.range ρ}

/-- Pruning keeps only singles of `S`. So whatever holds for subsets of `S` (finiteness, a
count, independence of the weights) holds for the pruned singles. -/
theorem prune_subset (ρ : ι → Dual B M) {L : ℕ} (S : Set (Point B M L)) : prune ρ S ⊆ S :=
  fun _ hp => hp.1

/-- The functional of a tensor point is a combination of the lanes of its value functional. -/
theorem evalPt_mem_span_openColumn {L : ℕ} (p : Point B M L) :
    evalPt p ∈ span B (Set.range fun lam : Fin L → Fin 2 => openColumn p.2 lam) := by
  rw [evalPt, tens_eq_tensFn, tensFn]
  exact sum_mem fun lam _ => smul_mem _ _ (subset_span ⟨lam, rfl⟩)

/-- On the table with one value on the lane of index `0` and zero on the others, the
functional of a tensor point is its value functional. -/
theorem evalPt_single_zero {L : ℕ} (p : Point B M L) (m : M) :
    evalPt p (Pi.single (fun _ => 0) m : Tab L M) = p.2 m := by
  rw [evalPt, tens_apply, Finset.sum_eq_single (fun _ => 0)
    (fun lam _ h => by rw [Pi.single_eq_of_ne h, map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  simp [laneWeight]

/-- Two tensor points with the same functional have the same value functional. -/
theorem snd_eq_of_evalPt_eq {L : ℕ} {p p' : Point B M L} (h : evalPt p = evalPt p') :
    p.2 = p'.2 :=
  LinearMap.ext fun m => by rw [← evalPt_single_zero p m, ← evalPt_single_zero p' m, h]

/-- **The generators of a level are the same without the singles whose value functional is an
opened column.** Let `S' ⊆ S`, and let every single of `S` that is not in `S'` have one of the
columns `ρ` as its value functional. Then `Gen ρ c h S' = Gen ρ c h S`. -/
theorem gen_eq_of_subset (ρ : ι → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (h : Dual B (Tab L M))
      {S' S : Set (Point B M L)}, S' ⊆ S → (∀ p ∈ S, p ∉ S' → p.2 ∈ Set.range ρ) →
      Gen ρ c h S' = Gen ρ c h S
  | 0, _, _, _, _, _, _, _ => rfl
  | L + 1, _, c, h, S', S, hsub, hpr => by
    have hnext : Gen ρ c.tail (stepWeight c h) (nextSingles c S') =
        Gen ρ c.tail (stepWeight c h) (nextSingles c S) := by
      refine gen_eq_of_subset ρ c.tail _ (nextSingles_mono c hsub) ?_
      rintro q (hq | ⟨p, ⟨hpS, hcar⟩, rfl⟩) hq'
      · exact absurd (Or.inl hq) hq'
      · by_cases hp' : p ∈ S'
        · rcases hcar with h0 | ⟨p₁, hp₁, he, hne⟩
          · exact absurd (Or.inr ⟨p, ⟨hp', Or.inl h0⟩, rfl⟩) hq'
          · by_cases hp₁' : p₁ ∈ S'
            · exact absurd (Or.inr ⟨p, ⟨hp', Or.inr ⟨p₁, hp₁', he, hne⟩⟩, rfl⟩) hq'
            · have e : p₁.2 = p.2 := snd_eq_of_evalPt_eq (p := tailPt p₁) (p' := tailPt p) he
              have h1 := hpr p₁ hp₁ hp₁'
              rw [e] at h1
              exact h1
        · exact hpr p hpS hp'
    have hspan : span B (roundGens ρ c h S') = span B (roundGens ρ c h S) := by
      refine le_antisymm (span_mono (Set.union_subset_union_left _
        (Set.union_subset_union_right _ (Set.image_mono hsub)))) (span_le.mpr ?_)
      rintro φ (((hφ | hφ) | ⟨p, hp, rfl⟩) | hφ)
      · exact subset_span (Or.inl (Or.inl (Or.inl hφ)))
      · exact subset_span (Or.inl (Or.inl (Or.inr hφ)))
      · by_cases hp' : p ∈ S'
        · exact subset_span (Or.inl (Or.inr ⟨p, hp', rfl⟩))
        · obtain ⟨i, hi⟩ := hpr p hp hp'
          have h1 := evalPt_mem_span_openColumn p
          rw [← hi] at h1
          refine span_mono ?_ h1
          rintro _ ⟨lam, rfl⟩
          exact Or.inl (Or.inl (Or.inl ⟨(i, lam), rfl⟩))
      · exact subset_span (Or.inr hφ)
    change span B (roundGens ρ c h S') ⊔ _ = span B (roundGens ρ c h S) ⊔ _
    rw [hspan, hnext]

/-- **Pruning does not change the generators of a level.** -/
theorem gen_prune (ρ : ι → Dual B M) {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Dual B (Tab L M)) (S : Set (Point B M L)) :
    Gen ρ c h (prune ρ S) = Gen ρ c h S :=
  gen_eq_of_subset ρ c h (prune_subset ρ S) fun _ hp hp' =>
    Classical.byContradiction fun hn => hp' ⟨hp, hn⟩

/-- **The peeling of a level from `Good` for the pruned singles.** If `Good` holds for the
singles of `S` whose value functional is not an opened column, a functional in the span of the
generators of the level with all the singles `S` that vanishes on the tables with entries in
`N` that fold to zero factors through the folds of the level. This is the conclusion of
`Level.level_peel` for `S`. -/
theorem level_peel_prune [CharP B 2] [Finite ι] (N : Submodule B M) (ρ : ι → Dual B M)
    {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (h : Dual B (Tab L M))
    (S : Set (Point B M L)) (hS : S.Finite) (hg : Good N ρ c h (prune ρ S)) :
    Gen ρ c h S ⊓ (cube N L ⊓ ker (foldN c.x)).dualAnnihilator ≤ range (foldN c.x).dualMap := by
  rw [← gen_prune ρ c h S]
  exact level_peel N ρ c h _ (hS.subset (prune_subset ρ S)) hg

end PQZcash.Hinoki.ZK.Prune

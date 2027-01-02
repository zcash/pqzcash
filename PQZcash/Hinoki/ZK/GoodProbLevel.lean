module

public import PQZcash.Hinoki.ZK.GoodProbFinal

@[expose] public section

/-!
# The test of level 1 passes when `Level.Good` holds

`level₁Check` is the second factor of the rank part of the check without pruning: the test
`GoodCheck.goodLevelCheck` of `Level.Good` at level 1 on all the singles. The public check
runs the same test on fewer singles (`Prune.level₁CheckPruned`).
`GoodCheck.good_of_goodLevelCheck` says that the test implies the predicate. This file proves
the converse, so that a bound on how often the test fails is a bound on how often
`Level.Good` fails. It is part of the
completeness of the retry policy and says nothing about hiding.

## Results

* `Good.mono`: `Level.Good` for a set of singles implies it for every subset.
* `goodLevelCheck_of_good`: the test passes when `Level.Good` holds for the singles of its
  list and the unit vectors of the test span `N`.
* `lowFinal_le_span`: the unit vectors `lowFinalUnits` span `lowFinal`.
* `level₁Check_of_good`: `level₁Check` passes when `Level.Good` holds at level 1 for a set
  that contains the singles of the list `singlesList`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle LinearMap Module Fold Peel Level Disclosures LayoutS GoodCheck RankCheck

/-! ## Fewer singles -/

section Mono

variable {B M ι : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- A single that is carried among the singles `S` is carried among more singles. -/
theorem carries_mono {L : ℕ} {x : B} {S S' : Set (Point B M (L + 1))} (h : S ⊆ S')
    {p : Point B M (L + 1)} (hp : Carries x S p) : Carries x S' p :=
  hp.imp id fun ⟨p', hp', he⟩ => ⟨p', h hp', he⟩

/-- Fewer singles give fewer singles at the next round. A step of `Good.mono`. -/
theorem nextSingles_mono {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    {S S' : Set (Point B M (L + 1))} (h : S ⊆ S') : nextSingles c S ⊆ nextSingles c S' := by
  rintro p (hp | ⟨p₀, ⟨hp₀, hc⟩, rfl⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨p₀, ⟨h hp₀, carries_mono h hc⟩, rfl⟩

/-- Fewer singles give fewer upper functionals. A step of `Good.mono`. -/
theorem uppers_mono (ρ : ι → Dual B M) {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (c : Coins B M (L + 1) deep) {S S' : Set (Point B M (L + 1))} (h : S ⊆ S') :
    uppers ρ c S ⊆ uppers ρ c S' := by
  rintro ψ (hψ | ⟨p, hp, rfl⟩)
  · exact Or.inl hψ
  · exact Or.inr ⟨p, h hp, rfl⟩

/-- **`Level.Good` for a set of singles implies it for every subset.** Fewer singles give
fewer upper functionals at every round, and fewer carried singles. -/
theorem Good.mono (N : Submodule B M) (ρ : ι → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (h : Dual B (Tab L M))
      {S S' : Set (Point B M L)}, S ⊆ S' → Good N ρ c h S' → Good N ρ c h S
  | 0, _, _, _, _, _, _, _ => trivial
  | L + 1, _, c, h, S, S', hS, hg => by
    rw [Good] at hg ⊢
    obtain ⟨hx, hs, hli, hrec⟩ := hg
    refine ⟨hx, hs, ?_, Good.mono N ρ c.tail _ (nextSingles_mono c hS) hrec⟩
    have hsub := uppers_mono ρ c hS
    have h1 := hli.comp (Sum.map (Set.inclusion hsub) _root_.id)
      (Function.Injective.sumMap (Set.inclusion_injective hsub) Function.injective_id)
    convert h1 using 1
    funext i
    rcases i with ψ | b <;> rfl

end Mono

/-! ## The converse of the test -/

section Test

variable {B M : Type*} [Field B] [DecidableEq B] [AddCommGroup M] [Module B M] {q : ℕ}

/-- The test `carries` is `Level.Carries` among the singles of the list, when `all` separates
the functionals of the values. -/
theorem carries_iff {L : ℕ} {all : List M} (hall : Sep B all) (x : B)
    (sl : List (Point B M (L + 1))) (p : Point B M (L + 1)) :
    carries (tabUnits L all) x sl p = true ↔ Carries x {p | p ∈ sl} p := by
  simp only [carries, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Carries]
  refine or_congr Iff.rfl ⟨fun ⟨p', hp', he, hne⟩ => ⟨p', hp', ?_, hne⟩,
    fun ⟨p', hp', he, hne⟩ => ⟨p', hp', by rw [he], hne⟩⟩
  simp only [rowOn] at he
  exact sep_tabUnits hall _ _ (List.map_inj_left.mp he)

/-- The list of the singles of the next round is `Level.nextSingles` of the list. -/
theorem nextList_eq {all : List M} (hall : Sep B all) {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (c : Coins B M (L + 1) deep) (sl : List (Point B M (L + 1))) :
    {p | p ∈ nextList all c sl} = nextSingles c {p | p ∈ sl} := by
  ext p
  constructor
  · intro hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨m, rfl⟩
    · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp₀
      exact Or.inr ⟨p₀, ⟨h1, (carries_iff hall _ _ _).mp h2⟩, rfl⟩
  · rintro (⟨m, rfl⟩ | ⟨p₀, ⟨h1, h2⟩, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨p₀, List.mem_filter.mpr ⟨h1, (carries_iff hall _ _ _).mpr h2⟩, rfl⟩)

/-- **The test of a level passes when `Level.Good` holds.** The converse of
`GoodCheck.good_of_goodLevelCheck`: let `all` separate the functionals of the values and let
the vectors `ns` of `N` span `N`. If `Good N ρ c h` holds for the singles of the list `sl`,
then `goodLevelCheck` passes. -/
theorem goodLevelCheck_of_good (N : Submodule B M) {all ns : List M} (hall : Sep B all)
    (hns : ∀ u ∈ ns, u ∈ N) (hspan : N ≤ Submodule.span B {u | u ∈ ns})
    (ρ : Fin q → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (h : Dual B (Tab L M))
      (sl : List (Point B M L)), Good N ρ c h {p | p ∈ sl} →
      goodLevelCheck all ns ρ c h sl = true
  | 0, _, _, _, _, _ => rfl
  | L + 1, _, c, h, sl, hg => by
    rw [Good] at hg
    obtain ⟨hx, hs, hli, hrec⟩ := hg
    simp only [goodLevelCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hx, hs⟩, ?_⟩, ?_⟩
    · refine check_of_indep (cube N L) (tabUnits_mem_cube N hns)
        (cube_le_span_tabUnits N hspan L) (uppers ρ c {p | p ∈ sl}) _ (fun ψ hψ => ?_)
        (halves h) [0, 1] (by decide) hli
      rcases List.mem_append.mp hψ with h1 | h1
      · exact Or.inl (mem_pairUppers_of_mem_pairUpperList ρ c h1)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        exact Or.inr ⟨p, hp, rfl⟩
    · refine goodLevelCheck_of_good N hall hns hspan ρ c.tail _ _ ?_
      rw [nextList_eq hall]
      exact hrec

end Test

/-! ## Level 1 of the check -/

section Level1

variable {B : Type*} [Field B] {G : Geometry} (S : Placement G)

/-- The final messages off the block-pad blocks are spanned by the unit vectors of the other
blocks. -/
theorem lowFinal_le_span [DecidableEq B] :
    lowFinal (B := B) S ≤ Submodule.span B {u | u ∈ lowFinalUnits (B := B) S} := by
  intro t ht
  rw [← Finset.univ_sum_single t]
  refine Submodule.sum_mem _ fun j _ => ?_
  have e : (Pi.single j (t j) : Final B G) = t j • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨x, rfl⟩ := S.blk.surjective j
  rcases x with i | i | i | i
  · rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
  · rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
  · rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
  · rw [ht i, Pi.single_zero]
    exact Submodule.zero_mem _

/-- **The test of level 1 passes when `Level.Good` holds at level 1.** For the values
`lowFinal S`, the opened columns, the coins and the weights of level 1, and a set `T` of singles
that contains those of the list `singlesList`. -/
theorem level₁Check_of_good [DecidableEq B] (κ : Coins B G) (ℓ' : Dual B (Words B G))
    (T : Set (Point B (Final B G) G.lanes₁)) (hT : ∀ p ∈ singlesList κ, p ∈ T)
    (h : Good (lowFinal S) κ.column₁ κ.level₁ (weight₁ κ ℓ') T) : level₁Check S κ ℓ' = true :=
  goodLevelCheck_of_good (lowFinal S) (sep_finalUnits _) (lowFinalUnits_mem S)
    (lowFinal_le_span S) κ.column₁ κ.level₁ _ _ (Good.mono _ _ _ _ (fun p hp => hT p hp) h)

end Level1

end PQZcash.Hinoki.ZK.GoodProb

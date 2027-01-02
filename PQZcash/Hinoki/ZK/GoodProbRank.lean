module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PQZcash.Hinoki.ZK.GoodProbScalarBound

@[expose] public section

/-!
# The rank part of the check without pruning, and the assembled bound

`GoodCheck.goodCheck`, the check without pruning, is `scalarCheck` and two rank tests:
`Level0.Indep` at every round of level 0 (hypothesis H2 of `notes/coverage.md`) and `Level.Good`
at level 1 on all the singles. The public check `Prune.goodCheckPruned` has the same first two parts
and the test of level 1 on fewer singles; `PruneComplete.lean` has the statements of this file for
it. `GoodProbScalarBound` bounds how often the scalar part fails. This file states how often the
whole check fails, given a bound on the rank part for the opened positions outside a set
`Struct`. This is completeness of the retry policy. The bound on the rank part is a hypothesis,
`hrank`: it is not proved here.

## Results

* `indep_extend_fail_prob_le`: **the bound for a family extended by functionals of one coin
  each.** Let `F` be linearly independent functionals, and let `ψ j t` be functionals that depend
  on the coin `t` of `j`, different coins for different `j`. If for every `j` and all other
  coins some vector is killed by `F` and by the other `ψ i`, and is a root of `t ↦ ψ j t` for at
  most `d` values of `t`, then the family `F`, `ψ j (f (coin j))` is dependent with probability
  at most `|P| d / |K|`.
* `indep_extend_fail_prob_le_of_finrank`: the same when the family has at most as many members
  as the dimension and no nonzero vector is a root of `t ↦ ψ j t` for more than `d` values.
* `goodCheck_eq`: `goodCheck = scalarCheck && rankCheck`.
* `goodCheck_fail_prob_le`: under the law `coinLaw` of the coins, the check fails with
  probability at most `Pr[Struct] + (scalarCount G + 2) / |B| + ε`, when the rank part fails
  with probability at most `ε` over the field coins for all positions outside `Struct`
  (`hrank`).
* `goodCheck_fail_pins_prob_le`: the same for one header, under `coinLawPins` with given binding
  points that differ and have product other than `1`, with `scalarCount G / |B|`. This is the
  form that the game uses, where the binding points are a function of the header.

## What is not proved

`hrank` for any `Struct` of small probability and a small `ε`. It is not known whether
`Struct = structLow` suffices: the Gate 1 measurement (`notes/coverage-general.md`) saw no other
pattern fail in a million honest attempts, which bounds the probability of the others and does
not exclude them.
`indep_extend_fail_prob_le` below is the bound meant for a proof of `hrank`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle LinearMap Module Fold Peel Level Disclosures LayoutS GoodCheck NovelCoins
open scoped ENNReal

/-! ## A family extended by functionals of one coin each -/

section Greedy

variable {K V σ R P : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype σ]
  [DecidableEq σ] [Fintype R] [Fintype P] [DecidableEq P]

/-- **The bound for a family extended by functionals of one coin each.** Let `F` be linearly
independent functionals. Let `ψ j t` be functionals, each read at the coin `coin j`, with
different coins for different `j`. Suppose that for every `j` and all coins `b` some vector `v`
is killed by `F` and by the other `ψ i` at `b`, and `ψ j t v = 0` for at most `d` values of `t`
(`hroom`). Then for uniform coins the family of `F` and the `ψ j` is linearly dependent with
probability at most `|P| d / |K|`. -/
theorem indep_extend_fail_prob_le (F : R → Module.Dual K V) (hF : LinearIndependent K F)
    (coin : P → σ) (hcoin : Function.Injective coin) (ψ : P → K → Module.Dual K V) (d : ℕ)
    (hroom : ∀ (j : P) (b : σ → K), ∃ v : V, (∀ r, F r v = 0) ∧
      (∀ i, i ≠ j → ψ i (b (coin i)) v = 0) ∧ {t : K | ψ j t v = 0}.ncard ≤ d) :
    (uniform (σ → K)).toOuterMeasure
        {f | ¬ LinearIndependent K (Sum.elim F fun j => ψ j (f (coin j)))} ≤
      ((Fintype.card P * d : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have hsub : {f : σ → K | ¬ LinearIndependent K (Sum.elim F fun j => ψ j (f (coin j)))} ⊆
      {f | ∃ j, ψ j (f (coin j)) ∈
        Submodule.span K (Set.range F ∪ (fun i => ψ i (f (coin i))) '' {i | i ≠ j})} :=
    fun f hf => exists_mem_span_of_not_linearIndependent F (fun j => ψ j (f (coin j))) hF hf
  refine (prob_mono _ hsub).trans ?_
  refine (prob_exists_le (ε := (Fintype.card K : ℝ≥0∞)⁻¹) _ _ (fun _ => d) fun j => ?_).trans_eq
    (by simp)
  refine coord_event_prob_le (coin j)
    (fun b s => ψ j s ∈
      Submodule.span K (Set.range F ∪ (fun i => ψ i (b (coin i))) '' {i | i ≠ j}))
    (fun b t s => ?_) d fun b => ?_
  · have e : (fun i => ψ i (Function.update b (coin j) t (coin i))) '' {i | i ≠ j} =
        (fun i => ψ i (b (coin i))) '' {i | i ≠ j} :=
      Set.image_congr fun i hi => by rw [Function.update_of_ne (hcoin.ne hi)]
    rw [e]
  · obtain ⟨v, hv1, hv2, hv3⟩ := hroom j b
    refine ncard_mem_span_le _ (ψ j) v ?_ hv3
    rintro φ (⟨r, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hv1 r
    · exact hv2 i hi

/-- **The bound from a count and a bound on roots.** As `indep_extend_fail_prob_le`, when the
family has at most as many members as the dimension of `V` (`hcount`) and, for every `j`, no
nonzero vector `v` has `ψ j t v = 0` for more than `d` values of `t` (`hroot`). -/
theorem indep_extend_fail_prob_le_of_finrank [FiniteDimensional K V] (F : R → Module.Dual K V)
    (hF : LinearIndependent K F) (coin : P → σ) (hcoin : Function.Injective coin)
    (ψ : P → K → Module.Dual K V) (d : ℕ)
    (hcount : Fintype.card R + Fintype.card P ≤ Module.finrank K V)
    (hroot : ∀ (j : P) (v : V), v ≠ 0 → {t : K | ψ j t v = 0}.ncard ≤ d) :
    (uniform (σ → K)).toOuterMeasure
        {f | ¬ LinearIndependent K (Sum.elim F fun j => ψ j (f (coin j)))} ≤
      ((Fintype.card P * d : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  refine indep_extend_fail_prob_le F hF coin hcoin ψ d fun j b => ?_
  -- The functionals other than `ψ j`, as one map into fewer coordinates than `V` has.
  let g : V →ₗ[K] (R ⊕ {i : P // i ≠ j} → K) :=
    LinearMap.pi (Sum.elim (fun r => F r) fun i => ψ i.1 (b (coin i.1)))
  have hlt : Module.finrank K (R ⊕ {i : P // i ≠ j} → K) < Module.finrank K V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    have := Fintype.card_subtype_lt (p := fun i : P => i ≠ j) (x := j) (by simp)
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  have hg : ∀ k, g v k = 0 := fun k => congrFun (LinearMap.mem_ker.mp hv) k
  exact ⟨v, fun r => hg (Sum.inl r), fun i hi => hg (Sum.inr ⟨i, hi⟩), hroot j v hv0⟩

end Greedy

/-! ## The check is its scalar part and its rank part -/

section Split

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry}

/-- The rank part of the check without pruning: the tests of `H2` at level 0 and of `Level.Good`
at level 1 on all the singles. -/
def rankCheck (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Bool :=
  indepLevelCheck (tabUnits G.lanes₁ (finalUnits G.finalWords))
      (tabUnits G.lanes₁ (cubeFinalUnits S)) (rho₀ κ) (level₀ κ) (pinBatch κ)
      (List.finRange G.pins) &&
    goodLevelCheck (finalUnits G.finalWords) (lowFinalUnits S) κ.column₁ κ.level₁ (weight₁ κ ℓ')
      (singlesList κ)

/-- Regrouping six Boolean conjuncts so that `goodCheck` splits as its scalar tests followed by
its two rank tests. Used only by `goodCheck_eq`. -/
theorem and_rearrange (a b c d e g : Bool) :
    (a && b && c && d && e && g) = (a && b && c && e && (d && g)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> rfl

/-- The check without pruning is its scalar part and its rank part. -/
theorem goodCheck_eq (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    goodCheck S κ ℓ' = (scalarCheck κ && rankCheck S κ ℓ') :=
  and_rearrange _ _ _ _ _ _

end Split

/-! ## The assembled bound -/

section Assembled

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2] (β : ℕ → B)
  {G : Geometry} (P₀ P₁ : ℕ) (h₀ : G.queries₀ ≤ P₀) (h₁ : G.queries₁ ≤ P₁)

/-- **Completeness of the check without pruning, given a bound on its rank part.** Let the
geometry have `n + 3` rounds at level 0, two different binding points and a DEEP point in the
first round. Let `Struct` be a set of opened positions, and let the rank part of the check fail with
probability at most `ε` over the field coins for all positions outside `Struct` (`hrank`). Then
under the law `coinLaw` of the coins of an honest opening the check fails with probability at
most `Pr[Struct] + (scalarCount G + 2) / |B| + ε`. Conditional on `hrank`. -/
theorem goodCheck_fail_prob_le (S : Placement G) (ℓ' : Dual B (Words B G)) (n : ℕ)
    (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁)
    (m₀ : Fin (G.deep₀ ⟨0, by omega⟩))
    (Struct : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁)) {ε : ℝ≥0∞}
    (hrank : ∀ s, s ∉ Struct → (uniform (FieldIdx G → B)).toOuterMeasure
      {f | rankCheck S (novelCoins β (rawOf f (posOf β s.1) (posOf β s.2))) ℓ' = false} ≤ ε) :
    (coinLaw β P₀ P₁ h₀ h₁).toOuterMeasure {raw | goodCheck S (novelCoins β raw) ℓ' = false} ≤
      (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure Struct +
        (((scalarCount G + 2 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + ε) := by
  refine coinLaw_prob_le β P₀ P₁ h₀ h₁ _ Struct fun s hs => ?_
  have hsub : {f : FieldIdx G → B | rawOf f (posOf β s.1) (posOf β s.2) ∈
        {raw | goodCheck S (novelCoins β raw) ℓ' = false}} ⊆
      {f | scalarCheck (novelCoins β (rawOf f (posOf β s.1) (posOf β s.2))) = false} ∪
        {f | rankCheck S (novelCoins β (rawOf f (posOf β s.1) (posOf β s.2))) ℓ' = false} := by
    intro f hf
    have hf' : goodCheck S (novelCoins β (rawOf f (posOf β s.1) (posOf β s.2))) ℓ' = false := hf
    rw [goodCheck_eq, Bool.and_eq_false_iff] at hf'
    exact hf'
  exact (prob_mono _ hsub).trans
    (prob_union_le_add _ (scalarCheck_fail_prob_le β n hn i₀ i₁ hi m₀ _ _) (hrank s hs))

/-- **Completeness of the check without pruning for one header, given a bound on its rank
part.** As `goodCheck_fail_prob_le`, for given binding points `z` of which two differ and have
product other than `1`: under `coinLawPins` the check fails with probability at most
`Pr[Struct] + scalarCount G / |B| + ε`. Conditional on `hrank`: the rank part fails with
probability at most `ε` over the other field coins for all positions outside `Struct`. -/
theorem goodCheck_fail_pins_prob_le (S : Placement G) (ℓ' : Dual B (Words B G)) (n : ℕ)
    (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins) (m₀ : Fin (G.deep₀ ⟨0, by omega⟩))
    (z : Fin G.pins → B) (hz : z i₀ ≠ z i₁) (hz' : z i₀ * z i₁ ≠ 1)
    (Struct : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁)) {ε : ℝ≥0∞}
    (hrank : ∀ s, s ∉ Struct → (uniform (FieldIdx G → B)).toOuterMeasure
      {f | rankCheck S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) ℓ' =
        false} ≤ ε) :
    (coinLawPins β P₀ P₁ h₀ h₁ z).toOuterMeasure
        {raw | goodCheck S (novelCoins β raw) ℓ' = false} ≤
      (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure Struct +
        ((scalarCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + ε) := by
  refine coinLawPins_prob_le β P₀ P₁ h₀ h₁ z _ Struct fun s hs => ?_
  have hsub : {f : FieldIdx G → B | rawOf (withPins z f) (posOf β s.1) (posOf β s.2) ∈
        {raw | goodCheck S (novelCoins β raw) ℓ' = false}} ⊆
      {f | scalarCheck (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) =
          false} ∪
        {f | rankCheck S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) ℓ' =
          false} := by
    intro f hf
    have hf' : goodCheck S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
        ℓ' = false := hf
    rw [goodCheck_eq, Bool.and_eq_false_iff] at hf'
    exact hf'
  exact (prob_mono _ hsub).trans (prob_union_le_add _
    (scalarCheck_fail_pins_prob_le β n hn i₀ i₁ m₀ z hz hz' _ _) (hrank s hs))

end Assembled

end PQZcash.Hinoki.ZK.GoodProb

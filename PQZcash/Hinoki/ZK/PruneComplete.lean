module

public import PQZcash.Hinoki.ZK.CoinFreeCoincide
public import PQZcash.Hinoki.ZK.PruneCheck

@[expose] public section

/-!
# How often the pruned check fails at Recovery

`Prune.goodCheckPruned` is the public check of the prover. It is the check without pruning
(`GoodCheck.goodCheck`) with the singles of level 1 dropped whose value functional is an
opened column. This file bounds how often it rejects an honest attempt at the parameters of
Recovery: first for one header, under the law `coinLawPins` of the coins of an honest
opening, then for the assembled game and for the hashed prover with the check
`Recovery.Decoder.good`. It is completeness of the retry policy. It says nothing about
hiding: `PruneGood.lean` and `PruneCompact.lean` have the statements of hiding.

## The positions that are left

`coinFreeBadPruned β S N₀ N₁` is the set of the opened positions at which `CoinFree` fails
for the pruned singles of level 0: the part of `Level.Good` at level 1 that reads no field
coin, without the singles whose value functional is a column of an opened position of level 1.
It is contained in `GoodProb.coinFreeBad` (`coinFreeBadPruned_subset`).

`CoinFreeIndepPruned β S N₀ N₁ nb` says `coinFreeBadPruned ⊆ extraWide nb`. The family
`GoodProb.structLow`, on which `CoinFree` fails for all the singles, is not in it. It is not
proved. The evidence is numerical and is not a proof: of `200000` sampled patterns with a pair
of `structLow`, none had a dependent round after pruning.

## Three numbers, kept apart

For binding points outside `HeaderBad`, with `t = (74 + 57 · 2 ^ 15 + 155822) / 2 ^ 128`:

* `recovery_goodCheckPruned_fail_pins_free_prob_le`: at most `1036 / 65509 + t`, about
  `1.58 / 10 ^ 2`. Proved, with no hypothesis on the positions. Pruning does not improve this
  number: the proof counts every position of level 1 whose column is in the span of the other
  columns and of the values (`CoinFreeBound.exists_closed_of_not_coinFree`), and pruning removes
  only the case where the column is equal to one value. For a basis equal to its own twist the
  other cases alone have this rate.
  A sharper count is in `PruneStruct.lean`
  (`recovery_goodCheckPruned_fail_pins_tier2_prob_le`): at most `687 / 10 ^ 6 + t`. This is
  the proved number that the completeness of the final corollary uses.
* `recovery_goodCheckPruned_fail_pins_indep_prob_le`: at most `825 / 10 ^ 12 + t`, about
  `8.3 / 10 ^ 10`. Conditional on `CoinFreeIndepPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) 5`,
  which is not proved.
* `goodCheckPruned_fail_prob_le_goodCheck`: under every law of the coins the pruned check
  fails at most as often as the check without pruning. So a bound proved for
  `GoodCheck.goodCheck` holds for the pruned check: the miniatures use this
  (`NovelCheckMini.lean`).

With any of these numbers `p` for one attempt, a retry loop with `c` attempts fails with
probability at most `p ^ c` plus the terms of the header and of the decoder. Those terms are
added in the last part of this file, and the retry loop is in `RecoveryComplete.lean` (the
conditional number) and `RecoveryCompleteTier2.lean` (the proved number).

## Results

* `coinFree_mono`: `CoinFree` for a set of singles implies it for every subset.
* `level₁CheckPruned_fail_prob_le`, `recovery_level₁CheckPruned_fail_prob_le`: the pruned
  test of level 1 fails with probability at most `155822 / 2 ^ 128` over the field coins,
  given `CoinFree` for the pruned singles of level 0.
* `rankCheckPruned_fail_pins_prob_le`, `rankCheckPruned_fail_posOf_pins_prob_le`,
  `goodCheckPruned_fail_pins_prob_le`: the assembly of the scalar part, the positions and the
  rank part, for one header.
* `recovery_goodCheckPruned_fail_pins_struct_prob_le`: for every set `Struct` of positions
  that contains `coinFreeBadPruned`, at most `Pr[Struct] + t`.
* `recovery_coinFreeBadPruned_prob_le`: `Pr[coinFreeBadPruned] ≤ 1036 / 65509`.
* `recovery_value_eq_row_iff`: at Recovery a value functional of level 0 is a column of level 1
  on all the coordinates as soon as it is on the coordinates that the pads reach. So the rule
  of `Prune.prune` drops there exactly the singles of level 0 that coincide with a column on the
  reached vectors.
* `Recovery.recovery_checkOf_fail_struct_prob_le`: the same bound with `Pr[Struct]` for the
  check `CompactS.checkOf` of the assembled game, with the term `(5 + 2 ^ 18) / 2 ^ 128` of
  the header and a distance `δ` of the coins of the frame from the model law.
* `Recovery.recovery_rom_check_fail_struct_prob_le`,
  `Recovery.recovery_rom_check_fail_indep_prob_le`: for the hashed prover and its check
  `Decoder.good`, with `Pr[Struct]` and, under `CoinFreeIndepPruned`, with `825 / 10 ^ 12`.
  `Decoder.good` also rejects a zero among the `94` fold challenges and batching scalars of
  the opening. `9` of them are in `H0'`, and the other `85`, outside `H0'`, make the coin term
  `159 / 2 ^ 128` where `t` has `74 / 2 ^ 128`.
-/

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Polynomial Fold Peel Level Disclosures
  LayoutS GoodCheck RankCheck NovelCoins Novel NovelRows GoodProb CoinFreeBound
open scoped ENNReal

/-! ## Fewer singles -/

section Mono

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **`CoinFree` for a set of singles implies it for every subset.** Fewer singles give fewer
upper functionals at every round, and fewer carried singles. -/
theorem coinFree_mono (N : Submodule K M) (ρ : ι → Dual K M) :
    ∀ {L : ℕ} {S S' : Set (Point K M L)}, S ⊆ S' → CoinFree N ρ S' → CoinFree N ρ S
  | 0, _, _, _, _ => trivial
  | L + 1, S, S', h, hc => by
    rw [CoinFree] at hc ⊢
    have hsub : fixedUppers ρ S ⊆ fixedUppers ρ S' :=
      Set.union_subset_union_right _ (Set.image_mono h)
    have hcar : carryFixed S ⊆ carryFixed S' :=
      Set.image_mono fun p hp => ⟨h hp.1, hp.2.imp fun p' hp' => ⟨h hp'.1, hp'.2⟩⟩
    exact ⟨hc.1.comp (Set.inclusion hsub) (Set.inclusion_injective hsub),
      coinFree_mono N ρ hcar hc.2⟩

end Mono

/-! ## The rank part of the pruned check -/

section Split

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry}

/-- The rank part of the pruned check: the test of `H2` at level 0 and the pruned test of
`Level.Good` at level 1. -/
def rankCheckPruned (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Bool :=
  h2Check S κ && level₁CheckPruned S κ ℓ'

/-- `rankCheckPruned` unfolded: it passes exactly when both the test of `H2` and the pruned test
of level 1 pass. -/
theorem rankCheckPruned_eq_and (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    rankCheckPruned S κ ℓ' = (h2Check S κ && level₁CheckPruned S κ ℓ') := rfl

end Split

/-! ## Level 1 -/

section Bound

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2] [Module (ZMod 2) B]
  (β : ℕ → B) {G : Geometry} {n : ℕ}

/-- **The pruned test of level 1 fails with probability at most
`(4 + goodCount (2 ^ (lanes₁ + 1) · finalWords) (2 ^ lanes₁) queries₀ deep₁ nq) / |B|` over the
field coins, given its part without a coin.** This is `GoodProb.level₁Check_fail_prob_le` for
`level₁CheckPruned`, with the hypothesis `hcf` weakened: `CoinFree` is asked for the singles
of the opened positions of level 0 whose value functional is not a column of an opened position
of level 1. The other conditions and the count are unchanged: the fixed singles are fewer,
and the singles with a coin are kept in the count whether or not they are pruned. This is
completeness. -/
theorem level₁CheckPruned_fail_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₁ < n) (hn : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ n) (S : Placement G)
    (ℓ' : Dual B (Words B G)) (z : Fin G.pins → B) (p₀ : Fin G.queries₀ → B)
    (p₁ : Fin G.queries₁ → B) (k₂ k₃ : Fin G.lanes₀) (hk₂ : (k₂ : ℕ) + 2 = G.lanes₀)
    (hk₃ : (k₃ : ℕ) + 1 = G.lanes₀) (hk0 : (k₂ : ℕ) ≠ 0) (m : Fin 2 → Fin (G.deep₀ k₂))
    (hm : Function.Injective m)
    (hcf : CoinFree (lowFinal S) (rows₁ β G p₁)
      (prune (rows₁ β G p₁) (fixedSingles β G p₀)))
    (hroom : RoomL G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.queries₀ G.deep₁
      (G.switchPins + G.deep₀ k₃)) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | level₁CheckPruned S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ≤
      ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀ G.deep₁
        (G.switchPins + G.deep₀ k₃) : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  classical
  have hpow : 2 ^ (G.lanes₁ + 1) * G.finalWords = 2 ^ 1 * (2 ^ G.lanes₁ * G.finalWords) := by
    ring
  have hn0 : 2 ^ G.lanes₁ * G.finalWords ≤ 2 ^ n := le_trans (by rw [hpow]; omega) hn
  let κ : (FieldIdx G → B) → Disclosures.Coins B G := fun f =>
    novelCoins β (rawOf (withPins z f) p₀ p₁)
  let kf : Fin 2 → (FieldIdx G → B) → B := fun j f =>
    f .switchScale *
      (f (.scale₀ k₃) * theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m j)))))
  let coin : (Fin G.switchPins ⊕ Fin (G.deep₀ k₃)) ⊕
      (Σ k : Fin G.lanes₁, Fin (G.deep₁ k)) ⊕ Fin 2 → FieldIdx G :=
    Sum.elim (Sum.elim FieldIdx.switchPoint (FieldIdx.deepPoint₀ k₃))
      (Sum.elim (fun km => FieldIdx.deepPoint₁ km.1 km.2) fun j => FieldIdx.deepPoint₀ k₂ (m j))
  have hk₃ne : k₃ ≠ k₂ := fun e => by
    rw [e] at hk₃
    omega
  have hcoin : Function.Injective coin := by
    rintro ((i | a) | ⟨k, a⟩ | j) ((i' | a') | ⟨k', a'⟩ | j') e
    · have := FieldIdx.switchPoint.inj e
      rw [this]
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · have := eq_of_heq (FieldIdx.deepPoint₀.inj e).2
      rw [this]
    · exact absurd e (by simp [coin])
    · exact absurd (FieldIdx.deepPoint₀.inj e).1 hk₃ne
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · have e' : FieldIdx.deepPoint₁ k a = FieldIdx.deepPoint₁ k' a' := e
      obtain ⟨rfl, h2⟩ := FieldIdx.deepPoint₁.inj e'
      obtain rfl := eq_of_heq h2
      rfl
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · exact absurd (FieldIdx.deepPoint₀.inj e).1.symm hk₃ne
    · exact absurd e (by simp [coin])
    · have := hm (eq_of_heq (FieldIdx.deepPoint₀.inj e).2)
      rw [this]
  have hmain := good_fail_prob_le (lowFinal S) (rows₁ β G p₁) (2 ^ (G.lanes₁ + 1) * G.finalWords)
    (2 ^ G.lanes₁) G.queries₀ (fun f => (κ f).level₁) (fun f => weight₁ (κ f) ℓ') kf
    (prune (rows₁ β G p₁) (fixedSingles β G p₀)) (Fin G.switchPins ⊕ Fin (G.deep₀ k₃))
    (fun _ t => shiftPoint β 0 G.lanes₁ G.finalWords t) (fun k _ t => deepPt₁ β G k t)
    (fun _ t => shiftPoint β 1 G.lanes₁ G.finalWords t) coin FieldIdx.x₁ FieldIdx.scale₁
    (fun j => FieldIdx.coeff₀ k₂ (m j)) hcoin ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) ?_ ?_ ?_
    ((Set.finite_range _).subset (prune_subset _ _)) ?_ hcf ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rintro k ((i | a) | ⟨k', a⟩ | j) <;> simp [coin]
  · rintro i ((i' | a) | ⟨k', a⟩ | j) <;> simp [coin]
  · intro f i t
    show (novelCoins β (rawOf (withPins z (Function.update f (.coeff₀ k₂ (m i)) t)) p₀
      p₁)).level₁ = _
    rw [novelCoins_update_coeff₀]
    rfl
  · intro f i j t
    simp only [kf, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
  · intro f i t
    have hdir : (κ f).dir₀ k₂ (m i) k₃ = shatVal β 0 (f (.deepPoint₀ k₂ (m i))) := by
      show (if (k₂ : ℕ) = 0 then _ else shatVal β ((k₃ : ℕ) - ((k₂ : ℕ) + 1)) _) = _
      rw [show (k₃ : ℕ) - ((k₂ : ℕ) + 1) = 0 by omega]
      simp only [hk0, ↓reduceIte]
      rfl
    have hmid : (κ f).mid₀ k₂ (m i) =
        shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i))) := by
      show (if (k₂ : ℕ) = 0 then _
        else shiftPoint β (G.lanes₀ - ((k₂ : ℕ) + 1)) G.lanes₁ G.finalWords _) = _
      rw [show G.lanes₀ - ((k₂ : ℕ) + 1) = 1 by omega]
      simp only [hk0, ↓reduceIte]
      rfl
    have hend := endWeight_coeff_update (level₀ (κ f))
      (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m')))
      (weight₀ (κ f) ℓ') k₂ k₃ (m i) hk₂ hk₃ rfl rfl rfl rfl
      (fun k a hk => Function.update_of_ne (by simp [hk]) _ _)
      (fun a ha => Function.update_of_ne (by simp [ha]) _ _)
    have hnew : (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m'))).coeff k₂ (m i) =
          t := Function.update_self ..
    have hold : (level₀ (κ f)).coeff k₂ (m i) = f (.coeff₀ k₂ (m i)) := rfl
    have hbase : (level₀ (κ f)).base k₂ (m i) =
        evalPt (shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i)))) :=
      congrArg evalPt hmid
    have hdir' : (level₀ (κ f)).dir k₂ (m i) k₃ = shatVal β 0 (f (.deepPoint₀ k₂ (m i))) :=
      hdir
    rw [hnew, hold, hbase, hdir'] at hend
    have hend' : endWeight (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m')))
          (weight₀ (κ f) ℓ') = endWeight (level₀ (κ f)) (weight₀ (κ f) ℓ') +
        ((t - f (.coeff₀ k₂ (m i))) * (f (.scale₀ k₃) *
          theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m i)))))) •
            evalPt (shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i)))) := hend
    have e : f .switchScale * ((t - f (.coeff₀ k₂ (m i))) * (f (.scale₀ k₃) *
        theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m i)))))) =
          (t - f (.coeff₀ k₂ (m i))) * kf i f := by
      simp only [kf]
      ring
    show weight₁ (novelCoins β (rawOf (withPins z (Function.update f (.coeff₀ k₂ (m i)) t)) p₀
      p₁)) ℓ' = _
    rw [novelCoins_update_coeff₀]
    show f .switchScale • endWeight (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m')))
          (weight₀ (κ f) ℓ') + ∑ i, (κ f).switchCoeff i • evalPt ((κ f).switchPin i) +
        ∑ a, (κ f).columnCoeff a • evalPt ((κ f).column₀ a) =
      f .switchScale • endWeight (level₀ (κ f)) (weight₀ (κ f) ℓ') +
          ∑ i, (κ f).switchCoeff i • evalPt ((κ f).switchPin i) +
        ∑ a, (κ f).columnCoeff a • evalPt ((κ f).column₀ a) +
          ((t - f (.coeff₀ k₂ (m i))) * kf i f) •
          evalPt (shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i))))
    rw [hend', smul_add, smul_smul, e]
    abel
  · refine (Set.ncard_le_ncard (prune_subset _ _) (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  · exact fun _ => ((rootsFrom_shiftPoint β G hβ 0 (by simpa using hn0)).mono
      (Nat.zero_le 1)).mono_bound (by rw [hpow]; omega)
  · exact fun k _ => (rootsFrom_deepPt₁ β G hβ hl.le hn0 k).mono_bound
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega)))
  · exact fun _ => ((rootsFrom_shiftPoint β G hβ 1 (hpow ▸ hn)).mono
      (Nat.zero_le 1)).mono_bound hpow.ge
  · exact fun _ b a => (ncard_shatVal_eq_le β hβ (b := 1 + (b : ℕ)) (by omega) a).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  · rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hroom.mono_dim (le_finrank_lowFinal S)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hmain
  -- The factors of the two functionals.
  have hS1 : (uniform (FieldIdx G → B)).toOuterMeasure {f | f .switchScale = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ :=
    coord_event_prob_le FieldIdx.switchScale (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1
      fun _ => ncard_setOf_eq_le_one 0
  have hS2 : (uniform (FieldIdx G → B)).toOuterMeasure {f | f (.scale₀ k₃) = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ :=
    coord_event_prob_le (FieldIdx.scale₀ k₃) (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1
      fun _ => ncard_setOf_eq_le_one 0
  have hS3 : ∀ j, (uniform (FieldIdx G → B)).toOuterMeasure
      {f | theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m j)))) = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
    intro j
    refine coord_event_prob_le (FieldIdx.x₀ k₃)
      (fun f s => theta s (shatVal β 0 (f (.deepPoint₀ k₂ (m j)))) = 0) (fun b t s => ?_) 1
      fun b => ?_
    · rw [Function.update_of_ne (by simp)]
    · exact (Set.ncard_le_one (Set.toFinite _)).mpr fun s hs s' hs' =>
        (theta_root hs).trans (theta_root hs').symm
  have hsub : {f | level₁CheckPruned S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ⊆
      {f | f .switchScale = 0} ∪ ({f | f (.scale₀ k₃) = 0} ∪
        ({f | theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 0)))) = 0} ∪
        ({f | theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 1)))) = 0} ∪
        {f | kf 0 f ≠ 0 ∧ kf 1 f ≠ 0 ∧ ¬ Good (lowFinal S) (rows₁ β G p₁) (κ f).level₁
          (weight₁ (κ f) ℓ') (prune (rows₁ β G p₁) (fixedSingles β G p₀) ∪
            Set.range fun q =>
              shiftPoint β 0 G.lanes₁ G.finalWords (f (coin (.inl q))))}))) := by
    intro f hf
    by_contra hout
    have h1 : f .switchScale ≠ 0 := fun h => hout (Or.inl h)
    have h2 : f (.scale₀ k₃) ≠ 0 := fun h => hout (Or.inr (Or.inl h))
    have h3 : theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 0)))) ≠ 0 := fun h =>
      hout (Or.inr (Or.inr (Or.inl h)))
    have h4 : theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 1)))) ≠ 0 := fun h =>
      hout (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hg : Good (lowFinal S) (rows₁ β G p₁) (κ f).level₁ (weight₁ (κ f) ℓ')
        (prune (rows₁ β G p₁) (fixedSingles β G p₀) ∪ Set.range fun q =>
          shiftPoint β 0 G.lanes₁ G.finalWords (f (coin (.inl q)))) :=
      not_not.mp fun hng => hout (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨mul_ne_zero h1 (mul_ne_zero h2 h3), mul_ne_zero h1 (mul_ne_zero h2 h4), hng⟩))))
    have hpass := level₁CheckPruned_of_good S (κ f) ℓ' _ ?_ hg
    · rw [Set.mem_ofPred_eq, hpass] at hf
      exact absurd hf (by simp)
    · intro p hp hnr
      rw [singlesList, List.mem_append, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
        exact Or.inr ⟨Sum.inl i, rfl⟩
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
        exact Or.inl ⟨⟨a, rfl⟩, hnr⟩
      · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hp
        by_cases hkk : (k : ℕ) + 1 = G.lanes₀
        · simp only [hkk, ↓reduceIte] at hk
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hk
          obtain rfl : k = k₃ := Fin.ext (by omega)
          refine Or.inr ⟨Sum.inr a, ?_⟩
          show shiftPoint β 0 G.lanes₁ G.finalWords (f (.deepPoint₀ k a)) =
            (if (k : ℕ) = 0 then _
              else shiftPoint β (G.lanes₀ - ((k : ℕ) + 1)) G.lanes₁ G.finalWords _)
          rw [show G.lanes₀ - ((k : ℕ) + 1) = 0 by omega]
          simp only [show (k : ℕ) ≠ 0 by omega, ↓reduceIte]
          rfl
        · simp only [hkk, ↓reduceIte, List.not_mem_nil] at hk
  refine (prob_mono _ hsub).trans ((prob_union_le_add _ hS1 (prob_union_le_add _ hS2
    (prob_union_le_add _ (hS3 0) (prob_union_le_add _ (hS3 1) hmain)))).trans_eq ?_)
  simp only [← add_mul]
  congr 1
  push_cast
  ring

end Bound

section RecoveryLevel

attribute [local instance] zmodModule128

/-- **At Recovery the pruned test of level 1 fails with probability at most
`155822 / 2 ^ 128` over the field coins, given its part without a coin** (`hcf`, for the
pruned singles), for the basis `beta128`, the placement `recoveryS`, all binding points `z`
and all field elements `p₀`, `p₁` of the opened positions. This is completeness. -/
theorem recovery_level₁CheckPruned_fail_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (p₀ : Fin Geometry.recovery.queries₀ → F128) (p₁ : Fin Geometry.recovery.queries₁ → F128)
    (hcf : CoinFree (lowFinal recoveryS) (rows₁ beta128 Geometry.recovery p₁)
      (prune (rows₁ beta128 Geometry.recovery p₁)
        (fixedSingles beta128 Geometry.recovery p₀))) :
    (uniform (FieldIdx Geometry.recovery → F128)).toOuterMeasure
        {f | level₁CheckPruned recoveryS (novelCoins beta128 (rawOf (withPins z f) p₀ p₁)) ℓ' =
          false} ≤ 155822 / 2 ^ 128 := by
  have h := level₁CheckPruned_fail_prob_le beta128 linearIndependent_beta128 (by decide) (by decide)
    recoveryS ℓ' z p₀ p₁ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    ![⟨0, by decide⟩, ⟨1, by decide⟩] (by decide) hcf
    ⟨by decide, by decide, by decide, trivial⟩
  have e : 4 + goodCount (2 ^ (Geometry.recovery.lanes₁ + 1) * Geometry.recovery.finalWords)
      (2 ^ Geometry.recovery.lanes₁) Geometry.recovery.queries₀ Geometry.recovery.deep₁
      (Geometry.recovery.switchPins + Geometry.recovery.deep₀ ⟨3, by decide⟩) = 155822 := by
    decide
  rw [e, mul_inv_card_F128] at h
  exact h

end RecoveryLevel

/-! ## The rank part and the check -/

section Rank

variable {B : Type*} [Field B] [CharP B 2] (β : ℕ → B) {G : Geometry} (S : Placement G)

variable [Module (ZMod 2) B] {n : ℕ}

variable [Fintype B] [DecidableEq B]

/-- **The rank part of the pruned check for given binding points `z` fails with probability
at most the bound for `H2` plus a bound for the pruned test of level 1**, over the other field
coins. `GoodProb.rankCheck_fail_pins_prob_le` for `rankCheckPruned`. Conditional on `h₁`: the
test `level₁CheckPruned` fails with probability at most `ε₁`; and on `hz`: the points
`z i ^ 2 ^ lanes₀` are different from each other and from the opened positions of level 0. -/
theorem rankCheckPruned_fail_pins_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₀ ≤ n) (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks) (ℓ' : Dual B (Words B G))
    (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) (z : Fin G.pins → B)
    (hz : Function.Injective (Sum.elim p₀ fun i => z i ^ 2 ^ G.lanes₀)) {ε₁ : ℝ≥0∞}
    (h₁ : (uniform (FieldIdx G → B)).toOuterMeasure
      {f | level₁CheckPruned S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ≤ ε₁) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | rankCheckPruned S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ≤
      ((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) *
        (Fintype.card B : ℝ≥0∞)⁻¹ + ε₁ := by
  refine (prob_mono _ ?_).trans
    (prob_union_le_add _ (h2Check_fail_pins_prob_le β S hβ hl hn hS hroom hq p₀ p₁ z hz) h₁)
  intro f (hf : rankCheckPruned S _ ℓ' = false)
  rw [rankCheckPruned_eq_and, Bool.and_eq_false_iff] at hf
  exact hf

/-- **The rank part of the pruned check at the positions of a pattern, for given binding
points.** `rankCheckPruned_fail_pins_prob_le` at the field elements of the positions `s`.
Conditional on `h₁`, on `hz`: the binding points are different, and on `hzp`: no
`z i ^ 2 ^ lanes₀` is the field element of one of the `P₀ ≤ 2 ^ n` position indices of
level 0. -/
theorem rankCheckPruned_fail_posOf_pins_prob_le
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₀ ≤ n) (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks) {P₀ P₁ : ℕ} (hP₀ : P₀ ≤ 2 ^ n)
    (ℓ' : Dual B (Words B G)) (z : Fin G.pins → B) (hz : Function.Injective z)
    (hzp : ∀ i j, j < P₀ → z i ^ 2 ^ G.lanes₀ ≠ bitsPoint β j)
    (s : PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁) {ε₁ : ℝ≥0∞}
    (h₁ : (uniform (FieldIdx G → B)).toOuterMeasure
      {f | level₁CheckPruned S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
        ℓ' = false} ≤ ε₁) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | rankCheckPruned S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
          ℓ' = false} ≤
      ((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) *
        (Fintype.card B : ℝ≥0∞)⁻¹ + ε₁ :=
  rankCheckPruned_fail_pins_prob_le β S hβ hl hn hS hroom hq ℓ' _ _ z
    (injective_elim_posOf β hβ hP₀ s.1 z hz _ hzp) h₁

end Rank

section Assembled

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2] (β : ℕ → B)
  {G : Geometry} (P₀ P₁ : ℕ) (h₀ : G.queries₀ ≤ P₀) (h₁ : G.queries₁ ≤ P₁)

/-- **Completeness of the pruned check for one header, given a bound on its rank part.**
`GoodProb.goodCheck_fail_pins_prob_le` for `goodCheckPruned`: for given binding points `z` of
which two differ and have product other than `1`, under `coinLawPins` the pruned check fails
with probability at most `Pr[Struct] + scalarCount G / |B| + ε`. Conditional on `hrank`: the
rank part `rankCheckPruned` fails with probability at most `ε` over the other field coins for
all positions outside `Struct`. -/
theorem goodCheckPruned_fail_pins_prob_le (S : Placement G) (ℓ' : Dual B (Words B G)) (n : ℕ)
    (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins) (m₀ : Fin (G.deep₀ ⟨0, by omega⟩))
    (z : Fin G.pins → B) (hz : z i₀ ≠ z i₁) (hz' : z i₀ * z i₁ ≠ 1)
    (Struct : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁)) {ε : ℝ≥0∞}
    (hrank : ∀ s, s ∉ Struct → (uniform (FieldIdx G → B)).toOuterMeasure
      {f | rankCheckPruned S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) ℓ' =
        false} ≤ ε) :
    (coinLawPins β P₀ P₁ h₀ h₁ z).toOuterMeasure
        {raw | goodCheckPruned S (novelCoins β raw) ℓ' = false} ≤
      (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure Struct +
        ((scalarCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + ε) := by
  refine coinLawPins_prob_le β P₀ P₁ h₀ h₁ z _ Struct fun s hs => ?_
  have hsub : {f : FieldIdx G → B | rawOf (withPins z f) (posOf β s.1) (posOf β s.2) ∈
        {raw | goodCheckPruned S (novelCoins β raw) ℓ' = false}} ⊆
      {f | scalarCheck (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) =
          false} ∪
        {f | rankCheckPruned S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
          ℓ' = false} := by
    intro f hf
    have hf' : goodCheckPruned S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
        ℓ' = false := hf
    rw [goodCheckPruned_eq, Bool.and_eq_false_iff] at hf'
    exact hf'
  exact (prob_mono _ hsub).trans (prob_union_le_add _
    (scalarCheck_fail_pins_prob_le β n hn i₀ i₁ m₀ z hz hz' _ _) (hrank s hs))

omit [Fintype B] [CharP B 2] in
/-- **The pruned check fails at most as often as the check without pruning**, under every law
`μ` of the raw coins. It is `goodCheckPruned_of_goodCheck` on events. -/
theorem goodCheckPruned_fail_prob_le_goodCheck (S : Placement G) (ℓ' : Dual B (Words B G))
    (μ : PMF (Raw B G)) :
    μ.toOuterMeasure {raw | goodCheckPruned S (novelCoins β raw) ℓ' = false} ≤
      μ.toOuterMeasure {raw | goodCheck S (novelCoins β raw) ℓ' = false} :=
  prob_mono _ fun raw (hraw : goodCheckPruned S (novelCoins β raw) ℓ' = false) => by
    by_contra hne
    rw [goodCheckPruned_of_goodCheck S _ ℓ' ((Bool.not_eq_false _).mp hne)] at hraw
    exact absurd hraw (by simp)

end Assembled

/-! ## The positions -/

section Defs

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

/-- The opened positions at which the part of `Level.Good` at level 1 that reads no field
coin fails for the pruned singles: the singles of the opened positions of level 0 whose value
functional is not a column of an opened position of level 1. -/
def coinFreeBadPruned (S : Placement G) (N₀ N₁ : ℕ) :
    Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) :=
  {s | ¬ CoinFree (lowFinal S) (rows₁ β G (posOf β s.2))
    (prune (rows₁ β G (posOf β s.2)) (fixedSingles β G (posOf β s.1)))}

/-- Outside `extraWide nb` the part of `Level.Good` at level 1 that reads no field coin holds
for the pruned singles. This is a statement about the basis, the placement and the positions.
It is not proved. -/
def CoinFreeIndepPruned (S : Placement G) (N₀ N₁ nb : ℕ) : Prop :=
  coinFreeBadPruned β S N₀ N₁ ⊆ extraWide G N₀ N₁ nb

/-- The positions that are bad for the pruned singles are bad for all the singles. -/
theorem coinFreeBadPruned_subset (S : Placement G) (N₀ N₁ : ℕ) :
    coinFreeBadPruned β S N₀ N₁ ⊆ coinFreeBad β S N₀ N₁ :=
  fun _ hs hcf => hs (coinFree_mono _ _ (prune_subset _ _) hcf)

end Defs

/-! ## Recovery -/

section Recovery

attribute [local instance] zmodModule128

/-- **At Recovery a value functional of level 0 is a column of level 1 on all the coordinates if
and only if it is on the coordinates that the pads reach.** So `Prune.prune` drops exactly the
singles of the opened positions of level 0 that coincide with an opened column on the reached
vectors, and such a column is at position `0` or `1`
(`CoinFreeBound.recovery_row_eq_value`). -/
theorem recovery_value_eq_row_iff (x y : F128) :
    (shiftPoint beta128 0 Geometry.recovery.lanes₁ Geometry.recovery.finalWords y).2 =
        typeVal beta128 0 Geometry.recovery.finalWords x ↔
      (shiftPoint beta128 0 Geometry.recovery.lanes₁ Geometry.recovery.finalWords
          y).2.domRestrict (lowFinal recoveryS) =
        (typeVal beta128 0 Geometry.recovery.finalWords x).domRestrict (lowFinal recoveryS) :=
  ⟨fun h => by rw [h], fun h => (recovery_row_eq_value (x := x) (y := y) h.symm).2⟩

/-- **At Recovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `1036 / 65509`** over the opened positions. No hypothesis.
It is the bound of `CoinFreeBound.recovery_coinFreeBad_prob_le`: pruning does not improve it,
see the module docstring. -/
theorem recovery_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.recovery) (2 ^ 17) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16)) ≤
      1036 / 65509 :=
  (prob_mono _ (coinFreeBadPruned_subset beta128 recoveryS _ _)).trans
    recovery_coinFreeBad_prob_le

/-- **Completeness of the pruned check at Recovery for one header.** For binding points `z`
outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`, under
`coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 74 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128`. -/
theorem recovery_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hcf : coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct +
        (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)) := by
  have h64 : 64 ≤ 2 ^ Geometry.recovery.lanes₁ * recoveryS.cubeBlocks := by decide
  have hinj := injective_of_not_headerBad hz
  have h := goodCheckPruned_fail_pins_prob_le beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide)
    recoveryS ℓ' 1 rfl ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ z (hinj.ne (by decide))
    (mul_ne_one_of_not_headerBad hz) Struct fun s hs =>
      rankCheckPruned_fail_posOf_pins_prob_le beta128 recoveryS linearIndependent_beta128
        (by decide) (by decide) recoveryS_cube_first (recovery_room_pins.mono_dim h64)
        (le_trans (by decide) h64) (by decide) ℓ' z hinj (pow_ne_bitsPoint_of_not_headerBad hz) s
        (recovery_level₁CheckPruned_fail_prob_le ℓ' z _ _ (not_not.mp fun hbad => hs (hcf hbad)))
  have e₂ : scalarCount Geometry.recovery = 74 := by decide
  have e₃ : h2Count Geometry.recovery.deep₀ 0 *
      (2 ^ Geometry.recovery.lanes₀ * (2 ^ Geometry.recovery.lanes₁ *
        Geometry.recovery.finalWords)) = 57 * 2 ^ 15 := by
    rw [recovery_h2Count_zero]
    rfl
  rw [e₂, e₃, mul_inv_card_F128, mul_inv_card_F128] at h
  refine h.trans_eq ?_
  norm_num

/-- **The pruned check at Recovery fails with probability at most
`1036 / 65509 + 74 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128` for one header**,
about `1.58 / 10 ^ 2`, for binding points `z` outside `HeaderBad`, under `coinLawPins`. No
hypothesis on the positions. This is a proved upper bound, not the rate of the check. -/
theorem recovery_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      1036 / 65509 + (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)) :=
  (recovery_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left recovery_coinFreeBadPruned_prob_le _)

/-- **The pruned check at Recovery fails with probability at most
`825 / 10 ^ 12 + 74 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128` for one header,
under `CoinFreeIndepPruned`**, about `8.3 / 10 ^ 10`. Conditional on `hindep`: outside
`extraWide 5` the part of level 1 without a coin holds for the pruned singles. It is not
proved. The family `structLow`, of probability at most `28 / 2 ^ 16 · (14 · (37 / 2 ^ 17))`,
is not a term here: on its patterns a single is pruned (`recovery_structLow_exists_pruned`,
`PruneStruct.lean`). -/
theorem recovery_goodCheckPruned_fail_pins_indep_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (hindep : CoinFreeIndepPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) 5) :
    (coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      825 / 10 ^ 12 + (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)) :=
  (recovery_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ hindep).trans
    (add_le_add_left recovery_extraWide_prob_le _)

end Recovery

end PQZcash.Hinoki.ZK.Prune

/-! ## The assembled game and the hashed prover -/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS GoodCheck
  NovelCoins GoodProb Novel Prune
open scoped ENNReal

attribute [local instance] zmodModule128

section Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {OC : Type*} {p : Profile} {words : ℕ}
  (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin Geometry.recovery.pins → F128) Why
    (Data p words))
  (ν : Laws (sorts Fp Fq2) HC) (D : LayoutS.DataLayout recoveryS (DataIdx p words))
  (F : Frame F128 Geometry.recovery Hd OC) (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx)
  (ν' : PMF OC)

/-- **The public check of the assembled game at Recovery fails with probability at most
`(5 + 2 ^ 18) / 2 ^ 128 + pS + 74 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128 + δ`**,
for a set `Struct` of positions of probability at most `pS` that contains `coinFreeBadPruned`.
The check `checkOf` is the pruned check `goodCheckPruned`. Conditional on `hzlaw`: the binding
points are uniform under the law of the header coins, and on `hdec`: the coins that the frame
reads are `δ`-close on events to the model law. Neither is proved here. This is
completeness. -/
theorem recovery_checkOf_fail_struct_prob_le (x : Stmt)
    (z : Hd → Fin Geometry.recovery.pins → F128)
    (hzlaw : ν.header.map (fun hc => z (R.header x hc)) =
      uniform (Fin Geometry.recovery.pins → F128)) {δ pS : ℝ≥0∞}
    (hdec : ∀ hd, EventClose (ν'.map (F.coins hd))
      ((coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) (z hd)).map
        (novelCoins beta128)) δ)
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hstruct : (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct ≤
      pS)
    (hcf : coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) :
    checkFailProb R ν D F piv ν' (checkOf D F R.query) x ≤
      (5 + 2 ^ 18) / 2 ^ 128 +
        (pS + (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128))) + δ := by
  have h := checkOf_fail_close_prob_le R ν D F piv ν' x beta128 (2 ^ 17) (2 ^ 16) (by decide)
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) z hzlaw hdec
    (ε := pS + (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)))
    fun hd pub hbad =>
      (recovery_goodCheckPruned_fail_pins_struct_prob_le _ (z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)
  have e₁ : Geometry.recovery.pins * Geometry.recovery.pins + 1 +
      Geometry.recovery.pins * 2 ^ 17 = 5 + 2 ^ 18 := recovery_headerCount
  rw [e₁] at h
  refine h.trans_eq ?_
  norm_num

end Sim

section Rom

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header Geometry.recovery C) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
  (D : LayoutS.DataLayout recoveryS (DataIdx p P.witnessWords))

/-- **The check of the hashed Recovery prover fails with probability at most
`(5 + 2 ^ 18) / 2 ^ 128 + pS + 159 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128 + δ`**,
for a set `Struct` of positions of probability at most `pS` that contains `coinFreeBadPruned`.
The check is `Decoder.good`: the pruned check and the reject of a zero fold challenge or
batching scalar. Its bound is that of `recovery_checkOf_fail_struct_prob_le` for the pruned
check, with `159 = 74 + 85` in place of `74`: the `85` are the coins of `H0` outside `H0'`
(`Decoder.good_fail_close_prob_le`, `recovery_h0ExtraCount`). Conditional
on `hzlaw` and `hdec`; neither is proved here. This is completeness of the retry policy, not
zero knowledge in the random-oracle model. -/
theorem recovery_rom_check_fail_struct_prob_le
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (x : Stmt)
    (z : Hd → Fin Geometry.recovery.pins → F128)
    (hzlaw : E.laws.header.map (fun hc => z ((replay (Why := Why) P header).header x hc)) =
      uniform (Fin Geometry.recovery.pins → F128)) {δ pS : ℝ≥0∞}
    (hdec : ∀ hd, EventClose
      ((uniform (Fin Geometry.recovery.groups → C)).map (E.frame.coins hd))
      ((coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) (z hd)).map
        (novelCoins beta128)) δ)
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hstruct : (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct ≤
      pS)
    (hcf : coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) :
    checkFailProb (replay (Why := Why) P header) E.laws D E.frame piv
        (uniform (Fin Geometry.recovery.groups → C)) (E.good (Why := Why) D) x ≤
      (5 + 2 ^ 18) / 2 ^ 128 +
        (pS + (159 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128))) + δ := by
  have h := E.good_fail_close_prob_le D piv x beta128 (2 ^ 17) (2 ^ 16) (by decide)
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) z hzlaw hdec
    (ε := pS + (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)))
    fun hd pub hbad =>
      (recovery_goodCheckPruned_fail_pins_struct_prob_le _ (z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)
  have e₁ : Geometry.recovery.pins * Geometry.recovery.pins + 1 +
      Geometry.recovery.pins * 2 ^ 17 = 5 + 2 ^ 18 := recovery_headerCount
  -- The coin terms: `74` values for the pruned check and `85` coins of `H0` outside `H0'`.
  have e₂ : (159 : ℝ≥0∞) / 2 ^ 128 = 74 / 2 ^ 128 + 85 / 2 ^ 128 := by
    rw [← ENNReal.add_div]
    norm_num
  rw [e₁, recovery_h0ExtraCount, Nat.cast_ofNat, add_assoc pS,
    add_right_comm (74 / 2 ^ 128 : ℝ≥0∞), ← e₂] at h
  refine h.trans_eq ?_
  norm_num

/-- **The check of the hashed Recovery prover fails with probability at most
`(5 + 2 ^ 18) / 2 ^ 128 + 825 / 10 ^ 12 + 159 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 +
155822 / 2 ^ 128 + δ`, under `CoinFreeIndepPruned`.** Without `δ` the number is about
`8.25 / 10 ^ 10`. Conditional on `hindep`, which is not proved, and on `hzlaw` and `hdec`,
which are not proved here. This is completeness of the retry policy, not zero knowledge in
the random-oracle model. -/
theorem recovery_rom_check_fail_indep_prob_le
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (x : Stmt)
    (z : Hd → Fin Geometry.recovery.pins → F128)
    (hzlaw : E.laws.header.map (fun hc => z ((replay (Why := Why) P header).header x hc)) =
      uniform (Fin Geometry.recovery.pins → F128)) {δ : ℝ≥0∞}
    (hdec : ∀ hd, EventClose
      ((uniform (Fin Geometry.recovery.groups → C)).map (E.frame.coins hd))
      ((coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) (z hd)).map
        (novelCoins beta128)) δ)
    (hindep : CoinFreeIndepPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) 5) :
    checkFailProb (replay (Why := Why) P header) E.laws D E.frame piv
        (uniform (Fin Geometry.recovery.groups → C)) (E.good (Why := Why) D) x ≤
      (5 + 2 ^ 18) / 2 ^ 128 + (825 / 10 ^ 12 +
        (159 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128))) + δ :=
  recovery_rom_check_fail_struct_prob_le E D piv x z hzlaw hdec _ recovery_extraWide_prob_le
    hindep

end Rom

end PQZcash.Hinoki.ZK.Recovery

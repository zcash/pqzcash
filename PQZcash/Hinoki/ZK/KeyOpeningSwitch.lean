module

public import PQZcash.Hinoki.ZK.GoodProbLevelHalf
public import PQZcash.Hinoki.ZK.KeyOpeningComplete

@[expose] public section

/-!
# The pruned check at the key switch: every term but the positions

`KeyOpeningComplete.lean` bounds how often the public check `Prune.goodCheckPruned` rejects an
honest attempt, under the conditions `GoodProb.CheckRoom`. They fail at the key switch
(`keySwitch_not_checkRoom`) for two reasons. This file removes the first and states the
second.

This is statement 2 of three that are kept apart: completeness of the retry policy. It says
nothing about hiding (`KeyOpeningHiding.lean`) and nothing about the hashed prover.

**Why the grouped check fits.** At the second round, counting every level-zero
single again would require `32 · 2 + 54 + 6 = 124` slots in dimension 106.
A single survives only in a pair, so the three rounds carry at most 54, 27 and 13.
The DKT26 schedule has two DEEP points per round here. Together these give 191,
97 and 51 functionals in dimensions 212, 106 and 53. The last round has two
spare slots. The older five-point schedule needed 57 in the same last round.

`CheckRoomHalf` uses this grouped count and drops the low-coordinate conditions
of `CheckRoom`. The implication `CheckRoom.half` also covers the Recovery keys.

**Why a separate positions argument remains necessary.** The usual joint
independence argument would need 86 low coordinates among 53 final words.
The degree count in `KeyOpeningSwitchDegree.lean` bounds the exceptional
positions without that requirement.

## Results

* `level₁CheckPruned_fail_half_prob_le`: the pruned test of level 1 fails with probability at
  most `(4 + goodCountH …) / |B|` over the field coins, given its part without a coin, under
  `RoomH`.
* `checkRoomHalf_goodCheckPruned_fail_pins_struct_prob_le`: for every geometry and placement
  with `CheckRoomHalf`, binding points outside `HeaderBad` and a set `Struct` of positions
  that contains `coinFreeBadPruned`, the check fails with probability at most `Pr[Struct]`
  plus three coin terms over `2 ^ 128`.
* `keySwitch_checkRoomHalf`: the conditions hold at the key switch for trees of `2 ^ 13` and
  `2 ^ 13` positions.
* `keySwitch_goodCheckPruned_fail_pins_struct_prob_le`: at the key switch the check fails with
  probability at most `Pr[Struct] + 57 / 2 ^ 128 + 30 · 6784 / 2 ^ 128 + 17957 / 2 ^ 128`.
  **Conditional on the positions**: it is a bound only with a bound on `Pr[Struct]`.
  `KeyOpeningSwitchDegree.lean` has one, `13 / 50`.

## What is not covered

A sharp bound on the probability of `coinFreeBadPruned` at the key switch. At its first round
the 128 lanes of the 32 columns and the upper functionals of at most 54 values must be
independent in dimension 212, while the 86 functionals of the final words under them are
dependent in dimension 53; the independence then rests on the lane weights of the values. The
count of degrees in `CoinFreeDegree.lean` bounds the positions at which it fails by
`13 / 50` (`KeyOpeningSwitchDegree.lean`), which is far above what is measured. The harness
measured no rejection of the pruned check in 60,000 honest attempts, and 119 failing patterns
in 62.5 million, at the key switch's full-message geometry of 64 final words
(`notes/coverage-general.md` §4.6, `notes/keyswitch-completeness.md`); these are measurements,
not bounds, and none was made at 53 blocks. The check here is the pruned check without the
zero-coin rule, as in `KeyOpeningComplete.lean`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Fields LinearMap Module Level Disclosures LayoutS

/-- **The conditions on sizes of `checkRoomHalf_goodCheckPruned_fail_pins_struct_prob_le`**,
for a geometry `G`, a placement `S` and trees of `N₀` and `N₁` positions. They are those of
`CheckRoom` with `RoomH` in place of `RoomL` at level 1 and without the conditions on the low
coordinates, which only the bounds on the positions read. All but `cube_first` are
inequalities of integers. -/
structure CheckRoomHalf (G : Geometry) (S : Placement G) (N₀ N₁ : ℕ) : Prop where
  /-- Level 0 has at least three rounds. -/
  lanes₀ : 3 ≤ G.lanes₀
  /-- Level 1 has three rounds. -/
  lanes₁ : G.lanes₁ = 3
  /-- There is a final word. -/
  final_pos : 0 < G.finalWords
  /-- The positions of the physical words have field elements of the basis. -/
  words : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ 128
  /-- The cube blocks are the first blocks of the final index. -/
  cube_first : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)
  /-- Level 0: the cube holds the opened lanes, the binding points and the DEEP points of
  every round. -/
  room₀ : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0
  queries_pins : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The first round of level 0 has a DEEP point. -/
  deep_first : ∀ k : Fin G.lanes₀, (k : ℕ) = 0 → 0 < G.deep₀ k
  /-- The round of level 0 before the last has two DEEP points. -/
  deep_fold : ∀ k : Fin G.lanes₀, (k : ℕ) + 2 = G.lanes₀ → 2 ≤ G.deep₀ k
  /-- Level 1: the blocks before the block pads hold the opened lanes, the singles of level 0
  that are carried and the points of every round. -/
  room₁ : ∀ k : Fin G.lanes₀, (k : ℕ) + 1 = G.lanes₀ →
    RoomH G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.deep₁ G.queries₀
      (G.switchPins + G.deep₀ k)
  queries₀_le : G.queries₀ ≤ N₀
  queries₁_le : G.queries₁ ≤ N₁
  size₀ : N₀ ≤ 2 ^ 128

namespace CheckRoomHalf

variable {G : Geometry} {S : Placement G} {N₀ N₁ : ℕ}

/-- `CheckRoom.lanes₀_le` for `CheckRoomHalf`: level 0 has at most `128` rounds, the side
condition of `rankCheckPruned_fail_posOf_pins_prob_le` used below. -/
theorem lanes₀_le (R : CheckRoomHalf G S N₀ N₁) : G.lanes₀ ≤ 128 := by
  have h : 2 ^ G.lanes₀ ≤ 2 ^ 128 :=
    calc 2 ^ G.lanes₀ ≤ 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords :=
          (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)).trans
            (Nat.le_mul_of_pos_right _ R.final_pos)
      _ ≤ 2 ^ 128 := R.words
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- The words of level 1 have field elements of the basis. -/
theorem words₁ (R : CheckRoomHalf G S N₀ N₁) : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ 128 :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by have := R.lanes₀; omega))).trans
    R.words

end CheckRoomHalf

/-- **`CheckRoom` gives `CheckRoomHalf`**: the conditions of this file are weaker than those of
`KeyOpeningRoom.lean`. -/
theorem CheckRoom.half {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}
    (R : CheckRoom G S N₀ N₁ d) : CheckRoomHalf G S N₀ N₁ where
  lanes₀ := R.lanes₀
  lanes₁ := R.lanes₁
  final_pos := by have := R.finalWords_pos; omega
  words := R.words
  cube_first := R.cube_first
  room₀ := R.room₀
  queries_pins := R.queries_pins
  deep_first := R.deep_first
  deep_fold := R.deep_fold
  room₁ k hk := RoomH.of_roomL le_rfl (R.room₁ k hk)
  queries₀_le := R.queries₀_le
  queries₁_le := R.queries₁_le
  size₀ := R.size₀

/-- The count of the binding points that the bounds exclude at the key switch, for a tree of
`2 ^ 13` positions: `2 · 2 + 1 + 2 · 2 ^ 13`. -/
theorem keySwitch_headerCount :
    Geometry.keySwitch.pins * Geometry.keySwitch.pins + 1 +
      Geometry.keySwitch.pins * 2 ^ 13 = 5 + 2 ^ 14 := by
  decide

end PQZcash.Hinoki.ZK.GoodProb

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Polynomial Fold Peel Level Disclosures
  LayoutS GoodCheck RankCheck NovelCoins Novel NovelRows GoodProb CoinFreeBound

open scoped ENNReal

/-! ## Level 1 with the carried singles counted by halves -/

section Bound

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2] [Module (ZMod 2) B]
  (β : ℕ → B) {G : Geometry} {n : ℕ}

omit [Fintype B] [DecidableEq B] [CharP B 2] [Module (ZMod 2) B] in
/-- The value functional of `shiftPoint` is not zero when there is a final word: it reads the
first word against `X_0 = 1`. -/
theorem shiftPoint_snd_ne_zero (s L : ℕ) {m : ℕ} (hm : 0 < m) (y : B) :
    (shiftPoint β s L m y).2 ≠ 0 := fun h => by
  have h1 := LinearMap.congr_fun h (Pi.single ⟨0, hm⟩ 1)
  have h2 : typeVal β (s + L) m y (Pi.single ⟨0, hm⟩ 1) = 1 := by
    show ∑ i, (Pi.single (⟨0, hm⟩ : Fin m) (1 : B) : Fin m → B) i *
      xVal β (2 ^ (s + L) * i) y = 1
    rw [Finset.sum_eq_single ⟨0, hm⟩
      (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
    show xVal β (2 ^ (s + L) * 0) y = 1
    rw [Nat.mul_zero, xVal_eq, Xpoly_zero, Polynomial.eval_one]
  exact one_ne_zero (h2.symm.trans (h1.trans (LinearMap.zero_apply _)))

/-- **The pruned test of level 1 fails with probability at most
`(4 + goodCountH (2 ^ (lanes₁ + 1) · finalWords) (2 ^ lanes₁) deep₁ queries₀ nq) / |B|` over
the field coins, given its part without a coin, with the carried singles counted by halves.**
This is `level₁CheckPruned_fail_prob_le` with `RoomH` in place of `RoomL` and the count
`goodCountH`: a single of level 0 is carried to the next round only in a pair
(`GoodProb.good_fail_half_prob_le`). `hfw`: there is a final word. The other conditions are
unchanged. This is completeness. -/
theorem level₁CheckPruned_fail_half_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₁ < n) (hn : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ n) (S : Placement G)
    (ℓ' : Dual B (Words B G)) (z : Fin G.pins → B) (p₀ : Fin G.queries₀ → B)
    (p₁ : Fin G.queries₁ → B) (k₂ k₃ : Fin G.lanes₀) (hk₂ : (k₂ : ℕ) + 2 = G.lanes₀)
    (hk₃ : (k₃ : ℕ) + 1 = G.lanes₀) (hk0 : (k₂ : ℕ) ≠ 0) (m : Fin 2 → Fin (G.deep₀ k₂))
    (hm : Function.Injective m) (hfw : 0 < G.finalWords)
    (hcf : CoinFree (lowFinal S) (rows₁ β G p₁)
      (prune (rows₁ β G p₁) (fixedSingles β G p₀)))
    (hroom : RoomH G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.deep₁ G.queries₀
      (G.switchPins + G.deep₀ k₃)) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | level₁CheckPruned S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ≤
      ((4 + goodCountH (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.deep₁ G.queries₀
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
  have hmain := good_fail_half_prob_le (lowFinal S) (rows₁ β G p₁)
    (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀
    (fun f => (κ f).level₁) (fun f => weight₁ (κ f) ℓ') kf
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
  · refine carryLe_of_ne_zero ((Set.finite_range _).subset (prune_subset _ _)) ?_ ?_
    · rintro _ ⟨⟨a, rfl⟩, -⟩
      exact shiftPoint_snd_ne_zero β 0 G.lanes₁ hfw _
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

/-! ## Any geometry and placement with `CheckRoomHalf` -/

section Any

attribute [local instance] zmodModule128

variable {G : Geometry} {S : Placement G} {N₀ N₁ : ℕ}

/-- **The pruned test of level 1 fails with probability at most `(4 + goodCountH …) / 2 ^ 128`
over the field coins, given its part without a coin** (`hcf`, for the pruned singles), for the
basis `beta128` and every geometry and placement with `CheckRoomHalf`. `k` is the last round
of level 0. This is completeness. -/
theorem checkRoomHalf_level₁CheckPruned_fail_prob_le (R : CheckRoomHalf G S N₀ N₁)
    (k : Fin G.lanes₀) (hk : (k : ℕ) + 1 = G.lanes₀) (ℓ' : Dual F128 (Words F128 G))
    (z : Fin G.pins → F128) (p₀ : Fin G.queries₀ → F128) (p₁ : Fin G.queries₁ → F128)
    (hcf : CoinFree (lowFinal S) (rows₁ beta128 G p₁)
      (prune (rows₁ beta128 G p₁) (fixedSingles beta128 G p₀))) :
    (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | level₁CheckPruned S (novelCoins beta128 (rawOf (withPins z f) p₀ p₁)) ℓ' =
          false} ≤
      ((4 + goodCountH (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.deep₁ G.queries₀
        (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128 := by
  have h3 := R.lanes₀
  have hk₂ : ((⟨G.lanes₀ - 2, by omega⟩ : Fin G.lanes₀) : ℕ) + 2 = G.lanes₀ := by
    change G.lanes₀ - 2 + 2 = G.lanes₀
    omega
  have hdeep := R.deep_fold _ hk₂
  have h := level₁CheckPruned_fail_half_prob_le beta128 linearIndependent_beta128
    (by rw [R.lanes₁]; norm_num) R.words₁ S ℓ' z p₀ p₁ ⟨G.lanes₀ - 2, by omega⟩ k hk₂ hk
    (by change G.lanes₀ - 2 ≠ 0; omega) (fun i => ⟨i, by omega⟩)
    (fun i j hij => Fin.ext (Fin.mk.inj hij)) R.final_pos hcf (R.room₁ k hk)
  rwa [mul_inv_card_F128] at h

/-- **Completeness of the pruned check for one header, up to the positions, for every geometry
and placement with `CheckRoomHalf`.** For binding points `z` outside `HeaderBad` and a set
`Struct` of positions that contains `coinFreeBadPruned`, under `coinLawPins` the pruned check
fails with probability at most `Pr[Struct]` plus three coin terms over `2 ^ 128`:
`scalarCount G`, `h2Count G.deep₀ 0` times the number of physical words, and the count
`4 + goodCountH …` of level 1.

Named assumptions: `R`, the conditions on sizes. `hk`, `k` is the last round of level 0.
`hi`, the two binding points of `HeaderBad` are different ones. `hz`. `hcf`. No bound on
`Pr[Struct]` follows from `R`. -/
theorem checkRoomHalf_goodCheckPruned_fail_pins_struct_prob_le (R : CheckRoomHalf G S N₀ N₁)
    (k : Fin G.lanes₀) (hk : (k : ℕ) + 1 = G.lanes₀) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁)
    (ℓ' : Dual F128 (Words F128 G)) (z : Fin G.pins → F128)
    (hz : ¬ HeaderBad beta128 N₀ G.lanes₀ i₀ i₁ z)
    (Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁))
    (hcf : coinFreeBadPruned beta128 S N₀ N₁ ⊆ Struct) :
    (coinLawPins beta128 N₀ N₁ R.queries₀_le R.queries₁_le z).toOuterMeasure
        {raw | goodCheckPruned S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure Struct +
        ((scalarCount G : ℝ≥0∞) / 2 ^ 128 +
          (((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) /
              2 ^ 128 +
            ((4 + goodCountH (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.deep₁
              G.queries₀ (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128)) := by
  have h3 := R.lanes₀
  have hinj := injective_of_not_headerBad hz
  have h := goodCheckPruned_fail_pins_prob_le beta128 N₀ N₁ R.queries₀_le R.queries₁_le S ℓ'
    (G.lanes₀ - 3) (by omega) i₀ i₁ ⟨0, R.deep_first _ rfl⟩ z (hinj.ne hi)
    (mul_ne_one_of_not_headerBad hz) Struct fun s hs =>
      rankCheckPruned_fail_posOf_pins_prob_le beta128 S linearIndependent_beta128 R.lanes₀_le
        R.words R.cube_first R.room₀ R.queries_pins R.size₀ ℓ' z hinj
        (pow_ne_bitsPoint_of_not_headerBad hz) s
        (checkRoomHalf_level₁CheckPruned_fail_prob_le R k hk ℓ' z _ _
          (not_not.mp fun hbad => hs (hcf hbad)))
  rwa [mul_inv_card_F128, mul_inv_card_F128] at h

end Any

/-! ## The key switch -/

section KeySwitch

attribute [local instance] zmodModule128

/-- **At the key switch the room condition of level 1 holds with the carried singles counted by
halves.** The three rounds have `32 · 4 + 54 + 9 = 191`, `32 · 2 + 27 + 6 = 97` and
`32 + 13 + 6 = 51` functionals in dimensions `212`, `106` and `53`. -/
theorem keySwitch_roomH :
    RoomH Geometry.keySwitch.queries₁ 53 Geometry.keySwitch.deep₁ Geometry.keySwitch.queries₀
      (Geometry.keySwitch.switchPins + Geometry.keySwitch.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- **The conditions `CheckRoomHalf` hold at the key switch**, for trees of `2 ^ 13` and
`2 ^ 13` positions. -/
theorem keySwitch_checkRoomHalf :
    CheckRoomHalf Geometry.keySwitch keySwitchS (2 ^ 13) (2 ^ 13) where
  lanes₀ := by decide
  lanes₁ := rfl
  final_pos := by decide
  words := by decide
  cube_first := keySwitchS_cube_first
  room₀ := keySwitch_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact keySwitch_roomH
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide

/-- At the key switch the count of the test of level 1 is `17957`, with the carried singles
counted by halves. -/
theorem keySwitch_goodCountH :
    4 + goodCountH (2 ^ (Geometry.keySwitch.lanes₁ + 1) * Geometry.keySwitch.finalWords)
      (2 ^ Geometry.keySwitch.lanes₁) Geometry.keySwitch.deep₁ Geometry.keySwitch.queries₀
      (Geometry.keySwitch.switchPins + Geometry.keySwitch.deep₀ ⟨3, by decide⟩) = 17957 := by
  decide

/-- **At the key switch no number of low coordinates holds the opened positions of both
levels**: `54 + 32 = 86` and there are `53` final words. This is the condition `queries_low` of
`CheckRoom`, which the bounds on `coinFreeBadPruned` read. -/
theorem keySwitch_not_queries_low (d : ℕ) (hd : d ≤ Geometry.keySwitch.finalWords) :
    ¬ Geometry.keySwitch.queries₀ + Geometry.keySwitch.queries₁ ≤ d := by
  have h1 : Geometry.keySwitch.finalWords = 53 := rfl
  have h2 : Geometry.keySwitch.queries₀ = 54 := rfl
  have h3 : Geometry.keySwitch.queries₁ = 32 := rfl
  omega

/-- **More than `53` functionals of the final words of the key switch are linearly
dependent.** So the columns of the `32` opened positions of level 1 and the values of `22` or
more opened positions of level 0 are never independent, and `CoinFreeBound.coinFree_of_indep`
proves `CoinFree` at no such positions. -/
theorem keySwitch_not_linearIndependent_final {ι : Type} [Fintype ι]
    (h : 53 < Fintype.card ι) (v : ι → Dual F128 (Final F128 Geometry.keySwitch)) :
    ¬ LinearIndependent F128 v := fun hv => by
  have h1 := hv.fintype_card_le_finrank
  have h2 : finrank F128 (Dual F128 (Fin Geometry.keySwitch.finalWords → F128)) = 53 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rfl
  have h3 : finrank F128 (Dual F128 (Final F128 Geometry.keySwitch)) = 53 := h2
  omega

/-- **Completeness of the pruned check at the key switch for one header, up to the
positions.** For binding points `z` outside `HeaderBad` and a set `Struct` of positions that
contains `coinFreeBadPruned`, under `coinLawPins` the pruned check fails with probability at
most `Pr[Struct] + 57 / 2 ^ 128 + 30 · 6784 / 2 ^ 128 + 17957 / 2 ^ 128`. The trees have
`2 ^ 13` and `2 ^ 13` positions, and `6784` is the number of words of the model, the occupied
prefix.

**Conditional on the positions.** This file proves no bound on `Pr[Struct]`.
`Prune.keySwitch_coinFreeBadPruned_degree_prob_le` (`KeyOpeningSwitchDegree.lean`) proves
`13 / 50` for `Struct = coinFreeBadPruned`, with no hypothesis and weak; see the module
docstring. -/
theorem keySwitch_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitch)) (z : Fin Geometry.keySwitch.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 13) Geometry.keySwitch.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 13) Geometry.keySwitch.queries₀ ×
      PosSet (2 ^ 13) Geometry.keySwitch.queries₁))
    (hcf : coinFreeBadPruned beta128 keySwitchS (2 ^ 13) (2 ^ 13) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 13) (2 ^ 13) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned keySwitchS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 13) (2 ^ 13) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)) := by
  have h := checkRoomHalf_goodCheckPruned_fail_pins_struct_prob_le keySwitch_checkRoomHalf
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.keySwitch.deep₀ 0 *
      (2 ^ Geometry.keySwitch.lanes₀ * (2 ^ Geometry.keySwitch.lanes₁ *
        Geometry.keySwitch.finalWords)) = 30 * 6784 := by
    rw [keySwitch_h2Count_zero]
    rfl
  rw [keySwitch_scalarCount, e₃, keySwitch_goodCountH] at h
  refine h.trans_eq ?_
  norm_num

end KeySwitch

end PQZcash.Hinoki.ZK.Prune

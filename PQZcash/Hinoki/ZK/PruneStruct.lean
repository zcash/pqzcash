module

public import PQZcash.Hinoki.ZK.CoinFreeTier2Bound
public import PQZcash.Hinoki.ZK.PruneComplete

@[expose] public section

/-!
# The pruning rule drops the singles of `structLow`, and what this gives

`Prune.prune` drops the singles of level 1 whose value functional is an opened column. This file
proves that at Recovery a single of an opened position of level 0 is dropped exactly when
position `j ≤ 1` is opened at level 1 and the position of level 0 is in the block `j` of
eight positions. So a single is dropped exactly on the patterns of `CoinFreeBound.lowPairs`,
which contain the patterns of `GoodProb.structLow`. It then bounds the failure of the pruned
check with no hypothesis on the positions. The pruned check `Prune.goodCheckPruned` is the
public check of the prover, so this is completeness of its retry policy. It says nothing
about hiding.

## What this gives and what it does not

* Proved, with no hypothesis: `Pr[coinFreeBadPruned] ≤ 687 / 10 ^ 6` at Recovery
  (`recovery_coinFreeBadPruned_tier2_prob_le`), and the pruned check fails for one header with
  probability at most `687 / 10 ^ 6 + (74 + 57 · 2 ^ 15 + 155822) / 2 ^ 128`
  (`recovery_goodCheckPruned_fail_pins_tier2_prob_le`).
* Pruning removes one case from the proved bound: a value of level 0 equal to an opened column
  on the reached vectors. Its patterns are `lowPairs`, of probability at most
  `28 / 2 ^ 16 · (16 · (37 / 2 ^ 17))`, about `1.93 / 10 ^ 6`. The two terms that are left,
  about `1.24 / 10 ^ 4` for `pairBad` and `5.63 / 10 ^ 4` for two positions of level 0 in one
  block, do not depend on pruning.
* Not proved: `CoinFreeIndepPruned`, and so the number `8.3 / 10 ^ 10` of
  `recovery_goodCheckPruned_fail_pins_indep_prob_le`. A pattern of `structLow` can still be in
  `coinFreeBadPruned`: this file shows that it is then in `pairBad` or has two positions of
  level 0 in one block (`recovery_coinFreeBadPruned_subset_tier2`), not that it is in
  `extraWide`.

## Results

* `prune_fixedSingles_eq`: the pruned singles of level 0 are the singles of the positions
  whose value functional is not a column.
* `coinFreeBadPruned_subset_tier2`, `coinFreeBadPruned_tier2_prob_le`: the inclusion and the
  bound, for a basis and a placement at which a value equal to a column on the reached vectors is
  equal to it on all vectors.
* `recovery_mem_prune_iff`: which singles are kept at Recovery.
* `recovery_exists_pruned_iff`: a single is dropped exactly on `lowPairs`;
  `recovery_structLow_exists_pruned` for `structLow`.
* `recovery_coinFreeBadPruned_tier2_split_prob_le`, `recovery_coinFreeBadPruned_tier2_prob_le`,
  `recovery_goodCheckPruned_fail_pins_tier2_prob_le`: the numbers.
-/

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb CoinFreeBound

open scoped ENNReal

/-! ## The pruned singles of level 0 -/

section Generic

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

/-- The value functional of `shiftPoint β 0 L m y` is `typeVal β L m y`. -/
theorem shiftPoint_zero_snd (L m : ℕ) (y : B) :
    (shiftPoint β 0 L m y).2 = typeVal β L m y := by
  change typeVal β (0 + L) m y = _
  rw [Nat.zero_add]

/-- **The pruned singles of level 0 are the singles of the positions whose value functional is
not one of the columns.** -/
theorem prune_fixedSingles_eq {ι : Type*} (ρ : ι → Dual B (Final B G))
    (p₀ : Fin G.queries₀ → B) :
    prune ρ (fixedSingles β G p₀) =
      (fun a => shiftPoint β 0 G.lanes₁ G.finalWords (p₀ a)) ''
        {a | typeVal β G.lanes₁ G.finalWords (p₀ a) ∉ Set.range ρ} := by
  ext p
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    have h' : (shiftPoint β 0 G.lanes₁ G.finalWords (p₀ a)).2 ∉ Set.range ρ := h
    rw [shiftPoint_zero_snd] at h'
    exact ⟨a, h', rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    change (shiftPoint β 0 G.lanes₁ G.finalWords (p₀ a)).2 ∉ Set.range ρ
    rw [shiftPoint_zero_snd]
    exact ha

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **A pattern at which the part without a coin fails for the pruned singles is in `pairBad`
or has two positions of level 0 in one block.** The first case of
`CoinFreeBound.exists_rowValue_or_pairBad`, a kept value equal to a column, does not occur: such
a single is dropped. The conditions are those of that theorem and `hfull`: a value of level 0
that is equal to a column of level 1 on `lowFinal S` is equal to it on all final vectors. -/
theorem coinFreeBadPruned_subset_tier2 (S : Placement G)
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL2 : 2 ≤ G.lanes₁)
    (hL : G.lanes₁ < n) (hd : d ≤ 2 ^ (n - G.lanes₁)) (hdm : d ≤ G.finalWords)
    (hm : 1 < G.finalWords) (hd0 : 0 < d)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    {N₀ N₁ : ℕ} (hN₀ : N₀ ≤ 2 ^ n) (hN₁ : N₁ ≤ 2 ^ n) (hq₀ : G.queries₀ ≤ d)
    (hq₁ : G.queries₁ ≤ d)
    (hfull : ∀ x y : B,
      (typeVal β G.lanes₁ G.finalWords y).domRestrict (lowFinal S) =
          (typeVal β 0 G.finalWords x).domRestrict (lowFinal S) →
        typeVal β G.lanes₁ G.finalWords y = typeVal β 0 G.finalWords x) :
    coinFreeBadPruned β S N₀ N₁ ⊆ pairBad β S N₀ N₁ ∪
      {s | s.1 ∈ crowded G N₀ ∧ s ∈ coinFreeBadPruned β S N₀ N₁} := by
  intro s hs
  by_cases hsim : Simple (2 ^ G.lanes₁) s.1
  · have hbad : ¬ CoinFree (lowFinal S) (rows₁ β G (posOf β s.2))
        ((fun a => shiftPoint β 0 G.lanes₁ G.finalWords (posOf β s.1 a)) ''
          {a | typeVal β G.lanes₁ G.finalWords (posOf β s.1 a) ∉
            Set.range (rows₁ β G (posOf β s.2))}) := by
      rw [← prune_fixedSingles_eq]
      exact hs
    rcases exists_rowValue_or_pairBad β S hβ hL2 hL hd hdm hm hd0 hN hN₀ hN₁ hq₀ hq₁ s _ hsim
      hbad with ⟨a, ha, j, hj, h⟩ | h
    · refine absurd ?_ ha
      obtain ⟨b, rfl⟩ : ∃ b, s.2.1.orderEmbOfFin s.2.2 b = j := by
        have hr : j ∈ Set.range (s.2.1.orderEmbOfFin s.2.2) := by
          rw [Finset.range_orderEmbOfFin]
          exact hj
        exact hr
      rw [columnAt_eq_typeVal] at h
      exact ⟨b, (hfull _ _ h).symm⟩
    · exact Or.inl h
  · exact Or.inr ⟨hsim, hs⟩

/-- **The part of `Level.Good` at level 1 without a coin fails for the pruned singles with
probability at most the bound of `pairBad` plus the product of the probability of two
positions of level 0 in one block and the bound of `coinFreeBad_prob_le`.** The inclusion is
`coinFreeBadPruned_subset_tier2`, with its conditions on the basis, the placement and the
sizes. `hnb`: `nb` blocks contain the positions of level 0. `hw`: a block has at most `w`
pairs of positions. -/
theorem coinFreeBadPruned_tier2_prob_le (S : Placement G)
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL2 : 2 ≤ G.lanes₁)
    (hL : G.lanes₁ < n) (hd : d ≤ 2 ^ (n - G.lanes₁)) (hdm : d ≤ G.finalWords)
    (hm : 1 < G.finalWords)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (h₀ : G.queries₀ ≤ N₀) (h₁ : G.queries₁ ≤ N₁) (hN₀ : N₀ ≤ 2 ^ n)
    (hN₁ : N₁ ≤ 2 ^ n) (hq₀ : 2 ≤ G.queries₀) (hq₁ : 2 ≤ G.queries₁)
    (hqd : G.queries₀ + G.queries₁ ≤ d) {nb w : ℕ} (hnb : N₀ ≤ 2 ^ G.lanes₁ * nb)
    (hw : ((Finset.range (2 ^ G.lanes₁) ×ˢ Finset.range (2 ^ G.lanes₁)).filter
      fun y => y.1 < y.2).card ≤ w)
    (hfull : ∀ x y : B,
      (typeVal β G.lanes₁ G.finalWords y).domRestrict (lowFinal S) =
          (typeVal β 0 G.finalWords x).domRestrict (lowFinal S) →
        typeVal β G.lanes₁ G.finalWords y = typeVal β 0 G.finalWords x) :
    (patternLaw N₀ N₁ h₀ h₁).toOuterMeasure (coinFreeBadPruned β S N₀ N₁) ≤
      (((G.queries₀.choose 2 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞) +
          (G.queries₀ : ℝ≥0∞) * (((1 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞))) +
        ((nb * w * (G.queries₀ * (G.queries₀ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₀ + 1 - G.queries₀) * (N₀ + 2 - G.queries₀) : ℕ) : ℝ≥0∞) *
          (((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞)) := by
  have hd' : d ≤ 2 ^ n := hd.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le n G.lanes₁))
  refine (prob_mono _ (coinFreeBadPruned_subset_tier2 β S hβ hL2 hL hd hdm hm (by omega) hN hN₀
    hN₁ (by omega) (by omega) hfull)).trans ?_
  refine prob_union_le_add _
    (pairBad_prob_le β S hβ hd' hdm hN N₀ N₁ h₀ h₁ hN₁ hq₁ hqd (by omega)) ?_
  refine (prodLaw_prob_inter_fst_le _ _ (crowded G N₀) (coinFreeBadPruned β S N₀ N₁)
    fun s₀ _ => (prob_mono _ (show {s₁ | (s₀, s₁) ∈ coinFreeBadPruned β S N₀ N₁} ⊆
        {s₁ | (s₀, s₁) ∈ coinFreeBad β S N₀ N₁} from
          fun s₁ hs₁ => coinFreeBadPruned_subset β S N₀ N₁ hs₁)).trans
      (coinFreeBad_snd_prob_le β S hβ hL hd hdm hm hN N₀ N₁ h₁ hN₁ (by omega) hqd s₀)).trans ?_
  exact mul_le_mul' (not_simple_prob_le (Nat.two_pow_pos _) hnb hw h₀ hq₀) le_rfl

end Generic

/-! ## Recovery -/

section Recovery

attribute [local instance] zmodModule128

/-- **At Recovery the single of an opened position of level 0 is kept by `Prune.prune` if and
only if no position `j ≤ 1` is opened at level 1 with the position of level 0 in the block
`j` of eight positions.** -/
theorem recovery_mem_prune_iff
    (s : PosSet (2 ^ 17) Geometry.recovery.queries₀ × PosSet (2 ^ 16) Geometry.recovery.queries₁)
    (a : Fin Geometry.recovery.queries₀) :
    shiftPoint beta128 0 Geometry.recovery.lanes₁ Geometry.recovery.finalWords
        (posOf beta128 s.1 a) ∈
      prune (rows₁ beta128 Geometry.recovery (posOf beta128 s.2))
        (fixedSingles beta128 Geometry.recovery (posOf beta128 s.1)) ↔
      ¬ ∃ j ∈ s.2.1, (j : ℕ) ≤ 1 ∧
        ((s.1.1.orderEmbOfFin s.1.2 a : Fin (2 ^ 17)) : ℕ) / 2 ^ 3 = j := by
  have hsnd : (shiftPoint beta128 0 Geometry.recovery.lanes₁ Geometry.recovery.finalWords
      (posOf beta128 s.1 a)).2 = typeVal beta128 3 Geometry.recovery.finalWords
        (bitsPoint beta128 (s.1.1.orderEmbOfFin s.1.2 a)) := shiftPoint_zero_snd _ _ _ _
  constructor
  · rintro ⟨-, hnot⟩ ⟨j, hj, hle, he⟩
    refine hnot ?_
    obtain ⟨b, rfl⟩ : ∃ b, s.2.1.orderEmbOfFin s.2.2 b = j := by
      have hr : j ∈ Set.range (s.2.1.orderEmbOfFin s.2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      exact hr
    exact ⟨b, (hsnd.trans (recovery_value_eq_row_of_low hle he)).symm⟩
  · intro hno
    refine ⟨⟨a, rfl⟩, ?_⟩
    rintro ⟨b, hb⟩
    have hb' : typeVal beta128 0 Geometry.recovery.finalWords
          (bitsPoint beta128 (s.2.1.orderEmbOfFin s.2.2 b)) =
        typeVal beta128 3 Geometry.recovery.finalWords
          (bitsPoint beta128 (s.1.1.orderEmbOfFin s.1.2 a)) := hb.trans hsnd
    obtain ⟨h1, h2⟩ := recovery_low_of_value_eq_row (s.1.1.orderEmbOfFin s.1.2 a).isLt
      (s.2.1.orderEmbOfFin s.2.2 b).isLt (by rw [hb'])
    exact hno ⟨_, Finset.orderEmbOfFin_mem _ _ b, h1, h2⟩

/-- **At Recovery `Prune.prune` drops the single of an opened position of level 0 exactly on
the patterns of `lowPairs`.** -/
theorem recovery_exists_pruned_iff
    (s : PosSet (2 ^ 17) Geometry.recovery.queries₀ × PosSet (2 ^ 16) Geometry.recovery.queries₁) :
    (∃ a, shiftPoint beta128 0 Geometry.recovery.lanes₁ Geometry.recovery.finalWords
        (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 Geometry.recovery (posOf beta128 s.2))
        (fixedSingles beta128 Geometry.recovery (posOf beta128 s.1))) ↔
      s ∈ lowPairs Geometry.recovery (2 ^ 17) (2 ^ 16) := by
  constructor
  · rintro ⟨a, ha⟩
    rw [recovery_mem_prune_iff, not_not] at ha
    obtain ⟨j, hj, hle, he⟩ := ha
    exact ⟨j, hj, hle, _, Finset.orderEmbOfFin_mem _ _ a, he⟩
  · rintro ⟨j, hj, hle, i, hi, he⟩
    obtain ⟨a, rfl⟩ : ∃ a, s.1.1.orderEmbOfFin s.1.2 a = i := by
      have hr : i ∈ Set.range (s.1.1.orderEmbOfFin s.1.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      exact hr
    refine ⟨a, ?_⟩
    rw [recovery_mem_prune_iff, not_not]
    exact ⟨j, hj, hle, he⟩

/-- **At Recovery every pattern of `structLow` has a single of level 0 that `Prune.prune`
drops**: the single of the position of level 0 of the pair. -/
theorem recovery_structLow_exists_pruned
    (s : PosSet (2 ^ 17) Geometry.recovery.queries₀ × PosSet (2 ^ 16) Geometry.recovery.queries₁)
    (hs : s ∈ structLow Geometry.recovery (2 ^ 17) (2 ^ 16)) :
    ∃ a, shiftPoint beta128 0 Geometry.recovery.lanes₁ Geometry.recovery.finalWords
        (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 Geometry.recovery (posOf beta128 s.2))
        (fixedSingles beta128 Geometry.recovery (posOf beta128 s.1)) :=
  (recovery_exists_pruned_iff s).mpr (structLow_subset_lowPairs _ _ _ hs)

/-- At Recovery a value of level 0 equal to a column of level 1 on the reached vectors is equal
to it on all final vectors. -/
theorem recovery_value_eq_row_full (x y : F128)
    (h : (typeVal beta128 Geometry.recovery.lanes₁ Geometry.recovery.finalWords y).domRestrict
        (lowFinal recoveryS) =
      (typeVal beta128 0 Geometry.recovery.finalWords x).domRestrict (lowFinal recoveryS)) :
    typeVal beta128 Geometry.recovery.lanes₁ Geometry.recovery.finalWords y =
      typeVal beta128 0 Geometry.recovery.finalWords x :=
  (recovery_row_eq_value (x := x) (y := y) h.symm).2

/-- **At Recovery a pattern at which the part without a coin fails for the pruned singles is
in `pairBad` or has two positions of level 0 in one block of eight.** In particular a pattern
of `structLow` or of `lowPairs` is in `coinFreeBadPruned` only in these two cases. -/
theorem recovery_coinFreeBadPruned_subset_tier2 :
    coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆
      pairBad beta128 recoveryS (2 ^ 17) (2 ^ 16) ∪
        {s | s.1 ∈ crowded Geometry.recovery (2 ^ 17) ∧
          s ∈ coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16)} :=
  coinFreeBadPruned_subset_tier2 beta128 recoveryS linearIndependent_beta128 (d := 80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    recovery_lowFinal_of_low (by decide) (by decide) (by decide) (by decide)
    recovery_value_eq_row_full

/-- **At Recovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `503496 / 4291494590 + 37 · (756 / 4291494590)` for two columns
closed together or a value that needs two columns, plus
`611057664 / 17170564332 · (1036 / 65509)` for two positions of level 0 in one block of
eight.** It is `coinFreeBadPruned_tier2_prob_le` at `beta128` and `recoveryS`, with `2 ^ 14`
blocks and `28` pairs in a block. No hypothesis: `CoinFreeIndepPruned` is not assumed. -/
theorem recovery_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.recovery) (2 ^ 17) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16)) ≤
      (503496 / 4291494590 + 37 * (756 / 4291494590)) +
        611057664 / 17170564332 * (1036 / 65509) := by
  have h := coinFreeBadPruned_tier2_prob_le beta128 recoveryS linearIndependent_beta128
    (d := 80) (by decide) (by decide) (by decide) (by decide) (by decide)
    recovery_lowFinal_of_low (2 ^ 17) (2 ^ 16) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (nb := 2 ^ 14) (w := 28) (by decide) (by decide)
    recovery_value_eq_row_full
  refine h.trans_eq ?_
  have e₀ : Geometry.recovery.queries₀ = 37 := by decide
  have e₁ : Geometry.recovery.queries₁ = 28 := by decide
  have n1 : Nat.choose 37 2 * (28 * (28 - 1)) = 503496 := by decide
  have n2 : 1 * (28 * (28 - 1)) = 756 := by decide
  have n3 : (2 ^ 16 + 1 - 28) * (2 ^ 16 + 2 - 28) = 4291494590 := by decide
  have n4 : 2 ^ 14 * 28 * (37 * (37 - 1)) = 611057664 := by decide
  have n5 : (2 ^ 17 + 1 - 37) * (2 ^ 17 + 2 - 37) = 17170564332 := by decide
  have n6 : 37 * 28 = 1036 := by decide
  have n7 : 2 ^ 16 + 1 - 28 = 65509 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At Recovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `687 / 10 ^ 6`** over the opened positions. No hypothesis.
The value of the bound of `recovery_coinFreeBadPruned_tier2_split_prob_le` is about
`6.866 / 10 ^ 4`. -/
theorem recovery_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.recovery) (2 ^ 17) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16)) ≤
      687 / 10 ^ 6 := by
  refine recovery_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (687 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at Recovery fails with probability at most
`687 / 10 ^ 6 + 74 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128` for one header**,
about `6.87 / 10 ^ 4`, for binding points `z` outside `HeaderBad`, under `coinLawPins`. No
hypothesis on the positions. This is a proved upper bound, not the rate of the check: the
number `8.3 / 10 ^ 10` of `recovery_goodCheckPruned_fail_pins_indep_prob_le` rests on
`CoinFreeIndepPruned`, which is not proved. -/
theorem recovery_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      687 / 10 ^ 6 + (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)) :=
  (recovery_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left recovery_coinFreeBadPruned_tier2_prob_le _)

end Recovery

end PQZcash.Hinoki.ZK.Prune

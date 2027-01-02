module

public import Mathlib.Data.Fintype.Powerset
public import PQZcash.Hinoki.ZK.CoinFreeNovel
public import PQZcash.Hinoki.ZK.GoodProbLevelRecovery

@[expose] public section

/-!
# The part of `Level.Good` without a coin fails rarely: a bound with no hypothesis

The part of `Level.Good` at level 1 that reads no field coin (`GoodProb.CoinFree`) fails on a
set `GoodProb.coinFreeBad` of opened positions. This file bounds the probability of that set
under the law of the positions, with no hypothesis about the basis beyond its linear
independence over `ZMod 2`: at most `q₀ · q₁ / (N₁ + 1 - q₁)` for `q₀` positions opened at
level 0 and `q₁` among `N₁` at level 1. At Recovery this is `1036 / 65509`, about
`1.58 / 10 ^ 2`. It is completeness of the retry policy and says nothing about hiding.

`coinFreeBad` is the set for all the singles of level 0. The public check prunes singles, and
its set `Prune.coinFreeBadPruned` is contained in `coinFreeBad` (`PruneComplete.lean`), so the
bound holds for it. No statement about the positions is assumed here: the conjecture
`Prune.CoinFreeIndepPruned` is not used. The bound here cannot be improved without arithmetic
of the basis: for a basis equal to its own twist (a Cantor basis) it is the true rate up to a
constant.

## Results

* `posLaw_exists_closed_le`: if at most `r` positions outside any set `Q` of `q - 1` positions
  are closed over `Q`, a uniform set of `q` positions has a position closed over the others
  with probability at most `r · q / (P + 1 - q)`.
* `coinFreeBad_prob_le`: the bound for any basis that is linearly independent over `ZMod 2`.
* `recovery_coinFreeBad_prob_le`: `1036 / 65509` at Recovery, for `Novel.beta128`.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  GoodProb

open scoped ENNReal

/-! ## Counting the sets with a closed position -/

/-- **A uniform set of `q` positions has a position closed over the others with probability
at most `r · q / (P + 1 - q)`**, when for every set `Q` of `q - 1` positions at most `r`
positions outside `Q` are closed over `Q`. A set with a closed position is a set `Q` of `q - 1`
positions with one of its at most `r` closed positions, and there are `q / (P + 1 - q)` times
as many sets of `q - 1` positions as of `q`. -/
theorem posLaw_exists_closed_le {P q : ℕ} (h : q ≤ P) (hq : 0 < q)
    (Cl : Finset (Fin P) → Fin P → Prop) (r : ℕ)
    (hr : ∀ Q : Finset (Fin P), Q.card + 1 = q → ∀ t : Finset (Fin P), Disjoint t Q →
      (∀ j ∈ t, Cl Q j) → t.card ≤ r) :
    (posLaw P q h).toOuterMeasure {s | ∃ j ∈ s.1, Cl (s.1.erase j) j} ≤
      ((r * q : ℕ) : ℝ≥0∞) / ((P + 1 - q : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hne := posSet_nonempty h
  rw [posLaw, uniform_apply_set, Set.ncard_eq_toFinset_card']
  have hset : ({s : PosSet P (k + 1) | ∃ j ∈ s.1, Cl (s.1.erase j) j}).toFinset =
      Finset.univ.filter fun s : PosSet P (k + 1) => ∃ j ∈ s.1, Cl (s.1.erase j) j := by
    ext s
    simp
  rw [hset]
  have hSig : (Finset.univ.sigma fun Q : PosSet P k =>
      Finset.univ.filter fun j : Fin P => j ∉ Q.1 ∧ Cl Q.1 j).card ≤
      Fintype.card (PosSet P k) * r := by
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ r fun Q _ => ?_).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
    refine hr Q.1 (by rw [Q.2]) _ ?_ fun j hj => (Finset.mem_filter.mp hj).2.2
    rw [Finset.disjoint_left]
    exact fun j hj => (Finset.mem_filter.mp hj).2.1
  have hBad : (Finset.univ.filter fun s : PosSet P (k + 1) =>
      ∃ j ∈ s.1, Cl (s.1.erase j) j).card ≤ Fintype.card (PosSet P k) * r := by
    refine le_trans ?_ hSig
    rw [← Finset.card_image_of_injective _
      (Subtype.val_injective (p := fun s : Finset (Fin P) => s.card = k + 1))]
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (f := fun x : (_ : PosSet P k) × Fin P => insert x.2 x.1.1))
    intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, hcl⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_image.mpr ⟨⟨⟨s.1.erase j, by
      rw [Finset.card_erase_of_mem hj, s.2, Nat.add_sub_cancel]⟩, j⟩, ?_, Finset.insert_erase hj⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _, hcl⟩⟩
  have hck : Fintype.card (PosSet P k) = P.choose k := by
    simp
  have hck1 : Fintype.card (PosSet P (k + 1)) = P.choose (k + 1) := by
    simp
  have hmain : (Finset.univ.filter fun s : PosSet P (k + 1) =>
      ∃ j ∈ s.1, Cl (s.1.erase j) j).card * (P - k) ≤
      Fintype.card (PosSet P (k + 1)) * (r * (k + 1)) := by
    rw [hck1]
    rw [hck] at hBad
    calc _ ≤ P.choose k * r * (P - k) := Nat.mul_le_mul_right _ hBad
      _ = r * (P.choose k * (P - k)) := by ring
      _ = r * (P.choose (k + 1) * (k + 1)) := by rw [Nat.choose_succ_right_eq]
      _ = P.choose (k + 1) * (r * (k + 1)) := by ring
  have hc0 : (Fintype.card (PosSet P (k + 1)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card (PosSet P (k + 1)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hP0 : ((P - k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPt : ((P - k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.add_sub_add_right, ENNReal.div_le_iff hc0 hct, mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPt)]
  exact_mod_cast hmain

/-! ## The bound -/

section Bound

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

/-- **The part of `Level.Good` at level 1 without a coin fails with probability at most
`queries₀ · queries₁ / (N₁ + 1 - queries₁)` over the opened positions.** Conditions: the basis
elements `β 0, …, β (n - 1)` are linearly independent over `ZMod 2`; `lowFinal S` contains the
final vectors supported on the first `d` coordinates, with `d ≤ 2 ^ (n - lanes₁)` and
`queries₀ + queries₁ ≤ d`; there are at least two final words; and `N₁ ≤ 2 ^ n`. Nothing is
assumed about the positions. -/
theorem coinFreeBad_prob_le [CharP B 2] [Module (ZMod 2) B] (S : Placement G) {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL : G.lanes₁ < n)
    (hd : d ≤ 2 ^ (n - G.lanes₁)) (hdm : d ≤ G.finalWords) (hm : 1 < G.finalWords)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (h₀ : G.queries₀ ≤ N₀) (h₁ : G.queries₁ ≤ N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (hq : 0 < G.queries₁) (hqd : G.queries₀ + G.queries₁ ≤ d) :
    (patternLaw N₀ N₁ h₀ h₁).toOuterMeasure (coinFreeBad β S N₀ N₁) ≤
      ((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞) := by
  have hd' : d ≤ 2 ^ n := hd.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le n G.lanes₁))
  refine prodLaw_prob_le_of_forall_fst _ _ _ fun s₀ => ?_
  have hsub : {s₁ : PosSet N₁ G.queries₁ | (s₀, s₁) ∈ coinFreeBad β S N₀ N₁} ⊆
      {s₁ | ∃ j ∈ s₁.1,
        Closed β (lowFinal S) G.lanes₁ (posOf β s₀) (s₁.1.erase j) j} := fun s₁ hs₁ =>
    exists_closed_of_not_coinFree β (lowFinal S) hβ hL hd hdm hm hN hN₁ (by omega) (by omega)
      (posOf β s₀) s₁ hs₁
  refine (prob_mono _ hsub).trans ?_
  exact posLaw_exists_closed_le h₁ hq _ G.queries₀ fun Q hQ t htQ ht =>
    card_closed_le β (lowFinal S) hβ hd' hdm hN G.lanes₁ (posOf β s₀) hN₁ Q (by omega) t htQ ht

end Bound

/-! ## Recovery -/

section Recovery

attribute [local instance] zmodModule128

/-- At Recovery, `lowFinal` contains the final vectors supported on the first `80`
coordinates: the block-pad blocks are the coordinates from `80` on. -/
theorem recovery_lowFinal_of_low (u : Final F128 Geometry.recovery)
    (hu : ∀ i : Fin Geometry.recovery.finalWords, 80 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal recoveryS := fun i =>
  hu _ (by
    have h := recoveryBlk_block (i : Fin 176)
    change 80 ≤ ((recoveryBlk (.inr (.inr (.inr i))) : Fin Geometry.recovery.finalWords) : ℕ)
    omega)

/-- **At Recovery the part of `Level.Good` at level 1 without a coin fails with probability
at most `1036 / 65509`** (about `1.58 / 10 ^ 2`) over the opened positions: `37 · 28` over
`2 ^ 16 - 27`. No hypothesis on the positions. -/
theorem recovery_coinFreeBad_prob_le :
    (patternLaw (G := Geometry.recovery) (2 ^ 17) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure (coinFreeBad beta128 recoveryS (2 ^ 17) (2 ^ 16)) ≤
      1036 / 65509 := by
  have h := coinFreeBad_prob_le beta128 recoveryS linearIndependent_beta128 (d := 80)
    (by decide) (by decide) (by decide) (by decide) recovery_lowFinal_of_low (2 ^ 17) (2 ^ 16)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine h.trans_eq ?_
  have e1 : Geometry.recovery.queries₀ * Geometry.recovery.queries₁ = 1036 := by decide
  have e2 : 2 ^ 16 + 1 - Geometry.recovery.queries₁ = 65509 := by decide
  rw [e1, e2]
  norm_num

end Recovery

end PQZcash.Hinoki.ZK.CoinFreeBound

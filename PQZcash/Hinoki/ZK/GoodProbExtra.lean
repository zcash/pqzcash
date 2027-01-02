module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum.NatFactorial
public import PQZcash.Hinoki.ZK.GoodProbCoins

@[expose] public section

/-!
# The exceptional positions of level 1 beyond `structLow`, and their probability

The rank condition of level 1 fails for all field coins on a set of opened positions.
`structLow` is the part of it that the Gate 1 measurement saw (`notes/coverage-general.md`); the
public check `Prune.goodCheckPruned` drops a single on its patterns. This file defines a set
`extraWide` beyond it and bounds its probability under the law `patternLaw` of the opened positions.
The conditional completeness bound excludes `extraWide` (`Prune.CoinFreeIndepPruned`, which is not
proved). This is completeness of the retry policy. It says nothing about hiding.

## The sets

Level-1 positions are grouped in blocks `[2 ^ k, 2 ^ (k + 1))` and level-0 positions in blocks
`[2 ^ (k + lanes₁), 2 ^ (k + lanes₁ + 1))`. For a pattern `s`, `lev1Count k s` and `lev0Count k s`
count its positions in block `k`.

* `extraWide` is a set with a product form: a block `k ≥ 1` in which all `2 ^ k`
  level-1 positions are opened and one level-0 position, or all but one and more than
  `2 ^ (lanes₁ - 1)` level-0 positions, or one and more than `2 ^ lanes₁`.

## Results

* `posLaw_subset_le`: a uniform set of `q` among `P` positions contains a given set `A` with
  probability at most `(q / P) ^ |A|`.
* `posLaw_card_inter_ge_le`: it has `b` positions in `A` with probability at most
  `C(|A|, b) (q / P) ^ b`.
* `extraWide_prob_le`: the probability of `extraWide` is at most the sum of `wideBound` over the
  blocks.
* `recovery_extraWide_prob_le`: at Recovery, with `2 ^ 17` and `2 ^ 16` positions and blocks
  `1, …, 5`, that sum is at most `825 / 10 ^ 12`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle Disclosures NovelCoins
open scoped ENNReal

/-! ## A given set of positions is opened -/

section Subset

variable {P q : ℕ}

/-- The number of sets of `q` positions that contain `A`. -/
def supCount (P q : ℕ) (A : Finset (Fin P)) : ℕ :=
  (Finset.univ.filter fun s : PosSet P q => A ⊆ s.1).card

/-- Adding one position outside `A` gives the same count for every such position. -/
theorem supCount_insert_eq (A : Finset (Fin P)) {i j : Fin P} (hi : i ∉ A) (hj : j ∉ A) :
    supCount P q (insert i A) = supCount P q (insert j A) := by
  let e : PosSet P q → PosSet P q := fun s =>
    ⟨s.1.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map]; exact s.2⟩
  have he : ∀ s, e (e s) = s := by
    intro s
    refine Subtype.ext ?_
    simp only [e, Finset.map_map]
    ext x
    simp
  have key : ∀ (a b : Fin P), a ∉ A → b ∉ A → ∀ s : PosSet P q, insert a A ⊆ s.1 →
      insert b A ⊆ (s.1.map (Equiv.swap a b).toEmbedding) := by
    intro a b ha hb s hs x hx
    rw [Finset.mem_map_equiv]
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · simpa using hs (Finset.mem_insert_self a A)
    · have hxa : x ≠ a := fun h => ha (h ▸ hxA)
      have hxb : x ≠ b := fun h => hb (h ▸ hxA)
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact hs (Finset.mem_insert_of_mem hxA)
  refine Finset.card_bij' (fun s _ => e s) (fun s _ => e s) ?_ ?_ (fun s _ => he s)
    (fun s _ => he s)
  · intro s hs
    have h1 : insert i A ⊆ s.1 := by simpa using hs
    simpa [e] using key i j hi hj s h1
  · intro s hs
    have h1 : insert j A ⊆ s.1 := by simpa using hs
    have h2 := key j i hj hi s h1
    rw [Equiv.swap_comm] at h2
    simpa [e] using h2

/-- Counting the pairs of a set that contains `A` and one more of its positions in two ways. -/
theorem supCount_insert_mul (A : Finset (Fin P)) {i : Fin P} (hi : i ∉ A) :
    (P - A.card) * supCount P q (insert i A) = (q - A.card) * supCount P q A := by
  classical
  have h1 : ∑ j ∈ Aᶜ, supCount P q (insert j A) = (P - A.card) * supCount P q (insert i A) := by
    rw [Finset.sum_congr rfl fun j hj => supCount_insert_eq A (Finset.mem_compl.mp hj) hi,
      Finset.sum_const, Finset.card_compl, Fintype.card_fin, smul_eq_mul]
  have h2 : ∑ j ∈ Aᶜ, supCount P q (insert j A) = (q - A.card) * supCount P q A := by
    simp only [supCount, Finset.card_filter]
    rw [Finset.sum_comm]
    have hin : ∀ s : PosSet P q, (∑ j ∈ Aᶜ, if insert j A ⊆ s.1 then 1 else 0) =
        if A ⊆ s.1 then q - A.card else 0 := by
      intro s
      rw [← Finset.card_filter]
      split_ifs with hA
      · have e : Aᶜ.filter (fun j => insert j A ⊆ s.1) = s.1 \ A := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_compl, Finset.insert_subset_iff,
            Finset.mem_sdiff]
          tauto
        rw [e, Finset.card_sdiff_of_subset hA, s.2]
      · have e : Aᶜ.filter (fun j => insert j A ⊆ s.1) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_compl, Finset.insert_subset_iff,
            Finset.notMem_empty, iff_false]
          tauto
        rw [e, Finset.card_empty]
    rw [Finset.sum_congr rfl fun s _ => hin s, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]
    simp
  rw [← h1, h2]

/-- The sets that contain `A` are at most a `(q / P) ^ |A|` fraction of all sets. -/
theorem supCount_mul_pow_le (h : q ≤ P) (A : Finset (Fin P)) :
    supCount P q A * P ^ A.card ≤ q ^ A.card * Fintype.card (PosSet P q) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [supCount]
  | insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have hlt : A.card < P := by
      have h1 := Finset.card_le_univ (insert i A)
      rw [Finset.card_insert_of_notMem hi, Fintype.card_fin] at h1
      omega
    have hmul := supCount_insert_mul (q := q) A hi
    have hpos : 0 < P - A.card := Nat.sub_pos_of_lt hlt
    have hqp : (q - A.card) * P ≤ q * (P - A.card) := by
      rw [Nat.sub_mul, Nat.mul_sub]
      refine Nat.sub_le_sub_left ?_ _
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ h
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (P - A.card) * (supCount P q (insert i A) * P ^ (A.card + 1))
        = ((P - A.card) * supCount P q (insert i A)) * P ^ (A.card + 1) := by ring
      _ = (q - A.card) * P * (supCount P q A * P ^ A.card) := by rw [hmul]; ring
      _ ≤ (q - A.card) * P * (q ^ A.card * Fintype.card (PosSet P q)) :=
        Nat.mul_le_mul_left _ ih
      _ ≤ q * (P - A.card) * (q ^ A.card * Fintype.card (PosSet P q)) :=
        Nat.mul_le_mul_right _ hqp
      _ = (P - A.card) * (q ^ (A.card + 1) * Fintype.card (PosSet P q)) := by ring

/-- **A given set `A` of positions is opened with probability at most `(q / P) ^ |A|`.** -/
theorem posLaw_subset_le (h : q ≤ P) (A : Finset (Fin P)) :
    (posLaw P q h).toOuterMeasure {s | A ⊆ s.1} ≤ ((q : ℝ≥0∞) / P) ^ A.card := by
  classical
  have := posSet_nonempty h
  rcases Nat.eq_zero_or_pos P with hP | hP
  · subst hP
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    rw [Finset.card_empty, pow_zero]
    exact prob_le_one _ _
  rw [posLaw, uniform_apply_set, Set.ncard_eq_toFinset_card']
  have hset : ({s : PosSet P q | A ⊆ s.1}).toFinset =
      Finset.univ.filter fun s : PosSet P q => A ⊆ s.1 := by
    ext s
    simp
  rw [hset]
  have hc0 : (Fintype.card (PosSet P q) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card (PosSet P q) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hP0 : (P : ℝ≥0∞) ^ A.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hP.ne')
  have hPt : (P : ℝ≥0∞) ^ A.card ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hpow : ((q : ℝ≥0∞) / P) ^ A.card = (q : ℝ≥0∞) ^ A.card / (P : ℝ≥0∞) ^ A.card := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv]
  rw [hpow]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPt), mul_comm _
    ((q : ℝ≥0∞) ^ A.card)]
  exact_mod_cast supCount_mul_pow_le h A

/-- **A uniform set has `b` positions in `A` with probability at most
`C(|A|, b) (q / P) ^ b`.** By the union bound over the subsets of `A` of size `b`. -/
theorem posLaw_card_inter_ge_le (h : q ≤ P) (A : Finset (Fin P)) (b : ℕ) :
    (posLaw P q h).toOuterMeasure {s | b ≤ (s.1 ∩ A).card} ≤
      (A.card.choose b : ℝ≥0∞) * ((q : ℝ≥0∞) / P) ^ b := by
  classical
  have hsub : {s : PosSet P q | b ≤ (s.1 ∩ A).card} ⊆
      ⋃ T : ↥(A.powersetCard b), {s : PosSet P q | (T : Finset (Fin P)) ⊆ s.1} := by
    intro s hs
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := s.1 ∩ A) (n := b) hs
    exact Set.mem_iUnion.mpr ⟨⟨T, Finset.mem_powersetCard.mpr
      ⟨hT.trans Finset.inter_subset_right, hTc⟩⟩, hT.trans Finset.inter_subset_left⟩
  refine (prob_mono _ hsub).trans ?_
  have hun := prob_iUnion_le_card (posLaw P q h)
    (fun T : ↥(A.powersetCard b) => {s : PosSet P q | (T : Finset (Fin P)) ⊆ s.1})
    (ε := ((q : ℝ≥0∞) / P) ^ b) fun T => by
      have h1 := posLaw_subset_le h (T : Finset (Fin P))
      rwa [(Finset.mem_powersetCard.mp T.2).2] at h1
  rwa [Fintype.card_coe, Finset.card_powersetCard] at hun

end Subset

/-! ## Blocks of positions -/

section Blocks

/-- The positions among `P` with index in `[lo, hi)`. -/
def posBlock (P lo hi : ℕ) : Finset (Fin P) :=
  Finset.univ.filter fun i => lo ≤ (i : ℕ) ∧ (i : ℕ) < hi

/-- Membership in `posBlock`: a position is in the block exactly when its index lies in
`[lo, hi)`. Used to map the block into `Finset.Ico lo hi` in `card_posBlock_le`. -/
theorem mem_posBlock {P lo hi : ℕ} {i : Fin P} :
    i ∈ posBlock P lo hi ↔ lo ≤ (i : ℕ) ∧ (i : ℕ) < hi := by
  simp [posBlock]

/-- A block `[lo, hi)` holds at most `hi - lo` positions. `patternLaw_block_le` uses it to
bound the number of ways to choose opened positions inside one block. -/
theorem card_posBlock_le (P lo hi : ℕ) : (posBlock P lo hi).card ≤ hi - lo := by
  have hinj : Set.InjOn (fun i : Fin P => (i : ℕ)) (posBlock P lo hi : Set (Fin P)) :=
    fun x _ y _ hxy => Fin.ext hxy
  have hmaps : Set.MapsTo (fun i : Fin P => (i : ℕ)) (posBlock P lo hi : Set (Fin P))
      (Finset.Ico lo hi) := by
    intro i hi'
    simpa using mem_posBlock.mp hi'
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Nat.card_Ico lo hi)

variable {q : ℕ}

/-- The number of opened level-1 positions in the block `[2 ^ k, 2 ^ (k + 1))`. -/
def lev1Count (P₁ k : ℕ) (s : PosSet P₁ q) : ℕ :=
  (s.1 ∩ posBlock P₁ (2 ^ k) (2 ^ (k + 1))).card

/-- The number of opened level-0 positions in the block `[2 ^ (k + L), 2 ^ (k + L + 1))`. -/
def lev0Count (P₀ L k : ℕ) (s : PosSet P₀ q) : ℕ :=
  (s.1 ∩ posBlock P₀ (2 ^ (k + L)) (2 ^ (k + L + 1))).card

end Blocks

/-! ## The sets of patterns -/

section Sets

variable (G : Geometry) (P₀ P₁ : ℕ)

/-- The patterns of block `k` with a product form: all `2 ^ k` level-1 positions of the block
and one level-0 position, or all but one and more than `2 ^ (lanes₁ - 1)` level-0 positions,
or one and more than `2 ^ lanes₁`. -/
def wide (k : ℕ) : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁) :=
  {s | (2 ^ k ≤ lev1Count P₁ k s.2 ∧ 1 ≤ lev0Count P₀ G.lanes₁ k s.1) ∨
    (2 ^ k - 1 ≤ lev1Count P₁ k s.2 ∧ 2 ^ (G.lanes₁ - 1) + 1 ≤ lev0Count P₀ G.lanes₁ k s.1) ∨
    (1 ≤ lev1Count P₁ k s.2 ∧ 2 ^ G.lanes₁ + 1 ≤ lev0Count P₀ G.lanes₁ k s.1)}

/-- The patterns of `wide` in a block `1, …, nb`. -/
def extraWide (nb : ℕ) : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁) :=
  {s | ∃ k, k < nb ∧ s ∈ wide G P₀ P₁ (k + 1)}

end Sets

/-! ## The probability of the wide patterns -/

section Prob

variable (G : Geometry) (P₀ P₁ : ℕ) (h₀ : G.queries₀ ≤ P₀) (h₁ : G.queries₁ ≤ P₁)

/-- A block has `a` opened level-1 positions and `b` opened level-0 positions with probability
at most the product of the two counts. -/
theorem patternLaw_block_le (k a b : ℕ) :
    (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure
        {s | a ≤ lev1Count P₁ k s.2 ∧ b ≤ lev0Count P₀ G.lanes₁ k s.1} ≤
      (((2 ^ k).choose a : ℕ) : ℝ≥0∞) * ((G.queries₁ : ℝ≥0∞) / P₁) ^ a *
        ((((2 ^ (k + G.lanes₁)).choose b : ℕ) : ℝ≥0∞) * ((G.queries₀ : ℝ≥0∞) / P₀) ^ b) := by
  have hprod := prodLaw_prob_prod_le (posLaw P₀ G.queries₀ h₀) (posLaw P₁ G.queries₁ h₁)
    {s | b ≤ lev0Count P₀ G.lanes₁ k s} {s | a ≤ lev1Count P₁ k s}
  refine (prob_mono _ fun s hs => ?_).trans (hprod.trans ?_)
  · exact ⟨hs.2, hs.1⟩
  rw [mul_comm]
  refine mul_le_mul' ?_ ?_
  · refine (posLaw_card_inter_ge_le h₁ _ a).trans (mul_le_mul_left ?_ _)
    have hc : (posBlock P₁ (2 ^ k) (2 ^ (k + 1))).card ≤ 2 ^ k := by
      refine (card_posBlock_le _ _ _).trans_eq ?_
      rw [pow_succ]
      omega
    exact_mod_cast Nat.choose_le_choose a hc
  · refine (posLaw_card_inter_ge_le h₀ _ b).trans (mul_le_mul_left ?_ _)
    have hc : (posBlock P₀ (2 ^ (k + G.lanes₁)) (2 ^ (k + G.lanes₁ + 1))).card ≤
        2 ^ (k + G.lanes₁) := by
      refine (card_posBlock_le _ _ _).trans_eq ?_
      rw [pow_succ]
      omega
    exact_mod_cast Nat.choose_le_choose b hc

/-- The bound for the patterns `wide` of block `k`, with `p₀` and `p₁` the probabilities
`queries / positions` of the two levels and `L` lane bits at level 1. -/
noncomputable def wideBound (L : ℕ) (p₀ p₁ : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  (((2 ^ k).choose (2 ^ k) : ℕ) : ℝ≥0∞) * p₁ ^ 2 ^ k *
      ((((2 ^ (k + L)).choose 1 : ℕ) : ℝ≥0∞) * p₀ ^ 1) +
    ((((2 ^ k).choose (2 ^ k - 1) : ℕ) : ℝ≥0∞) * p₁ ^ (2 ^ k - 1) *
        ((((2 ^ (k + L)).choose (2 ^ (L - 1) + 1) : ℕ) : ℝ≥0∞) * p₀ ^ (2 ^ (L - 1) + 1)) +
      (((2 ^ k).choose 1 : ℕ) : ℝ≥0∞) * p₁ ^ 1 *
        ((((2 ^ (k + L)).choose (2 ^ L + 1) : ℕ) : ℝ≥0∞) * p₀ ^ (2 ^ L + 1)))

/-- The patterns `wide` of block `k` have probability at most `wideBound`. -/
theorem wide_prob_le (k : ℕ) :
    (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure (wide G P₀ P₁ k) ≤
      wideBound G.lanes₁ ((G.queries₀ : ℝ≥0∞) / P₀) ((G.queries₁ : ℝ≥0∞) / P₁) k := by
  have hsub : wide G P₀ P₁ k ⊆
      {s | 2 ^ k ≤ lev1Count P₁ k s.2 ∧ 1 ≤ lev0Count P₀ G.lanes₁ k s.1} ∪
        ({s | 2 ^ k - 1 ≤ lev1Count P₁ k s.2 ∧
            2 ^ (G.lanes₁ - 1) + 1 ≤ lev0Count P₀ G.lanes₁ k s.1} ∪
          {s | 1 ≤ lev1Count P₁ k s.2 ∧ 2 ^ G.lanes₁ + 1 ≤ lev0Count P₀ G.lanes₁ k s.1}) :=
    fun s hs => hs
  exact (prob_mono _ hsub).trans (prob_union_le_add _ (patternLaw_block_le G P₀ P₁ h₀ h₁ k _ _)
    (prob_union_le_add _ (patternLaw_block_le G P₀ P₁ h₀ h₁ k _ _)
      (patternLaw_block_le G P₀ P₁ h₀ h₁ k _ _)))

/-- **The patterns `extraWide` have probability at most the sum of `wideBound` over the blocks
`1, …, nb`.** -/
theorem extraWide_prob_le (nb : ℕ) :
    (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure (extraWide G P₀ P₁ nb) ≤
      ∑ k ∈ Finset.range nb,
        wideBound G.lanes₁ ((G.queries₀ : ℝ≥0∞) / P₀) ((G.queries₁ : ℝ≥0∞) / P₁) (k + 1) := by
  have hsub : extraWide G P₀ P₁ nb ⊆ ⋃ k : Fin nb, wide G P₀ P₁ ((k : ℕ) + 1) := by
    rintro s ⟨k, hk, hs⟩
    exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hs⟩
  refine (prob_mono _ hsub).trans
    ((MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_)
  rw [← Fin.sum_univ_eq_sum_range fun k =>
    wideBound G.lanes₁ ((G.queries₀ : ℝ≥0∞) / P₀) ((G.queries₁ : ℝ≥0∞) / P₁) (k + 1)]
  exact Finset.sum_le_sum fun k _ => wide_prob_le G P₀ P₁ h₀ h₁ _

end Prob

/-! ## Recovery -/

section Recovery

/-- `wideBound` with real arguments. -/
noncomputable def wideBoundReal (L : ℕ) (p₀ p₁ : ℝ) (k : ℕ) : ℝ :=
  (((2 ^ k).choose (2 ^ k) : ℕ) : ℝ) * p₁ ^ 2 ^ k *
      ((((2 ^ (k + L)).choose 1 : ℕ) : ℝ) * p₀ ^ 1) +
    ((((2 ^ k).choose (2 ^ k - 1) : ℕ) : ℝ) * p₁ ^ (2 ^ k - 1) *
        ((((2 ^ (k + L)).choose (2 ^ (L - 1) + 1) : ℕ) : ℝ) * p₀ ^ (2 ^ (L - 1) + 1)) +
      (((2 ^ k).choose 1 : ℕ) : ℝ) * p₁ ^ 1 *
        ((((2 ^ (k + L)).choose (2 ^ L + 1) : ℕ) : ℝ) * p₀ ^ (2 ^ L + 1)))

/-- One term of `wideBound` with real arguments. -/
theorem wideTerm_ofReal (n m a b : ℕ) {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) :
    (n : ℝ≥0∞) * ENNReal.ofReal p₁ ^ a * ((m : ℝ≥0∞) * ENNReal.ofReal p₀ ^ b) =
      ENNReal.ofReal ((n : ℝ) * p₁ ^ a * ((m : ℝ) * p₀ ^ b)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hp₁, ENNReal.ofReal_pow hp₀]

/-- `wideBoundReal` is nonnegative for nonnegative probabilities, so its sum over blocks can
be moved inside `ENNReal.ofReal`, as `extraWide_prob_le_of_real` does. -/
theorem wideBoundReal_nonneg (L : ℕ) {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (k : ℕ) :
    0 ≤ wideBoundReal L p₀ p₁ k := by
  unfold wideBoundReal
  positivity

/-- For nonnegative real probabilities, `wideBound` is the image of `wideBoundReal` under
`ENNReal.ofReal`. This moves the Recovery bounds from `ℝ≥0∞` to `ℝ`, where `norm_num` can
evaluate them. -/
theorem wideBound_ofReal (L : ℕ) {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (k : ℕ) :
    wideBound L (ENNReal.ofReal p₀) (ENNReal.ofReal p₁) k =
      ENNReal.ofReal (wideBoundReal L p₀ p₁ k) := by
  unfold wideBound wideBoundReal
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), wideTerm_ofReal _ _ _ _ hp₀ hp₁,
    wideTerm_ofReal _ _ _ _ hp₀ hp₁, wideTerm_ofReal _ _ _ _ hp₀ hp₁]

/-- **The patterns `extraWide` have probability at most `a / b`, when the real sum of
`wideBoundReal` over the blocks `1, …, nb` is at most `a / b`.** The two probabilities `p₀` and
`p₁` are the real quotients `queries / positions` of the two levels. It is `extraWide_prob_le`
with the sum moved from `ℝ≥0∞` to `ℝ`, where `norm_num` evaluates it: the per-key bounds
(`recovery_extraWide_prob_le` here, and those of `KeyOpeningComplete`, `KeyOpeningSwitchDegree`
and `KeySwitchOrchard/Complete`) are this theorem at their numbers. It says nothing about which
patterns are in `extraWide`. -/
theorem extraWide_prob_le_of_real (G : Geometry) (P₀ P₁ : ℕ) (h₀ : G.queries₀ ≤ P₀)
    (h₁ : G.queries₁ ≤ P₁) (nb : ℕ) {p₀ p₁ : ℝ} {a b : ℕ} (e₀ : (G.queries₀ : ℝ) / P₀ = p₀)
    (e₁ : (G.queries₁ : ℝ) / P₁ = p₁)
    (hsum : ∑ k ∈ Finset.range nb, wideBoundReal G.lanes₁ p₀ p₁ (k + 1) ≤ (a : ℝ) / b) :
    (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure (extraWide G P₀ P₁ nb) ≤ (a : ℝ≥0∞) / b := by
  have hp₀ : 0 ≤ p₀ := e₀ ▸ by positivity
  have hp₁ : 0 ≤ p₁ := e₁ ▸ by positivity
  have cast : ∀ q P : ℕ, q ≤ P → (q : ℝ≥0∞) / P = ENNReal.ofReal ((q : ℝ) / P) := by
    intro q P h
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · obtain rfl : q = 0 := Nat.le_zero.mp h
      simp
    · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hP), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
  refine (extraWide_prob_le G P₀ P₁ h₀ h₁ nb).trans ?_
  rw [cast _ _ h₀, cast _ _ h₁, e₀, e₁]
  simp only [wideBound_ofReal _ hp₀ hp₁]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => wideBoundReal_nonneg _ hp₀ hp₁ _]
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at the Recovery numbers. The block
`1` gives `(28 / 2 ^ 16) ^ 2 * (16 * (37 / 2 ^ 17))`, about `8.2446 / 10 ^ 10`, and the rest
is below `10 ^ (-15)`. -/
theorem recovery_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (37 / 2 ^ 17) (28 / 2 ^ 16) (k + 1) ≤
      825 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At the Recovery geometry the patterns `extraWide` of the blocks `1, …, 5` have
probability at most `825 / 10 ^ 12`**, under `patternLaw` with `2 ^ 17` and `2 ^ 16`
positions. -/
theorem recovery_extraWide_prob_le :
    (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure
        (extraWide Geometry.recovery (2 ^ 17) (2 ^ 16) 5) ≤ 825 / 10 ^ 12 := by
  exact_mod_cast extraWide_prob_le_of_real Geometry.recovery (2 ^ 17) (2 ^ 16)
    (by decide) (by decide) 5 (p₀ := 37 / 2 ^ 17) (p₁ := 28 / 2 ^ 16) (a := 825) (b := 10 ^ 12)
    (by norm_num [Geometry.recovery]) (by norm_num [Geometry.recovery])
    (by exact_mod_cast recovery_wideBoundReal_sum_le)

end Recovery

end PQZcash.Hinoki.ZK.GoodProb

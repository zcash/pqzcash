module

public import PQZcash.Hinoki.ZK.CoinFreeTier2Count

@[expose] public section

/-!
# The part of `Level.Good` without a coin fails rarely: the terms of a sharper bound

`CoinFreeBound.lean` bounds the probability of `GoodProb.coinFreeBad`, the opened positions at
which the part of `Level.Good` at level 1 without a coin fails, by `1036 / 65509` at Recovery,
about `1.58 / 10 ^ 2`. This file proves the parts of a sharper bound with no hypothesis on the
positions. `PruneStruct.lean` assembles them, for the singles that the public check keeps,
into `687 / 10 ^ 6` at Recovery. The file uses one fact of arithmetic of the basis
`Novel.beta128`, `recovery_row_eq_value`. It is completeness of the retry policy and says
nothing about hiding.

## The cases

Take a set `keep` of singles of opened positions of level 0, and suppose that the part
without a coin fails for it. One of three cases holds.

* The value of a kept single is equal, on the reached vectors, to the column of an opened
  position of level 1. At Recovery this holds exactly on `lowPairs`: position `0` or `1` is
  opened at level 1 and a position of the block `0` or `1` of eight positions at level 0.
  These are the pairs of `GoodProb.structLow` and the pairs of position `0` of level 1 with
  position `0` or `1` of level 0. The public check drops these singles, so this case does not
  occur for it.
* `pairBad`: two opened columns are closed over the other `26`, or a value is in the span of the
  opened columns and needs two of them. Probability at most
  `(C(37, 2) + 37) · 28 · 27 / (65509 · 65510)`, about `1.24 / 10 ^ 4`.
* Two opened positions of level 0 are in one block of eight (`crowded`). Probability at most
  `2 ^ 14 · 28 · 37 · 36 / (131036 · 131037)`, and given the positions of level 0 the part
  without a coin fails with probability at most `1036 / 65509`. The product is about
  `5.63 / 10 ^ 4`.

## Results

* `exists_rowValue_or_pairBad`: outside `crowded`, the first case or `pairBad`.
* `pairBad_prob_le`: the bound of `pairBad`, for any basis that is linearly independent over
  `ZMod 2`.
* `coinFreeBad_snd_prob_le`: the second factor of the third case.
* `structLow_subset_lowPairs`: the patterns of `structLow` are patterns of `lowPairs`.
* `recovery_value_eq_row_of_low`, `recovery_low_of_value_eq_row`: at Recovery a value is a column
  on the reached vectors exactly at the pairs of `lowPairs`, and then on all vectors.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  GoodProb

open scoped ENNReal

/-! ## The inclusion -/

section Bound

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

/-- The opened positions at which two columns of level 1 are closed over the others, or the value
of a position of level 0 is in the span of the columns and needs two of them. -/
def pairBad (S : Placement G) (N₀ N₁ : ℕ) :
    Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) :=
  {s | PairClosed β (lowFinal S) G.lanes₁ (posOf β s.1) s.2.1 ∨
    ∃ a, ValuePair β (lowFinal S)
      ((typeVal β G.lanes₁ G.finalWords (posOf β s.1 a)).domRestrict (lowFinal S)) s.2.1}

/-- The sets of positions of level 0 with two positions in one block of `2 ^ lanes₁`. -/
def crowded (G : Geometry) (N₀ : ℕ) : Set (PosSet N₀ G.queries₀) :=
  {s | ¬ Simple (2 ^ G.lanes₁) s}

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **If the part without a coin fails for a subset `keep` of the singles of level 0, in
distinct blocks, then a kept value is a column or the pattern is in `pairBad`.** -/
theorem exists_rowValue_or_pairBad (S : Placement G)
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL2 : 2 ≤ G.lanes₁)
    (hL : G.lanes₁ < n) (hd : d ≤ 2 ^ (n - G.lanes₁)) (hdm : d ≤ G.finalWords)
    (hm : 1 < G.finalWords) (hd0 : 0 < d)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    {N₀ N₁ : ℕ} (hN₀ : N₀ ≤ 2 ^ n) (hN₁ : N₁ ≤ 2 ^ n) (hq₀ : G.queries₀ ≤ d)
    (hq₁ : G.queries₁ ≤ d) (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁)
    (keep : Set (Fin G.queries₀)) (hs : Simple (2 ^ G.lanes₁) s.1)
    (hbad : ¬ CoinFree (lowFinal S) (rows₁ β G (posOf β s.2))
      ((fun a => shiftPoint β 0 G.lanes₁ G.finalWords (posOf β s.1 a)) '' keep)) :
    (∃ a ∈ keep, ∃ j ∈ s.2.1,
      (typeVal β G.lanes₁ G.finalWords (posOf β s.1 a)).domRestrict (lowFinal S) =
        columnAt β (lowFinal S) j) ∨ s ∈ pairBad β S N₀ N₁ := by
  rcases exists_of_not_coinFree_simple β (lowFinal S) hβ hL2 hL hd hdm hm hd0 hN hN₁ hq₀ hq₁
    (posOf β s.1) s.2 keep (injective_shatVal_of_simple β hβ hL hN₀ s.1 hs) hbad with
    h | h | ⟨a, -, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, h⟩)

/-! ## The probabilities -/

/-- **`pairBad` has probability at most
`(C(q₀, 2) + q₀) · q₁ (q₁ - 1) / ((N₁ + 1 - q₁) (N₁ + 2 - q₁))`**, written as two terms. -/
theorem pairBad_prob_le (S : Placement G)
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hd : d ≤ 2 ^ n)
    (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (h₀ : G.queries₀ ≤ N₀) (h₁ : G.queries₁ ≤ N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (hq : 2 ≤ G.queries₁) (hqd : G.queries₀ + G.queries₁ ≤ d) (hqd' : G.queries₁ + 2 ≤ d) :
    (patternLaw N₀ N₁ h₀ h₁).toOuterMeasure (pairBad β S N₀ N₁) ≤
      ((G.queries₀.choose 2 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
          (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞) +
        (G.queries₀ : ℝ≥0∞) * (((1 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
          (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞)) := by
  refine prodLaw_prob_le_of_forall_fst _ _ _ fun s₀ => ?_
  have hset : {s₁ : PosSet N₁ G.queries₁ | (s₀, s₁) ∈ pairBad β S N₀ N₁} =
      {s₁ | PairClosed β (lowFinal S) G.lanes₁ (posOf β s₀) s₁.1} ∪
        ⋃ a : Fin G.queries₀, {s₁ | ValuePair β (lowFinal S)
          ((typeVal β G.lanes₁ G.finalWords (posOf β s₀ a)).domRestrict (lowFinal S)) s₁.1} := by
    ext s₁
    simp [pairBad]
  rw [hset]
  refine prob_union_le_add _
    (pairClosed_prob_le β (lowFinal S) hβ hd hdm hN G.lanes₁ (posOf β s₀) hN₁ h₁ hq hqd) ?_
  refine (prob_iUnion_le_card _ _ fun a =>
    valuePair_prob_le β (lowFinal S) hβ hd hdm hN _ hN₁ h₁ hq hqd').trans_eq ?_
  rw [Fintype.card_fin]

/-- For every set of opened positions of level 0, the part without a coin fails with
probability at most `queries₀ · queries₁ / (N₁ + 1 - queries₁)` over the positions of
level 1. This is the bound of `coinFreeBad_prob_le`, before the average. -/
theorem coinFreeBad_snd_prob_le (S : Placement G)
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL : G.lanes₁ < n)
    (hd : d ≤ 2 ^ (n - G.lanes₁)) (hdm : d ≤ G.finalWords) (hm : 1 < G.finalWords)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (h₁ : G.queries₁ ≤ N₁) (hN₁ : N₁ ≤ 2 ^ n) (hq : 0 < G.queries₁)
    (hqd : G.queries₀ + G.queries₁ ≤ d) (s₀ : PosSet N₀ G.queries₀) :
    (posLaw N₁ G.queries₁ h₁).toOuterMeasure {s₁ | (s₀, s₁) ∈ coinFreeBad β S N₀ N₁} ≤
      ((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞) := by
  have hd' : d ≤ 2 ^ n := hd.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le n G.lanes₁))
  have hsub : {s₁ : PosSet N₁ G.queries₁ | (s₀, s₁) ∈ coinFreeBad β S N₀ N₁} ⊆
      {s₁ | ∃ j ∈ s₁.1,
        Closed β (lowFinal S) G.lanes₁ (posOf β s₀) (s₁.1.erase j) j} := fun s₁ hs₁ =>
    exists_closed_of_not_coinFree β (lowFinal S) hβ hL hd hdm hm hN hN₁ (by omega) (by omega)
      (posOf β s₀) s₁ hs₁
  refine (prob_mono _ hsub).trans ?_
  exact posLaw_exists_closed_le h₁ hq _ G.queries₀ fun Q hQ t htQ ht =>
    card_closed_le β (lowFinal S) hβ hd' hdm hN G.lanes₁ (posOf β s₀) hN₁ Q (by omega) t htQ ht

end Bound

/-! ## The pairs of a column and a value with low indices -/

section LowPairs

variable (G : Geometry) (P₀ P₁ : ℕ)

/-- The patterns with position `0` or `1` opened at level 1 and, at level 0, a position of
the block of `2 ^ lanes₁` positions with that index. -/
def lowPairs : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁) :=
  {s | ∃ j ∈ s.2.1, (j : ℕ) ≤ 1 ∧ ∃ i ∈ s.1.1, (i : ℕ) / 2 ^ G.lanes₁ = j}

/-- The patterns of `structLow` are patterns of `lowPairs`. The others are position `0` of
level 1 with position `0` or `1` of level 0. -/
theorem structLow_subset_lowPairs : structLow G P₀ P₁ ⊆ lowPairs G P₀ P₁ := by
  rintro s (⟨⟨j, hj, hj0⟩, i, hi, -, hhi⟩ | ⟨⟨j, hj, hj1⟩, i, hi, hlo, hhi⟩)
  · exact ⟨j, hj, by omega, i, hi, by rw [hj0]; exact Nat.div_eq_of_lt hhi⟩
  · refine ⟨j, hj, by omega, i, hi, ?_⟩
    rw [hj1]
    refine Nat.div_eq_of_lt_le (by simpa using hlo) ?_
    rw [pow_succ] at hhi
    omega

end LowPairs

/-! ## Recovery -/

section Recovery

attribute [local instance] zmodModule128

variable {B : Type*} [AddCommMonoid B]

/-- Index `0` has no set bits, so its field element is `0`. Used for position `0` in
`recovery_value_eq_row_of_low`. -/
theorem bitsPoint_zero (γ : ℕ → B) : bitsPoint γ 0 = 0 := by
  simp [bitsPoint]

/-- Index `1` has only bit `0` set, so its field element is the first basis element. Used for
position `1` in `recovery_value_eq_row_of_low`. -/
theorem bitsPoint_one (γ : ℕ → B) : bitsPoint γ 1 = γ 0 := by
  simp [bitsPoint]

/-- The basis `beta128` twisted three times is linearly independent over `ZMod 2`. -/
theorem linearIndependent_twist3_beta128 :
    LinearIndependent (ZMod 2) fun j : Fin 125 => twistBasis beta128 3 j :=
  linearIndependent_twistBasis beta128 linearIndependent_beta128 (k := 3) (r := 125)
    (by norm_num) (by norm_num)

/-- **For a position `j ≤ 1` of level 1 and a position `i` of level 0 in the block `j` of
eight positions, the value functional at `i` is the column at `j`**, on every final vector. -/
theorem recovery_value_eq_row_of_low {i j m : ℕ} (hj : j ≤ 1) (hi : i / 2 ^ 3 = j) :
    typeVal beta128 3 m (bitsPoint beta128 i) = typeVal beta128 0 m (bitsPoint beta128 j) := by
  have hτ : shatVal beta128 3 (bitsPoint beta128 i) = bitsPoint beta128 j := by
    rw [shatVal_bitsPoint beta128 linearIndependent_beta128 (by norm_num), hi]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [bitsPoint_zero, bitsPoint_zero]
    · rw [bitsPoint_one, bitsPoint_one,
        twistBasis_zero beta128 linearIndependent_beta128 (by norm_num), beta128_zero]
  refine typeVal_eq_of_shatVal_beta128 m ?_ hτ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact Or.inl (bitsPoint_zero _)
  · exact Or.inr ((bitsPoint_one _).trans beta128_zero)

/-- **If the column at a position `j < 2 ^ 16` of level 1 and the value at a position
`i < 2 ^ 17` of level 0 agree on the final vectors that the pads reach, then `j ≤ 1` and `i`
is in the block `j` of eight positions.** By `recovery_row_eq_value`. -/
theorem recovery_low_of_value_eq_row {i j : ℕ} (hi : i < 2 ^ 17) (hj : j < 2 ^ 16)
    (h : (typeVal beta128 3 Geometry.recovery.finalWords (bitsPoint beta128 i)).domRestrict
        (lowFinal recoveryS) =
      (typeVal beta128 0 Geometry.recovery.finalWords (bitsPoint beta128 j)).domRestrict
        (lowFinal recoveryS)) :
    j ≤ 1 ∧ i / 2 ^ 3 = j := by
  obtain ⟨hx, heq⟩ := recovery_row_eq_value h.symm
  have h1 : typeVal beta128 3 Geometry.recovery.finalWords (bitsPoint beta128 i)
        (Pi.single ⟨1, by decide⟩ 1) =
      typeVal beta128 0 Geometry.recovery.finalWords (bitsPoint beta128 j)
        (Pi.single ⟨1, by decide⟩ 1) := by
    rw [heq]
  rw [typeVal_single, typeVal_single] at h1
  have e3 : xVal beta128 (2 ^ 3 * 1) (bitsPoint beta128 i) =
      shatVal beta128 3 (bitsPoint beta128 i) := by
    rw [Nat.mul_one, xVal_two_pow]
  have e0 : xVal beta128 (2 ^ 0 * 1) (bitsPoint beta128 j) = bitsPoint beta128 j := by
    rw [Nat.mul_one, xVal_two_pow, shatVal]
    simp [sVal, beta128_zero]
  have hτ : bitsPoint (twistBasis beta128 3) (i / 2 ^ 3) = bitsPoint beta128 j := by
    rw [← shatVal_bitsPoint beta128 linearIndependent_beta128 (by norm_num)]
    exact e3.symm.trans (h1.trans e0)
  have hj128 : j < 2 ^ 128 := hj.trans (by norm_num)
  have hi125 : i / 2 ^ 3 < 2 ^ 125 := lt_of_le_of_lt (Nat.div_le_self _ _) (hi.trans (by norm_num))
  rcases hx with hx | hx
  · have hj0 : j = 0 := bitsPoint_inj beta128 linearIndependent_beta128 hj128 (by norm_num)
      (hx.trans (bitsPoint_zero _).symm)
    rw [hx] at hτ
    have hi0 := bitsPoint_inj _ linearIndependent_twist3_beta128 hi125 (by norm_num)
      (hτ.trans (bitsPoint_zero _).symm)
    omega
  · have hj1 : j = 1 := bitsPoint_inj beta128 linearIndependent_beta128 hj128 (by norm_num)
      (hx.trans (beta128_zero.symm.trans (bitsPoint_one _).symm))
    rw [hx] at hτ
    have hi1 := bitsPoint_inj _ linearIndependent_twist3_beta128 hi125 (by norm_num)
      (hτ.trans ((twistBasis_zero beta128 linearIndependent_beta128 (by norm_num)).symm.trans
        (bitsPoint_one _).symm))
    omega

end Recovery

end PQZcash.Hinoki.ZK.CoinFreeBound

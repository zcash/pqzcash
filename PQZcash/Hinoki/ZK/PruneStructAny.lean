module

public import PQZcash.Hinoki.ZK.PruneStruct

@[expose] public section

/-!
# A value of level 0 is a column of level 1 only at positions `0` and `1`, for any final length

`CoinFreeCoincide.lean`, `CoinFreeTier2Bound.lean` and `PruneStruct.lean` prove, for the basis
`beta128` and the Recovery geometry with 256 final words: a column of level 1 and a value
functional of level 0 that agree on the final vectors that the pads reach are equal on every
final vector, the column is at position `0` or `1`, and the position of level 0 is in the block of
eight positions with that index. So `Prune.prune` drops a single exactly on the patterns
`lowPairs`.

None of this reads the number of final words. This file proves the same statements for every
geometry with three rounds at level 1 and every placement whose reached final vectors contain
those supported on the first `d` coordinates, for `3 ≤ d`. The proofs use the unit vectors `1`
and `2` only. The positions are any indices below `2 ^ 128`.

The number of rounds of level 1 enters through one inequality of `F128`,
`CoinFreeBound.CoincideNe`, which the kernel checks for the basis twisted three times
(`coincide_ne_beta128`) and four times (`coincide_ne_beta128_four`). The first two statements
below are proved once for any number `L` of rounds with `CoincideNe L`; their forms for three
rounds are the case `L = 3`, and `beta128_value_eq_row_full_four` is the case of 16 lanes at
level 1. The statements that say which singles `Prune.prune` drops are for three rounds only.

## Results

* `CoinFreeBound.beta128_row_eq_value_of_ne` and its case `CoinFreeBound.beta128_row_eq_value`;
  `CoinFreeBound.beta128_low_of_value_eq_row`.
* `beta128_value_eq_row_full_of_ne` and its cases `beta128_value_eq_row_full` (three rounds) and
  `beta128_value_eq_row_full_four` (four rounds); `beta128_value_eq_row_iff`: the hypothesis
  `hfull` of `coinFreeBadPruned_tier2_prob_le`.
* `beta128_mem_prune_iff`, `beta128_exists_pruned_iff`, `beta128_structLow_exists_pruned`, for
  three rounds.

The hypotheses on the placement are those of `CoinFreeBound.coinFreeBad_prob_le`: `hdm` and
`hN`. Nothing here is a probability.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb

section Any

attribute [local instance] zmodModule128

variable {G : Geometry} (S : Placement G) {d : ℕ}

/-- **A column of level 1 at `x` and a value functional of type `L` at `y` that agree on the
final vectors that the pads reach are equal on every final vector, and `x` is `0` or `1`**, for
`L` rounds at level 1 with `CoincideNe L` and any number of final words. `hN`: the reached
vectors contain those supported on the first `d ≥ 3` coordinates. The proof uses the unit vectors
`1` and `2` only. -/
theorem beta128_row_eq_value_of_ne {L : ℕ} (hL : L + 1 < 128) (hne : CoincideNe L) (hd : 3 ≤ d)
    (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    {x y : F128}
    (h : (typeVal beta128 0 G.finalWords x).domRestrict (lowFinal S) =
      (typeVal beta128 L G.finalWords y).domRestrict (lowFinal S)) :
    (x = 0 ∨ x = 1) ∧ typeVal beta128 L G.finalWords y = typeVal beta128 0 G.finalWords x := by
  have hmem : ∀ i : Fin G.finalWords, (i : ℕ) < d →
      (Pi.single i 1 : Final F128 G) ∈ lowFinal S := fun i hi =>
    hN _ fun j hj => Pi.single_eq_of_ne (fun e => by
      rw [e] at hj
      omega) _
  have hval : ∀ i : Fin G.finalWords, (i : ℕ) < d →
      xVal beta128 (2 ^ 0 * (i : ℕ)) x = xVal beta128 (2 ^ L * (i : ℕ)) y := fun i hi => by
    have h1 := LinearMap.congr_fun h ⟨_, hmem i hi⟩
    rw [LinearMap.domRestrict_apply, LinearMap.domRestrict_apply] at h1
    rwa [typeVal_single, typeVal_single] at h1
  have h1 := hval ⟨1, by omega⟩ (show 1 < d by omega)
  have h2 := hval ⟨2, by omega⟩ (show 2 < d by omega)
  change xVal beta128 (2 ^ 0 * 1) x = xVal beta128 (2 ^ L * 1) y at h1
  change xVal beta128 (2 ^ 0 * 2) x = xVal beta128 (2 ^ L * 2) y at h2
  rw [pow_zero, one_mul, mul_one] at h1
  rw [pow_zero, one_mul, ← pow_succ] at h2
  have h := row_eq_value_beta128_of_ne hL hne h1 h2
  exact ⟨h.1, typeVal_eq_of_shatVal_beta128_of_lt L _ (by omega) h.1 h.2⟩

/-- **A column of level 1 at `x` and a value functional of level 0 at `y` that agree on the final
vectors that the pads reach are equal on every final vector, and `x` is `0` or `1`**, for any
number of final words. `hN`: the reached vectors contain those supported on the first `d ≥ 3`
coordinates. -/
theorem beta128_row_eq_value (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    {x y : F128}
    (h : (typeVal beta128 0 G.finalWords x).domRestrict (lowFinal S) =
      (typeVal beta128 3 G.finalWords y).domRestrict (lowFinal S)) :
    (x = 0 ∨ x = 1) ∧ typeVal beta128 3 G.finalWords y = typeVal beta128 0 G.finalWords x :=
  beta128_row_eq_value_of_ne S (by norm_num) coincide_ne_beta128 hd hdm hN h

/-- **If the column at a position `j` of level 1 and the value at a position `i` of level 0 agree
on the final vectors that the pads reach, then `j ≤ 1` and `i` is in the block `j` of eight
positions**, for any number of final words and positions below `2 ^ 128`. By
`beta128_row_eq_value`. -/
theorem beta128_low_of_value_eq_row (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    {i j : ℕ} (hi : i < 2 ^ 128) (hj : j < 2 ^ 128)
    (h : (typeVal beta128 3 G.finalWords (bitsPoint beta128 i)).domRestrict (lowFinal S) =
      (typeVal beta128 0 G.finalWords (bitsPoint beta128 j)).domRestrict (lowFinal S)) :
    j ≤ 1 ∧ i / 2 ^ 3 = j := by
  obtain ⟨hx, heq⟩ := beta128_row_eq_value S hd hdm hN h.symm
  have h1 : typeVal beta128 3 G.finalWords (bitsPoint beta128 i)
        (Pi.single ⟨1, by omega⟩ 1) =
      typeVal beta128 0 G.finalWords (bitsPoint beta128 j) (Pi.single ⟨1, by omega⟩ 1) := by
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
  have hi125 : i / 2 ^ 3 < 2 ^ 125 :=
    Nat.div_lt_of_lt_mul (hi.trans_eq (by norm_num))
  rcases hx with hx | hx
  · have hj0 : j = 0 := bitsPoint_inj beta128 linearIndependent_beta128 hj (by norm_num)
      (hx.trans (bitsPoint_zero _).symm)
    rw [hx] at hτ
    have hi0 := bitsPoint_inj _ linearIndependent_twist3_beta128 hi125 (by norm_num)
      (hτ.trans (bitsPoint_zero _).symm)
    omega
  · have hj1 : j = 1 := bitsPoint_inj beta128 linearIndependent_beta128 hj (by norm_num)
      (hx.trans (beta128_zero.symm.trans (bitsPoint_one _).symm))
    rw [hx] at hτ
    have hi1 := bitsPoint_inj _ linearIndependent_twist3_beta128 hi125 (by norm_num)
      (hτ.trans ((twistBasis_zero beta128 linearIndependent_beta128 (by norm_num)).symm.trans
        (bitsPoint_one _).symm))
    omega

end Any

end PQZcash.Hinoki.ZK.CoinFreeBound

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb CoinFreeBound

section Any

attribute [local instance] zmodModule128

variable {G : Geometry} (S : Placement G) {d N₀ N₁ : ℕ}

/-- **A value of level 0 equal to a column of level 1 on the reached vectors is equal to it on
all final vectors**, for a geometry whose number of rounds at level 1 has `CoincideNe` and any
number of final words. This is the hypothesis `hfull` of `coinFreeBadPruned_tier2_prob_le`. -/
theorem beta128_value_eq_row_full_of_ne (hL : G.lanes₁ + 1 < 128) (hne : CoincideNe G.lanes₁)
    (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (x y : F128)
    (h : (typeVal beta128 G.lanes₁ G.finalWords y).domRestrict (lowFinal S) =
      (typeVal beta128 0 G.finalWords x).domRestrict (lowFinal S)) :
    typeVal beta128 G.lanes₁ G.finalWords y = typeVal beta128 0 G.finalWords x :=
  (beta128_row_eq_value_of_ne S hL hne hd hdm hN h.symm).2

/-- The same for a geometry with four rounds at level 1, 16 lanes. -/
theorem beta128_value_eq_row_full_four (hl : G.lanes₁ = 4) (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (x y : F128)
    (h : (typeVal beta128 G.lanes₁ G.finalWords y).domRestrict (lowFinal S) =
      (typeVal beta128 0 G.finalWords x).domRestrict (lowFinal S)) :
    typeVal beta128 G.lanes₁ G.finalWords y = typeVal beta128 0 G.finalWords x :=
  beta128_value_eq_row_full_of_ne S (by omega) (hl ▸ coincide_ne_beta128_four) hd hdm hN x y h

/-- A value of level 0 equal to a column of level 1 on the reached vectors is equal to it on all
final vectors, for a geometry with three rounds at level 1 and any number of final words. -/
theorem beta128_value_eq_row_full (hl : G.lanes₁ = 3) (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (x y : F128)
    (h : (typeVal beta128 G.lanes₁ G.finalWords y).domRestrict (lowFinal S) =
      (typeVal beta128 0 G.finalWords x).domRestrict (lowFinal S)) :
    typeVal beta128 G.lanes₁ G.finalWords y = typeVal beta128 0 G.finalWords x :=
  beta128_value_eq_row_full_of_ne S (by omega) (hl ▸ (coincide_ne_beta128 : CoincideNe 3)) hd hdm hN
    x y h

/-- **A value functional of level 0 is a column of level 1 on all the coordinates if and only if
it is on the coordinates that the pads reach**, for a geometry with three rounds at level 1 and
any number of final words. So `Prune.prune` drops exactly the singles of the opened positions
of level 0 that coincide with an opened column on the reached vectors. -/
theorem beta128_value_eq_row_iff (hl : G.lanes₁ = 3) (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (x y : F128) :
    (shiftPoint beta128 0 G.lanes₁ G.finalWords y).2 = typeVal beta128 0 G.finalWords x ↔
      (shiftPoint beta128 0 G.lanes₁ G.finalWords y).2.domRestrict (lowFinal S) =
        (typeVal beta128 0 G.finalWords x).domRestrict (lowFinal S) := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  rw [shiftPoint_zero_snd] at h ⊢
  exact beta128_value_eq_row_full S hl hd hdm hN x y h

/-- **The single of an opened position of level 0 is kept by `Prune.prune` if and only if no
position `j ≤ 1` is opened at level 1 with the position of level 0 in the block `j` of eight
positions**, for a geometry with three rounds at level 1, any number of final words and trees
of at most `2 ^ 128` positions. -/
theorem beta128_mem_prune_iff (hl : G.lanes₁ = 3) (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (hN₀ : N₀ ≤ 2 ^ 128) (hN₁ : N₁ ≤ 2 ^ 128)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) (a : Fin G.queries₀) :
    shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a) ∈
      prune (rows₁ beta128 G (posOf beta128 s.2))
        (fixedSingles beta128 G (posOf beta128 s.1)) ↔
      ¬ ∃ j ∈ s.2.1, (j : ℕ) ≤ 1 ∧
        ((s.1.1.orderEmbOfFin s.1.2 a : Fin N₀) : ℕ) / 2 ^ G.lanes₁ = j := by
  have hsnd : (shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a)).2 =
      typeVal beta128 3 G.finalWords (bitsPoint beta128 (s.1.1.orderEmbOfFin s.1.2 a)) := by
    rw [shiftPoint_zero_snd, hl]
    rfl
  constructor
  · rintro ⟨-, hnot⟩ ⟨j, hj, hle, he⟩
    rw [hl] at he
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
    have hb' : typeVal beta128 0 G.finalWords
          (bitsPoint beta128 (s.2.1.orderEmbOfFin s.2.2 b)) =
        typeVal beta128 3 G.finalWords
          (bitsPoint beta128 (s.1.1.orderEmbOfFin s.1.2 a)) := hb.trans hsnd
    obtain ⟨h1, h2⟩ := beta128_low_of_value_eq_row S hd hdm hN
      ((s.1.1.orderEmbOfFin s.1.2 a).isLt.trans_le hN₀)
      ((s.2.1.orderEmbOfFin s.2.2 b).isLt.trans_le hN₁) (by rw [hb'])
    exact hno ⟨_, Finset.orderEmbOfFin_mem _ _ b, h1, by rw [hl]; exact h2⟩

/-- **`Prune.prune` drops the single of an opened position of level 0 exactly on the patterns
of `lowPairs`**, under the conditions of `beta128_mem_prune_iff`. -/
theorem beta128_exists_pruned_iff (hl : G.lanes₁ = 3) (hd : 3 ≤ d) (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (hN₀ : N₀ ≤ 2 ^ 128) (hN₁ : N₁ ≤ 2 ^ 128)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) :
    (∃ a, shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 G (posOf beta128 s.2))
        (fixedSingles beta128 G (posOf beta128 s.1))) ↔
      s ∈ lowPairs G N₀ N₁ := by
  constructor
  · rintro ⟨a, ha⟩
    rw [beta128_mem_prune_iff S hl hd hdm hN hN₀ hN₁, not_not] at ha
    obtain ⟨j, hj, hle, he⟩ := ha
    exact ⟨j, hj, hle, _, Finset.orderEmbOfFin_mem _ _ a, he⟩
  · rintro ⟨j, hj, hle, i, hi, he⟩
    obtain ⟨a, rfl⟩ : ∃ a, s.1.1.orderEmbOfFin s.1.2 a = i := by
      have hr : i ∈ Set.range (s.1.1.orderEmbOfFin s.1.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      exact hr
    refine ⟨a, ?_⟩
    rw [beta128_mem_prune_iff S hl hd hdm hN hN₀ hN₁, not_not]
    exact ⟨j, hj, hle, he⟩

/-- **Every pattern of `structLow` has a single of level 0 that `Prune.prune` drops**: the
single of the position of level 0 of the pair. Under the conditions of
`beta128_mem_prune_iff`. -/
theorem beta128_structLow_exists_pruned (hl : G.lanes₁ = 3) (hd : 3 ≤ d)
    (hdm : d ≤ G.finalWords)
    (hN : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (hN₀ : N₀ ≤ 2 ^ 128) (hN₁ : N₁ ≤ 2 ^ 128)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) (hs : s ∈ structLow G N₀ N₁) :
    ∃ a, shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 G (posOf beta128 s.2))
        (fixedSingles beta128 G (posOf beta128 s.1)) :=
  (beta128_exists_pruned_iff S hl hd hdm hN hN₀ hN₁ s).mpr
    (structLow_subset_lowPairs _ _ _ hs)

end Any

end PQZcash.Hinoki.ZK.Prune

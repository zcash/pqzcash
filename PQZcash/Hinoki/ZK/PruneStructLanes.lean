module

public import PQZcash.Hinoki.ZK.PruneStructAny

@[expose] public section

/-!
# A value of level 0 equal to a column of level 1 on the reached vectors, for 8 and 16 lanes

`PruneStructAny.lean` proves, for the basis `beta128` and a geometry with three rounds at level
1: a value functional of level 0 and a column of level 1 that agree on the final vectors that
the pads reach are equal on every final vector. This is the hypothesis `hfull` of
`Prune.coinFreeBadPruned_tier2_prob_le`. Its proof reads the number of rounds of level 1 in one
place: an inequality of `F128` between the normalizers of the basis and of the basis twisted that
many times.

This file states that inequality for any number `L` of twists (`CoincideNe L`), proves the
statement from it, and checks the inequality by the kernel at `L = 3` and at `L = 4`. So the
statement holds for the geometries with 16 lanes at level 1 as well.

## Results

* `CoinFreeBound.CoincideNe`, `coincideNe_three`, `coincideNe_four`.
* `CoinFreeBound.row_eq_value_beta128_of_ne`, `typeVal_eq_of_shatVal_beta128_lanes`,
  `beta128_row_eq_value_of_ne`: the three steps of `PruneStructAny.lean` for `L` twists.
* `Prune.beta128_value_eq_row_full_of_ne` and its case `beta128_value_eq_row_full_four` for a
  geometry with four rounds at level 1.

## What is not covered

`CoincideNe L` is checked at `3` and `4` only. For a basis equal to its own twist it is false.
The statements of `PruneStructAny.lean` that say exactly which singles `Prune.prune` drops
(`beta128_mem_prune_iff` and after) are not restated here. Nothing here is a probability.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb

section F128

attribute [local instance] zmodModule128

/-- The inequality of `F128` behind the coincidence of a value and a column, for the basis
twisted `L` times: `S_(L+1)(β_(L+1)) ≠ S_1(β_1) · S_L(β_L)²`. At `L = 3` it is
`coincide_ne_beta128`. -/
def CoincideNe (L : ℕ) : Prop :=
  sVal beta128 (L + 1) (beta128 (L + 1)) ≠
    beta128 1 * (beta128 1 + 1) * (sVal beta128 L (beta128 L) * sVal beta128 L (beta128 L))

/-- The inequality at three twists, for 8 lanes at level 1. -/
theorem coincideNe_three : CoincideNe 3 := coincide_ne_beta128

/-- The inequality at four twists, for 16 lanes at level 1: `S_5(β_5) ≠ S_1(β_1) · S_4(β_4)²`.
The kernel checks it by evaluation. -/
theorem coincideNe_four : CoincideNe 4 := by
  unfold CoincideNe
  decide +kernel

/-- **A column of level 1 at `x` and a value of level 0 at `y` that agree on the coordinates `1`
and `2` have `x = 0` or `x = 1`, and `Shat L y = x`**, for `L` rounds at level 1 with
`CoincideNe L`. `row_eq_value_beta128` is the case `L = 3`. -/
theorem row_eq_value_beta128_of_ne {L : ℕ} (hL : L + 1 < 128) (hne : CoincideNe L) {x y : F128}
    (h1 : xVal beta128 1 x = xVal beta128 (2 ^ L) y)
    (h2 : xVal beta128 2 x = xVal beta128 (2 ^ (L + 1)) y) :
    (x = 0 ∨ x = 1) ∧ shatVal beta128 L y = x := by
  have e1 : xVal beta128 1 x = x := by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, xVal_two_pow, shatVal]
    simp [sVal, beta128_zero]
  have e2 : xVal beta128 2 x = x * (x + 1) * (beta128 1 * (beta128 1 + 1))⁻¹ := by
    rw [show (2 : ℕ) = 2 ^ 1 from rfl, xVal_two_pow, shatVal]
    simp [sVal, beta128_zero]
  have eL : xVal beta128 (2 ^ L) y = shatVal beta128 L y := xVal_two_pow beta128 L y
  have eL1 : xVal beta128 (2 ^ (L + 1)) y = shatVal beta128 (L + 1) y :=
    xVal_two_pow beta128 (L + 1) y
  have hτ : shatVal beta128 L y = x := by rw [← eL, ← h1, e1]
  refine ⟨?_, hτ⟩
  have hnL : sVal beta128 L (beta128 L) ≠ 0 := sVal_beta128_ne_zero (by omega)
  have hN : sVal beta128 (L + 1) (beta128 (L + 1)) ≠ 0 := sVal_beta128_ne_zero hL
  have hn1 : beta128 1 * (beta128 1 + 1) ≠ 0 := by
    have h := sVal_beta128_ne_zero (b := 1) (by norm_num)
    simpa [sVal, beta128_zero] using h
  have hsL : sVal beta128 L y = x * sVal beta128 L (beta128 L) := by
    rw [← hτ, shatVal, mul_assoc, inv_mul_cancel₀ hnL, mul_one]
  have h4 : shatVal beta128 (L + 1) y =
      x * (x + 1) * (sVal beta128 L (beta128 L) * sVal beta128 L (beta128 L) *
        (sVal beta128 (L + 1) (beta128 (L + 1)))⁻¹) := by
    rw [shatVal, sVal_succ beta128 L y, hsL]
    ring
  rw [e2, eL1, h4] at h2
  by_contra hx
  push Not at hx
  have hx1 : x + 1 ≠ 0 := fun h => hx.2 (by rwa [CharTwo.add_eq_zero] at h)
  have h3 := mul_left_cancel₀ (mul_ne_zero hx.1 hx1) h2
  refine hne ?_
  have e := mul_inv_cancel_left₀ hn1 (sVal beta128 (L + 1) (beta128 (L + 1)))
  rw [h3, inv_mul_cancel_right₀ hN] at e
  exact e.symm

/-- **For `x ∈ {0, 1}` and `Shat L y = x`, the value functional of type `L` at `y` is the column
at `x`**, on every final vector. `typeVal_eq_of_shatVal_beta128` is the case `L = 3`. -/
theorem typeVal_eq_of_shatVal_beta128_lanes (L m : ℕ) (hL : L < 128) {x y : F128}
    (hx : x = 0 ∨ x = 1) (hτ : shatVal beta128 L y = x) :
    typeVal beta128 L m y = typeVal beta128 0 m x := by
  have hβ := linearIndependent_beta128
  have hγ := linearIndependent_twistBasis beta128 hβ (k := L) (r := 128 - L) hL (by omega)
  have h0 : twistBasis beta128 L 0 = 1 := by
    change (Shat beta128 L).eval (beta128 (L + 0)) = 1
    rw [Nat.add_zero, eval_Shat]
    exact mul_inv_cancel₀ (normalizer_beta128_ne_zero hL)
  refine LinearMap.ext fun u => ?_
  simp only [typeVal, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => u i * z) ?_
  rw [xVal_two_pow_mul beta128 hβ hL, ← shatVal_eq, hτ, ← xVal_eq, pow_zero, one_mul]
  rcases hx with rfl | rfl
  · rw [NovelCheckMini.xVal_zero, NovelCheckMini.xVal_zero]
  · have e1 := NovelCheckMini.xVal_beta_zero (twistBasis beta128 L) hγ (by omega) i
    have e2 := NovelCheckMini.xVal_beta_zero beta128 hβ (by norm_num) i
    rw [h0] at e1
    rw [beta128_zero] at e2
    rw [e1, e2]

variable {G : Geometry} (S : Placement G) {d : ℕ}

/-- **A column of level 1 at `x` and a value functional of type `L` at `y` that agree on the
final vectors that the pads reach are equal on every final vector, and `x` is `0` or `1`**, for
`L` rounds at level 1 with `CoincideNe L` and any number of final words. `hN`: the reached
vectors contain those supported on the first `d ≥ 3` coordinates. `beta128_row_eq_value` is the
case `L = 3`. -/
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
  exact ⟨h.1, typeVal_eq_of_shatVal_beta128_lanes L _ (by omega) h.1 h.2⟩

end F128

end PQZcash.Hinoki.ZK.CoinFreeBound

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb CoinFreeBound

section Any

attribute [local instance] zmodModule128

variable {G : Geometry} (S : Placement G) {d : ℕ}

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
  beta128_value_eq_row_full_of_ne S (by omega) (hl ▸ coincideNe_four) hd hdm hN x y h

end Any

end PQZcash.Hinoki.ZK.Prune

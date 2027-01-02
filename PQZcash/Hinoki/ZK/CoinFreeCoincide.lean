module

public import PQZcash.Hinoki.ZK.CoinFreeBound
public import PQZcash.Hinoki.ZK.NovelCheckMini

@[expose] public section

/-!
# A column of level 1 equals a value of level 0 only at the positions `0` and `1`

At Recovery a column of level 1 at the field element `x` is the functional `u ↦ Σ u_i X_i(x)`,
and the value functional of an opened position `y` of level 0 is `u ↦ Σ u_i X_(8 i)(y)`. This
file proves, for the basis `Novel.beta128`, that the two agree on the final vectors that the
pads reach only if `x` is `0` or `1` and `Shat 3 y = x`, and that they are then equal on every
final vector. It is a deterministic fact about the basis, used in the analysis of the retry
policy. It says nothing about hiding.

The pairs it leaves are position `0` of level 1 with a position `0, …, 7` of level 0, and
position `1` of level 1 with a position `8, …, 15`. The pairs of `GoodProb.structLow` are
among them. For these the upper functional of the single lies in the span of the opened lanes
of that column on the whole table, and not only on the tables that the pads reach.

It uses one inequality of `F128`, checked by the kernel (`coincide_ne_beta128`): the second
normalizer of the basis twisted three times is not the second normalizer of the basis. For a
basis equal to its own twist the statement is false.

The number of twists is the number of rounds of level 1. The proofs read it in that inequality
only, so they are written once for `L` twists under the hypothesis `CoincideNe L`, and the
statements at three twists are their case `L = 3`. The kernel also checks the inequality at four
twists (`coincide_ne_beta128_four`), for the geometries with 16 lanes at level 1.

## Results

* `CoincideNe`, `coincide_ne_beta128` (three twists), `coincide_ne_beta128_four`.
* `row_eq_value_beta128_of_ne`, and its case `row_eq_value_beta128`: agreement on the coordinates
  `1` and `2` gives `x ∈ {0, 1}` and `Shat L y = x`.
* `typeVal_eq_of_shatVal_beta128_of_lt`, and its case `typeVal_eq_of_shatVal_beta128`: for such
  `x` and `y` the two functionals are equal.
* `recovery_row_eq_value`: at Recovery, agreement on `lowFinal recoveryS` gives `x ∈ {0, 1}`
  and equality on every final vector.

`CoincideNe L` is checked at `3` and `4` only.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Fields LinearMap Module Polynomial Level Disclosures LayoutS Novel NovelRows
  NovelCoins

section Values

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The value at a power-of-two index is a single normalized subspace polynomial:
`X_(2^k)(y) = Shat k y`. The coordinates `1, 2, 8, 16` compared in `row_eq_value_beta128` are of
this form, as are those compared in `CoinFreeCantor`, `CoinFreeTier2Bound` and `PruneStructAny`. -/
theorem xVal_two_pow (k : ℕ) (y : B) : xVal β (2 ^ k) y = shatVal β k y := by
  rw [xVal_eq, Xpoly_two_pow, shatVal_eq]

/-- One step of the recursion that defines `sVal`: `S_(b+1)(y) = S_b(y) · (S_b(y) + S_b(β_b))`.
Stated as a lemma so proofs can rewrite with it without unfolding `sVal` everywhere. -/
theorem sVal_succ (b : ℕ) (y : B) :
    sVal β (b + 1) y = sVal β b y * (sVal β b y + sVal β b (β b)) := rfl

end Values

section F128

attribute [local instance] zmodModule128

/-- The inequality of `F128` behind `row_eq_value_beta128`: `S_4(β_4) ≠ S_1(β_1) · S_3(β_3)²`.
Before reduction the two sides are polynomials in `X` of degrees `64` and `50`, both below
`128`. The kernel checks it by evaluation. -/
theorem coincide_ne_beta128 :
    sVal beta128 4 (beta128 4) ≠
      beta128 1 * (beta128 1 + 1) *
        (sVal beta128 3 (beta128 3) * sVal beta128 3 (beta128 3)) := by
  decide +kernel

/-- The inequality of `F128` behind the coincidence of a value and a column, for the basis
twisted `L` times: `S_(L+1)(β_(L+1)) ≠ S_1(β_1) · S_L(β_L)²`. At `L = 3` it is
`coincide_ne_beta128`, which has this type up to unfolding. -/
def CoincideNe (L : ℕ) : Prop :=
  sVal beta128 (L + 1) (beta128 (L + 1)) ≠
    beta128 1 * (beta128 1 + 1) * (sVal beta128 L (beta128 L) * sVal beta128 L (beta128 L))

/-- The inequality at four twists, for 16 lanes at level 1: `S_5(β_5) ≠ S_1(β_1) · S_4(β_4)²`.
The kernel checks it by evaluation, as it does `coincide_ne_beta128`. -/
theorem coincide_ne_beta128_four : CoincideNe 4 := by
  unfold CoincideNe
  decide +kernel

/-- The normalizer `S_b(β_b)` of `Novel.beta128` is nonzero for `b < 128`, so the division in
`shatVal` is a true quotient. `row_eq_value_beta128` divides by the normalizers at `1`, `3`, `4`. -/
theorem sVal_beta128_ne_zero {b : ℕ} (hb : b < 128) : sVal beta128 b (beta128 b) ≠ 0 := by
  rw [sVal_eq]
  exact normalizer_beta128_ne_zero hb

/-- **A column of level 1 at `x` and a value of level 0 at `y` that agree on the coordinates `1`
and `2` have `x = 0` or `x = 1`, and `Shat L y = x`**, for `L` rounds at level 1 with
`CoincideNe L`. Coordinate `1` gives `x = Shat L y`. Coordinate `2` then compares `x (x + 1)` over
the second normalizer of the basis with the same over the second normalizer of the basis twisted
`L` times, and the two normalizers differ (`hne`). -/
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

/-- **A column of level 1 at `x` and a value of level 0 at `y` that agree on the coordinates `1`
and `2` have `x = 0` or `x = 1`, and `Shat 3 y = x`.** Coordinate `1` gives `x = Shat 3 y`.
Coordinate `2` then compares `x (x + 1)` over the second normalizer of the basis with the same
over the second normalizer of the basis twisted three times, and the two normalizers differ
(`coincide_ne_beta128`). -/
theorem row_eq_value_beta128 {x y : F128} (h1 : xVal beta128 1 x = xVal beta128 8 y)
    (h2 : xVal beta128 2 x = xVal beta128 16 y) :
    (x = 0 ∨ x = 1) ∧ shatVal beta128 3 y = x :=
  row_eq_value_beta128_of_ne (by norm_num) coincide_ne_beta128 h1 h2

/-- **For `x ∈ {0, 1}` and `Shat L y = x`, the value functional of type `L` at `y` is the column
at `x`**, on every final vector: all the basis polynomials but the first, or the first two,
vanish at both points. -/
theorem typeVal_eq_of_shatVal_beta128_of_lt (L m : ℕ) (hL : L < 128) {x y : F128}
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

/-- **For `x ∈ {0, 1}` and `Shat 3 y = x`, the value functional at `y` is the column at `x`**, on
every final vector: all the basis polynomials but the first, or the first two, vanish at both
points. -/
theorem typeVal_eq_of_shatVal_beta128 (m : ℕ) {x y : F128} (hx : x = 0 ∨ x = 1)
    (hτ : shatVal beta128 3 y = x) : typeVal beta128 3 m y = typeVal beta128 0 m x :=
  typeVal_eq_of_shatVal_beta128_of_lt 3 m (by norm_num) hx hτ

/-- **At Recovery, a column of level 1 at `x` and a value functional of level 0 at `y` that
agree on the final vectors that the pads reach are equal on every final vector, and `x` is
`0` or `1`.** So a coincidence of one column with one value is never a coincidence on the reached
vectors only. -/
theorem recovery_row_eq_value {x y : F128}
    (h : (typeVal beta128 0 Geometry.recovery.finalWords x).domRestrict (lowFinal recoveryS) =
      (typeVal beta128 3 Geometry.recovery.finalWords y).domRestrict (lowFinal recoveryS)) :
    (x = 0 ∨ x = 1) ∧
      typeVal beta128 3 Geometry.recovery.finalWords y =
        typeVal beta128 0 Geometry.recovery.finalWords x := by
  have hmem : ∀ i : Fin Geometry.recovery.finalWords, (i : ℕ) < 80 →
      (Pi.single i 1 : Final F128 Geometry.recovery) ∈ lowFinal recoveryS := fun i hi =>
    recovery_lowFinal_of_low _ fun j hj => Pi.single_eq_of_ne (fun e => by
      rw [e] at hj
      omega) _
  have hval : ∀ i : Fin Geometry.recovery.finalWords, (i : ℕ) < 80 →
      xVal beta128 (2 ^ 0 * (i : ℕ)) x = xVal beta128 (2 ^ 3 * (i : ℕ)) y := fun i hi => by
    have h1 := LinearMap.congr_fun h ⟨_, hmem i hi⟩
    rw [LinearMap.domRestrict_apply, LinearMap.domRestrict_apply] at h1
    rwa [typeVal_single, typeVal_single] at h1
  have h1 := hval ⟨1, by decide⟩ (by norm_num)
  have h2 := hval ⟨2, by decide⟩ (by norm_num)
  have h := row_eq_value_beta128 (x := x) (y := y) h1 h2
  exact ⟨h.1, typeVal_eq_of_shatVal_beta128 _ h.1 h.2⟩

end F128

end PQZcash.Hinoki.ZK.CoinFreeBound

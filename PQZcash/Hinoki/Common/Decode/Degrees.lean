module

public import PQZcash.Hinoki.Common.Decode.Branches

/-!
# Degree bounds on residuals

The substitution Y ↦ a + X Y leaves the Y bound fixed and adds at most
that much to the X bound. Stripping a common X factor can only reduce
these bounds. The estimates are uniform over the field roots returned.
-/

@[expose] public section

namespace PQZcash.Hinoki.Common.Decode.RR

open PQZcash.Fields CompPoly CompPoly.GuruswamiSudan _root_.Polynomial

def Fits (Q : Bi) (x y : ℕ) : Prop :=
  ∀ i j, (Q.toPoly.coeff j).coeff i ≠ 0 → i ≤ x ∧ j ≤ y

variable {Q : Bi} {x y : ℕ}

theorem Fits.of_weighted {w : ℕ} (hw : 1 ≤ w)
    (h : Q.natWeightedDegree 1 w ≤ y) : Fits Q y y := by
  intro i j hn
  rw [CBivariate.coeff_toPoly] at hn
  have t := (CBivariate.natWeightedDegree_le_iff_coeff _ _ _ _).mp h i j hn
  have step := Nat.mul_le_mul_right j hw
  omega

theorem Fits.strip_le (h : Fits Q x y) : Fits Q.stripXAdicFactor x y := by
  intro i j hn
  obtain ⟨v, hv⟩ := strip Q
  have nz : (Q.toPoly.coeff j).coeff (i + v) ≠ 0 := by
    rw [hv, coeff_C_mul, coeff_X_pow_mul]
    exact hn
  exact ⟨(Nat.le_add_right ..).trans (h _ _ nz).1, (h _ _ nz).2⟩

theorem Fits.weight_le (h : Fits Q x y) : weight Q ≤ y := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [equation_poly, coeff_map, constantCoeff_apply]
  exact by_contra fun hn => (not_le_of_gt hi) (h.strip_le _ _ hn).2

private theorem translate (h : Fits Q x y) (a : F128) (i j : ℕ)
    (hn : ((taylor (C a) Q.toPoly).coeff j).coeff i ≠ 0) : i ≤ x ∧ j ≤ y := by
  by_contra missing
  apply hn
  rw [taylor_coeff, eval_eq_sum_range, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  have he : (Q.toPoly.coeff (k + j)).coeff i = 0 := by
    by_contra nz
    obtain ⟨hx, hy⟩ := h _ _ nz
    exact missing ⟨hx, by omega⟩
  rw [hasseDeriv_coeff, ← C_eq_natCast, ← map_pow, coeff_mul_C, coeff_C_mul, he,
    mul_zero, zero_mul]

theorem Fits.substitute_le (h : Fits Q x y) (a : F128) :
    Fits (substituteYRootPlusXY Q a) (x + y) y := by
  intro i j hn
  rw [substitute, coeff_scale, coeff_X_pow_mul'] at hn
  split at hn
  · have ⟨hx, hy⟩ := translate h a (i - j) j hn
    exact ⟨by omega, hy⟩
  · exact (hn rfl).elim

theorem Fits.child_le (h : Fits Q x y) (a : F128) : Fits (child Q a) (x + y) y :=
  (h.strip_le.substitute_le a).strip_le

end PQZcash.Hinoki.Common.Decode.RR

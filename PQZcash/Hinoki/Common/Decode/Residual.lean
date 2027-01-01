module

public import PQZcash.Hinoki.Common.Decode.Field
public import Mathlib.Algebra.Polynomial.Taylor
import all CompPoly.Bivariate.GuruswamiSudan.Root.RothRuckenstein.Correctness

@[expose] public section

/-!
# Multiplicity along the actual Roth–Ruckenstein recursion

At a node strip the common power of X and put X = 0. For a root a of
that equation, the degree of the next equation is at most the multiplicity
of a. This controls the width of the search even for repeated roots.
-/

namespace PQZcash.Hinoki.Common.Decode.RR

open PQZcash.Fields CompPoly CompPoly.GuruswamiSudan _root_.Polynomial

abbrev Bi := CBivariate F128

/-- Equation used by the field-root backend at this node. -/
def equation (Q : Bi) := initialCoefficientPolynomial Q.stripXAdicFactor

def child (Q : Bi) (a : F128) :=
  transformedRothRuckensteinResidual Q.stripXAdicFactor a

noncomputable def weight (Q : Bi) := (equation Q).toPoly.natDegree

theorem equation_poly (Q : Bi) :
    (equation Q).toPoly = Q.stripXAdicFactor.toPoly.map constantCoeff := by
  apply Polynomial.ext
  intro j
  rw [coeff_map, constantCoeff_apply, CBivariate.coeff_toPoly, ← CPolynomial.coeff_toPoly]
  unfold equation initialCoefficientPolynomial
  rw [initialCoefficientPolynomial_coeff_fold _ _ _ _ List.nodup_range, CPolynomial.coeff_zero,
    zero_add]
  simp only [List.mem_range]
  split
  · rfl
  · exact (cbivar_coeff_eq_zero_of_y_size_le _ (by omega)).symm

theorem strip (Q : Bi) :
    ∃ v : ℕ, Q.toPoly = C (X ^ v) * Q.stripXAdicFactor.toPoly := by
  cases h : Q.xAdicOrder? with
  | none =>
    have hz := cbivar_xAdicOrder?_none_eq_zero h
    refine ⟨0, ?_⟩
    rw [CBivariate.stripXAdicFactor, h, hz]
    simp [show (default : Bi) = 0 from rfl, CBivariate.toPoly_zero]
  | some v =>
    refine ⟨v, ?_⟩
    rw [CBivariate.stripXAdicFactor, h]
    exact cbivar_toPoly_eq_C_X_pow_mul_divXPower_of_xAdicOrder h

/-- Lift the backend's identity after composition to polynomial equality
over the infinite coefficient ring F128[X]. -/
theorem substitute (Q : Bi) (a : F128) :
    (substituteYRootPlusXY Q a).toPoly =
      (taylor (C a) Q.toPoly).comp (C X * X) := by
  apply Polynomial.funext
  intro p
  obtain ⟨q, rfl⟩ := (CPolynomial.ringEquiv (R := F128)).surjective p
  have e := congrArg CPolynomial.toPoly (composeY_substituteYRootPlusXY_eq Q a q)
  simp only [composeY_toPoly, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly] at e
  rw [CPolynomial.ringEquiv_apply, e, taylor_apply, eval_comp, eval_comp, eval_mul,
    eval_add, eval_X, eval_C, eval_X, eval_C, add_comm]

theorem coeff_scale (p : Polynomial (Polynomial F128)) (i : ℕ) :
    (p.comp (C X * X)).coeff i = X^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial j b =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    split
    · subst j; exact mul_comm ..
    · rw [mul_zero]

private theorem taylor_at_mult {p : F128[X]} (hp : p ≠ 0) (a : F128) :
    (taylor a p).coeff (rootMultiplicity a p) ≠ 0 := by
  obtain ⟨q, eq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  conv_lhs => arg 1; rw [eq]
  have hx : taylor a (X - C a) = X := by simp [taylor_apply]
  rw [taylor_mul, taylor_pow, hx, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    taylor_coeff_zero]
  exact fun h => hq (dvd_iff_isRoot.mpr h)

/-- The library strips a common power after substitution and again on
entry to the next call. Combine both into a single exponent. -/
theorem child_shift (Q : Bi) (a : F128) :
    ∃ v : ℕ, ∀ i : ℕ,
      X^i * (taylor (C a) Q.stripXAdicFactor.toPoly).coeff i =
        X^v * (child Q a).stripXAdicFactor.toPoly.coeff i := by
  obtain ⟨j, hj⟩ := strip (substituteYRootPlusXY Q.stripXAdicFactor a)
  obtain ⟨k, hk⟩ := strip (child Q a)
  change _ = C (X ^ j) * (child Q a).toPoly at hj
  rw [substitute, hk] at hj
  refine ⟨j + k, fun i => ?_⟩
  rw [← coeff_scale, hj, coeff_C_mul, coeff_C_mul, pow_add, mul_assoc]

set_option maxHeartbeats 500000 in
theorem weight_child (Q : Bi) (a : F128) (hne : (equation Q).toPoly ≠ 0) :
    weight (child Q a) ≤ rootMultiplicity a (equation Q).toPoly := by
  obtain ⟨v, shift⟩ := child_shift Q a
  let m := rootMultiplicity a (equation Q).toPoly
  have upper : v ≤ m := by
    by_contra! lt
    have h := congrArg (fun p : F128[X] => p.coeff m) (shift m)
    rw [coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      ite_eq_right (not_le_of_gt lt)] at h
    apply taylor_at_mult hne a
    change (taylor a _).coeff m = 0
    have e := map_taylor Q.stripXAdicFactor.toPoly (C a) constantCoeff
    rw [constantCoeff_apply, coeff_C_zero] at e
    rw [equation_poly, ← e, coeff_map, constantCoeff_apply]
    exact h
  apply le_trans _ upper
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h := congrArg (fun p : F128[X] => p.coeff v) (shift i)
  rw [coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    ite_eq_right (not_le_of_gt hi)] at h
  rw [equation_poly, coeff_map, constantCoeff_apply]
  exact h.symm

end PQZcash.Hinoki.Common.Decode.RR

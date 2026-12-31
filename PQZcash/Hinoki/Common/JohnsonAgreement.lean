module

public import PQZcash.Hinoki.Common.FoldSchedule
public import PQZcash.Hinoki.Soundness.Johnson
import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved.PowerAgreement

/-!
# The integer BEEP budget for Johnson correlated agreement

The upstream search certifies a multiplicity by a squared inequality. It
suffices to check its result, independently of the search strategy. Use
the slack √(D/n)/(2m) in ArkLib's DKT26 theorem, so the theorem's rounded
multiplicity is at most the one certified by the verifier.
-/

namespace PQZcash.Hinoki.Common

open ReedSolomon.HiddenDerivative

private theorem certificate {n k a count : ℕ} (h : dkt26Count n k a = some count) :
    2 ≤ k ∧ k < n ∧ a ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧
      (2 * m + 1)^2 * ((k - 1) * n) ≤ (2 * m * a)^2 ∧
      n^2 * (2 * m + 1)^3 ≤ count * (3 * (k - 1)) := by
  unfold dkt26Count at h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at hg
  split at hg
  case isFalse => cases hg
  rename_i valid
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have check := List.find?_some hi
  refine ⟨valid.1, valid.2.1, valid.2.2, i + 3, Nat.le_add_left _ _,
    of_decide_eq_true check, ?_⟩
  exact (Beep.Johnson.le_divCeil_mul _ (by omega : 0 < 3 * (k - 1))).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem johnson_budget {n D a count m : ℕ} (hD : 1 ≤ D) (hDn : D ≤ n - 2)
    (hn : 0 < n) (hm : 3 ≤ m)
    (hs : (2 * m + 1)^2 * (D * n) ≤ (2 * m * a)^2)
    (hc : n^2 * (2 * m + 1)^3 ≤ count * (3 * D)) :
    ∃ η : ℝ, 0 < η ∧ johnsonAgreement n D η * n ≤ a ∧
      johnsonExceptionCount n D a η ≤ count := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let x := √(johnsonRhoMinus n D)
  have hrho : 0 < johnsonRhoMinus n D := div_pos hD' hn'
  have hx : 0 < x := Real.sqrt_pos.2 hrho
  have hx2 : x^2 = D / (n : ℝ) := Real.sq_sqrt hrho.le
  let η := x / (2 * m)
  have hη : 0 < η := by unfold η; positivity
  have scale : (2 * m + 1 : ℝ) * x * n ≤ 2 * m * a := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hx2, mul_assoc, div_mul_eq_mul_div,
      sq (n : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ hn'.ne']
    exact_mod_cast hs
  have threshold : johnsonAgreement n D η * n ≤ a := by
    change (x + x / (2 * m)) * (n : ℝ) ≤ a
    field_simp
    linarith
  have mult : johnsonM n D η ≤ m := by
    refine max_le (Nat.ceil_le.mpr ?_) hm
    change x / (2 * (x / (2 * m))) ≤ (m : ℝ)
    field_simp
    exact le_rfl
  refine ⟨η, hη, threshold, (johnsonExceptionCount_lt_closed hD hDn hη threshold).le.trans ?_⟩
  have bound : (n : ℝ)^2 * (2 * m + 1)^3 ≤ count * (3 * (D : ℝ)) := by exact_mod_cast hc
  refine le_trans (b := (8 / 3 : ℝ) * n * ((m : ℝ) + 1/2)^3 / johnsonRhoMinus n D) ?_ ?_
  · unfold johnsonT
    gcongr
  · unfold johnsonRhoMinus
    field_simp
    linarith

open Polynomial ReedSolomon

open Classical in
/-- Apply the finite DKT26 theorem to the two coefficients of a line.
The exceptional set is fixed before the candidate polynomial. -/
private theorem scalar {F : Type} [Field F] {n k a count : ℕ}
    (x : Fin n ↪ F) (h : dkt26Count n k a = some count) (w : Fin 2 → Fin n → F) :
    UniformExactPowerAgreement (ℓ := 1) x w k a count := by
  obtain ⟨hk, hkn, ha, m, hm, hs, hc⟩ := certificate h
  have hD : 1 ≤ k - 1 := by omega
  have hDn : k - 1 ≤ n - 2 := by omega
  obtain ⟨η, hη, hthreshold, budget⟩ := johnson_budget hD hDn (by omega) hm hs hc
  obtain ⟨bad, size, good⟩ :=
    exists_johnson_line_exactCorrelatedPair x (w 0) (w 1) hD hDn hη hthreshold ha
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at good
  rw [← Nat.cast_one (R := WithBot ℕ), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ k)] at good
  refine ⟨bad, by exact_mod_cast size.trans budget, ?_⟩
  intro z hz Q hQ hA
  have line : powerBatchedWord (ℓ := 1) w z = fun i => w 0 i + z * w 1 i := by
    funext i
    simp [powerBatchedWord, Fin.sum_univ_two]
  rw [line] at hA
  obtain ⟨⟨P, R⟩, hp, hr, he, hagree⟩ := good z hz Q hQ hA
  rw [hasExactPowerAgreement_id_iff, line]
  refine ⟨![P, R], ?_, ?_, ?_⟩
  · simpa [Fin.forall_fin_two] using And.intro hp hr
  · simpa [correlatedPairSpecialization, powerBatchedPolynomial, Fin.sum_univ_two,
      Polynomial.smul_eq_C_mul] using he
  · simpa [commonCurveAgreementSet, commonPolynomialAgreementSet, Fin.forall_fin_two] using hagree

/-- For arbitrary received words and any number of lanes there is a
single exceptional set of challenges. Outside it, on every set of at
least `a` agreeing rows of the fold, both input words agree with codewords.

Use the line with intercept `u` and slope `v - u`. This includes both
endpoints without a change of variable, so the extra unit in the Rust
budget is conservative. -/
public theorem dkt26_interleaved {F : Type} [Field F] {n k a count K : ℕ}
    (x : Fin n ↪ F) (h : dkt26Count n k a = some count) (hka : k ≤ a)
    (u v : Fin n → Fin K → F) :
    ∃ bad : Finset F, bad.card ≤ count ∧
      ∀ z ∉ bad, ∀ Q : Fin K → F[X], (∀ j, (Q j).degree < k) →
        ∀ S : Finset (Fin n), a ≤ S.card →
        (∀ i ∈ S, ∀ j, (Q j).eval (x i) = u i j + z * (v i j - u i j)) →
        ∃ P R : Fin K → F[X], (∀ j, (P j).degree < k) ∧ (∀ j, (R j).degree < k) ∧
          (∀ i ∈ S, ∀ j, (P j).eval (x i) = u i j) ∧
          (∀ i ∈ S, ∀ j, (R j).eval (x i) = v i j) := by
  classical
  let w : Fin 2 → Fin n → Fin K → F := ![u, fun i j => v i j - u i j]
  obtain ⟨bad, size, good⟩ :=
    uniformExactInterleavedPowerAgreement_of_scalar (ℓ := 1) x (scalar x h) hka w
  refine ⟨bad, size, ?_⟩
  intro z hz Q hQ S hS agree
  have sub : S ⊆ interleavedPolynomialAgreementSet x (interleavedPowerBatchedWord (ℓ := 1) w z) Q := by
    intro i hi
    rw [mem_interleavedPolynomialAgreementSet]
    intro j
    simpa [interleavedPowerBatchedWord, Fin.sum_univ_two, w] using agree i hi j
  obtain ⟨P, deg, _, common⟩ := good z hz Q hQ (hS.trans (Finset.card_le_card sub))
  rw [common] at sub
  have paired (i) (hi : i ∈ S) := (mem_interleavedCommonPowerAgreementSet _ _ _ _).mp (sub hi)
  refine ⟨P 0, fun j => P 0 j + P 1 j, deg 0, ?_, fun i hi => paired i hi 0, ?_⟩
  · exact fun j => degree_add_le _ _ |>.trans_lt (max_lt (deg 0 j) (deg 1 j))
  · intro i hi j
    rw [eval_add, paired i hi 0 j, paired i hi 1 j]
    exact add_sub_cancel _ _

end PQZcash.Hinoki.Common

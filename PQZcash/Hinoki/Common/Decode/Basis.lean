module

public import CompPoly.Univariate.ToPoly.Impl
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Computed

@[expose] public section

/-!
# Recovering the BEEP coefficients of a decoded lane

The degree of the j-th novel basis polynomial is j. Starting with the
highest coefficient, divide by its leading coefficient and subtract the
corresponding multiple. All arithmetic uses packed CompPoly polynomials.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields PQZcash.Coding Beep Beep.Analysis
open CompPoly Polynomial

abbrev Poly := CPolynomial F128

def spread : List F128 → List F128 → Poly → List Poly → List Poly
  | a :: as, b :: bs, x, ws =>
    spread as bs (x * (x + CPolynomial.C a))
      (ws ++ ws.map (· * (x * CPolynomial.C b)))
  | _, _, _, ws => ws

theorem spread_eq (as bs : List F128) (x : Poly) (ws : List Poly) :
    (spread as bs x ws).map CPolynomial.toPoly =
      Johnson.spreadPolynomials as bs x.toPoly (ws.map CPolynomial.toPoly) := by
  induction as generalizing bs x ws with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [spread, ih, Johnson.spreadPolynomials]
      simp [List.map_map, Function.comp_def, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
        CPolynomial.C_toPoly]

def basis (s : Setting) : List Poly :=
  spread (s.basis.normalizers.take s.rank) (s.basis.inverses.take s.rank) CPolynomial.X [1]

theorem basis_eq (s : Setting) (i : Fin (2 ^ s.rank)) :
    ((basis s).getD i 0).toPoly = Johnson.basisPolynomial s.basis s.rank i := by
  have eq : (basis s).map CPolynomial.toPoly = Johnson.polynomials s.basis s.rank := by
    rw [basis, spread_eq, Johnson.polynomials]
    simp [CPolynomial.X_toPoly, CPolynomial.toPoly_one]
  rw [Johnson.basisPolynomial, ← eq, ← CPolynomial.toPoly_zero (R := F128), List.getD_map]

def coefficients (bs : List Poly) : ℕ → Poly → List F128
  | 0, _ => []
  | i + 1, p =>
    let b := bs.getD i 0
    let a := p.coeff i / b.coeff i
    coefficients bs i (p - CPolynomial.C a * b) ++ [a]

private theorem solve {bs : List Poly} {a : ℕ → F128} {n : ℕ} {p : Poly}
    (deg : ∀ i < n, ((bs.getD i 0).toPoly).degree = (i : WithBot ℕ))
    (eq : p.toPoly = ∑ i ∈ Finset.range n, a i • (bs.getD i 0).toPoly) :
    coefficients bs n p = (List.range n).map a := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ] at eq
    have nz : (bs.getD n 0).toPoly.coeff n ≠ 0 := by
      have hd := deg n n.lt_succ_self
      have nn := natDegree_eq_of_degree_eq_some hd
      have ne : (bs.getD n 0).toPoly ≠ 0 := degree_ne_bot.mp (by rw [hd]; simp)
      simpa only [leadingCoeff, nn] using leadingCoeff_ne_zero.mpr ne
    have low : (∑ i ∈ Finset.range n, a i • (bs.getD i 0).toPoly).coeff n = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      have lt := Finset.mem_range.mp hi
      rw [coeff_smul, coeff_eq_zero_of_degree_lt (by rw [deg i (by omega)]; exact_mod_cast lt),
        smul_zero]
    have top : p.coeff n / (bs.getD n 0).coeff n = a n := by
      rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, eq, coeff_add, low,
        zero_add, coeff_smul, smul_eq_mul, mul_div_cancel_right₀ _ nz]
    rw [coefficients, List.range_succ, List.map_append]
    simp only [top, List.map_singleton]
    rw [ih (fun i hi => deg i (by omega))]
    rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, eq,
      Polynomial.smul_eq_C_mul, add_sub_cancel_right]

noncomputable def lanePolynomial (s : Setting) (a : ℕ → F128) : F128[X] :=
  combination (Johnson.basisPolynomial s.basis s.rank) (fun i => a i)

theorem recover {s : Setting} (h : s.Valid) (a : ℕ → F128) (p : Poly)
    (eq : p.toPoly = lanePolynomial s a) :
    coefficients (basis s) (2 ^ s.rank) p = (List.range (2 ^ s.rank)).map a := by
  apply solve
  · intro i hi
    rw [basis_eq s ⟨i, hi⟩]
    exact Johnson.degree_basisPolynomial h.size_le h.rank_le _
  · rw [eq, lanePolynomial, combination, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [basis_eq s i]

end PQZcash.Hinoki.Common.Decode

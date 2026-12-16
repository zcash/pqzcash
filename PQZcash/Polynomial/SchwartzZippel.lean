import CompPoly.Multilinear.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Schwartz–Zippel for multilinear extensions

Two different tables of `2^n` field elements have multilinear extensions that agree on at most an
`n / |F|` fraction of the points of `F^n`. This is for reductions that replace a claim about a
whole table by a claim about its extension at one random point.

## Tables

A table is CompPoly's `CMlPolynomialEval F n`, indexed by the vertices of the Boolean cube. Bit `j`
of an index is the value of variable `j`, least significant bit first, which is also the order of
Hinoki's `equality_table` (`halo2_proofs/src/plonk/hinoki/binary_field.rs`).

## Route

The bound is Mathlib's Schwartz–Zippel lemma, which is about `MvPolynomial`. So the file has two
steps:

* `extension` is the multilinear extension of a table as an `MvPolynomial`. It has degree at most 1
  in each variable (`degreeOf_extension_le`), agrees with CompPoly's evaluation everywhere
  (`eval_extension`), and returns the table's entries at the vertices (`eval_vertex`).
* `multilinear_vanishing_prob_le` bounds the zeros of a nonzero multilinear polynomial, and
  `extension_agreement_prob_le` applies it to the difference of two extensions.
-/

namespace PQZcash.Polynomial

open CompPoly MvPolynomial Finset

variable {F : Type*} [Field F] {n : ℕ}

/-! ## The multilinear extension as a polynomial -/

/-- The multilinear polynomial that is `1` at vertex `i` of the Boolean cube and `0` at the
others. -/
noncomputable def vertexPolynomial (i : Fin (2 ^ n)) : MvPolynomial (Fin n) F :=
  ∏ j : Fin n, if i.val.testBit j then X j else 1 - X j

/-- The multilinear extension of a table, as a Mathlib polynomial. -/
noncomputable def extension (p : CMlPolynomialEval F n) : MvPolynomial (Fin n) F :=
  ∑ i : Fin (2 ^ n), C (p.get i) * vertexPolynomial i

/-- Evaluating the polynomial is CompPoly's evaluation of the table. -/
theorem eval_extension (p : CMlPolynomialEval F n) (x : Fin n → F) :
    eval x (extension p) = p.eval (Vector.ofFn x) := by
  rw [CMlPolynomialEval.eval, Vector.dotProduct_eq_root_dotProduct]
  simp only [extension, vertexPolynomial, map_sum, map_mul, eval_C, map_prod, dotProduct,
    CMlPolynomialEval.lagrangeBasis, Vector.get_ofFn]
  refine sum_congr rfl fun i _ => congrArg _ (prod_congr rfl fun j _ => ?_)
  by_cases h : i.val.testBit j <;> simp [h]

/-- The extension has degree at most 1 in each variable. -/
theorem degreeOf_extension_le (p : CMlPolynomialEval F n) (j : Fin n) :
    (extension p).degreeOf j ≤ 1 := by
  classical
  -- Only the factor of variable `j` in a vertex polynomial has positive degree in that variable.
  have factor_le (i : Fin (2 ^ n)) (k : Fin n) :
      degreeOf j (if i.val.testBit k then X k else 1 - X k : MvPolynomial (Fin n) F) ≤
        if j = k then 1 else 0 := by
    split
    · exact (degreeOf_X j k).le
    · refine (degreeOf_sub_le j _ _).trans (max_le ?_ (degreeOf_X j k).le)
      simp
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (degreeOf_C_mul_le _ j _).trans ((degreeOf_prod_le j _ _).trans ?_)
  exact (sum_le_sum fun k _ => factor_le i k).trans (by simp)

/-- Vertex `i` of the Boolean cube: coordinate `j` is bit `j` of `i`. -/
def vertex (i : Fin (2 ^ n)) (j : Fin n) : F := if i.val.testBit j then 1 else 0

/-- The extension takes the table's values on the Boolean cube. -/
theorem eval_vertex (p : CMlPolynomialEval F n) (i : Fin (2 ^ n)) :
    eval (vertex i) (extension p) = p.get i := by
  simp only [extension, vertexPolynomial, map_sum, map_mul, eval_C, map_prod]
  rw [sum_eq_single i, prod_eq_one, mul_one]
  · intro j _
    by_cases h : i.val.testBit j <;> simp [vertex, h]
  · -- Another vertex differs from `i` in some bit, and the factor of that bit is `0` at `i`.
    intro k _ hk
    obtain ⟨j, hj⟩ : ∃ j : Fin n, k.val.testBit j ≠ i.val.testBit j := by
      by_contra h
      push Not at h
      refine hk (Fin.ext (Nat.eq_of_testBit_eq fun j => ?_))
      by_cases hjn : j < n
      · exact h ⟨j, hjn⟩
      · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (not_lt.mp hjn)
        rw [Nat.testBit_lt_two_pow (k.isLt.trans_le hle),
          Nat.testBit_lt_two_pow (i.isLt.trans_le hle)]
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) ?_)
    by_cases h : i.val.testBit j <;> simp [h] at hj <;> simp [vertex, h, hj]
  · simp

/-- Different tables have different extensions, since an extension determines its table. -/
theorem extension_injective : Function.Injective (extension (F := F) (n := n)) := by
  intro p q h
  refine Vector.ext fun i hi => ?_
  simpa only [eval_vertex, Vector.get_eq_getElem] using congrArg (eval (vertex ⟨i, hi⟩)) h

/-! ## The bounds -/

variable [Fintype F] [DecidableEq F]

/-- **Schwartz–Zippel, multilinear.** A nonzero polynomial in `n` variables, of degree at most 1 in
each, vanishes on at most an `n / |F|` fraction of `F^n`. -/
theorem multilinear_vanishing_prob_le {p : MvPolynomial (Fin n) F} (hp : p ≠ 0)
    (hdeg : ∀ j, p.degreeOf j ≤ 1) :
    (#{x : Fin n → F | eval x p = 0} : ℚ≥0) / (Fintype.card F : ℚ≥0) ^ n ≤
      n / Fintype.card F := by
  have h := schwartz_zippel_sum_degreeOf hp fun _ => (univ : Finset F)
  simp only [Fintype.piFinset_univ, card_univ, prod_const, Fintype.card_fin] at h
  calc _ ≤ ∑ j, (p.degreeOf j / Fintype.card F : ℚ≥0) := h
    _ ≤ ∑ _j : Fin n, (1 / Fintype.card F : ℚ≥0) := by
        gcongr with j
        exact_mod_cast hdeg j
    _ = n / Fintype.card F := by simp [div_eq_mul_inv]

/-- **Agreement of multilinear extensions.** The extensions of two different tables of `2^n`
entries agree on at most an `n / |F|` fraction of `F^n`. -/
theorem extension_agreement_prob_le {p q : CMlPolynomialEval F n} (h : p ≠ q) :
    (#{x : Fin n → F | p.eval (Vector.ofFn x) = q.eval (Vector.ofFn x)} : ℚ≥0) /
        (Fintype.card F : ℚ≥0) ^ n ≤ n / Fintype.card F := by
  have hne : extension p - extension q ≠ 0 := sub_ne_zero.mpr (extension_injective.ne h)
  have hdeg (j : Fin n) : (extension p - extension q).degreeOf j ≤ 1 :=
    (degreeOf_sub_le j _ _).trans
      (max_le (degreeOf_extension_le p j) (degreeOf_extension_le q j))
  simpa only [map_sub, eval_extension, sub_eq_zero] using multilinear_vanishing_prob_le hne hdeg

end PQZcash.Polynomial

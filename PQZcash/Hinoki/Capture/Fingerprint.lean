module

public import PQZcash.Hinoki.Capture.Replay
public import PQZcash.Polynomial.SchwartzZippel

@[expose] public section

/-!
# The fingerprint of a table is its multilinear extension

A fixture carries each table of a sum claim by its fingerprint, which `Polynomial.multilinear`
computes and `Capture.tablesAgree` checks. This file shows that the fingerprint is the evaluation
of the table's multilinear extension: `Polynomial.multilinear_eq_eval` equates it with CompPoly's
`CMlPolynomialEval.eval`, over any commutative ring of characteristic two. So the Schwartz–Zippel
bound of `PQZcash/Polynomial/SchwartzZippel.lean` is a bound on fingerprints
(`Polynomial.multilinear_agreement_prob_le`): over a finite field `F` of characteristic two, two
different tables of `2^n` entries have the same fingerprint at no more than an `n / |F|` fraction
of the points.

`Capture.fingerprint_agreement_prob_le` is that bound for Hinoki's field, with its size written
out: the fraction is `n / 2^128`. The size comes from `F128.card`, which is the one equation that
ties the literal to the model.

The bound counts points. A fixture's point is fixed, the expansion of a constant, so the bound
says that few points are bad for a given pair of tables. It does not say that the fixtures' point
is good for a pair that is chosen with the point in view.

A sum claim also carries the evaluation of all its weights, over the whole witness grid. A term
gives the bit in row `i` and column `j` the weight `rows[i] * columns[j]`.
`Polynomial.multilinear_grid` shows that the extension of those weights is the product of the
extensions of the two tables, and `Polynomial.multilinear_zipWith_add` that the extension is
additive over terms (`PQZcash/Polynomial/MultilinearFold.lean`). So `Capture.tablesAgree` may take
the evaluation of a claim term by term, from the fingerprint of each row table and the entries of
each column table.
-/

namespace PQZcash.Polynomial

open CompPoly Finset

variable {F : Type*}

/-- `multilinear` is CompPoly's recursive evaluation of a table. Both fold the lowest variable
first, and `1 + r` is `1 - r` in characteristic two. -/
theorem multilinear_eq_evalMleValues [CommRing F] [CharP F 2] {n : ℕ}
    (entries : Vector F (2 ^ n)) (point : Vector F n) :
    multilinear entries.toList point.toList = CMlPolynomialEval.evalMleValues entries point := by
  induction n with
  | zero =>
    have hp : point.toList = [] := by simp
    rw [hp]
    obtain ⟨⟨entries⟩, h⟩ := entries
    match entries, h with
    | [a], _ => rfl
  | succ n ih =>
    have hp : point.toList = point.head :: point.tail.toList := by
      obtain ⟨⟨point⟩, h⟩ := point
      match point, h with
      | a :: point, h =>
        have : point.length ≤ n := by simp at h; omega
        simp [Vector.head, Vector.tail, this]
    have hlength : entries.toList.length = 2 * 2 ^ n := by
      rw [Vector.length_toList, Nat.pow_succ, Nat.mul_comm]
    rw [hp, multilinear, CMlPolynomialEval.evalMleValues, ← ih]
    congr 1
    rw [foldLow_eq_ofFn point.head (2 ^ n) entries.toList hlength]
    simp [CMlPolynomialEval.evalMleStep, Vector.toList_ofFn, CharTwo.sub_eq_add,
      Vector.get_eq_getElem]

/-- **A fingerprint is the evaluation of the table's multilinear extension**: `multilinear` on
the entries of a table and the coordinates of a point is CompPoly's evaluation of the table at
the point. -/
theorem multilinear_eq_eval [CommRing F] [CharP F 2] {n : ℕ} (entries : CMlPolynomialEval F n)
    (point : Vector F n) :
    multilinear (Vector.toList entries) point.toList = entries.eval point := by
  rw [← CMlPolynomialEval.eval_mle_eq_eval]
  exact multilinear_eq_evalMleValues entries point

/-- **Two tables seldom have the same fingerprint.** Over a finite field of characteristic two,
two different tables of `2 ^ n` entries have the same fingerprint at no more than an `n / |F|`
fraction of the points. -/
theorem multilinear_agreement_prob_le [Field F] [CharP F 2] [Fintype F] [DecidableEq F] {n : ℕ}
    {a b : Vector F (2 ^ n)} (h : a ≠ b) :
    (#{x : Fin n → F |
        multilinear a.toList (List.ofFn x) = multilinear b.toList (List.ofFn x)} : ℚ≥0) /
      (Fintype.card F : ℚ≥0) ^ n ≤ n / Fintype.card F := by
  have hbound := extension_agreement_prob_le (p := a) (q := b) h
  simpa only [← multilinear_eq_eval, Vector.toList_ofFn] using hbound

end PQZcash.Polynomial

namespace PQZcash.Hinoki.Capture

open PQZcash.Fields Finset

/-- **Two tables seldom have the same fingerprint, in Hinoki's field.** Two different tables of
`2 ^ n` entries of the 128-bit field have the same fingerprint at no more than an `n / 2 ^ 128`
fraction of the points. This is `Polynomial.multilinear_agreement_prob_le` with the size of the
field written out, which `F128.card` gives. -/
theorem fingerprint_agreement_prob_le {n : ℕ} {a b : Vector F128 (2 ^ n)} (h : a ≠ b) :
    (#{x : Fin n → F128 |
        Polynomial.multilinear a.toList (List.ofFn x) =
          Polynomial.multilinear b.toList (List.ofFn x)} : ℚ≥0) /
      ((2 : ℚ≥0) ^ 128) ^ n ≤ n / 2 ^ 128 := by
  have hcard : (Fintype.card F128 : ℚ≥0) = 2 ^ 128 := by exact_mod_cast F128.card
  have hbound := Polynomial.multilinear_agreement_prob_le (F := F128) h
  rw [hcard] at hbound
  exact hbound

end PQZcash.Hinoki.Capture

module

public import PQZcash.Polynomial.Sumcheck
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# A computed test of `agreeSet`

`agreeSet p q` is the set of the points where two polynomials agree without being the same. It
is a set of Mathlib's `Polynomial`, whose equality and evaluation are not computed. A test of it
looks at the two polynomials only through functions that give their values (`pAt`, `qAt`): two
polynomials of degree at most `d` are the same exactly if they agree at `d + 1` distinct points.

* `agreeTest points pAt qAt x`: the two functions differ at one of `points`, and agree at `x`.
* `agreeTest_iff`: for polynomials of degree at most `d` whose values the functions give, and
  `d + 1` distinct points or more, the test is membership in `agreeSet`.

It serves every row of a sumcheck: the prover's polynomial and the honest one, each through a
computed function of its values.
-/

namespace PQZcash.Polynomial

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- **The test of `agreeSet`**, through the values of the two polynomials: they differ at one of
`points`, and they agree at `x`. -/
def agreeTest (points : List F) (pAt qAt : F → F) (x : F) : Bool :=
  points.any (fun t => pAt t != qAt t) && pAt x == qAt x

/-- **Two polynomials of degree at most `d` are the same exactly if they agree at `d + 1`
distinct points.** -/
theorem eq_iff_eval_points {p q : _root_.Polynomial F} {d : ℕ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) {points : List F} (hnodup : points.Nodup) (hlength : d < points.length) :
    p = q ↔ ∀ t ∈ points, p.eval t = q.eval t := by
  constructor
  · rintro rfl t _
    rfl
  · intro h
    refine _root_.Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq points.toFinset ?_
      fun t ht => h t (List.mem_toFinset.mp ht)
    rw [List.card_toFinset, List.dedup_eq_self.mpr hnodup]
    calc (p - q).degree ≤ d := by
          refine (_root_.Polynomial.degree_sub_le p q).trans ?_
          refine max_le ?_ ?_
          · exact (_root_.Polynomial.degree_le_natDegree).trans (by exact_mod_cast hp)
          · exact (_root_.Polynomial.degree_le_natDegree).trans (by exact_mod_cast hq)
      _ < points.length := by exact_mod_cast hlength

/-- **The test decides `agreeSet`.** For two polynomials of degree at most `d`, functions that
give their values, and at least `d + 1` distinct points, the test holds at `x` exactly if `x` is
in the set where the two polynomials agree without being the same. -/
theorem agreeTest_iff {p q : _root_.Polynomial F} {d : ℕ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) {points : List F} (hnodup : points.Nodup) (hlength : d < points.length)
    {pAt qAt : F → F} (hpAt : ∀ t, pAt t = p.eval t) (hqAt : ∀ t, qAt t = q.eval t) (x : F) :
    agreeTest points pAt qAt x = true ↔ x ∈ agreeSet p q := by
  rw [mem_agreeSet, ne_eq, eq_iff_eval_points hp hq hnodup hlength]
  simp only [agreeTest, Bool.and_eq_true, List.any_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    hpAt, hqAt]
  constructor
  · rintro ⟨⟨t, ht, hne⟩, hx⟩
    exact ⟨fun h => hne (h t ht), hx⟩
  · rintro ⟨hne, hx⟩
    push Not at hne
    exact ⟨hne, hx⟩

end PQZcash.Polynomial

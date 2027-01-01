module

public import Mathlib.Algebra.Polynomial.Roots
public import PQZcash.Oracle.Random

@[expose] public section

/-!
# Where two polynomials agree

A reduction of Hinoki's verifier takes a claim, reads what the prover sends, samples a challenge,
and leaves a new claim. This file has what the soundness lemmas of the reductions share.

## The form of a soundness lemma

A lemma is stated for a fixed committed message, in the form of Ironwood's breaks as computed
data, which `PQZcash/TrustBoundary.lean` describes. If the step accepts, and the claim that it
leaves holds of the message, then *either* the claim that it took holds of the message, *or* the
challenge is in a set that is fixed before the challenge is sampled. The lemma names that set
and bounds its size. A challenge in the set is a hit: `event_prob_le_of_hit` in
`PQZcash/Oracle/Random.lean` bounds the chance of one among the queries of a run.

## What is here

* `card_agree_le`: two different polynomials of degree at most `d` agree at no more than `d`
  points. Most of the sets are of this kind: the prover's polynomial is not the one that the
  message gives, and the claim passes only where the two agree.
* `card_agree_le_of_sum_ne` is the case of a round of a sumcheck, where the two polynomials
  differ because their values at `0` and `1` have different sums.
* `uniform_le_of_ncard_le` turns a bound on the size of a set into the chance that a uniform
  element is in it.
-/

namespace PQZcash.Polynomial

open Finset

variable {F : Type*} [CommRing F] [IsDomain F] [Fintype F] [DecidableEq F]

/-- **Agreement of polynomials.** Two different polynomials of degree at most `d` agree at no
more than `d` points. -/
theorem card_agree_le {p q : Polynomial F} {d : ℕ} (hne : p ≠ q) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) : #{x : F | p.eval x = q.eval x} ≤ d := by
  classical
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  -- A point where the two agree is a root of their difference.
  have hroots : ({x : F | p.eval x = q.eval x} : Finset F) ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    exact hx.2
  calc #{x : F | p.eval x = q.eval x} ≤ #(p - q).roots.toFinset := card_le_card hroots
    _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := Polynomial.card_roots' _
    _ ≤ d := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)

/-- **A round of a sumcheck.** Two polynomials of degree at most `d` whose values at `0` and `1`
have different sums agree at no more than `d` points. In a round, `g` is the polynomial that the
prover's message gives, whose sum is the claim, and `s` is the one that the committed message
gives, whose sum is the true value. -/
theorem card_agree_le_of_sum_ne {g s : Polynomial F} {d : ℕ} (hg : g.natDegree ≤ d)
    (hs : s.natDegree ≤ d) (hsum : g.eval 0 + g.eval 1 ≠ s.eval 0 + s.eval 1) :
    #{x : F | g.eval x = s.eval x} ≤ d :=
  card_agree_le (fun h => hsum (by rw [h])) hg hs

end PQZcash.Polynomial

namespace PQZcash.Oracle

open scoped ENNReal

/-- A uniform element of a finite type is in a set of at most `n` elements with probability at
most `n / |α|`. -/
theorem uniform_le_of_ncard_le {α : Type*} [Fintype α] [Nonempty α] {s : Set α} {n : ℕ}
    (h : s.ncard ≤ n) : (uniform α).toOuterMeasure s ≤ n / Fintype.card α := by
  rw [uniform_apply_set]
  gcongr

end PQZcash.Oracle

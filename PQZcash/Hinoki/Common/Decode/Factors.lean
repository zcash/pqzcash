module

public import PQZcash.Hinoki.Common.Decode.Field
import all CompPoly.Univariate.Roots.Shoup.Correctness

/-!
# Size of the Shoup trace partitions

In characteristic two the two buckets come from gcds with t and t−1.
The gcds are coprime, so their product divides the parent. Counting
degrees, including multiplicity, controls every intermediate array.
-/

@[expose] public section

namespace PQZcash.Hinoki.Common.Decode.Split

open PQZcash.Fields CompPoly CompPoly.CPolynomial.Roots.FiniteField _root_.Polynomial

abbrev Factor := CPolynomial F128
abbrev mulCtx := CPolynomial.Raw.MulContext.naive (R := F128)
abbrev modCtx := CPolynomial.Raw.ModContext.naive (R := F128)

def size (p : Factor) := max 1 p.natDegree
def total (ps : Array Factor) := (ps.toList.map size).sum

theorem length_le (ps : Array Factor) : ps.size ≤ total ps := by
  have h := List.sum_le_sum (l := ps.toList) (f := fun _ => 1) (g := size)
    (fun _ _ => le_max_left ..)
  simpa [total] using h

theorem size_normalize (p : Factor) : size p.monicNormalize = size p := by
  simp only [size, CPolynomial.natDegree_toPoly, CPolynomial.monicNormalize_toPoly_eq_normalize,
    natDegree_normalize]

private theorem push_le (acc : Array Factor) (p : Factor) :
    total (pushNontrivialChild acc p.monicNormalize) ≤ total acc + p.toPoly.natDegree := by
  unfold pushNontrivialChild
  split
  · exact Nat.le_add_right ..
  · rename_i keep
    have hn : p.monicNormalize ≠ 0 ∧ p.monicNormalize ≠ 1 := by simpa using keep
    have hp : p.toPoly ≠ 0 := by
      intro e
      exact hn.1 (by rw [(CPolynomial.toPoly_eq_zero_iff _).mp e, monicNormalize_zero])
    have hpos : 1 ≤ p.toPoly.natDegree := by
      by_contra! lt
      apply hn.2
      apply CPolynomial.toPoly_injective
      rw [CPolynomial.monicNormalize_toPoly_eq_normalize, CPolynomial.toPoly_one]
      exact eq_one_of_monic_natDegree_zero (monic_normalize hp)
        (natDegree_normalize.trans (by omega))
    simp only [total, Array.toList_push, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, size_normalize]
    rw [size, CPolynomial.natDegree_toPoly, max_eq_right hpos]

private theorem bucket_dvd (p q : Factor) : (p.gcdMonic q).toPoly ∣ q.toPoly := by
  rw [CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]
  exact (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)

private theorem buckets (p t : Factor) (hp : p ≠ 0) :
    let l := p.gcdMonic (t - CPolynomial.C 0)
    let r := p.gcdMonic (t - CPolynomial.C 1)
    l.toPoly.natDegree + r.toPoly.natDegree ≤ p.toPoly.natDegree := by
  intro l r
  have cp : IsCoprime (t - CPolynomial.C 0).toPoly (t - CPolynomial.C 1).toPoly := by
    refine ⟨1, -1, ?_⟩
    simp only [CPolynomial.toPoly_sub, CPolynomial.C_toPoly, map_zero, map_one]
    ring
  have both : IsCoprime l.toPoly r.toPoly :=
    (cp.of_isCoprime_of_dvd_left (bucket_dvd p _)).of_isCoprime_of_dvd_right (bucket_dvd p _)
  have hl : l.toPoly ∣ p.toPoly := gcdMonic_toPoly_dvd_left _ _
  have hr : r.toPoly ∣ p.toPoly := gcdMonic_toPoly_dvd_left _ _
  have hne : p.toPoly ≠ 0 := mt (CPolynomial.toPoly_eq_zero_iff p).mp hp
  rw [← natDegree_mul (ne_zero_of_dvd_ne_zero hne hl) (ne_zero_of_dvd_ne_zero hne hr)]
  exact natDegree_le_of_dvd (both.mul_dvd hl hr) hne

def refineOne (a : F128) (p : Factor) :=
  shoupRefineFactorWith mulCtx modCtx traceContext a p

theorem refineOne_le (a : F128) (p : Factor) : total (refineOne a p) ≤ size p := by
  unfold refineOne shoupRefineFactorWith
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i keep
    split
    · simp [total, size_normalize]
    · have hp : p.monicNormalize ≠ 0 ∧ p.monicNormalize ≠ 1 := by simpa using keep
      let t := traceCoordinatePolynomialWith mulCtx modCtx traceContext p.monicNormalize a
      let g := fun b => p.monicNormalize.gcdMonic (t - CPolynomial.C b)
      let left := pushNontrivialChild #[] (g 0).monicNormalize
      change total (pushNontrivialChild left (g 1).monicNormalize) ≤ _
      refine (push_le _ _).trans ?_
      have l : total left ≤ (g 0).toPoly.natDegree :=
        (push_le #[] _).trans (Nat.zero_add _).le
      apply (Nat.add_le_add_right l _).trans
      apply (buckets _ t hp.1).trans
      rw [← size_normalize p, size, CPolynomial.natDegree_toPoly]
      exact le_max_right ..

end PQZcash.Hinoki.Common.Decode.Split

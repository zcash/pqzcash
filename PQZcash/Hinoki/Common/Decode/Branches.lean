module

public import PQZcash.Hinoki.Common.Decode.Residual

@[expose] public section

namespace PQZcash.Hinoki.Common.Decode.RR

open PQZcash.Fields CompPoly CompPoly.GuruswamiSudan _root_.Polynomial

/-- Include a unit even at a constant equation. Such a node still has
to be visited before the search can stop. -/
noncomputable def mass (Q : Bi) := max 1 (weight Q)

def choices (Q : Bi) : List F128 :=
  (rootsInFieldForNonzeroEquation Decode.roots (equation Q)).toList

theorem choices_nodup (Q : Bi) : (choices Q).Nodup := by
  unfold choices rootsInFieldForNonzeroEquation
  split
  · exact List.nodup_nil
  · simp [Decode.roots, List.nodup_dedup]

theorem choices_subset (Q : Bi) :
    (choices Q).toFinset ⊆ (equation Q).toPoly.roots.toFinset := by
  intro a ha
  have h := List.mem_toFinset.mp ha
  unfold choices rootsInFieldForNonzeroEquation at h
  split at h
  · simp at h
  · rename_i hn
    have hp : (equation Q).toPoly ≠ 0 := by
      rw [Ne, CPolynomial.toPoly_eq_zero_iff]
      simpa using hn
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (by
      rw [IsRoot, ← CPolynomial.eval_toPoly]
      exact Decode.roots.sound _ a h))

/-- Summing over distinct roots charges each multiplicity once. -/
theorem sum_mass (Q : Bi) :
    ((choices Q).map fun a => mass (child Q a)).sum ≤ mass Q := by
  let p := (equation Q).toPoly
  rw [← List.sum_toFinset _ (choices_nodup Q)]
  calc
    _ ≤ ∑ a ∈ (choices Q).toFinset, p.roots.count a := by
      apply Finset.sum_le_sum
      intro a ha
      have h : a ∈ p.roots := Multiset.mem_toFinset.mp (choices_subset Q ha)
      apply max_le (Multiset.count_pos.mpr h)
      rw [count_roots]
      exact weight_child Q a (ne_zero_of_mem_roots h)
    _ ≤ ∑ a ∈ p.roots.toFinset, p.roots.count a :=
      Finset.sum_le_sum_of_subset (choices_subset Q)
    _ = p.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' _
    _ ≤ mass Q := le_max_right ..

end PQZcash.Hinoki.Common.Decode.RR

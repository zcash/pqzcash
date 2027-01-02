module

public import PQZcash.Hinoki.ZK.GoodCheck

@[expose] public section

/-!
# The independence test passes on independent rows

`RankCheck.indepCheck` is proved sound in `RankCheck.lean`: a passing list of rows is linearly
independent. This file proves the converse, and a criterion by dual vectors in the form in which
`GoodCheck.goodLevelCheck` calls the test. It is used to prove by hand that the public check
passes at a miniature over `F128`, where the kernel cannot evaluate it.

## Results

* `indepCheck_of_linearIndependent`: if the vectors of the rows are linearly independent,
  `indepCheck rows = true`. With `linearIndependent_of_indepCheck` the test is exact.

Nothing here is about probability or zero knowledge.
-/

namespace PQZcash.Hinoki.ZK.RankCheck

open Module

variable {B : Type*} [Field B]

/-! ## Completeness of the elimination -/

section Complete

variable [DecidableEq B]

/-- A row without a pivot is the zero vector. -/
theorem vec_eq_zero_of_pivot : ∀ {p : List B}, pivot p = none → vec p = 0
  | [], _ => vec_nil
  | x :: p, h => by
    by_cases hx : x = 0
    · simp only [pivot, hx, ↓reduceIte, Option.map_eq_none_iff] at h
      funext j
      cases j with
      | zero => exact hx
      | succ j => exact congrFun (vec_eq_zero_of_pivot h) j
    · simp [pivot, hx] at h

omit [DecidableEq B] in
/-- One elimination step keeps the independence of the later rows: if `p` followed by the
vectors `v` is independent and `a ≠ 0`, the vectors `a • v i - v i j • p` are independent. -/
theorem linearIndependent_elimMap {n : ℕ} (v : Fin n → ℕ → B) (p : List B) (j : ℕ) {a : B}
    (ha : a ≠ 0) (h : LinearIndependent B (Fin.cons (vec p) v : Fin (n + 1) → ℕ → B)) :
    LinearIndependent B (elimMap p j a ∘ v) := by
  obtain ⟨hv, hp⟩ := linearIndependent_finCons.mp h
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have hs : a • ∑ i, g i • v i = (∑ i, g i • v i) j • vec p := by
    have h1 : ∑ i, g i • (elimMap p j a ∘ v) i = elimMap p j a (∑ i, g i • v i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
    rw [h1, elimMap_apply, sub_eq_zero] at hg
    exact hg
  by_cases h0 : (∑ i, g i • v i) j = 0
  · rw [h0, zero_smul] at hs
    exact hv g ((smul_eq_zero.mp hs).resolve_left ha)
  · refine absurd ?_ hp
    have hmem : (∑ i, g i • v i) ∈ Submodule.span B (Set.range v) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hpe : vec p = ((∑ i, g i • v i) j)⁻¹ • a • ∑ i, g i • v i := by
      rw [hs, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [hpe]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)

/-- The elimination `indepAux n rows` passes on `n` rows whose vectors are linearly
independent. By induction on the rows: the first has a pivot since it is not zero, and one
elimination step keeps the rest independent (`linearIndependent_elimMap`). The form with the
count `n` that `indepCheck_of_linearIndependent` specializes. -/
theorem indepAux_of_linearIndependent : ∀ (n : ℕ) (rows : List (List B)), rows.length = n →
    LinearIndependent B (fun i : Fin rows.length => vec rows[i]) → indepAux n rows = true
  | 0, rows, hn, _ => by
    rw [List.length_eq_zero_iff.mp hn]
    rfl
  | n + 1, [], hn, _ => by simp at hn
  | n + 1, p :: rest, hn, h => by
    have e : (fun i : Fin (p :: rest).length => vec (p :: rest)[i]) =
        Fin.cons (vec p) fun i : Fin rest.length => vec rest[i] := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [e] at h
    rw [indepAux]
    cases hp : pivot p with
    | none =>
      exact absurd (vec_eq_zero_of_pivot hp) (h.ne_zero (0 : Fin (rest.length + 1)))
    | some q =>
      obtain ⟨j, a⟩ := q
      obtain ⟨-, ha⟩ := pivot_spec hp
      have hmap := linearIndependent_elimMap _ p j ha h
      refine indepAux_of_linearIndependent n _ (by simpa using hn) ?_
      have e' : (fun i : Fin (rest.map fun r => comb a (r.getD j 0) p r).length =>
          vec (rest.map fun r => comb a (r.getD j 0) p r)[i]) =
          (elimMap p j a ∘ fun i : Fin rest.length => vec rest[i]) ∘
            Fin.cast (List.length_map _) := by
        funext i
        simp only [Function.comp_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_map,
          vec_comb, elimMap_apply]
        rfl
      rw [e']
      exact hmap.comp _ (Fin.cast_injective _)

/-- **Completeness of the independence test.** If the vectors of the rows are linearly
independent, `indepCheck rows = true`. With `linearIndependent_of_indepCheck` the test is
exact. -/
theorem indepCheck_of_linearIndependent {rows : List (List B)}
    (h : LinearIndependent B fun i : Fin rows.length => vec rows[i]) : indepCheck rows = true :=
  indepAux_of_linearIndependent _ rows rfl h

end Complete

end PQZcash.Hinoki.ZK.RankCheck

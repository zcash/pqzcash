module

public import PQZcash.Hinoki.Common.Decode.Factors

/-!
# Meter the field root splitter

Count one refinement for each factor present at each trace coordinate.
The fold computes the same candidates as the CompPoly splitter. Its
cached implementation has the same refinement results.
-/

@[expose] public section

namespace PQZcash.Hinoki.Common.Decode.Split

open PQZcash.Fields CompPoly CompPoly.CPolynomial.Roots.FiniteField _root_.Polynomial

def refineAll := shoupRefineFactorsWith mulCtx modCtx traceContext

private theorem total_append (xs ys : Array Factor) :
    total (xs ++ ys) = total xs + total ys := by simp [total]

theorem refineAll_le (beta : F128) (ps : Array Factor) :
    total (refineAll beta ps) ≤ total ps := by
  have aux (xs : List Factor) (acc : Array Factor) :
      total (xs.foldl (fun a p => a ++ refineOne beta p) acc) ≤
        total acc + (xs.map size).sum := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc]
      apply (ih _).trans
      rw [total_append]
      exact Nat.add_le_add_right (Nat.add_le_add_left (refineOne_le beta x) _) _
  unfold refineAll shoupRefineFactorsWith
  rw [← Array.foldl_toList]
  exact (aux ps.toList #[]).trans (Nat.zero_add _).le

def stages : List F128 → Array Factor → Array Factor × ℕ
  | [], ps => (ps, 0)
  | a :: xs, ps =>
    let result := stages xs (refineAll a ps)
    (result.1, ps.size + result.2)

theorem stages_eq (xs : List F128) (ps : Array Factor) :
    (stages xs ps).1 = xs.foldl (fun ps a => refineAll a ps) ps := by
  induction xs generalizing ps with
  | nil => rfl
  | cons a xs ih => exact ih _

theorem stages_bound (xs : List F128) (ps : Array Factor) :
    total (stages xs ps).1 ≤ total ps ∧ (stages xs ps).2 ≤ xs.length * total ps := by
  induction xs generalizing ps with
  | nil => simp [stages]
  | cons a xs ih =>
    have ⟨first, rest⟩ := ih (refineAll a ps)
    simp only [stages, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm ps.size]
    exact ⟨first.trans (refineAll_le a ps), Nat.add_le_add
      (rest.trans (Nat.mul_le_mul_left _ (refineAll_le a ps))) (length_le ps)⟩

/-- The counter includes factors removed by the final linearity test. -/
def candidates (p : Factor) : Array Factor × ℕ :=
  let p := p.monicNormalize
  if p == 0 || p == 1 then (#[], 0)
  else if isRepresentedLinearFactor p then (#[p], 0)
  else stages traceContext.basis.toList #[p]

theorem candidates_eq (p : Factor) :
    (candidates p).1 = shoupSplitCandidatesWith mulCtx modCtx traceContext p := by
  unfold candidates shoupSplitCandidatesWith
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [stages_eq, Array.foldl_toList]
      rfl

theorem candidates_bound (p : Factor) :
    (candidates p).1.size ≤ size p ∧ (candidates p).2 ≤ 128 * size p := by
  unfold candidates
  dsimp only
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · split
    · exact ⟨le_max_left .., Nat.zero_le _⟩
    · have ⟨h, g⟩ := stages_bound traceContext.basis.toList #[p.monicNormalize]
      have eq : total #[p.monicNormalize] = size p := by simp [total, size_normalize]
      rw [eq] at h
      rw [eq, Array.length_toList, traceContext.basis_size] at g
      exact ⟨(length_le _).trans h, g⟩

def product := finiteFieldRootProductWith mulCtx modCtx traceContext.toFiniteFieldContext

theorem product_le {p : Factor} (hn : p ≠ 0) : size (product p) ≤ size p := by
  have h := finiteFieldRootProductWith_toPoly_eq_normalize_gcd
    mulCtx modCtx traceContext.toFiniteFieldContext hn
  dsimp only at h
  have hp : p.toPoly ≠ 0 := mt (CPolynomial.toPoly_eq_zero_iff p).mp hn
  unfold size product
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, h, natDegree_normalize]
  exact max_le_max le_rfl (natDegree_le_of_dvd
    ((EuclideanDomain.gcd_dvd_left _ _).trans (by
      rw [CPolynomial.monicNormalize_toPoly_eq_normalize]; exact (normalize_associated _).dvd)) hp)

/-- The actual field roots and the number of factor refinements, with
the same constant and linear fast paths as the field backend. -/
def field (p : Factor) : Array F128 × ℕ :=
  if p == 0 then (#[], 0)
  else if p.val.size ≤ 1 then (#[], 0)
  else if p.val.size = 2 && !(p.coeff 1 == 0) then
    (CPolynomial.rootsFromLinearFactors p #[p], 0)
  else
    let results := candidates (product p)
    (CPolynomial.rootsFromLinearFactors p (representedLinearFactorsOnly results.1), results.2)

theorem field_eq (p : Factor) : (field p).1 = shoupRoots.rootsInField p := by
  change _ = rootsInFiniteFieldWith mulCtx modCtx traceContext.toFiniteFieldContext
    (shoupLinearFactorProductSplitter traceContext) p
  unfold field rootsInFiniteFieldWith
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · dsimp only
        rw [candidates_eq]
        rfl

theorem field_bound (p : Factor) :
    (field p).2 ≤ 128 * size p := by
  unfold field
  split
  · exact Nat.zero_le _
  · rename_i hn
    have hp : p ≠ 0 := by simpa using hn
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact (candidates_bound _).2.trans (Nat.mul_le_mul_left _ (product_le hp))

end PQZcash.Hinoki.Common.Decode.Split

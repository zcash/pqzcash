module

public import PQZcash.Hinoki.TraceRefinement.Internal.PadLaw

@[expose] public section

/-! # Measured fixed-mask weight extension -/

namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Hinoki.Spec PQZcash.Hinoki.ZK PQZcash.Hinoki.ZK.Disclosures
open PQZcash.Hinoki.ZK.LayoutS Module

namespace Measured
variable (c : Circuit)

/-- The physical coordinate vector used to read a single coefficient from a model dual. -/
def unitWord {B : Type} [Field B] (w : Nat) : Words B (geom c) :=
  fun j k b => if flatWord (family c) (j,k,b) = w then 1 else 0

/-- A logical weight vector regarded as the dual acting by its dot product. -/
def weightDual {ι B : Type} [Fintype ι] [Field B] (weights : ι → B) : Dual B (ι → B) :=
  ∑ d : ι, weights d • (LinearMap.proj d : Dual B (ι → B))

private theorem weightDual_single {ι B : Type} [Fintype ι] [DecidableEq ι] [Field B]
    (weights : ι → B) (d : ι) :
    weightDual weights (fun j => if d = j then 1 else 0) = weights d := by
  simp only [weightDual,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

private theorem extend_weightDual {G : Geometry} {S : Placement G} {ι B : Type}
    [Fintype ι] [DecidableEq ι] [Field B] (D : DataLayout S ι) (weights : ι → B) (v : Words B G) :
    D.extend (weightDual weights) v = (∑ d, weights d * wordAt (D.pos d) v) +
      (∑ d, weights d * wordAt (S.homePos (D.copy d)) v) := by
  simp only [DataLayout.extend,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
    weightDual_single,smul_eq_mul,mul_add,Finset.sum_add_distrib]

private def copyNumber (d : Fin (size c)) := (family c).padNum ((payload c).copy d)

private theorem copyGroup (d : Fin (size c)) :
    copyIndex (size c) 128 (start c+d.val) = some (copyNumber c d) := by
  exact data_copy c d

private theorem group_interval (d : Fin (size c)) :
    ∃ i < copiedPads (size c) 128, groupStart (size c) 128 i ≤ start c+d.val ∧
      start c+d.val < groupStart (size c) 128 (i+1) := by
  apply (copy_ranges_cover (Or.inl rfl)).mpr
  have := d.isLt
  have := stop_add c
  have := start_ge c
  omega

private theorem copyNumber_lt (d : Fin (size c)) : copyNumber c d < copiedPads (size c) 128 := by
  obtain ⟨i,hi,lo,up⟩ := group_interval c d
  have h := copyIndex_of_group (Or.inl rfl) hi lo up
  rw [copyGroup,Option.some.injEq] at h
  rwa [h]

private theorem payload_sum {B : Type} [Field B] (weights : Nat → B) (w : Nat) :
    payloadWord 0 weights (size c) 128 w =
      ∑ d : Fin (size c), if start c+d.val = w then weights d.val else 0 := by
  have := stop_add c
  have := start_ge c
  change (if start c ≤ w ∧ w < messageEnd (size c) 128 then weights (w-start c) else 0) = _
  split
  · rename_i hv
    let d : Fin (size c) := ⟨w-start c,by omega⟩
    rw [Finset.sum_eq_single d]
    · simp [d,show start c + (w - start c) = w by omega]
    · intro j _ ne
      have e : start c+j.val ≠ w := fun h => ne (Fin.ext (by dsimp [d]; omega))
      simp [e]
    · simp
  · rename_i hv
    symm
    apply Finset.sum_eq_zero
    intro d _
    have := d.isLt
    simp [show start c+d.val ≠ w by omega]

private theorem fold_range {B : Type} [Field B] (f : Nat → B) (a n : Nat) :
    (List.range' a n).foldl (fun s w => s+f w) 0 = ∑ k ∈ Finset.range n, f (a+k) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range'_concat,Finset.sum_range_succ,ih]

private theorem sum_shift {B : Type} [Field B] (x : B) (lo hi w : Nat) :
    (∑ k ∈ Finset.range (hi-lo), if w = lo+k then x else 0) =
      if lo ≤ w ∧ w < hi then x else 0 := by
  split
  · rename_i hw
    rw [Finset.sum_eq_single (w-lo)]
    · exact ite_eq_left (by omega)
    · intro j _ ne
      simp [show w ≠ lo+j by omega]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rename_i hw
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    simp [show w ≠ lo+j by omega]

private theorem group_sum {B : Type} [Field B] (weights : Nat → B) (i : Nat)
    (hi : i < copiedPads (size c) 128) :
    groupWeight 0 (· + ·) weights (size c) 128 i =
      ∑ d : Fin (size c), if copyNumber c d = i then weights d.val else 0 := by
  unfold groupWeight
  rw [fold_range]
  simp_rw [payload_sum c]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_shift]
  have e : (groupStart (size c) 128 i ≤ start c+d.val ∧ start c+d.val < groupStart (size c) 128 (i+1)) ↔
      copyNumber c d = i := by
    constructor
    · intro ⟨lo,up⟩
      exact Option.some.inj ((copyGroup c d).symm.trans (copyIndex_of_group (Or.inl rfl) hi lo up))
    · intro eq
      obtain ⟨j,hj,lo,up⟩ := group_interval c d
      have e := Option.some.inj ((copyGroup c d).symm.trans (copyIndex_of_group (Or.inl rfl) hj lo up))
      simpa [← eq,e] using And.intro lo up
  simp only [e]

private theorem extended_sum {B : Type} [Field B] (weights : Nat → B) (w : Nat) :
    (payload c).extend (weightDual (fun d : Fin (size c) => weights d.val)) (unitWord c w) =
      payloadWord 0 weights (size c) 128 w +
        ∑ d : Fin (size c), if home (copyNumber c d) = w then weights d.val else 0 := by
  rw [payload_sum c,extend_weightDual]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun d _ => ?_
    have e := data_pos c d
    change _ * (if flatWord (family c) ((payload c).pos d) = w then 1 else 0) = _
    simp [e,mul_ite]
  · refine Finset.sum_congr rfl fun d _ => ?_
    have e : flatWord (family c) ((family c).placement.homePos ((payload c).copy d)) = home (copyNumber c d) :=
      model_home (family c) (cube c) ((payload c).copy d)
    change _ * (if flatWord (family c) ((family c).placement.homePos ((payload c).copy d)) = w then 1 else 0) = _
    simp [e,mul_ite]

/-- At every physical word the Rust-style extension has the coefficient of the measured model
dual at that word. This also includes the zero extension beyond the occupied model. -/
theorem extended_weight {B : Type} [Field B] (weights : Nat → B) (w : Nat) :
    physicalWeight 0 (· + ·) weights (size c) 128 w =
      (payload c).extend (weightDual (fun d : Fin (size c) => weights d.val)) (unitWord c w) := by
  rw [extended_sum c]
  have := start_ge c
  have hcap := cap c
  by_cases hn : ∃ i < copiedPads (size c) 128, home i = w
  · obtain ⟨i,hi,rfl⟩ := hn
    have hw := (home_bounds (Nat.lt_of_lt_of_le hi hcap)).2.1
    have zero : payloadWord 0 weights (size c) 128 (home i) = 0 := by
      change (if start c ≤ home i ∧ home i < messageEnd (size c) 128 then _ else _) = _
      simp [show ¬ start c ≤ home i by omega]
    rw [physicalWeight_home _ _ _ hcap hi,zero,zero_add,group_sum c _ _ hi]
    apply Finset.sum_congr rfl
    intro d _
    have e : home (copyNumber c d) = home i ↔ copyNumber c d = i :=
      ⟨home_injective,congrArg home⟩
    simp [e]
  · have z : (∑ d : Fin (size c), if home (copyNumber c d) = w then weights d.val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      simp [show home (copyNumber c d) ≠ w from fun h => hn ⟨_,copyNumber_lt c d,h⟩]
    rw [z,add_zero]
    by_cases hp : w < 3072
    · have zero : payloadWord 0 weights (size c) 128 w = 0 := by
        change (if start c ≤ w ∧ w < messageEnd (size c) 128 then _ else _) = _
        simp [show ¬ start c ≤ w by omega]
      rw [zero,physicalWeight,ite_eq_left hp]
      cases eq : entropyIndex (size c) 128 w with
      | none => rfl
      | some j =>
        have ⟨hj,he⟩ := entropyWord_of_index eq
        have h : ¬1392 ≤ j := by
          intro hj'
          have e : entropyWord j = home (j-1392) := by
            simp [entropyWord,show ¬j<1280 by omega,show ¬j<1392 by omega]
          apply hn
          exact ⟨j-1392,by unfold pads at hj; omega,e.symm.trans he⟩
        simp [h]
    · simp [physicalWeight,hp]

end Measured
end PQZcash.Hinoki.TraceRefinement.Internal

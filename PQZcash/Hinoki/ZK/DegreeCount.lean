module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import PQZcash.Hinoki.ZK.GoodProbCoins

@[expose] public section

/-!
# A degree count: the facts that are not about the proof system

Linear algebra, polynomials and one count of sets, for the bound of `CoinFreeDegree.lean` on
the positions of the public check. Nothing here mentions a basis, a geometry or a coin.

The argument replaces functionals of an independent family by others, a few at a time. The
family stays independent when a determinant is not zero; the determinant is a polynomial in the
point that is added; its leading coefficient is the determinant of the family before the
replacement. So few points are bad at each replacement, and a uniform set of points is built
from the empty set by adding one point at a time.

## Results

* `exists_dual_vector`: a member of a finite independent family of functionals has a vector on
  which it is `1` and the others vanish.
* `linearIndependent_replace`: an independent family stays independent when some members are
  replaced, if the new members have an invertible matrix on vectors that the kept members
  annihilate.
* `natDegree_det_le`, `coeff_det_of_natDegree_le`: the determinant of an `n × n` matrix of
  polynomials of degree at most `D` has degree at most `n · D`, and its coefficient of that
  degree is the determinant of the coefficients of degree `D`.
* `card_roots_sdiff_add_le`: a nonzero polynomial divisible by `(X - r) ^ c` for every `r` of a
  set `R` has at most `deg - c · |R|` roots outside `R`.
* `posLaw_not_good_le`: let a property of sets of positions hold for the empty set, and let at
  most `D t` positions spoil it when one position is added to a set of `t < q` positions with
  the property. Then a uniform set of `q` positions among `P` lacks the property with
  probability at most `(D 0 + … + D (q - 1)) / (P + 1 - q)`.
-/

namespace PQZcash.Hinoki.ZK.DegreeCount

open PQZcash.Oracle LinearMap Module Polynomial GoodProb

open scoped ENNReal

/-! ## Replacing members of an independent family of functionals -/

section Replace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A member of a finite independent family of functionals has a vector on which it is `1`
and every other member vanishes. -/
theorem exists_dual_vector {J : Type*} [Finite J] (F : J → Dual K V)
    (hF : LinearIndependent K F) (j₀ : J) :
    ∃ v : V, F j₀ v = 1 ∧ ∀ j, j ≠ j₀ → F j v = 0 := by
  by_contra hno
  have hker : ⨅ j : {j : J // j ≠ j₀}, ker (F j) ≤ ker (F j₀) := by
    intro v hv
    rw [Submodule.mem_iInf] at hv
    by_contra hv0
    have hv1 : F j₀ v ≠ 0 := hv0
    refine hno ⟨(F j₀ v)⁻¹ • v, ?_, fun j hj => ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv1]
    · rw [map_smul, LinearMap.mem_ker.mp (hv ⟨j, hj⟩), smul_zero]
  have hmem := mem_span_of_iInf_ker_le_ker hker
  have hrange : (Set.range fun j : {j : J // j ≠ j₀} => F j) = F '' {j | j ≠ j₀} := by
    ext φ
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  rw [hrange] at hmem
  exact hF.notMem_span_image (s := {j | j ≠ j₀}) (fun h => h rfl) hmem

/-- **An independent family stays independent when some members are replaced**, if the kept
members vanish on vectors `w` on which the new members have an invertible matrix. The members
replaced are those of index `e lam`. -/
theorem linearIndependent_replace {J Λ : Type*} [Fintype J] [Fintype Λ] [DecidableEq Λ]
    (F F' : J → Dual K V) (e : Λ → J) (he : Function.Injective e)
    (hF : LinearIndependent K F) (hsame : ∀ j, (∀ lam, e lam ≠ j) → F' j = F j) (w : Λ → V)
    (hw : ∀ j, (∀ lam, e lam ≠ j) → ∀ mu, F j (w mu) = 0)
    (hdet : (Matrix.of fun lam mu => F' (e lam) (w mu)).det ≠ 0) :
    LinearIndependent K F' := by
  classical
  rw [Fintype.linearIndependent_iff] at hF ⊢
  intro g hg
  have hsum : ∀ mu, ∑ lam, g (e lam) * F' (e lam) (w mu) = 0 := by
    intro mu
    have h1 := LinearMap.congr_fun hg (w mu)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at h1
    rw [← h1, ← Finset.sum_image (f := fun j => g j * F' j (w mu)) (s := Finset.univ) (g := e)
      (fun a _ b _ hab => he hab)]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hne : ∀ lam, e lam ≠ j := fun lam h =>
      hj (Finset.mem_image.mpr ⟨lam, Finset.mem_univ _, h⟩)
    rw [hsame j hne, hw j hne, mul_zero]
  have hge : (fun lam => g (e lam)) = 0 :=
    Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun mu => by
      simpa [Matrix.vecMul, dotProduct] using hsum mu)
  refine hF g ?_
  rw [← hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : ∃ lam, e lam = j
  · obtain ⟨lam, rfl⟩ := hj
    rw [show g (e lam) = 0 from congrFun hge lam, zero_smul, zero_smul]
  · push Not at hj
    rw [hsame j hj]

end Replace

/-! ## The determinant of a matrix of polynomials -/

section Det

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a matrix of polynomials of degree at most `D` has degree at most
`|n| · D`. -/
theorem natDegree_det_le (M : Matrix n n R[X]) (D : ℕ) (h : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ D fun i _ => h _ _).trans_eq ?_
  rw [Finset.card_univ, smul_eq_mul]

/-- The coefficient of degree `|n| · D` of the determinant of a matrix of polynomials of degree
at most `D` is the determinant of their coefficients of degree `D`. -/
theorem coeff_det_of_natDegree_le (M : Matrix n n R[X]) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.coeff (Fintype.card n * D) = (Matrix.of fun i j => (M i j).coeff D).det := by
  rw [Matrix.det_apply', Matrix.det_apply', finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← C_eq_intCast, coeff_C_mul]
  congr 1
  have h1 := coeff_prod_of_natDegree_le (s := Finset.univ) (fun i => M (σ i) i) D
    fun i _ => h _ _
  rw [Finset.card_univ] at h1
  exact h1

end Det

/-! ## Roots outside a set of roots of high multiplicity -/

/-- A nonzero polynomial divisible by `(X - r) ^ c` for every `r ∈ R` has at most
`deg - c · |R|` roots outside `R`. -/
theorem card_roots_sdiff_add_le {K : Type*} [Field K] [DecidableEq K] (p : K[X]) (hp : p ≠ 0)
    (R : Finset K) (c : ℕ) (hR : ∀ r ∈ R, (X - C r) ^ c ∣ p) :
    (p.roots.toFinset \ R).card + c * R.card ≤ p.natDegree := by
  have hcount : ∀ r ∈ R, c ≤ p.roots.count r := fun r hr => by
    rw [count_roots]
    exact (le_rootMultiplicity_iff hp).mpr (hR r hr)
  have hone : ∀ r ∈ p.roots.toFinset \ R, 1 ≤ p.roots.count r := fun r hr =>
    Multiset.one_le_count_iff_mem.mpr
      (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hr).1)
  have hsum : ∑ r ∈ p.roots.toFinset \ R ∪ R, p.roots.count r = Multiset.card p.roots :=
    Multiset.sum_count_eq_card fun r hr =>
      Finset.mem_union.mpr (by
        by_cases h : r ∈ R
        · exact Or.inr h
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr hr, h⟩))
  rw [Finset.sum_union Finset.sdiff_disjoint] at hsum
  have h1 := Finset.card_nsmul_le_sum _ _ 1 hone
  have h2 := Finset.card_nsmul_le_sum _ _ c hcount
  rw [smul_eq_mul] at h1 h2
  have h3 := card_roots' p
  rw [Nat.mul_comm] at h2
  omega

/-! ## Sets of positions built one position at a time -/

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One step of the count: the sets of `s + 1` positions without the property, counted through
the sets of `s` positions they contain. -/
theorem card_not_good_succ_le (Good : Finset α → Prop) [DecidablePred Good] (D s : ℕ)
    (hstep : ∀ Q : Finset α, Q.card = s → Good Q →
      ∃ Bad : Finset α, Bad.card ≤ D ∧ ∀ y, y ∉ Q → y ∉ Bad → Good (insert y Q)) :
    ((Finset.powersetCard (s + 1) Finset.univ).filter fun Q : Finset α => ¬ Good Q).card *
        (s + 1) ≤
      ((Finset.powersetCard s Finset.univ).filter fun Q : Finset α => ¬ Good Q).card *
          (Fintype.card α - s) +
        (Fintype.card α).choose s * D := by
  set bad' := (Finset.powersetCard (s + 1) Finset.univ).filter fun Q : Finset α => ¬ Good Q
  set all := Finset.powersetCard s (Finset.univ : Finset α)
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := bad') (t := all) (r := fun (Q : Finset α) (Q' : Finset α) => Q' ⊆ Q)
  have hleft : bad'.card * (s + 1) ≤
      ∑ Q ∈ bad', (all.bipartiteAbove (fun (Q : Finset α) (Q' : Finset α) => Q' ⊆ Q) Q).card := by
    refine le_trans (le_of_eq (smul_eq_mul _ _).symm) (Finset.card_nsmul_le_sum bad'
      (fun Q => (all.bipartiteAbove (fun (Q : Finset α) (Q' : Finset α) => Q' ⊆ Q) Q).card)
      (s + 1) fun Q hQ => ?_)
    have hQc : Q.card = s + 1 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
    have hsub : Finset.powersetCard s Q ⊆
        all.bipartiteAbove (fun (Q : Finset α) (Q' : Finset α) => Q' ⊆ Q) Q := fun Q' hQ' => by
      have h := Finset.mem_powersetCard.mp hQ'
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.2⟩, h.1⟩
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_powersetCard, hQc, Nat.choose_succ_self_right]
  have hright : ∀ Q' ∈ all,
      (bad'.bipartiteBelow (fun (Q : Finset α) (Q' : Finset α) => Q' ⊆ Q) Q').card ≤
        if Good Q' then D else Fintype.card α - s := by
    intro Q' hQ'
    have hQ'c : Q'.card = s := (Finset.mem_powersetCard.mp hQ').2
    have hins : ∀ Q ∈ bad'.bipartiteBelow (fun (Q : Finset α) (Q' : Finset α) => Q' ⊆ Q) Q',
        ∃ y, y ∉ Q' ∧ insert y Q' = Q := fun Q hQ => by
      have h := Finset.mem_filter.mp hQ
      have hQc : Q.card = s + 1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h.1).1).2
      exact Finset.exists_eq_insert_iff.mpr ⟨h.2, by rw [hQ'c, hQc]⟩
    split_ifs with hg
    · obtain ⟨Bad, hBad, hgood⟩ := hstep Q' hQ'c hg
      refine le_trans ?_ hBad
      refine le_trans (Finset.card_le_card fun Q hQ => ?_)
        (Finset.card_image_le (s := Bad) (f := fun y => insert y Q'))
      obtain ⟨y, hy, rfl⟩ := hins Q hQ
      have hnot : ¬ Good (insert y Q') :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
      refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
      by_contra hyB
      exact hnot (hgood y hy hyB)
    · have hcard : (Finset.univ \ Q').card = Fintype.card α - s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hQ'c]
      rw [← hcard]
      refine le_trans (Finset.card_le_card fun Q hQ => ?_)
        (Finset.card_image_le (s := Finset.univ \ Q') (f := fun y => insert y Q'))
      obtain ⟨y, hy, rfl⟩ := hins Q hQ
      exact Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hsumr : ∑ Q' ∈ all, (if Good Q' then D else Fintype.card α - s) ≤
      (all.filter fun Q : Finset α => ¬ Good Q).card * (Fintype.card α - s) +
        (Fintype.card α).choose s * D := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, add_comm]
    have hc : (all.filter fun Q : Finset α => Good Q).card ≤ (Fintype.card α).choose s := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right D hc) _
  exact hleft.trans (hdc.le.trans ((Finset.sum_le_sum hright).trans hsumr))

/-- **The sets of `q` positions without the property are at most
`(D 0 + … + D (q - 1)) / (|α| + 1 - q)` of all**, when the empty set has the property and at
most `D t` positions spoil it when one position is added to a set of `t < q` positions with the
property. -/
theorem card_not_good_le (Good : Finset α → Prop) [DecidablePred Good] (D : ℕ → ℕ) (q : ℕ)
    (hq : q ≤ Fintype.card α) (h0 : Good ∅)
    (hstep : ∀ Q : Finset α, Q.card < q → Good Q →
      ∃ Bad : Finset α, Bad.card ≤ D Q.card ∧ ∀ y, y ∉ Q → y ∉ Bad → Good (insert y Q)) :
    ∀ s, s ≤ q →
      ((Finset.powersetCard s Finset.univ).filter fun Q : Finset α => ¬ Good Q).card *
          (Fintype.card α + 1 - q) ≤
        (∑ t ∈ Finset.range s, D t) * (Fintype.card α).choose s
  | 0, _ => by
    have h : ((Finset.powersetCard 0 Finset.univ).filter fun Q : Finset α => ¬ Good Q) = ∅ := by
      rw [Finset.powersetCard_zero]
      exact Finset.filter_eq_empty_iff.mpr fun Q hQ => by
        rw [Finset.mem_singleton.mp hQ]
        exact not_not.mpr h0
    rw [h]
    simp
  | s + 1, hs => by
    have ih := card_not_good_le Good D q hq h0 hstep s (by omega)
    have h1 := card_not_good_succ_le Good (D s) s fun Q hQ hg => by
      obtain ⟨Bad, hB, hgood⟩ := hstep Q (by omega) hg
      exact ⟨Bad, hQ ▸ hB, hgood⟩
    have hch := Nat.choose_succ_right_eq (Fintype.card α) s
    rw [Finset.sum_range_succ]
    generalize ∑ t ∈ Finset.range s, D t = A at ih ⊢
    generalize D s = Ds at h1 ⊢
    generalize ((Finset.powersetCard (s + 1) Finset.univ).filter
      fun Q : Finset α => ¬ Good Q).card = b' at h1 ⊢
    generalize ((Finset.powersetCard s Finset.univ).filter
      fun Q : Finset α => ¬ Good Q).card = b at ih h1
    generalize (Fintype.card α).choose (s + 1) = c' at hch ⊢
    generalize (Fintype.card α).choose s = c at ih h1 hch
    generalize Fintype.card α = N at hq ih h1 hch ⊢
    have hNq : N + 1 - q ≤ N - s := by omega
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos s)
    calc (s + 1) * (b' * (N + 1 - q))
        = b' * (s + 1) * (N + 1 - q) := by ring
      _ ≤ (b * (N - s) + c * Ds) * (N + 1 - q) := Nat.mul_le_mul_right _ h1
      _ = b * (N + 1 - q) * (N - s) + c * Ds * (N + 1 - q) := by ring
      _ ≤ A * c * (N - s) + c * Ds * (N - s) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ hNq)
      _ = (A + Ds) * (c * (N - s)) := by ring
      _ = (A + Ds) * (c' * (s + 1)) := by rw [hch]
      _ = (s + 1) * ((A + Ds) * c') := by ring

/-- **A uniform set of `q` positions among `P` lacks the property with probability at most
`(D 0 + … + D (q - 1)) / (P + 1 - q)`**, when the empty set has the property and at most `D t`
positions spoil it when one position is added to a set of `t < q` positions with the
property. -/
theorem posLaw_not_good_le {P q : ℕ} (h : q ≤ P) (Good : Finset (Fin P) → Prop) (D : ℕ → ℕ)
    (h0 : Good ∅)
    (hstep : ∀ Q : Finset (Fin P), Q.card < q → Good Q →
      ∃ Bad : Finset (Fin P), Bad.card ≤ D Q.card ∧ ∀ y, y ∉ Q → y ∉ Bad → Good (insert y Q)) :
    (posLaw P q h).toOuterMeasure {s | ¬ Good s.1} ≤
      ((∑ t ∈ Finset.range q, D t : ℕ) : ℝ≥0∞) / ((P + 1 - q : ℕ) : ℝ≥0∞) := by
  classical
  have hne := posSet_nonempty h
  rw [posLaw, uniform_apply_set, Set.ncard_eq_toFinset_card']
  have hset : ({s : PosSet P q | ¬ Good s.1}).toFinset =
      Finset.univ.filter fun s : PosSet P q => ¬ Good s.1 := by
    ext s
    simp
  rw [hset]
  have hle : (Finset.univ.filter fun s : PosSet P q => ¬ Good s.1).card ≤
      ((Finset.powersetCard q Finset.univ).filter fun Q : Finset (Fin P) => ¬ Good Q).card := by
    rw [← Finset.card_image_of_injective _
      (Subtype.val_injective (p := fun s : Finset (Fin P) => s.card = q))]
    refine Finset.card_le_card fun Q hQ => ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩, (Finset.mem_filter.mp hs).2⟩
  have hmain := card_not_good_le Good D q (by simpa using h) h0 hstep q le_rfl
  rw [Fintype.card_fin] at hmain
  have hck : Fintype.card (PosSet P q) = P.choose q := by
    simp
  have hfin : (Finset.univ.filter fun s : PosSet P q => ¬ Good s.1).card * (P + 1 - q) ≤
      Fintype.card (PosSet P q) * ∑ t ∈ Finset.range q, D t := by
    rw [hck]
    calc _ ≤ _ := Nat.mul_le_mul_right _ hle
      _ ≤ (∑ t ∈ Finset.range q, D t) * P.choose q := hmain
      _ = P.choose q * ∑ t ∈ Finset.range q, D t := Nat.mul_comm _ _
  have hc0 : (Fintype.card (PosSet P q) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card (PosSet P q) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hP0 : ((P + 1 - q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPt : ((P + 1 - q : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_le_iff hc0 hct, mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPt)]
  exact_mod_cast hfin

end Count

end PQZcash.Hinoki.ZK.DegreeCount

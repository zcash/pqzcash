module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.ZK.Uniform

@[expose] public section

/-!
# Probability tools for the completeness of the public check

`Prune.goodCheckPruned` is a public check under which hiding is exact. How often it passes for
honest coins is a statement of completeness, and a separate one. This file holds the tools that
the bounds of `GoodProbScalar` and `GoodProbRank` use. Nothing here mentions the opening.

## Results

* `prob_iUnion_le_card`, `prob_union_le`, `prob_exists_le`: the union bound for a `PMF`.
* `prodLaw_prob_le`: for an independent pair `(a, b)`, an event has probability at most the
  probability that `a` is in a set `S` plus a bound on the event that holds for every `a`
  outside `S`.
* `uniform_coord_prob_le`: **the bound for one fresh coordinate.** Let `E` be a set of points of
  `σ → K`. If, for every choice of the other coordinates, at most `d` values of coordinate `i`
  give a point of `E`, then a uniform point is in `E` with probability at most `d / |K|`.
* `coord_event_prob_le`, `FreshOff`: the same bound for an event `R f (f i)` whose relation `R`
  does not read coordinate `i`, and the laws under which it holds for every coordinate outside
  a set of fixed ones.
* `prodLaw_prob_le_of_forall_fst`, `prodLaw_prob_le_of_forall_snd`: an event of an independent
  pair that is unlikely for every value of one part is unlikely.
* `ncard_affine_root_le_one`, `ncard_eval_eq_zero_le`, `ncard_quadratic_root_le_two`: an affine
  function that is not zero has at most one root, a nonzero polynomial at most its degree, and
  `e₀ + s (s + 1) e₁` with `e₁ ≠ 0` at most two.
* `exists_mem_span_of_not_linearIndependent`, `ncard_mem_span_le`: if a family that extends a
  linearly independent family `F` is dependent, one of the added members is in the span of all
  others; and a functional that depends on a parameter `t` is in a span that kills a vector `v`
  only if it vanishes at `v`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle MeasureTheory
open scoped ENNReal

/-! ## Union bounds -/

section Union

variable {α : Type*} (p : PMF α)

/-- A smaller event has a smaller probability. -/
theorem prob_mono {s t : Set α} (h : s ⊆ t) : p.toOuterMeasure s ≤ p.toOuterMeasure t :=
  measure_mono h

/-- The union bound for two events. -/
theorem prob_union_le (s t : Set α) :
    p.toOuterMeasure (s ∪ t) ≤ p.toOuterMeasure s + p.toOuterMeasure t :=
  measure_union_le s t

/-- The probability of an event is at most `1`. -/
theorem prob_le_one (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a

/-- **The union bound.** If each of finitely many events has probability at most `ε`, their
union has probability at most the number of events times `ε`. -/
theorem prob_iUnion_le_card {ι : Type*} [Fintype ι] (E : ι → Set α) {ε : ℝ≥0∞}
    (h : ∀ i, p.toOuterMeasure (E i) ≤ ε) :
    p.toOuterMeasure (⋃ i, E i) ≤ Fintype.card ι * ε := by
  refine (measure_iUnion_fintype_le p.toOuterMeasure E).trans ?_
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The union bound with a count for each event, in units of `ε`. -/
theorem prob_iUnion_le_sum {ι : Type*} [Fintype ι] (E : ι → Set α) (b : ι → ℕ) {ε : ℝ≥0∞}
    (h : ∀ i, p.toOuterMeasure (E i) ≤ b i * ε) :
    p.toOuterMeasure (⋃ i, E i) ≤ ((∑ i, b i : ℕ) : ℝ≥0∞) * ε := by
  refine (measure_iUnion_fintype_le p.toOuterMeasure E).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i

/-- The union bound for two events, from a bound on each. The form the bad-event sums of the
`GoodProb*` files use. -/
theorem prob_union_le_add {s t : Set α} {a b : ℝ≥0∞} (hs : p.toOuterMeasure s ≤ a)
    (ht : p.toOuterMeasure t ≤ b) : p.toOuterMeasure (s ∪ t) ≤ a + b :=
  (prob_union_le p s t).trans (add_le_add hs ht)

/-- The union bound for an event `∃ i, Q i`, with a count for each `i` in units of `ε`. -/
theorem prob_exists_le {ι : Type*} [Fintype ι] (Q : ι → α → Prop) (b : ι → ℕ) {ε : ℝ≥0∞}
    (h : ∀ i, p.toOuterMeasure {a | Q i a} ≤ b i * ε) :
    p.toOuterMeasure {a | ∃ i, Q i a} ≤ ((∑ i, b i : ℕ) : ℝ≥0∞) * ε := by
  have e : {a | ∃ i, Q i a} = ⋃ i, {a | Q i a} := by
    ext a
    simp
  rw [e]
  exact prob_iUnion_le_sum p _ b h

/-- An event `c ∧ Q` for a fixed proposition `c` counts only when `c` holds. -/
theorem prob_and_le (c : Prop) [Decidable c] (Q : α → Prop) (b : ℕ) {ε : ℝ≥0∞}
    (h : c → p.toOuterMeasure {a | Q a} ≤ b * ε) :
    p.toOuterMeasure {a | c ∧ Q a} ≤ ((if c then b else 0 : ℕ) : ℝ≥0∞) * ε := by
  by_cases hc : c
  · simpa [hc] using h hc
  · simp [hc]

end Union

/-! ## An independent pair -/

/-- **An event of an independent pair, split by its first part.** If for every `a` outside `S`
the event has probability at most `ε` over `b`, the event has probability at most the
probability of `S` plus `ε`. -/
theorem prodLaw_prob_le {α β : Type*} (μ : PMF α) (ν : PMF β) (E : Set (α × β)) (S : Set α)
    {ε : ℝ≥0∞} (h : ∀ a, a ∉ S → ν.toOuterMeasure {b | (a, b) ∈ E} ≤ ε) :
    (prodLaw μ ν).toOuterMeasure E ≤ μ.toOuterMeasure S + ε := by
  classical
  rw [prodLaw, PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ a, μ a * (ν.map (Prod.mk a)).toOuterMeasure E ≤ S.indicator μ a + μ a * ε := by
    intro a
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha]
      exact (mul_le_of_le_one_right' (prob_le_one ν _)).trans le_self_add
    · rw [Set.indicator_of_notMem ha, zero_add]
      exact mul_le_mul_right (h a ha) _
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul, PMF.toOuterMeasure_apply]

/-- An event of an independent pair that has probability at most `ε` over `b` for every `a`
has probability at most `ε`. -/
theorem prodLaw_prob_le_of_forall_fst {α β : Type*} (μ : PMF α) (ν : PMF β) (E : Set (α × β))
    {ε : ℝ≥0∞} (h : ∀ a, ν.toOuterMeasure {b | (a, b) ∈ E} ≤ ε) :
    (prodLaw μ ν).toOuterMeasure E ≤ ε :=
  (prodLaw_prob_le μ ν E ∅ fun a _ => h a).trans_eq (by simp)

/-- An event of an independent pair that has probability at most `ε` over `a` for every `b`
has probability at most `ε`. -/
theorem prodLaw_prob_le_of_forall_snd {α β : Type*} (μ : PMF α) (ν : PMF β) (E : Set (α × β))
    {ε : ℝ≥0∞} (h : ∀ b, μ.toOuterMeasure {a | (a, b) ∈ E} ≤ ε) :
    (prodLaw μ ν).toOuterMeasure E ≤ ε := by
  have hswap : (prodLaw μ ν).toOuterMeasure E =
      (prodLaw ν μ).toOuterMeasure {x | (x.2, x.1) ∈ E} := by
    rw [prodLaw_eq_bind_swap, PMF.toOuterMeasure_bind_apply, prodLaw,
      PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun b => ?_
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hswap]
  exact prodLaw_prob_le_of_forall_fst ν μ _ h

/-! ## One fresh coordinate -/

/-- **The bound for one fresh coordinate.** Let `E` be a set of points of `σ → K`. If for every
point `b` at most `d` values `t` of coordinate `i` put `Function.update b i t` in `E`, a uniform
point is in `E` with probability at most `d / |K|`. -/
theorem uniform_coord_prob_le {σ K : Type*} [Fintype σ] [DecidableEq σ] [Fintype K] [Nonempty K]
    (i : σ) (E : Set (σ → K)) (d : ℕ)
    (h : ∀ b : σ → K, {t : K | Function.update b i t ∈ E}.ncard ≤ d) :
    (uniform (σ → K)).toOuterMeasure E ≤ (d : ℝ≥0∞) / Fintype.card K := by
  classical
  rw [uniform_apply_set]
  -- The pairs `(b, t)` with `update b i t ∈ E`, counted by `b` and counted by the point they give.
  set A : Finset ((σ → K) × K) := Finset.univ.filter fun x => Function.update x.1 i x.2 ∈ E
    with hAdef
  have hA : A.card ≤ Fintype.card (σ → K) * d := by
    rw [hAdef, Finset.card_filter, Fintype.sum_prod_type]
    have hsum : ∑ _b : σ → K, d = Fintype.card (σ → K) * d := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    refine (Finset.sum_le_sum fun b _ => ?_).trans_eq hsum
    rw [← Finset.card_filter]
    have e : ({t : K | Function.update b i t ∈ E}).ncard =
        (Finset.univ.filter fun t : K => Function.update b i t ∈ E).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext t
      simp
    exact (e.symm.le).trans (h b)
  have hE : E.ncard * Fintype.card K ≤ A.card := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_univ (α := K), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun x : (σ → K) × K => (Function.update x.1 i x.2, x.1 i)) ?_ ?_
    · intro x hx
      have hx1 : x.1 ∈ E := by simpa using (Finset.mem_product.mp hx).1
      simp only [hAdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Function.update_idem, Function.update_eq_self]
      exact hx1
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      have h2 : x.2 = y.2 := by
        have := congrFun hxy.1 i
        simpa using this
      have h1 : x.1 = y.1 := by
        funext j
        by_cases hj : j = i
        · rw [hj, hxy.2]
        · have := congrFun hxy.1 j
          simpa [Function.update_of_ne hj] using this
      exact Prod.ext h1 h2
  have hk0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hkt : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt)]
  exact_mod_cast hE.trans hA

/-- The bound for one fresh coordinate, for an event `R f (f i)` whose relation `R` does not
read coordinate `i` of `f`, in units of `1 / |K|`. -/
theorem coord_event_prob_le {σ K : Type*} [Fintype σ] [DecidableEq σ] [Fintype K] [Nonempty K]
    (i : σ) (R : (σ → K) → K → Prop) (hR : ∀ b t s, R (Function.update b i t) s ↔ R b s) (d : ℕ)
    (hd : ∀ b, {s : K | R b s}.ncard ≤ d) :
    (uniform (σ → K)).toOuterMeasure {f | R f (f i)} ≤ d * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [← div_eq_mul_inv]
  refine uniform_coord_prob_le i _ d fun b => ?_
  have e : {t : K | Function.update b i t ∈ {f | R f (f i)}} = {s | R b s} := by
    ext t
    simp [hR]
  rw [e]
  exact hd b

/-- Under the law `μ` every coordinate outside `fixed` is fresh: an event `R f (f i)` whose
relation `R` does not read coordinate `i` of `f`, and which holds for at most `d` values of that
coordinate, has probability at most `d / |K|`. The uniform law has this for every coordinate
(`freshOff_uniform`), and so has a law that fixes the coordinates in `fixed` and draws the others
uniformly. -/
def FreshOff {σ K : Type*} [DecidableEq σ] [Fintype K] (μ : PMF (σ → K)) (fixed : Set σ) :
    Prop :=
  ∀ i, i ∉ fixed → ∀ R : (σ → K) → K → Prop, (∀ b t s, R (Function.update b i t) s ↔ R b s) →
    ∀ d : ℕ, (∀ b, {s : K | R b s}.ncard ≤ d) →
      μ.toOuterMeasure {f | R f (f i)} ≤ d * (Fintype.card K : ℝ≥0∞)⁻¹

/-- The uniform law makes every coordinate fresh, whatever set is called fixed
(`coord_event_prob_le`). -/
theorem freshOff_uniform {σ K : Type*} [Fintype σ] [DecidableEq σ] [Fintype K] [Nonempty K]
    (fixed : Set σ) : FreshOff (uniform (σ → K)) fixed :=
  fun i _ R hR d hd => coord_event_prob_le i R hR d hd

/-! ## Roots -/

section Roots

variable {K : Type*} [Field K]

/-- An affine function `a * t + b` that is not zero has at most one root. -/
theorem ncard_affine_root_le_one (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    {t : K | a * t + b = 0}.ncard ≤ 1 := by
  have hsub : {t : K | a * t + b = 0} ⊆ {-b / a} := by
    intro t ht
    have ht' : a * t + b = 0 := ht
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_add] at ht'
      exact h.elim (fun h => h rfl) fun h => h ht'
    rw [Set.mem_singleton_iff, eq_div_iff ha]
    linear_combination ht'
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- A nonzero polynomial has at most as many roots as its degree. -/
theorem ncard_eval_eq_zero_le {P : Polynomial K} (hP : P ≠ 0) :
    {t : K | P.eval t = 0}.ncard ≤ P.natDegree := by
  classical
  have hsub : {t : K | P.eval t = 0} ⊆ (P.roots.toFinset : Set K) := by
    intro t ht
    simpa [Polynomial.mem_roots hP] using ht
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)

/-- A quadratic `e₀ + s (s + 1) e₁` with `e₁ ≠ 0` has at most two roots. -/
theorem ncard_quadratic_root_le_two (e₀ e₁ : K) (h : e₁ ≠ 0) :
    {s : K | e₀ + s * (s + 1) * e₁ = 0}.ncard ≤ 2 := by
  let P : Polynomial K := Polynomial.C e₁ * Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
    Polynomial.C e₀
  have hP : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial K => p.coeff 2) h0
    simp [P, Polynomial.coeff_X_pow] at hc
    exact h hc
  have hdeg : P.natDegree ≤ 2 := by
    simp only [P]
    compute_degree
  have e : {s : K | e₀ + s * (s + 1) * e₁ = 0} = {s | P.eval s = 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    constructor <;> intro hs <;> linear_combination hs
  rw [e]
  exact (ncard_eval_eq_zero_le hP).trans hdeg

end Roots

/-! ## A dependent extension of an independent family -/

section Span

variable {K V R P : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If a family that extends a linearly independent family `F` by the members `G` is linearly
dependent, some `G j` is in the span of `F` and of the other `G i`. -/
theorem exists_mem_span_of_not_linearIndependent [Fintype R] [Fintype P] [DecidableEq P]
    (F : R → V) (G : P → V) (hF : LinearIndependent K F)
    (h : ¬ LinearIndependent K (Sum.elim F G)) :
    ∃ j, G j ∈ Submodule.span K (Set.range F ∪ G '' {i | i ≠ j}) := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hsum, i₀, hi₀⟩ := h
  rw [Fintype.sum_sum_type] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr] at hsum
  by_cases hP : ∃ j, g (Sum.inr j) ≠ 0
  · obtain ⟨j, hj⟩ := hP
    refine ⟨j, ?_⟩
    have hsplit : g (Sum.inr j) • G j =
        -(∑ r, g (Sum.inl r) • F r + ∑ i ∈ Finset.univ.erase j, g (Sum.inr i) • G i) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      exact hsum
    have hmem : g (Sum.inr j) • G j ∈ Submodule.span K (Set.range F ∪ G '' {i | i ≠ j}) := by
      rw [hsplit]
      refine neg_mem (add_mem (sum_mem fun r _ => Submodule.smul_mem _ _ ?_)
        (sum_mem fun i hi => Submodule.smul_mem _ _ ?_))
      · exact Submodule.subset_span (Or.inl ⟨r, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩)
    exact (Submodule.smul_mem_iff _ hj).mp hmem
  · push Not at hP
    simp only [hP, zero_smul, Finset.sum_const_zero, add_zero] at hsum
    have hF' := Fintype.linearIndependent_iff.mp hF (fun r => g (Sum.inl r)) hsum
    rcases i₀ with r | j
    · exact absurd (hF' r) hi₀
    · exact absurd (hP j) hi₀

/-- A functional `ψ t` that is in a set of functionals whose span kills `v` vanishes at `v`. So
the parameters `t` with `ψ t` in that span are among the roots of `t ↦ ψ t v`. -/
theorem ncard_mem_span_le [Finite K] (W : Set (Module.Dual K V)) (ψ : K → Module.Dual K V)
    (v : V) (hv : ∀ φ ∈ W, φ v = 0) {d : ℕ} (hroot : {t : K | ψ t v = 0}.ncard ≤ d) :
    {t : K | ψ t ∈ Submodule.span K W}.ncard ≤ d := by
  refine (Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)).trans hroot
  have hle : Submodule.span K W ≤ LinearMap.ker (LinearMap.applyₗ (R := K) v) :=
    Submodule.span_le.mpr fun φ hφ => LinearMap.mem_ker.mpr (hv φ hφ)
  exact LinearMap.mem_ker.mp (hle ht)

end Span

end PQZcash.Hinoki.ZK.GoodProb

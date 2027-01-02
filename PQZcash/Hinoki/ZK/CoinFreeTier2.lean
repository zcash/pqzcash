module

public import PQZcash.Hinoki.ZK.CoinFreeCoincide
public import PQZcash.Hinoki.ZK.PruneGen

@[expose] public section

/-!
# The part of `Level.Good` without a coin, when no two opened columns are closed together

`CoinFreeNovel.lean` shows that the part of `Level.Good` at level 1 that reads no field coin
(`GoodProb.CoinFree`) holds when no opened column of level 1 lies in the span of the other opened
columns and of the values of the opened positions of level 0. This file proves it from a weaker
condition, for opened positions of level 0 with distinct values: no value lies in the span of the
opened columns, and no two opened columns lie together in the span of the other columns and of the
values. It is deterministic, holds for every basis that is linearly independent over `ZMod 2`, and
is part of the completeness of the retry policy. It says nothing about hiding.
`CoinFreeTier2Bound.lean` turns it into a probability.

The conjecture `Prune.CoinFreeIndepPruned` is not proved here and is not used.

## Why two closed columns are needed

A dependence of the first round has a coefficient `g` on the singles. Reading the lane of
index `0` and the lane of index `1` gives two relations between the columns and the values, with
the coefficients `g_y` and `u_y g_y` on the values, where `u_y` is the direction of `y` on the
second lane bit. The `u_y` are distinct. If `g` has one nonzero entry, a value is in the span
of the columns. If it has two, the two relations are independent, and two columns can be eliminated.
The later rounds have no single, because no two singles have the same upper functional.

## Results

* `exists_pair_mem_span_of_relations`: two independent relations of a family modulo `W` put
  two of its vectors in the span of the others and `W`.
* `coinFree_of_pairs`: `CoinFree N ρ (Set.range pt)` for points with independent values and
  distinct directions on the second lane bit, when no value is in the span of the columns and no
  two columns are in the span of the other columns and of the values.
* `shatVal_bitsPoint`: `Shat β k` at the field element of the index `i` is the field element
  of `i / 2 ^ k` in the twisted basis.
* `coinFree_of_simple`: the statement for the novel basis, the columns at the positions `s` and
  the singles at a subset `keep` of the field elements `p₀`.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle LinearMap Module Polynomial Fold Peel Level Disclosures Novel NovelRows
  NovelCoins GoodProb

/-! ## Two relations -/

section Relations

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A combination with the coefficients `s • A + t • B` is the combination of the two
combinations. -/
theorem sum_add_smul [Fintype ι] (a : ι → V) (A B : ι → K) (s t : K) :
    ∑ i, (s • A + t • B) i • a i = s • ∑ i, A i • a i + t • ∑ i, B i • a i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul]

/-- If a combination of the family `a` lies in `W`, with a nonzero coefficient at `j` and a
zero coefficient at `i'`, then `a j` lies in the span of `W` and of the vectors other than
`a j` and `a i'`. -/
theorem mem_span_of_sum_mem [Fintype ι] [DecidableEq ι] (a : ι → V) (W : Submodule K V)
    (c : ι → K) (hc : ∑ i, c i • a i ∈ W) {j i' : ι} (hj : c j ≠ 0) (hi' : c i' = 0) :
    a j ∈ Submodule.span K (a '' {k | k ≠ j ∧ k ≠ i'}) ⊔ W := by
  have hsplit : c j • a j = ∑ i, c i • a i - ∑ i ∈ Finset.univ.erase j, c i • a i :=
    eq_sub_of_add_eq
      (Finset.add_sum_erase Finset.univ (fun i => c i • a i) (Finset.mem_univ j))
  have hmem : c j • a j ∈ Submodule.span K (a '' {k | k ≠ j ∧ k ≠ i'}) ⊔ W := by
    rw [hsplit]
    refine Submodule.sub_mem _ (Submodule.mem_sup_right hc) (Submodule.mem_sup_left ?_)
    refine Submodule.sum_mem _ fun i hi => ?_
    by_cases hii : i = i'
    · rw [hii, hi', zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, ⟨Finset.ne_of_mem_erase hi, hii⟩, rfl⟩)
  have h1 := Submodule.smul_mem _ (c j)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at h1

/-- **Two independent relations modulo `W` put two vectors in the span of the others and
`W`.** Let the combinations of the family `a` with the coefficients `A` and with the
coefficients `B` lie in `W`, and let `A` and `B` be linearly independent. Then there are
`i ≠ i'` with `a i` and `a i'` both in the span of `W` and of the vectors other than `a i` and
`a i'`. -/
theorem exists_pair_mem_span_of_relations [Fintype ι] [DecidableEq ι] (a : ι → V)
    (W : Submodule K V) (A B : ι → K) (hA : ∑ i, A i • a i ∈ W) (hB : ∑ i, B i • a i ∈ W)
    (hAB : ∀ s t : K, s • A + t • B = 0 → s = 0 ∧ t = 0) :
    ∃ i i', i ≠ i' ∧ a i ∈ Submodule.span K (a '' {k | k ≠ i ∧ k ≠ i'}) ⊔ W ∧
      a i' ∈ Submodule.span K (a '' {k | k ≠ i ∧ k ≠ i'}) ⊔ W := by
  have hcomb : ∀ s t : K, ∑ i, (s • A + t • B) i • a i ∈ W := fun s t => by
    rw [sum_add_smul]
    exact W.add_mem (W.smul_mem _ hA) (W.smul_mem _ hB)
  obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact one_ne_zero (hAB 1 0 (funext fun i => by simp [hall i])).1
  obtain ⟨i', hi'⟩ : ∃ i', ((-B i) • A + A i • B) i' ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hi (hAB _ _ (funext hall)).2
  have hDi : ((-B i) • A + A i • B) i = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hne : i ≠ i' := fun e => hi' (e ▸ hDi)
  have hset : {k : ι | k ≠ i' ∧ k ≠ i} = {k | k ≠ i ∧ k ≠ i'} :=
    Set.ext fun k => and_comm
  refine ⟨i, i', hne, ?_, ?_⟩
  · have hE := hcomb (((-B i) • A + A i • B) i' + A i' * B i) (-(A i' * A i))
    refine mem_span_of_sum_mem a W _ hE (j := i) (i' := i') ?_ ?_
    · have e : ((((-B i) • A + A i • B) i' + A i' * B i) • A + (-(A i' * A i)) • B) i =
          ((-B i) • A + A i • B) i' * A i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact mul_ne_zero hi' hi
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · have h1 := mem_span_of_sum_mem a W _ (hcomb (-B i) (A i)) hi' hDi
    rwa [hset] at h1

/-- **Two lanes of a dependence give a value in the span of the columns, or two columns in the span
of the others and of the values.** Let `c` be linearly independent and `v` injective. Let the
coefficients `α₀`, `g` and the coefficients `α₁`, `g v` each give a relation between the
families `a` and `c`, with `g ≠ 0`. Then some `c j` is in the span of `a`, or there are
`i ≠ i'` with `a i` and `a i'` both in the span of `c` and of the vectors of `a` other than
`a i` and `a i'`. -/
theorem exists_value_or_pair_of_lanes [Fintype ι] [DecidableEq ι] {J : Type*} [Fintype J]
    [DecidableEq J] (a : ι → V) (c : J → V) (hc : LinearIndependent K c) (v : J → K)
    (hv : Function.Injective v) (α₀ α₁ : ι → K) (g : J → K) {j₀ : J} (hj₀ : g j₀ ≠ 0)
    (h₀ : ∑ i, α₀ i • a i + ∑ j, g j • c j = 0)
    (h₁ : ∑ i, α₁ i • a i + ∑ j, (g j * v j) • c j = 0) :
    (∃ j, c j ∈ Submodule.span K (Set.range a)) ∨
      ∃ i i', i ≠ i' ∧
        a i ∈ Submodule.span K (a '' {k | k ≠ i ∧ k ≠ i'}) ⊔ Submodule.span K (Set.range c) ∧
        a i' ∈ Submodule.span K (a '' {k | k ≠ i ∧ k ≠ i'}) ⊔ Submodule.span K (Set.range c) := by
  by_cases hall : ∀ j, j ≠ j₀ → g j = 0
  · left
    refine ⟨j₀, ?_⟩
    have e : ∑ j, g j • c j = g j₀ • c j₀ :=
      Finset.sum_eq_single j₀ (fun j _ hj => by rw [hall j hj, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h)
    rw [e] at h₀
    have h1 : g j₀ • c j₀ ∈ Submodule.span K (Set.range a) := by
      rw [eq_neg_of_add_eq_zero_right h₀]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h3 := Submodule.smul_mem _ (g j₀)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hj₀, one_smul] at h3
  · right
    push Not at hall
    obtain ⟨j₁, hne, hj₁⟩ := hall
    let X : V := ∑ j, (g j * v j) • c j
    let Y : V := ∑ j, g j • c j
    let W : Submodule K V := Submodule.span K (Set.range c)
    have hX : X ∈ W := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hY : Y ∈ W := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hrel : ∀ t : K, ∑ i, (α₁ i - t * α₀ i) • a i = -X + t • Y := by
      intro t
      have e1 : ∑ i, α₁ i • a i = -X := eq_neg_of_add_eq_zero_left h₁
      have e0 : ∑ i, α₀ i • a i = -Y := eq_neg_of_add_eq_zero_left h₀
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [e1, e0, smul_neg, sub_neg_eq_add]
    let A : ι → K := fun i => α₁ i - v j₀ * α₀ i
    let A' : ι → K := fun i => α₁ i - v j₁ * α₀ i
    have hA : ∑ i, A i • a i = -X + v j₀ • Y := hrel _
    have hA' : ∑ i, A' i • a i = -X + v j₁ • Y := hrel _
    refine exists_pair_mem_span_of_relations a W A A'
      (by rw [hA]; exact W.add_mem (W.neg_mem hX) (W.smul_mem _ hY))
      (by rw [hA']; exact W.add_mem (W.neg_mem hX) (W.smul_mem _ hY)) ?_
    intro s t hst
    have h0 : s • (-X + v j₀ • Y) + t • (-X + v j₁ • Y) = 0 := by
      rw [← hA, ← hA', ← sum_add_smul, hst]
      simp
    have hsum : ∑ j, (g j * (s * (v j₀ - v j) + t * (v j₁ - v j))) • c j = 0 := by
      rw [← h0]
      simp only [X, Y, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      module
    have hco := Fintype.linearIndependent_iff.mp hc _ hsum
    have ht : t = 0 := by
      have h3 := hco j₀
      simp only [sub_self, mul_zero, zero_add] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hj₀
      · exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr fun e => hne (hv e))
    have hs : s = 0 := by
      have h3 := hco j₁
      simp only [sub_self, mul_zero, add_zero] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hj₁
      · exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr fun e => hne (hv e.symm))
    exact ⟨hs, ht⟩

end Relations

/-! ## The first round, for singles with distinct values -/

section RoundPairs

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The lane of index `1` has the weight of the direction of the first lane bit. -/
theorem laneWeight_single_zero {L : ℕ} (a : Fin (L + 1) → K) :
    laneWeight a (Pi.single 0 1) = a 0 := by
  rw [laneWeight, Finset.prod_eq_single 0 (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  simp

/-- `WeightsIndep` holds for the empty set of singles at every number of rounds: every weight
family is empty. -/
theorem weightsIndep_empty : ∀ L : ℕ, WeightsIndep (∅ : Set (Point K M L))
  | 0 => trivial
  | L + 1 => by
    rw [WeightsIndep]
    refine ⟨fun ψ => ?_, by rw [Set.image_empty]; exact weightsIndep_empty L⟩
    have : IsEmpty ↥(weightSet (∅ : Set (Point K M (L + 1))) ψ) :=
      ⟨fun u => by obtain ⟨_, _, hp, _⟩ := u; exact hp⟩
    exact linearIndependent_empty_type

/-- With no single, the part without a coin is the independence of the columns. -/
theorem coinFree_empty (N : Submodule K M) (ρ : ι → Dual K M)
    (hrow : LinearIndependent K fun i => (ρ i).domRestrict N) (L : ℕ) :
    CoinFree N ρ (∅ : Set (Point K M L)) := by
  refine coinFree_of_indep N ρ ∅ ?_ ∅ (by simp) (weightsIndep_empty L)
  have h1 := hrow.comp (Equiv.sumEmpty ι ↥(∅ : Set (Dual K M))) (Equiv.injective _)
  convert h1 using 1
  funext x
  rcases x with i | e
  · rfl
  · exact e.2.elim

/-- **The first round, for singles with independent values.** Let the columns `ρ` be linearly
independent on `N`, let the values of the points `pt` be linearly independent on `N`, and let
their directions on the second lane bit be distinct. If no value is in the span of the columns on
`N`, and no two columns are in the span of the other columns and of the values, then the opened
lanes and the upper functionals of the points are linearly independent on the tables with
entries in `N`. -/
theorem round_indep_of_pairs [Fintype ι] {J : Type*} [Fintype J] (N : Submodule K M)
    (ρ : ι → Dual K M) {L : ℕ} (pt : J → Point K M (L + 2))
    (hrow : LinearIndependent K fun i => (ρ i).domRestrict N)
    (hval : LinearIndependent K fun j => (pt j).2.domRestrict N)
    (hw : Function.Injective fun j => (pt j).1 1)
    (hno : ∀ j, (pt j).2.domRestrict N ∉
      Submodule.span K (Set.range fun i => (ρ i).domRestrict N))
    (hpair : ∀ i i', i ≠ i' →
      ¬ ((ρ i).domRestrict N ∈
          Submodule.span K ((fun k => (ρ k).domRestrict N) '' {k | k ≠ i ∧ k ≠ i'}) ⊔
            Submodule.span K (Set.range fun j => (pt j).2.domRestrict N) ∧
        (ρ i').domRestrict N ∈
          Submodule.span K ((fun k => (ρ k).domRestrict N) '' {k | k ≠ i ∧ k ≠ i'}) ⊔
            Submodule.span K (Set.range fun j => (pt j).2.domRestrict N))) :
    LinearIndependent K fun φ : ↥(fixedUppers ρ (Set.range pt)) =>
      (φ : Dual K (Tab (L + 1) M)).domRestrict (cube N (L + 1)) := by
  classical
  let a : ι → Dual K ↥N := fun i => (ρ i).domRestrict N
  let c : J → Dual K ↥N := fun j => (pt j).2.domRestrict N
  let u : J → (Fin (L + 1) → Fin 2) → K := fun j => laneWeight (Fin.tail (pt j).1)
  let g : (ι × (Fin (L + 1) → Fin 2)) ⊕ J → Dual K (Tab (L + 1) M) :=
    Sum.elim (fun x => openColumn (ρ x.1) x.2) fun j => evalPt (tailPt (pt j))
  have hu0 : ∀ j, u j (fun _ => 0) = 1 := fun j => by simp [u, laneWeight]
  have hu1 : ∀ j, u j (Pi.single 0 1) = (pt j).1 1 := fun j => by
    change laneWeight (Fin.tail (pt j).1) (Pi.single 0 1) = _
    rw [laneWeight_single_zero, Fin.tail, Fin.succ_zero_eq_one]
  have hg1 : ∀ (i : ι) (mu : Fin (L + 1) → Fin 2),
      laneParts N (L + 1) ((openColumn (ρ i) mu).domRestrict (cube N (L + 1))) =
        fun lam => (Pi.single mu (1 : K) : (Fin (L + 1) → Fin 2) → K) lam • a i := fun i mu => by
    rw [openColumn_eq_tensFn, laneParts_tensFn]
  have hg2 : ∀ j, laneParts N (L + 1)
      ((evalPt (tailPt (pt j))).domRestrict (cube N (L + 1))) = fun lam => u j lam • c j :=
    fun j => by
      rw [show evalPt (tailPt (pt j)) = tens (Fin.tail (pt j).1) (pt j).2 from rfl,
        tens_eq_tensFn, laneParts_tensFn]
  have h2 : LinearIndependent K fun x => (g x).domRestrict (cube N (L + 1)) := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have hlane : ∀ lam, ∑ i, r (.inl (i, lam)) • a i + ∑ j, (r (.inr j) * u j lam) • c j = 0 := by
      intro lam
      have h := congrArg (laneParts N (L + 1)) hr
      rw [map_sum, map_zero] at h
      have h' := congrFun h lam
      rw [Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type] at h'
      simp only [map_smul, Pi.smul_apply, g, Sum.elim_inl, Sum.elim_inr, hg1, hg2,
        Pi.zero_apply] at h'
      have e1 : ∀ i, ∑ mu, r (.inl (i, mu)) •
          ((Pi.single mu (1 : K) : (Fin (L + 1) → Fin 2) → K) lam • a i) =
          r (.inl (i, lam)) • a i := fun i => by
        rw [Finset.sum_eq_single lam (fun mu _ hmu => by
          rw [Pi.single_eq_of_ne (Ne.symm hmu), zero_smul, smul_zero])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
      rw [Finset.sum_congr rfl fun i _ => e1 i] at h'
      simpa only [smul_smul] using h'
    by_cases hg : ∀ j, r (.inr j) = 0
    · rintro (⟨i, lam⟩ | j)
      · have h := hlane lam
        simp only [hg, zero_mul, zero_smul, Finset.sum_const_zero, add_zero] at h
        exact Fintype.linearIndependent_iff.mp hrow (fun i => r (.inl (i, lam))) h i
      · exact hg j
    · exfalso
      push Not at hg
      obtain ⟨j₀, hj₀⟩ := hg
      have hR0 := hlane fun _ => 0
      simp only [hu0, mul_one] at hR0
      have hR1 := hlane (Pi.single 0 1)
      simp only [hu1] at hR1
      rcases exists_value_or_pair_of_lanes a c hval (fun j => (pt j).1 1) hw
          (fun i => r (.inl (i, fun _ => 0))) (fun i => r (.inl (i, Pi.single 0 1)))
          (fun j => r (.inr j)) hj₀ hR0 hR1 with ⟨j, hj⟩ | ⟨i, i', hii, h1, h2⟩
      · exact hno j hj
      · exact hpair i i' hii ⟨h1, h2⟩
  refine linearIndependent_subtype_of_subset_range
    (fun φ : Dual K (Tab (L + 1) M) => φ.domRestrict (cube N (L + 1))) g ?_ h2
  rintro φ (⟨⟨i, lam⟩, rfl⟩ | ⟨p, ⟨j, rfl⟩, rfl⟩)
  · exact ⟨.inl (i, lam), rfl⟩
  · exact ⟨.inr j, rfl⟩

/-- **The part of `Level.Good` without a coin, when no two columns are closed together.** Let the
columns `ρ` be linearly independent on `N`, let the values of the points `pt` be linearly
independent on `N`, and let their directions on the second lane bit be distinct. If no value
is in the span of the columns on `N`, and no two columns are in the span of the other columns and of
the values, then `CoinFree N ρ (Set.range pt)`. The points have at least two lane bits. -/
theorem coinFree_of_pairs [Finite ι] {J : Type*} [Finite J] (N : Submodule K M)
    (ρ : ι → Dual K M) {L : ℕ} (pt : J → Point K M (L + 2))
    (hrow : LinearIndependent K fun i => (ρ i).domRestrict N)
    (hval : LinearIndependent K fun j => (pt j).2.domRestrict N)
    (hw : Function.Injective fun j => (pt j).1 1)
    (hno : ∀ j, (pt j).2.domRestrict N ∉
      Submodule.span K (Set.range fun i => (ρ i).domRestrict N))
    (hpair : ∀ i i', i ≠ i' →
      ¬ ((ρ i).domRestrict N ∈
          Submodule.span K ((fun k => (ρ k).domRestrict N) '' {k | k ≠ i ∧ k ≠ i'}) ⊔
            Submodule.span K (Set.range fun j => (pt j).2.domRestrict N) ∧
        (ρ i').domRestrict N ∈
          Submodule.span K ((fun k => (ρ k).domRestrict N) '' {k | k ≠ i ∧ k ≠ i'}) ⊔
            Submodule.span K (Set.range fun j => (pt j).2.domRestrict N))) :
    CoinFree N ρ (Set.range pt) := by
  cases nonempty_fintype ι
  cases nonempty_fintype J
  rw [CoinFree]
  refine ⟨round_indep_of_pairs N ρ pt hrow hval hw hno hpair, ?_⟩
  have hcar : carryFixed (Set.range pt) = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro q ⟨p, ⟨⟨j, rfl⟩, p', ⟨j', rfl⟩, he, hdir⟩, -⟩
    have e : (pt j').2 = (pt j).2 :=
      Prune.snd_eq_of_evalPt_eq (p := tailPt (pt j')) (p' := tailPt (pt j)) he
    have hjj : j' = j := hval.injective (congrArg (fun ψ : Dual K M => ψ.domRestrict N) e)
    exact hdir (by rw [hjj])
  rw [hcar]
  exact coinFree_empty N ρ hrow _

end RoundPairs

/-! ## The novel basis -/

section Octets

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The value of `S β b` at a point determines the values of the later subspace
polynomials. -/
theorem sVal_congr {b : ℕ} {y y' : B} (h : sVal β b y = sVal β b y') :
    ∀ k, sVal β (b + k) y = sVal β (b + k) y'
  | 0 => h
  | k + 1 => by
    change sVal β (b + k + 1) y = sVal β (b + k + 1) y'
    rw [sVal_succ, sVal_succ, sVal_congr h k]

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- The value of `Shat β b` at a point determines the values of the later normalized subspace
polynomials. -/
theorem shatVal_congr (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {b b' : ℕ}
    (hb : b < n) (hbb : b ≤ b') {y y' : B} (h : shatVal β b y = shatVal β b y') :
    shatVal β b' y = shatVal β b' y' := by
  have hn : sVal β b (β b) ≠ 0 := by
    rw [sVal_eq]
    exact normalizer_ne_zero β hβ hb
  have h1 : sVal β b y = sVal β b y' := by
    have h2 := congrArg (fun z => z * sVal β b (β b)) h
    simpa only [shatVal, mul_assoc, inv_mul_cancel₀ hn, mul_one] using h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbb
  rw [shatVal, shatVal, sVal_congr β h1 k]

/-- **`Shat β k` at the field element of the index `i` is the field element of `i / 2 ^ k` in
the basis twisted `k` times.** The low `k` bits of the index are in the kernel. -/
theorem shatVal_bitsPoint (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {k : ℕ}
    (hk : k < n) (i : ℕ) :
    shatVal β k (bitsPoint β i) = bitsPoint (twistBasis β k) (i / 2 ^ k) := by
  classical
  let f : B →+ B :=
    { toFun := fun y => (Shat β k).eval y
      map_zero' := by rw [eval_Shat, eval_S_zero_point, zero_mul]
      map_add' := fun y z => by rw [eval_Shat, eval_Shat, eval_Shat, eval_S_add, add_mul] }
  have hlow : ∀ b, b < k → f (β b) = 0 := fun b hb =>
    (eval_Shat_eq_zero_iff β hβ hk).mpr (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)
  have hz : ∀ b, i ≤ b → i.testBit b = false := fun b hb =>
    Nat.testBit_lt_two_pow (hb.trans_lt b.lt_two_pow_self)
  have hL : shatVal β k (bitsPoint β i) =
      ∑ b ∈ Finset.range i, if i.testBit (k + b) then twistBasis β k b else 0 := by
    have h1 : shatVal β k (bitsPoint β i) =
        ∑ b ∈ Finset.range i, if i.testBit b then f (β b) else 0 := by
      rw [shatVal_eq]
      change f (bitsPoint β i) = _
      rw [bitsPoint, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · exact map_zero f
    have h2 : ∑ b ∈ Finset.range i, (if i.testBit b then f (β b) else 0) =
        ∑ b ∈ Finset.range (k + i), if i.testBit b then f (β b) else 0 :=
      Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left i k)) fun b _ hb => by
        rw [hz b (by simpa using hb)]
        rfl
    rw [h1, h2, Finset.sum_range_add, Finset.sum_eq_zero fun b hb => by
      rw [hlow b (Finset.mem_range.mp hb), ite_self], zero_add]
    rfl
  have hR : bitsPoint (twistBasis β k) (i / 2 ^ k) =
      ∑ b ∈ Finset.range i, if i.testBit (k + b) then twistBasis β k b else 0 := by
    rw [bitsPoint]
    refine Finset.sum_subset_zero_on_sdiff
      (Finset.range_subset_range.mpr (Nat.div_le_self i (2 ^ k))) (fun b hb => ?_)
      fun b _ => by rw [Nat.testBit_div_two_pow, Nat.add_comm]
    have hb' : i / 2 ^ k ≤ b := by simpa using (Finset.mem_sdiff.mp hb).2
    have hlt : i < 2 ^ (k + b) := by
      rw [pow_add]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mp
        (hb'.trans_lt b.lt_two_pow_self) |>.trans_eq (mul_comm _ _)
    rw [Nat.testBit_lt_two_pow hlt]
    rfl
  rw [hL, hR]

/-- The first element of a twisted basis is `1`. -/
theorem twistBasis_zero (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {k : ℕ}
    (hk : k < n) : twistBasis β k 0 = 1 := by
  change (Shat β k).eval (β (k + 0)) = 1
  rw [Nat.add_zero, eval_Shat]
  exact mul_inv_cancel₀ (normalizer_ne_zero β hβ hk)

end Octets

section Simple

variable {B : Type*} [Field B] (β : ℕ → B) {m : ℕ} (N : Submodule B (Fin m → B))

/-- The column of a position is not in the span of the columns of fewer than `d` other positions,
when `N` contains the vectors supported on the first `d` coordinates. -/
theorem columnAt_notMem_span [CharP B 2] [Module (ZMod 2) B] {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hd : d ≤ 2 ^ n)
    (hdm : d ≤ m) (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    {P : ℕ} (hP : P ≤ 2 ^ n) (Q : Finset (Fin P)) (hQ : Q.card < d) {j : Fin P}
    (hj : j ∉ Q) :
    columnAt β N j ∉ Submodule.span B ((fun i : Fin P => columnAt β N i) '' (Q : Set (Fin P))) := by
  intro h
  have h1 := card_closed_le β N hβ hd hdm hN 0 (Fin.elim0 : Fin 0 → B) hP Q (by omega) {j}
    (by simpa using hj) fun k hk => by
      rw [Finset.mem_singleton.mp hk]
      exact Submodule.mem_sup_left h
  simp at h1

/-- **The part of `Level.Good` without a coin, for opened positions of level 0 with distinct
values.** Let `β 0, …, β (n - 1)` be linearly independent over `ZMod 2`, let `N` contain the
vectors supported on the first `d ≤ 2 ^ (n - L)` coordinates, let there be `L ≥ 2` lane bits,
and let at most `d` positions be opened at each level. Let the field elements `p₀` have
distinct values `Shat β L`. Then `CoinFree N` holds for the columns at the positions `s` and the
singles at the elements `p₀ a` with `a ∈ keep`, when

* no value of a single of `keep` lies in the span of the columns at `s` on `N`, and
* no two positions of `s` are closed over the others. -/
theorem coinFree_of_simple [CharP B 2] [Module (ZMod 2) B] {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d L : ℕ} (hL2 : 2 ≤ L)
    (hL : L < n) (hd : d ≤ 2 ^ (n - L)) (hdm : d ≤ m)
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    {q₀ q₁ P : ℕ} (hP : P ≤ 2 ^ n) (hq₀ : q₀ ≤ d) (hq₁ : q₁ ≤ d) (p₀ : Fin q₀ → B)
    (s : PosSet P q₁) (keep : Set (Fin q₀))
    (hsimple : Function.Injective fun a => shatVal β L (p₀ a))
    (hno : ∀ a ∈ keep, (typeVal β L m (p₀ a)).domRestrict N ∉
      Submodule.span B ((fun i : Fin P => columnAt β N i) '' (s.1 : Set (Fin P))))
    (hpair : ∀ j ∈ s.1, ∀ j' ∈ s.1, j ≠ j' →
      ¬ (Closed β N L p₀ ((s.1.erase j).erase j') j ∧
        Closed β N L p₀ ((s.1.erase j).erase j') j')) :
    CoinFree N (fun a => typeVal β 0 m (posOf β s a))
      ((fun a => shiftPoint β 0 L m (p₀ a)) '' keep) := by
  classical
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  have hd' : d ≤ 2 ^ n := hd.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le n (L + 2)))
  have hvalpt : ∀ y, (shiftPoint β 0 (L + 2) m y).2 = typeVal β (L + 2) m y := fun y => by
    change typeVal β (0 + (L + 2)) m y = _
    rw [Nat.zero_add]
  have hrw : ∀ a, (typeVal β 0 m (posOf β s a)).domRestrict N =
      columnAt β N (s.1.orderEmbOfFin s.2 a) := fun a => by
    rw [typeVal_zero]
    rfl
  have himg : (fun a => shiftPoint β 0 (L + 2) m (p₀ a)) '' keep =
      Set.range fun a : ↥keep => shiftPoint β 0 (L + 2) m (p₀ a) := by
    ext p
    simp
  rw [himg]
  refine coinFree_of_pairs N _ (fun a : ↥keep => shiftPoint β 0 (L + 2) m (p₀ a)) ?_ ?_ ?_ ?_ ?_
  · have h1 := linearIndependent_evalFun_domRestrict β hβ hd' hdm N hN (posOf β s)
      (posOf_injective β hβ hP s) (by simpa using hq₁)
    simpa only [typeVal_zero] using h1
  · have hγ := linearIndependent_twistBasis β hβ hL (r := n - (L + 2)) (by omega)
    have h1 := linearIndependent_evalFun_domRestrict (twistBasis β (L + 2)) hγ hd hdm N hN
      (fun a : ↥keep => (Shat β (L + 2)).eval (p₀ a))
      (fun a a' h => Subtype.ext (hsimple (by
        change shatVal β (L + 2) (p₀ a) = shatVal β (L + 2) (p₀ a')
        rw [shatVal_eq, shatVal_eq]
        exact h)))
      ((Fintype.card_subtype_le _).trans (by simpa using hq₀))
    have e : (fun a : ↥keep => (shiftPoint β 0 (L + 2) m (p₀ a)).2.domRestrict N) =
        fun a : ↥keep =>
          (evalFun (twistBasis β (L + 2)) m ((Shat β (L + 2)).eval (p₀ a))).domRestrict N :=
      funext fun a => by rw [hvalpt, typeVal_eq_evalFun_twist β hβ hL]
    rw [e]
    exact h1
  · intro a a' h
    have h1 : shatVal β 1 (p₀ a) = shatVal β 1 (p₀ a') := by
      have h2 : shatVal β (0 + ((1 : Fin (L + 2)) : ℕ)) (p₀ a) =
          shatVal β (0 + ((1 : Fin (L + 2)) : ℕ)) (p₀ a') := h
      simpa only [Fin.val_one, Nat.zero_add] using h2
    exact Subtype.ext (hsimple (shatVal_congr β hβ (by omega) (by omega) h1))
  · intro a h
    refine hno a.1 a.2 ?_
    rw [← hvalpt]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨i, rfl⟩
    exact ⟨s.1.orderEmbOfFin s.2 i, Finset.orderEmbOfFin_mem _ _ _, (hrw i).symm⟩
  · rintro i i' hii ⟨h1, h2⟩
    have hmono : ∀ {x : Dual B ↥N},
        x ∈ Submodule.span B ((fun k => (typeVal β 0 m (posOf β s k)).domRestrict N) ''
            {k | k ≠ i ∧ k ≠ i'}) ⊔
          Submodule.span B (Set.range fun a : ↥keep =>
            (shiftPoint β 0 (L + 2) m (p₀ a)).2.domRestrict N) →
        x ∈ Submodule.span B ((fun k : Fin P => columnAt β N k) ''
            (((s.1.erase (s.1.orderEmbOfFin s.2 i)).erase (s.1.orderEmbOfFin s.2 i') :
              Finset (Fin P)) : Set (Fin P))) ⊔
          Submodule.span B ((fun ψ : Dual B (Fin m → B) => ψ.domRestrict N) ''
            valSet β m (L + 2) p₀) := fun hx => by
      have hs1 : (fun k => (typeVal β 0 m (posOf β s k)).domRestrict N) '' {k | k ≠ i ∧ k ≠ i'} ⊆
          (fun k : Fin P => columnAt β N k) ''
            (((s.1.erase (s.1.orderEmbOfFin s.2 i)).erase (s.1.orderEmbOfFin s.2 i') :
              Finset (Fin P)) : Set (Fin P)) := by
        rintro _ ⟨k, ⟨hk, hk'⟩, rfl⟩
        exact ⟨s.1.orderEmbOfFin s.2 k, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun e => hk' ((s.1.orderEmbOfFin s.2).injective e), Finset.mem_erase.mpr
            ⟨fun e => hk ((s.1.orderEmbOfFin s.2).injective e),
              Finset.orderEmbOfFin_mem _ _ _⟩⟩), (hrw k).symm⟩
      have hs2 : (Set.range fun a : ↥keep =>
            (shiftPoint β 0 (L + 2) m (p₀ a)).2.domRestrict N) ⊆
          (fun ψ : Dual B (Fin m → B) => ψ.domRestrict N) '' valSet β m (L + 2) p₀ := by
        rintro _ ⟨a, rfl⟩
        exact ⟨typeVal β (L + 2) m (p₀ a), ⟨a, rfl⟩,
          (congrArg (fun ψ : Dual B (Fin m → B) => ψ.domRestrict N) (hvalpt _)).symm⟩
      exact sup_le_sup (Submodule.span_mono (R := B) hs1) (Submodule.span_mono (R := B) hs2) hx
    refine hpair _ (Finset.orderEmbOfFin_mem _ _ i) _ (Finset.orderEmbOfFin_mem _ _ i')
      (fun e => hii ((s.1.orderEmbOfFin s.2).injective e)) ⟨?_, ?_⟩
    · have h3 := hmono h1
      rwa [hrw i] at h3
    · have h3 := hmono h2
      rwa [hrw i'] at h3

end Simple

end PQZcash.Hinoki.ZK.CoinFreeBound

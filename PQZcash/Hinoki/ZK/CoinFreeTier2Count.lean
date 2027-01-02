module

public import PQZcash.Hinoki.ZK.CoinFreeTier2

@[expose] public section

/-!
# Counting the positions at which two columns are closed together

`CoinFreeTier2.lean` shows that the part of `Level.Good` at level 1 without a coin holds for
opened positions of level 0 in distinct blocks, unless a value lies in the span of the opened
columns or two opened columns are closed together. This file counts the sets of opened positions
with one of these defects. It is deterministic counting and a bound under the uniform law of
the positions, for every basis that is linearly independent over `ZMod 2`. It is part of the
completeness of the retry policy and says nothing about hiding.

## Objects

* `PairClosed β N L p₀ s`: two positions of `s` are closed over the others.
* `ValuePair β N ψ s`: the functional `ψ` lies in the span of the columns at `s` and needs two of
  them.
* `Simple c s`: no two positions of `s` are in one block of `c` consecutive indices.

## Results

* `posLaw_exists_pair_le`: if every set `Q` of `q - 2` positions has at most `r` pairs with a
  given property, a uniform set of `q` positions holds such a pair over its other positions
  with probability at most `r · q (q - 1) / ((P + 1 - q) (P + 2 - q))`.
* `prodLaw_prob_inter_fst_le`: an event of an independent pair inside an event `A` of its
  first part has probability at most `Pr[A] · ε`, when it has probability at most `ε` over
  the second part for every first part in `A`.
* `exists_of_not_coinFree_simple`: for opened positions of level 0 with distinct values, if
  `CoinFree` fails, a value is equal to a column, or `PairClosed`, or `ValuePair` for a value.
* `pairClosed_prob_le`, `valuePair_prob_le`, `not_simple_prob_le`: the three counts.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle LinearMap Module Level Disclosures LayoutS Novel NovelCoins GoodProb

open scoped ENNReal

/-! ## Counting the sets with a pair -/

/-- **A uniform set of `q` positions holds a pair with a property over its other positions
with probability at most `r · q (q - 1) / ((P + 1 - q) (P + 2 - q))`**, when for every set `Q`
of `q - 2` positions at most `r` pairs `j < j'` outside `Q` have the property over `Q`. A set
with such a pair is a set `Q` of `q - 2` positions with one of its at most `r` pairs, and
there are `q (q - 1) / ((P + 1 - q) (P + 2 - q))` times as many sets of `q - 2` positions as
of `q`. -/
theorem posLaw_exists_pair_le {P q : ℕ} (h : q ≤ P) (hq : 2 ≤ q)
    (Cl : Finset (Fin P) → Fin P → Fin P → Prop) (r : ℕ)
    (hr : ∀ Q : Finset (Fin P), Q.card + 2 = q → ∀ T : Finset (Fin P × Fin P),
      (∀ x ∈ T, x.1 < x.2 ∧ x.1 ∉ Q ∧ x.2 ∉ Q ∧ Cl Q x.1 x.2) → T.card ≤ r) :
    (posLaw P q h).toOuterMeasure
        {s | ∃ j ∈ s.1, ∃ j' ∈ s.1, j < j' ∧ Cl ((s.1.erase j).erase j') j j'} ≤
      ((r * (q * (q - 1)) : ℕ) : ℝ≥0∞) / (((P + 1 - q) * (P + 2 - q) : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hne := posSet_nonempty h
  rw [posLaw, uniform_apply_set, Set.ncard_eq_toFinset_card']
  have hset : ({s : PosSet P (k + 2) | ∃ j ∈ s.1, ∃ j' ∈ s.1, j < j' ∧
      Cl ((s.1.erase j).erase j') j j'}).toFinset =
      Finset.univ.filter fun s : PosSet P (k + 2) => ∃ j ∈ s.1, ∃ j' ∈ s.1, j < j' ∧
        Cl ((s.1.erase j).erase j') j j' := by
    ext s
    simp
  rw [hset]
  have hSig : (Finset.univ.sigma fun Q : PosSet P k =>
      Finset.univ.filter fun x : Fin P × Fin P =>
        x.1 < x.2 ∧ x.1 ∉ Q.1 ∧ x.2 ∉ Q.1 ∧ Cl Q.1 x.1 x.2).card ≤
      Fintype.card (PosSet P k) * r := by
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ r fun Q _ => ?_).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
    exact hr Q.1 (by rw [Q.2]) _ fun x hx => (Finset.mem_filter.mp hx).2
  have hBad : (Finset.univ.filter fun s : PosSet P (k + 2) => ∃ j ∈ s.1, ∃ j' ∈ s.1, j < j' ∧
      Cl ((s.1.erase j).erase j') j j').card ≤ Fintype.card (PosSet P k) * r := by
    refine le_trans ?_ hSig
    rw [← Finset.card_image_of_injective _
      (Subtype.val_injective (p := fun s : Finset (Fin P) => s.card = k + 2))]
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (f := fun x : (_ : PosSet P k) × (Fin P × Fin P) =>
        insert x.2.1 (insert x.2.2 x.1.1)))
    intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, j', hj', hlt, hcl⟩ := (Finset.mem_filter.mp hs).2
    have hj'e : j' ∈ s.1.erase j := Finset.mem_erase.mpr ⟨hlt.ne', hj'⟩
    refine Finset.mem_image.mpr ⟨⟨⟨(s.1.erase j).erase j', by
      rw [Finset.card_erase_of_mem hj'e, Finset.card_erase_of_mem hj, s.2]
      rfl⟩, (j, j')⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt,
          fun hm => Finset.notMem_erase j s.1 (Finset.mem_of_mem_erase hm),
          Finset.notMem_erase _ _, hcl⟩⟩
    · change insert j (insert j' ((s.1.erase j).erase j')) = s.1
      rw [Finset.insert_erase hj'e, Finset.insert_erase hj]
  have hck : Fintype.card (PosSet P k) = P.choose k := by
    simp
  have hck2 : Fintype.card (PosSet P (k + 2)) = P.choose (k + 2) := by
    simp
  have hmain : (Finset.univ.filter fun s : PosSet P (k + 2) => ∃ j ∈ s.1, ∃ j' ∈ s.1, j < j' ∧
      Cl ((s.1.erase j).erase j') j j').card * ((P - (k + 1)) * (P - k)) ≤
      Fintype.card (PosSet P (k + 2)) * (r * ((k + 2) * (k + 1))) := by
    rw [hck2]
    rw [hck] at hBad
    have c1 := Nat.choose_succ_right_eq P k
    have c2 := Nat.choose_succ_right_eq P (k + 1)
    calc _ ≤ P.choose k * r * ((P - (k + 1)) * (P - k)) := Nat.mul_le_mul_right _ hBad
      _ = r * (P.choose k * (P - k)) * (P - (k + 1)) := by ring
      _ = r * (P.choose (k + 1) * (k + 1)) * (P - (k + 1)) := by rw [c1]
      _ = r * (k + 1) * (P.choose (k + 1) * (P - (k + 1))) := by ring
      _ = r * (k + 1) * (P.choose (k + 1 + 1) * (k + 1 + 1)) := by rw [c2]
      _ = P.choose (k + 2) * (r * ((k + 2) * (k + 1))) := by ring
  have hc0 : (Fintype.card (PosSet P (k + 2)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card (PosSet P (k + 2)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hP0 : (((P - (k + 1)) * (P - k) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hPt : (((P - (k + 1)) * (P - k) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have e1 : P + 1 - (k + 2) = P - (k + 1) := by omega
  have e2 : P + 2 - (k + 2) = P - k := by omega
  have e3 : k + 2 - 1 = k + 1 := rfl
  rw [e1, e2, e3, ENNReal.div_le_iff hc0 hct, mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPt)]
  exact_mod_cast hmain

/-- Ordered pairs inside a set `t` are at most `t.card.choose 2`. -/
theorem card_pairs_le {α : Type*} [LinearOrder α] (t : Finset α) (T : Finset (α × α))
    (hT : ∀ x ∈ T, x.1 < x.2 ∧ x.1 ∈ t ∧ x.2 ∈ t) : T.card ≤ t.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard 2 t]
  refine Finset.card_le_card_of_injOn (fun x => {x.1, x.2}) (fun x hx => ?_) fun x hx y hy hxy => ?_
  · obtain ⟨hlt, h1, h2⟩ := hT x hx
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hlt.ne⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h1
    · rw [Finset.mem_singleton.mp hz]
      exact h2
  · have hx' := (hT x hx).1
    have hy' := (hT y hy).1
    have hxy' : ({x.1, x.2} : Finset α) = {y.1, y.2} := hxy
    have h1 : x.1 ∈ ({y.1, y.2} : Finset α) := by
      rw [← hxy']
      simp
    have h2 : x.2 ∈ ({y.1, y.2} : Finset α) := by
      rw [← hxy']
      simp
    have h3 : y.1 ∈ ({x.1, x.2} : Finset α) := by
      rw [hxy']
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    refine Prod.ext ?_ ?_
    · rcases h1 with h1 | h1
      · exact h1
      · rcases h3 with h3 | h3
        · exact h3.symm
        · rcases h2 with h2 | h2
          · exact absurd (h1 ▸ h2 ▸ hx') (lt_asymm hy')
          · exact absurd (h1.trans h2.symm) hx'.ne
    · rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exact absurd (h1.trans h2.symm) hx'.ne
        · exact absurd (h1 ▸ h2 ▸ hx') (lt_asymm hy')
      · exact h2

/-! ## An event inside an event of the first part -/

/-- **An event of an independent pair inside an event `A` of its first part has probability at
most `Pr[A] · ε`**, when for every `a ∈ A` it has probability at most `ε` over the second
part. -/
theorem prodLaw_prob_inter_fst_le {α β : Type*} (μ : PMF α) (ν : PMF β) (A : Set α)
    (E : Set (α × β)) {ε : ℝ≥0∞} (h : ∀ a ∈ A, ν.toOuterMeasure {b | (a, b) ∈ E} ≤ ε) :
    (prodLaw μ ν).toOuterMeasure {x | x.1 ∈ A ∧ x ∈ E} ≤ μ.toOuterMeasure A * ε := by
  classical
  rw [prodLaw, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply μ,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha]
    exact mul_le_mul_right ((prob_mono ν fun b hb => hb.2).trans (h a ha)) _
  · rw [Set.indicator_of_notMem ha, zero_mul]
    have : (Prod.mk a ⁻¹' {x : α × β | x.1 ∈ A ∧ x ∈ E}) = ∅ := by
      ext b
      simp [ha]
    rw [this]
    simp

/-! ## Two facts of linear algebra -/

section Span

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **A vector in the span of a finite family is zero, a multiple of one vector, or needs
two.** Let no `a j` with `j ∈ s` lie in the span of the others. A vector `ψ` in the span of
the `a j`, `j ∈ s`, is zero, or a multiple of one `a j`, or there are `j ≠ j'` in `s` such
that `ψ` is neither in the span without `a j` nor in the span without `a j'`. -/
theorem span_image_cases [DecidableEq ι] (a : ι → V) (s : Finset ι) (ψ : V)
    (h : ψ ∈ Submodule.span K (a '' (s : Set ι)))
    (hind : ∀ j ∈ s, a j ∉ Submodule.span K (a '' ((s.erase j : Finset ι) : Set ι))) :
    ψ = 0 ∨ (∃ j ∈ s, ∃ t : K, ψ = t • a j) ∨
      ∃ j ∈ s, ∃ j' ∈ s, j ≠ j' ∧
        ψ ∉ Submodule.span K (a '' ((s.erase j : Finset ι) : Set ι)) ∧
        ψ ∉ Submodule.span K (a '' ((s.erase j' : Finset ι) : Set ι)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp h
  have hneed : ∀ k ∈ s, c k ≠ 0 →
      ∑ i ∈ s, c i • a i ∉ Submodule.span K (a '' ((s.erase k : Finset ι) : Set ι)) := by
    intro k hk hck hmem
    refine hind k hk ?_
    have hsplit : c k • a k = ∑ i ∈ s, c i • a i - ∑ i ∈ s.erase k, c i • a i :=
      eq_sub_of_add_eq (Finset.add_sum_erase s (fun i => c i • a i) hk)
    have h1 : c k • a k ∈ Submodule.span K (a '' ((s.erase k : Finset ι) : Set ι)) := by
      rw [hsplit]
      exact Submodule.sub_mem _ hmem (Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩))
    have h2 := Submodule.smul_mem _ (c k)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hck, one_smul] at h2
  by_cases h2 : ∃ j ∈ s, ∃ j' ∈ s, j ≠ j' ∧ c j ≠ 0 ∧ c j' ≠ 0
  · obtain ⟨j, hj, j', hj', hne, hcj, hcj'⟩ := h2
    exact Or.inr (Or.inr ⟨j, hj, j', hj', hne, hneed j hj hcj, hneed j' hj' hcj'⟩)
  · push Not at h2
    by_cases h1 : ∃ j ∈ s, c j ≠ 0
    · obtain ⟨j, hj, hcj⟩ := h1
      refine Or.inr (Or.inl ⟨j, hj, c j, ?_⟩)
      exact Finset.sum_eq_single_of_mem j hj fun i hi hne => by
        rw [h2 j hj i hi hne.symm hcj, zero_smul]
    · push Not at h1
      exact Or.inl (Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_smul])

/-- If `ψ` is in the span of `v` and `A` and not in the span of `A`, and `ψ ∈ W`, then `v` is
in the span of `W` and `A`. -/
theorem mem_sup_of_mem_span_insert (v : V) (A : Set V) (W : Submodule K V) (ψ : V)
    (h1 : ψ ∈ Submodule.span K (insert v A)) (h2 : ψ ∉ Submodule.span K A) (h3 : ψ ∈ W) :
    v ∈ W ⊔ Submodule.span K A := by
  obtain ⟨t, w, hw, rfl⟩ := Submodule.mem_span_insert.mp h1
  have ht : t ≠ 0 := fun h0 => h2 (by rw [h0, zero_smul, zero_add]; exact hw)
  have h4 : t • v ∈ W ⊔ Submodule.span K A := by
    have e : t • v = (t • v + w) - w := by rw [add_sub_cancel_right]
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left h3) (Submodule.mem_sup_right hw)
  have h5 := Submodule.smul_mem _ t⁻¹ h4
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at h5

end Span

/-! ## The defects of a set of opened positions -/

section Events

variable {B : Type*} [Field B] (β : ℕ → B) {m : ℕ} (N : Submodule B (Fin m → B))

/-- Two positions of `s` are closed over the other positions of `s`. -/
def PairClosed (L : ℕ) {q₀ : ℕ} (p₀ : Fin q₀ → B) {P : ℕ} (s : Finset (Fin P)) : Prop :=
  ∃ j ∈ s, ∃ j' ∈ s, j < j' ∧ (Closed β N L p₀ ((s.erase j).erase j') j ∧
    Closed β N L p₀ ((s.erase j).erase j') j')

/-- The functional `ψ` lies in the span of the columns at `s` and needs two of them: it is not in
the span of the columns at `s` without `j`, nor without `j'`. -/
def ValuePair (ψ : Dual B ↥N) {P : ℕ} (s : Finset (Fin P)) : Prop :=
  ∃ j ∈ s, ∃ j' ∈ s, j < j' ∧
    (ψ ∈ Submodule.span B ((fun i : Fin P => columnAt β N i) '' (s : Set (Fin P))) ∧
      ψ ∉ Submodule.span B ((fun i : Fin P => columnAt β N i) ''
        ((s.erase j : Finset (Fin P)) : Set (Fin P))) ∧
      ψ ∉ Submodule.span B ((fun i : Fin P => columnAt β N i) ''
        ((s.erase j' : Finset (Fin P)) : Set (Fin P))))

/-- No two positions of `s` are in one block of `c` consecutive indices. -/
def Simple (c : ℕ) {P q : ℕ} (s : PosSet P q) : Prop :=
  ∀ i ∈ s.1, ∀ i' ∈ s.1, (i : ℕ) / c = (i' : ℕ) / c → i = i'

/-- A value functional and a column are `1` on the first unit vector. -/
theorem typeVal_domRestrict_single_zero (hm : 0 < m)
    (hN : (Pi.single ⟨0, hm⟩ 1 : Fin m → B) ∈ N) (k : ℕ) (y : B) :
    (typeVal β k m y).domRestrict N ⟨Pi.single ⟨0, hm⟩ 1, hN⟩ = 1 := by
  rw [LinearMap.domRestrict_apply, typeVal_single]
  simp [xVal]

/-- The column of level 1 at position `j` is the value functional of type `0` at `bitsPoint β j`,
restricted to `N`. Lets `typeVal_domRestrict_single_zero` evaluate columns, here and in
`PruneStruct.lean`. -/
theorem columnAt_eq_typeVal (j : ℕ) :
    columnAt β N j = (typeVal β 0 m (bitsPoint β j)).domRestrict N := by
  rw [typeVal_zero]
  rfl

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- Positions in distinct blocks of `2 ^ L` indices have distinct values of `Shat β L`. -/
theorem injective_shatVal_of_simple (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {L : ℕ} (hL : L < n) {P q : ℕ} (hP : P ≤ 2 ^ n) (s : PosSet P q)
    (hs : Simple (2 ^ L) s) : Function.Injective fun a => shatVal β L (posOf β s a) := by
  intro a a' h
  have hγ := linearIndependent_twistBasis β hβ hL (r := n - L) (by omega)
  have hlt : ∀ i : Fin P, (i : ℕ) / 2 ^ L < 2 ^ (n - L) := fun i =>
    Nat.div_lt_of_lt_mul (by
      rw [← pow_add, Nat.add_sub_cancel' hL.le]
      exact i.isLt.trans_le hP)
  have h1 : bitsPoint (twistBasis β L) ((s.1.orderEmbOfFin s.2 a : ℕ) / 2 ^ L) =
      bitsPoint (twistBasis β L) ((s.1.orderEmbOfFin s.2 a' : ℕ) / 2 ^ L) := by
    rw [← shatVal_bitsPoint β hβ hL, ← shatVal_bitsPoint β hβ hL]
    exact h
  have h2 := bitsPoint_inj (twistBasis β L) hγ (hlt _) (hlt _) h1
  exact (s.1.orderEmbOfFin s.2).injective
    (hs _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _) h2)

/-- **If the part without a coin fails for opened positions of level 0 with distinct values, a value
is a column, or two columns are closed together, or a value needs two columns.** The conditions are
those of `coinFree_of_simple`, with at least two final words and `0 < d`. The singles are those at
the elements `p₀ a` with `a ∈ keep`. -/
theorem exists_of_not_coinFree_simple (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {d L : ℕ} (hL2 : 2 ≤ L) (hL : L < n) (hd : d ≤ 2 ^ (n - L)) (hdm : d ≤ m) (hm : 1 < m)
    (hd0 : 0 < d)
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    {q₀ q₁ P : ℕ} (hP : P ≤ 2 ^ n) (hq₀ : q₀ ≤ d) (hq₁ : q₁ ≤ d) (p₀ : Fin q₀ → B)
    (s : PosSet P q₁) (keep : Set (Fin q₀))
    (hsimple : Function.Injective fun a => shatVal β L (p₀ a))
    (hbad : ¬ CoinFree N (fun a => typeVal β 0 m (posOf β s a))
      ((fun a => shiftPoint β 0 L m (p₀ a)) '' keep)) :
    (∃ a ∈ keep, ∃ j ∈ s.1, (typeVal β L m (p₀ a)).domRestrict N = columnAt β N j) ∨
      PairClosed β N L p₀ s.1 ∨
      ∃ a ∈ keep, ValuePair β N ((typeVal β L m (p₀ a)).domRestrict N) s.1 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hno1, hno2, hno3⟩ := hno
  have hd' : d ≤ 2 ^ n := hd.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le n L))
  have hm0 : 0 < m := by omega
  have he0 : (Pi.single ⟨0, hm0⟩ 1 : Fin m → B) ∈ N := hN _ fun i hi =>
    Pi.single_eq_of_ne (fun e => by
      rw [e] at hi
      exact absurd hi (Nat.not_le.mpr hd0)) _
  refine hbad (coinFree_of_simple β N hβ hL2 hL hd hdm hN hP hq₀ hq₁ p₀ s keep hsimple ?_ ?_)
  · intro a ha hmem
    have hind : ∀ j ∈ s.1, columnAt β N j ∉ Submodule.span B
        ((fun i : Fin P => columnAt β N i) '' ((s.1.erase j : Finset (Fin P)) : Set (Fin P))) :=
      fun j hj => columnAt_notMem_span β N hβ hd' hdm hN hP (s.1.erase j)
        (by rw [Finset.card_erase_of_mem hj, s.2]; omega) (Finset.notMem_erase j s.1)
    have hone := typeVal_domRestrict_single_zero β N hm0 he0 L (p₀ a)
    rcases span_image_cases (fun i : Fin P => columnAt β N i) s.1 _ hmem hind with
      h0 | ⟨j, hj, t, ht⟩ | ⟨j, hj, j', hj', hne, h1, h2⟩
    · rw [h0] at hone
      exact zero_ne_one hone
    · refine hno1 a ha j hj ?_
      have h3 := hone
      rw [ht, LinearMap.smul_apply, columnAt_eq_typeVal,
        typeVal_domRestrict_single_zero β N hm0 he0, smul_eq_mul, mul_one] at h3
      rw [ht, h3, one_smul]
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hno3 a ha ⟨j, hj, j', hj', hlt, hmem, h1, h2⟩
      · exact hno3 a ha ⟨j', hj', j, hj, hlt, hmem, h2, h1⟩
  · rintro j hj j' hj' hne ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hno2 ⟨j, hj, j', hj', hlt, h1, h2⟩
    · rw [Finset.erase_right_comm] at h1 h2
      exact hno2 ⟨j', hj', j, hj, hlt, h2, h1⟩

/-! ## The three counts -/

/-- **Two positions of a uniform set of `q₁` positions are closed over the others with
probability at most `C(q₀, 2) · q₁ (q₁ - 1) / ((P + 1 - q₁) (P + 2 - q₁))`**: at most `q₀`
positions are closed over a set of `q₁ - 2` positions. -/
theorem pairClosed_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ}
    (hd : d ≤ 2 ^ n) (hdm : d ≤ m)
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N) (L : ℕ) {q₀ q₁ : ℕ}
    (p₀ : Fin q₀ → B) {P : ℕ} (hP : P ≤ 2 ^ n) (h : q₁ ≤ P) (hq : 2 ≤ q₁)
    (hqd : q₀ + q₁ ≤ d) :
    (posLaw P q₁ h).toOuterMeasure {s | PairClosed β N L p₀ s.1} ≤
      ((q₀.choose 2 * (q₁ * (q₁ - 1)) : ℕ) : ℝ≥0∞) /
        (((P + 1 - q₁) * (P + 2 - q₁) : ℕ) : ℝ≥0∞) := by
  classical
  refine posLaw_exists_pair_le h hq
    (fun Q j j' => Closed β N L p₀ Q j ∧ Closed β N L p₀ Q j') _ fun Q hQ T hT => ?_
  let t : Finset (Fin P) := Finset.univ.filter fun j => j ∉ Q ∧ Closed β N L p₀ Q j
  have ht : t.card ≤ q₀ := card_closed_le β N hβ hd hdm hN L p₀ hP Q (by omega) t
    (Finset.disjoint_left.mpr fun j hj => (Finset.mem_filter.mp hj).2.1)
    fun j hj => (Finset.mem_filter.mp hj).2.2
  refine (card_pairs_le t T fun x hx => ?_).trans (Nat.choose_le_choose 2 ht)
  obtain ⟨hlt, h1, h2, hc1, hc2⟩ := hT x hx
  exact ⟨hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hc1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hc2⟩⟩

/-- **A functional needs two columns of a uniform set of `q₁` positions with probability at most
`q₁ (q₁ - 1) / ((P + 1 - q₁) (P + 2 - q₁))`**: over a set of `q₁ - 2` positions at most one
pair completes it, because the columns of `q₁ + 2` positions are linearly independent. -/
theorem valuePair_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ}
    (hd : d ≤ 2 ^ n) (hdm : d ≤ m)
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N) (ψ : Dual B ↥N)
    {q₁ P : ℕ} (hP : P ≤ 2 ^ n) (h : q₁ ≤ P) (hq : 2 ≤ q₁) (hqd : q₁ + 2 ≤ d) :
    (posLaw P q₁ h).toOuterMeasure {s | ValuePair β N ψ s.1} ≤
      ((1 * (q₁ * (q₁ - 1)) : ℕ) : ℝ≥0∞) / (((P + 1 - q₁) * (P + 2 - q₁) : ℕ) : ℝ≥0∞) := by
  classical
  let row : Fin P → Dual B ↥N := fun i => columnAt β N i
  let Cl : Finset (Fin P) → Fin P → Fin P → Prop := fun Q j j' =>
    ψ ∈ Submodule.span B (row '' ((insert j (insert j' Q) : Finset (Fin P)) : Set (Fin P))) ∧
      ψ ∉ Submodule.span B (row '' ((insert j' Q : Finset (Fin P)) : Set (Fin P))) ∧
      ψ ∉ Submodule.span B (row '' ((insert j Q : Finset (Fin P)) : Set (Fin P)))
  have hsub : {s : PosSet P q₁ | ValuePair β N ψ s.1} ⊆
      {s | ∃ j ∈ s.1, ∃ j' ∈ s.1, j < j' ∧ Cl ((s.1.erase j).erase j') j j'} := by
    rintro s ⟨j, hj, j', hj', hlt, h1, h2, h3⟩
    have hj'e : j' ∈ s.1.erase j := Finset.mem_erase.mpr ⟨hlt.ne', hj'⟩
    have hje : j ∈ s.1.erase j' := Finset.mem_erase.mpr ⟨hlt.ne, hj⟩
    refine ⟨j, hj, j', hj', hlt, ?_, ?_, ?_⟩
    · rw [Finset.insert_erase hj'e, Finset.insert_erase hj]
      exact h1
    · rw [Finset.insert_erase hj'e]
      exact h2
    · rw [Finset.erase_right_comm, Finset.insert_erase hje]
      exact h3
  refine (prob_mono _ hsub).trans (posLaw_exists_pair_le h hq Cl 1 fun Q hQ T hT => ?_)
  -- Over `Q` at most one pair completes `ψ`.
  have hkey : ∀ x ∈ T, ∀ y ∈ T, (x.1 = y.1 ∨ x.1 = y.2) ∧ (x.2 = y.1 ∨ x.2 = y.2) := by
    intro x hx y hy
    obtain ⟨hxlt, hx1, hx2, hxs, hxn2, hxn1⟩ := hT x hx
    obtain ⟨hylt, hy1, hy2, hys, -, -⟩ := hT y hy
    have hcard : ∀ z : Fin P, (insert y.1 (insert y.2 (insert z Q))).card < d :=
      fun z => lt_of_le_of_lt ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _)))))
        (by omega)
    have hexch : ∀ v z : Fin P, v ∉ insert y.1 (insert y.2 (insert z Q)) →
        ψ ∈ Submodule.span B (row '' ((insert v (insert z Q) : Finset (Fin P)) :
          Set (Fin P))) →
        ψ ∉ Submodule.span B (row '' ((insert z Q : Finset (Fin P)) : Set (Fin P))) →
        False := by
      intro v z hv hmem hnot
      have h1 : row v ∈ Submodule.span B
            (row '' ((insert y.1 (insert y.2 Q) : Finset (Fin P)) : Set (Fin P))) ⊔
          Submodule.span B (row '' ((insert z Q : Finset (Fin P)) : Set (Fin P))) := by
        refine mem_sup_of_mem_span_insert (row v) _ _ ψ ?_ hnot hys
        rw [Finset.coe_insert, Set.image_insert_eq] at hmem
        exact hmem
      have hle : Submodule.span B
            (row '' ((insert y.1 (insert y.2 Q) : Finset (Fin P)) : Set (Fin P))) ⊔
          Submodule.span B (row '' ((insert z Q : Finset (Fin P)) : Set (Fin P))) ≤
          Submodule.span B (row '' ((insert y.1 (insert y.2 (insert z Q)) : Finset (Fin P)) :
            Set (Fin P))) := by
        refine sup_le (Submodule.span_mono (Set.image_mono ?_))
          (Submodule.span_mono (Set.image_mono ?_))
        · intro w hw
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw ⊢
          tauto
        · intro w hw
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw ⊢
          tauto
      exact columnAt_notMem_span β N hβ hd hdm hN hP _ (hcard z) hv (hle h1)
    constructor
    · by_contra hne
      push Not at hne
      refine hexch x.1 x.2 ?_ hxs hxn2
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne.1, hne.2, hxlt.ne, hx1⟩
    · by_contra hne
      push Not at hne
      refine hexch x.2 x.1 ?_ (by rw [Finset.insert_comm]; exact hxs) hxn1
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne.1, hne.2, hxlt.ne', hx2⟩
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hxlt := (hT x hx).1
  have hylt := (hT y hy).1
  obtain ⟨h1, h2⟩ := hkey x hx y hy
  refine Prod.ext ?_ ?_
  · rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact absurd (h1 ▸ h2 ▸ hxlt) (lt_asymm hylt)
      · exact absurd (h1.trans h2.symm) hxlt.ne
  · rcases h2 with h2 | h2
    · rcases h1 with h1 | h1
      · exact absurd (h1.trans h2.symm) hxlt.ne
      · exact absurd (h1 ▸ h2 ▸ hxlt) (lt_asymm hylt)
    · exact h2

omit [CharP B 2] [Module (ZMod 2) B] in
/-- **Two positions of a uniform set of `q` positions are in one block of `c` indices with
probability at most `nb · w · q (q - 1) / ((P + 1 - q) (P + 2 - q))`**, for `nb` blocks and
`w` pairs in a block. -/
theorem not_simple_prob_le {c nb w : ℕ} (hc : 0 < c) {P q : ℕ} (hP : P ≤ c * nb)
    (hw : ((Finset.range c ×ˢ Finset.range c).filter fun y => y.1 < y.2).card ≤ w)
    (h : q ≤ P) (hq : 2 ≤ q) :
    (posLaw P q h).toOuterMeasure {s | ¬ Simple c s} ≤
      ((nb * w * (q * (q - 1)) : ℕ) : ℝ≥0∞) / (((P + 1 - q) * (P + 2 - q) : ℕ) : ℝ≥0∞) := by
  classical
  have hsub : {s : PosSet P q | ¬ Simple c s} ⊆
      {s | ∃ j ∈ s.1, ∃ j' ∈ s.1, j < j' ∧
        (fun (_ : Finset (Fin P)) (i i' : Fin P) => (i : ℕ) / c = (i' : ℕ) / c)
          ((s.1.erase j).erase j') j j'} := by
    intro s hs
    have hs' : ∃ i ∈ s.1, ∃ i' ∈ s.1, (i : ℕ) / c = (i' : ℕ) / c ∧ i ≠ i' := by
      by_contra hno
      push Not at hno
      exact hs hno
    obtain ⟨i, hi, i', hi', he, hne⟩ := hs'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, hi, i', hi', hlt, he⟩
    · exact ⟨i', hi', i, hi, hlt, he.symm⟩
  refine (prob_mono _ hsub).trans (posLaw_exists_pair_le h hq
    (fun (_ : Finset (Fin P)) (i i' : Fin P) => (i : ℕ) / c = (i' : ℕ) / c) (nb * w)
    fun Q _ T hT => ?_)
  have hcard : T.card ≤ (Finset.range nb ×ˢ
      ((Finset.range c ×ˢ Finset.range c).filter fun y => y.1 < y.2)).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => ((x.1 : ℕ) / c, ((x.1 : ℕ) % c, (x.2 : ℕ) % c))) (fun x hx => ?_)
      fun x hx y hy hxy => ?_
    · obtain ⟨hlt, -, -, he⟩ := hT x hx
      have h1 := Nat.div_add_mod (x.1 : ℕ) c
      have h2 := Nat.div_add_mod (x.2 : ℕ) c
      have hlt' : (x.1 : ℕ) < (x.2 : ℕ) := hlt
      rw [← he] at h2
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.div_lt_of_lt_mul (x.1.isLt.trans_le hP)), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hc),
            Finset.mem_range.mpr (Nat.mod_lt _ hc)⟩, ?_⟩⟩
      change (x.1 : ℕ) % c < (x.2 : ℕ) % c
      omega
    · obtain ⟨-, -, -, hex⟩ := hT x hx
      obtain ⟨-, -, -, hey⟩ := hT y hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨hd, hm1, hm2⟩ := hxy
      have h1 := Nat.div_add_mod (x.1 : ℕ) c
      have h2 := Nat.div_add_mod (x.2 : ℕ) c
      have h3 := Nat.div_add_mod (y.1 : ℕ) c
      have h4 := Nat.div_add_mod (y.2 : ℕ) c
      rw [← hex] at h2
      rw [← hey, ← hd] at h4
      rw [← hd] at h3
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_left nb hw)

end Events

end PQZcash.Hinoki.ZK.CoinFreeBound

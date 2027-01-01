module

public import PQZcash.Coding.Pretenders

@[expose] public section

/-!
# Counting lines with two nearby endpoints separately

If a line has more than n/2 pretenders, both endpoints belong to the
lists at agreement t - 1. Count such pairs of messages directly. To have
at least n - t + 2 consistent challenges we need a pretender off that
line, whose difference from the line must vanish on the sample.

For all remaining samples, the triple count can use n/2 in place of
n - t + 1. Both arguments allow the evaluations to depend on the sample.
-/

namespace PQZcash.Coding

open Finset

variable {F ι A M B Z : Type*} [Field F] [Fintype ι] [AddCommGroup A] [Module F A]
  [AddCommGroup M] [Module F M] [AddCommGroup B] [Module F B]

/-- Above the line bound, some consistent pretender differs from the
prescribed line of messages, even if its evaluation lies on that line. -/
private theorem exists_off_line {enc : M →ₗ[F] ι → A} {V : Submodule F M} {u₁ u₂ : ι → A}
    {t T : ℕ} {φ : M →ₗ[F] B} {c₁ c₂ : M} (hc₁ : c₁ ∈ V) (hc₂ : c₂ ∈ V)
    (hT : Fintype.card ι - t + 2 ≤ T)
    (h : (T : ℕ∞) ≤ (consistent enc V u₁ u₂ t φ (φ c₁) (φ c₂)).encard) :
    ∃ α w, Pretender enc V u₁ u₂ t α w ∧
      w - line c₁ c₂ α ≠ 0 ∧ φ (w - line c₁ c₂ α) = 0 := by
  by_contra none
  have sub : consistent enc V u₁ u₂ t φ (φ c₁) (φ c₂) ⊆
      {α | Pretender enc V u₁ u₂ t α (line c₁ c₂ α)} := by
    rintro α ⟨w, hw, he⟩
    by_cases eq : w = line c₁ c₂ α
    · subst w
      exact hw
    exact False.elim (none ⟨α, w, hw, sub_ne_zero.mpr eq, by
      rw [map_sub, he]
      simp only [line, map_add, map_smul, map_sub, sub_self]⟩)
  have le := h.trans ((Set.encard_le_encard sub).trans
    (encard_pretenders_line_le enc V u₁ u₂ t hc₁ hc₂))
  rw [Nat.cast_le] at le
  omega


/-- At most L'² pairs of close endpoints, N L choices of an off-line
pretender and E samples taking each nonzero difference to zero. -/
private theorem card_close_lines (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {L : ℕ} (hlist : ∀ α : F, {w | Pretender enc V u₁ u₂ t α w}.encard ≤ L)
    {N : ℕ} (hsupport : {α | ∃ w, Pretender enc V u₁ u₂ t α w}.encard ≤ N)
    {L' : ℕ} (h₁ : (closeMessages enc V u₁ (t - 1)).encard ≤ L')
    (h₂ : (closeMessages enc V u₂ (t - 1)).encard ≤ L')
    (φ : Z → M →ₗ[F] B) (sample : Set Z) {E : ℕ}
    (hevader : ∀ w ∈ V, w ≠ 0 → {z ∈ sample | φ z w = 0}.encard ≤ E)
    {T : ℕ} (hT : Fintype.card ι - t + 2 ≤ T) (Zt : Finset Z)
    (hz : ∀ z ∈ Zt, z ∈ sample ∧ ∃ c₁ ∈ closeMessages enc V u₁ (t - 1),
      ∃ c₂ ∈ closeMessages enc V u₂ (t - 1),
        (T : ℕ∞) ≤ (consistent enc V u₁ u₂ t (φ z) (φ z c₁) (φ z c₂)).encard) :
    #Zt ≤ L' ^ 2 * (N * L) * E := by
  classical
  obtain ⟨P, card, mem⟩ := exists_pretender_pairs enc V u₁ u₂ t hlist hsupport
  let C₁ := Set.finite_of_encard_le_coe h₁
  let C₂ := Set.finite_of_encard_le_coe h₂
  let choices := (C₁.toFinset ×ˢ C₂.toFinset) ×ˢ P
  have bound : #choices ≤ L' ^ 2 * (N * L) := by
    rw [C₁.encard_eq_coe_toFinset_card, Nat.cast_le] at h₁
    rw [C₂.encard_eq_coe_toFinset_card, Nat.cast_le] at h₂
    rw [card_product, card_product, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) card
  let diff := fun x : (M × M) × F × M => x.2.2 - line x.1.1 x.1.2 x.2.1
  let hits := fun x => Zt.filter fun z => z ∈ sample ∧ diff x ≠ 0 ∧ φ z (diff x) = 0
  have sub : Zt ⊆ choices.biUnion hits := by
    intro z h
    obtain ⟨hs, c₁, hc₁, c₂, hc₂, large⟩ := hz z h
    obtain ⟨α, w, hw, ne, zero⟩ := exists_off_line hc₁.1 hc₂.1 hT large
    exact mem_biUnion.mpr ⟨((c₁, c₂), α, w), mem_product.mpr
      ⟨mem_product.mpr ⟨C₁.mem_toFinset.mpr hc₁, C₂.mem_toFinset.mpr hc₂⟩,
        (mem _ _).mpr hw⟩, mem_filter.mpr ⟨h, hs, ne, zero⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ E ?_).trans
    (Nat.mul_le_mul_right _ bound))
  rintro ⟨⟨c₁, c₂⟩, α, w⟩ hx
  obtain ⟨hc, hp⟩ := mem_product.mp hx
  obtain ⟨hc₁, hc₂⟩ := mem_product.mp hc
  have hv : diff ((c₁, c₂), α, w) ∈ V := by
    have a := (C₁.mem_toFinset.mp hc₁).1
    have b := (C₂.mem_toFinset.mp hc₂).1
    exact V.sub_mem ((mem _ _).mp hp).1 (V.add_mem a (V.smul_mem _ (V.sub_mem b a)))
  by_cases he : diff ((c₁, c₂), α, w) = 0
  · simp [hits, he]
  have hsub : (hits ((c₁, c₂), α, w) : Set Z) ⊆
      {z ∈ sample | φ z (diff ((c₁, c₂), α, w)) = 0} := by
    intro z h
    obtain ⟨_, hs, _, hz⟩ := mem_filter.mp h
    exact ⟨hs, hz⟩
  have le := (Set.encard_le_encard hsub).trans (hevader _ hv he)
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at le
  exact le

variable [Fintype F]

/-- Refined DEEP count when a list bound is also available one row
below the original agreement threshold. -/
theorem card_le_of_close_lists (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {L : ℕ} (hlist : ∀ α : F, {w | Pretender enc V u₁ u₂ t α w}.encard ≤ L)
    {N : ℕ} (hsupport : {α | ∃ w, Pretender enc V u₁ u₂ t α w}.encard ≤ N)
    {L' : ℕ} (h₁ : (closeMessages enc V u₁ (t - 1)).encard ≤ L')
    (h₂ : (closeMessages enc V u₂ (t - 1)).encard ≤ L')
    (φ : Z → M →ₗ[F] B) (sample : Set Z) {E : ℕ}
    (hevader : ∀ w ∈ V, w ≠ 0 → {z ∈ sample | φ z w = 0}.encard ≤ E)
    {T : ℕ} (hT : Fintype.card ι - t + 2 ≤ T) (hhalf : Fintype.card ι / 2 < T)
    (Zt : Finset Z) (hZt : ∀ z ∈ Zt, z ∈ sample ∧ ∃ b₁ b₂ : B,
      (T : ℕ∞) ≤ (consistent enc V u₁ u₂ t (φ z) b₁ b₂).encard) :
    #Zt ≤ L' ^ 2 * (N * L) * E +
      (N * L) ^ 3 * E / ((T * T - T) * (T - Fintype.card ι / 2)) := by
  classical
  let close := fun z => ∃ c₁ ∈ closeMessages enc V u₁ (t - 1),
    ∃ c₂ ∈ closeMessages enc V u₂ (t - 1),
      (T : ℕ∞) ≤ (consistent enc V u₁ u₂ t (φ z) (φ z c₁) (φ z c₂)).encard
  rw [← card_filter_add_card_filter_not close]
  refine Nat.add_le_add
    (card_close_lines enc V u₁ u₂ t hlist hsupport h₁ h₂ φ sample hevader hT _ ?_) ?_
  · intro z h
    obtain ⟨hz, hc⟩ := mem_filter.mp h
    exact ⟨(hZt z hz).1, hc⟩
  · have hpos : T < T * T := by nlinarith
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.sub_pos_of_lt hpos) (Nat.sub_pos_of_lt hhalf))]
    refine card_mul_le_of_lines enc V u₁ u₂ t hlist hsupport φ sample hevader _ ?_
    intro z h
    obtain ⟨hz, far⟩ := mem_filter.mp h
    obtain ⟨hs, b₁, b₂, large⟩ := hZt z hz
    refine ⟨hs, b₁, b₂, large, fun c₁ hc₁ c₂ hc₂ e₁ e₂ => ?_⟩
    refine (encard_line_le_or_close enc V u₁ u₂ t hc₁ hc₂).resolve_right fun hnear => ?_
    exact far ⟨c₁, hnear.1, c₂, hnear.2, by rw [e₁, e₂]; exact large⟩

end PQZcash.Coding

module

public import PQZcash.Polynomial.Agreement

@[expose] public section

/-!
# From a set of challenges to a set of answers

A verifier reads a challenge from the answer of an oracle, through some function `f`. The lemma
of a reduction bounds a set `T` of challenges. `event_prob_le_of_hit` wants a set of answers,
which is the preimage of `T` under `f`.

* `ncard_preimage_le`: the preimage has at most `m` answers for each challenge in `T`, if at most
  `m` answers give any one challenge of `T`.
* `uniform_preimage_le` and `uniform_preimage_le_div`: so a uniform answer gives a challenge in
  a set of `n` challenges with probability at most `n * m` over the number of answers. This is
  `n / k` if there are `k * m` answers, as when each of `k` challenges comes from `m` answers.
* `ncard_fibre_comp_le`: the answers that give one challenge, when the challenge is read from a
  part of the answer.
-/

namespace PQZcash.Oracle

open scoped ENNReal

/-- The preimage of a set `T` has at most `m` elements for each element of `T`, if at most `m`
elements are sent to any one element of `T`. -/
theorem ncard_preimage_le {α β : Type*} [Finite α] [Finite β] (f : α → β) {m : ℕ} {T : Set β}
    (hm : ∀ b ∈ T, {a | f a = b}.ncard ≤ m) : (f ⁻¹' T).ncard ≤ T.ncard * m := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hsub : (f ⁻¹' T).toFinset ⊆ T.toFinset.biUnion fun b => {a | f a = b}.toFinset := by
    intro a ha
    have hfa : a ∈ f ⁻¹' T := Set.mem_toFinset.mp ha
    exact Finset.mem_biUnion.mpr
      ⟨f a, Set.mem_toFinset.mpr (Set.mem_preimage.mp hfa), Set.mem_toFinset.mpr rfl⟩
  calc (f ⁻¹' T).ncard = (f ⁻¹' T).toFinset.card := Set.ncard_eq_toFinset_card' _
    _ ≤ (T.toFinset.biUnion fun b => {a | f a = b}.toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ T.toFinset, {a | f a = b}.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ T.toFinset, m := Finset.sum_le_sum fun b hb => by
        rw [← Set.ncard_eq_toFinset_card']
        exact hm b (Set.mem_toFinset.mp hb)
    _ = T.ncard * m := by rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']

/-- **From challenges to answers.** A uniform answer is sent into a set of at most `n` elements
with probability at most `n * m` over the number of answers, if at most `m` answers are sent to
any one element of the set. -/
theorem uniform_preimage_le {α β : Type*} [Fintype α] [Nonempty α] [Finite β] (f : α → β)
    {m n : ℕ} {T : Set β} (hm : ∀ b ∈ T, {a | f a = b}.ncard ≤ m) (hT : T.ncard ≤ n) :
    (uniform α).toOuterMeasure (f ⁻¹' T) ≤ ((n * m : ℕ) : ℝ≥0∞) / Fintype.card α :=
  uniform_le_of_ncard_le ((ncard_preimage_le f hm).trans (Nat.mul_le_mul_right m hT))

/-- As `uniform_preimage_le`, when there are `k * m` answers: the probability is at most
`n / k`. -/
theorem uniform_preimage_le_div {α β : Type*} [Fintype α] [Nonempty α] [Finite β] (f : α → β)
    {m n k : ℕ} {T : Set β} (hm : ∀ b ∈ T, {a | f a = b}.ncard ≤ m) (hT : T.ncard ≤ n)
    (hcard : Fintype.card α = k * m) (hm0 : m ≠ 0) :
    (uniform α).toOuterMeasure (f ⁻¹' T) ≤ (n : ℝ≥0∞) / k := by
  refine (uniform_preimage_le f hm hT).trans_eq ?_
  rw [hcard, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hm0) (ENNReal.natCast_ne_top m)]

/-- The elements that `g ∘ f` sends to `c` are at most `m`, if at most `m` elements are sent by
`f` to any one element, and `g` sends at most one element to `c`. This is the case of a
challenge that is read from a part of the answer, where `f` takes the part. -/
theorem ncard_fibre_comp_le {α β γ : Type*} [Finite α] (f : α → β) (g : β → γ) {m : ℕ}
    (hm : ∀ b, {a | f a = b}.ncard ≤ m) {c : γ} (hc : ∀ b b', g b = c → g b' = c → b = b') :
    {a | g (f a) = c}.ncard ≤ m := by
  by_cases h : ∃ a, g (f a) = c
  · obtain ⟨a₀, h₀⟩ := h
    exact (Set.ncard_le_ncard fun a ha => hc _ _ ha h₀).trans (hm (f a₀))
  · have hempty : {a | g (f a) = c} = ∅ := Set.eq_empty_of_forall_notMem fun a ha => h ⟨a, ha⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le m

end PQZcash.Oracle

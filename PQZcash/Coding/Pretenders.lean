module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.Module
public import PQZcash.Coding.Johnson

@[expose] public section

/-!
# Few challenges have a pretender, for most sample points

Two words `u₁`, `u₂` are folded at a challenge `α` to the word on the line through them,
`u₁ + α (u₂ - u₁)`. If the folded word is near a codeword, one would like the two words to be
near codewords too, at the same positions. A code has that property for most challenges only
below a radius that is not known to reach the list decoding radius. This file proves the
statement that the BEEP paper puts in its place (Bloemen–Garreta, [BEEP: IOPPs from List
Decoding with Better Elimination of Pretenders](https://eprint.iacr.org/2026/2930), Theorem
3.4), which takes list decodability alone: once the prover has fixed evaluations of the two
codewords at a sampled point, few challenges are left at which a codeword near the folded word
has those evaluations without the two words being near codewords.

## The setting

A linear encoder `enc` from messages to words over an alphabet that is a module, and a
submodule `V` of the messages that count. Nothing more is asked of the code.

* `Correlated enc V u₁ u₂ S`: the two words agree on the set `S` of positions with the
  codewords of two messages of `V`.
* `Pretender enc V u₁ u₂ t α w` (the paper's Definition 3.2): the codeword of the message `w`
  of `V` agrees with the fold at `α` on a set of `t` positions or more on which the two words
  are not correlated.
* `consistent enc V u₁ u₂ t φ b₁ b₂` (Definition 3.3): the challenges `α` with a pretender whose
  image under the linear map `φ` is on the line through `b₁` and `b₂`, at `α`. In the paper `φ`
  is the zero evader at a sampled point, and `b₁`, `b₂` are the evaluations that the prover
  sends.

## What is proved

* `encard_pretenders_line_le` (Lemma 3.7): on a line of messages, `α ↦ c₁ + α (c₂ - c₁)`, the
  challenges at which the message of the line is a pretender are at most `n - t + 1`, with `n`
  positions. The sets on which they agree with the fold meet the positions where the two words
  differ from the codewords of `c₁`, `c₂` in disjoint sets, none empty.
* `exists_line_of_ne`, `map_defect_eq_zero` (Lemmas 3.8, 3.9): a message at a challenge whose
  `defect` with two others is zero is on the line through them, and a linear map that takes
  each of three messages to the line through `b₁` and `b₂` takes their defect to zero.
* `card_mul_le_of_pretenders` (Theorem 3.4): suppose that each challenge has at most `L`
  pretenders, and that a message of `V` that is not zero is taken to zero by `φ z` for at most
  `E` of the sample points `z` of a set. Then the sample points for which some `b₁`, `b₂` leave
  `T` or more challenges, for `T ≥ n - t + 2`, number at most
  `(|F| L)³ E / (T (T - 1) (T - (n - t) - 1))`. The count is by triples of challenges with
  pretenders that are not on a line: such a triple has a defect that is not zero, and the
  sample points that take it to zero are at most `E`.

Nothing here is about a protocol, and nothing is about chance.
-/

namespace PQZcash.Coding

open Finset

variable {F ι A M B Z : Type*} [Field F] [Fintype ι] [AddCommGroup A] [Module F A]
  [AddCommGroup M] [Module F M] [AddCommGroup B] [Module F B]

/-- **The point of a line at a challenge**: `a + α (b - a)`, which is `a` at 0 and `b` at 1. -/
def line {X : Type*} [AddCommGroup X] [Module F X] (a b : X) (α : F) : X := a + α • (b - a)

/-- **Two words are correlated on a set of positions**: they agree there with the codewords of
two messages of `V`. -/
def Correlated (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A) (S : Finset ι) :
    Prop :=
  ∃ w₁ ∈ V, ∃ w₂ ∈ V, (∀ i ∈ S, enc w₁ i = u₁ i) ∧ ∀ i ∈ S, enc w₂ i = u₂ i

/-- **A pretender** at a challenge: a message of `V` whose codeword agrees with the fold of the
two words at the challenge on a set of `t` positions or more, on which the two words are not
correlated. -/
def Pretender (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A) (t : ℕ) (α : F)
    (w : M) : Prop :=
  w ∈ V ∧ ∃ S : Finset ι, t ≤ #S ∧ (∀ i ∈ S, enc w i = line (u₁ i) (u₂ i) α)
    ∧ ¬Correlated enc V u₁ u₂ S

/-- **The challenges with a pretender that has given evaluations**: those at which some
pretender is taken by `φ` to the point of the line through `b₁` and `b₂`. -/
def consistent (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A) (t : ℕ)
    (φ : M →ₗ[F] B) (b₁ b₂ : B) : Set F :=
  {α | ∃ w, Pretender enc V u₁ u₂ t α w ∧ φ w = line b₁ b₂ α}

/-! ## A line of messages has few pretenders -/

omit [Fintype ι] in
private theorem line_eq_of_pair {α β : F} {a b c d : A} (hne : α ≠ β)
    (hα : line a b α = line c d α) (hβ : line a b β = line c d β) : a = c ∧ b = d := by
  have hslope : (α - β) • ((b - a) - (d - c)) = 0 := by
    calc _ = (line a b α - line c d α) - (line a b β - line c d β) := by
            unfold line
            module
         _ = 0 := by rw [hα, hβ, sub_self, sub_self, sub_zero]
  have slope := sub_eq_zero.mp ((smul_eq_zero.mp hslope).resolve_left (sub_ne_zero.mpr hne))
  unfold line at hα
  rw [slope] at hα
  have left := add_right_cancel hα
  rw [left] at slope
  exact ⟨left, sub_left_injective slope⟩

/-- Messages whose codeword agrees with a received word in at least
`t` positions. This formulation needs no decidable equality on the alphabet. -/
def closeMessages (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u : ι → A) (t : ℕ) : Set M :=
  {c | c ∈ V ∧ ∃ S : Finset ι, t ≤ #S ∧ ∀ i ∈ S, enc c i = u i}

/-- Count mismatches of the two endpoints. Each pretender on the line
uses at least one mismatch and each mismatch can occur only once. -/
private theorem line_mismatches (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {c₁ c₂ : M} (hc₁ : c₁ ∈ V) (hc₂ : c₂ ∈ V) (T : Finset F)
    (hT : ∀ α ∈ T, Pretender enc V u₁ u₂ t α (line c₁ c₂ α)) :
    ∃ d ≤ Fintype.card ι, #T ≤ d ∧ #T * (t + d - Fintype.card ι) ≤ d ∧
      c₁ ∈ closeMessages enc V u₁ (Fintype.card ι - d) ∧
      c₂ ∈ closeMessages enc V u₂ (Fintype.card ι - d) := by
  classical
  have hall : ∀ α ∈ T, ∃ S : Finset ι, t ≤ #S
      ∧ (∀ i ∈ S, enc (line c₁ c₂ α) i = line (u₁ i) (u₂ i) α)
      ∧ ¬Correlated enc V u₁ u₂ S := fun α hα => (hT α hα).2
  choose! S hS using hall
  -- The positions where one of the two words differs from the codeword of its end of the line.
  set D : Finset ι := univ.filter fun i => ¬(enc c₁ i = u₁ i ∧ enc c₂ i = u₂ i) with hD
  have hmeet : ∀ α ∈ T, 1 ≤ #(S α ∩ D) := by
    intro α hα
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    intro hempty
    refine (hS α hα).2.2 ⟨c₁, hc₁, c₂, hc₂, fun i hi => ?_, fun i hi => ?_⟩
    · by_contra hne
      have hmem : i ∈ S α ∩ D :=
        mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ i, fun h => hne h.1⟩⟩
      rw [hempty] at hmem
      exact absurd hmem (notMem_empty i)
    · by_contra hne
      have hmem : i ∈ S α ∩ D :=
        mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ i, fun h => hne h.2⟩⟩
      rw [hempty] at hmem
      exact absurd hmem (notMem_empty i)
  have hdisjoint : (T : Set F).PairwiseDisjoint fun α => S α ∩ D := by
    intro α hα β hβ hne
    refine disjoint_left.mpr fun i hiα hiβ => ?_
    have hα' := (hS α hα).2.1 i (mem_inter.mp hiα).1
    have hβ' := (hS β hβ).2.1 i (mem_inter.mp hiβ).1
    simp only [line, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      at hα' hβ'
    -- The two equations, for two different challenges, give both ends of the line.
    exact (mem_filter.mp (mem_inter.mp hiα).2).2
      (line_eq_of_pair hne hα' hβ')
  have hsum : ∑ α ∈ T, #(S α ∩ D) ≤ #D := by
    rw [← card_biUnion hdisjoint]
    exact card_le_card fun i hi => by
      obtain ⟨α, -, hα⟩ := mem_biUnion.mp hi
      exact (mem_inter.mp hα).2
  have hlow : ∀ α ∈ T, t + #D - Fintype.card ι ≤ #(S α ∩ D) := by
    intro α hα
    have hsplit := card_inter_add_card_sdiff (S α) D
    have hrest : #(S α \ D) + #D ≤ Fintype.card ι := by
      rw [← card_union_of_disjoint sdiff_disjoint]
      exact card_le_univ _
    have := (hS α hα).1
    omega
  have hone : #T ≤ #D := by
    calc #T = ∑ _α ∈ T, 1 := by simp
      _ ≤ ∑ α ∈ T, #(S α ∩ D) := sum_le_sum hmeet
      _ ≤ #D := hsum
  have hmany : #T * (t + #D - Fintype.card ι) ≤ #D := by
    calc #T * (t + #D - Fintype.card ι) = ∑ _α ∈ T, (t + #D - Fintype.card ι) := by simp
      _ ≤ ∑ α ∈ T, #(S α ∩ D) := sum_le_sum hlow
      _ ≤ #D := hsum
  refine ⟨#D, card_le_univ _, hone, hmany, ⟨hc₁, Dᶜ, by simp, ?_⟩, ⟨hc₂, Dᶜ, by simp, ?_⟩⟩
  · intro i hi
    by_contra h
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i, fun e => h e.1⟩)
  · intro i hi
    by_contra h
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i, fun e => h e.2⟩)

/-- **A line of messages has few pretenders** (the paper's Lemma 3.7): the challenges at which
the message of a line is a pretender are at most the positions less `t`, plus one. -/
theorem encard_pretenders_line_le (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {c₁ c₂ : M} (hc₁ : c₁ ∈ V) (hc₂ : c₂ ∈ V) :
    {α : F | Pretender enc V u₁ u₂ t α (line c₁ c₂ α)}.encard
      ≤ ((Fintype.card ι - t + 1 : ℕ) : ℕ∞) := by
  classical
  refine encard_le_of_forall_finset fun T hT => ?_
  obtain ⟨d, _, hone, hmany, _, _⟩ := line_mismatches enc V u₁ u₂ t hc₁ hc₂ T hT
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨α, hα⟩ : T.Nonempty := card_pos.mp (by omega)
  have htn : t ≤ Fintype.card ι := (hT hα).2.choose_spec.1.trans (card_le_univ _)
  -- More challenges than `n - t + 1` leave more than that many positions that disagree.
  obtain ⟨e, he⟩ : ∃ e, d = Fintype.card ι - t + e := ⟨d - (Fintype.card ι - t), by omega⟩
  have he2 : 2 ≤ e := by omega
  have hsub : t + d - Fintype.card ι = e := by omega
  rw [hsub, he] at hmany
  nlinarith [Nat.mul_le_mul_right e hgt]

/-- If a line has pretenders at more than `n / 2` challenges for a code
of length `n`, both endpoints agree with their respective words on at
least `t - 1` positions. Otherwise each pretender uses two mismatches. -/
theorem encard_line_le_or_close (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {c₁ c₂ : M} (hc₁ : c₁ ∈ V) (hc₂ : c₂ ∈ V) :
    {α : F | Pretender enc V u₁ u₂ t α (line c₁ c₂ α)}.encard ≤ ((Fintype.card ι / 2 : ℕ) : ℕ∞)
      ∨ c₁ ∈ closeMessages enc V u₁ (t - 1) ∧ c₂ ∈ closeMessages enc V u₂ (t - 1) := by
  by_cases h : c₁ ∈ closeMessages enc V u₁ (t - 1) ∧ c₂ ∈ closeMessages enc V u₂ (t - 1)
  · exact Or.inr h
  left
  refine encard_le_of_forall_finset fun T hT => ?_
  obtain ⟨d, hd, _, hmany, ⟨_, S, hS, h₁⟩, ⟨_, R, hR, h₂⟩⟩ :=
    line_mismatches enc V u₁ u₂ t hc₁ hc₂ T hT
  have two : 2 ≤ t + d - Fintype.card ι := by
    by_contra hsmall
    exact h ⟨⟨hc₁, S, by omega, h₁⟩, ⟨hc₂, R, by omega, h₂⟩⟩
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((Nat.mul_le_mul_left _ two).trans (hmany.trans hd))

/-! ## Three messages on a line -/

/-- **The defect of three messages at three challenges** (the paper's `U`). If it is zero, the
three are on a line (`exists_line_of_ne`). -/
def defect (α₁ α₂ α₃ : F) (w₁ w₂ w₃ : M) : M :=
  (α₃ - α₁) • (w₂ - w₁) - (α₂ - α₁) • (w₃ - w₁)

/-- **Three messages whose defect is zero are on a line** (the paper's Lemma 3.8). For two
messages of a submodule at two different challenges there is a line of messages, with its ends
in the submodule, that holds every message at a challenge whose defect with the two is zero. -/
theorem exists_line_of_ne (V : Submodule F M) {α₁ α₂ : F} {w₁ w₂ : M} (hne : α₁ ≠ α₂)
    (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V) :
    ∃ c₁ ∈ V, ∃ c₂ ∈ V, ∀ (α₃ : F) (w₃ : M),
      defect α₁ α₂ α₃ w₁ w₂ w₃ = 0 → w₃ = line c₁ c₂ α₃ := by
  have hne' : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set d : M := (α₂ - α₁)⁻¹ • (w₂ - w₁) with hd
  have hdV : d ∈ V := V.smul_mem _ (V.sub_mem hw₂ hw₁)
  have hpoint : ∀ α : F, line (w₁ - α₁ • d) (w₁ - α₁ • d + d) α = w₁ + (α - α₁) • d := by
    intro α
    simp only [line]
    module
  refine ⟨w₁ - α₁ • d, V.sub_mem hw₁ (V.smul_mem _ hdV), w₁ - α₁ • d + d,
    V.add_mem (V.sub_mem hw₁ (V.smul_mem _ hdV)) hdV, fun α₃ w₃ h => ?_⟩
  have h' : (α₃ - α₁) • (w₂ - w₁) = (α₂ - α₁) • (w₃ - w₁) := sub_eq_zero.mp h
  have hthird : (α₃ - α₁) • d = w₃ - w₁ := by
    rw [hd, smul_comm, h', smul_smul, inv_mul_cancel₀ hne', one_smul]
  rw [hpoint, hthird, add_sub_cancel]

/-- **A linear map that takes three messages to a line takes their defect to zero** (the
paper's Lemma 3.9). -/
theorem map_defect_eq_zero (φ : M →ₗ[F] B) {b₁ b₂ : B} {α₁ α₂ α₃ : F} {w₁ w₂ w₃ : M}
    (h₁ : φ w₁ = line b₁ b₂ α₁) (h₂ : φ w₂ = line b₁ b₂ α₂) (h₃ : φ w₃ = line b₁ b₂ α₃) :
    φ (defect α₁ α₂ α₃ w₁ w₂ w₃) = 0 := by
  simp only [defect, map_sub, map_smul, h₁, h₂, h₃, line]
  module

/-- The defect of three messages of a submodule is in it. -/
theorem defect_mem (V : Submodule F M) (α₁ α₂ α₃ : F) {w₁ w₂ w₃ : M} (hw₁ : w₁ ∈ V)
    (hw₂ : w₂ ∈ V) (hw₃ : w₃ ∈ V) : defect α₁ α₂ α₃ w₁ w₂ w₃ ∈ V :=
  V.sub_mem (V.smul_mem _ (V.sub_mem hw₂ hw₁)) (V.smul_mem _ (V.sub_mem hw₃ hw₁))

/-! ## The count -/

variable [Fintype F]

omit [Fintype ι] [Fintype F] in
/-- Collect the supported challenge-message pairs once, for both counts. -/
theorem exists_pretender_pairs (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {L : ℕ} (hlist : ∀ α : F, {w | Pretender enc V u₁ u₂ t α w}.encard ≤ L)
    {N : ℕ} (hsupport : {α | ∃ w, Pretender enc V u₁ u₂ t α w}.encard ≤ N) :
    ∃ P : Finset (F × M), #P ≤ N * L ∧ ∀ α w, (α, w) ∈ P ↔ Pretender enc V u₁ u₂ t α w := by
  classical
  -- The pairs of a challenge and a pretender at it are finitely many.
  have hfinite : ∀ α : F, {w | Pretender enc V u₁ u₂ t α w}.Finite := fun α =>
    Set.finite_of_encard_le_coe (hlist α)
  have hcard : ∀ α : F, #(hfinite α).toFinset ≤ L := by
    intro α
    have h := hlist α
    rw [(hfinite α).encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  let S := Set.finite_of_encard_le_coe hsupport
  have hS : #S.toFinset ≤ N := by
    rw [S.encard_eq_coe_toFinset_card] at hsupport
    exact_mod_cast hsupport
  set P : Finset (F × M) := S.toFinset.biUnion fun α => (hfinite α).toFinset.image (Prod.mk α)
    with hP
  have hPmem : ∀ α w, (α, w) ∈ P ↔ Pretender enc V u₁ u₂ t α w := by
    intro α w
    constructor
    · intro h
      obtain ⟨β, -, hβ⟩ := mem_biUnion.mp h
      obtain ⟨w', hw', heq⟩ := mem_image.mp hβ
      rw [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact (hfinite β).mem_toFinset.mp hw'
    · intro h
      exact mem_biUnion.mpr ⟨α, S.mem_toFinset.mpr ⟨w, h⟩,
        mem_image.mpr ⟨w, (hfinite α).mem_toFinset.mpr h, rfl⟩⟩
  have hPcard : #P ≤ N * L := by
    refine (card_biUnion_le_card_mul _ _ L fun α _ => card_image_le.trans (hcard α)).trans ?_
    exact Nat.mul_le_mul_right _ hS
  exact ⟨P, hPcard, hPmem⟩

omit [Fintype ι] in
/-- Count triples using a bound only on lines whose two endpoints
map to the two prescribed evaluations at this sample. -/
theorem card_mul_le_of_lines (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {L : ℕ} (hlist : ∀ α : F, {w | Pretender enc V u₁ u₂ t α w}.encard ≤ L)
    {N : ℕ} (hsupport : {α | ∃ w, Pretender enc V u₁ u₂ t α w}.encard ≤ N)
    (φ : Z → M →ₗ[F] B) (sample : Set Z) {E : ℕ}
    (hevader : ∀ w ∈ V, w ≠ 0 → {z ∈ sample | φ z w = 0}.encard ≤ E)
    {T R : ℕ} (Zt : Finset Z)
    (hZt : ∀ z ∈ Zt, z ∈ sample ∧ ∃ b₁ b₂ : B,
      (T : ℕ∞) ≤ (consistent enc V u₁ u₂ t (φ z) b₁ b₂).encard ∧
      ∀ c₁ ∈ V, ∀ c₂ ∈ V, φ z c₁ = b₁ → φ z c₂ = b₂ →
        {α | Pretender enc V u₁ u₂ t α (line c₁ c₂ α)}.encard ≤ R) :
    #Zt * ((T * T - T) * (T - R))
      ≤ (N * L) ^ 3 * E := by
  classical
  obtain ⟨P, hPcard, hPmem⟩ := exists_pretender_pairs enc V u₁ u₂ t hlist hsupport
  -- The triples of pairs that are not on a line.
  set U : (F × M) × (F × M) × (F × M) → M := fun τ =>
    defect τ.1.1 τ.2.1.1 τ.2.2.1 τ.1.2 τ.2.1.2 τ.2.2.2 with hU
  set Q : Finset ((F × M) × (F × M) × (F × M)) := (P ×ˢ P ×ˢ P).filter fun τ => U τ ≠ 0
    with hQ
  have hQcard : #Q ≤ (N * L) ^ 3 := by
    calc #Q ≤ #(P ×ˢ P ×ˢ P) := card_filter_le _ _
      _ = #P ^ 3 := by rw [card_product, card_product]; ring
      _ ≤ (N * L) ^ 3 := Nat.pow_le_pow_left hPcard 3
  -- A triple is taken to zero by few sample points.
  have hfew : ∀ τ ∈ Q, #(Zt.filter fun z => φ z (U τ) = 0) ≤ E := by
    intro τ hτ
    obtain ⟨hmem, hne⟩ := mem_filter.mp hτ
    obtain ⟨h₁, h₂₃⟩ := mem_product.mp hmem
    obtain ⟨h₂, h₃⟩ := mem_product.mp h₂₃
    have hV : U τ ∈ V := defect_mem V _ _ _ ((hPmem _ _).mp h₁).1 ((hPmem _ _).mp h₂).1
      ((hPmem _ _).mp h₃).1
    have hle := hevader (U τ) hV hne
    have hsub : ((Zt.filter fun z => φ z (U τ) = 0 : Finset Z) : Set Z)
        ⊆ {z ∈ sample | φ z (U τ) = 0} := by
      intro z hz
      obtain ⟨hzt, hzero⟩ := mem_filter.mp hz
      exact ⟨(hZt z hzt).1, hzero⟩
    have hle' := (Set.encard_le_encard hsub).trans hle
    rw [Set.encard_coe_eq_coe_finsetCard] at hle'
    exact_mod_cast hle'
  -- A sample point with many challenges takes many triples to zero.
  have hmany : ∀ z ∈ Zt, (T * T - T) * (T - R)
      ≤ #(Q.filter fun τ => φ z (U τ) = 0) := by
    intro z hz
    obtain ⟨-, b₁, b₂, hlarge, lines⟩ := hZt z hz
    have hfin : (consistent enc V u₁ u₂ t (φ z) b₁ b₂).Finite := Set.toFinite _
    rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hlarge
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hlarge
    have hAmem : ∀ α ∈ A, ∃ w, Pretender enc V u₁ u₂ t α w ∧ φ z w = line b₁ b₂ α :=
      fun α hα => hfin.mem_toFinset.mp (hAsub hα)
    choose! w hw using hAmem
    -- For two challenges, the third ones that are on their line are few.
    have hline : ∀ pair ∈ A.offDiag, T - R
        ≤ #(A.filter fun α₃ =>
          ¬defect pair.1 pair.2 α₃ (w pair.1) (w pair.2) (w α₃) = 0) := by
      intro pair hpair
      obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.mp hpair
      obtain ⟨c₁, hc₁, c₂, hc₂, hall⟩ := exists_line_of_ne V hne (hw _ h₁).1.1 (hw _ h₂).1.1
      have heval (α : F) (ha : α ∈ A)
          (hz : defect pair.1 pair.2 α (w pair.1) (w pair.2) (w α) = 0) :
          line (φ z c₁) (φ z c₂) α = line b₁ b₂ α := by
        have he := (hw α ha).2
        rw [hall _ _ hz] at he
        simpa only [line, map_add, map_smul, map_sub] using he
      have e₁ := heval _ h₁ (by simp [defect])
      have e₂ := heval _ h₂ (by simp [defect])
      obtain ⟨left, right⟩ := line_eq_of_pair hne e₁ e₂
      have hon : #(A.filter fun α₃ =>
          defect pair.1 pair.2 α₃ (w pair.1) (w pair.2) (w α₃) = 0)
          ≤ R := by
        have hsub : ((A.filter fun α₃ =>
            defect pair.1 pair.2 α₃ (w pair.1) (w pair.2) (w α₃) = 0 : Finset F) : Set F)
            ⊆ {α | Pretender enc V u₁ u₂ t α (line c₁ c₂ α)} := by
          intro α₃ hα₃
          obtain ⟨h₃, hzero⟩ := mem_filter.mp hα₃
          show Pretender enc V u₁ u₂ t α₃ (line c₁ c₂ α₃)
          rw [← hall α₃ (w α₃) hzero]
          exact (hw _ h₃).1
        have hle := (Set.encard_le_encard hsub).trans
          (lines c₁ hc₁ c₂ hc₂ left right)
        rw [Set.encard_coe_eq_coe_finsetCard] at hle
        exact_mod_cast hle
      have hsplit := card_filter_add_card_filter_not (s := A) fun α₃ =>
        defect pair.1 pair.2 α₃ (w pair.1) (w pair.2) (w α₃) = 0
      omega
    -- The triples of challenges of `A` that are not on a line, with their pretenders.
    set source : Finset ((F × F) × F) := (A.offDiag ×ˢ A).filter fun q =>
      ¬defect q.1.1 q.1.2 q.2 (w q.1.1) (w q.1.2) (w q.2) = 0 with hsource
    set e : (F × F) × F → (F × M) × (F × M) × (F × M) := fun q =>
      ((q.1.1, w q.1.1), (q.1.2, w q.1.2), (q.2, w q.2)) with he
    have hinjective : Function.Injective e := by
      intro q q' h
      simp only [he, Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.1.1) h.2.2.1
    have hcount : (T * T - T) * (T - R) ≤ #source := by
      rw [hsource, card_filter, sum_product]
      calc (T * T - T) * (T - R)
          = ∑ _pair ∈ A.offDiag, (T - R) := by
            rw [sum_const, offDiag_card, hAcard, smul_eq_mul]
        _ ≤ ∑ pair ∈ A.offDiag, ∑ α₃ ∈ A,
            if ¬defect pair.1 pair.2 α₃ (w pair.1) (w pair.2) (w α₃) = 0 then 1 else 0 :=
          sum_le_sum fun pair hpair => by
            rw [← card_filter]
            exact hline pair hpair
    have himage : source.image e ⊆ Q.filter fun τ => φ z (U τ) = 0 := by
      intro τ hτ
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hτ
      obtain ⟨hmem, hne⟩ := mem_filter.mp hq
      obtain ⟨hpair, h₃⟩ := mem_product.mp hmem
      obtain ⟨h₁, h₂, -⟩ := mem_offDiag.mp hpair
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hne⟩,
        map_defect_eq_zero (φ z) (hw _ h₁).2 (hw _ h₂).2 (hw _ h₃).2⟩
      exact mem_product.mpr ⟨(hPmem _ _).mpr (hw _ h₁).1,
        mem_product.mpr ⟨(hPmem _ _).mpr (hw _ h₂).1, (hPmem _ _).mpr (hw _ h₃).1⟩⟩
    calc (T * T - T) * (T - R) ≤ #source := hcount
      _ = #(source.image e) := (card_image_of_injective _ hinjective).symm
      _ ≤ #(Q.filter fun τ => φ z (U τ) = 0) := card_le_card himage
  -- Count the pairs of a sample point and a triple that it takes to zero, both ways.
  have hswap : ∑ z ∈ Zt, #(Q.filter fun τ => φ z (U τ) = 0)
      = ∑ τ ∈ Q, #(Zt.filter fun z => φ z (U τ) = 0) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun z τ => φ z (U τ) = 0)
  calc #Zt * ((T * T - T) * (T - R))
      = ∑ _z ∈ Zt, (T * T - T) * (T - R) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ Zt, #(Q.filter fun τ => φ z (U τ) = 0) := sum_le_sum hmany
    _ = ∑ τ ∈ Q, #(Zt.filter fun z => φ z (U τ) = 0) := hswap
    _ ≤ ∑ _τ ∈ Q, E := sum_le_sum hfew
    _ = #Q * E := by rw [sum_const, smul_eq_mul]
    _ ≤ (N * L) ^ 3 * E := Nat.mul_le_mul_right _ hQcard

/-- Restrict the triple count to challenges admitting any pretender.
A bound on this support can improve the count even when the list bound
per challenge is unchanged. -/
theorem card_mul_le_of_support (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {L : ℕ} (hlist : ∀ α : F, {w | Pretender enc V u₁ u₂ t α w}.encard ≤ L)
    {N : ℕ} (hsupport : {α | ∃ w, Pretender enc V u₁ u₂ t α w}.encard ≤ N)
    (φ : Z → M →ₗ[F] B) (sample : Set Z) {E : ℕ}
    (hevader : ∀ w ∈ V, w ≠ 0 → {z ∈ sample | φ z w = 0}.encard ≤ E)
    {T : ℕ} (_hT : Fintype.card ι - t + 2 ≤ T) (Zt : Finset Z)
    (hZt : ∀ z ∈ Zt, z ∈ sample ∧ ∃ b₁ b₂ : B,
      (T : ℕ∞) ≤ (consistent enc V u₁ u₂ t (φ z) b₁ b₂).encard) :
    #Zt * ((T * T - T) * (T - (Fintype.card ι - t + 1)))
      ≤ (N * L) ^ 3 * E := by
  refine card_mul_le_of_lines enc V u₁ u₂ t hlist hsupport φ sample hevader Zt ?_
  intro z hz
  obtain ⟨mem, b₁, b₂, large⟩ := hZt z hz
  exact ⟨mem, b₁, b₂, large, fun _ hc₁ _ hc₂ _ _ =>
    encard_pretenders_line_le enc V u₁ u₂ t hc₁ hc₂⟩

/-- **For most sample points, few challenges have a pretender with given evaluations** (the
paper's Theorem 3.4). Suppose that each challenge has at most `L` pretenders, and that a
message of `V` that is not zero is taken to zero by `φ z` for at most `E` of the sample points
`z` of a set. Take sample points `z` of the set for each of which some `b₁`, `b₂` leave `T` or
more challenges with a pretender that `φ z` takes to their line, with `T ≥ n - t + 2` for `n`
positions. Then their number, times `T (T - 1) (T - (n - t) - 1)`, is at most
`(|F| L)³ E`. -/
theorem card_mul_le_of_pretenders (enc : M →ₗ[F] ι → A) (V : Submodule F M) (u₁ u₂ : ι → A)
    (t : ℕ) {L : ℕ} (hlist : ∀ α : F, {w | Pretender enc V u₁ u₂ t α w}.encard ≤ L)
    (φ : Z → M →ₗ[F] B) (sample : Set Z) {E : ℕ}
    (hevader : ∀ w ∈ V, w ≠ 0 → {z ∈ sample | φ z w = 0}.encard ≤ E)
    {T : ℕ} (hT : Fintype.card ι - t + 2 ≤ T) (Zt : Finset Z)
    (hZt : ∀ z ∈ Zt, z ∈ sample ∧ ∃ b₁ b₂ : B,
      (T : ℕ∞) ≤ (consistent enc V u₁ u₂ t (φ z) b₁ b₂).encard) :
    #Zt * ((T * T - T) * (T - (Fintype.card ι - t + 1)))
      ≤ (Fintype.card F * L) ^ 3 * E := by
  apply card_mul_le_of_support enc V u₁ u₂ t hlist _ φ sample hevader hT Zt hZt
  exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp)

end PQZcash.Coding

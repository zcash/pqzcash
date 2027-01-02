module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-!
# Coverage: what the compact pads must absorb

A committed word is `E D + P p`, with `D` the private data and `p` the compact pads. The verifier
sees `A (E D + P p)` for a linear map `A`, and learns the public claim `ℓ D`. The pads *cover* the
data when every change of data that keeps the claim can be undone, in every observed coordinate
at once, by a change of pads. `Covers ℓ E P A` says this: `A (E d)` is in the range of `A ∘ P`
for every `d` with `ℓ d = 0`.

This file is linear algebra only. `JointView` turns coverage into equality of view laws.

## Equivalent forms

* `covers_iff_dual`: every functional on observations that is free of pads is a multiple of the
  claim. This needs no hypothesis on `ℓ`.

## Changing the observations

Coverage depends on `A` only through its kernel on `range E ⊔ range P`. So it survives dropping or
combining observations, and re-encoding them injectively changes nothing.

## Scalars

Definitions and the elementary facts are over a commutative ring. The certificate, dual and rank
forms use that `B` is a field. Nothing here needs the spaces to be finite, except that the rank
form needs finitely many observations.
-/

namespace PQZcash.Hinoki.ZK

open LinearMap Module Submodule

/-! ## Coverage -/

section CommRing

variable {B Data Pads Words Obs Obs' : Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Obs] [Module B Obs]
  [AddCommGroup Obs'] [Module B Obs']
  {ℓ : Data →ₗ[B] B} {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words} {A : Words →ₗ[B] Obs}

/-- The pads cover the data: every change of data `d` that keeps the claim, `ℓ d = 0`, is seen
through `A` exactly as some change of pads `b` is. The `b` is only for reindexing a sum in a
proof. No algorithm computes it. -/
def Covers (ℓ : Data →ₗ[B] B) (E : Data →ₗ[B] Words) (P : Pads →ₗ[B] Words)
    (A : Words →ₗ[B] Obs) : Prop :=
  ∀ d, ℓ d = 0 → ∃ b, A (P b) = A (E d)

/-- Under coverage the pads absorb the difference of any two data with the same claim. -/
theorem Covers.mem_range (h : Covers ℓ E P A) {D D' : Data} (hD : ℓ D = ℓ D') :
    A (E (D - D')) ∈ range (A ∘ₗ P) := by
  obtain ⟨b, hb⟩ := h (D - D') (by rw [map_sub, hD, sub_self])
  exact ⟨b, hb⟩

/-- **Translation identity.** If the pads absorb the difference of `D` and `D'`, then one shift
`b` of the pads turns every observation of `D` into the observation of `D'`:
`A (E D + P p) = A (E D' + P (p + b))` for all `p`. Only this one difference is used. -/
theorem exists_shift_of_mem_range {D D' : Data} (h : A (E (D - D')) ∈ range (A ∘ₗ P)) :
    ∃ b, ∀ p, A (E D + P p) = A (E D' + P (p + b)) := by
  obtain ⟨b, hb⟩ := h
  rw [comp_apply] at hb
  refine ⟨b, fun p => ?_⟩
  simp only [map_add, map_sub, hb]
  abel

/-! ## Changing the observations -/

/-- Coverage passes to observations `A'` that vanish wherever `A` does on `range E ⊔ range P`. -/
theorem Covers.of_ker_le (h : Covers ℓ E P A) {A' : Words →ₗ[B] Obs'}
    (hker : ∀ w ∈ range E ⊔ range P, A w = 0 → A' w = 0) : Covers ℓ E P A' := by
  intro d hd
  obtain ⟨b, hb⟩ := h d hd
  refine ⟨b, sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  refine hker _
    (sub_mem (mem_sup_right (mem_range_self P b)) (mem_sup_left (mem_range_self E d))) ?_
  rw [map_sub, hb, sub_self]

end CommRing

/-! ## Certificate, dual and rank forms over a field -/

section Field

variable {B Data Pads Words Obs : Type*} [Field B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Obs] [Module B Obs]
  {ℓ : Data →ₗ[B] B} {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words} {A : Words →ₗ[B] Obs}

/-- A functional that vanishes on the kernel of `ℓ` is a multiple of `ℓ`. If `ℓ = 0` the functional
is zero, and any multiple will do. -/
theorem exists_eq_smul_of_ker_le (ℓ f : Data →ₗ[B] B) (h : ∀ d, ℓ d = 0 → f d = 0) :
    ∃ c : B, f = c • ℓ := by
  by_cases hℓ : ℓ = 0
  · exact ⟨0, LinearMap.ext fun d => by simpa using h d (by rw [hℓ, zero_apply])⟩
  obtain ⟨e, he⟩ : ∃ e, ℓ e ≠ 0 := by
    by_contra hall
    exact hℓ (LinearMap.ext fun d => by simpa using not_exists.mp hall d)
  refine ⟨f e / ℓ e, LinearMap.ext fun d => ?_⟩
  have hker : f (d - (ℓ d / ℓ e) • e) = 0 :=
    h _ (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he, sub_self])
  rw [map_sub, map_smul, sub_eq_zero] at hker
  rw [hker, smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

/-- **Dual form of coverage.** The pads cover the data exactly when every functional `y` on
observations that is free of pads, `y A P = 0`, reads a multiple of the claim from the data,
`y A E = c • ℓ`. There is no side condition: if `ℓ = 0`, both sides say that
`range (A E) ≤ range (A P)`. -/
theorem covers_iff_dual :
    Covers ℓ E P A ↔
      ∀ y : Module.Dual B Obs, y ∘ₗ A ∘ₗ P = 0 → ∃ c : B, y ∘ₗ A ∘ₗ E = c • ℓ := by
  constructor
  · intro h y hy
    refine exists_eq_smul_of_ker_le ℓ _ fun d hd => ?_
    obtain ⟨b, hb⟩ := h d hd
    rw [comp_apply, comp_apply, ← hb]
    exact LinearMap.congr_fun hy b
  · intro h d hd
    by_contra hnot
    -- Separate `A (E d)` from `range (A P)` by a functional.
    have hmem : A (E d) ∉ range (A ∘ₗ P) := fun ⟨b, hb⟩ => hnot ⟨b, hb⟩
    obtain ⟨y, hyd, hy⟩ := exists_dual_map_eq_bot_of_notMem hmem inferInstance
    have hyP : y ∘ₗ A ∘ₗ P = 0 := LinearMap.ext fun b =>
      (Submodule.mem_bot B).mp (hy ▸ mem_map_of_mem (mem_range_self (A ∘ₗ P) b))
    obtain ⟨c, hc⟩ := h y hyP
    exact hyd (by simpa [hd] using LinearMap.congr_fun hc d)

end Field

end PQZcash.Hinoki.ZK

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.FieldSimp
public import PQZcash.Hinoki.ZK.Covers
public import PQZcash.Hinoki.ZK.Fold

@[expose] public section

/-!
# Peeling: from a filtration of the view to coverage

`Covers ℓ E P A` holds when every functional in the row space of `A` that is free of pads reads a
multiple of the claim from the data (`covers_iff_dual`). This file proves that from a filtration
of the row space, one fold depth at a time. It is the part of the coverage argument of
`notes/coverage.md` that does not depend on where the pads sit.

## The argument

Functionals of the committed word are sorted by the depth at which they stop factoring through
the folds. `R t` holds those still alive at depth `t`. A functional is *pad-free* if it vanishes
on `range P`. At depth `t` there is a space `Y t` of pad vectors. A pad-free functional vanishes
on it, and the layout must show that a functional of `R t` that vanishes on `Y t` lies in
`R (t + 1)`, up to a multiple of the extended claim `ℓ'`.

* `peeling` (the note's Theorem P): under that hypothesis at every depth, every pad-free
  functional of `R 0` is a multiple of `ℓ'` plus a functional that vanishes on `range E ⊔ range P`.
* `covers_of_peeling_capstone`: so the pads cover the data.
* `peel_step` and `peel_fold` (the note's Lemma T) supply the hypothesis at one depth. If `Y` is
  killed by the next fold, a combination of functionals `[g i; ψ i]` vanishes on `Y` exactly when
  every `g i` is a multiple of `(1 + x, x)`. Then it factors through the next fold.

## Named assumptions

Lemma T needs `x ≠ 0` for the challenge of the next fold, and that the upper functionals `ψ i`
are linearly independent on the even halves of `Y`. Both are hypotheses here. The layout and the
public coins must supply them.
-/

namespace PQZcash.Hinoki.ZK.Peel

open LinearMap Module Submodule Fold

/-! ## Functionals at one depth -/

section Bracket

variable {B V M ι : Type*} [CommRing B] [AddCommGroup V] [Module B V] [AddCommGroup M]
  [Module B M]

/-- The functional `[g; ψ]` on the unfolded space `V`: fold with `F`, then read the pair through
`g ⊗ ψ`. With `F` the fold by the first `t` challenges this is the note's `[g; ψ]_t`, the
tensor of `(1 + x b, x b)` for `b < t`, of `g`, and of `ψ`. -/
def bracket (F : V →ₗ[B] (Fin 2 → M)) (g : Fin 2 → B) (ψ : Dual B M) : Dual B V :=
  pairDual g ψ ∘ₗ F

/-- `[g; ψ]`, unfolded: `y ↦ g 0 * ψ (F y 0) + g 1 * ψ (F y 1)`. -/
theorem bracket_apply (F : V →ₗ[B] (Fin 2 → M)) (g : Fin 2 → B) (ψ : Dual B M) (y : V) :
    bracket F g ψ y = g 0 * ψ (F y 0) + g 1 * ψ (F y 1) := rfl

/-- The even halves of the folded vectors of `Y`. Lemma T asks for independence on this space. -/
def evenSlice (F : V →ₗ[B] (Fin 2 → M)) (Y : Submodule B V) : Submodule B M :=
  Y.map (LinearMap.proj 0 ∘ₗ F)

/-- `u` is in the even slice when it is the even half of the fold of some `y ∈ Y`. -/
theorem mem_evenSlice {F : V →ₗ[B] (Fin 2 → M)} {Y : Submodule B V} {u : M} :
    u ∈ evenSlice F Y ↔ ∃ y ∈ Y, F y 0 = u := Iff.rfl

end Bracket

/-! ## One peeling step -/

section Step

variable {B V M ι : Type*} [Field B] [AddCommGroup V] [Module B V] [AddCommGroup M] [Module B M]

/-- **One peeling step, on the even halves.** Let `x ≠ 0`, `κ = (1 + x) / x`, and let the
functionals `ψ i` be linearly independent on `U`. Then `∑ i, (g i 0 * ψ i u + g i 1 * ψ i (κ • u))`
vanishes for all `u ∈ U` exactly when `x * g i 0 + (1 + x) * g i 1 = 0` for every `i`, which is
`skew x (g i) = 0`. This holds in every characteristic. -/
theorem peel_step [Fintype ι] {x : B} (hx : x ≠ 0) (U : Submodule B M) (ψ : ι → Dual B M)
    (hψ : LinearIndependent B fun i => (ψ i).domRestrict U) (g : ι → Fin 2 → B) :
    (∀ u ∈ U, ∑ i, (g i 0 * ψ i u + g i 1 * ψ i (((1 + x) / x) • u)) = 0) ↔
      ∀ i, skew x (g i) = 0 := by
  -- Each summand is `ψ i u` times `skew x (g i) / x`.
  have key (u : M) : ∑ i, (g i 0 * ψ i u + g i 1 * ψ i (((1 + x) / x) • u)) =
      ∑ i, (skew x (g i) / x) * ψ i u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, skew]
    field_simp
  constructor
  · intro h i
    have hzero : ∑ i, (skew x (g i) / x) • (ψ i).domRestrict U = 0 := by
      refine LinearMap.ext fun u => ?_
      rw [LinearMap.sum_apply]
      exact (key u).symm.trans (h u u.2)
    exact (div_eq_zero_iff.mp (Fintype.linearIndependent_iff.mp hψ _ hzero i)).resolve_right hx
  · intro h u _
    rw [key]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_div, zero_mul]

/-- Independence on a slice passes to every larger slice. So it is enough to check the `ψ i` on
a coordinate space inside the even halves. -/
theorem linearIndependent_domRestrict_mono {U U' : Submodule B M} (h : U' ≤ U)
    {ψ : ι → Dual B M} (hψ : LinearIndependent B fun i => (ψ i).domRestrict U') :
    LinearIndependent B fun i => (ψ i).domRestrict U :=
  LinearIndependent.of_comp (LinearMap.lcomp B B (Submodule.inclusion h)) hψ

/-- A pair that folds to zero has odd half `κ` times its even half, `κ = (1 + x) / x`. -/
theorem snd_eq_of_foldPair_eq_zero [CharP B 2] {x : B} (hx : x ≠ 0) {v : Fin 2 → M}
    (hv : foldPair x v = 0) : v 1 = ((1 + x) / x) • v 0 := by
  have h : x • v 1 = (1 + x) • v 0 := by
    rw [foldPair_apply] at hv
    rw [eq_neg_of_add_eq_zero_right hv, ← neg_smul, CharTwo.neg_eq]
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hx, one_smul]

/-- **One peeling step (the note's Lemma T).** Let `x ≠ 0`, let `Y` be killed by `F` followed by
the fold with `x`, and let the `ψ i` be linearly independent on the even halves of `F Y`. Then
`∑ i, [g i; ψ i]` vanishes on `Y` exactly when `skew x (g i) = 0` for every `i`, that is when
every `g i` is a multiple of `(1 + x, x)`. -/
theorem peel_fold [Fintype ι] [CharP B 2] {x : B} (hx : x ≠ 0) (F : V →ₗ[B] (Fin 2 → M))
    (Y : Submodule B V) (hY : Y ≤ ker (foldPair x ∘ₗ F)) (ψ : ι → Dual B M)
    (hψ : LinearIndependent B fun i => (ψ i).domRestrict (evenSlice F Y)) (g : ι → Fin 2 → B) :
    (∀ y ∈ Y, (∑ i, bracket F (g i) (ψ i)) y = 0) ↔ ∀ i, skew x (g i) = 0 := by
  rw [← peel_step hx (evenSlice F Y) ψ hψ g]
  -- On `Y` the folded pair is `(u, κ u)`.
  have hval : ∀ y ∈ Y, (∑ i, bracket F (g i) (ψ i)) y =
      ∑ i, (g i 0 * ψ i (F y 0) + g i 1 * ψ i (((1 + x) / x) • F y 0)) := fun y hy => by
    rw [← snd_eq_of_foldPair_eq_zero hx (mem_ker.mp (hY hy)), LinearMap.sum_apply]
    rfl
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact (hval y hy).symm.trans (h y hy)
  · intro h y hy
    exact (hval y hy).trans (h _ ⟨y, hy, rfl⟩)

end Step

/-! ## The filtration -/

section Peeling

variable {B Data Pads Words Obs Pins Rest : Type*}
  [AddCommGroup Data] [AddCommGroup Pads] [AddCommGroup Words] [AddCommGroup Obs]
  [AddCommGroup Pins] [AddCommGroup Rest]

section CommRing

variable [CommRing B] [Module B Data] [Module B Pads] [Module B Words]
  {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words}

/-- **Strict peeling (the note's Theorem P).** Let `R 0, …, R n` be spaces of functionals of the
word, `S` a space of pad-free functionals, and `Y t ≤ range P` spaces of pad vectors. Suppose a
functional of `R t` that vanishes on `Y t` lies in `R (t + 1) ⊔ S`, for every `t < n`, and `R n`
vanishes on `range E ⊔ range P`. Then every pad-free functional of `R 0` lies in `S` plus the
functionals that vanish on `range E ⊔ range P`.

The `R t` need not be nested and `S` need not lie in `R 0`. With `Y t = range P` the hypothesis at
`t` is about pad-free functionals only. -/
theorem peeling (n : ℕ) (R : ℕ → Submodule B (Dual B Words)) (S : Submodule B (Dual B Words))
    (Y : ℕ → Submodule B Words) (hS : S ≤ (range P).dualAnnihilator)
    (hY : ∀ t < n, Y t ≤ range P)
    (hstep : ∀ t < n, R t ⊓ (Y t).dualAnnihilator ≤ R (t + 1) ⊔ S)
    (hlast : R n ≤ (range E ⊔ range P).dualAnnihilator) :
    R 0 ⊓ (range P).dualAnnihilator ≤ S ⊔ (range E ⊔ range P).dualAnnihilator := by
  -- Downward induction on the depth `t = n - d`.
  have main : ∀ d t, t + d = n →
      R t ⊓ (range P).dualAnnihilator ≤ S ⊔ (range E ⊔ range P).dualAnnihilator := by
    intro d
    induction d with
    | zero =>
      rintro t rfl
      exact inf_le_left.trans (hlast.trans le_sup_right)
    | succ d ih =>
      rintro t ht φ ⟨hφR, hφP⟩
      have htn : t < n := by omega
      -- `φ` vanishes on `Y t`, so it splits as `φ' + s` with `φ'` one stage further.
      obtain ⟨φ', hφ', s, hs, rfl⟩ :=
        mem_sup.mp (hstep t htn ⟨hφR, dualAnnihilator_anti (hY t htn) hφP⟩)
      have hφ'P : φ' ∈ (range P).dualAnnihilator := by
        have := sub_mem hφP (hS hs)
        rwa [add_sub_cancel_right] at this
      exact add_mem (ih (t + 1) (by omega) ⟨hφ', hφ'P⟩) (mem_sup_left hs)
  exact main n 0 (zero_add n)

end CommRing

section Field

variable [Field B] [Module B Data] [Module B Pads] [Module B Words] [Module B Obs]
  [Module B Pins] [Module B Rest]
  {ℓ : Data →ₗ[B] B} {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words}

/-- **Coverage from peeling.** Let `ℓ'` extend the claim to the word and be pad-free:
`ℓ' ∘ E = ℓ` and `ℓ' ∘ P = 0`. Let the stages `R t` and the pad spaces `Y t ≤ range P` satisfy
the hypotheses of `peeling` with `S` the multiples of `ℓ'`, and let `R 0` contain the row space
of `A`. Then the pads cover the data, `Covers ℓ E P A`.

There is no condition on `ℓ`, on dimensions, or on `ℓ'` being in the row space.

Named assumptions: `hE`, `hP` (the extended claim), `hA` (the rows of `A` are in `R 0`), `hY`
(the `Y t` are pad vectors), `hstep` (one depth, up to a multiple of `ℓ'`), `hlast` (the last
stage vanishes on `range E ⊔ range P`). -/
theorem covers_of_peeling_capstone {A : Words →ₗ[B] Obs} (ℓ' : Dual B Words)
    (hE : ℓ' ∘ₗ E = ℓ) (hP : ℓ' ∘ₗ P = 0) (n : ℕ) (R : ℕ → Submodule B (Dual B Words))
    (Y : ℕ → Submodule B Words) (hA : range A.dualMap ≤ R 0) (hY : ∀ t < n, Y t ≤ range P)
    (hstep : ∀ t < n, R t ⊓ (Y t).dualAnnihilator ≤ R (t + 1) ⊔ span B {ℓ'})
    (hlast : R n ≤ (range E ⊔ range P).dualAnnihilator) : Covers ℓ E P A := by
  have hS : span B {ℓ'} ≤ (range P).dualAnnihilator := by
    rw [span_le, Set.singleton_subset_iff]
    refine (mem_dualAnnihilator _).mpr ?_
    rintro _ ⟨p, rfl⟩
    exact LinearMap.congr_fun hP p
  have hpeel := peeling (E := E) n R (span B {ℓ'}) Y hS hY hstep hlast
  refine covers_iff_dual.mpr fun y hy => ?_
  -- `y ∘ A` is a pad-free functional of the row space.
  have hmem : y ∘ₗ A ∈ R 0 ⊓ (range P).dualAnnihilator := by
    refine ⟨hA ⟨y, rfl⟩, (mem_dualAnnihilator _).mpr ?_⟩
    rintro _ ⟨p, rfl⟩
    exact LinearMap.congr_fun hy p
  obtain ⟨s, hs, φ₀, hφ₀, hsum⟩ := mem_sup.mp (hpeel hmem)
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hs
  refine ⟨c, LinearMap.ext fun d => ?_⟩
  have h0 : φ₀ (E d) = 0 :=
    (mem_dualAnnihilator _).mp hφ₀ _ (mem_sup_left (mem_range_self E d))
  have := LinearMap.congr_fun hsum (E d)
  rw [LinearMap.add_apply, h0, add_zero, LinearMap.smul_apply] at this
  subst hE
  exact this.symm

/-- The row space of a pair of observations is the sum of the two row spaces. -/
theorem range_dualMap_prod (J : Words →ₗ[B] Pins) (L : Words →ₗ[B] Rest) :
    range (J.prod L).dualMap = range J.dualMap ⊔ range L.dualMap := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    refine mem_sup.mpr ⟨_, ⟨y ∘ₗ LinearMap.inl B Pins Rest, rfl⟩, _,
      ⟨y ∘ₗ LinearMap.inr B Pins Rest, rfl⟩, LinearMap.ext fun w => ?_⟩
    change y (J w, 0) + y (0, L w) = y (J w, L w)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨y ∘ₗ LinearMap.fst B Pins Rest, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨y ∘ₗ LinearMap.snd B Pins Rest, rfl⟩

/-- The row space of finitely many observations `rows i` is their span. -/
theorem range_dualMap_pi {ι : Type*} [Finite ι] (rows : ι → Dual B Words) :
    range (LinearMap.pi rows).dualMap = span B (Set.range rows) := by
  classical
  have := Fintype.ofFinite ι
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    have : (LinearMap.pi rows).dualMap y = ∑ i, y (Pi.single i 1) • rows i := by
      refine LinearMap.ext fun w => ?_
      rw [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ y, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, LinearMap.pi_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [this]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨LinearMap.proj i, rfl⟩

/-- `covers_of_peeling_capstone` for the pins `J` and the later disclosures `L` of an opening
layout, `A = J.prod L`; same hypotheses, with the rows of `J` and of `L` in `R 0`. -/
theorem covers_prod_of_peeling {J : Words →ₗ[B] Pins} {L : Words →ₗ[B] Rest}
    (ℓ' : Dual B Words) (hE : ℓ' ∘ₗ E = ℓ) (hP : ℓ' ∘ₗ P = 0) (n : ℕ)
    (R : ℕ → Submodule B (Dual B Words)) (Y : ℕ → Submodule B Words)
    (hJ : range J.dualMap ≤ R 0) (hL : range L.dualMap ≤ R 0) (hY : ∀ t < n, Y t ≤ range P)
    (hstep : ∀ t < n, R t ⊓ (Y t).dualAnnihilator ≤ R (t + 1) ⊔ span B {ℓ'})
    (hlast : R n ≤ (range E ⊔ range P).dualAnnihilator) : Covers ℓ E P (J.prod L) :=
  covers_of_peeling_capstone ℓ' hE hP n R Y
    ((range_dualMap_prod J L).le.trans (sup_le hJ hL)) hY hstep hlast

end Field

end Peeling

end PQZcash.Hinoki.ZK.Peel

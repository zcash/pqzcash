module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import PQZcash.Hinoki.ZK.GoodProbLevelStep

@[expose] public section

/-!
# The part of `Level.Good` without a coin, from two independence conditions

`GoodProb.CoinFree N ρ S` asks, at every round of a level, that the opened lanes of the columns
`ρ` and the distinct upper functionals of the singles carried so far are linearly independent
on the tables with entries in `N`. This file proves it from two conditions that do not mention
tables: the columns and the distinct value functionals of the singles are independent on `N`, and
for each value functional the lane weights of the singles that have it are independent. It is
deterministic, and it is part of the completeness of the retry policy. It says nothing about
hiding.

## Objects

* `tensFn u ψ`: the functional of a table that reads lane `lam` with `ψ` and the weight
  `u lam`. An opened lane and the functional of a tensor point are of this form.
* `weightSet S ψ`: the lane weights of the upper functionals of the singles of `S` whose value
  functional is `ψ`.
* `WeightsIndep S`: at every round, each `weightSet` of the singles without their lower bits
  is linearly independent.

## Results

* `linearIndependent_tensorFam`: if `v` is linearly independent and, for each `x`, the
  vectors `w x` of weights are, then the functions `lam ↦ w x j lam • v x` are.
* `round_indep`: one round of `CoinFree`.
* `coinFree_of_indep`: `CoinFree N ρ S` when the columns and a set `T` of functionals that
  contains the values of `S` are independent on `N`, and `WeightsIndep S` holds.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle LinearMap Module Fold Peel Level GoodProb NovelRows

/-! ## Families of weighted vectors -/

/-- A family whose image under `D` is linearly independent stays so when it is indexed by a
set inside its range. -/
theorem linearIndependent_subtype_of_subset_range {K V W J : Type*} [Field K]
    [AddCommGroup W] [Module K W] (D : V → W) (g : J → V) {s : Set V} (hs : s ⊆ Set.range g)
    (h : LinearIndependent K fun j => D (g j)) : LinearIndependent K fun ψ : ↥s => D ψ := by
  choose sec hsec using fun ψ : ↥s => hs ψ.2
  have hinj : Function.Injective sec := fun a b e =>
    Subtype.ext (by rw [← hsec a, ← hsec b, e])
  have h1 := h.comp sec hinj
  convert h1 using 1
  funext ψ
  simp only [Function.comp_apply, hsec]

section Tensor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The linear map that sends `single x u` to the function `lam ↦ u lam • v x`. -/
noncomputable def tensorMap {X Λ : Type*} (v : X → V) : (X →₀ (Λ → K)) →ₗ[K] (Λ → V) :=
  LinearMap.pi fun lam =>
    Finsupp.linearCombination K v ∘ₗ Finsupp.mapRange.linearMap (LinearMap.proj lam)

/-- `tensorMap v` sends `single x u` to the function `lam ↦ u lam • v x`. This identifies the image
of the independent family `Finsupp.single x (w x j)` in `linearIndependent_tensorFam` with the
weighted copies. -/
theorem tensorMap_single {X Λ : Type*} (v : X → V) (x : X) (u : Λ → K) (lam : Λ) :
    tensorMap (K := K) v (Finsupp.single x u) lam = u lam • v x := by
  simp [tensorMap]

/-- `tensorMap v` is injective when `v` is linearly independent. -/
theorem ker_tensorMap {X Λ : Type*} {v : X → V} (hv : LinearIndependent K v) :
    LinearMap.ker (tensorMap (K := K) (Λ := Λ) v) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun f hf => ?_
  ext x lam
  have h1 := congrFun hf lam
  simp only [tensorMap, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply] at h1
  have h2 := DFunLike.congr_fun (linearIndependent_iff.mp hv _ h1) x
  simpa using h2

/-- **Weighted copies of independent vectors are independent.** Let `v` be linearly
independent and, for each `x`, let the vectors `w x` of weights be linearly independent. Then
the functions `lam ↦ w x j lam • v x`, over all `x` and `j`, are linearly independent. -/
theorem linearIndependent_tensorFam {X Λ : Type*} {φ : X → Type*} (v : X → V)
    (hv : LinearIndependent K v) (w : ∀ x, φ x → Λ → K)
    (hw : ∀ x, LinearIndependent K (w x)) :
    LinearIndependent K fun ix : Σ x, φ x => fun lam : Λ => w ix.1 ix.2 lam • v ix.1 := by
  have h := (Finsupp.linearIndependent_single w hw).map' (tensorMap v) (ker_tensorMap hv)
  convert h using 1
  funext ix
  funext lam
  rw [Function.comp_apply, tensorMap_single]

end Tensor

/-! ## Functionals of a table with given lane weights -/

section TensFn

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The functional of a table that reads lane `lam` with `ψ` and the weight `u lam`. -/
def tensFn {L : ℕ} (u : (Fin L → Fin 2) → K) (ψ : Dual K M) : Dual K (Tab L M) :=
  ∑ lam, u lam • openColumn ψ lam

/-- `tensFn u ψ` reads a table `T` as `Σ_lam u lam * ψ (T lam)`. The unfolding behind
`tens_eq_tensFn`, `openColumn_eq_tensFn` and `tensFn_laneIn`. -/
theorem tensFn_apply {L : ℕ} (u : (Fin L → Fin 2) → K) (ψ : Dual K M) (T : Tab L M) :
    tensFn u ψ T = ∑ lam, u lam * ψ (T lam) := by
  simp [tensFn, openColumn]

/-- The functional of a tensor point has the lane weights `laneWeight`. -/
theorem tens_eq_tensFn {L : ℕ} (a : Fin L → K) (ψ : Dual K M) :
    tens a ψ = tensFn (laneWeight a) ψ :=
  LinearMap.ext fun T => by rw [tens_apply, tensFn_apply]

/-- An opened lane has the weight `1` on its lane and `0` on the others. -/
theorem openColumn_eq_tensFn {L : ℕ} (ρ : Dual K M) (lam : Fin L → Fin 2) :
    openColumn ρ lam = tensFn (Pi.single lam 1) ρ :=
  LinearMap.ext fun T => by
    rw [tensFn_apply, Finset.sum_eq_single lam (fun mu _ h => by simp [Pi.single_eq_of_ne h])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
    rfl

/-- A vector of `N` as the table with that vector on lane `lam` and zero on the others. -/
def laneIn (N : Submodule K M) (L : ℕ) (lam : Fin L → Fin 2) : ↥N →ₗ[K] ↥(cube N L) :=
  ((LinearMap.single K (fun _ : Fin L → Fin 2 => M) lam).comp N.subtype).codRestrict (cube N L)
    fun u => by
      refine Submodule.mem_pi.mpr fun mu _ => ?_
      by_cases h : mu = lam
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]

/-- On the table that holds `n` on lane `lam` and zero elsewhere, `tensFn u ψ` is `u lam * ψ n`:
only the weight of that lane survives. This is the lane-by-lane reading behind `laneParts_tensFn`,
also used by `stage_zero` in `CoinFreeDegreeStep.lean`. -/
theorem tensFn_laneIn (N : Submodule K M) {L : ℕ} (u : (Fin L → Fin 2) → K) (ψ : Dual K M)
    (lam : Fin L → Fin 2) (n : ↥N) :
    tensFn u ψ (laneIn N L lam n : Tab L M) = u lam * ψ n := by
  rw [tensFn_apply, Finset.sum_eq_single lam (fun mu _ h => ?_)
    (fun h => absurd (Finset.mem_univ _) h)]
  · simp [laneIn]
  · simp [laneIn, Pi.single_eq_of_ne h]

/-- A functional of the tables with entries in `N`, lane by lane. -/
def laneParts (N : Submodule K M) (L : ℕ) :
    Dual K ↥(cube N L) →ₗ[K] ((Fin L → Fin 2) → Dual K ↥N) :=
  LinearMap.pi fun lam => (laneIn N L lam).dualMap

/-- Read lane by lane, the functional `tensFn u ψ` on the tables with entries in `N` is the family
`lam ↦ u lam • ψ` restricted to `N`. This puts the functionals of `round_indep` in the form of
`linearIndependent_tensorFam`; `CoinFreeTier2.lean` uses it the same way. -/
theorem laneParts_tensFn (N : Submodule K M) {L : ℕ} (u : (Fin L → Fin 2) → K)
    (ψ : Dual K M) :
    laneParts N L ((tensFn u ψ).domRestrict (cube N L)) = fun lam => u lam • ψ.domRestrict N := by
  funext lam
  refine LinearMap.ext fun n => ?_
  simp only [laneParts, LinearMap.pi_apply, LinearMap.dualMap_apply, LinearMap.domRestrict_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact tensFn_laneIn N u ψ lam n

end TensFn

/-! ## One round -/

section Round

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The lane weights of the upper functionals of the singles of `S` whose value functional is
`ψ`. Equal weights are one element. -/
def weightSet {L : ℕ} (S : Set (Point K M (L + 1))) (ψ : Dual K M) :
    Set ((Fin L → Fin 2) → K) :=
  {u | ∃ p ∈ S, p.2 = ψ ∧ laneWeight (Fin.tail p.1) = u}

/-- More singles give more lane weights: `weightSet` is monotone in the set of singles. The step of
`WeightsIndep.mono`. -/
theorem weightSet_mono {L : ℕ} {S S' : Set (Point K M (L + 1))} (h : S ⊆ S') (ψ : Dual K M) :
    weightSet S ψ ⊆ weightSet S' ψ :=
  fun _ ⟨p, hp, h1, h2⟩ => ⟨p, h hp, h1, h2⟩

/-- **One round of the part without a coin.** Let the columns `ρ` and the functionals of a set
`T` be linearly independent on `N`, let `T` contain the value functionals of the singles `S`,
and for each `ψ` let the lane weights `weightSet S ψ` be linearly independent. Then the opened
lanes and the upper functionals of `S` are linearly independent on the tables with entries in
`N`. -/
theorem round_indep (N : Submodule K M) (ρ : ι → Dual K M) {L : ℕ}
    (S : Set (Point K M (L + 1))) (T : Set (Dual K M)) (hT : Prod.snd '' S ⊆ T)
    (hv : LinearIndependent K fun x : ι ⊕ ↥T =>
      (Sum.elim ρ (fun ψ : ↥T => (ψ : Dual K M)) x).domRestrict N)
    (hw : ∀ ψ : Dual K M,
      LinearIndependent K fun u : ↥(weightSet S ψ) => (u : (Fin L → Fin 2) → K)) :
    LinearIndependent K fun φ : ↥(fixedUppers ρ S) =>
      (φ : Dual K (Tab L M)).domRestrict (cube N L) := by
  classical
  let val : ι ⊕ ↥T → Dual K M := Sum.elim ρ fun ψ : ↥T => (ψ : Dual K M)
  let W : ι ⊕ ↥T → Set ((Fin L → Fin 2) → K) :=
    Sum.elim (fun _ => Set.range fun lam : Fin L → Fin 2 => (Pi.single lam 1 : _ → K))
      fun ψ => weightSet S (ψ : Dual K M)
  have hW : ∀ x, LinearIndependent K fun u : ↥(W x) => (u : (Fin L → Fin 2) → K) := by
    rintro (i | ψ)
    · exact (Pi.linearIndependent_single_one (Fin L → Fin 2) K).linearIndepOn_id
    · exact hw ψ
  have h1 := linearIndependent_tensorFam (fun x => (val x).domRestrict N) hv
    (fun x (u : ↥(W x)) => (u : (Fin L → Fin 2) → K)) hW
  let g : (Σ x, ↥(W x)) → Dual K (Tab L M) := fun ix => tensFn (ix.2 : (Fin L → Fin 2) → K)
    (val ix.1)
  have h2 : LinearIndependent K fun ix => (g ix).domRestrict (cube N L) := by
    refine LinearIndependent.of_comp (laneParts N L) ?_
    convert h1 using 1
    funext ix
    exact laneParts_tensFn N _ _
  refine linearIndependent_subtype_of_subset_range
    (fun φ : Dual K (Tab L M) => φ.domRestrict (cube N L)) g ?_ h2
  rintro φ (⟨⟨i, lam⟩, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact ⟨⟨.inl i, ⟨Pi.single lam 1, lam, rfl⟩⟩, (openColumn_eq_tensFn (ρ i) lam).symm⟩
  · exact ⟨⟨.inr ⟨p.2, hT ⟨p, hp, rfl⟩⟩, ⟨laneWeight (Fin.tail p.1), p, hp, rfl, rfl⟩⟩,
      (tens_eq_tensFn (Fin.tail p.1) p.2).symm⟩

end Round

/-! ## All rounds -/

section Rounds

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- At every round, the lane weights of the singles with one value functional are linearly
independent. The singles of the next round are among those of this round without their lowest
bit. -/
def WeightsIndep : {L : ℕ} → Set (Point K M L) → Prop
  | 0, _ => True
  | L + 1, S =>
      (∀ ψ : Dual K M,
        LinearIndependent K fun u : ↥(weightSet S ψ) => (u : (Fin L → Fin 2) → K)) ∧
        WeightsIndep (tailPt '' S)

/-- `WeightsIndep` passes to a subset of the singles, since a subfamily of an independent family is
independent. `coinFree_of_indep` uses it to go from `tailPt '' S` to the singles `carryFixed S`
carried to the next round. -/
theorem WeightsIndep.mono : ∀ {L : ℕ} {S S' : Set (Point K M L)}, S ⊆ S' → WeightsIndep S' →
    WeightsIndep S
  | 0, _, _, _, _ => trivial
  | L + 1, S, S', h, hw => by
    rw [WeightsIndep] at hw ⊢
    refine ⟨fun ψ => ?_, WeightsIndep.mono (Set.image_mono h) hw.2⟩
    have hsub := weightSet_mono h ψ
    exact (hw.1 ψ).comp (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- The singles carried to the next round, `carryFixed S`, are among the singles of `S` without
their lowest bit. This lets the recursion of `coinFree_of_indep` reuse `WeightsIndep` and the
hypothesis on `T`; `CoinFreeDegree.lean` uses it the same way. -/
theorem carryFixed_subset {L : ℕ} (S : Set (Point K M (L + 1))) :
    carryFixed S ⊆ tailPt '' S :=
  Set.image_mono fun _ hp => hp.1

/-- **The part of `Level.Good` without a coin, from two independence conditions.** Let the
columns `ρ` and the functionals of a set `T` be linearly independent on `N`, let `T` contain the
value functionals of the singles `S`, and let `WeightsIndep S` hold. Then `CoinFree N ρ S`. -/
theorem coinFree_of_indep (N : Submodule K M) (ρ : ι → Dual K M) (T : Set (Dual K M))
    (hv : LinearIndependent K fun x : ι ⊕ ↥T =>
      (Sum.elim ρ (fun ψ : ↥T => (ψ : Dual K M)) x).domRestrict N) :
    ∀ {L : ℕ} (S : Set (Point K M L)), Prod.snd '' S ⊆ T → WeightsIndep S → CoinFree N ρ S
  | 0, _, _, _ => trivial
  | L + 1, S, hT, hw => by
    rw [WeightsIndep] at hw
    rw [CoinFree]
    refine ⟨round_indep N ρ S T hT hv hw.1,
      coinFree_of_indep N ρ T hv (carryFixed S) ?_ (hw.2.mono (carryFixed_subset S))⟩
    rintro ψ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := carryFixed_subset S hq
    exact hT ⟨p, hp, rfl⟩

end Rounds

end PQZcash.Hinoki.ZK.CoinFreeBound

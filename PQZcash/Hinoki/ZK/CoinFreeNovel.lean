module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import PQZcash.Hinoki.ZK.CoinFreeTensor
public import PQZcash.Hinoki.ZK.GoodProbLevelNovel

@[expose] public section

/-!
# The part of `Level.Good` without a coin, for the novel basis: one closed position

For the novel basis, the part of `Level.Good` at level 1 that reads no field coin
(`GoodProb.CoinFree`) can only fail when one opened position of level 1 is closed over the
others: its column lies in the span of the other opened columns and of the values of the opened
positions of level 0. At most as many positions are closed over a given set as there are opened
positions of level 0. Both statements are deterministic, hold for every basis that is linearly
independent over `ZMod 2`, and are part of the completeness of the retry policy. They say
nothing about hiding. `CoinFreeBound.lean` turns them into a probability.

The conjecture `Prune.CoinFreeIndepPruned` is not proved here and is not used.

## Objects

* `twistBasis β k`: the basis `j ↦ Shat β k (β (k + j))`. The values `X_(2^k i)(y)` in the
  basis `β` are the values `X_i(Shat β k y)` in this basis (`Novel.eval_Xpoly_two_pow_mul`).
* `columnAt β N j`: the column of level 1 at position `j`, restricted to `N`.
* `valSet β m L p₀`: the value functionals of the singles at the field elements `p₀`.
* `Closed β N L p₀ Q j`: the column at `j` lies in the span, on `N`, of the columns at `Q` and of
  the values `valSet β m L p₀`.

## Results

* `linearIndependent_twistBasis`: the twisted basis is linearly independent over `ZMod 2`.
* `weightsIndep_shiftPoint`: the lane weights of the points `shiftPoint β s L m y` with one
  value functional are linearly independent, at every round.
* `linearIndependent_evalFun_domRestrict`: the evaluation functionals of at most `d` distinct
  points are linearly independent on `N`, when `N` contains the vectors supported on the first
  `d` coordinates.
* `card_closed_le`: at most `q₀` positions outside `Q` are closed over `Q`, when
  `|Q| + q₀ < d`.
* `exists_closed_of_not_coinFree`: if `CoinFree` fails at the opened positions `s`, some
  position of `s` is closed over the others.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeBound

open PQZcash.Oracle LinearMap Module Polynomial Fold Peel Level Disclosures Novel NovelRows
  NovelCoins GoodProb

/-! ## Two facts of linear algebra -/

/-- Vectors with a dual family of functionals are linearly independent. -/
theorem linearIndependent_of_dualFamily {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq κ] (v : κ → V) (f : κ → Dual K V)
    (h : ∀ i j, f j (v i) = if i = j then 1 else 0) : LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h1 := congrArg (f j) hg
  simp only [map_sum, map_smul, h, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    hj, ite_true, map_zero] at h1
  exact h1

/-- If the span of a finite family meets a submodule `U` outside zero, one vector of the family
lies in the span of the others and `U`. -/
theorem exists_mem_span_of_not_disjoint {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (a : ι → V) (U : Submodule K V)
    (h : ¬ Disjoint (Submodule.span K (Set.range a)) U) :
    ∃ j, a j ∈ Submodule.span K (a '' {i | i ≠ j}) ⊔ U := by
  rw [Submodule.disjoint_def] at h
  push Not at h
  obtain ⟨w, hwa, hwU, hw0⟩ := h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hwa
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw0 (Finset.sum_eq_zero fun i _ => by rw [hall i, zero_smul])
  refine ⟨j, ?_⟩
  have hsplit : c j • a j = ∑ i, c i • a i - ∑ i ∈ Finset.univ.erase j, c i • a i :=
    eq_sub_of_add_eq
      (Finset.add_sum_erase Finset.univ (fun i => c i • a i) (Finset.mem_univ j))
  have hmem : c j • a j ∈ Submodule.span K (a '' {i | i ≠ j}) ⊔ U := by
    rw [hsplit]
    refine Submodule.sub_mem _ (Submodule.mem_sup_right hwU) (Submodule.mem_sup_left ?_)
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, Finset.ne_of_mem_erase hi, rfl⟩)
  have h1 := Submodule.smul_mem _ (c j)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at h1

/-! ## The twisted basis -/

section Twist

variable {B : Type*} [Field B] (β : ℕ → B) {n : ℕ}

/-- The basis `β` twisted `k` times: `j ↦ Shat β k (β (k + j))`. -/
noncomputable def twistBasis (k : ℕ) : ℕ → B := fun j => (Shat β k).eval (β (k + j))

/-- The twisted basis is linearly independent over `ZMod 2`: `Shat β k` is additive with
kernel the span of `β 0, …, β (k - 1)`. -/
theorem linearIndependent_twistBasis [CharP B 2] [Module (ZMod 2) B]
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {k r : ℕ} (hk : k < n)
    (h : k + r ≤ n) : LinearIndependent (ZMod 2) fun j : Fin r => twistBasis β k j := by
  classical
  let f : B →+ B :=
    { toFun := fun y => (Shat β k).eval y
      map_zero' := by rw [eval_Shat, eval_S_zero_point, zero_mul]
      map_add' := fun y z => by rw [eval_Shat, eval_Shat, eval_Shat, eval_S_add, add_mul] }
  let e : Fin r → Fin n := fun j => ⟨k + j, by have := j.isLt; omega⟩
  have he : Function.Injective e := fun a b hab => Fin.ext (by
    have h1 := congrArg Fin.val hab
    simp only [e] at h1
    omega)
  have hsub := hβ.comp e he
  have hdisj : Disjoint (Submodule.span (ZMod 2) (Set.range ((fun i : Fin n => β i) ∘ e)))
      (LinearMap.ker (AddMonoidHom.toZModLinearMap 2 f)) := by
    have hst : Disjoint (Set.range e) {i : Fin n | (i : ℕ) < k} := by
      rw [Set.disjoint_left]
      rintro _ ⟨j, rfl⟩ hj
      have hj' : k + (j : ℕ) < k := hj
      omega
    refine (hβ.disjoint_span_image hst).mono (le_of_eq (by rw [Set.range_comp])) ?_
    intro y hy
    have hy' : (Shat β k).eval y = 0 := LinearMap.mem_ker.mp hy
    rw [eval_Shat_eq_zero_iff β hβ hk] at hy'
    refine Submodule.span_mono ?_ hy'
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, by have := i.isLt; omega⟩, i.isLt, rfl⟩
  exact hsub.map hdisj

/-- Lemma Q for the values: `X_(2^k i)(y)` in the basis `β` is `X_i(Shat β k y)` in the
twisted basis. -/
theorem xVal_two_pow_mul [CharP B 2] [Module (ZMod 2) B]
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {k : ℕ} (hk : k < n) (i : ℕ)
    (y : B) :
    xVal β (2 ^ k * i) y = (Xpoly (twistBasis β k) i).eval ((Shat β k).eval y) :=
  (xVal_eq β _ y).trans (eval_Xpoly_two_pow_mul β (normalizer_ne_zero β hβ hk) i y)

/-- The value functional of type `0` is the plain evaluation functional `u ↦ Σ u_i X_i(y)` in
the basis `β`. `CoinFreeCantor` rewrites with it at the last round. -/
theorem typeVal_zero (m : ℕ) (y : B) : typeVal β 0 m y = evalFun β m y :=
  (typeVal_eq β 0 m y).trans (typeFun_zero β m y)

/-- A value functional of type `k` is an evaluation functional of the twisted basis. -/
theorem typeVal_eq_evalFun_twist [CharP B 2] [Module (ZMod 2) B]
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {k : ℕ} (hk : k < n) (m : ℕ)
    (y : B) : typeVal β k m y = evalFun (twistBasis β k) m ((Shat β k).eval y) :=
  LinearMap.ext fun u => by
    simp [typeVal, xVal_two_pow_mul β hβ hk]

/-- The value functional of type `k` reads the basis vector `i` as `X_(2^k i)(y)`. -/
theorem typeVal_single (k : ℕ) {m : ℕ} (y : B) (i : Fin m) :
    typeVal β k m y (Pi.single i 1) = xVal β (2 ^ k * i) y := by
  simp [typeVal, Pi.single_apply]

/-- Dropping the lowest lane bit of `shiftPoint β s (L + 1) m y` gives the point one shift up,
`shiftPoint β (s + 1) L m y`. This is the recursion step of `weightsIndep_shiftPoint`. -/
theorem tailPt_shiftPoint (s L m : ℕ) (y : B) :
    tailPt (shiftPoint β s (L + 1) m y) = shiftPoint β (s + 1) L m y := by
  refine Prod.ext (funext fun b => ?_) ?_
  · change shatVal β (s + (b.succ : ℕ)) y = shatVal β (s + 1 + b) y
    rw [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]
  · change typeVal β (s + (L + 1)) m y = typeVal β (s + 1 + L) m y
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- **The lane weights of the points with one value functional are linearly independent.**
The value functional of `shiftPoint β s (L + 1) m y` fixes `Shat β (s + L + 1) y`, so at most
`2 ^ L` values of `Shat β (s + 1) y` occur, and the weights are the values of the first `2 ^ L`
polynomials of the twisted basis at them. -/
theorem linearIndependent_weightSet_shiftPoint [CharP B 2] [Module (ZMod 2) B]
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {m : ℕ} (hm : 1 < m) (L s : ℕ)
    (Y : Set B) (h : s + (L + 1) < n) (ψ : Dual B (Fin m → B)) :
    LinearIndependent B fun u : ↥(weightSet (shiftPoint β s (L + 1) m '' Y) ψ) =>
      (u : (Fin L → Fin 2) → B) := by
  classical
  have hγ : LinearIndependent (ZMod 2) fun j : Fin (n - (s + 1)) => twistBasis β (s + 1) j :=
    linearIndependent_twistBasis β hβ (by omega) (by omega)
  have hL : L < n - (s + 1) := by omega
  have hex : ∀ u : ↥(weightSet (shiftPoint β s (L + 1) m '' Y) ψ), ∃ σ : B,
      (Shat (twistBasis β (s + 1)) L).eval σ = ψ (Pi.single ⟨1, hm⟩ 1) ∧
        ∀ lam, (u : (Fin L → Fin 2) → B) lam =
          (Xpoly (twistBasis β (s + 1)) (laneVal lam)).eval σ := by
    rintro ⟨u, p, ⟨y, -, rfl⟩, hψ, rfl⟩
    refine ⟨(Shat β (s + 1)).eval y, ?_, fun lam => ?_⟩
    · have e2 : 2 ^ (s + (L + 1)) * ((⟨1, hm⟩ : Fin m) : ℕ) = 2 ^ (s + 1) * 2 ^ L := by
        rw [Nat.mul_one, ← pow_add]
        congr 1
        omega
      have h1 : ψ (Pi.single ⟨1, hm⟩ 1) = xVal β (2 ^ (s + 1) * 2 ^ L) y := by
        rw [← hψ, ← e2]
        exact typeVal_single β (s + (L + 1)) y ⟨1, hm⟩
      rw [h1, xVal_two_pow_mul β hβ (by omega), Xpoly_two_pow]
    · have e : Fin.tail (fun b : Fin (L + 1) => shatVal β (s + b) y) =
          fun b : Fin L => shatVal β (s + 1 + b) y := by
        funext b
        change shatVal β (s + (b.succ : ℕ)) y = shatVal β (s + 1 + b) y
        rw [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]
      change laneWeight (Fin.tail fun b : Fin (L + 1) => shatVal β (s + b) y) lam = _
      rw [e, laneWeight_shatVal, ← xVal_eq, xVal_two_pow_mul β hβ (by omega)]
  choose σ hσc hσu using hex
  have hdeg : (Shat (twistBasis β (s + 1)) L - C (ψ (Pi.single ⟨1, hm⟩ 1))).natDegree =
      2 ^ L := by
    rw [natDegree_sub_C, natDegree_Shat _ hγ hL]
  have hne : Shat (twistBasis β (s + 1)) L - C (ψ (Pi.single ⟨1, hm⟩ 1)) ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hdeg
    exact pow_ne_zero L two_ne_zero hdeg.symm
  have hP : (Shat (twistBasis β (s + 1)) L -
      C (ψ (Pi.single ⟨1, hm⟩ 1))).roots.toFinset.card ≤ 2 ^ L :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg.le)
  have hσP : ∀ u, σ u ∈ (Shat (twistBasis β (s + 1)) L -
      C (ψ (Pi.single ⟨1, hm⟩ 1))).roots.toFinset := fun u => by
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_C, hσc, sub_self]
  have hex2 : ∀ u₀, ∃ c : Fin (2 ^ L) → B,
      ∑ i, c i * (Xpoly (twistBasis β (s + 1)) i).eval (σ u₀) = 1 ∧
        ∀ p' ∈ (Shat (twistBasis β (s + 1)) L - C (ψ (Pi.single ⟨1, hm⟩ 1))).roots.toFinset,
          p' ≠ σ u₀ → ∑ i, c i * (Xpoly (twistBasis β (s + 1)) i).eval p' = 0 :=
    fun u₀ => exists_interpolant _ hγ (Nat.pow_le_pow_right two_pos hL.le) hP (hσP u₀)
  choose c hc1 hc0 using hex2
  have hlane : ∀ lam : Fin L → Fin 2, ((finFunctionFinEquiv lam : Fin (2 ^ L)) : ℕ) =
      laneVal lam := fun lam => by
    rw [finFunctionFinEquiv_apply]
    rfl
  have hpair : ∀ u u₀ : ↥(weightSet (shiftPoint β s (L + 1) m '' Y) ψ),
      ∑ lam, c u₀ (finFunctionFinEquiv lam) * (u : (Fin L → Fin 2) → B) lam =
        ∑ i, c u₀ i * (Xpoly (twistBasis β (s + 1)) i).eval (σ u) := by
    intro u u₀
    refine Eq.trans (Finset.sum_congr rfl fun lam _ => ?_)
      (Equiv.sum_comp finFunctionFinEquiv
        fun i : Fin (2 ^ L) => c u₀ i * (Xpoly (twistBasis β (s + 1)) i).eval (σ u))
    rw [hσu u lam, hlane lam]
  refine linearIndependent_of_dualFamily _
    (fun u₀ => ∑ lam, c u₀ (finFunctionFinEquiv lam) •
      (LinearMap.proj lam : ((Fin L → Fin 2) → B) →ₗ[B] B)) fun u u₀ => ?_
  have happ : (∑ lam, c u₀ (finFunctionFinEquiv lam) •
      (LinearMap.proj lam : ((Fin L → Fin 2) → B) →ₗ[B] B)) (u : (Fin L → Fin 2) → B) =
      ∑ lam, c u₀ (finFunctionFinEquiv lam) * (u : (Fin L → Fin 2) → B) lam := by
    simp
  rw [happ, hpair]
  by_cases huu : u = u₀
  · rw [huu, hc1]
    simp
  · have h0 : ∑ i, c u₀ i * (Xpoly (twistBasis β (s + 1)) i).eval (σ u) = 0 := by
      refine hc0 u₀ (σ u) (hσP u) fun hσeq => huu (Subtype.ext (funext fun lam => ?_))
      rw [hσu u lam, hσu u₀ lam, hσeq]
    rw [h0]
    simp [huu]

/-- The lane weights of the points `shiftPoint β s L m y` with one value functional are
linearly independent at every round, when `s + L < n` and there are at least two final
words. -/
theorem weightsIndep_shiftPoint [CharP B 2] [Module (ZMod 2) B]
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {m : ℕ} (hm : 1 < m) :
    ∀ (L s : ℕ) (Y : Set B), s + L < n → WeightsIndep (shiftPoint β s L m '' Y)
  | 0, _, _, _ => trivial
  | L + 1, s, Y, h => by
    rw [WeightsIndep]
    refine ⟨fun ψ => linearIndependent_weightSet_shiftPoint β hβ hm L s Y h ψ, ?_⟩
    have e : tailPt '' (shiftPoint β s (L + 1) m '' Y) = shiftPoint β (s + 1) L m '' Y := by
      rw [Set.image_image]
      exact Set.image_congr fun y _ => tailPt_shiftPoint β s L m y
    rw [e]
    exact weightsIndep_shiftPoint hβ hm L (s + 1) Y (by omega)

end Twist

/-! ## Evaluation functionals on the vectors supported on the first coordinates -/

section Interp

variable {B : Type*} [Field B] (γ : ℕ → B) {n : ℕ}

/-- The vector with the coordinates `c` on the first `d` indices and zero on the others. -/
def lowVec {d : ℕ} (m : ℕ) (c : Fin d → B) : Fin m → B :=
  fun i => if h : (i : ℕ) < d then c ⟨i, h⟩ else 0

/-- On a vector supported on the first `d` coordinates, the evaluation functional is the
polynomial `Σ_(i<d) c_i X_i` at `y`: the zero coordinates drop out. -/
theorem evalFun_lowVec {d m : ℕ} (hd : d ≤ m) (c : Fin d → B) (y : B) :
    evalFun γ m y (lowVec m c) = ∑ i, c i * (Xpoly γ i).eval y := by
  rw [evalFun_apply]
  have h1 : ∑ i : Fin m, lowVec m c i * (Xpoly γ i).eval y =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hd), lowVec m c i * (Xpoly γ i).eval y := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    have hlt : ¬ (i : ℕ) < d := fun hlt =>
      hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [lowVec, hlt]
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [lowVec]

/-- **The evaluation functionals of at most `d` distinct points are linearly independent on
`N`**, when `N` contains every vector supported on the first `d ≤ 2 ^ n` coordinates: a
polynomial of degree below `d` interpolates. -/
theorem linearIndependent_evalFun_domRestrict [CharP B 2] [Module (ZMod 2) B]
    (hγ : LinearIndependent (ZMod 2) fun i : Fin n => γ i) {d m : ℕ} (hd : d ≤ 2 ^ n)
    (hdm : d ≤ m) (N : Submodule B (Fin m → B))
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    {ι : Type*} [Fintype ι] (σ : ι → B) (hσ : Function.Injective σ)
    (hcard : Fintype.card ι ≤ d) :
    LinearIndependent B fun a => (evalFun γ m (σ a)).domRestrict N := by
  classical
  have hP : (Finset.univ.image σ).card ≤ d :=
    Finset.card_image_le.trans (by simpa using hcard)
  have hex : ∀ j : ι, ∃ c : Fin d → B, ∑ i, c i * (Xpoly γ i).eval (σ j) = 1 ∧
      ∀ p' ∈ Finset.univ.image σ, p' ≠ σ j → ∑ i, c i * (Xpoly γ i).eval p' = 0 :=
    fun j => exists_interpolant γ hγ hd hP (Finset.mem_image_of_mem σ (Finset.mem_univ j))
  choose c hc1 hc0 using hex
  refine Level0.linearIndependent_domRestrict_of_eval N _ (fun j => lowVec m (c j))
    (fun j => hN _ fun i hi => by simp [lowVec, not_lt.mpr hi]) fun i j => ?_
  rw [evalFun_lowVec γ hdm]
  by_cases hij : i = j
  · simp [hij, hc1]
  · simp [hc0 j (σ i) (Finset.mem_image_of_mem σ (Finset.mem_univ i)) (hσ.ne hij), hij]

/-- A finite set of evaluation functionals with at most `d` elements is linearly independent
on `N`. -/
theorem linearIndependent_set_evalFun_domRestrict [CharP B 2] [Module (ZMod 2) B]
    (hγ : LinearIndependent (ZMod 2) fun i : Fin n => γ i) {d m : ℕ} (hd : d ≤ 2 ^ n)
    (hdm : d ≤ m) (N : Submodule B (Fin m → B))
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    (T : Set (Dual B (Fin m → B))) [Fintype ↥T] (hc : Fintype.card ↥T ≤ d)
    (hT : ∀ ψ ∈ T, ∃ τ : B, ψ = evalFun γ m τ) :
    LinearIndependent B fun ψ : ↥T => (ψ : Dual B (Fin m → B)).domRestrict N := by
  choose τ hτ using fun ψ : ↥T => hT ψ ψ.2
  have hinj : Function.Injective τ := fun ψ ψ' e => Subtype.ext (by rw [hτ ψ, hτ ψ', e])
  have h1 := linearIndependent_evalFun_domRestrict γ hγ hd hdm N hN τ hinj hc
  have e : (fun ψ : ↥T => (ψ : Dual B (Fin m → B)).domRestrict N) =
      fun ψ => (evalFun γ m (τ ψ)).domRestrict N := funext fun ψ => by rw [← hτ ψ]
  rw [e]
  exact h1

/-- **Few points have their evaluation functional in a span of few functionals.** If the
evaluation functionals on `N` of the distinct points `y j`, `j ∈ t`, lie in the span of fewer
than `d` functionals `w`, then `t` has at most as many elements as `w`: the functionals of
`|w| + 1 ≤ d` distinct points are linearly independent. -/
theorem card_le_of_forall_mem_span [CharP B 2] [Module (ZMod 2) B]
    (hγ : LinearIndependent (ZMod 2) fun i : Fin n => γ i) {d m : ℕ} (hd : d ≤ 2 ^ n)
    (hdm : d ≤ m) (N : Submodule B (Fin m → B))
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    {κ : Type*} [Fintype κ] (w : κ → Dual B ↥N) (hκ : Fintype.card κ < d)
    {J : Type*} (y : J → B) (hy : Function.Injective y) (t : Finset J)
    (ht : ∀ j ∈ t, (evalFun γ m (y j)).domRestrict N ∈ Submodule.span B (Set.range w)) :
    t.card ≤ Fintype.card κ := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t', ht's, ht'c⟩ := Finset.exists_subset_card_eq (s := t) (n := Fintype.card κ + 1)
    (by omega)
  have hli := linearIndependent_evalFun_domRestrict γ hγ hd hdm N hN (fun j : ↥t' => y j)
    (fun a b hab => Subtype.ext (hy hab)) (by rw [Fintype.card_coe, ht'c]; omega)
  have hsub : Set.range (fun a : ↥t' => (evalFun γ m (y a)).domRestrict N) ≤
      Submodule.span B (Set.range w) := by
    rintro _ ⟨a, rfl⟩
    exact ht a (ht's a.2)
  have h1 := linearIndependent_le_span' _ hli (Set.range w) hsub
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_coe, ht'c] at h1
  have h2 : Fintype.card ↥(Set.range w) ≤ Fintype.card κ := Fintype.card_range_le w
  omega

end Interp

/-! ## Closed positions -/

section Closure

variable {B : Type*} [Field B] (β : ℕ → B) {m : ℕ} (N : Submodule B (Fin m → B))

/-- The column of level 1 at position `j`, restricted to `N`. -/
noncomputable def columnAt (j : ℕ) : Dual B ↥N := (evalFun β m (bitsPoint β j)).domRestrict N

/-- The value functionals of the singles at the field elements `p₀`. -/
def valSet (m L : ℕ) {q₀ : ℕ} (p₀ : Fin q₀ → B) : Set (Dual B (Fin m → B)) :=
  Set.range fun a => typeVal β L m (p₀ a)

/-- Position `j` is closed over the positions `Q`: its column lies in the span, on `N`, of the
columns at `Q` and of the value functionals of the singles at `p₀`. -/
def Closed (L : ℕ) {q₀ : ℕ} (p₀ : Fin q₀ → B) {P : ℕ} (Q : Finset (Fin P)) (j : Fin P) : Prop :=
  columnAt β N j ∈ Submodule.span B ((fun i : Fin P => columnAt β N i) '' (Q : Set (Fin P))) ⊔
    Submodule.span B ((fun ψ : Dual B (Fin m → B) => ψ.domRestrict N) '' valSet β m L p₀)

/-- **At most `q₀` positions outside `Q` are closed over `Q`**, when `N` contains the vectors
supported on the first `d` coordinates and `|Q| + q₀ < d`: the columns of `|Q| + q₀ + 1` distinct
positions are linearly independent on `N`, and the span has dimension at most `|Q| + q₀`. -/
theorem card_closed_le [CharP B 2] [Module (ZMod 2) B] {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hd : d ≤ 2 ^ n)
    (hdm : d ≤ m) (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    (L : ℕ) {q₀ : ℕ} (p₀ : Fin q₀ → B) {P : ℕ} (hP : P ≤ 2 ^ n) (Q : Finset (Fin P))
    (hQ : Q.card + q₀ < d) (t : Finset (Fin P)) (htQ : Disjoint t Q)
    (ht : ∀ j ∈ t, Closed β N L p₀ Q j) : t.card ≤ q₀ := by
  classical
  let w : ↥Q ⊕ Fin q₀ → Dual B ↥N :=
    Sum.elim (fun q => columnAt β N (q : Fin P)) fun a => (typeVal β L m (p₀ a)).domRestrict N
  have hle : Submodule.span B ((fun i : Fin P => columnAt β N i) '' (Q : Set (Fin P))) ⊔
      Submodule.span B ((fun ψ : Dual B (Fin m → B) => ψ.domRestrict N) '' valSet β m L p₀) ≤
      Submodule.span B (Set.range w) := by
    refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨.inl ⟨i, Finset.mem_coe.mp hi⟩, rfl⟩
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨.inr a, rfl⟩
  have hall : ∀ j ∈ t ∪ Q, (evalFun β m (bitsPoint β (j : ℕ))).domRestrict N ∈
      Submodule.span B (Set.range w) := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hle (ht j hj)
    · exact Submodule.subset_span ⟨.inl ⟨j, hj⟩, rfl⟩
  have hκ : Fintype.card (↥Q ⊕ Fin q₀) = Q.card + q₀ := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have hcard := card_le_of_forall_mem_span β hβ hd hdm N hN w (by rw [hκ]; exact hQ)
    (fun j : Fin P => bitsPoint β (j : ℕ))
    (fun i j h => Fin.ext (bitsPoint_inj β hβ (i.isLt.trans_le hP) (j.isLt.trans_le hP) h))
    (t ∪ Q) hall
  rw [Finset.card_union_of_disjoint htQ, hκ] at hcard
  omega

/-- **If the part without a coin fails, one opened position is closed over the others.** Let
`β 0, …, β (n - 1)` be linearly independent over `ZMod 2`, let `N` contain the vectors
supported on the first `d ≤ 2 ^ (n - L)` coordinates, and let at most `d` positions be opened
at each level. If `CoinFree N` fails for the columns at the positions `s` and the singles at the
field elements `p₀`, then some `j ∈ s` is closed over `s \ {j}`. -/
theorem exists_closed_of_not_coinFree [CharP B 2] [Module (ZMod 2) B] {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d L : ℕ} (hL : L < n)
    (hd : d ≤ 2 ^ (n - L)) (hdm : d ≤ m) (hm : 1 < m)
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N)
    {q₀ q₁ P : ℕ} (hP : P ≤ 2 ^ n) (hq₀ : q₀ ≤ d) (hq₁ : q₁ ≤ d) (p₀ : Fin q₀ → B)
    (s : PosSet P q₁)
    (hbad : ¬ CoinFree N (fun a => typeVal β 0 m (posOf β s a))
      (Set.range fun a => shiftPoint β 0 L m (p₀ a))) :
    ∃ j ∈ s.1, Closed β N L p₀ (s.1.erase j) j := by
  classical
  by_contra hno
  push Not at hno
  refine hbad ?_
  have hd' : d ≤ 2 ^ n := hd.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le n L))
  have hval : ∀ y, (shiftPoint β 0 L m y).2 = typeVal β L m y := fun y => by
    change typeVal β (0 + L) m y = _
    rw [Nat.zero_add]
  have hrw : ∀ a, (typeVal β 0 m (posOf β s a)).domRestrict N =
      columnAt β N (s.1.orderEmbOfFin s.2 a) := fun a => by
    rw [typeVal_zero]
    rfl
  refine coinFree_of_indep N _ (valSet β m L p₀) ?_ _ ?_ ?_
  · have hrow : LinearIndependent B fun a : Fin q₁ =>
        (typeVal β 0 m (posOf β s a)).domRestrict N := by
      have h1 := linearIndependent_evalFun_domRestrict β hβ hd' hdm N hN (posOf β s)
        (posOf_injective β hβ hP s) (by simpa using hq₁)
      simpa only [typeVal_zero] using h1
    let _ : Fintype ↥(valSet β m L p₀) := Set.fintypeRange fun a => typeVal β L m (p₀ a)
    have hc : Fintype.card ↥(valSet β m L p₀) ≤ d :=
      ((Fintype.card_range_le fun a => typeVal β L m (p₀ a)).trans (by simp)).trans hq₀
    have hT := linearIndependent_set_evalFun_domRestrict (twistBasis β L)
      (linearIndependent_twistBasis β hβ hL (r := n - L) (by omega)) hd hdm N hN
      (valSet β m L p₀) hc (by
        rintro _ ⟨a, rfl⟩
        exact ⟨_, typeVal_eq_evalFun_twist β hβ hL m (p₀ a)⟩)
    have hdisj : Disjoint
        (Submodule.span B (Set.range fun a : Fin q₁ =>
          (typeVal β 0 m (posOf β s a)).domRestrict N))
        (Submodule.span B (Set.range fun ψ : ↥(valSet β m L p₀) =>
          (ψ : Dual B (Fin m → B)).domRestrict N)) := by
      by_contra hnd
      obtain ⟨a₀, ha₀⟩ := exists_mem_span_of_not_disjoint _ _ hnd
      refine hno (s.1.orderEmbOfFin s.2 a₀) (Finset.orderEmbOfFin_mem _ _ _) ?_
      rw [hrw a₀] at ha₀
      have hmono : ∀ {A A' C C' : Submodule B (Dual B ↥N)}, A ≤ A' → C ≤ C' →
          ∀ {x : Dual B ↥N}, x ∈ A ⊔ C → x ∈ A' ⊔ C' := fun h1 h2 _ hx => sup_le_sup h1 h2 hx
      refine hmono (Submodule.span_mono ?_) (Submodule.span_mono ?_) ha₀
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨s.1.orderEmbOfFin s.2 i, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun e => hi ((s.1.orderEmbOfFin s.2).injective e),
            Finset.orderEmbOfFin_mem _ _ _⟩), (hrw i).symm⟩
      · rintro _ ⟨ψ, rfl⟩
        exact ⟨ψ, ψ.2, rfl⟩
    have h2 := hrow.sum_type hT hdisj
    convert h2 using 1
    funext x
    cases x <;> rfl
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (hval _).symm⟩
  · have e : (Set.range fun a => shiftPoint β 0 L m (p₀ a)) =
        shiftPoint β 0 L m '' Set.range p₀ := Set.range_comp (shiftPoint β 0 L m) p₀
    rw [e]
    exact weightsIndep_shiftPoint β hβ hm L 0 (Set.range p₀) (by omega)

end Closure

end PQZcash.Hinoki.ZK.CoinFreeBound

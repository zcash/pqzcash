module

public import PQZcash.Hinoki.ZK.CoinFreeNovel
public import PQZcash.Hinoki.ZK.DegreeCount

@[expose] public section

/-!
# A degree count: columns moved one at a time from infinity to their positions

The part of `Level.Good` at level 1 that reads no field coin asks, at each round, that the
lanes of the opened columns and the upper functionals of the singles be linearly independent
(`GoodProb.CoinFree`). This file proves the two facts about one round behind the bound of
`CoinFreeDegree.lean`. They are completeness of the retry policy and say nothing about hiding.

A column of level 1 at the point `x` is the functional `u ↦ Σ_i u_i X_i(x)` of the final words.
Since `X_i` has degree `i`, the coordinate functional `u ↦ u_i` is its limit at infinity on the
vectors supported on the first `i + 1` coordinates. A *stage* `s` of `q` columns has the columns at
`x_0, …, x_(s-1)` and, in place of the others, the coordinate functionals of the indices
`d + s, …, d + q - 1`, on the final vectors supported on the first `d + q` coordinates.

* Stage `0` is independent of at most `d · 2 ^ L` upper functionals of singles with distinct
  parameters (`stage_zero`): modulo the coordinates from `d` on, an upper functional is the
  vector of the values at its parameter of the first `d · 2 ^ L` basis polynomials of the
  twisted basis, so this is interpolation.
* From stage `s` to stage `s + 1`, at most `d · 2 ^ L` points `x_s` break independence
  (`stage_step`). The vectors that every other functional annihilates are tables of
  polynomials of degree at most `d + s` vanishing at `x_0, …, x_(s-1)`; independence at stage
  `s + 1` holds when the determinant of their values at `x_s` is not zero; that determinant has
  degree at most `2 ^ L · (d + s)`, its coefficient of that degree is a power of the leading
  coefficient of `X_(d + s)` by independence at stage `s`, and each of `x_0, …, x_(s-1)` is a
  root of multiplicity at least `2 ^ L`.

Both hold for every basis that is linearly independent over `ZMod 2`. Neither uses the modulus
of the field.

## Definitions

* `lowSub m w`: the vectors supported on the first `w` coordinates.
* `slotRow`, `stageFam`: the columns of a stage, and its family of functionals with the upper
  functionals `Φ`.
* `vecPoly`: the polynomial `Σ_i v_i X_i` of a vector.
* `tabEv γ L m τ`: the functional of a table that reads the entry at lane `lam` and index `i`
  against `X_(lam + 2^L i)(τ)` in the basis `γ`.
-/

namespace PQZcash.Hinoki.ZK.DegreeCount

open PQZcash.Oracle LinearMap Module Polynomial Level Novel NovelRows NovelCoins GoodProb
  CoinFreeBound

/-! ## Stages -/

section Defs

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The vectors supported on the first `w` coordinates. -/
def lowSub (m w : ℕ) : Submodule B (Fin m → B) where
  carrier := {u | ∀ i : Fin m, w ≤ (i : ℕ) → u i = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv i hi := by
    change _ + _ = (0 : B)
    rw [hu i hi, hv i hi, add_zero]
  smul_mem' a _ hu i hi := by
    change a * _ = (0 : B)
    rw [hu i hi, mul_zero]

/-- The coordinate functional of index `i`, and zero when there is no such coordinate. -/
def coordFn (m i : ℕ) : Dual B (Fin m → B) :=
  if h : i < m then LinearMap.proj ⟨i, h⟩ else 0

/-- Below `m`, the coordinate functional `coordFn m i` reads coordinate `i`. Used in `stage_step`
and `stage_zero` to evaluate the columns of a stage that sit at infinity. -/
theorem coordFn_apply {m i : ℕ} (h : i < m) (u : Fin m → B) :
    coordFn m i u = u ⟨i, h⟩ := by
  simp [coordFn, h]

/-- Column `k` of stage `s`: the column at the point `x k` when `k < s`, and the coordinate
functional of index `d + k` otherwise. -/
noncomputable def slotRow (m d : ℕ) {q : ℕ} (x : Fin q → B) (s : ℕ) (k : Fin q) :
    Dual B (Fin m → B) :=
  if (k : ℕ) < s then evalFun β m (x k) else coordFn m (d + k)

/-- Columns of a stage before `s` are the columns at the points: `slotRow` is `evalFun β m (x k)`
for `k < s`. Unfolds the stage in `stage_step` and in `CoinFreeDegree.lean`. -/
theorem slotRow_of_lt {m d q : ℕ} {x : Fin q → B} {s : ℕ} {k : Fin q} (h : (k : ℕ) < s) :
    slotRow β m d x s k = evalFun β m (x k) :=
  ite_eq_left h

/-- Columns of a stage from `s` on are at infinity: `slotRow` is the coordinate functional of index
`d + k` for `k ≥ s`. Unfolds the stage in `stage_step` and `stage_zero`. -/
theorem slotRow_of_not_lt {m d q : ℕ} {x : Fin q → B} {s : ℕ} {k : Fin q} (h : ¬ (k : ℕ) < s) :
    slotRow β m d x s k = coordFn m (d + k) :=
  ite_eq_right h

/-- The functionals of stage `s`, on the tables with entries supported on the first `d + q`
coordinates: the lanes of the `q` columns of the stage, and the functionals `Φ`. -/
noncomputable def stageFam (m d L : ℕ) {q : ℕ} {ι : Type*}
    (Φ : ι → Dual B (Tab L (Fin m → B))) (x : Fin q → B) (s : ℕ) :
    (Fin q × (Fin L → Fin 2)) ⊕ ι → Dual B ↥(cube (lowSub (B := B) m (d + q)) L) :=
  fun j => (Sum.elim
    (fun p : Fin q × (Fin L → Fin 2) => openColumn (slotRow β m d x s p.1) p.2) Φ j).domRestrict _

/-- The polynomial `Σ_i v_i X_i` of a vector `v`. -/
noncomputable def vecPoly {m : ℕ} (v : Fin m → B) : B[X] := ∑ i : Fin m, C (v i) * Xpoly β i

/-- The value of `vecPoly β v` at `y` is the column at `y` applied to `v`, so `evalFun` reads a
vector as the polynomial `Σ_i v_i X_i`. This turns the new column of `stage_step` into an evaluation
of a polynomial. -/
theorem eval_vecPoly {m : ℕ} (v : Fin m → B) (y : B) :
    (vecPoly β v).eval y = evalFun β m y v := by
  rw [vecPoly, eval_finsetSum, evalFun_apply]
  simp

/-- The functional of a table that reads the entry at lane `lam` and index `i` against
`X_(lam + 2^L i)(τ)`, in the basis `γ`. -/
noncomputable def tabEv (γ : ℕ → B) (L m : ℕ) (τ : B) : Dual B (Tab L (Fin m → B)) where
  toFun T := ∑ lam, ∑ i : Fin m, T lam i * (Xpoly γ (laneVal lam + 2 ^ L * i)).eval τ
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.mul_sum, mul_assoc]

/-- Unfolds `tabEv` to its double sum over lanes and indices, for `evalPt_shiftPoint_eq_tabEv` and
`stage_zero`. -/
theorem tabEv_apply (γ : ℕ → B) (L m : ℕ) (τ : B) (T : Tab L (Fin m → B)) :
    tabEv γ L m τ T =
      ∑ lam, ∑ i : Fin m, T lam i * (Xpoly γ (laneVal lam + 2 ^ L * i)).eval τ := rfl

/-- A sum against a vector supported on the first `d` coordinates is a sum over them. -/
theorem sum_lowVec {d m : ℕ} (hd : d ≤ m) (c : Fin d → B) (f : ℕ → B) :
    ∑ i : Fin m, lowVec m c i * f i = ∑ i : Fin d, c i * f i := by
  have h1 : ∑ i : Fin m, lowVec m c i * f i =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hd), lowVec m c i * f i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    have hlt : ¬ (i : ℕ) < d := fun hlt =>
      hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [lowVec, hlt]
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [lowVec]

end Defs

section Degree

variable {B : Type*} [Field B] [CharP B 2] [Module (ZMod 2) B] (β : ℕ → B) {n : ℕ}

/-- The polynomial of a vector supported on the coordinates up to `D` has degree at most
`D`. -/
theorem natDegree_vecPoly_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {m D : ℕ}
    (hD : D < 2 ^ n) (v : Fin m → B) (hv : ∀ i : Fin m, D < (i : ℕ) → v i = 0) :
    (vecPoly β v).natDegree ≤ D := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hi : D < (i : ℕ)
  · rw [hv i hi, C_0, zero_mul, natDegree_zero]
    exact Nat.zero_le _
  · exact (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_Xpoly β hβ (by omega)]
      omega)

/-- The coefficient of degree `D` of the polynomial of a vector supported on the coordinates up
to `D` is its coordinate `D` times the leading coefficient of `X_D`. -/
theorem coeff_vecPoly (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {m D : ℕ}
    (hD : D < 2 ^ n) (hDm : D < m) (v : Fin m → B) (hv : ∀ i : Fin m, D < (i : ℕ) → v i = 0) :
    (vecPoly β v).coeff D = v ⟨D, hDm⟩ * (Xpoly β D).leadingCoeff := by
  rw [vecPoly, finsetSum_coeff, Finset.sum_eq_single ⟨D, hDm⟩]
  · rw [coeff_C_mul, leadingCoeff, natDegree_Xpoly β hβ hD]
  · intro i _ hi
    rw [coeff_C_mul]
    rcases Nat.lt_or_gt_of_ne (fun h : (i : ℕ) = D => hi (Fin.ext h)) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by
        rw [natDegree_Xpoly β hβ (by omega)]
        exact h), mul_zero]
    · rw [hv i h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The upper functional of `shiftPoint β k L m y` is `tabEv` of the basis twisted `k` times
at the parameter `Shat β k (y)`. -/
theorem evalPt_shiftPoint_eq_tabEv (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {k : ℕ} (hk : k < n) (L m : ℕ) (y : B) :
    evalPt (shiftPoint β k L m y) = tabEv (twistBasis β k) L m ((Shat β k).eval y) :=
  LinearMap.ext fun T => by
    rw [evalPt_shiftPoint, tabEv_apply]
    refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← xVal_eq, xVal_two_pow_mul β hβ hk]

/-! ## One column back from infinity -/

/-- **From stage `s` to stage `s + 1`, at most `d · 2 ^ L` points break independence.** Let the
functionals of stage `s` be linearly independent, and let `R` be a set of points among
`x_0, …, x_(s-1)`. Then outside `R` and a set `Bad` with `|Bad| + 2 ^ L · |R| ≤ 2 ^ L · (d + s)`,
every point `y` put at column `s` gives a linearly independent stage `s + 1`. With `R` the `s`
distinct points of the stage, `|Bad| ≤ 2 ^ L · d`. -/
theorem stage_step (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {m d L q : ℕ}
    (hw : d + q ≤ 2 ^ n) (hm : d + q ≤ m) {ι : Type*} [Finite ι]
    (Φ : ι → Dual B (Tab L (Fin m → B))) (x : Fin q → B) (s : Fin q)
    (hG : LinearIndependent B (stageFam β m d L Φ x s)) (R : Finset B)
    (hR : ∀ r ∈ R, ∃ k : Fin q, (k : ℕ) < s ∧ x k = r) :
    ∃ Bad : Finset B, Bad.card + 2 ^ L * R.card ≤ 2 ^ L * (d + s) ∧
      ∀ y, y ∉ R → y ∉ Bad →
        LinearIndependent B (stageFam β m d L Φ (Function.update x s y) ((s : ℕ) + 1)) := by
  classical
  have := Fintype.ofFinite ι
  have hex : ∀ mu : Fin L → Fin 2, ∃ v : ↥(cube (lowSub (B := B) m (d + q)) L),
      stageFam β m d L Φ x s (.inl (s, mu)) v = 1 ∧
        ∀ j, j ≠ .inl (s, mu) → stageFam β m d L Φ x s j v = 0 :=
    fun mu => exists_dual_vector _ hG _
  choose w hw1 hw0 using hex
  have hsm : d + (s : ℕ) < m := by
    have := s.isLt
    omega
  have hsn : d + (s : ℕ) < 2 ^ n := by
    have := s.isLt
    omega
  -- The entries of `w mu` are supported on the coordinates up to `d + s`.
  have hent : ∀ mu lam (i : Fin m), d + (s : ℕ) < (i : ℕ) →
      (w mu : Tab L (Fin m → B)) lam i = 0 := by
    intro mu lam i hi
    by_cases hiq : d + q ≤ (i : ℕ)
    · exact (Submodule.mem_pi.mp (w mu).2) lam (Set.mem_univ _) i hiq
    · have hk : (i : ℕ) - d < q := by omega
      have h0 := hw0 mu (.inl (⟨(i : ℕ) - d, hk⟩, lam)) (fun h => by
        have h1 := congrArg (fun p : Fin q × (Fin L → Fin 2) => (p.1 : ℕ)) (Sum.inl.inj h)
        simp only at h1
        omega)
      have h2 : stageFam β m d L Φ x s (.inl (⟨(i : ℕ) - d, hk⟩, lam)) (w mu) =
          (w mu : Tab L (Fin m → B)) lam i := by
        change slotRow β m d x s ⟨(i : ℕ) - d, hk⟩ ((w mu : Tab L (Fin m → B)) lam) = _
        rw [slotRow_of_not_lt β (k := ⟨(i : ℕ) - d, hk⟩)
          (show ¬ (i : ℕ) - d < (s : ℕ) by omega),
          coordFn_apply (show d + ((i : ℕ) - d) < m by omega)]
        exact congrArg _ (Fin.ext (show d + ((i : ℕ) - d) = i by omega))
      rw [← h2, h0]
  -- At the coordinate `d + s` they are the unit matrix.
  have hdiag : ∀ mu lam, (w mu : Tab L (Fin m → B)) lam ⟨d + s, hsm⟩ =
      if lam = mu then 1 else 0 := by
    intro mu lam
    have h2 : stageFam β m d L Φ x s (.inl (s, lam)) (w mu) =
        (w mu : Tab L (Fin m → B)) lam ⟨d + s, hsm⟩ := by
      change slotRow β m d x s s ((w mu : Tab L (Fin m → B)) lam) = _
      rw [slotRow_of_not_lt β (lt_irrefl _), coordFn_apply hsm]
    rw [← h2]
    by_cases h : lam = mu
    · rw [h, ite_eq_left rfl]
      exact hw1 mu
    · rw [ite_eq_right h]
      exact hw0 mu _ fun h' => h (congrArg Prod.snd (Sum.inl.inj h'))
  -- Their polynomials vanish at the points of the stage.
  have hroot : ∀ mu lam (k : Fin q), (k : ℕ) < s →
      (vecPoly β ((w mu : Tab L (Fin m → B)) lam)).eval (x k) = 0 := by
    intro mu lam k hk
    rw [eval_vecPoly]
    have h0 := hw0 mu (.inl (k, lam)) (fun h' => by
      have h1 := congrArg (fun p : Fin q × (Fin L → Fin 2) => (p.1 : ℕ)) (Sum.inl.inj h')
      simp only at h1
      omega)
    have h2 : stageFam β m d L Φ x s (.inl (k, lam)) (w mu) =
        evalFun β m (x k) ((w mu : Tab L (Fin m → B)) lam) := by
      change slotRow β m d x s k ((w mu : Tab L (Fin m → B)) lam) = _
      rw [slotRow_of_lt β hk]
    rw [← h2, h0]
  let Γ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) B[X] :=
    Matrix.of fun lam mu => vecPoly β ((w mu : Tab L (Fin m → B)) lam)
  have hdeg : ∀ lam mu, (Γ lam mu).natDegree ≤ d + s := fun lam mu =>
    natDegree_vecPoly_le β hβ hsn _ (hent mu lam)
  have hcard : Fintype.card (Fin L → Fin 2) = 2 ^ L := by
    simp
  have hlc : (Xpoly β (d + s)).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (Xpoly_ne_zero β hβ hsn)
  have hcoeff : Γ.det.coeff (2 ^ L * (d + s)) = (Xpoly β (d + s)).leadingCoeff ^ 2 ^ L := by
    rw [← hcard, coeff_det_of_natDegree_le Γ _ hdeg]
    have e : (Matrix.of fun lam mu => (Γ lam mu).coeff (d + s)) =
        Matrix.diagonal fun _ : Fin L → Fin 2 => (Xpoly β (d + s)).leadingCoeff := by
      refine Matrix.ext fun lam mu => ?_
      rw [Matrix.of_apply, Matrix.diagonal_apply]
      change (vecPoly β ((w mu : Tab L (Fin m → B)) lam)).coeff (d + s) = _
      rw [coeff_vecPoly β hβ hsn hsm _ (hent mu lam), hdiag]
      split_ifs <;> simp
    rw [e, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hne : Γ.det ≠ 0 := fun h0 => by
    rw [h0, coeff_zero] at hcoeff
    exact pow_ne_zero _ hlc hcoeff.symm
  have hdvd : ∀ r ∈ R, (X - C r) ^ 2 ^ L ∣ Γ.det := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := hR r hr
    have e : Γ = (X - C (x k)) • Matrix.of fun lam mu => Γ lam mu /ₘ (X - C (x k)) := by
      refine Matrix.ext fun lam mu => ?_
      rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact (mul_divByMonic_eq_iff_isRoot.mpr (hroot mu lam k hk)).symm
    rw [e, Matrix.det_smul, hcard]
    exact Dvd.intro _ rfl
  refine ⟨Γ.det.roots.toFinset \ R, ?_, fun y hyR hyB => ?_⟩
  · have h1 := card_roots_sdiff_add_le Γ.det hne R (2 ^ L) hdvd
    have h2 := natDegree_det_le Γ _ hdeg
    rw [hcard] at h2
    exact h1.trans h2
  · have hy : Γ.det.eval y ≠ 0 := fun h0 => hyB (Finset.mem_sdiff.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hne).mpr h0), hyR⟩)
    refine linearIndependent_replace (stageFam β m d L Φ x s) _
      (fun lam => Sum.inl ((s : Fin q), lam))
      (fun a b h => congrArg Prod.snd (Sum.inl.inj h)) hG ?_ w ?_ ?_
    · rintro (⟨k, lam⟩ | u) hj
      · have hks : k ≠ s := fun h => hj lam (by rw [h])
        have hks' : (k : ℕ) ≠ s := fun h => hks (Fin.ext h)
        have e : slotRow β m d (Function.update x s y) ((s : ℕ) + 1) k =
            slotRow β m d x s k := by
          by_cases hlt : (k : ℕ) < s
          · rw [slotRow_of_lt β (show (k : ℕ) < (s : ℕ) + 1 by omega), slotRow_of_lt β hlt,
              Function.update_of_ne hks]
          · rw [slotRow_of_not_lt β (show ¬ (k : ℕ) < (s : ℕ) + 1 by omega),
              slotRow_of_not_lt β hlt]
        change (openColumn (slotRow β m d (Function.update x s y) ((s : ℕ) + 1) k)
          lam).domRestrict _ = (openColumn (slotRow β m d x s k) lam).domRestrict _
        rw [e]
      · rfl
    · intro j hj mu
      exact hw0 mu j fun h => hj mu h.symm
    · have e : (Matrix.of fun lam mu =>
          stageFam β m d L Φ (Function.update x s y) ((s : ℕ) + 1) (.inl ((s : Fin q), lam))
            (w mu)) = (Polynomial.evalRingHom y).mapMatrix Γ := by
        refine Matrix.ext fun lam mu => ?_
        change slotRow β m d (Function.update x s y) ((s : ℕ) + 1) s
          ((w mu : Tab L (Fin m → B)) lam) = (vecPoly β ((w mu : Tab L (Fin m → B)) lam)).eval y
        rw [slotRow_of_lt β (Nat.lt_succ_self _), Function.update_self, eval_vecPoly]
      rw [e, ← RingHom.map_det]
      exact hy

/-! ## All the columns at infinity -/

/-- **Stage `0` is linearly independent of at most `d · 2 ^ L` upper functionals with distinct
parameters.** The columns of stage `0` are the coordinate functionals of the indices
`d, …, d + q - 1`; on the tables supported on the first `d` coordinates an upper functional
`tabEv γ L m τ` is the vector of the values at `τ` of the first `d · 2 ^ L` basis polynomials of
`γ`, and at most that many distinct points are interpolated. -/
theorem stage_zero {n' : ℕ} (γ : ℕ → B)
    (hγ : LinearIndependent (ZMod 2) fun i : Fin n' => γ i) {m d L q : ℕ}
    (hd : d * 2 ^ L ≤ 2 ^ n') (hm : d + q ≤ m) (T : Finset B) (hT : T.card ≤ d * 2 ^ L)
    (x : Fin q → B) :
    LinearIndependent B (stageFam β m d L (fun τ : ↥T => tabEv γ L m (τ : B)) x 0) := by
  classical
  have hex : ∀ τ₀ : ↥T, ∃ c : Fin (d * 2 ^ L) → B,
      ∑ i, c i * (Xpoly γ i).eval (τ₀ : B) = 1 ∧
        ∀ p' ∈ T, p' ≠ (τ₀ : B) → ∑ i, c i * (Xpoly γ i).eval p' = 0 :=
    fun τ₀ => exists_interpolant γ hγ hd hT τ₀.2
  choose c hc1 hc0 using hex
  let tab : ↥T → Tab L (Fin m → B) := fun τ₀ lam =>
    lowVec m fun i : Fin d => c τ₀ (finProdFinEquiv (i, finFunctionFinEquiv lam))
  have htab : ∀ τ₀, tab τ₀ ∈ cube (lowSub (B := B) m (d + q)) L := fun τ₀ =>
    Submodule.mem_pi.mpr fun lam _ i hi => by
      show lowVec m _ i = 0
      simp [lowVec, show ¬ (i : ℕ) < d by omega]
  have hlane : ∀ lam : Fin L → Fin 2, ((finFunctionFinEquiv lam : Fin (2 ^ L)) : ℕ) =
      laneVal lam := fun lam => by
    rw [finFunctionFinEquiv_apply]
    rfl
  have hre : ∀ g : Fin (d * 2 ^ L) → B, ∑ j, g j =
      ∑ lam : Fin L → Fin 2, ∑ i : Fin d, g (finProdFinEquiv (i, finFunctionFinEquiv lam)) :=
    fun g =>
      calc ∑ j, g j = ∑ p : Fin d × Fin (2 ^ L), g (finProdFinEquiv p) :=
          (Equiv.sum_comp finProdFinEquiv g).symm
        _ = ∑ i : Fin d, ∑ a : Fin (2 ^ L), g (finProdFinEquiv (i, a)) :=
          Fintype.sum_prod_type _
        _ = ∑ a : Fin (2 ^ L), ∑ i : Fin d, g (finProdFinEquiv (i, a)) := Finset.sum_comm
        _ = _ := (Equiv.sum_comp finFunctionFinEquiv
          fun a => ∑ i : Fin d, g (finProdFinEquiv (i, a))).symm
  have hev : ∀ (τ₀ : ↥T) (τ : B),
      tabEv γ L m τ (tab τ₀) = ∑ i, c τ₀ i * (Xpoly γ i).eval τ := by
    intro τ₀ τ
    rw [tabEv_apply, hre fun i => c τ₀ i * (Xpoly γ i).eval τ]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have h1 := sum_lowVec (show d ≤ m by omega)
      (fun i : Fin d => c τ₀ (finProdFinEquiv (i, finFunctionFinEquiv lam)))
      (fun j : ℕ => (Xpoly γ (laneVal lam + 2 ^ L * j)).eval τ)
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [finProdFinEquiv_apply_val, hlane]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have happ : ∀ v : ↥(cube (lowSub (B := B) m (d + q)) L),
      ∑ j, g j * stageFam β m d L (fun τ : ↥T => tabEv γ L m (τ : B)) x 0 j v = 0 := fun v => by
    have h1 := LinearMap.congr_fun hg v
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] using h1
  have hinr : ∀ τ₀ : ↥T, g (.inr τ₀) = 0 := by
    intro τ₀
    have h1 := happ ⟨tab τ₀, htab τ₀⟩
    rw [Fintype.sum_sum_type] at h1
    have hl : ∀ p : Fin q × (Fin L → Fin 2),
        stageFam β m d L (fun τ : ↥T => tabEv γ L m (τ : B)) x 0 (.inl p)
          ⟨tab τ₀, htab τ₀⟩ = 0 := by
      rintro ⟨k, lam⟩
      change slotRow β m d x 0 k (tab τ₀ lam) = 0
      rw [slotRow_of_not_lt β (Nat.not_lt_zero _), coordFn_apply (by
        have := k.isLt
        omega)]
      show lowVec m _ _ = 0
      simp [lowVec]
    have hr : ∀ τ : ↥T,
        stageFam β m d L (fun τ : ↥T => tabEv γ L m (τ : B)) x 0 (.inr τ)
          ⟨tab τ₀, htab τ₀⟩ = if τ = τ₀ then 1 else 0 := by
      intro τ
      change tabEv γ L m (τ : B) (tab τ₀) = _
      rw [hev]
      by_cases h : τ = τ₀
      · rw [h, ite_eq_left rfl, hc1]
      · rw [ite_eq_right h]
        exact hc0 τ₀ τ τ.2 fun h' => h (Subtype.ext h')
    simp only [hl, hr, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact h1
  have hinl : ∀ p : Fin q × (Fin L → Fin 2), g (.inl p) = 0 := by
    rintro ⟨k, lam⟩
    have hk : d + (k : ℕ) < m := by
      have := k.isLt
      omega
    have hmem : (Pi.single ⟨d + k, hk⟩ 1 : Fin m → B) ∈ lowSub (B := B) m (d + q) :=
      fun i hi => Pi.single_eq_of_ne (fun h => by
        have h1 := congrArg Fin.val h
        have := k.isLt
        simp only at h1
        omega) _
    have h1 := happ (laneIn (lowSub (B := B) m (d + q)) L lam ⟨_, hmem⟩)
    rw [Fintype.sum_sum_type] at h1
    have hl : ∀ p : Fin q × (Fin L → Fin 2),
        stageFam β m d L (fun τ : ↥T => tabEv γ L m (τ : B)) x 0 (.inl p)
          (laneIn (lowSub (B := B) m (d + q)) L lam ⟨_, hmem⟩) =
          if p = (k, lam) then 1 else 0 := by
      rintro ⟨k', lam'⟩
      have hk' : d + (k' : ℕ) < m := by
        have := k'.isLt
        omega
      change openColumn (slotRow β m d x 0 k') lam'
        (laneIn (lowSub (B := B) m (d + q)) L lam ⟨_, hmem⟩ : Tab L (Fin m → B)) = _
      rw [openColumn_eq_tensFn, tensFn_laneIn, slotRow_of_not_lt β (Nat.not_lt_zero _),
        coordFn_apply hk']
      by_cases h : (k', lam') = (k, lam)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp
      · rw [ite_eq_right h]
        by_cases hl' : lam = lam'
        · have hkk : (⟨d + k', hk'⟩ : Fin m) ≠ ⟨d + k, hk⟩ := fun e => h (by
            have h2 := congrArg Fin.val e
            simp only at h2
            rw [hl', show k' = k from Fin.ext (by omega)])
          show _ * (Pi.single (⟨d + k, hk⟩ : Fin m) (1 : B) : Fin m → B) ⟨d + k', hk'⟩ = 0
          rw [Pi.single_eq_of_ne hkk, mul_zero]
        · rw [Pi.single_eq_of_ne hl', zero_mul]
    simp only [hinr, zero_mul, Finset.sum_const_zero, add_zero, hl, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact h1
  rintro (p | τ)
  · exact hinl p
  · exact hinr τ

end Degree

end PQZcash.Hinoki.ZK.DegreeCount

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import PQZcash.Hinoki.ZK.GoodProbRank
public import PQZcash.Hinoki.ZK.RankCheckComplete

@[expose] public section

/-!
# The rank condition of level 0 fails rarely, for coins that are read at one point each

`Level0.Indep` is the rank condition of level 0 in the public predicate (hypothesis H2 of
`notes/coverage.md`): at every round the opened lanes, the DEEP points of the round and the
batched vectors are linearly independent on the tables with entries in `N`. This file bounds how
often it fails when every DEEP point, and every batched vector that is not fixed, is a tensor point
read at its own uniform coin. This is completeness of the retry policy. It says nothing about
hiding.

## Objects

* `tailEmb L` puts a table on `L` lane bits into the half of a table on `L + 1` bits whose
  lowest bit is `0`. The upper functional of a point is the point on that half
  (`evalPt_tailPt`).
* `RootsFrom d j p`: for every nonzero table `W` that vanishes on the lanes with a set bit
  below `j`, at most `d` coins `t` have `evalPt (p t) W = 0`. A point that a round reads only
  above its lane bit `j - 1` needs no more.
* `IndepP` is `Level0.Indep` as a function of the points of the batched vectors alone
  (`indep_iff_indepP`).
* `FixedIndep`: at every round the opened lanes and the upper functionals of the fixed batched
  vectors are linearly independent on the tables with entries in `N`.
* `h2Count deep n`: the number of coin functionals over all rounds, with `n` before the first.
  `Room`: at every round the family has at most as many members as the tables have dimensions.

## Results

* `indepP_fail_prob_le`: under `FixedIndep`, `RootsFrom` for every point with a coin and
  `Room`, `Level0.Indep` fails with probability at most `h2Count deep n * d / |K|` over uniform
  coins.
* `fixedIndep_of_linearIndependent`: `FixedIndep` holds when the opened columns and the values
  functionals of the fixed vectors are linearly independent on `N`.
* `indepLevelCheck_of_indep`: the test `GoodCheck.indepLevelCheck` passes when `Level0.Indep`
  holds and the unit vectors of the test span `N`. With `GoodCheck.indep_of_indepLevelCheck`
  the test is exact.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle LinearMap Module Fold Peel Level
open scoped ENNReal

/-! ## Tables with entries in a subspace -/

section Cube

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The tables with entries in `N` are the functions from the lanes to `N`. -/
def cubeEquiv (N : Submodule K M) (L : ℕ) : ↥(cube N L) ≃ₗ[K] ((Fin L → Fin 2) → ↥N) where
  toFun T := fun lam => ⟨T.1 lam, Submodule.mem_pi.mp T.2 lam trivial⟩
  invFun g := ⟨fun lam => (g lam : M), Submodule.mem_pi.mpr fun lam _ => (g lam).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tables on `L` lane bits with entries in `N` have dimension `2 ^ L * dim N`. -/
theorem finrank_cube [Module.Finite K M] (N : Submodule K M) (L : ℕ) :
    finrank K ↥(cube N L) = 2 ^ L * finrank K ↥N := by
  rw [(cubeEquiv N L).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- A table as the half of a longer table whose lowest lane bit is `0`. The other half is
zero. -/
def tailEmb (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M] (L : ℕ) :
    Tab L M →ₗ[K] Tab (L + 1) M :=
  (unconsTable L).symm.toLinearMap ∘ₗ LinearMap.single K (fun _ : Fin 2 => Tab L M) 0

/-- `tailEmb` reads `T` on the lanes whose lowest bit is `0` and is zero on the others. -/
theorem tailEmb_apply (L : ℕ) (T : Tab L M) (lam : Fin (L + 1) → Fin 2) :
    tailEmb K L T lam = if lam 0 = 0 then T (Fin.tail lam) else 0 := by
  simp only [tailEmb, LinearMap.comp_apply, LinearEquiv.coe_coe, unconsTable_symm_apply,
    LinearMap.coe_single]
  by_cases h : lam 0 = 0
  · simp [h]
  · simp [h]

/-- On the lane `0 :: mu`, `tailEmb K L T` takes the value of `T` at `mu`. -/
theorem tailEmb_cons_zero (L : ℕ) (T : Tab L M) (mu : Fin L → Fin 2) :
    tailEmb K L T (Fin.cons 0 mu) = T mu := by
  simp [tailEmb_apply]

/-- `tailEmb` sends a nonzero table to a nonzero table. `RootsFrom.tail` needs it to apply the
root bound of the longer point. -/
theorem tailEmb_ne_zero (L : ℕ) {T : Tab L M} (hT : T ≠ 0) : tailEmb K L T ≠ 0 := by
  intro h
  refine hT (funext fun mu => ?_)
  rw [← tailEmb_cons_zero (K := K) L T mu, h]
  rfl

/-- **The upper functional of a point is the point on the half with lowest bit `0`.** -/
theorem evalPt_tailPt {L : ℕ} (p : Point K M (L + 1)) (T : Tab L M) :
    evalPt (tailPt p) T = evalPt p (tailEmb K L T) := by
  rw [evalPt_eq_bracket, bracket_apply]
  simp [tailEmb]

end Cube

/-! ## Points with few roots -/

section Roots

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- A point `p t` that depends on a coin `t` has at most `d` roots on every nonzero table that
vanishes on the lanes with a set bit below `j`. -/
def RootsFrom (d j : ℕ) {L : ℕ} (p : K → Point K M L) : Prop :=
  ∀ W : Tab L M, W ≠ 0 →
    (∀ lam : Fin L → Fin 2, (∃ b : Fin L, (b : ℕ) < j ∧ lam b = 1) → W lam = 0) →
    {t : K | evalPt (p t) W = 0}.ncard ≤ d

/-- A root bound for the tables that vanish below bit `j` holds for the fewer tables that vanish
below a larger bit `j'`. -/
theorem RootsFrom.mono {d j j' : ℕ} {L : ℕ} {p : K → Point K M L} (h : RootsFrom d j p)
    (hj : j ≤ j') : RootsFrom d j' p :=
  fun W hW hsupp => h W hW fun lam ⟨b, hb, hlam⟩ => hsupp lam ⟨b, hb.trans_le hj, hlam⟩

/-- The upper functional of a point with few roots above bit `j` has few roots above bit
`j - 1`. -/
theorem RootsFrom.tail {d j : ℕ} {L : ℕ} {p : K → Point K M (L + 1)}
    (h : RootsFrom d (j + 1) p) : RootsFrom d j fun t => tailPt (p t) := by
  intro W hW hsupp
  have h1 := h (tailEmb K L W) (tailEmb_ne_zero L hW) ?_
  · simpa only [evalPt_tailPt] using h1
  · rintro lam ⟨b, hb, hlam⟩
    rw [tailEmb_apply]
    by_cases h0 : lam 0 = 0
    · simp only [h0, ↓reduceIte]
      obtain ⟨b', rfl⟩ : ∃ b' : Fin L, b'.succ = b := by
        refine Fin.exists_succ_eq.mpr fun hb0 => ?_
        rw [hb0, h0] at hlam
        exact absurd hlam (by decide)
      exact hsupp _ ⟨b', by simpa using hb, hlam⟩
    · simp only [h0, ↓reduceIte]

end Roots

/-! ## The rank condition as a function of the points -/

section IndepP

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- `Level0.Indep` for the batched vectors with index `Q` and points `pt`: the scalars of a
batch play no part in it. -/
def IndepP (N : Submodule K M) (ρ : ι → Dual K M) : {L : ℕ} → {deep : Fin L → ℕ} →
    Coins K M L deep → (Q : Type) → (Q → Point K M L) → Prop
  | 0, _, _, _, _ => True
  | L + 1, deep, c, Q, pt =>
      LinearIndependent K (fun i : ↥(pairUppers ρ c) ⊕ Q =>
        (Sum.elim (fun ψ : ↥(pairUppers ρ c) => (ψ : Dual K (Tab L M)))
          (fun q => evalPt (tailPt (pt q))) i).domRestrict (cube N L)) ∧
        IndepP N ρ c.tail (Q ⊕ Fin (deep 0)) (Sum.elim (fun q => tailPt (pt q)) (deepPt c))

/-- `Level0.Indep` of a batch is `IndepP` of its index type and points: the two unfold round by
round to the same conditions. This lets the bounds be stated on the points alone. -/
theorem indep_iff_indepP (N : Submodule K M) (ρ : ι → Dual K M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins K M L deep) (st : Level0.Batch K M L),
      Level0.Indep N ρ c st ↔ IndepP N ρ c st.Q st.pt
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, c, st => and_congr Iff.rfl (indep_iff_indepP N ρ c.tail (st.next c))

/-- `IndepP` does not depend on how the batched vectors are indexed. -/
theorem IndepP.of_equiv (N : Submodule K M) (ρ : ι → Dual K M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins K M L deep) {Q Q' : Type} (e : Q' ≃ Q)
      (pt : Q → Point K M L), IndepP N ρ c Q' (pt ∘ e) → IndepP N ρ c Q pt
  | 0, _, _, _, _, _, _, _ => trivial
  | L + 1, deep, c, Q, Q', e, pt, h => by
    refine ⟨?_, IndepP.of_equiv N ρ c.tail (Equiv.sumCongr e (Equiv.refl (Fin (deep 0)))) _ ?_⟩
    · have h1 := h.1.comp (Sum.map _root_.id e.symm)
        (Function.Injective.sumMap Function.injective_id e.symm.injective)
      convert h1 using 1
      funext i
      rcases i with ψ | q
      · rfl
      · simp
    · have e' : (Sum.elim (fun q => tailPt (pt q)) (deepPt c)) ∘
          (Equiv.sumCongr e (Equiv.refl (Fin (deep 0)))) =
          Sum.elim (fun q => tailPt ((pt ∘ e) q)) (deepPt c) := by
        funext i
        rcases i with q | m <;> rfl
      rw [e']
      exact h.2

/-- **Grouping keeps independence.** If the opened lanes, the DEEP points of the round and the
functionals `g` are linearly independent on the tables with entries in `N`, each with its own
index, then so is the family in which equal functionals of opened lanes and DEEP points are one
member. -/
theorem linearIndependent_pairUppers_of_static (N : Submodule K M) (ρ : ι → Dual K M) {L : ℕ}
    {deep : Fin (L + 1) → ℕ} (c : Coins K M (L + 1) deep) {Q : Type*}
    (g : Q → Dual K (Tab L M))
    (h : LinearIndependent K (fun i : ((ι × (Fin L → Fin 2)) ⊕ Fin (deep 0)) ⊕ Q =>
      (Sum.elim (Sum.elim (fun p : ι × (Fin L → Fin 2) => openColumn (ρ p.1) p.2)
        (fun m => evalPt (deepPt c m))) g i).domRestrict (cube N L))) :
    LinearIndependent K (fun i : ↥(pairUppers ρ c) ⊕ Q =>
      (Sum.elim (fun ψ : ↥(pairUppers ρ c) => (ψ : Dual K (Tab L M))) g i).domRestrict
        (cube N L)) := by
  have hsec : ∀ ψ : ↥(pairUppers ρ c), ∃ i : (ι × (Fin L → Fin 2)) ⊕ Fin (deep 0),
      Sum.elim (fun p : ι × (Fin L → Fin 2) => openColumn (ρ p.1) p.2)
        (fun m => evalPt (deepPt c m)) i = (ψ : Dual K (Tab L M)) := by
    rintro ⟨ψ, ⟨p, rfl⟩ | ⟨m, rfl⟩⟩
    · exact ⟨.inl p, rfl⟩
    · exact ⟨.inr m, rfl⟩
  choose sec hsec using hsec
  have hinj : Function.Injective sec := fun ψ ψ' e =>
    Subtype.ext (by rw [← hsec ψ, ← hsec ψ', e])
  have h1 := h.comp (Sum.map sec _root_.id) (Function.Injective.sumMap hinj Function.injective_id)
  convert h1 using 1
  funext i
  rcases i with ψ | q
  · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, hsec]
  · rfl

/-- At every round the opened lanes and the upper functionals of the fixed batched vectors
`pt` are linearly independent on the tables with entries in `N`. -/
def FixedIndep (N : Submodule K M) (ρ : ι → Dual K M) :
    {L : ℕ} → {Q : Type} → (Q → Point K M L) → Prop
  | 0, _, _ => True
  | L + 1, Q, pt =>
      LinearIndependent K (fun i : (ι × (Fin L → Fin 2)) ⊕ Q =>
        (Sum.elim (fun p : ι × (Fin L → Fin 2) => openColumn (ρ p.1) p.2)
          (fun q => evalPt (tailPt (pt q))) i).domRestrict (cube N L)) ∧
        FixedIndep N ρ fun q => tailPt (pt q)

/-- **The fixed vectors are independent of the opened lanes at every round**, when the opened
columns and the values functionals of the fixed vectors are linearly independent on `N`. -/
theorem fixedIndep_of_linearIndependent [Fintype ι] (N : Submodule K M) (ρ : ι → Dual K M) :
    ∀ {L : ℕ} {Q : Type} [Fintype Q] (pt : Q → Point K M L),
      LinearIndependent K (fun i : ι ⊕ Q =>
        (Sum.elim ρ (fun q => (pt q).2) i).domRestrict N) → FixedIndep N ρ pt
  | 0, _, _, _, _ => trivial
  | L + 1, Q, _, pt, h => by
    classical
    refine ⟨?_, fixedIndep_of_linearIndependent N ρ (fun q => tailPt (pt q)) h⟩
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    -- On the table with `u` at lane `lam₀` the family reads the columns and the values
    -- functionals at `u`.
    have key : ∀ lam₀ : Fin L → Fin 2, ∀ i : ι ⊕ Q,
        Sum.elim (fun a => g (.inl (a, lam₀)))
          (fun q => g (.inr q) * NovelRows.laneWeight (tailPt (pt q)).1 lam₀) i = 0 := by
      intro lam₀
      refine h _ (LinearMap.ext fun u => ?_)
      have h1 := LinearMap.congr_fun hg ⟨Pi.single lam₀ (u : M), Level0.single_mem_cube N lam₀ u.2⟩
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.domRestrict_apply, Sum.elim_inl,
        Sum.elim_inr, smul_eq_mul, LinearMap.zero_apply, openColumn, LinearMap.comp_apply,
        LinearMap.proj_apply, evalPt, NovelRows.tens_apply, Pi.single_apply, tailPt] at h1 ⊢
      rw [← h1]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single lam₀ (fun lam _ hlam => by simp [hlam])
          (fun hn => absurd (Finset.mem_univ _) hn)]
        simp
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single lam₀ (fun lam _ hlam => by simp [hlam])
          (fun hn => absurd (Finset.mem_univ _) hn)]
        simp [mul_assoc]
    rintro (⟨a, lam⟩ | q)
    · exact key lam (.inl a)
    · have h0 := key 0 (.inr q)
      simpa [NovelRows.laneWeight] using h0

end IndepP

/-! ## The bound -/

section Bound

variable {K M ι σ : Type*} [Field K] [Fintype K] [AddCommGroup M] [Module K M]
  [Module.Finite K M] [Fintype ι] [Fintype σ] [DecidableEq σ]

/-- The number of functionals with a coin over all rounds of a level, with `n` batched vectors
with a coin before its first round: at each round the DEEP points of the round and the batched
vectors. -/
def h2Count : {L : ℕ} → (Fin L → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, deep, n => (deep 0 + n) + h2Count (Fin.tail deep) (n + deep 0)

/-- At every round of a level the opened lanes of `q` columns, `nf` fixed batched vectors, the
DEEP points of the round and the batched vectors with a coin are at most as many as the
dimension `2 ^ L * dimN` of the tables. -/
def Room (q dimN : ℕ) : {L : ℕ} → (Fin L → ℕ) → ℕ → ℕ → Prop
  | 0, _, _, _ => True
  | L + 1, deep, nf, nc =>
      q * 2 ^ L + nf + (deep 0 + nc) ≤ 2 ^ L * dimN ∧ Room q dimN (Fin.tail deep) nf (nc + deep 0)

/-- **The rank condition of level 0 fails with probability at most `h2Count deep n * d / |K|`.**
Let the coins `c f` of a level and its batched vectors depend on uniform field coins `f` as
follows. The batched vectors are fixed points `ptf` and points `ptc q` read at the coin of `q`,
DEEP point `m` of round `k` is the point `ptd k m` read at its coin, and all these coins are
different (`hcoin`). Suppose that the fixed vectors are independent of the opened lanes at
every round (`FixedIndep`), that every `ptc q` has at most `d` roots on a nonzero table that
vanishes where the lowest lane bit is set, that every `ptd k m` has at most `d` roots on a
nonzero table that vanishes where a lane bit up to `k` is set, and that the family of every
round fits in the dimension (`Room`). Then `IndepP` fails with probability at most
`h2Count deep n * d / |K|`, for `n` the number of batched vectors with a coin. -/
theorem indepP_fail_prob_le (N : Submodule K M) (ρ : ι → Dual K M) (d : ℕ) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : (σ → K) → Coins K M L deep) (Qf Qc : Type)
      [Fintype Qf] [Fintype Qc] (ptf : Qf → Point K M L) (ptc : Qc → K → Point K M L)
      (ptd : (k : Fin L) → Fin (deep k) → K → Point K M L)
      (coin : Qc ⊕ (Σ k : Fin L, Fin (deep k)) → σ), Function.Injective coin →
      (∀ f k m, ((c f).dir k m, (c f).base k m) = ptd k m (f (coin (.inr ⟨k, m⟩)))) →
      FixedIndep N ρ ptf → (∀ q, RootsFrom d 1 (ptc q)) →
      (∀ (k : Fin L) (m : Fin (deep k)), RootsFrom d ((k : ℕ) + 1) (ptd k m)) →
      Room (Fintype.card ι) (finrank K ↥N) deep (Fintype.card Qf) (Fintype.card Qc) →
      (uniform (σ → K)).toOuterMeasure
          {f | ¬ IndepP N ρ (c f) (Qf ⊕ Qc)
            (Sum.elim ptf fun q => ptc q (f (coin (.inl q))))} ≤
        ((h2Count deep (Fintype.card Qc) * d : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [IndepP]
  | L + 1, deep, c, Qf, Qc, _, _, ptf, ptc, ptd, coin, hcoin, hptd, hfix, hQ, hD, hroom => by
    classical
    -- The family of the first round, with one index for each functional.
    let F : (ι × (Fin L → Fin 2)) ⊕ Qf → Dual K ↥(cube N L) := fun i =>
      (Sum.elim (fun p : ι × (Fin L → Fin 2) => openColumn (ρ p.1) p.2)
        (fun q => evalPt (tailPt (ptf q))) i).domRestrict (cube N L)
    let coinP : Fin (deep 0) ⊕ Qc → σ :=
      Sum.elim (fun m => coin (.inr ⟨0, m⟩)) fun q => coin (.inl q)
    let ψ : Fin (deep 0) ⊕ Qc → K → Dual K ↥(cube N L) := fun j t =>
      (evalPt (tailPt (Sum.elim (fun m => ptd 0 m) ptc j t))).domRestrict (cube N L)
    have hcoinP : Function.Injective coinP := by
      rintro (m | q) (m' | q') e
      · have := hcoin e
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
        rw [this]
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · have := hcoin e
        simp only [Sum.inl.injEq] at this
        rw [this]
    have h1 : (uniform (σ → K)).toOuterMeasure
        {f | ¬ LinearIndependent K (Sum.elim F fun j => ψ j (f (coinP j)))} ≤
        ((Fintype.card (Fin (deep 0) ⊕ Qc) * d : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      refine indep_extend_fail_prob_le_of_finrank F hfix.1 coinP hcoinP ψ d ?_ ?_
      · rw [finrank_cube]
        simpa [Fintype.card_sum, Fintype.card_prod] using hroom.1
      · intro j v hv
        have hv' : (v : Tab L M) ≠ 0 := fun e => hv (Subtype.ext e)
        have hsupp : ∀ lam : Fin (L + 1) → Fin 2,
            (∃ b : Fin (L + 1), (b : ℕ) < 1 ∧ lam b = 1) →
              tailEmb K L (v : Tab L M) lam = 0 := by
          rintro lam ⟨b, hb, hlam⟩
          have hb0 : b = 0 := Fin.ext (Nat.lt_one_iff.mp hb)
          have h1 : lam 0 = 1 := hb0 ▸ hlam
          simp [tailEmb_apply, h1]
        rcases j with m | q
        · have := hD 0 m (tailEmb K L (v : Tab L M)) (tailEmb_ne_zero L hv') hsupp
          simpa only [ψ, LinearMap.domRestrict_apply, Sum.elim_inl, evalPt_tailPt] using this
        · have := hQ q (tailEmb K L (v : Tab L M)) (tailEmb_ne_zero L hv') hsupp
          simpa only [ψ, LinearMap.domRestrict_apply, Sum.elim_inr, evalPt_tailPt] using this
    -- The later rounds, by induction.
    let coin' : (Qc ⊕ Fin (deep 0)) ⊕ (Σ k : Fin L, Fin (Fin.tail deep k)) → σ :=
      Sum.elim (Sum.elim (fun q => coin (.inl q)) fun m => coin (.inr ⟨0, m⟩))
        fun km => coin (.inr ⟨km.1.succ, km.2⟩)
    have hcoin' : Function.Injective coin' := by
      rintro ((q | m) | ⟨k, m⟩) ((q' | m') | ⟨k', m'⟩) e
      · have := hcoin e
        simp only [Sum.inl.injEq] at this
        rw [this]
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · have := hcoin e
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
        rw [this]
      · exact absurd (congrArg Sigma.fst (Sum.inr.inj (hcoin e))).symm (Fin.succ_ne_zero k')
      · exact absurd (hcoin e) (by simp)
      · exact absurd (congrArg Sigma.fst (Sum.inr.inj (hcoin e))) (Fin.succ_ne_zero k)
      · have h := Sum.inr.inj (hcoin e)
        obtain rfl := Fin.succ_injective _ (congrArg Sigma.fst h)
        have hm : m = m' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        rw [hm]
    have h2 := indepP_fail_prob_le N ρ d (fun f => (c f).tail) Qf (Qc ⊕ Fin (deep 0))
      (fun q => tailPt (ptf q))
      (Sum.elim (fun q t => tailPt (ptc q t)) fun m t => tailPt (ptd 0 m t))
      (fun k m t => tailPt (ptd k.succ m t)) coin' hcoin'
      (fun f k m => congrArg tailPt (hptd f k.succ m)) hfix.2
      (by
        rintro (q | m)
        · exact (RootsFrom.tail (hQ q)).mono (Nat.zero_le 1)
        · exact (RootsFrom.tail (hD 0 m)).mono (Nat.zero_le 1))
      (fun k m => RootsFrom.tail (by simpa using hD k.succ m))
      (by simpa [Fintype.card_sum] using hroom.2)
    -- The union of the two.
    have hsub : {f | ¬ IndepP N ρ (c f) (Qf ⊕ Qc)
          (Sum.elim ptf fun q => ptc q (f (coin (.inl q))))} ⊆
        {f | ¬ LinearIndependent K (Sum.elim F fun j => ψ j (f (coinP j)))} ∪
          {f | ¬ IndepP N ρ (c f).tail (Qf ⊕ (Qc ⊕ Fin (deep 0)))
            (Sum.elim (fun q => tailPt (ptf q)) fun q =>
              Sum.elim (fun q t => tailPt (ptc q t)) (fun m t => tailPt (ptd 0 m t)) q
                (f (coin' (.inl q))))} := by
      intro f hf
      by_contra hne
      rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hne
      obtain ⟨hli, hrec⟩ := hne
      refine hf ⟨?_, ?_⟩
      · refine linearIndependent_pairUppers_of_static N ρ (c f) _ ?_
        have h3 := hli.comp
          (Sum.elim (Sum.elim (fun p => Sum.inl (Sum.inl p)) fun m => Sum.inr (Sum.inl m))
            (Sum.elim (fun q => Sum.inl (Sum.inr q)) fun q => Sum.inr (Sum.inr q)) :
            ((ι × (Fin L → Fin 2)) ⊕ Fin (deep 0)) ⊕ (Qf ⊕ Qc) →
              ((ι × (Fin L → Fin 2)) ⊕ Qf) ⊕ (Fin (deep 0) ⊕ Qc))
          (by rintro ((p | m) | (q | q)) ((p' | m') | (q' | q')) e <;> simp_all)
        convert h3 using 1
        funext i
        rcases i with (p | m) | (q | q)
        · rfl
        · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, ψ, coinP]
          rw [← hptd f 0 m]
          rfl
        · rfl
        · rfl
      · refine IndepP.of_equiv N ρ (c f).tail (Equiv.sumAssoc Qf Qc (Fin (deep 0))).symm _ ?_
        convert hrec using 1
        funext i
        rcases i with q | q | m
        · rfl
        · rfl
        · simp only [Function.comp_apply, Equiv.sumAssoc_symm_apply_inr_inr, Sum.elim_inr,
            coin', Sum.elim_inl]
          rw [← hptd f 0 m]
          rfl
    refine (prob_mono _ hsub).trans ((prob_union_le_add _ h1 h2).trans_eq ?_)
    rw [← add_mul]
    congr 1
    simp only [h2Count, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring

end Bound

/-! ## The test passes when the predicate holds -/

section Test

open RankCheck GoodCheck

variable {B : Type*} [Field B]

/-- A functional on `U` is determined by its values on vectors that span `U`. -/
theorem valuesOn_injective {V : Type*} [AddCommGroup V] [Module B V] (U : Submodule B V)
    (us : List V) (hus : ∀ u ∈ us, u ∈ U) (hspan : U ≤ Submodule.span B {u | u ∈ us}) :
    Function.Injective (valuesOn U us hus) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ => LinearMap.ext fun x => ?_
  have hle : Submodule.span B {u | u ∈ us} ≤ U := Submodule.span_le.mpr hus
  have key : ∀ y (hy : y ∈ Submodule.span B {u | u ∈ us}), φ ⟨y, hle hy⟩ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      have h1 := congrFun hφ j
      simpa [valuesOn, hj] using h1
    | zero => exact map_zero φ
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, hle (add_mem hx hy)⟩ : ↥U) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
      rw [e, map_add, ihx, ihy, add_zero]
    | smul a x hx ih =>
      have e : (⟨a • x, hle (Submodule.smul_mem _ a hx)⟩ : ↥U) = a • ⟨x, hle hx⟩ := rfl
      rw [e, map_smul, ih, smul_zero]
  exact key x (hspan x.2)

/-- The unit tables of vectors that span `N` span the tables with entries in `N`. -/
theorem cube_le_span_tabUnits {M : Type*} [AddCommGroup M] [Module B M] (N : Submodule B M)
    {ns : List M} (hspan : N ≤ Submodule.span B {u | u ∈ ns}) (L : ℕ) :
    cube N L ≤ Submodule.span B {T | T ∈ tabUnits L ns} := by
  classical
  intro T hT
  rw [← Finset.univ_sum_single T]
  refine Submodule.sum_mem _ fun lam _ => ?_
  have h1 : T lam ∈ Submodule.span B {u | u ∈ ns} := hspan (Submodule.mem_pi.mp hT lam trivial)
  have h2 : Submodule.map (LinearMap.single B (fun _ : Fin L → Fin 2 => M) lam)
      (Submodule.span B {u | u ∈ ns}) ≤ Submodule.span B {T | T ∈ tabUnits L ns} := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.subset_span (mem_tabUnits lam hu)
  exact h2 (Submodule.mem_map_of_mem h1)

variable [DecidableEq B]

/-- **The test of a grouped family passes when the family is independent.** The converse of
`GoodCheck.indep_of_check`: let `us` span `U`, let the functionals of the list `gens` be in
the set `T`, and let `en` list indices of the family `f` without repetition. If the functionals
of `T`, each once, and the `f j` are linearly independent on `U`, the grouped rows of `gens`
and the rows of `f` on `en` pass the test. -/
theorem check_of_indep {V J : Type*} [AddCommGroup V] [Module B V] (U : Submodule B V)
    {all us : List V} (hus : ∀ u ∈ us, u ∈ U) (hspan : U ≤ Submodule.span B {u | u ∈ us})
    (T : Set (Dual B V)) (gens : List (Dual B V)) (hT : ∀ ψ ∈ gens, ψ ∈ T) (f : J → Dual B V)
    (en : List J) (hen : en.Nodup)
    (h : LinearIndependent B fun i : ↥T ⊕ J =>
      (Sum.elim (fun ψ : ↥T => (ψ : Dual B V)) f i).domRestrict U) :
    indepCheck ((keyed all us gens).map Prod.snd ++ en.map fun j => rowOn us (f j)) = true := by
  refine indepCheck_of_linearIndependent ?_
  have hΦ := h.map' (valuesOn U us hus)
    (LinearMap.ker_eq_bot.mpr (valuesOn_injective U us hus hspan))
  set Φ : ↥T ⊕ J → ℕ → B := (valuesOn U us hus) ∘ fun i : ↥T ⊕ J =>
    (Sum.elim (fun ψ : ↥T => (ψ : Dual B V)) f i).domRestrict U with hΦdef
  have hinj : Function.Injective Φ := hΦ.injective
  have hA : ∀ x ∈ keyed all us gens, ∃ ψ, ∃ hψ : ψ ∈ T,
      x = (rowOn all ψ, rowOn us ψ) ∧ vec x.2 = Φ (.inl ⟨ψ, hψ⟩) := by
    intro x hx
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    exact ⟨ψ, hT ψ hψ, rfl, (valuesOn_domRestrict U us hus ψ).symm⟩
  have hB : ∀ j, vec (rowOn us (f j)) = Φ (.inr j) := fun j =>
    (valuesOn_domRestrict U us hus (f j)).symm
  set rows := (keyed all us gens).map Prod.snd ++ en.map fun j => rowOn us (f j) with hrows
  have hnd : (rows.map vec).Nodup := by
    rw [hrows, List.map_append, List.map_map, List.map_map]
    refine List.Nodup.append ?_ ?_ ?_
    · refine List.Nodup.map_on (fun x hx y hy e => ?_) (List.nodup_dedup _)
      obtain ⟨ψ, hψ, rfl, hx'⟩ := hA x hx
      obtain ⟨ψ', hψ', rfl, hy'⟩ := hA y hy
      simp only [Function.comp_apply] at e
      rw [hx', hy'] at e
      have := hinj e
      simp only [Sum.inl.injEq, Subtype.mk.injEq] at this
      rw [this]
    · refine List.Nodup.map_on (fun j _ j' _ e => ?_) hen
      simp only [Function.comp_apply] at e
      rw [hB, hB] at e
      exact Sum.inr_injective (hinj e)
    · intro a ha hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, -, e⟩ := List.mem_map.mp hb
      obtain ⟨ψ, hψ, -, hx'⟩ := hA x hx
      simp only [Function.comp_apply] at e
      rw [hx', hB] at e
      exact absurd (hinj e) (by simp)
  have hmem : ∀ x ∈ rows.map vec, x ∈ Set.range Φ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
      obtain ⟨ψ, hψ, -, hy'⟩ := hA y hy
      exact ⟨_, hy'.symm⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      exact ⟨_, (hB j).symm⟩
  have hsub : LinearIndependent B ((↑) : {x | x ∈ rows.map vec} → ℕ → B) :=
    (LinearIndependent.linearIndepOn_id hΦ).mono fun x hx => hmem x hx
  refine hsub.comp (fun i : Fin rows.length =>
    (⟨vec rows[i], List.mem_map.mpr ⟨rows[i], List.getElem_mem _, rfl⟩⟩ :
      {x | x ∈ rows.map vec})) fun i j hij => ?_
  have h1 : (rows.map vec)[(i : ℕ)]'(by simp) = (rows.map vec)[(j : ℕ)]'(by simp) := by
    simpa using congrArg Subtype.val hij
  exact Fin.ext (hnd.getElem_inj_iff.mp h1)

variable {M : Type*} [AddCommGroup M] [Module B M] {q : ℕ}

omit [DecidableEq B] in
/-- A functional of the list of pair upper functionals is one of them. -/
theorem mem_pairUppers_of_mem_pairUpperList (ρ : Fin q → Dual B M) {L : ℕ}
    {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep) {ψ : Dual B (Tab L M)}
    (hψ : ψ ∈ pairUpperList ρ c) : ψ ∈ pairUppers ρ c := by
  rcases List.mem_append.mp hψ with h | h
  · obtain ⟨a, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨lam, -, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨(a, lam), rfl⟩
  · obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨m, rfl⟩

omit [DecidableEq B] in
/-- The list of the batched vectors after a round has no repetition if the list before it has
none. -/
theorem nodup_nextEnum {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Level0.Batch B M (L + 1)) {en : List st.Q} (hen : en.Nodup) :
    (nextEnum c st en).Nodup := by
  refine List.Nodup.append (hen.map Sum.inl_injective)
    ((List.nodup_finRange _).map Sum.inr_injective) ?_
  intro a ha hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨m, -, e⟩ := List.mem_map.mp hb
  exact absurd e (by simp)

/-- **The test of the rounds of level 0 passes when `Level0.Indep` holds.** The converse of
`GoodCheck.indep_of_indepLevelCheck`: let the vectors `ns` span `N` and let `en` list the
batched vectors without repetition. -/
theorem indepLevelCheck_of_indep (N : Submodule B M) {all ns : List M} (hns : ∀ u ∈ ns, u ∈ N)
    (hspan : N ≤ Submodule.span B {u | u ∈ ns}) (ρ : Fin q → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (st : Level0.Batch B M L)
      (en : List st.Q), en.Nodup → Level0.Indep N ρ c st →
      indepLevelCheck all ns ρ c st en = true
  | 0, _, _, _, _, _, _ => rfl
  | L + 1, _, c, st, en, hen, h => by
    rw [Level0.Indep] at h
    simp only [indepLevelCheck, Bool.and_eq_true]
    exact ⟨check_of_indep (cube N L) (tabUnits_mem_cube N hns) (cube_le_span_tabUnits N hspan L)
        (pairUppers ρ c) _ (fun ψ hψ => mem_pairUppers_of_mem_pairUpperList ρ c hψ) _ en hen h.1,
      indepLevelCheck_of_indep N hns hspan ρ c.tail (st.next c) _ (nodup_nextEnum c st hen) h.2⟩

end Test

end PQZcash.Hinoki.ZK.GoodProb

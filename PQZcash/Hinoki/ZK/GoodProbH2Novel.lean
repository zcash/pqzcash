module

public import Mathlib.Algebra.Polynomial.Expand
public import PQZcash.Hinoki.ZK.GoodProbH2

@[expose] public section

/-!
# The rank condition of level 0 fails rarely for the coins of the novel basis

This file instantiates `GoodProbH2.indepP_fail_prob_le` at the coins `NovelCoins.novelCoins` of
an opening: `GoodS.H2`, the rank condition of level 0 in the public predicate, fails with
probability at most `h2Count · 2 ^ lanes₀ · 2 ^ lanes₁ · finalWords / |B|` over the field
coins, for all opened positions. This is completeness of the retry policy. It says nothing
about hiding.

## Why the roots are few

A binding point `z` reads lane `j` of level 0 against `z ^ j` and the lane polynomial at
`z ^ 2 ^ lanes₀`. A DEEP point `ζ` of round `k ≥ 1` reads the folded table against the basis
polynomials at `ζ`, and one of round `0` is an interleaved evaluation on half as many lanes.
In each case the value on a table `W` is a polynomial in the coin whose terms, one for each
entry of `W`, have different degrees (`rootsFrom_of_poly`). So it is not zero when `W ≠ 0`, and
its degree is below `2 ^ lanes₀ · 2 ^ lanes₁ · finalWords`.

## Results

* `rootsFrom_of_poly`: the bound on roots for a point whose directions and values functional
  are polynomials of the coin with the degrees above.
* `linearIndependent_shiftPoint_cubeMid`: the functionals of distinct points are linearly
  independent on the cube tables, when the cube blocks are the first blocks of the final index
  and the points are at most as many as the cube has coefficients in a lane.
* `h2_fail_pins_prob_le`: for given binding points `z` that are different and whose powers
  `z i ^ 2 ^ lanes₀` are not opened positions, with `h2Count G.deep₀ 0`.
* `h2Check_fail_pins_prob_le`: the same for the test `h2Check` of the public check, the first factor
  of `rankCheck`, in place of the predicate.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle LinearMap Module Polynomial Fold Peel Level Disclosures LayoutS GoodCheck
  NovelCoins Novel NovelRows
open scoped ENNReal

/-! ## Points that are polynomials of their coin -/

section Poly

variable {K M ι₀ : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype ι₀]

/-- A root bound `d` gives every larger bound `d'`. Brings the root bounds of the points of a
level to one common bound. -/
theorem RootsFrom.mono_bound {d d' j : ℕ} {L : ℕ} {p : K → Point K M L} (h : RootsFrom d j p)
    (hd : d ≤ d') : RootsFrom d' j p :=
  fun W hW hsupp => (h W hW hsupp).trans hd

/-- Two numbers `a + e * i` with `a < e` are equal only if their parts are. -/
theorem add_mul_inj {e a a' i i' : ℕ} (ha : a < e) (ha' : a' < e)
    (h : a + e * i = a' + e * i') : a = a' ∧ i = i' := by
  have h1 := congrArg (· % e) h
  have h2 := congrArg (· / e) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h1
  have he : 0 < e := by omega
  simp only [Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha',
    zero_add] at h2
  exact ⟨h1, h2⟩

/-- The number of a lane determines the lane. -/
theorem laneVal_injective (L : ℕ) : Function.Injective (laneVal (L := L)) := fun _ _ h =>
  finFunctionFinEquiv.injective (Fin.ext h)

/-- **A point with polynomial directions and values has few roots.** Let the direction of the
point `p t` on lane bit `b` be the value at `t` of a polynomial of degree `2 ^ (b - j₀)`, for
`b ≥ j₀`. Let its values functional be `U ↦ Σ_x coord x U · basePoly x (t)` for coordinates
`coord` that separate the values and polynomials `basePoly x` of degree `2 ^ (L - j₀) · idx x`,
with `idx` injective and below `Mx`. Then on a nonzero table that vanishes on the lanes with a
set bit below `j₀` the functional of `p t` is a nonzero polynomial in `t` of degree at most
`2 ^ (L - j₀) · Mx`: its terms have different degrees. -/
theorem rootsFrom_of_poly (coord : ι₀ → Dual K M) (hcoord : ∀ U : M, (∀ x, coord x U = 0) → U = 0)
    {L : ℕ} (j₀ : ℕ) (hj : j₀ ≤ L) (dirPoly : Fin L → K[X]) (basePoly : ι₀ → K[X]) (idx : ι₀ → ℕ)
    (hidx : Function.Injective idx) (Mx : ℕ) (hMx : ∀ x, idx x < Mx)
    (hdir : ∀ b : Fin L, j₀ ≤ (b : ℕ) →
      (dirPoly b).natDegree = 2 ^ ((b : ℕ) - j₀) ∧ dirPoly b ≠ 0)
    (hbase : ∀ x, (basePoly x).natDegree = 2 ^ (L - j₀) * idx x ∧ basePoly x ≠ 0)
    (p : K → Point K M L) (hp1 : ∀ t b, (p t).1 b = (dirPoly b).eval t)
    (hp2 : ∀ t U, (p t).2 U = ∑ x, coord x U * (basePoly x).eval t) :
    RootsFrom (2 ^ (L - j₀) * Mx) j₀ p := by
  classical
  intro W hW hsupp
  set E := 2 ^ (L - j₀) with hE
  -- The polynomial of a lane, and the polynomial of the table.
  let Y : (Fin L → Fin 2) → K[X] := fun lam => ∏ b, if lam b = 1 then dirPoly b else 1
  let f : (Fin L → Fin 2) × ι₀ → K[X] := fun z =>
    C (coord z.2 (W z.1)) * (Y z.1 * basePoly z.2)
  let A : (Fin L → Fin 2) → ℕ := fun lam => ∑ b : Fin L, if lam b = 1 then 2 ^ ((b : ℕ) - j₀) else 0
  have heval : ∀ t, evalPt (p t) W = (∑ z, f z).eval t := by
    intro t
    rw [evalPt, tens_apply, Fintype.sum_prod_type, eval_finsetSum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hw : laneWeight (p t).1 lam = (Y lam).eval t := by
      simp only [laneWeight, Y, eval_prod, hp1]
      refine Finset.prod_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [hp2, hw, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [f, eval_mul, eval_C]
    ring
  -- A lane on which the table is not zero has no set bit below `j₀`.
  have hlow : ∀ lam, W lam ≠ 0 → ∀ b : Fin L, lam b = 1 → j₀ ≤ (b : ℕ) := by
    intro lam hlam b hb
    by_contra hlt
    exact hlam (hsupp lam ⟨b, not_le.mp hlt, hb⟩)
  have hY : ∀ lam, W lam ≠ 0 → Y lam ≠ 0 ∧ (Y lam).natDegree = A lam := by
    intro lam hlam
    have hne : ∀ b ∈ (Finset.univ : Finset (Fin L)),
        (if lam b = 1 then dirPoly b else 1) ≠ 0 := by
      intro b _
      split_ifs with hb
      · exact (hdir b (hlow lam hlam b hb)).2
      · exact one_ne_zero
    refine ⟨Finset.prod_ne_zero_iff.mpr hne, ?_⟩
    rw [natDegree_prod _ _ hne]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · exact (hdir b (hlow lam hlam b hb)).1
    · exact natDegree_one
  have hA : ∀ lam, W lam ≠ 0 → 2 ^ j₀ * A lam = laneVal lam := by
    intro lam hlam
    rw [laneVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : lam b = 1
    · have := hlow lam hlam b hb
      simp only [hb, ↓reduceIte]
      rw [← pow_add, Nat.add_sub_cancel' this]
      simp
    · have h0 : lam b = 0 := by
        generalize lam b = c at hb
        fin_cases c
        · rfl
        · exact absurd rfl hb
      simp [h0]
  have hAlt : ∀ lam, W lam ≠ 0 → A lam < E := by
    intro lam hlam
    have h1 : laneVal lam < 2 ^ L := sum_bits_lt lam
    rw [← hA lam hlam, ← Nat.add_sub_cancel' hj, pow_add] at h1
    simpa [hE] using Nat.lt_of_mul_lt_mul_left h1
  have hcW : ∀ z : (Fin L → Fin 2) × ι₀, f z ≠ 0 → W z.1 ≠ 0 := by
    intro z hz hW0
    exact hz (by simp [f, hW0])
  have hdeg : ∀ z : (Fin L → Fin 2) × ι₀, f z ≠ 0 →
      (f z).natDegree = A z.1 + E * idx z.2 := by
    intro z hz
    have hc : coord z.2 (W z.1) ≠ 0 := fun h0 => hz (by simp [f, h0])
    obtain ⟨hY0, hYd⟩ := hY z.1 (hcW z hz)
    rw [natDegree_C_mul hc, natDegree_mul hY0 (hbase z.2).2, hYd, (hbase z.2).1]
  -- Some term is not zero, and the terms that are not zero have different degrees.
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam, W lam ≠ 0 := by
    by_contra hne
    exact hW (funext fun lam => not_not.mp fun h => hne ⟨lam, h⟩)
  obtain ⟨x₀, hx₀⟩ : ∃ x, coord x (W lam₀) ≠ 0 := by
    by_contra hne
    exact hlam₀ (hcoord _ fun x => not_not.mp fun h => hne ⟨x, h⟩)
  have hf₀ : f (lam₀, x₀) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hx₀) (mul_ne_zero (hY lam₀ hlam₀).1 (hbase x₀).2)
  have hpair : Set.Pairwise {z | z ∈ (Finset.univ : Finset ((Fin L → Fin 2) × ι₀)) ∧ f z ≠ 0}
      (Function.onFun Ne (degree ∘ f)) := by
    rintro z ⟨-, hz⟩ z' ⟨-, hz'⟩ hne hd
    simp only [Function.comp_apply, degree_eq_natDegree hz, degree_eq_natDegree hz',
      Nat.cast_inj] at hd
    rw [hdeg z hz, hdeg z' hz'] at hd
    obtain ⟨h1, h2⟩ := add_mul_inj (hAlt z.1 (hcW z hz)) (hAlt z'.1 (hcW z' hz')) hd
    have h3 : laneVal z.1 = laneVal z'.1 := by
      rw [← hA z.1 (hcW z hz), ← hA z'.1 (hcW z' hz'), h1]
    exact hne (Prod.ext (laneVal_injective L h3) (hidx h2))
  have hP : (∑ z, f z) ≠ 0 := by
    intro h0
    have h1 := degree_sum_eq_of_disjoint f Finset.univ hpair
    rw [h0, degree_zero] at h1
    have h2 : (f (lam₀, x₀)).degree ≤ ⊥ := h1 ▸ Finset.le_sup (f := fun z => (f z).degree)
      (Finset.mem_univ (lam₀, x₀))
    exact hf₀ (degree_eq_bot.mp (le_bot_iff.mp h2))
  have hPd : (∑ z, f z).natDegree ≤ E * Mx := by
    refine natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
    by_cases hz : f z = 0
    · rw [hz, natDegree_zero]
      exact Nat.zero_le _
    · rw [hdeg z hz]
      have h1 := hAlt z.1 (hcW z hz)
      have h2 : idx z.2 + 1 ≤ Mx := hMx z.2
      calc A z.1 + E * idx z.2 ≤ E + E * idx z.2 := by omega
        _ = E * (idx z.2 + 1) := by ring
        _ ≤ E * Mx := Nat.mul_le_mul_left E h2
  have hset : {t : K | evalPt (p t) W = 0} = {t : K | (∑ z, f z).eval t = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, heval]
  rw [hset]
  exact (ncard_eval_eq_zero_le hP).trans hPd

end Poly

/-! ## The points of level 0 -/

section Points

variable {B : Type*} [Field B] (β : ℕ → B) (G : Geometry)

/-- A coordinate of a message of level 1: its entry at a lane and an index. -/
def midCoord (x : (Fin G.lanes₁ → Fin 2) × Fin G.finalWords) : Dual B (Mid B G) :=
  (LinearMap.proj x.2 : Final B G →ₗ[B] B) ∘ₗ (LinearMap.proj x.1 : Mid B G →ₗ[B] Final B G)

/-- A message of level 1 whose coordinates are all `0` is `0`: the coordinates separate the
messages, as `rootsFrom_of_poly` needs. -/
theorem midCoord_sep (U : Mid B G) (h : ∀ x, midCoord G x U = 0) : U = 0 :=
  funext fun lam => funext fun i => h (lam, i)

/-- The flat index of a coordinate of a message of level 1. -/
def midIdx (x : (Fin G.lanes₁ → Fin 2) × Fin G.finalWords) : ℕ :=
  laneVal x.1 + 2 ^ G.lanes₁ * (x.2 : ℕ)

/-- Distinct coordinates have distinct flat indices, so they carry distinct basis polynomials
in `rootsFrom_deepPt₀`. -/
theorem midIdx_injective : Function.Injective (midIdx G) := fun x y h =>
  (flatIdx G.lanes₁ G.finalWords).injective
    (Fin.ext ((flatIdx_val _ _ x.1 x.2).trans (h.trans (flatIdx_val _ _ y.1 y.2).symm)))

/-- The flat index of a coordinate is below the length `2 ^ lanes₁ * finalWords` of a message
of level 1. -/
theorem midIdx_lt (x : (Fin G.lanes₁ → Fin 2) × Fin G.finalWords) :
    midIdx G x < 2 ^ G.lanes₁ * G.finalWords := by
  have h := (flatIdx G.lanes₁ G.finalWords (x.1, x.2)).isLt
  rw [flatIdx_val] at h
  exact h

/-- The functional of `shiftPoint` on a message of level 1, coordinate by coordinate. -/
theorem evalPt_shiftPoint_coord (s : ℕ) (y : B) (U : Mid B G) :
    evalPt (shiftPoint β s G.lanes₁ G.finalWords y) U =
      ∑ x, midCoord G x U * (Xpoly β (2 ^ s * midIdx G x)).eval y := by
  rw [evalPt_shiftPoint, Fintype.sum_prod_type]
  rfl

/-- The binding point `z` as a tensor point on the lanes of level 0: lane bit `b` has the
direction `z ^ 2 ^ b`, and the values are read at `z ^ 2 ^ lanes₀`. -/
def pinPt (z : B) : Point B (Mid B G) G.lanes₀ :=
  (fun b => z ^ 2 ^ (b : ℕ), evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (z ^ 2 ^ G.lanes₀)))

/-- DEEP point `ζ` of round `k` of level 0 as a tensor point on the lanes of level 0, as
`NovelCoins.novelCoins` builds it. The round reads its directions above lane bit `k` only. -/
def deepPt₀ (k : Fin G.lanes₀) (ζ : B) : Point B (Mid B G) G.lanes₀ :=
  (fun b => if (k : ℕ) = 0 then ζ ^ 2 ^ ((b : ℕ) - 1) else shatVal β ((b : ℕ) - (k + 1)) ζ,
    evalPt (if (k : ℕ) = 0 then shiftPoint β 0 G.lanes₁ G.finalWords (ζ ^ 2 ^ (G.lanes₀ - 1))
      else shiftPoint β (G.lanes₀ - (k + 1)) G.lanes₁ G.finalWords ζ))

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **A DEEP point of round `k` of level 0 has at most `2 ^ lanes₀ · 2 ^ lanes₁ · finalWords`
roots** on a nonzero table that vanishes on the lanes with a set bit up to `k`. -/
theorem rootsFrom_deepPt₀ (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₀ ≤ n) (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n)
    (k : Fin G.lanes₀) :
    RootsFrom (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) ((k : ℕ) + 1) (deepPt₀ β G k) := by
  have hpow : ∀ j : ℕ, 2 ^ (G.lanes₀ - j) * (2 ^ G.lanes₁ * G.finalWords) ≤
      2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords) := fun j =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
  have hlt : ∀ (j : ℕ) x, 2 ^ (G.lanes₀ - j) * midIdx G x < 2 ^ n := fun j x => by
    have h1 := midIdx_lt G x
    have h2 := hpow j
    have h3 : 2 ^ (G.lanes₀ - j) * midIdx G x <
        2 ^ (G.lanes₀ - j) * (2 ^ G.lanes₁ * G.finalWords) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have h4 : 2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords) =
        2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords := by rw [pow_add, mul_assoc]
    omega
  by_cases hk : (k : ℕ) = 0
  · have h := rootsFrom_of_poly (midCoord G) (midCoord_sep G) (L := G.lanes₀) 1 k.pos
      (fun b => (X : B[X]) ^ 2 ^ ((b : ℕ) - 1))
      (fun x => expand B (2 ^ (G.lanes₀ - 1)) (Xpoly β (2 ^ 0 * midIdx G x))) (midIdx G)
      (midIdx_injective G) _ (midIdx_lt G)
      (fun b _ => ⟨by simp, pow_ne_zero _ X_ne_zero⟩)
      (fun x => ⟨by
          have h0 : 2 ^ 0 * midIdx G x < 2 ^ n := by simpa using hlt G.lanes₀ x
          rw [natDegree_expand, natDegree_Xpoly β hβ h0]
          simp [mul_comm],
        (expand_ne_zero (by positivity)).mpr
          (Xpoly_ne_zero β hβ (by simpa using hlt G.lanes₀ x))⟩)
      (deepPt₀ β G k) (fun t b => by simp [deepPt₀, hk])
      (fun t U => by
        simp only [deepPt₀, hk, ↓reduceIte, evalPt_shiftPoint_coord, expand_eval])
    rw [hk]
    exact h.mono_bound (hpow 1)
  · have h := rootsFrom_of_poly (midCoord G) (midCoord_sep G) (L := G.lanes₀) ((k : ℕ) + 1)
      k.isLt (fun b => Shat β ((b : ℕ) - ((k : ℕ) + 1)))
      (fun x => Xpoly β (2 ^ (G.lanes₀ - ((k : ℕ) + 1)) * midIdx G x)) (midIdx G)
      (midIdx_injective G) _ (midIdx_lt G)
      (fun b _ => by
        have hb : (b : ℕ) - ((k : ℕ) + 1) < n := by
          have := b.isLt
          omega
        exact ⟨natDegree_Shat β hβ hb, Shat_ne_zero β hβ hb⟩)
      (fun x => ⟨natDegree_Xpoly β hβ (hlt _ x), Xpoly_ne_zero β hβ (hlt _ x)⟩)
      (deepPt₀ β G k) (fun t b => by simp [deepPt₀, hk, shatVal_eq])
      (fun t U => by
        simp only [deepPt₀, hk, ↓reduceIte, evalPt_shiftPoint_coord])
    exact h.mono_bound (hpow _)

end Points

/-! ## Distinct points are independent on the cube -/

section CubeMid

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry} (S : Placement G)

/-- There are at most as many cube blocks as final words: the cube blocks and the other blocks
together number the final words (`S.blk`). -/
theorem cubeBlocks_le : S.cubeBlocks ≤ G.finalWords := by
  have h := Fintype.card_congr S.blk
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- The message of level 1 on the cube blocks whose coefficients on the flat index are `c`. -/
def cubeTable : (Fin (2 ^ G.lanes₁ * S.cubeBlocks) → B) →ₗ[B] Mid B G where
  toFun c := fun lam i =>
    if h : (i : ℕ) < S.cubeBlocks then c (flatIdx G.lanes₁ S.cubeBlocks (lam, ⟨i, h⟩)) else 0
  map_add' c c' := by
    funext lam i
    by_cases h : (i : ℕ) < S.cubeBlocks <;> simp [h]
  map_smul' a c := by
    funext lam i
    by_cases h : (i : ℕ) < S.cubeBlocks <;> simp [h]

/-- An entry of `cubeTable S c`: the coefficient at its flat index on a cube block, and `0`
past the cube blocks. -/
theorem cubeTable_apply (c : Fin (2 ^ G.lanes₁ * S.cubeBlocks) → B) (lam : Fin G.lanes₁ → Fin 2)
    (i : Fin G.finalWords) :
    cubeTable S c lam i =
      if h : (i : ℕ) < S.cubeBlocks then c (flatIdx G.lanes₁ S.cubeBlocks (lam, ⟨i, h⟩))
      else 0 := rfl

/-- If the cube blocks are the first blocks of the final index, `cubeTable` is a cube table. -/
theorem cubeTable_mem (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (c : Fin (2 ^ G.lanes₁ * S.cubeBlocks) → B) : cubeTable S c ∈ cubeMid S := by
  refine Submodule.mem_pi.mpr fun lam _ s => ?_
  have h : ¬ ((S.blk (.inr s) : Fin G.finalWords) : ℕ) < S.cubeBlocks := not_lt.mpr (hS s)
  simp [cubeTable_apply, h]

/-- Distinct coefficients give distinct cube tables. With `cubeTable_mem` this bounds the
dimension of the cube tables from below (`le_finrank_cubeMid`). -/
theorem cubeTable_injective : Function.Injective (cubeTable (B := B) S) := by
  intro c c' h
  funext k
  obtain ⟨⟨lam, i⟩, rfl⟩ := (flatIdx G.lanes₁ S.cubeBlocks).surjective k
  have h1 := congrFun (congrFun h lam) ⟨i, i.isLt.trans_le (cubeBlocks_le S)⟩
  simpa [cubeTable_apply] using h1

/-- The cube tables have at least `2 ^ lanes₁ · cubeBlocks` dimensions, when the cube blocks
are the first blocks of the final index. -/
theorem le_finrank_cubeMid (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) :
    2 ^ G.lanes₁ * S.cubeBlocks ≤ finrank B ↥(cubeMid (B := B) S) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (cubeTable (B := B) S).codRestrict (cubeMid S) (cubeTable_mem S hS))
    (fun c c' e => cubeTable_injective S (congrArg Subtype.val e))
  simpa using h

/-- A point reads `cubeTable S c` as the polynomial with the coefficients `c` in the basis. -/
theorem evalPt_shiftPoint_cubeTable (c : Fin (2 ^ G.lanes₁ * S.cubeBlocks) → B) (y : B) :
    evalPt (shiftPoint β 0 G.lanes₁ G.finalWords y) (cubeTable S c) =
      ∑ k, c k * (Xpoly β k).eval y := by
  rw [evalPt_shiftPoint]
  have hle := cubeBlocks_le S
  have inner : ∀ lam : Fin G.lanes₁ → Fin 2,
      ∑ i : Fin G.finalWords, cubeTable S c lam i *
          (Xpoly β (2 ^ 0 * (laneVal lam + 2 ^ G.lanes₁ * i))).eval y =
        ∑ i : Fin S.cubeBlocks, c (flatIdx G.lanes₁ S.cubeBlocks (lam, i)) *
          (Xpoly β (flatIdx G.lanes₁ S.cubeBlocks (lam, i))).eval y := by
    intro lam
    let g : ℕ → B := fun i =>
      if h : i < S.cubeBlocks then c (flatIdx G.lanes₁ S.cubeBlocks (lam, ⟨i, h⟩)) *
        (Xpoly β (laneVal lam + 2 ^ G.lanes₁ * i)).eval y else 0
    have h1 : ∀ i : Fin G.finalWords, cubeTable S c lam i *
        (Xpoly β (2 ^ 0 * (laneVal lam + 2 ^ G.lanes₁ * i))).eval y = g i := by
      intro i
      by_cases h : (i : ℕ) < S.cubeBlocks <;> simp [cubeTable_apply, g, h]
    have h2 : ∀ i : Fin S.cubeBlocks, c (flatIdx G.lanes₁ S.cubeBlocks (lam, i)) *
        (Xpoly β (flatIdx G.lanes₁ S.cubeBlocks (lam, i))).eval y = g i := by
      intro i
      simp only [g, i.isLt, ↓reduceDIte, Fin.eta]
      rw [flatIdx_val]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i,
      Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hle) fun i _ hi => ?_).symm
    have hi' : ¬ i < S.cubeBlocks := by simpa using hi
    simp only [g, hi', ↓reduceDIte]
  rw [Finset.sum_congr rfl fun lam _ => inner lam,
    ← Fintype.sum_prod_type' (f := fun (lam : Fin G.lanes₁ → Fin 2) (i : Fin S.cubeBlocks) =>
      c (flatIdx G.lanes₁ S.cubeBlocks (lam, i)) *
        (Xpoly β (flatIdx G.lanes₁ S.cubeBlocks (lam, i))).eval y)]
  exact Fintype.sum_equiv (flatIdx G.lanes₁ S.cubeBlocks) _
    (fun k => c k * (Xpoly β k).eval y) fun x => rfl

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **The functionals of distinct points are linearly independent on the cube tables.** Let
the cube blocks be the first blocks of the final index, and let `y` be at most
`2 ^ lanes₁ · cubeBlocks ≤ 2 ^ n` distinct points. On a cube table a point evaluates a
polynomial of degree below `2 ^ lanes₁ · cubeBlocks`, and such a polynomial interpolates. -/
theorem linearIndependent_shiftPoint_cubeMid
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (hm : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n)
    {ι : Type*} [Fintype ι] (y : ι → B) (hy : Function.Injective y)
    (hcard : Fintype.card ι ≤ 2 ^ G.lanes₁ * S.cubeBlocks) :
    LinearIndependent B fun a =>
      (evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (y a))).domRestrict (cubeMid S) := by
  classical
  have hP : (Finset.univ.image y).card ≤ 2 ^ G.lanes₁ * S.cubeBlocks :=
    Finset.card_image_le.trans (by simpa using hcard)
  have hex : ∀ j : ι, ∃ c : Fin (2 ^ G.lanes₁ * S.cubeBlocks) → B,
      ∑ i, c i * (Xpoly β i).eval (y j) = 1 ∧
        ∀ p' ∈ Finset.univ.image y, p' ≠ y j → ∑ i, c i * (Xpoly β i).eval p' = 0 :=
    fun j => exists_interpolant β hβ hm hP (Finset.mem_image_of_mem y (Finset.mem_univ j))
  choose c hc1 hc0 using hex
  -- `V` is given: inferred from `cubeMid S`, its instances cost a timeout.
  refine Level0.linearIndependent_domRestrict_of_eval (V := Mid B G) (cubeMid S) _
    (fun j => cubeTable S (c j)) (fun j => cubeTable_mem S hS (c j)) fun i j => ?_
  rw [evalPt_shiftPoint_cubeTable]
  by_cases hij : i = j
  · simp [hij, hc1]
  · simp [hc0 j (y i) (Finset.mem_image_of_mem y (Finset.mem_univ i)) (hy.ne hij), hij]

end CubeMid

/-! ## The opened positions are distinct field elements -/

section Positions

variable {B : Type*} [Field B] [Module (ZMod 2) B] (β : ℕ → B) {n : ℕ}

/-- The field element of an index below `2 ^ n` is the combination of `β 0, …, β (n - 1)` with
its bits. -/
theorem bitsPoint_eq_sum {i : ℕ} (hi : i < 2 ^ n) :
    bitsPoint β i = ∑ b : Fin n, (if i.testBit b then (1 : ZMod 2) else 0) • β b := by
  have hz : ∀ b : ℕ, i ≤ b ∨ n ≤ b → (if i.testBit b then β b else 0) = 0 := by
    intro b hb
    have hlt : i < 2 ^ b := by
      rcases hb with hb | hb
      · exact hb.trans_lt b.lt_two_pow_self
      · exact hi.trans_le (Nat.pow_le_pow_right two_pos hb)
    simp [Nat.testBit_lt_two_pow hlt]
  have h1 : bitsPoint β i = ∑ b ∈ Finset.range (max i n), if i.testBit b then β b else 0 :=
    Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun b _ hb =>
      hz b (Or.inl (by simpa using hb))
  have h2 : ∑ b ∈ Finset.range n, (if i.testBit b then β b else 0) =
      ∑ b ∈ Finset.range (max i n), if i.testBit b then β b else 0 :=
    Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) fun b _ hb =>
      hz b (Or.inr (by simpa using hb))
  rw [h1, ← h2, Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- **Different indices below `2 ^ n` are different field elements**, when `β 0, …, β (n - 1)`
are linearly independent over `ZMod 2`. -/
theorem bitsPoint_inj (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {i j : ℕ}
    (hi : i < 2 ^ n) (hj : j < 2 ^ n) (h : bitsPoint β i = bitsPoint β j) : i = j := by
  rw [bitsPoint_eq_sum β hi, bitsPoint_eq_sum β hj, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  have h0 := Fintype.linearIndependent_iff.mp hβ _ h
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < n
  · have h1 := h0 ⟨b, hb⟩
    simp only at h1
    cases hib : i.testBit b <;> cases hjb : j.testBit b <;> simp_all
  · have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right two_pos (not_lt.mp hb)
    rw [Nat.testBit_lt_two_pow (hi.trans_le hpow), Nat.testBit_lt_two_pow (hj.trans_le hpow)]

/-- The field elements of a set of positions below `2 ^ n` are distinct. -/
theorem posOf_injective (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {P q : ℕ}
    (hP : P ≤ 2 ^ n) (s : PosSet P q) : Function.Injective (posOf β s) := by
  intro a a' h
  have h1 := bitsPoint_inj β hβ ((s.1.orderEmbOfFin s.2 a).isLt.trans_le hP)
    ((s.1.orderEmbOfFin s.2 a').isLt.trans_le hP) h
  exact (s.1.orderEmbOfFin s.2).injective (Fin.ext h1)

end Positions

/-! ## The rank condition of level 0 -/

section H2

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry} (S : Placement G)

/-- The cube vectors of the final message are spanned by the unit vectors of the cube blocks. -/
theorem cubeFinal_le_span :
    cubeFinal (B := B) S ≤ Submodule.span B {u | u ∈ cubeFinalUnits (B := B) S} := by
  classical
  intro t ht
  rw [← Finset.univ_sum_single t]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨x, rfl⟩ := S.blk.surjective j
  rcases x with i | s
  · have e : (Pi.single (S.blk (.inl i)) (t (S.blk (.inl i))) : Final B G) =
        t (S.blk (.inl i)) • Pi.single (S.blk (.inl i)) 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  · rw [ht s, Pi.single_zero]
    exact Submodule.zero_mem _

/-- `Room` holds for every larger dimension `dimN'`. Moves a room hypothesis stated with a
number of words to the dimension of the cube tables (`le_finrank_cubeMid`), here and in
`CoinFreeCantor.lean`. -/
theorem Room.mono_dim {q dimN dimN' : ℕ} (hd : dimN ≤ dimN') :
    ∀ {L : ℕ} {deep : Fin L → ℕ} {nf nc : ℕ}, Room q dimN deep nf nc → Room q dimN' deep nf nc
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, h => ⟨h.1.trans (Nat.mul_le_mul_left _ hd), Room.mono_dim hd h.2⟩

/-- The test of `H2` in the public check, with or without pruning: the first factor of
`rankCheck`. -/
def h2Check [DecidableEq B] (S : Placement G) (κ : Coins B G) : Bool :=
  indepLevelCheck (tabUnits G.lanes₁ (finalUnits G.finalWords))
    (tabUnits G.lanes₁ (cubeFinalUnits S)) (rho₀ κ) (level₀ κ) (pinBatch κ)
    (List.finRange G.pins)

/-- The test of `Level.Good` at level 1 on all the singles: the second factor of `rankCheck`.
The public check runs the test on fewer singles (`Prune.level₁CheckPruned`). -/
def level₁Check [DecidableEq B] (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) : Bool :=
  goodLevelCheck (finalUnits G.finalWords) (lowFinalUnits S) κ.column₁ κ.level₁ (weight₁ κ ℓ')
    (singlesList κ)

/-- `rankCheck` is the test of `H2` and then the test of `Level.Good` at level 1. Lets
`GoodProbFinal.lean` split a failed check into a failure of one of the two. -/
theorem rankCheck_eq_and [DecidableEq B] (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    rankCheck S κ ℓ' = (h2Check S κ && level₁Check S κ ℓ') := rfl

/-- **The test of `H2` passes when `H2` holds.** -/
theorem h2Check_of_h2 [DecidableEq B] (κ : Coins B G) (h : H2 S κ) : h2Check S κ = true := by
  have hns : ∀ u ∈ tabUnits G.lanes₁ (cubeFinalUnits (B := B) S),
      u ∈ cube (cubeFinal (B := B) S) G.lanes₁ :=
    tabUnits_mem_cube (cubeFinal (B := B) S) (L := G.lanes₁) (us := cubeFinalUnits S)
      (cubeFinalUnits_mem S)
  have hspan : cube (cubeFinal (B := B) S) G.lanes₁ ≤
      Submodule.span B {u | u ∈ tabUnits G.lanes₁ (cubeFinalUnits (B := B) S)} :=
    cube_le_span_tabUnits (B := B) (M := Final B G) (cubeFinal S) (ns := cubeFinalUnits S)
      (cubeFinal_le_span S) G.lanes₁
  have h' : Level0.Indep (cube (cubeFinal (B := B) S) G.lanes₁) (rho₀ κ) (level₀ κ)
      (pinBatch κ) := h
  exact indepLevelCheck_of_indep _ hns hspan (rho₀ κ) (level₀ κ) (pinBatch κ) _
    (List.nodup_finRange G.pins) h'

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **The opened columns and fixed points are independent at every round of level 0**, when the
positions `p₀` and the points `y` at which the fixed vectors read the message of level 1 are
all different and at most as many as the cube has coefficients in a lane. -/
theorem fixedIndep_rows (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (hm : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n)
    (p₀ : Fin G.queries₀ → B) {Q : Type} [Fintype Q] (y : Q → B)
    (hinj : Function.Injective (Sum.elim p₀ y))
    (hcard : G.queries₀ + Fintype.card Q ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (dir : Q → Fin G.lanes₀ → B) :
    FixedIndep (cubeMid S)
      (fun a => evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (p₀ a)))
      (fun q => ((dir q, evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (y q))) :
        Point B (Mid B G) G.lanes₀)) := by
  refine fixedIndep_of_linearIndependent _ _ _ ?_
  have h := linearIndependent_shiftPoint_cubeMid β S hβ hS hm (Sum.elim p₀ y) hinj
    (by simpa using hcard)
  convert h using 1
  funext i
  rcases i with a | q <;> rfl

variable [Fintype B]

/-- **`H2` fails with probability at most `h2Count G.deep₀ 0 · d / |B|` for given binding points
`z`**, over the other field coins, for all distinct opened positions `p₀` of level 0. It asks one
condition of the binding points: the points `z i ^ 2 ^ lanes₀` at which they read the lanes are
different from each other and from the opened positions (`hz`). Without it `H2` can fail for all
coins: a binding point that reads the lanes at an opened position is a combination of the opened
lanes. -/
theorem h2_fail_pins_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₀ ≤ n) (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) (z : Fin G.pins → B)
    (hz : Function.Injective (Sum.elim p₀ fun i => z i ^ 2 ^ G.lanes₀)) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | ¬ H2 S (novelCoins β (rawOf (withPins z f) p₀ p₁))} ≤
      ((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) *
        (Fintype.card B : ℝ≥0∞)⁻¹ := by
  classical
  have hm : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n :=
    (Nat.mul_le_mul_left _ (cubeBlocks_le S)).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))).trans hn)
  have hfix := fixedIndep_rows β S hβ hS hm p₀ (fun i => z i ^ 2 ^ G.lanes₀) hz
    (by simpa using hq) (fun i b => z i ^ 2 ^ (b : ℕ))
  have hcoin : Function.Injective
      (fun x : Empty ⊕ (Σ k : Fin G.lanes₀, Fin (G.deep₀ k)) =>
        Sum.elim (fun e : Empty => (e.elim : FieldIdx G))
          (fun km => FieldIdx.deepPoint₀ km.1 km.2) x) := by
    rintro (e | ⟨k, m⟩) (e' | ⟨k', m'⟩) h
    · exact e.elim
    · exact e.elim
    · exact e'.elim
    · obtain ⟨h1, h2⟩ := FieldIdx.deepPoint₀.inj h
      subst h1
      have h3 : m = m' := eq_of_heq h2
      rw [h3]
  have hroom' : Room (Fintype.card (Fin G.queries₀)) (finrank B ↥(cubeMid (B := B) S)) G.deep₀
      (Fintype.card (Fin G.pins)) (Fintype.card Empty) := by
    rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_empty]
    exact hroom.mono_dim (le_finrank_cubeMid S hS)
  have h := indepP_fail_prob_le (cubeMid S)
    (fun a => evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (p₀ a)))
    (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords))
    (fun f => level₀ (novelCoins β (rawOf (withPins z f) p₀ p₁))) (Fin G.pins) Empty
    (fun i => pinPt β G (z i)) (fun e _ => e.elim) (fun k _ => deepPt₀ β G k) _ hcoin
    (fun f k m => rfl) hfix (fun e => e.elim)
    (fun k _ => rootsFrom_deepPt₀ β G hβ hl hn k) hroom'
  rw [Fintype.card_empty] at h
  refine (prob_mono _ ?_).trans h
  intro f (hf : ¬ H2 S _) hI
  refine hf ?_
  rw [H2, indep_iff_indepP]
  refine IndepP.of_equiv _ _ _ (Equiv.sumEmpty (Fin G.pins) Empty) _ ?_
  refine Eq.mpr (congrArg (fun pt => IndepP (cubeMid S) _
    (level₀ (novelCoins β (rawOf (withPins z f) p₀ p₁))) (Fin G.pins ⊕ Empty) pt) ?_) hI
  funext i
  rcases i with i | e
  · rfl
  · exact e.elim

variable [DecidableEq B]

/-- **The test of `H2` in the public check fails with probability at most
`h2Count G.deep₀ 0 · d / |B|` for given binding points**, under the conditions of
`h2_fail_pins_prob_le`. -/
theorem h2Check_fail_pins_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₀ ≤ n) (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) (z : Fin G.pins → B)
    (hz : Function.Injective (Sum.elim p₀ fun i => z i ^ 2 ^ G.lanes₀)) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | h2Check S (novelCoins β (rawOf (withPins z f) p₀ p₁)) = false} ≤
      ((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) *
        (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine (prob_mono _ ?_).trans (h2_fail_pins_prob_le β S hβ hl hn hS hroom hq p₀ p₁ z hz)
  intro f (hf : h2Check S _ = false) h2
  rw [h2Check_of_h2 S _ h2] at hf
  cases hf

end H2

end PQZcash.Hinoki.ZK.GoodProb

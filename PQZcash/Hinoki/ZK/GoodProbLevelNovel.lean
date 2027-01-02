module

public import PQZcash.Hinoki.ZK.GoodProbLevelBound

@[expose] public section

/-!
# The test of level 1 fails rarely for the concrete coins, given its part without a coin

`level₁Check` is the test of `Level.Good` at level 1 on all the singles of an opening. The
public check runs the test on fewer singles, and `PruneComplete.lean` has the bound of this
file for it, with the same count. This file bounds how often `level₁Check` fails over the
uniform field coins, for the coins `NovelCoins.novelCoins` of the Rust and given positions,
when the part of the condition that reads no field coin holds. It is completeness of the
retry policy and says nothing about hiding.

## The part without a coin

`CoinFree (lowFinal S) (rows₁ β G p₁) (fixedSingles β G p₀)` depends on the basis `β`, the
placement `S` and the field elements `p₀`, `p₁` of the opened positions only. It says, at
every round of level 1, that the lanes of the opened columns of level 1 and the upper functionals
of the opened positions of level 0 that are still singles are independent on the cube. It is a
hypothesis of the bound of this file (`hcf`). No proof of it is in Lean. It fails for some
positions: `GoodProbExtra.lean` has the family that is known.

## Results

* `endWeight_coeff_update`: the weights after a level are affine in the scalar of a DEEP point
  of the round before the last.
* `rootsFrom_shiftPoint`, `rootsFrom_deepPt₁`, `ncard_shatVal_eq_le`: the points of level 1
  with a coin have few roots.
* `level₁Check_fail_prob_le`: given `hcf` and `RoomL`, the test fails with probability at most
  `(4 + goodCount (2 ^ (lanes₁ + 1) · finalWords) (2 ^ lanes₁) queries₀ deep₁ nq) / |B|`, with
  `nq` the binding points at the switch and the DEEP points of the last round of level 0.

The two coins in which the weights are affine are the scalars of two DEEP points of the round
before the last of level 0. The `4` is for the factors of their functionals: the scalar at
the switch, the scalar of the last round of level 0, and the two factors `theta` of the last
fold.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle PQZcash.Fields LinearMap Module Polynomial Fold Peel Level Disclosures
  LayoutS GoodCheck RankCheck NovelCoins Novel NovelRows
open scoped ENNReal

/-! ## The weights after a level -/

section EndWeight

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The weights after a round read the coins of that round only. -/
theorem stepWeight_congr {L : ℕ} {deep : Fin (L + 1) → ℕ} (c c' : Coins K M (L + 1) deep)
    (h : Dual K (Tab (L + 1) M)) (hx : c'.x 0 = c.x 0) (hs : c'.scale 0 = c.scale 0)
    (hc : c'.coeff 0 = c.coeff 0) (hd : c'.dir 0 = c.dir 0) (hb : c'.base 0 = c.base 0) :
    stepWeight c' h = stepWeight c h := by
  simp only [stepWeight, deepPt, hx, hs, hc, hd, hb]

/-- **The weights after a level are affine in the scalar of a DEEP point of the round before
the last.** Let the coins `c'` be `c` but for the scalar of DEEP point `m₀` of round `k₂`,
with `k₂ + 2 = L`, and let `k₃` be the last round. Then the weights after the level grow by
the difference of the scalars times `scale k₃ · theta (x k₃) a` times the functional of the
values of the point, with `a` the direction of the point on the last lane bit. -/
theorem endWeight_coeff_update : ∀ {L : ℕ} {deep : Fin L → ℕ} (c c' : Coins K M L deep)
    (h : Dual K (Tab L M)) (k₂ k₃ : Fin L) (m₀ : Fin (deep k₂)),
    (k₂ : ℕ) + 2 = L → (k₃ : ℕ) + 1 = L → c'.x = c.x → c'.scale = c.scale → c'.dir = c.dir →
    c'.base = c.base → (∀ k m, k ≠ k₂ → c'.coeff k m = c.coeff k m) →
    (∀ m, m ≠ m₀ → c'.coeff k₂ m = c.coeff k₂ m) →
    endWeight c' h = endWeight c h +
      ((c'.coeff k₂ m₀ - c.coeff k₂ m₀) * (c.scale k₃ * theta (c.x k₃) (c.dir k₂ m₀ k₃))) •
        c.base k₂ m₀ := by
  intro L
  induction L with
  | zero => exact fun _ _ _ k₂ => k₂.elim0
  | succ L ih =>
    intro deep c c' h k₂ k₃ m₀ hk₂ hk₃ hx hs hd hb hc hm
    rcases Fin.eq_zero_or_eq_succ k₂ with rfl | ⟨j, rfl⟩
    · -- Two rounds are left.
      obtain rfl : L = 1 := by simpa using hk₂
      obtain rfl : k₃ = 1 := Fin.ext (by simpa using hk₃)
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = c'.coeff 0 m₀ - c.coeff 0 m₀ := ⟨_, rfl⟩
      have hco : ∀ m, c'.coeff 0 m = c.coeff 0 m + if m = m₀ then δ else 0 := by
        intro m
        by_cases hmm : m = m₀
        · subst hmm
          simp only [↓reduceIte, hδ]
          ring
        · simp only [hmm, ↓reduceIte, add_zero]
          exact hm m hmm
      have h1 : stepWeight c' h = stepWeight c h + δ • evalPt (deepPt c m₀) := by
        simp only [stepWeight, deepPt, hx, hs, hd, hb, hco, add_smul, Finset.sum_add_distrib,
          ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [add_assoc]
      have h2 : ∀ H, stepWeight c'.tail H = stepWeight c.tail H := fun H =>
        stepWeight_congr c.tail c'.tail H (by simp only [Coins.tail, hx])
          (by simp only [Coins.tail, hs]) (funext fun m => hc 1 m (by decide))
          (by simp only [Coins.tail, hd]) (by simp only [Coins.tail, hb])
      have h3 : evalPt (tailPt (deepPt c m₀)) ∘ₗ (tab0 (B := K)).symm.toLinearMap =
          c.base 0 m₀ := LinearMap.ext fun v => by simp [evalPt, tens, tailPt, deepPt]
      rw [← hδ]
      show stepWeight c'.tail (stepWeight c' h) ∘ₗ (tab0 (B := K)).symm.toLinearMap =
        stepWeight c.tail (stepWeight c h) ∘ₗ (tab0 (B := K)).symm.toLinearMap + _
      rw [h1, h2, stepWeight_add_smul_evalPt, LinearMap.add_comp, LinearMap.smul_comp, h3]
      rfl
    · rcases Fin.eq_zero_or_eq_succ k₃ with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_succ, Fin.val_zero] at hk₂ hk₃
        omega
      · have hstep : stepWeight c' h = stepWeight c h :=
          stepWeight_congr c c' h (by rw [hx]) (by rw [hs])
            (funext fun m => hc 0 m (Fin.succ_ne_zero j).symm) (by rw [hd]) (by rw [hb])
        have h4 := ih c.tail c'.tail (stepWeight c h) j j' m₀
          (by simpa using hk₂) (by simpa using hk₃)
          (by simp only [Coins.tail, hx]) (by simp only [Coins.tail, hs])
          (by simp only [Coins.tail, hd]) (by simp only [Coins.tail, hb])
          (fun k m hk => hc k.succ m fun e => hk (Fin.succ_injective _ e)) hm
        show endWeight c'.tail (stepWeight c' h) = endWeight c.tail (stepWeight c h) + _
        rw [hstep]
        exact h4

end EndWeight

/-! ## The points of level 1 -/

section Points

variable {B : Type*} [Field B] (β : ℕ → B) (G : Geometry)

/-- DEEP point `ζ` of round `k` of level 1 as a tensor point on the lanes of level 1, as
`NovelCoins.novelCoins` builds it. -/
def deepPt₁ (k : Fin G.lanes₁) (ζ : B) : Point B (Final B G) G.lanes₁ :=
  (fun b => shatVal β ((b : ℕ) - (k + 1)) ζ, typeVal β (G.lanes₁ - (k + 1)) G.finalWords ζ)

/-- The opened columns of level 1 at the field elements `p₁` of the opened positions. -/
def rows₁ (p₁ : Fin G.queries₁ → B) : Fin G.queries₁ → Dual B (Final B G) :=
  fun a => typeVal β 0 G.finalWords (p₁ a)

/-- The singles of level 1 that read no field coin: the opened positions of level 0, at their
field elements `p₀`. -/
def fixedSingles (p₀ : Fin G.queries₀ → B) : Set (Point B (Final B G) G.lanes₁) :=
  Set.range fun a => shiftPoint β 0 G.lanes₁ G.finalWords (p₀ a)

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **The point `shiftPoint β s` of level 1 has at most `2 ^ s · 2 ^ lanes₁ · finalWords`
roots** on a nonzero message of level 1: its functional reads the entry of flat index `i`
against the basis polynomial of `2 ^ s · i`, and these have different degrees. -/
theorem rootsFrom_shiftPoint (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) (s : ℕ)
    (hn : 2 ^ s * (2 ^ G.lanes₁ * G.finalWords) ≤ 2 ^ n) :
    RootsFrom (2 ^ s * (2 ^ G.lanes₁ * G.finalWords)) 0
      fun t => shiftPoint β s G.lanes₁ G.finalWords t := by
  classical
  intro W hW _
  have hlt : ∀ x, 2 ^ s * midIdx G x < 2 ^ n := fun x =>
    (Nat.mul_lt_mul_of_pos_left (midIdx_lt G x) (by positivity)).trans_le hn
  let f : (Fin G.lanes₁ → Fin 2) × Fin G.finalWords → B[X] := fun x =>
    C (midCoord G x W) * Xpoly β (2 ^ s * midIdx G x)
  have hdeg : ∀ x, f x ≠ 0 → (f x).natDegree = 2 ^ s * midIdx G x := by
    intro x hx
    have hc : midCoord G x W ≠ 0 := fun h0 => hx (by simp [f, h0])
    rw [natDegree_C_mul hc, natDegree_Xpoly β hβ (hlt x)]
  obtain ⟨x₀, hx₀⟩ : ∃ x, midCoord G x W ≠ 0 := by
    by_contra hne
    exact hW (midCoord_sep G W fun x => not_not.mp fun h => hne ⟨x, h⟩)
  have hf₀ : f x₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hx₀) (Xpoly_ne_zero β hβ (hlt x₀))
  have hpair : Set.Pairwise
      {x | x ∈ (Finset.univ : Finset ((Fin G.lanes₁ → Fin 2) × Fin G.finalWords)) ∧ f x ≠ 0}
      (Function.onFun Ne (degree ∘ f)) := by
    rintro x ⟨-, hx⟩ x' ⟨-, hx'⟩ hne hd
    simp only [Function.comp_apply, degree_eq_natDegree hx, degree_eq_natDegree hx',
      Nat.cast_inj] at hd
    rw [hdeg x hx, hdeg x' hx'] at hd
    exact hne (midIdx_injective G (Nat.eq_of_mul_eq_mul_left (by positivity) hd))
  have hP : (∑ x, f x) ≠ 0 := by
    intro h0
    have h1 := degree_sum_eq_of_disjoint f Finset.univ hpair
    rw [h0, degree_zero] at h1
    have h2 : (f x₀).degree ≤ ⊥ := h1 ▸ Finset.le_sup (f := fun x => (f x).degree)
      (Finset.mem_univ x₀)
    exact hf₀ (degree_eq_bot.mp (le_bot_iff.mp h2))
  have hPd : (∑ x, f x).natDegree ≤ 2 ^ s * (2 ^ G.lanes₁ * G.finalWords) := by
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
    by_cases hx : f x = 0
    · rw [hx, natDegree_zero]
      exact Nat.zero_le _
    · rw [hdeg x hx]
      exact Nat.mul_le_mul_left _ (midIdx_lt G x).le
  have hset : {t : B | evalPt (shiftPoint β s G.lanes₁ G.finalWords t) W = 0} =
      {t : B | (∑ x, f x).eval t = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, evalPt_shiftPoint_coord, eval_finsetSum, f, eval_mul, eval_C]
  rw [hset]
  exact (ncard_eval_eq_zero_le hP).trans hPd

/-- **A DEEP point of round `k` of level 1 has at most `2 ^ (lanes₁ - (k + 1)) · finalWords`
roots** on a nonzero message that vanishes on the lanes with a set bit up to `k`. -/
theorem rootsFrom_deepPt₁ (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₁ ≤ n) (hn : 2 ^ G.lanes₁ * G.finalWords ≤ 2 ^ n) (k : Fin G.lanes₁) :
    RootsFrom (2 ^ (G.lanes₁ - ((k : ℕ) + 1)) * G.finalWords) ((k : ℕ) + 1)
      (deepPt₁ β G k) := by
  have hlt : ∀ i : Fin G.finalWords, 2 ^ (G.lanes₁ - ((k : ℕ) + 1)) * (i : ℕ) < 2 ^ n :=
    fun i => by
      have h1 : 2 ^ (G.lanes₁ - ((k : ℕ) + 1)) * (i : ℕ) <
          2 ^ (G.lanes₁ - ((k : ℕ) + 1)) * G.finalWords :=
        Nat.mul_lt_mul_of_pos_left i.isLt (by positivity)
      have h2 : 2 ^ (G.lanes₁ - ((k : ℕ) + 1)) * G.finalWords ≤ 2 ^ G.lanes₁ * G.finalWords :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
      omega
  exact rootsFrom_of_poly (fun i : Fin G.finalWords => (LinearMap.proj i : Final B G →ₗ[B] B))
    (fun U h => funext h) ((k : ℕ) + 1) k.isLt (fun b => Shat β ((b : ℕ) - ((k : ℕ) + 1)))
    (fun i => Xpoly β (2 ^ (G.lanes₁ - ((k : ℕ) + 1)) * (i : ℕ))) (fun i => (i : ℕ))
    Fin.val_injective G.finalWords (fun i => i.isLt)
    (fun b _ => by
      have hb : (b : ℕ) - ((k : ℕ) + 1) < n := by
        have := b.isLt
        omega
      exact ⟨natDegree_Shat β hβ hb, Shat_ne_zero β hβ hb⟩)
    (fun i => ⟨natDegree_Xpoly β hβ (hlt i), Xpoly_ne_zero β hβ (hlt i)⟩)
    (deepPt₁ β G k) (fun t b => by simp [deepPt₁, shatVal_eq])
    (fun t U => by simp [deepPt₁, typeVal, xVal_eq])

/-- The normalized subspace polynomial `Shat β b` takes a value at most `2 ^ b` times. -/
theorem ncard_shatVal_eq_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {b : ℕ}
    (hb : b < n) (a : B) : {t : B | shatVal β b t = a}.ncard ≤ 2 ^ b := by
  have hd : (Shat β b - C a).natDegree = 2 ^ b := by
    rw [natDegree_sub_C, natDegree_Shat β hβ hb]
  have hne : Shat β b - C a ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hd
    exact pow_ne_zero b two_ne_zero hd.symm
  have hset : {t : B | shatVal β b t = a} = {t | (Shat β b - C a).eval t = 0} := by
    ext t
    simp [shatVal_eq, sub_eq_zero]
  rw [hset, ← hd]
  exact ncard_eval_eq_zero_le hne

end Points

/-! ## The dimension of the values of level 1 -/

section Dim

variable {B : Type*} [Field B] {G : Geometry}

/-- The final vectors that vanish on the block-pad blocks have dimension at least the number
of the other blocks. -/
theorem le_finrank_lowFinal (S : Placement G) :
    S.cubeBlocks + S.homeBlocks + S.laneBlocks ≤ finrank B ↥(lowFinal (B := B) S) := by
  classical
  let emb : Fin S.cubeBlocks ⊕ Fin S.homeBlocks ⊕ Fin S.laneBlocks → Fin G.finalWords :=
    fun x => S.blk (Sum.map _root_.id (Sum.map _root_.id Sum.inl) x)
  have hemb : Function.Injective emb := S.blk.injective.comp
    (Sum.map_injective.mpr ⟨Function.injective_id,
      Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩⟩)
  have hmem : ∀ x, (Pi.single (emb x) (1 : B) : Final B G) ∈ lowFinal (B := B) S := by
    intro x i
    refine Pi.single_eq_of_ne (fun h => ?_) 1
    have h' := S.blk.injective h
    rcases x with x | x | x <;> simp at h'
  have hli : LinearIndependent B fun x => (⟨Pi.single (emb x) 1, hmem x⟩ : ↥(lowFinal S)) := by
    refine LinearIndependent.of_comp (lowFinal S).subtype ?_
    have h1 := (Pi.basisFun B (Fin G.finalWords)).linearIndependent.comp emb hemb
    convert h1 using 1
    funext x
    simp
  have h2 := hli.fintype_card_le_finrank
  simpa [Fintype.card_sum, add_assoc] using h2

/-- `RoomL` holds for every larger dimension `dimN'`. Moves the room hypothesis, stated with a
number of words, to the dimension of `lowFinal S` (`le_finrank_lowFinal`), here and in
`KeyOpeningSwitch.lean`. -/
theorem RoomL.mono_dim {q dimN dimN' nf : ℕ} (hd : dimN ≤ dimN') :
    ∀ {L : ℕ} {deep : Fin L → ℕ} {nq : ℕ}, RoomL q dimN nf deep nq → RoomL q dimN' nf deep nq
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => ⟨h.1.trans (Nat.mul_le_mul_left _ hd), RoomL.mono_dim hd h.2⟩

end Dim

/-! ## The coins of an opening and the scalar of a DEEP point of level 0 -/

section Update

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

/-- The coins of an opening with the scalars of the DEEP points of level 0 replaced. -/
def withCoeff₀ (κ : Disclosures.Coins B G) (c : (k : Fin G.lanes₀) → Fin (G.deep₀ k) → B) :
    Disclosures.Coins B G :=
  { κ with coeff₀ := c }

omit [Field B] in
/-- A field coin other than a binding point is replaced before or after the binding points
are. -/
theorem withPins_update (z : Fin G.pins → B) (f : FieldIdx G → B) (j : FieldIdx G)
    (hj : ∀ i, j ≠ .pinPoint i) (t : B) :
    withPins z (Function.update f j t) = Function.update (withPins z f) j t := by
  funext j'
  by_cases hjj : j' = j
  · subst hjj
    rw [Function.update_self]
    cases j' <;> first | exact absurd rfl (hj _) | simp [withPins]
  · rw [Function.update_of_ne hjj]
    cases j' <;> first | rfl | exact Function.update_of_ne hjj _ _

/-- The coins of the Rust read the scalar of a DEEP point of level 0 in `coeff₀` only. -/
theorem novelCoins_update_coeff₀ (z : Fin G.pins → B) (f : FieldIdx G → B)
    (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) (k : Fin G.lanes₀)
    (m : Fin (G.deep₀ k)) (t : B) :
    novelCoins β (rawOf (withPins z (Function.update f (.coeff₀ k m) t)) p₀ p₁) =
      withCoeff₀ (novelCoins β (rawOf (withPins z f) p₀ p₁)) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k m) t (.coeff₀ k' m') := by
  rw [withPins_update z f _ (fun _ => by simp)]
  simp only [novelCoins, withCoeff₀, rawOf, ne_eq, reduceCtorEq, not_false_eq_true,
    Function.update_of_ne]

end Update

/-! ## The bound -/

section Bound

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2] [Module (ZMod 2) B]
  (β : ℕ → B) {G : Geometry} {n : ℕ}

/-- **The test of level 1 fails with probability at most
`(4 + goodCount (2 ^ (lanes₁ + 1) · finalWords) (2 ^ lanes₁) queries₀ deep₁ nq) / |B|` over the
field coins, given its part without a coin.** The coins are those of the Rust at the binding
points `z` and the field elements `p₀`, `p₁` of the opened positions, and `nq` counts the
binding points at the switch and the DEEP points of the last round `k₃` of level 0.
Conditions: `hcf`, the part of `Level.Good` at level 1 that reads no field coin (`CoinFree`);
level 0 has at least three rounds, and round `k₂`, the one before the last, has two DEEP
points `m 0 ≠ m 1`; and `RoomL`. This is completeness. -/
theorem level₁Check_fail_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₁ < n) (hn : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ n) (S : Placement G)
    (ℓ' : Dual B (Words B G)) (z : Fin G.pins → B) (p₀ : Fin G.queries₀ → B)
    (p₁ : Fin G.queries₁ → B) (k₂ k₃ : Fin G.lanes₀) (hk₂ : (k₂ : ℕ) + 2 = G.lanes₀)
    (hk₃ : (k₃ : ℕ) + 1 = G.lanes₀) (hk0 : (k₂ : ℕ) ≠ 0) (m : Fin 2 → Fin (G.deep₀ k₂))
    (hm : Function.Injective m)
    (hcf : CoinFree (lowFinal S) (rows₁ β G p₁) (fixedSingles β G p₀))
    (hroom : RoomL G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.queries₀ G.deep₁
      (G.switchPins + G.deep₀ k₃)) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | level₁Check S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ≤
      ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀ G.deep₁
        (G.switchPins + G.deep₀ k₃) : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  classical
  have hpow : 2 ^ (G.lanes₁ + 1) * G.finalWords = 2 ^ 1 * (2 ^ G.lanes₁ * G.finalWords) := by
    ring
  have hn0 : 2 ^ G.lanes₁ * G.finalWords ≤ 2 ^ n := le_trans (by rw [hpow]; omega) hn
  let κ : (FieldIdx G → B) → Disclosures.Coins B G := fun f =>
    novelCoins β (rawOf (withPins z f) p₀ p₁)
  let kf : Fin 2 → (FieldIdx G → B) → B := fun j f =>
    f .switchScale *
      (f (.scale₀ k₃) * theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m j)))))
  let coin : (Fin G.switchPins ⊕ Fin (G.deep₀ k₃)) ⊕
      (Σ k : Fin G.lanes₁, Fin (G.deep₁ k)) ⊕ Fin 2 → FieldIdx G :=
    Sum.elim (Sum.elim FieldIdx.switchPoint (FieldIdx.deepPoint₀ k₃))
      (Sum.elim (fun km => FieldIdx.deepPoint₁ km.1 km.2) fun j => FieldIdx.deepPoint₀ k₂ (m j))
  have hk₃ne : k₃ ≠ k₂ := fun e => by
    rw [e] at hk₃
    omega
  have hcoin : Function.Injective coin := by
    rintro ((i | a) | ⟨k, a⟩ | j) ((i' | a') | ⟨k', a'⟩ | j') e
    · have := FieldIdx.switchPoint.inj e
      rw [this]
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · have := eq_of_heq (FieldIdx.deepPoint₀.inj e).2
      rw [this]
    · exact absurd e (by simp [coin])
    · exact absurd (FieldIdx.deepPoint₀.inj e).1 hk₃ne
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · have e' : FieldIdx.deepPoint₁ k a = FieldIdx.deepPoint₁ k' a' := e
      obtain ⟨rfl, h2⟩ := FieldIdx.deepPoint₁.inj e'
      obtain rfl := eq_of_heq h2
      rfl
    · exact absurd e (by simp [coin])
    · exact absurd e (by simp [coin])
    · exact absurd (FieldIdx.deepPoint₀.inj e).1.symm hk₃ne
    · exact absurd e (by simp [coin])
    · have := hm (eq_of_heq (FieldIdx.deepPoint₀.inj e).2)
      rw [this]
  have hmain := good_fail_prob_le (lowFinal S) (rows₁ β G p₁) (2 ^ (G.lanes₁ + 1) * G.finalWords)
    (2 ^ G.lanes₁) G.queries₀ (fun f => (κ f).level₁) (fun f => weight₁ (κ f) ℓ') kf
    (fixedSingles β G p₀) (Fin G.switchPins ⊕ Fin (G.deep₀ k₃))
    (fun _ t => shiftPoint β 0 G.lanes₁ G.finalWords t) (fun k _ t => deepPt₁ β G k t)
    (fun _ t => shiftPoint β 1 G.lanes₁ G.finalWords t) coin FieldIdx.x₁ FieldIdx.scale₁
    (fun j => FieldIdx.coeff₀ k₂ (m j)) hcoin ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) ?_ ?_ ?_ (Set.finite_range _) ?_ hcf ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rintro k ((i | a) | ⟨k', a⟩ | j) <;> simp [coin]
  · rintro i ((i' | a) | ⟨k', a⟩ | j) <;> simp [coin]
  · intro f i t
    show (novelCoins β (rawOf (withPins z (Function.update f (.coeff₀ k₂ (m i)) t)) p₀
      p₁)).level₁ = _
    rw [novelCoins_update_coeff₀]
    rfl
  · intro f i j t
    simp only [kf, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
  · intro f i t
    have hdir : (κ f).dir₀ k₂ (m i) k₃ = shatVal β 0 (f (.deepPoint₀ k₂ (m i))) := by
      show (if (k₂ : ℕ) = 0 then _ else shatVal β ((k₃ : ℕ) - ((k₂ : ℕ) + 1)) _) = _
      rw [show (k₃ : ℕ) - ((k₂ : ℕ) + 1) = 0 by omega]
      simp only [hk0, ↓reduceIte]
      rfl
    have hmid : (κ f).mid₀ k₂ (m i) =
        shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i))) := by
      show (if (k₂ : ℕ) = 0 then _
        else shiftPoint β (G.lanes₀ - ((k₂ : ℕ) + 1)) G.lanes₁ G.finalWords _) = _
      rw [show G.lanes₀ - ((k₂ : ℕ) + 1) = 1 by omega]
      simp only [hk0, ↓reduceIte]
      rfl
    have hend := endWeight_coeff_update (level₀ (κ f))
      (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m')))
      (weight₀ (κ f) ℓ') k₂ k₃ (m i) hk₂ hk₃ rfl rfl rfl rfl
      (fun k a hk => Function.update_of_ne (by simp [hk]) _ _)
      (fun a ha => Function.update_of_ne (by simp [ha]) _ _)
    have hnew : (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m'))).coeff k₂ (m i) =
          t := Function.update_self ..
    have hold : (level₀ (κ f)).coeff k₂ (m i) = f (.coeff₀ k₂ (m i)) := rfl
    have hbase : (level₀ (κ f)).base k₂ (m i) =
        evalPt (shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i)))) :=
      congrArg evalPt hmid
    have hdir' : (level₀ (κ f)).dir k₂ (m i) k₃ = shatVal β 0 (f (.deepPoint₀ k₂ (m i))) :=
      hdir
    rw [hnew, hold, hbase, hdir'] at hend
    have hend' : endWeight (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m')))
          (weight₀ (κ f) ℓ') = endWeight (level₀ (κ f)) (weight₀ (κ f) ℓ') +
        ((t - f (.coeff₀ k₂ (m i))) * (f (.scale₀ k₃) *
          theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m i)))))) •
            evalPt (shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i)))) := hend
    have e : f .switchScale * ((t - f (.coeff₀ k₂ (m i))) * (f (.scale₀ k₃) *
        theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m i)))))) =
          (t - f (.coeff₀ k₂ (m i))) * kf i f := by
      simp only [kf]
      ring
    show weight₁ (novelCoins β (rawOf (withPins z (Function.update f (.coeff₀ k₂ (m i)) t)) p₀
      p₁)) ℓ' = _
    rw [novelCoins_update_coeff₀]
    show f .switchScale • endWeight (level₀ (withCoeff₀ (κ f) fun k' m' =>
        Function.update (withPins z f) (.coeff₀ k₂ (m i)) t (.coeff₀ k' m')))
          (weight₀ (κ f) ℓ') + ∑ i, (κ f).switchCoeff i • evalPt ((κ f).switchPin i) +
        ∑ a, (κ f).columnCoeff a • evalPt ((κ f).column₀ a) =
      f .switchScale • endWeight (level₀ (κ f)) (weight₀ (κ f) ℓ') +
          ∑ i, (κ f).switchCoeff i • evalPt ((κ f).switchPin i) +
        ∑ a, (κ f).columnCoeff a • evalPt ((κ f).column₀ a) +
          ((t - f (.coeff₀ k₂ (m i))) * kf i f) •
          evalPt (shiftPoint β 1 G.lanes₁ G.finalWords (f (.deepPoint₀ k₂ (m i))))
    rw [hend', smul_add, smul_smul, e]
    abel
  · rw [fixedSingles, ← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  · exact fun _ => ((rootsFrom_shiftPoint β G hβ 0 (by simpa using hn0)).mono
      (Nat.zero_le 1)).mono_bound (by rw [hpow]; omega)
  · exact fun k _ => (rootsFrom_deepPt₁ β G hβ hl.le hn0 k).mono_bound
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega)))
  · exact fun _ => ((rootsFrom_shiftPoint β G hβ 1 (hpow ▸ hn)).mono
      (Nat.zero_le 1)).mono_bound hpow.ge
  · exact fun _ b a => (ncard_shatVal_eq_le β hβ (b := 1 + (b : ℕ)) (by omega) a).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  · rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hroom.mono_dim (le_finrank_lowFinal S)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hmain
  -- The factors of the two functionals.
  have hS1 : (uniform (FieldIdx G → B)).toOuterMeasure {f | f .switchScale = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ :=
    coord_event_prob_le FieldIdx.switchScale (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1
      fun _ => ncard_setOf_eq_le_one 0
  have hS2 : (uniform (FieldIdx G → B)).toOuterMeasure {f | f (.scale₀ k₃) = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ :=
    coord_event_prob_le (FieldIdx.scale₀ k₃) (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1
      fun _ => ncard_setOf_eq_le_one 0
  have hS3 : ∀ j, (uniform (FieldIdx G → B)).toOuterMeasure
      {f | theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m j)))) = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
    intro j
    refine coord_event_prob_le (FieldIdx.x₀ k₃)
      (fun f s => theta s (shatVal β 0 (f (.deepPoint₀ k₂ (m j)))) = 0) (fun b t s => ?_) 1
      fun b => ?_
    · rw [Function.update_of_ne (by simp)]
    · exact (Set.ncard_le_one (Set.toFinite _)).mpr fun s hs s' hs' =>
        (theta_root hs).trans (theta_root hs').symm
  have hsub : {f | level₁Check S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ⊆
      {f | f .switchScale = 0} ∪ ({f | f (.scale₀ k₃) = 0} ∪
        ({f | theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 0)))) = 0} ∪
        ({f | theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 1)))) = 0} ∪
        {f | kf 0 f ≠ 0 ∧ kf 1 f ≠ 0 ∧ ¬ Good (lowFinal S) (rows₁ β G p₁) (κ f).level₁
          (weight₁ (κ f) ℓ') (fixedSingles β G p₀ ∪ Set.range fun q =>
            shiftPoint β 0 G.lanes₁ G.finalWords (f (coin (.inl q))))}))) := by
    intro f hf
    by_contra hout
    have h1 : f .switchScale ≠ 0 := fun h => hout (Or.inl h)
    have h2 : f (.scale₀ k₃) ≠ 0 := fun h => hout (Or.inr (Or.inl h))
    have h3 : theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 0)))) ≠ 0 := fun h =>
      hout (Or.inr (Or.inr (Or.inl h)))
    have h4 : theta (f (.x₀ k₃)) (shatVal β 0 (f (.deepPoint₀ k₂ (m 1)))) ≠ 0 := fun h =>
      hout (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hg : Good (lowFinal S) (rows₁ β G p₁) (κ f).level₁ (weight₁ (κ f) ℓ')
        (fixedSingles β G p₀ ∪ Set.range fun q =>
          shiftPoint β 0 G.lanes₁ G.finalWords (f (coin (.inl q)))) :=
      not_not.mp fun hng => hout (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨mul_ne_zero h1 (mul_ne_zero h2 h3), mul_ne_zero h1 (mul_ne_zero h2 h4), hng⟩))))
    have hpass := level₁Check_of_good (S := S) (κ f) ℓ' _ ?_ hg
    · rw [Set.mem_ofPred_eq, hpass] at hf
      exact absurd hf (by simp)
    · intro p hp
      rw [singlesList, List.mem_append, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
        exact Or.inr ⟨Sum.inl i, rfl⟩
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
        exact Or.inl ⟨a, rfl⟩
      · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hp
        by_cases hkk : (k : ℕ) + 1 = G.lanes₀
        · simp only [hkk, ↓reduceIte] at hk
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hk
          obtain rfl : k = k₃ := Fin.ext (by omega)
          refine Or.inr ⟨Sum.inr a, ?_⟩
          show shiftPoint β 0 G.lanes₁ G.finalWords (f (.deepPoint₀ k a)) =
            (if (k : ℕ) = 0 then _
              else shiftPoint β (G.lanes₀ - ((k : ℕ) + 1)) G.lanes₁ G.finalWords _)
          rw [show G.lanes₀ - ((k : ℕ) + 1) = 0 by omega]
          simp only [show (k : ℕ) ≠ 0 by omega, ↓reduceIte]
          rfl
        · simp only [hkk, ↓reduceIte, List.not_mem_nil] at hk
  refine (prob_mono _ hsub).trans ((prob_union_le_add _ hS1 (prob_union_le_add _ hS2
    (prob_union_le_add _ (hS3 0) (prob_union_le_add _ (hS3 1) hmain)))).trans_eq ?_)
  simp only [← add_mul]
  congr 1
  push_cast
  ring

end Bound

end PQZcash.Hinoki.ZK.GoodProb

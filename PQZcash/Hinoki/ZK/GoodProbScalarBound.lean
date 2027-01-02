module

public import PQZcash.Fields.Binary128
public import PQZcash.Hinoki.ZK.GoodProbScalar

@[expose] public section

/-!
# The scalar part of the public check fails with probability at most `(scalarCount G + 2) / |B|`

For uniform field coins and any opened positions, `GoodCheck.scalarCheck` of the coins of the
novel basis fails with probability at most `(scalarCount G + 2) / |B|`, in characteristic 2 and
at a geometry with at least three rounds at level 0, two binding points and one DEEP point in
the first round. For given binding points that differ and have product other than `1` it is
`scalarCount G / |B|`. At the Recovery geometry over `F128` the two numbers are `76 / 2 ^ 128`
and `74 / 2 ^ 128`; they are a computation of the reader from `scalarCount`, and no theorem of
this file states them. This is a statement of completeness of the retry policy. It has no
hypothesis on the coins: each condition of `ScalarCond` fails for at most a counted number of
values of one coin, whatever the other coins.

## Results

* `scalarCond_fail_fresh_prob_le`: under a law of the field coins in which every coin other
  than a binding point is fresh (`FreshOff`), `ScalarCond` fails together with the two
  conditions on the binding points with probability at most `scalarCount G / |B|`.
* `scalarCheck_fail_prob_le`: `scalarCheck` fails with probability at most
  `(scalarCount G + 2) / |B|` for uniform field coins, by `scalarCheck_of_scalarCond`.
* `scalarCheck_fail_pins_prob_le`: and at most `scalarCount G / |B|` given the binding points.
* `h0Count`, `h0ExtraCount`: the number of coins that `LayoutS.H0` tests, every fold challenge
  and batching scalar of the opening, and the number of those that `H0'` does not test. At
  Recovery they are `94` and `85`.
* `h0_fail_fresh_prob_le`, `h0_fail_pins_prob_le`: `H0'` holds and `H0` fails with probability
  at most `h0ExtraCount G / |B|`. The scalar tests above do not imply `H0`: of its coins,
  `scalarCount` has the value zero of those of `H0'` and of three more scalars.

## The count

`scalarCount G = 5 * lanes₀ + lanes₀ * pins + deepCount G + 11`. The coin that is fresh for each
condition is named in the proof. The terms are:

* `2 * lanes₀ + 1` for the challenges and scalars of `H0'`, one value each;
* `lanes₀ * pins + deepCount G` for `δ ≠ 0`, one value of the fold challenge for each batched
  vector at each round after it is batched;
* `3 * lanes₀` for `θ ≠ 0` for the three vectors of `LinkCond`, and `3` for their scalars;
* `4` for the DEEP point, `2` for the challenge before the last and `1` for the last challenge,
  for the determinant of the last round (`link_det3`): given the binding points it is a nonzero
  quartic in a power of the DEEP point, then a quadratic, then affine.

For uniform binding points there are `2` more: for the two binding points to be equal and to
have product `1`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle Fold Disclosures GoodCheck NovelCoins
open scoped ENNReal

/-! ## Roots of the scalars -/

section Roots

variable {K : Type*} [Field K]

/-- Only one value of a coin is zero. This is the root count behind `coordsZero_prob_le` and
`coordZero_prob_le`. -/
theorem ncard_eq_zero_le_one : {s : K | s = 0}.ncard ≤ 1 := by
  rw [Set.ofPred_eq_eq_singleton, Set.ncard_singleton]

/-- For each `a`, `δ(s, a) = 0` for at most one challenge `s`: it is the affine equation
`(1 + a) s + a = 0`, and its two coefficients are never both zero. The `δ` bounds
`deltaPin_prob_le` and `deltaDeep_prob_le` take the challenge as the fresh coin. -/
theorem ncard_delta_le_one (a : K) : {s : K | delta s a = 0}.ncard ≤ 1 := by
  have e : {s : K | delta s a = 0} = {s | (1 + a) * s + a = 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, delta]
    constructor <;> intro h <;> linear_combination h
  rw [e]
  refine ncard_affine_root_le_one _ _ ?_
  by_cases h : a = 0
  · left
    rw [h, add_zero]
    exact one_ne_zero
  · exact Or.inr h

/-- For each `a`, `θ(s, a) = 0` for at most one challenge `s`: it is the affine equation
`(1 + a) s + 1 = 0`, whose constant is never zero. Used by `thetaPin_prob_le` and
`thetaDeep_prob_le`. -/
theorem ncard_theta_le_one (a : K) : {s : K | theta s a = 0}.ncard ≤ 1 := by
  have e : {s : K | theta s a = 0} = {s | (1 + a) * s + 1 = 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, theta]
    constructor <;> intro h <;> linear_combination h
  rw [e]
  exact ncard_affine_root_le_one _ _ (Or.inr one_ne_zero)

/-- The factor `linkE1` of the determinant of the last round is a quartic in the direction of
the third vector, when the directions on the last bit are the squares. Its leading coefficient
is `(p₁ - p₀) (1 - p₀ p₁)`. -/
theorem ncard_linkE1_le (p₀ p₁ : K) (h : (p₁ - p₀) * (1 - p₀ * p₁) ≠ 0) :
    {t : K | linkE1 ![p₀, p₁, t] ![p₀ ^ 2, p₁ ^ 2, t ^ 2] = 0}.ncard ≤ 4 := by
  let m₁ : K := p₀ * ((1 + p₁) ^ 2 * (1 + p₁ ^ 2)) - (1 + p₀) ^ 2 * (1 + p₀ ^ 2) * p₁
  let m₂ : K := (1 + p₀) ^ 2 * ((1 + p₁) ^ 2 * (1 + p₁ ^ 2)) -
    (1 + p₀) ^ 2 * (1 + p₀ ^ 2) * (1 + p₁) ^ 2
  let m₃ : K := (p₁ - p₀) * (1 - p₀ * p₁)
  let Q : Polynomial K := Polynomial.C (2 * m₃) * Polynomial.X ^ 3 +
    Polynomial.C (2 * m₃ + m₁) * Polynomial.X ^ 2 +
    Polynomial.C (2 * m₃ + 2 * m₁ - m₂) * Polynomial.X + Polynomial.C (m₃ + m₁)
  let P : Polynomial K := Polynomial.C m₃ * Polynomial.X ^ 4 + Q
  have hQ : Q.natDegree ≤ 3 := by
    simp only [Q]
    compute_degree
  have hP : P ≠ 0 := by
    intro h0
    have hc : P.coeff 4 = m₃ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
    rw [h0, Polynomial.coeff_zero] at hc
    exact h hc.symm
  have hdeg : P.natDegree ≤ 4 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hQ.trans (by norm_num)))
    compute_degree
  have e : {t : K | linkE1 ![p₀, p₁, t] ![p₀ ^ 2, p₁ ^ 2, t ^ 2] = 0} = {t | P.eval t = 0} := by
    ext t
    have hE : linkE1 ![p₀, p₁, t] ![p₀ ^ 2, p₁ ^ 2, t ^ 2] =
        det3 ((1 + p₀) ^ 2) p₀ ((1 + p₀) ^ 2 * (1 + p₀ ^ 2)) ((1 + p₁) ^ 2) p₁
          ((1 + p₁) ^ 2 * (1 + p₁ ^ 2)) ((1 + t) ^ 2) t ((1 + t) ^ 2 * (1 + t ^ 2)) := rfl
    simp only [Set.mem_ofPred_eq, hE, P, Q, m₁, m₂, m₃, det3, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    constructor <;> intro hs <;> linear_combination hs
  rw [e]
  exact (ncard_eval_eq_zero_le hP).trans hdeg

/-- In characteristic 2, `linkE1` at the directions of two binding points `z₀ ≠ z₁` with
`z₀ z₁ ≠ 1` and of a DEEP point `s` of the first round vanishes for at most four `s`. -/
theorem ncard_linkE1_pow_le [Finite K] [CharP K 2] (n : ℕ) (z₀ z₁ : K) (hne : z₀ ≠ z₁)
    (hmul : z₀ * z₁ ≠ 1) :
    {s : K | linkE1 ![z₀ ^ 2 ^ (n + 1), z₁ ^ 2 ^ (n + 1), s ^ 2 ^ n]
      ![z₀ ^ 2 ^ (n + 2), z₁ ^ 2 ^ (n + 2), s ^ 2 ^ (n + 1)] = 0}.ncard ≤ 4 := by
  have hsq : ∀ (z : K) (k : ℕ), z ^ 2 ^ (k + 1) = (z ^ 2 ^ k) ^ 2 := fun z k => by
    rw [← pow_mul, ← pow_succ]
  have hm : (z₁ ^ 2 ^ (n + 1) - z₀ ^ 2 ^ (n + 1)) *
      (1 - z₀ ^ 2 ^ (n + 1) * z₁ ^ 2 ^ (n + 1)) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr fun e => hne (pow_two_pow_injective (n + 1) e.symm))
      (sub_ne_zero.mpr fun e => hmul (pow_two_pow_injective (n + 1) ?_))
    change (z₀ * z₁) ^ 2 ^ (n + 1) = 1 ^ 2 ^ (n + 1)
    rw [mul_pow, one_pow]
    exact e.symm
  refine (Set.ncard_le_ncard_of_injOn (fun s : K => s ^ 2 ^ n) ?_
    ((pow_two_pow_injective n).injOn) (Set.toFinite _)).trans
    (ncard_linkE1_le (z₀ ^ 2 ^ (n + 1)) (z₁ ^ 2 ^ (n + 1)) hm)
  intro s hs
  have hs' : linkE1 ![z₀ ^ 2 ^ (n + 1), z₁ ^ 2 ^ (n + 1), s ^ 2 ^ n]
      ![z₀ ^ 2 ^ (n + 2), z₁ ^ 2 ^ (n + 2), s ^ 2 ^ (n + 1)] = 0 := hs
  rw [hsq z₀ (n + 1), hsq z₁ (n + 1), hsq s n] at hs'
  exact hs'

omit [Field K] in
/-- Only one value of a fresh coin equals a given `a`. The root count behind `pinEq_prob_le`. -/
theorem ncard_eq_le_one (a : K) : {s : K | a = s}.ncard ≤ 1 :=
  (Set.ncard_le_ncard (fun s (hs : a = s) => hs.symm) (Set.finite_singleton a)).trans_eq
    (Set.ncard_singleton a)

/-- `a s = 1` holds for at most one `s`; for `a = 0` it holds for none. The root count behind
`pinMul_prob_le`. -/
theorem ncard_mul_eq_one_le_one (a : K) : {s : K | a * s = 1}.ncard ≤ 1 := by
  have e : {s : K | a * s = 1} = {s | a * s + -1 = 0} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h
  rw [e]
  exact ncard_affine_root_le_one _ _ (Or.inr (neg_ne_zero.mpr one_ne_zero))

end Roots

/-- A geometry with `n + 3` rounds at level 0 has a first round. This is the bound in the index
`⟨0, lanes₀_pos hn⟩` of the first round in the statements below. It is a named public lemma, not
`by omega`, because a module that imports this one must see the proof that its statements name;
Lean puts a `by omega` there into a private auxiliary lemma. -/
theorem lanes₀_pos {G : Geometry} {n : ℕ} (hn : G.lanes₀ = n + 3) : 0 < G.lanes₀ := by
  omega

/-! ## The events, each with its fresh coin -/

section Events

variable {B : Type*} [Field B] [Fintype B] (β : ℕ → B) {G : Geometry}

/-- The number of pairs of a DEEP point of level 0 and a later round. -/
def deepCount (G : Geometry) : ℕ :=
  ∑ k : Fin G.lanes₀, ∑ t : Fin G.lanes₀, if k < t then G.deep₀ k else 0

/-- The number of values of single coins that `scalarCond_fail_fresh_prob_le` excludes, for
given binding points. The module docstring lists its terms. -/
def scalarCount (G : Geometry) : ℕ := 5 * G.lanes₀ + G.lanes₀ * G.pins + deepCount G + 11

/-- The number of coins that `H0` tests: the fold challenges and the batching scalars of an
opening. The terms are the first batch, the rounds of level 0, the batch at the switch and the
rounds of level 1. At Recovery it is `94` (`recovery_h0Count`). -/
def h0Count (G : Geometry) : ℕ :=
  1 + G.pins + ∑ k, (2 + G.deep₀ k) + (1 + G.switchPins + G.queries₀) + ∑ k, (2 + G.deep₁ k)

/-- The number of coins that `H0` tests and `H0'` does not: all but the fold challenges of
level 0, the scalars of its weights and the scalar of the weights at the switch. At Recovery
it is `85` (`recovery_h0ExtraCount`). -/
def h0ExtraCount (G : Geometry) : ℕ :=
  1 + G.pins + ∑ k, G.deep₀ k + (G.switchPins + G.queries₀) + ∑ k, (2 + G.deep₁ k)

/-- `H0'` tests `2 * lanes₀ + 1` of the coins of `H0`. -/
theorem h0Count_eq (G : Geometry) : h0Count G = h0ExtraCount G + (2 * G.lanes₀ + 1) := by
  simp only [h0Count, h0ExtraCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- `H0` tests `94` coins at the Recovery geometry: `7` fold challenges and `87` batching
scalars, the count of the test `the_smaller_compact_profile_has_94_nonzero_coins` of the
implementation (`pcs/beep/mod.rs`). -/
theorem recovery_h0Count : h0Count Geometry.recovery = 94 := by decide

/-- `85` of the `94` coins of `H0` at the Recovery geometry are not tested by `H0'`. -/
theorem recovery_h0ExtraCount : h0ExtraCount Geometry.recovery = 85 := by decide

omit β in
/-- Two binding points are equal. The fresh coin is the second. -/
theorem pinEq_prob_le (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    (uniform (FieldIdx G → B)).toOuterMeasure {f | f (.pinPoint i₀) = f (.pinPoint i₁)} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ :=
  coord_event_prob_le (FieldIdx.pinPoint i₁) (fun f s => f (.pinPoint i₀) = s)
    (fun b u s => by simp [hi]) 1 fun b => ncard_eq_le_one _

omit β in
/-- Two binding points have product `1`. The fresh coin is the second. -/
theorem pinMul_prob_le (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | f (.pinPoint i₀) * f (.pinPoint i₁) = 1} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ :=
  coord_event_prob_le (FieldIdx.pinPoint i₁) (fun f s => f (.pinPoint i₀) * s = 1)
    (fun b u s => by simp [hi]) 1 fun b => ncard_mul_eq_one_le_one _

variable (μ : PMF (FieldIdx G → B)) (hμ : FreshOff μ (Set.range (FieldIdx.pinPoint (G := G))))

include hμ

omit β in
/-- One of a family of coins is zero. The fresh coin is that coin. -/
theorem coordsZero_prob_le {ι : Type*} [Fintype ι] (c : ι → FieldIdx G)
    (hc : ∀ k, c k ∉ Set.range (FieldIdx.pinPoint (G := G))) :
    μ.toOuterMeasure {f | ∃ k, f (c k) = 0} ≤
      (Fintype.card ι : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine (prob_exists_le (ε := (Fintype.card B : ℝ≥0∞)⁻¹) _ _ (fun _ => 1)
    fun k => ?_).trans_eq (by simp)
  exact hμ (c k) (hc k) (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1
    fun _ => ncard_eq_zero_le_one

omit β in
/-- A coin is zero. -/
theorem coordZero_prob_le (i : FieldIdx G)
    (hi : i ∉ Set.range (FieldIdx.pinPoint (G := G))) :
    μ.toOuterMeasure {f | f i = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ :=
  hμ i hi (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1 fun _ => ncard_eq_zero_le_one

/-- A coin that `H0` tests and `H0'` does not is zero. The fresh coin is that coin: the event
is a union over the `h0ExtraCount G` coins, and each is zero for one value. -/
theorem h0_fail_fresh_prob_le (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) :
    μ.toOuterMeasure
        {f | LayoutS.H0' (novelCoins β (rawOf f p₀ p₁)) ∧
          ¬ LayoutS.H0 (novelCoins β (rawOf f p₀ p₁))} ≤
      (h0ExtraCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have hsub : {f : FieldIdx G → B | LayoutS.H0' (novelCoins β (rawOf f p₀ p₁)) ∧
        ¬ LayoutS.H0 (novelCoins β (rawOf f p₀ p₁))} ⊆
      {f | f .pinScale = 0} ∪ ({f | ∃ i : Fin G.pins, f (.pinCoeff i) = 0} ∪
      ({f | ∃ q : (k : Fin G.lanes₀) × Fin (G.deep₀ k), f (.coeff₀ q.1 q.2) = 0} ∪
      ({f | ∃ i : Fin G.switchPins, f (.switchCoeff i) = 0} ∪
      ({f | ∃ a : Fin G.queries₀, f (.columnCoeff a) = 0} ∪
      ({f | ∃ k : Fin G.lanes₁, f (.x₁ k) = 0} ∪ ({f | ∃ k : Fin G.lanes₁, f (.scale₁ k) = 0} ∪
      {f | ∃ q : (k : Fin G.lanes₁) × Fin (G.deep₁ k), f (.coeff₁ q.1 q.2) = 0})))))) := by
    intro f hf
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
    exact hf.2
      { pin := ⟨h1, h2⟩
        fold₀ := fun k => ⟨(hf.1.1 k).1, (hf.1.1 k).2, fun m => h3 ⟨k, m⟩⟩
        switch := ⟨hf.1.2, h4, h5⟩
        fold₁ := fun k => ⟨h6 k, h7 k, fun m => h8 ⟨k, m⟩⟩ }
  refine (prob_mono _ hsub).trans ?_
  refine (prob_union_le_add _ (coordZero_prob_le μ hμ FieldIdx.pinScale (by simp))
    (prob_union_le_add _ (coordsZero_prob_le μ hμ (fun i => FieldIdx.pinCoeff i) (by simp))
    (prob_union_le_add _ (coordsZero_prob_le μ hμ
      (fun q : (k : Fin G.lanes₀) × Fin (G.deep₀ k) => FieldIdx.coeff₀ q.1 q.2) (by simp))
    (prob_union_le_add _ (coordsZero_prob_le μ hμ (fun i => FieldIdx.switchCoeff i) (by simp))
    (prob_union_le_add _ (coordsZero_prob_le μ hμ (fun a => FieldIdx.columnCoeff a) (by simp))
    (prob_union_le_add _ (coordsZero_prob_le μ hμ (fun k => FieldIdx.x₁ k) (by simp))
    (prob_union_le_add _ (coordsZero_prob_le μ hμ (fun k => FieldIdx.scale₁ k) (by simp))
      (coordsZero_prob_le μ hμ
        (fun q : (k : Fin G.lanes₁) × Fin (G.deep₁ k) => FieldIdx.coeff₁ q.1 q.2)
        (by simp))))))))).trans_eq ?_
  simp only [h0ExtraCount, Fintype.card_fin, Fintype.card_sigma, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  push_cast
  ring

omit β in
/-- `δ = 0` for a binding point at some round. The fresh coin is the challenge of the round. -/
theorem deltaPin_prob_le :
    μ.toOuterMeasure
        {f | ∃ (t : Fin G.lanes₀) (i : Fin G.pins),
          delta (f (.x₀ t)) (f (.pinPoint i) ^ 2 ^ (t : ℕ)) = 0} ≤
      ((G.lanes₀ * G.pins : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine (prob_exists_le (ε := (Fintype.card B : ℝ≥0∞)⁻¹) _ _ (fun _ => G.pins)
    fun t => ?_).trans_eq (by simp)
  refine (prob_exists_le (ε := (Fintype.card B : ℝ≥0∞)⁻¹) _ _ (fun _ => 1)
    fun i => ?_).trans_eq (by simp)
  exact hμ (FieldIdx.x₀ t) (by simp)
    (fun f s => delta s (f (.pinPoint i) ^ 2 ^ (t : ℕ)) = 0)
    (fun b u s => by simp) 1 fun b => ncard_delta_le_one _

/-- `δ = 0` for a DEEP point at some round after its own. The fresh coin is the challenge of
that round. -/
theorem deltaDeep_prob_le (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) :
    μ.toOuterMeasure
        {f | ∃ k t : Fin G.lanes₀, k < t ∧ ∃ m,
          delta (f (.x₀ t)) ((novelCoins β (rawOf f p₀ p₁)).dir₀ k m t) = 0} ≤
      (deepCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine prob_exists_le _ _ (fun k => ∑ t : Fin G.lanes₀, if k < t then G.deep₀ k else 0)
    fun k => ?_
  refine prob_exists_le _ _ (fun t => if k < t then G.deep₀ k else 0) fun t => ?_
  refine prob_and_le _ (k < t) _ (G.deep₀ k) fun _ => ?_
  refine (prob_exists_le (ε := (Fintype.card B : ℝ≥0∞)⁻¹) _ _ (fun _ => 1)
    fun m => ?_).trans_eq (by simp)
  exact hμ (FieldIdx.x₀ t) (by simp)
    (fun f s => delta s ((novelCoins β (rawOf f p₀ p₁)).dir₀ k m t) = 0)
    (fun b u s => by simp [novelCoins, rawOf, Function.update_apply]) 1
    fun b => ncard_delta_le_one _

omit β in
/-- `θ = 0` for a binding point at some round. The fresh coin is the challenge of the round. -/
theorem thetaPin_prob_le (i : Fin G.pins) :
    μ.toOuterMeasure
        {f | ∃ t : Fin G.lanes₀, theta (f (.x₀ t)) (f (.pinPoint i) ^ 2 ^ (t : ℕ)) = 0} ≤
      (G.lanes₀ : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine (prob_exists_le (ε := (Fintype.card B : ℝ≥0∞)⁻¹) _ _ (fun _ => 1)
    fun t => ?_).trans_eq (by simp)
  exact hμ (FieldIdx.x₀ t) (by simp)
    (fun f s => theta s (f (.pinPoint i) ^ 2 ^ (t : ℕ)) = 0)
    (fun b u s => by simp) 1 fun b => ncard_theta_le_one _

omit β in
/-- `θ = 0` for a DEEP point at some round. The fresh coin is the challenge of the round. -/
theorem thetaDeep_prob_le (k : Fin G.lanes₀) (m : Fin (G.deep₀ k)) :
    μ.toOuterMeasure
        {f | ∃ t : Fin G.lanes₀,
          theta (f (.x₀ t)) (f (.deepPoint₀ k m) ^ 2 ^ ((t : ℕ) - 1)) = 0} ≤
      (G.lanes₀ : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine (prob_exists_le (ε := (Fintype.card B : ℝ≥0∞)⁻¹) _ _ (fun _ => 1)
    fun t => ?_).trans_eq (by simp)
  exact hμ (FieldIdx.x₀ t) (by simp)
    (fun f s => theta s (f (.deepPoint₀ k m) ^ 2 ^ ((t : ℕ) - 1)) = 0)
    (fun b u s => by simp) 1 fun b => ncard_theta_le_one _

variable (n : ℕ) (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins)
  (m₀ : Fin (G.deep₀ ⟨0, lanes₀_pos hn⟩))

omit hμ in
/-- The directions of the three vectors of `ScalarCond` on the bit before the last. -/
def dirsP (f : FieldIdx G → B) : Fin 3 → B :=
  ![f (.pinPoint i₀) ^ 2 ^ (n + 1), f (.pinPoint i₁) ^ 2 ^ (n + 1),
    f (.deepPoint₀ ⟨0, lanes₀_pos hn⟩ m₀) ^ 2 ^ n]

omit hμ in
/-- The directions of the three vectors of `ScalarCond` on the last bit. -/
def dirsR (f : FieldIdx G → B) : Fin 3 → B :=
  ![f (.pinPoint i₀) ^ 2 ^ (n + 2), f (.pinPoint i₁) ^ 2 ^ (n + 2),
    f (.deepPoint₀ ⟨0, lanes₀_pos hn⟩ m₀) ^ 2 ^ (n + 1)]

omit [Fintype B] hμ in
/-- `dirsP` reads only binding points and a DEEP point, so resampling a challenge `x₀ k` leaves
it unchanged. `linkD2_prob_le` and `linkLast_prob_le` need this to take a challenge as the fresh
coin. -/
theorem dirsP_update_x₀ (b : FieldIdx G → B) (k : Fin G.lanes₀) (u : B) :
    dirsP n hn i₀ i₁ m₀ (Function.update b (.x₀ k) u) = dirsP n hn i₀ i₁ m₀ b := by
  simp [dirsP]

omit [Fintype B] hμ in
/-- The same as `dirsP_update_x₀` for the directions `dirsR` on the last bit. -/
theorem dirsR_update_x₀ (b : FieldIdx G → B) (k : Fin G.lanes₀) (u : B) :
    dirsR n hn i₀ i₁ m₀ (Function.update b (.x₀ k) u) = dirsR n hn i₀ i₁ m₀ b := by
  simp [dirsR]

/-- The quartic factor of the determinant of the last round vanishes, for binding points that
differ and have product other than `1`. The fresh coin is the DEEP point. -/
theorem linkE1_prob_le [CharP B 2] :
    μ.toOuterMeasure
        {f | (f (.pinPoint i₀) ≠ f (.pinPoint i₁) ∧ f (.pinPoint i₀) * f (.pinPoint i₁) ≠ 1) ∧
          linkE1 (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0} ≤
      ((4 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine hμ (FieldIdx.deepPoint₀ ⟨0, lanes₀_pos hn⟩ m₀) (by simp)
    (fun f s =>
      (f (.pinPoint i₀) ≠ f (.pinPoint i₁) ∧ f (.pinPoint i₀) * f (.pinPoint i₁) ≠ 1) ∧
        linkE1 ![f (.pinPoint i₀) ^ 2 ^ (n + 1), f (.pinPoint i₁) ^ 2 ^ (n + 1), s ^ 2 ^ n]
          ![f (.pinPoint i₀) ^ 2 ^ (n + 2), f (.pinPoint i₁) ^ 2 ^ (n + 2), s ^ 2 ^ (n + 1)] = 0)
    (fun b u s => by simp) 4 fun b => ?_
  by_cases hc : b (.pinPoint i₀) ≠ b (.pinPoint i₁) ∧ b (.pinPoint i₀) * b (.pinPoint i₁) ≠ 1
  · exact (Set.ncard_le_ncard (fun s hs => hs.2) (Set.toFinite _)).trans
      (ncard_linkE1_pow_le n _ _ hc.1 hc.2)
  · exact (Set.ncard_le_ncard (t := ∅) (fun s hs => hc hs.1) Set.finite_empty).trans (by simp)

/-- The determinant of the last round without its last challenge vanishes, for a nonzero
quartic factor. The fresh coin is the challenge before the last. -/
theorem linkD2_prob_le :
    μ.toOuterMeasure
        {f | linkE1 (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) ≠ 0 ∧
          linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
            (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0} ≤
      ((2 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine hμ (FieldIdx.x₀ ⟨n + 1, by omega⟩) (by simp)
    (fun f s => linkE1 (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) ≠ 0 ∧
      linkD2 (s * (s + 1)) (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0)
    (fun b u s => by simp only [dirsP_update_x₀, dirsR_update_x₀]) 2 fun b => ?_
  by_cases hc : linkE1 (dirsP n hn i₀ i₁ m₀ b) (dirsR n hn i₀ i₁ m₀ b) ≠ 0
  · refine (Set.ncard_le_ncard (fun s hs => ?_) (Set.toFinite _)).trans
      (ncard_quadratic_root_le_two (linkE0 (dirsP n hn i₀ i₁ m₀ b) (dirsR n hn i₀ i₁ m₀ b))
        (linkE1 (dirsP n hn i₀ i₁ m₀ b) (dirsR n hn i₀ i₁ m₀ b)) hc)
    have h2 := hs.2
    rw [linkD2_eq] at h2
    exact h2
  · exact (Set.ncard_le_ncard (t := ∅) (fun s hs => hc hs.1) Set.finite_empty).trans (by simp)

/-- The determinant of the last round vanishes, when it does not without its last challenge.
The fresh coin is the last challenge. -/
theorem linkLast_prob_le :
    μ.toOuterMeasure
        {f | linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
            (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) ≠ 0 ∧
          linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
              (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) -
            (f (.x₀ ⟨n + 2, by omega⟩) + 1) *
              linkD1 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
                (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine hμ (FieldIdx.x₀ ⟨n + 2, by omega⟩) (by simp)
    (fun f s =>
      linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
          (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) ≠ 0 ∧
        linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
            (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) -
          (s + 1) * linkD1 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
            (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0)
    (fun b u s => ?_) 1 fun b => ?_
  · have hx : Function.update b (FieldIdx.x₀ ⟨n + 2, by omega⟩) u (.x₀ ⟨n + 1, by omega⟩) =
        b (.x₀ ⟨n + 1, by omega⟩) := Function.update_of_ne (by simp) _ _
    simp only [dirsP_update_x₀, dirsR_update_x₀, hx]
  · generalize linkD2 (b (.x₀ ⟨n + 1, by omega⟩) * (b (.x₀ ⟨n + 1, by omega⟩) + 1))
      (dirsP n hn i₀ i₁ m₀ b) (dirsR n hn i₀ i₁ m₀ b) = d₂
    generalize linkD1 (b (.x₀ ⟨n + 1, by omega⟩) * (b (.x₀ ⟨n + 1, by omega⟩) + 1))
      (dirsP n hn i₀ i₁ m₀ b) (dirsR n hn i₀ i₁ m₀ b) = d₁
    by_cases hc : d₂ ≠ 0
    · refine (Set.ncard_le_ncard (t := {s : B | -d₁ * s + (d₂ - d₁) = 0}) (fun s hs => ?_)
        (Set.toFinite _)).trans (ncard_affine_root_le_one _ _ ?_)
      · have h2 : d₂ - (s + 1) * d₁ = 0 := hs.2
        change -d₁ * s + (d₂ - d₁) = 0
        linear_combination h2
      · by_cases h1 : d₁ = 0
        · right
          rw [h1, sub_zero]
          exact hc
        · exact Or.inl (neg_ne_zero.mpr h1)
    · exact (Set.ncard_le_ncard (t := ∅) (fun s hs => hc hs.1) Set.finite_empty).trans (by simp)

end Events

/-! ## The bound -/

section Bound

variable {B : Type*} [Field B] [Fintype B] (β : ℕ → B) {G : Geometry}

/-- **The closed conditions fail with probability at most `scalarCount G / |B|`, given the
binding points.** Let `μ` be a law of the field coins under which every coin other than a
binding point is fresh. In characteristic 2, at a geometry with `n + 3` rounds at level 0, for
two binding points `i₀`, `i₁`, a DEEP point `m₀` of the first round and any opened positions,
the probability that the two binding points differ, have product other than `1`, and
`ScalarCond` fails is at most `scalarCount G / |B|`. -/
theorem scalarCond_fail_fresh_prob_le [CharP B 2] (μ : PMF (FieldIdx G → B))
    (hμ : FreshOff μ (Set.range (FieldIdx.pinPoint (G := G)))) (n : ℕ) (hn : G.lanes₀ = n + 3)
    (i₀ i₁ : Fin G.pins) (m₀ : Fin (G.deep₀ ⟨0, lanes₀_pos hn⟩)) (p₀ : Fin G.queries₀ → B)
    (p₁ : Fin G.queries₁ → B) :
    μ.toOuterMeasure
        {f | (f (.pinPoint i₀) ≠ f (.pinPoint i₁) ∧ f (.pinPoint i₀) * f (.pinPoint i₁) ≠ 1) ∧
          ¬ ScalarCond β (rawOf f p₀ p₁) n hn i₀ i₁ m₀} ≤
      (scalarCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have hsub : {f : FieldIdx G → B |
        (f (.pinPoint i₀) ≠ f (.pinPoint i₁) ∧ f (.pinPoint i₀) * f (.pinPoint i₁) ≠ 1) ∧
          ¬ ScalarCond β (rawOf f p₀ p₁) n hn i₀ i₁ m₀} ⊆
      {f | ∃ k : Fin G.lanes₀, f (.x₀ k) = 0} ∪ ({f | ∃ k : Fin G.lanes₀, f (.scale₀ k) = 0} ∪
      ({f | f .switchScale = 0} ∪
      ({f | ∃ (t : Fin G.lanes₀) (i : Fin G.pins),
          delta (f (.x₀ t)) (f (.pinPoint i) ^ 2 ^ (t : ℕ)) = 0} ∪
      ({f | ∃ k t : Fin G.lanes₀, k < t ∧ ∃ m,
          delta (f (.x₀ t)) ((novelCoins β (rawOf f p₀ p₁)).dir₀ k m t) = 0} ∪
      ({f | ∃ t : Fin G.lanes₀, theta (f (.x₀ t)) (f (.pinPoint i₀) ^ 2 ^ (t : ℕ)) = 0} ∪
      ({f | ∃ t : Fin G.lanes₀, theta (f (.x₀ t)) (f (.pinPoint i₁) ^ 2 ^ (t : ℕ)) = 0} ∪
      ({f | ∃ t : Fin G.lanes₀,
          theta (f (.x₀ t)) (f (.deepPoint₀ ⟨0, lanes₀_pos hn⟩ m₀) ^ 2 ^ ((t : ℕ) - 1)) = 0} ∪
      ({f | f (.pinCoeff i₀) = 0} ∪ ({f | f (.pinCoeff i₁) = 0} ∪
      ({f | f (.coeff₀ ⟨0, lanes₀_pos hn⟩ m₀) = 0} ∪
      ({f | (f (.pinPoint i₀) ≠ f (.pinPoint i₁) ∧ f (.pinPoint i₀) * f (.pinPoint i₁) ≠ 1) ∧
          linkE1 (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0} ∪
      ({f | linkE1 (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) ≠ 0 ∧
          linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
            (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0} ∪
      {f | linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
            (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) ≠ 0 ∧
          linkD2 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
              (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) -
            (f (.x₀ ⟨n + 2, by omega⟩) + 1) *
              linkD1 (f (.x₀ ⟨n + 1, by omega⟩) * (f (.x₀ ⟨n + 1, by omega⟩) + 1))
                (dirsP n hn i₀ i₁ m₀ f) (dirsR n hn i₀ i₁ m₀ f) = 0})))))))))))) := by
    intro f hf
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h14, h15, h16⟩ := hc
    exact hf.2
      { hx := fun k e => h1 ⟨k, e⟩
        hscale := fun k e => h2 ⟨k, e⟩
        hswitch := h3
        hpin := fun t i e => h4 ⟨t, i, e⟩
        hdeep := fun k t hkt m e => h5 ⟨k, t, hkt, m, e⟩
        htheta₀ := fun t e => h6 ⟨t, e⟩
        htheta₁ := fun t e => h7 ⟨t, e⟩
        htheta₂ := fun t e => h8 ⟨t, e⟩
        hw₀ := h9
        hw₁ := h10
        hw₂ := h11
        hne := hf.1.1
        hmul := hf.1.2
        hdet := fun e => h16 ⟨fun e₂ => h15 ⟨fun e₁ => h14 ⟨hf.1, e₁⟩, e₂⟩, e⟩ }
  refine (prob_mono _ hsub).trans ?_
  refine (prob_union_le_add _ (coordsZero_prob_le μ hμ (fun k => FieldIdx.x₀ k) (by simp))
    (prob_union_le_add _ (coordsZero_prob_le μ hμ (fun k => FieldIdx.scale₀ k) (by simp))
    (prob_union_le_add _ (coordZero_prob_le μ hμ FieldIdx.switchScale (by simp))
    (prob_union_le_add _ (deltaPin_prob_le μ hμ)
    (prob_union_le_add _ (deltaDeep_prob_le β μ hμ p₀ p₁)
    (prob_union_le_add _ (thetaPin_prob_le μ hμ i₀)
    (prob_union_le_add _ (thetaPin_prob_le μ hμ i₁)
    (prob_union_le_add _ (thetaDeep_prob_le μ hμ ⟨0, lanes₀_pos hn⟩ m₀)
    (prob_union_le_add _ (coordZero_prob_le μ hμ (FieldIdx.pinCoeff i₀) (by simp))
    (prob_union_le_add _ (coordZero_prob_le μ hμ (FieldIdx.pinCoeff i₁) (by simp))
    (prob_union_le_add _ (coordZero_prob_le μ hμ (FieldIdx.coeff₀ ⟨0, lanes₀_pos hn⟩ m₀) (by simp))
    (prob_union_le_add _ (linkE1_prob_le μ hμ n hn i₀ i₁ m₀)
    (prob_union_le_add _ (linkD2_prob_le μ hμ n hn i₀ i₁ m₀)
      (linkLast_prob_le μ hμ n hn i₀ i₁ m₀)))))))))))))).trans_eq ?_
  simp only [scalarCount, Fintype.card_fin]
  push_cast
  ring

/-- **The closed conditions fail with probability at most `(scalarCount G + 2) / |B|` for
uniform field coins**, the binding points among them. The two more values are for the binding
points `i₀ ≠ i₁` to be equal or to have product `1`. -/
theorem scalarCond_fail_prob_le [CharP B 2] (n : ℕ) (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) (m₀ : Fin (G.deep₀ ⟨0, lanes₀_pos hn⟩)) (p₀ : Fin G.queries₀ → B)
    (p₁ : Fin G.queries₁ → B) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | ¬ ScalarCond β (rawOf f p₀ p₁) n hn i₀ i₁ m₀} ≤
      ((scalarCount G + 2 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have hsub : {f : FieldIdx G → B | ¬ ScalarCond β (rawOf f p₀ p₁) n hn i₀ i₁ m₀} ⊆
      {f | f (.pinPoint i₀) = f (.pinPoint i₁)} ∪
      ({f | f (.pinPoint i₀) * f (.pinPoint i₁) = 1} ∪
      {f | (f (.pinPoint i₀) ≠ f (.pinPoint i₁) ∧ f (.pinPoint i₀) * f (.pinPoint i₁) ≠ 1) ∧
          ¬ ScalarCond β (rawOf f p₀ p₁) n hn i₀ i₁ m₀}) := by
    intro f hf
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc
    exact hc.2.2 ⟨⟨hc.1, hc.2.1⟩, hf⟩
  refine (prob_mono _ hsub).trans ?_
  refine (prob_union_le_add _ (pinEq_prob_le i₀ i₁ hi) (prob_union_le_add _
    (pinMul_prob_le i₀ i₁ hi) (scalarCond_fail_fresh_prob_le β _ (freshOff_uniform _) n hn i₀ i₁
      m₀ p₀ p₁))).trans_eq ?_
  push_cast
  ring

/-- **The scalar part of the public check fails with probability at most
`(scalarCount G + 2) / |B|`.** In characteristic 2, at a geometry with `n + 3` rounds at level 0,
two different binding points and a DEEP point in the first round, and for any opened positions,
`scalarCheck` of the coins of the novel basis fails for uniform field coins with at most that
probability. This is completeness of the retry policy for the scalar tests, with no hypothesis
on the coins. -/
theorem scalarCheck_fail_prob_le [DecidableEq B] [CharP B 2] (n : ℕ) (hn : G.lanes₀ = n + 3)
    (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) (m₀ : Fin (G.deep₀ ⟨0, lanes₀_pos hn⟩))
    (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | scalarCheck (novelCoins β (rawOf f p₀ p₁)) = false} ≤
      ((scalarCount G + 2 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine (prob_mono _ ?_).trans (scalarCond_fail_prob_le β n hn i₀ i₁ hi m₀ p₀ p₁)
  intro f hf hc
  have hf' : scalarCheck (novelCoins β (rawOf f p₀ p₁)) = false := hf
  exact absurd (hf'.symm.trans (scalarCheck_of_scalarCond β _ n hn i₀ i₁ m₀ hc))
    Bool.false_ne_true

/-- **The scalar part of the public check fails with probability at most `scalarCount G / |B|`,
given the binding points.** As `scalarCheck_fail_prob_le`, for given binding points `z` of which
two differ and have product other than `1`, and uniform other field coins. In the game the
binding points are a function of the header, and this is the bound for one header. -/
theorem scalarCheck_fail_pins_prob_le [DecidableEq B] [CharP B 2] (n : ℕ)
    (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins) (m₀ : Fin (G.deep₀ ⟨0, lanes₀_pos hn⟩))
    (z : Fin G.pins → B) (hz : z i₀ ≠ z i₁) (hz' : z i₀ * z i₁ ≠ 1) (p₀ : Fin G.queries₀ → B)
    (p₁ : Fin G.queries₁ → B) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | scalarCheck (novelCoins β (rawOf (withPins z f) p₀ p₁)) = false} ≤
      (scalarCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have h := scalarCond_fail_fresh_prob_le β _ (freshOff_withPins z) n hn i₀ i₁ m₀ p₀ p₁
  rw [PMF.toOuterMeasure_map_apply] at h
  refine (prob_mono _ ?_).trans h
  intro f hf
  have hf' : scalarCheck (novelCoins β (rawOf (withPins z f) p₀ p₁)) = false := hf
  change (z i₀ ≠ z i₁ ∧ z i₀ * z i₁ ≠ 1) ∧
    ¬ ScalarCond β (rawOf (withPins z f) p₀ p₁) n hn i₀ i₁ m₀
  exact ⟨⟨hz, hz'⟩, fun hc => absurd
    (hf'.symm.trans (scalarCheck_of_scalarCond β _ n hn i₀ i₁ m₀ hc)) Bool.false_ne_true⟩

/-- **A coin of `H0` outside `H0'` is zero with probability at most `h0ExtraCount G / |B|`,
given the binding points and the opened positions.** The other field coins are uniform. In the
game this is the bound for one header and one pair of sets of positions. -/
theorem h0_fail_pins_prob_le (z : Fin G.pins → B) (p₀ : Fin G.queries₀ → B)
    (p₁ : Fin G.queries₁ → B) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | LayoutS.H0' (novelCoins β (rawOf (withPins z f) p₀ p₁)) ∧
          ¬ LayoutS.H0 (novelCoins β (rawOf (withPins z f) p₀ p₁))} ≤
      (h0ExtraCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have h := h0_fail_fresh_prob_le β _ (freshOff_withPins z) p₀ p₁
  rwa [PMF.toOuterMeasure_map_apply] at h

end Bound

end PQZcash.Hinoki.ZK.GoodProb

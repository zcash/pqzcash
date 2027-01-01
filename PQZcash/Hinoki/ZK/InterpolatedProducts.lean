module

public import Mathlib.LinearAlgebra.Lagrange
public import PQZcash.Hinoki.ZK.Mask

@[expose] public section

/-!
# Masked products checked together at one point of an interpolation

`Triple.lean` proves that a masked product with its own sacrificed triple can be simulated. This
file is groundwork for a variant that checks `n` masked products with one opening, as
`zakura-core/common` pull request 1474 proposes (read at `3d36b750e`;
`notes/what-if.md` has the study). `InterpolatedSteps.lean` has the step list of the variant. No
theorem about a key or a profile uses this file.

## The variant

The prover holds committed factors `a i`, `b i` for `i < n`, one for each product, and one more
pair `a n`, `b n` that masks no operand. The operands are sent as `l i + a i` and `r i + b i`, as
before. `A` and `B` are the polynomials of degree at most `n` through the factors at fixed
distinct nodes `x 0, …, x n`. The prover also commits the values of `A * B` at `2 * n + 1` nodes,
the first `n + 1` of which are the nodes of the factors. After a challenge `ρ` it sends
`u = A ρ` and `v = B ρ`, and the verifier checks three forms that are linear in the committed
words: the two evaluations, and that the committed values of the product interpolate to `u * v`
at `ρ`.

## Results

* `weight_ne_zero_iff`: the weight of a node at `ρ` is zero exactly when `ρ` is another node.
* `valueAt_snoc` and `map_uniform_valueAt_pair`: the evaluation is the part fixed by the first
  `n` factors plus the last factor times the weight of the last node. So for `ρ` outside the
  first `n` nodes the pair `(u, v)` is uniform when the last pair of factors is, whatever the
  first `n` pairs are.
* `valueAt_node`: at the node of a product the evaluation is the factor of that product, which
  with the masked operand gives the operand. This is what the condition on `ρ` excludes.
* `announce_eq`: the message `Mask.announce` of a pad scaled by the weight of the last node, over
  the clear values `clear`, is the pair of evaluations `(A ρ, B ρ)` with the pad as the last
  pair of factors. The two theorems below are stated with `Mask.announce`, and this identity
  is what makes them statements about the evaluations.
* `evaluations_hvzk_capstone`: the view of the two evaluations has the law of `Mask.simLaw`, for
  every private state, at every public state whose point is outside the first `n` nodes. It is
  `Mask.mask_hvzk_capstone` for the pad `(a n, b n)` scaled by the weight of the last node.
* `stage_hvzk`: the same as a `Stage`, between invariants of which the first says that the point
  is outside the first `n` nodes. `Mask.stage` fixes one homomorphism of the pad for all public
  states, and here the weight is read from the public state.
* `products_low` and `valueAt_products`: the committed values of the product are the products of
  the factors at the first `n + 1` nodes, and they interpolate to `u * v` at every `ρ`. So the
  third check holds for the honest words, and its outcome says nothing about them.

## What is not proved

* Nothing about soundness: that a wrong product fails the check is not stated.
* The private state is frozen and may hold the first `n` pairs of factors, which earlier
  messages have read. That the last pair is drawn inside the stage stands for a pad that the
  prover committed to earlier and that no other message reads, as in `Mask.lean`.
* No step of `Schedule.Kind` has this shape: `Kind.mask` fixes the identity for the homomorphism
  of the pad. `InterpolatedSteps.lean` has a step list of the variant without a new kind: its
  step records the pair divided by the weight (`announce_eq_smul_normal`,
  `InterpolatedChecks.lean`). A replay and a prover model for the new checks are not defined.
* That the nodes and the rejected points of the Rust are those of the hypotheses is a reading of
  the source.
-/

namespace PQZcash.Hinoki.ZK.Interpolated

open PQZcash.Oracle Polynomial

/-! ## The weights of the nodes at a point -/

section Weights

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of node `i` at the point `ρ`: the value at `ρ` of the Lagrange basis polynomial of
node `i` among the nodes `x` (`weight_eq_eval`), as a product over the other nodes. It is
computable when the field operations are. -/
def weight (x : ι → K) (ρ : K) (i : ι) : K :=
  ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ * (ρ - x j)

/-- The weight is the value at `ρ` of the Lagrange basis polynomial of the node. -/
theorem weight_eq_eval (x : ι → K) (ρ : K) (i : ι) :
    weight x ρ i = (Lagrange.basis Finset.univ x i).eval ρ := by
  simp only [weight, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X]

/-- The value at `ρ` interpolated from the values `a` at the nodes `x`. -/
def valueAt (x : ι → K) (ρ : K) (a : ι → K) : K :=
  ∑ i, a i * weight x ρ i

/-- `valueAt` is the value at `ρ` of the interpolation polynomial. -/
theorem valueAt_eq_eval (x : ι → K) (ρ : K) (a : ι → K) :
    valueAt x ρ a = (Lagrange.interpolate Finset.univ x a).eval ρ := by
  simp only [valueAt, weight_eq_eval, Lagrange.interpolate_apply, eval_finsetSum, eval_mul,
    eval_C]

/-- The weight as a product over the other nodes. -/
theorem weight_eq_prod (x : ι → K) (ρ : K) (i : ι) :
    weight x ρ i = ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ * (ρ - x j) :=
  rfl

/-- **The weight of a node is zero exactly at the other nodes.** -/
theorem weight_ne_zero_iff {x : ι → K} (hx : Function.Injective x) (ρ : K) (i : ι) :
    weight x ρ i ≠ 0 ↔ ∀ j, j ≠ i → ρ ≠ x j := by
  rw [weight_eq_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro h j hj hρ
    exact h j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (by rw [hρ, sub_self, mul_zero])
  · intro h j hj
    obtain ⟨hji, -⟩ := Finset.mem_erase.mp hj
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr fun e => hji (hx e).symm))
      (sub_ne_zero.mpr (h j hji))

/-- **At a node the interpolated value is the value of that node.** -/
theorem valueAt_node {x : ι → K} (hx : Function.Injective x) (a : ι → K) (i : ι) :
    valueAt x (x i) a = a i := by
  rw [valueAt_eq_eval]
  exact Lagrange.eval_interpolate_at_node a hx.injOn (Finset.mem_univ i)

end Weights

/-! ## The last value as a pad -/

section Last

variable {K : Type*} [Field K] {n : ℕ}

/-- The part of the interpolated value that the first `n` values fix. -/
def known (x : Fin (n + 1) → K) (ρ : K) (a : Fin n → K) : K :=
  ∑ i : Fin n, a i * weight x ρ i.castSucc

/-- The interpolated value is the known part plus the last value times the weight of the last
node. -/
theorem valueAt_snoc (x : Fin (n + 1) → K) (ρ : K) (a : Fin n → K) (t : K) :
    valueAt x ρ (Fin.snoc a t : Fin (n + 1) → K) = known x ρ a + t * weight x ρ (Fin.last n) := by
  simp only [valueAt, known, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **The weight of the last node is nonzero outside the first `n` nodes.** The last node itself
is allowed. -/
theorem weight_last_ne_zero {x : Fin (n + 1) → K} (hx : Function.Injective x) {ρ : K}
    (hρ : ∀ j : Fin n, ρ ≠ x j.castSucc) : weight x ρ (Fin.last n) ≠ 0 := by
  refine (weight_ne_zero_iff hx ρ (Fin.last n)).mpr fun j hj => ?_
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
  exact hρ k

/-- For a nonzero weight `c`, the last value and the interpolated value correspond one to one. -/
def lastEquiv (k c : K) (hc : c ≠ 0) : K ≃ K where
  toFun t := k + t * c
  invFun u := (u - k) / c
  left_inv t := by
    change (k + t * c - k) / c = t
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hc]
  right_inv u := by
    change k + (u - k) / c * c = u
    rw [div_mul_cancel₀ _ hc, add_sub_cancel]

variable [Fintype K]

/-- **One evaluation is uniform.** For a point outside the first `n` nodes, the interpolated
value is uniform when the last value is, whatever the first `n` values are. -/
theorem map_uniform_valueAt_snoc {x : Fin (n + 1) → K} (hx : Function.Injective x) {ρ : K}
    (hρ : ∀ j : Fin n, ρ ≠ x j.castSucc) (a : Fin n → K) :
    (uniform K).map (fun t => valueAt x ρ (Fin.snoc a t : Fin (n + 1) → K)) = uniform K := by
  have h : (fun t => valueAt x ρ (Fin.snoc a t : Fin (n + 1) → K)) =
      lastEquiv (known x ρ a) (weight x ρ (Fin.last n)) (weight_last_ne_zero hx hρ) :=
    funext fun t => valueAt_snoc x ρ a t
  rw [h, map_uniform_equiv]

/-- **The two evaluations are uniform and independent of the first `n` pairs.** For a point
outside the first `n` nodes, the pair of interpolated values is uniform when the last pair of
values is, whatever the first `n` pairs are. -/
theorem map_uniform_valueAt_pair {x : Fin (n + 1) → K} (hx : Function.Injective x) {ρ : K}
    (hρ : ∀ j : Fin n, ρ ≠ x j.castSucc) (a b : Fin n → K) :
    (uniform (K × K)).map (fun w => (valueAt x ρ (Fin.snoc a w.1 : Fin (n + 1) → K),
      valueAt x ρ (Fin.snoc b w.2 : Fin (n + 1) → K))) = uniform (K × K) := by
  have hc := weight_last_ne_zero hx hρ
  have h : (fun w : K × K => (valueAt x ρ (Fin.snoc a w.1 : Fin (n + 1) → K),
      valueAt x ρ (Fin.snoc b w.2 : Fin (n + 1) → K))) =
      (lastEquiv (known x ρ a) (weight x ρ (Fin.last n)) hc).prodCongr
        (lastEquiv (known x ρ b) (weight x ρ (Fin.last n)) hc) :=
    funext fun w => Prod.ext (valueAt_snoc x ρ a w.1) (valueAt_snoc x ρ b w.2)
  rw [h, map_uniform_equiv]

end Last

/-! ## The two evaluations as a masked message -/

section Message

variable {K : Type*} [Field K] {n : ℕ} {P P' σ σ' E R : Type*}

/-- Both parts of a pair times `c`, as a homomorphism of the pad. -/
def scale (c : K) : K × K →+ K × K :=
  (AddMonoidHom.mulLeft c).prodMap (AddMonoidHom.mulLeft c)

/-- Scaling by a nonzero `c` is onto. -/
theorem scale_surjective {c : K} (hc : c ≠ 0) : Function.Surjective (scale c) := fun w =>
  ⟨(w.1 / c, w.2 / c), Prod.ext (mul_div_cancel₀ _ hc) (mul_div_cancel₀ _ hc)⟩

/-- The weight of the last node at the point of the public state. -/
def lastWeight (nodes : P → Fin (n + 1) → K) (point : P → K) (p : P) : K :=
  weight (nodes p) (point p) (Fin.last n)

/-- The clear part of the two evaluations: what the factors `a s`, `b s` of the `n` products fix.
The private state holds these factors, and the public state the nodes and the point. -/
def clear (nodes : P → Fin (n + 1) → K) (point : P → K) (a b : σ → Fin n → K)
    (p : P) (s : σ) : K × K :=
  (known (nodes p) (point p) (a s), known (nodes p) (point p) (b s))

/-- **The masked message is the pair of evaluations.** With the pad `w` as the last pair of
factors, the message of `Mask.announce` is the values at the point of the two interpolations. -/
theorem announce_eq (nodes : P → Fin (n + 1) → K) (point : P → K) (a b : σ → Fin n → K) (p : P)
    (s : σ) (w : K × K) :
    Mask.announce (scale (lastWeight nodes point p)) (clear nodes point a b) p s w =
      (valueAt (nodes p) (point p) (Fin.snoc (a s) w.1 : Fin (n + 1) → K),
        valueAt (nodes p) (point p) (Fin.snoc (b s) w.2 : Fin (n + 1) → K)) := by
  rw [valueAt_snoc, valueAt_snoc]
  refine Prod.ext ?_ ?_
  · change known (nodes p) (point p) (a s) + lastWeight nodes point p * w.1 = _
    rw [mul_comm, lastWeight]
  · change known (nodes p) (point p) (b s) + lastWeight nodes point p * w.2 = _
    rw [mul_comm, lastWeight]

variable [Fintype K]

/-- **Perfect HVZK of the two evaluations.** At a public state whose nodes are distinct and whose
point is outside the first `n` of them, the view of the two evaluations has the law of the
simulated message, for every private state, every factors of the `n` products and every verifier
kernel. The simulator draws the pair uniformly. By `announce_eq` the real message is the pair
of evaluations at the point, with the pad as the last pair of factors. -/
theorem evaluations_hvzk_capstone (chal : P → K × K → PMF (Result E R))
    (nodes : P → Fin (n + 1) → K) (point : P → K) (a b : σ → Fin n → K) (p : P) (s : σ)
    (hx : Function.Injective (nodes p)) (hρ : ∀ j : Fin n, point p ≠ nodes p j.castSucc) :
    Mask.realView chal (scale (lastWeight nodes point p)) (clear nodes point a b) p s =
      Mask.simLaw chal p :=
  Mask.mask_hvzk_capstone chal _ (scale_surjective (weight_last_ne_zero hx hρ)) _ p s

/-- The two evaluations as a stage: `Mask.stage` with the pad scaled by the weight that the
public state gives. -/
noncomputable def stage (chal : P → K × K → PMF (Result E R)) (nodes : P → Fin (n + 1) → K)
    (point : P → K) (a b : σ → Fin n → K) (step : P → K × K → R → P')
    (next : σ → K × K → R → σ') : Stage P σ (Mask.Abort P (K × K) E) P' σ' :=
  fun p s => Mask.stage chal (scale (lastWeight nodes point p)) (clear nodes point a b) step next
    p s

/-- **The two evaluations are a simulated stage.** The view has the law `Mask.simStageLaw` for
every private state, provided the invariant before the stage gives distinct nodes (`hnodes`) and
a point outside the first `n` of them (`hpoint`), and one completed real step takes `Inv` to
`Inv'` (`hstep`). The simulator is that of an ordinary masked message. -/
theorem stage_hvzk (chal : P → K × K → PMF (Result E R)) (nodes : P → Fin (n + 1) → K)
    (point : P → K) (a b : σ → Fin n → K) (step : P → K × K → R → P')
    (next : σ → K × K → R → σ') {Inv : P → σ → Prop} {Inv' : P' → σ' → Prop}
    (hnodes : ∀ p s, Inv p s → Function.Injective (nodes p))
    (hpoint : ∀ p s, Inv p s → ∀ j : Fin n, point p ≠ nodes p j.castSucc)
    (hstep : ∀ p s, Inv p s → ∀ (w : K × K) (r : R),
      .done r ∈ (chal p (Mask.announce (scale (lastWeight nodes point p))
        (clear nodes point a b) p s w)).support →
        Inv' (step p (Mask.announce (scale (lastWeight nodes point p))
          (clear nodes point a b) p s w) r) (next s w r)) :
    StageHVZK Inv (stage chal nodes point a b step next) (Mask.simStageLaw chal step) Inv' where
  view_eq p s hp :=
    (Mask.stage_hvzk chal (scale (lastWeight nodes point p))
      (scale_surjective (weight_last_ne_zero (hnodes p s hp) (hpoint p s hp)))
      (clear nodes point a b) step next (Inv := fun _ _ => True) (Inv' := fun _ _ => True)
      fun _ _ _ _ _ _ => trivial).view_eq p s trivial
  inv p s hp p' s' hmem := by
    obtain ⟨w, r, hr, rfl, rfl⟩ := Mask.exists_of_done_mem_support_stage (φ :=
      scale (lastWeight nodes point p)) (clear := clear nodes point a b) hmem
    exact hstep p s hp w r hr

end Message

/-! ## The committed values of the product -/

section Products

variable {K : Type*} [Field K] {n : ℕ}

/-- The first `n + 1` of the `2 * n + 1` nodes: the nodes of the factors. -/
def low (y : Fin (2 * n + 1) → K) (i : Fin (n + 1)) : K :=
  y (i.castLE (by omega))

omit [Field K] in
/-- The first `n + 1` nodes are distinct when all are. -/
theorem low_injective {y : Fin (2 * n + 1) → K} (hy : Function.Injective y) :
    Function.Injective (low y) := fun _ _ h =>
  Fin.castLE_injective _ (hy h)

/-- The committed values of the product: at each of the `2 * n + 1` nodes, the product of the
two interpolated values of the factors. -/
def products (y : Fin (2 * n + 1) → K) (a b : Fin (n + 1) → K)
    (j : Fin (2 * n + 1)) : K :=
  valueAt (low y) (y j) a * valueAt (low y) (y j) b

/-- **At the node of a pair of factors the committed value is their product.** -/
theorem products_low {y : Fin (2 * n + 1) → K} (hy : Function.Injective y)
    (a b : Fin (n + 1) → K) (i : Fin (n + 1)) :
    products y a b (i.castLE (by omega)) = a i * b i := by
  have hi : y (i.castLE (by omega)) = low y i := rfl
  rw [products, hi, valueAt_node (low_injective hy), valueAt_node (low_injective hy)]

/-- **The product check holds for the honest words.** The committed values of the product
interpolate, at every point, to the product of the two evaluations of the factors. -/
theorem valueAt_products {y : Fin (2 * n + 1) → K} (hy : Function.Injective y)
    (a b : Fin (n + 1) → K) (ρ : K) :
    valueAt y ρ (products y a b) = valueAt (low y) ρ a * valueAt (low y) ρ b := by
  set A := Lagrange.interpolate Finset.univ (low y) a with hA
  set B := Lagrange.interpolate Finset.univ (low y) b with hB
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hdA : A.degree ≤ (n : WithBot ℕ) := by
    have h := Lagrange.degree_interpolate_le a (low_injective hy).injOn (s := Finset.univ)
    rwa [hcard] at h
  have hdB : B.degree ≤ (n : WithBot ℕ) := by
    have h := Lagrange.degree_interpolate_le b (low_injective hy).injOn (s := Finset.univ)
    rwa [hcard] at h
  have hdeg : (A * B).degree < ((Finset.univ : Finset (Fin (2 * n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt ((degree_mul_le A B).trans (add_le_add hdA hdB)) ?_
    exact_mod_cast (by omega : n + n < 2 * n + 1)
  have hprod : products y a b = fun j => (A * B).eval (y j) := by
    funext j
    rw [products, valueAt_eq_eval, valueAt_eq_eval, eval_mul]
  rw [hprod, valueAt_eq_eval, ← Lagrange.eq_interpolate hy.injOn hdeg, eval_mul,
    valueAt_eq_eval, valueAt_eq_eval]

end Products

end PQZcash.Hinoki.ZK.Interpolated

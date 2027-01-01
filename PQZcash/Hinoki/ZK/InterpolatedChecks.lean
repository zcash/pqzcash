module

public import PQZcash.Hinoki.ZK.Checks
public import PQZcash.Hinoki.ZK.InterpolatedProducts

@[expose] public section

/-!
# The verifier's forms for products checked at one point, and the prover's side of them

`InterpolatedProducts.lean` has the algebra of the variant in which `n` masked products are
checked at one point of an interpolation. This file states what the two sides compute for it, in
the vocabulary of `Checks.lean`: the affine forms that the verifier records, the point at which
it stops, and the clear value that the prover masks. No step list is defined here.
`InterpolatedSteps.lean` has the list.

## The objects

* `productCheck`: the check of one product whose three words are at any indices. It is the
  first of the four `Checks.productChecks` of a sacrificed product. The variant keeps it and
  drops the other three.
* `evalForm` and `evalChecks`: the three forms recorded after the point `ρ`: the evaluation `u`
  against the words of the left factors, `v` against those of the right factors, and `u * v`
  against the words of the product values.
* `pointRule`: the rule of the point. It stops when the point is a node.
* `normal`: the clear value that the prover masks with the last factor, `known / weight`. The
  masked message times the weight is the evaluation (`weight_mul_normal_add`), so the log holds
  the evaluation up to a public nonzero scalar.

## What is proved

* `eval_productCheck`: in characteristic two the check of an honest product has the value zero.
  `eval_productValue` is the corresponding identity for the signs of the Pallas side, in any
  characteristic.
* `eval_evalChecks`: the three forms have the value zero when the words are the factors and the
  product values of `Interpolated.products`, and `u`, `v` are the two evaluations. The third is
  `Interpolated.valueAt_products`.
* `eval_finishAffine_evalChecks`: batching checks that vanish with the three forms keeps the
  value of the claim, for any batch weights.
* `below_productCheck`, `below_evalChecks`: the forms name only the words of the factors and of
  the product values.
* `pointRule_eq_none_iff` and `weight_last_ne_zero_of_pointRule`: past the point, the point is
  no node and the weight of the last node is not zero.
* `announce_eq_smul_normal`: the message of `Interpolated.stage`, which is the pair of
  evaluations, is the weight times the message of an ordinary masked pair with the clear values
  `normal`.

## What is not proved

* Nothing about soundness.
* That a replay records these forms, and that a prover's committed words are the factors and
  the product values, are facts about a replay and a prover model. Neither is defined here.
* The forms have `-u` as their public part. The Rust has `u` in the binary field
  (`pcs/gkr/transcript_masks.rs:388-395` at `3d36b750e`), where the two are equal, and `-u` in
  the Pallas base field (`proof/reductions/masked_pallas.rs:447-470`).
-/

namespace PQZcash.Hinoki.ZK.Interpolated

open PQZcash.Hinoki.ZK.Checks

/-! ## One product -/

section Product

variable {K : Type} [Field K]

/-- The check of one masked product whose factors and product are the words `a`, `b` and `c`:
the first of the four checks of `Checks.productChecks`, with the words at any indices
(`transcript_masks.rs:320-325` at `3d36b750e`). -/
def productCheck (a b c : ℕ) (left right required : Affine K) : Affine K :=
  (Affine.mk (left.announced * right.announced)
    [(a, right.announced), (b, left.announced), (c, 1)]).addScaled required 1

/-- The check is the first check of a sacrificed product at consecutive words. -/
theorem productChecks_head (start : ℕ) (left right required : Affine K) (τ d e : K) :
    (productChecks start left right required τ d e).head? =
      some (productCheck start (start + 1) (start + 2) left right required) :=
  rfl

/-- **The check of an honest product vanishes**, in characteristic two. Let the words `a`, `b`
and `c` be two factors and their product, and let the children be the clear values `l`, `r`
under these factors. If the `required` claim has the value `l * r`, the check has the value
zero. -/
theorem eval_productCheck [CharP K 2] (mask : ℕ → K) (a b c : ℕ) (required : Affine K)
    (l r wa wb : K) (ha : mask a = wa) (hb : mask b = wb) (hc : mask c = wa * wb)
    (hreq : required.eval mask = l * r) :
    (productCheck a b c (.read (l + wa) a) (.read (r + wb) b) required).eval mask = 0 := by
  rw [productCheck, Affine.eval_addScaled, hreq]
  simp only [Affine.eval, Affine.read, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ha, hb, hc, one_mul, add_zero]
  linear_combination (l * r + l * wb + wa * r + 2 * wa * wb) * CharTwo.two_eq_zero (R := K)

/-- **The value of a masked product**, with the signs of the Pallas side
(`masked_pallas.rs:371-394` at `3d36b750e`): for the masked operands `x = l + a`, `y = r + b`
and the product word `c = a * b`, the form `x * y - y * a - x * b + c` has the value `l * r`.
It holds in any characteristic. -/
theorem eval_productValue (mask : ℕ → K) (a b c : ℕ) (l r : K) (hc : mask c = mask a * mask b) :
    (Affine.mk ((l + mask a) * (r + mask b))
      [(a, -(r + mask b)), (b, -(l + mask a)), (c, 1)]).eval mask = l * r := by
  simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, one_mul,
    add_zero]
  ring

end Product

/-! ## The three forms at the point -/

section Forms

variable {K : Type} [Field K]

/-- The form that ties a sent evaluation `u` to the `m` words from `start`: the words with the
weights of the nodes `x` at `ρ`, less `u`. -/
noncomputable def evalForm {m : ℕ} (start : ℕ) (x : Fin m → K) (ρ u : K) : Affine K :=
  ⟨-u, (List.finRange m).map fun j : Fin m => (start + (j : ℕ), weight x ρ j)⟩

/-- The value of the form is the value interpolated from the words, less `u`. -/
theorem eval_evalForm {m : ℕ} (mask : ℕ → K) (start : ℕ) (x : Fin m → K) (ρ u : K) :
    (evalForm start x ρ u).eval mask = valueAt x ρ (fun j => mask (start + (j : ℕ))) - u := by
  have h : ((List.finRange m).map fun j : Fin m => weight x ρ j * mask (start + (j : ℕ))).sum =
      valueAt x ρ fun j => mask (start + (j : ℕ)) := by
    rw [valueAt, Fin.sum_univ_def]
    exact congrArg List.sum (List.map_congr_left fun j _ => mul_comm _ _)
  rw [evalForm, Affine.eval, List.map_map]
  change -u + ((List.finRange m).map fun j : Fin m => weight x ρ j * mask (start + (j : ℕ))).sum =
    _
  rw [h]
  ring

variable {n : ℕ}

/-- The three forms recorded after the point `ρ`, for the `n + 1` left factors from the word
`aStart`, the `n + 1` right factors from `bStart` and the `2 * n + 1` product values from
`cStart`: `u` and `v` against the factors, and `u * v` against the product values. -/
noncomputable def evalChecks (aStart bStart cStart : ℕ) (y : Fin (2 * n + 1) → K) (ρ u v : K) :
    List (Affine K) :=
  [evalForm aStart (low y) ρ u, evalForm bStart (low y) ρ v, evalForm cStart y ρ (u * v)]

/-- **The three forms vanish for an honest prover.** Let the words from `aStart` and `bStart` be
the factors `a` and `b`, and the words from `cStart` the product values
`Interpolated.products y a b`. If `u` and `v` are the two evaluations at `ρ`, each of the three
forms has the value zero, at every point `ρ`. -/
theorem eval_evalChecks (mask : ℕ → K) {aStart bStart cStart : ℕ} {y : Fin (2 * n + 1) → K}
    (hy : Function.Injective y) (a b : Fin (n + 1) → K) (ρ : K)
    (ha : ∀ j : Fin (n + 1), mask (aStart + (j : ℕ)) = a j)
    (hb : ∀ j : Fin (n + 1), mask (bStart + (j : ℕ)) = b j)
    (hc : ∀ j : Fin (2 * n + 1), mask (cStart + (j : ℕ)) = products y a b j) :
    ∀ c ∈ evalChecks aStart bStart cStart y ρ (valueAt (low y) ρ a) (valueAt (low y) ρ b),
      c.eval mask = 0 := by
  intro c hmem
  simp only [evalChecks, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · rw [eval_evalForm, funext ha, sub_self]
  · rw [eval_evalForm, funext hb, sub_self]
  · rw [eval_evalForm, funext hc, valueAt_products hy, sub_self]

/-- **Batching with the three forms keeps the value of the claim.** If the recorded checks
vanish on the words and the words are the factors and the product values of an honest prover,
the claim batched with these checks and the three forms has the value of the claim, for any
batch weights. -/
theorem eval_finishAffine_evalChecks (mask : ℕ → K) (claim : Affine K)
    (checks : List (Affine K)) (batch : List K) (hchecks : ∀ c ∈ checks, c.eval mask = 0)
    {aStart bStart cStart : ℕ} {y : Fin (2 * n + 1) → K} (hy : Function.Injective y)
    (a b : Fin (n + 1) → K) (ρ : K) (ha : ∀ j : Fin (n + 1), mask (aStart + (j : ℕ)) = a j)
    (hb : ∀ j : Fin (n + 1), mask (bStart + (j : ℕ)) = b j)
    (hc : ∀ j : Fin (2 * n + 1), mask (cStart + (j : ℕ)) = products y a b j) :
    (finishAffine claim
      (checks ++ evalChecks aStart bStart cStart y ρ (valueAt (low y) ρ a) (valueAt (low y) ρ b))
      batch).eval mask = claim.eval mask := by
  refine eval_finishAffine mask claim _ batch fun c hmem => ?_
  rcases List.mem_append.mp hmem with h | h
  · exact hchecks c h
  · exact eval_evalChecks mask hy a b ρ ha hb hc c h

end Forms

/-! ## The words that the forms name -/

section Below

variable {K : Type} [Field K] [DecidableEq K] {N : ℕ}

omit [DecidableEq K] in
/-- The check of a product names its three words and the words of the required claim. -/
theorem below_productCheck {a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (left right : Affine K) {required : Affine K} (hreq : required.Below N) :
    (productCheck a b c left right required).Below N := by
  refine Affine.Below.addScaled (fun x hx => ?_) hreq 1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

omit [DecidableEq K] in
/-- The form of an evaluation names the `m` words from `start`. -/
theorem below_evalForm {m start : ℕ} (h : start + m ≤ N) (x : Fin m → K) (ρ u : K) :
    (evalForm start x ρ u).Below N := by
  intro t ht
  simp only [evalForm, List.mem_map] at ht
  obtain ⟨j, -, rfl⟩ := ht
  have := j.2
  change start + (j : ℕ) < N
  omega

omit [DecidableEq K] in
/-- The three forms name the words of the factors and of the product values. -/
theorem below_evalChecks {n aStart bStart cStart : ℕ} (ha : aStart + (n + 1) ≤ N)
    (hb : bStart + (n + 1) ≤ N) (hc : cStart + (2 * n + 1) ≤ N) (y : Fin (2 * n + 1) → K)
    (ρ u v : K) : ∀ c ∈ evalChecks aStart bStart cStart y ρ u v, c.Below N := by
  intro c hmem
  simp only [evalChecks, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact below_evalForm ha _ _ _
  · exact below_evalForm hb _ _ _
  · exact below_evalForm hc _ _ _

end Below

/-! ## The point -/

section Point

variable {K : Type} [Field K] [DecidableEq K] {Why : Type}

/-- The rule of the point: stop when the point `ρ` is one of the nodes `y`. The stop has no
reason, so the rule is a rule of a `coins` step for every type of reasons. The Rust tests this
for the binary field (`transcript_masks.rs:372-374` at `3d36b750e`); on the Pallas side the
weights are not defined at a node and the proof stops for that reason
(`masked_pallas.rs:428-429`). -/
def pointRule {m : ℕ} (y : Fin m → K) (ρ : K) : Option (Option Why) :=
  if ∃ j, ρ = y j then some none else none

omit [Field K] in
/-- The point passes exactly when it is no node. -/
theorem pointRule_eq_none_iff {m : ℕ} (y : Fin m → K) (ρ : K) :
    pointRule (Why := Why) y ρ = none ↔ ∀ j, ρ ≠ y j := by
  unfold pointRule
  split_ifs with h
  · exact ⟨fun h' => h'.elim, fun h' => absurd h (not_exists.mpr h')⟩
  · exact ⟨fun _ => not_exists.mp h, fun _ => rfl⟩

/-- **Past the point the weight of the last node of the factors is not zero.** -/
theorem weight_last_ne_zero_of_pointRule {n : ℕ} {y : Fin (2 * n + 1) → K}
    (hy : Function.Injective y) {ρ : K} (h : pointRule (Why := Why) y ρ = none) :
    weight (low y) ρ (Fin.last n) ≠ 0 :=
  weight_last_ne_zero (low_injective hy) fun j =>
    (pointRule_eq_none_iff (Why := Why) y ρ).mp h (j.castSucc.castLE (by omega))

end Point

/-! ## The clear value of the two evaluations -/

section Normal

variable {K : Type*} [Field K] {n : ℕ}

/-- The clear value that the prover masks with the last factor: the part of the evaluation that
the first `n` factors fix, divided by the weight of the last node. -/
noncomputable def normal (x : Fin (n + 1) → K) (ρ : K) (a : Fin n → K) : K :=
  known x ρ a / weight x ρ (Fin.last n)

/-- **The masked message times the weight is the evaluation.** For a nonzero weight of the last
node, the clear value `normal` plus the last factor `t`, times the weight, is the value at `ρ`
interpolated from the `n` factors and `t`. -/
theorem weight_mul_normal_add {x : Fin (n + 1) → K} {ρ : K}
    (hw : weight x ρ (Fin.last n) ≠ 0) (a : Fin n → K) (t : K) :
    weight x ρ (Fin.last n) * (normal x ρ a + t) =
      valueAt x ρ (Fin.snoc a t : Fin (n + 1) → K) := by
  rw [valueAt_snoc, normal, mul_add, mul_div_cancel₀ _ hw, mul_comm]

/-- **The pair of evaluations is the weight times an ordinary masked pair.** The message of
`Interpolated.stage` at the pad `w`, which is the pair of evaluations (`announce_eq`), is the
weight of the last node times the message of a masked pair with the clear values `normal` and
the same pad under the identity. So a log that holds the second determines the first, and the
weight is public. -/
theorem announce_eq_smul_normal {P σ : Type*} (nodes : P → Fin (n + 1) → K) (point : P → K)
    (a b : σ → Fin n → K) (p : P) (s : σ) (hw : lastWeight nodes point p ≠ 0) (w : K × K) :
    Mask.announce (scale (lastWeight nodes point p)) (clear nodes point a b) p s w =
      (lastWeight nodes point p * (normal (nodes p) (point p) (a s) + w.1),
        lastWeight nodes point p * (normal (nodes p) (point p) (b s) + w.2)) := by
  rw [announce_eq]
  exact Prod.ext (weight_mul_normal_add hw (a s) w.1).symm (weight_mul_normal_add hw (b s) w.2).symm

end Normal

end PQZcash.Hinoki.ZK.Interpolated

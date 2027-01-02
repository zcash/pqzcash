module

public import PQZcash.Hinoki.ZK.Mask
public import PQZcash.Hinoki.ZK.Trace

@[expose] public section

/-!
# The verifier's affine forms in the mask words

Hinoki's verifier never reads a mask word. It carries each claim as an affine form in the
committed mask words, records checks that must vanish on them, and at the end batches the checks
into the claim. This file defines these forms and the steps that update them, and proves that each
step keeps one invariant: the value of the verifier's form on the committed words is the prover's
clear claim. The source is `zakura-core/common` at `aebabca8`, crate `crates/hinoki/src`.

## The objects

* `Affine` is a form `announced + ∑ coefficient * word`, with `eval` on a vector of words. It
  mirrors `pcs/gkr/transcript_masks.rs`, `Affine`. `read`, `scale`, `addScaled` and `dense` are the
  operations of the Rust.
* `gkrRoundAffine`, `gateRoundAffine` and `joinAffine` update a claim in a round of a product tree,
  in a round of the binary gate sumcheck, and at the end of a layer.
* `productChecks` are the four checks of a sacrificed product, and `finishAffine` batches checks
  into a claim.
* `runOpening` is the claim of the opening sumcheck after its rounds, `eqTable` the table of
  equality weights, and `openingWeights` the weights of the round pads.

## What is proved

Each step has its correction identity, in the form "if the form had the clear value before, it
has the clear value after".

* `eval_productChecks`: the four checks vanish for honest messages and derived products, when the
  two clear children multiply to the clear claim. It uses `Mask.product_checks_charTwo` and
  `Triple.checks_of_honest`.
* `eval_finishAffine`: batching checks that vanish does not change the value.
* `eval_eq_dense`: the dense weights give the same value.
* `runOpening_masked`: after the opening rounds, the public claim exceeds the clear claim by the
  initial difference times all challenges plus the round pads with `openingWeights`.
* `tr_clearWord_eq_zero`: a clear word of trace packing has trace zero when the claim before trace
  packing holds, for a trace-dual basis (`DualBasis`).

## What is not proved

These are identities about the verifier's formulas. They are not composed along a run of the
schedule here. `ClaimChain.lean` does that. `DualBasis` is a hypothesis on the basis parameters.
`TraceBasis.lean` shows that a basis of this kind exists, by choice. No lemma says that the basis
of the Rust is one.
-/

namespace PQZcash.Hinoki.ZK.Checks

/-! ## Affine forms -/

/-- **An affine form in the committed mask words.** It stands for the value
`announced + ∑ coefficient * word`. The verifier builds it without reading the words. Mirrors
`pcs/gkr/transcript_masks.rs:68-103`. -/
structure Affine (K : Type) where
  /-- The public part. -/
  announced : K
  /-- The coefficients, as pairs of a word index and a coefficient. An index may repeat. -/
  terms : List (ℕ × K)

namespace Affine

variable {K : Type} [CommRing K]

/-- A public value, with no mask word (`Affine::public`). -/
def const (v : K) : Affine K := ⟨v, []⟩

/-- A masked message `m` whose pad is word `i` (`State::read`, `transcript_masks.rs:123-131`). In
characteristic two its value is the clear message. -/
def read (m : K) (i : ℕ) : Affine K := ⟨m, [(i, 1)]⟩

/-- Multiply the form by `w` (`Affine::scale`). -/
def scale (a : Affine K) (w : K) : Affine K :=
  ⟨a.announced * w, a.terms.map fun x => (x.1, x.2 * w)⟩

/-- Add `w` times the form `b` (`Affine::add_scaled`). -/
def addScaled (a b : Affine K) (w : K) : Affine K :=
  ⟨a.announced + w * b.announced, a.terms ++ b.terms.map fun x => (x.1, x.2 * w)⟩

/-- The value of the form on the mask words `mask`. -/
def eval (a : Affine K) (mask : ℕ → K) : K :=
  a.announced + (a.terms.map fun x => x.2 * mask x.1).sum

/-- The total coefficient of word `i`. -/
def weight (a : Affine K) (i : ℕ) : K :=
  ((a.terms.filter fun x => x.1 = i).map Prod.snd).sum

/-- The coefficients of the first `n` words as a vector, as `State::finish` returns them
(`transcript_masks.rs:212-216`). -/
def dense (a : Affine K) (n : ℕ) : List K :=
  (List.range n).map a.weight

variable (mask : ℕ → K)

/-- A public value is its own value. -/
@[simp] theorem eval_const (v : K) : (const v).eval mask = v := by
  simp [const, eval]

/-- A masked message has the value `m + word i`. -/
@[simp] theorem eval_read (m : K) (i : ℕ) : (read m i).eval mask = m + mask i := by
  simp [read, eval]

/-- The sum of the terms of a scaled list. -/
theorem sum_map_scale (ts : List (ℕ × K)) (w : K) :
    ((ts.map fun x => (x.1, x.2 * w)).map fun x => x.2 * mask x.1).sum =
      (ts.map fun x => x.2 * mask x.1).sum * w := by
  induction ts with
  | nil => simp
  | cons x ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Scaling a form scales its value. -/
@[simp] theorem eval_scale (a : Affine K) (w : K) : (a.scale w).eval mask = a.eval mask * w := by
  simp only [scale, eval, sum_map_scale]
  ring

/-- `addScaled` adds `w` times the value of `b`. -/
@[simp] theorem eval_addScaled (a b : Affine K) (w : K) :
    (a.addScaled b w).eval mask = a.eval mask + w * b.eval mask := by
  simp only [addScaled, eval, List.map_append, List.sum_append, sum_map_scale]
  ring

/-- The coefficient of word `i` after one more term. -/
theorem weight_cons (v : K) (x : ℕ × K) (ts : List (ℕ × K)) (i : ℕ) :
    (Affine.mk v (x :: ts)).weight i = (if x.1 = i then x.2 else 0) + (Affine.mk v ts).weight i := by
  by_cases h : x.1 = i <;> simp [weight, h]

/-- **The dense weights give the same value.** If every term of the form names a word below `n`,
the value is the announced part plus the first `n` words with their total coefficients. -/
theorem eval_eq_dense (a : Affine K) (n : ℕ) (h : ∀ x ∈ a.terms, x.1 < n) :
    a.eval mask = a.announced + ∑ i : Fin n, a.weight i * mask i := by
  obtain ⟨v, ts⟩ := a
  simp only [eval]
  congr 1
  induction ts with
  | nil => simp [weight]
  | cons x ts ih =>
    have hx : x.1 < n := h x (List.mem_cons_self ..)
    have hsingle : ∑ i : Fin n, (if x.1 = (i : ℕ) then x.2 else 0) * mask i = x.2 * mask x.1 := by
      rw [Finset.sum_eq_single (⟨x.1, hx⟩ : Fin n)]
      · simp
      · intro i _ hi
        have : x.1 ≠ (i : ℕ) := fun heq => hi (Fin.ext heq.symm)
        simp [this]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp only [List.map_cons, List.sum_cons, weight_cons, add_mul, Finset.sum_add_distrib, hsingle]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Entry `i` of the dense vector is the total coefficient of word `i`. -/
theorem dense_getD (a : Affine K) (n : ℕ) (i : Fin n) : (a.dense n).getD i 0 = a.weight i := by
  simp [dense, List.getD_eq_getElem?_getD, i.2]

end Affine

/-! ## The rounds of a product tree and of the binary gates -/

section Rounds

variable {K : Type} [Field K] [DecidableEq K]

/-- The claim after one round of a layer of a product tree, for the address coordinate `y`, the
challenge `x` and the two masked messages (`pcs/gkr/mod.rs:1129-1149`). The weights are those of
`Mask.gkrUpdate`. -/
def gkrRoundAffine (y x : K) (claim endpoint high : Affine K) : Affine K :=
  ((claim.scale (Mask.gkrClaimWeight y x)).addScaled endpoint (Mask.gkrWeight y x 0)).addScaled
    high (Mask.gkrWeight y x 1)

omit [DecidableEq K] in
/-- The claim after one round of the binary gate sumcheck (`binary_sumcheck.rs:88-95`). -/
def gateRoundAffine (x : K) (claim constant quadratic : Affine K) : Affine K :=
  ((claim.scale x).addScaled constant 1).addScaled quadratic (x * (1 + x))

omit [DecidableEq K] in
/-- The claim of the next layer: the scalar `z` joins the two children
(`pcs/gkr/mod.rs:1037-1041`). -/
def joinAffine (z : K) (left right : Affine K) : Affine K :=
  (left.scale (1 + z)).addScaled right z

variable (mask : ℕ → K)

/-- The value after a round of a product tree is `Mask.gkrUpdate` of the values before. -/
theorem eval_gkrRoundAffine (y x : K) (claim endpoint high : Affine K) :
    (gkrRoundAffine y x claim endpoint high).eval mask =
      Mask.gkrUpdate y x (claim.eval mask) ![endpoint.eval mask, high.eval mask] := by
  simp only [gkrRoundAffine, Affine.eval_addScaled, Affine.eval_scale, Mask.gkrUpdate,
    Mask.linUpdate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit [DecidableEq K] in
/-- The value after a round of the binary gates is `Mask.binaryUpdate` of the values before. -/
theorem eval_gateRoundAffine (x : K) (claim constant quadratic : Affine K) :
    (gateRoundAffine x claim constant quadratic).eval mask =
      Mask.binaryUpdate x (claim.eval mask) (constant.eval mask) (quadratic.eval mask) := by
  simp only [gateRoundAffine, Affine.eval_addScaled, Affine.eval_scale, Mask.binaryUpdate_eq]
  ring

omit [DecidableEq K] in
/-- The value of the joined claim. -/
theorem eval_joinAffine (z : K) (left right : Affine K) :
    (joinAffine z left right).eval mask = (1 + z) * left.eval mask + z * right.eval mask := by
  simp only [joinAffine, Affine.eval_addScaled, Affine.eval_scale]
  ring

end Rounds

/-! ## The checks of a sacrificed product -/

section Product

variable {K : Type} [Field K]

/-- The four checks of a sacrificed product whose triples start at word `start`: the product
check against the `required` claim, the two differences, and the comparison of the two triples
(`transcript_masks.rs:155-195`). The words are `a, b, c, a', b', c'` in this order. -/
def productChecks (start : ℕ) (left right required : Affine K) (τ d e : K) : List (Affine K) :=
  [(Affine.mk (left.announced * right.announced)
      [(start, right.announced), (start + 1, left.announced), (start + 2, 1)]).addScaled required 1,
    ⟨d, [(start, 1), (start + 3, τ)]⟩,
    ⟨e, [(start + 1, 1), (start + 4, 1)]⟩,
    ⟨d * e, [(start + 2, 1), (start + 5, τ), (start + 3, τ * e), (start + 4, d)]⟩]

/-- The claim with the batched checks added: check `k` with weight `batch k`
(`transcript_masks.rs:208-211`). -/
def finishAffine (claim : Affine K) (checks : List (Affine K)) (batch : List K) : Affine K :=
  (checks.zip batch).foldl (fun c x => c.addScaled x.1 x.2) claim

variable (mask : ℕ → K)

/-- **Batching checks that vanish keeps the value.** If every recorded check has the value zero,
the batched claim has the value of the claim, for any batch weights. -/
theorem eval_finishAffine (claim : Affine K) (checks : List (Affine K)) (batch : List K)
    (h : ∀ c ∈ checks, c.eval mask = 0) :
    (finishAffine claim checks batch).eval mask = claim.eval mask := by
  unfold finishAffine
  induction checks generalizing claim batch with
  | nil => rfl
  | cons c cs ih =>
    cases batch with
    | nil => rfl
    | cons w ws =>
      rw [List.zip_cons_cons, List.foldl_cons, ih _ _ fun c' hc' => h c' (List.mem_cons_of_mem _ hc'),
        Affine.eval_addScaled, h c (List.mem_cons_self ..), mul_zero, add_zero]

variable [CharP K 2]

/-- **The checks of an honest sacrifice vanish.** Let the six words from `start` be the factors
`a, b`, their product, the alternate factors `a', b'` and their product. Let the children be the
clear values `l, r` under the pads `a, b`, and let the differences be `Triple.respond τ` of the
factors. If the `required` claim has the value `l * r`, each of the four checks has the value
zero. The signs are matched by `Mask.product_checks_charTwo`, and the identities are
`Triple.checks_of_honest`. -/
theorem eval_productChecks (start : ℕ) (required : Affine K) (l r τ : K) (w : Triple.Factors K)
    (ha : mask start = w.1.1) (hb : mask (start + 1) = w.1.2)
    (hc : mask (start + 2) = w.1.1 * w.1.2) (ha' : mask (start + 3) = w.2.1)
    (hb' : mask (start + 4) = w.2.2) (hc' : mask (start + 5) = w.2.1 * w.2.2)
    (hreq : required.eval mask = l * r) :
    ∀ c ∈ productChecks start (.read (l + w.1.1) start) (.read (r + w.1.2) (start + 1)) required τ
      (Triple.respond τ w).1 (Triple.respond τ w).2, c.eval mask = 0 := by
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := w
  obtain ⟨hresp, hprod, hd, he, hs⟩ := Mask.product_checks_charTwo τ (l + a) (r + b)
    (Triple.respond τ ((a, b), (a', b'))).1 (Triple.respond τ ((a, b), (a', b'))).2 a b (a * b) a'
    b' (a' * b')
  obtain ⟨-, -, hclaim, hd0, he0, hs0⟩ := Triple.checks_of_honest l r a b a' b' τ
  simp only at ha hb hc ha' hb' hc'
  intro c hmem
  simp only [productChecks, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · rw [Affine.eval_addScaled, hreq]
    simp only [Affine.eval, Affine.read, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ha, hb, hc, one_mul, add_zero]
    have h := hprod.trans hclaim
    linear_combination h + (l * r) * (CharTwo.two_eq_zero (R := K))
  · simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, ha',
      one_mul, add_zero]
    have h := hd.trans hd0
    simp only [Triple.respond] at h ⊢
    linear_combination h
  · simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb, hb',
      one_mul, add_zero]
    have h := he.trans he0
    simp only [Triple.respond] at h ⊢
    linear_combination h
  · simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, hc', ha',
      hb', one_mul, add_zero]
    have h := hs.trans hs0
    simp only [Triple.respond] at h ⊢
    linear_combination h

end Product

/-! ## The opening sumcheck -/

section Opening

variable {K : Type} [CommRing K]

/-- The claim of the opening sumcheck after the rounds `rs`. A round is its two sent coefficients
and its challenge (`ring_switch/mod.rs:412-424`). -/
def runOpening (target : K) (rs : List ((K × K) × K)) : K :=
  rs.foldl (fun t r => Mask.binaryUpdate r.2 t r.1.1 r.1.2) target

/-- The weights of the pads of the opening rounds, two for each round, in the order of the
committed words (`ring_switch/mod.rs:72-80`). -/
def openingWeights (point : List K) : List K :=
  (Mask.maskWeights point).1.flatMap fun w => [w.1, w.2]

/-- The table of the equality weights of a point, as `binary_field.rs:334-345` builds it: each
coordinate `x` sends the table `w` to `w * (1 + x)` followed by `w * x`. -/
def eqTable (point : List K) : List K :=
  point.foldl (fun w x => w.map (fun a => a + a * x) ++ w.map fun a => a * x) [1]

/-- An honest round of the opening sumcheck: the clear coefficients, their pads and the
challenge. -/
abbrev OpenRound (K : Type) := ((K × K) × (K × K)) × K

/-- The round as the verifier reads it: masked coefficients and the challenge. -/
def OpenRound.sent (r : OpenRound K) : (K × K) × K :=
  ((r.1.1.1 + r.1.2.1, r.1.1.2 + r.1.2.2), r.2)

/-- The round without its pads. -/
def OpenRound.clear (r : OpenRound K) : (K × K) × K := (r.1.1, r.2)

/-- The pads of the rounds as committed words, two for each round. -/
def openingPads (rs : List (OpenRound K)) : List K :=
  rs.flatMap fun r => [r.1.2.1, r.1.2.2]

/-- **The correction of the opening rounds.** Let the public claim start at `c + Δ` and the clear
claim at `c`. After the rounds, the public claim is the clear claim plus `Δ` times the product of
all challenges, plus the round pads with the weights `openingWeights`, for the claim that
`runOpening` computes. `Δ` is the inherited mask claim, and its factor is the `tail` of
`ring_switch/mod.rs:51-54`. -/
theorem runOpening_masked (c Δ : K) (rs : List (OpenRound K)) :
    runOpening (c + Δ) (rs.map OpenRound.sent) =
      runOpening c (rs.map OpenRound.clear) + (Mask.maskWeights (rs.map Prod.snd)).2 * Δ +
        (List.zipWith (· * ·) (openingWeights (rs.map Prod.snd)) (openingPads rs)).sum := by
  induction rs generalizing c Δ with
  | nil => simp [runOpening, Mask.maskWeights, openingWeights, openingPads]
  | cons r rs ih =>
    obtain ⟨⟨⟨a, b⟩, ⟨u₀, u₁⟩⟩, x⟩ := r
    have hstep : Mask.binaryUpdate x (c + Δ) (a + u₀) (b + u₁) =
        Mask.binaryUpdate x c a b + (x * Δ + u₀ + x * (1 + x) * u₁) := by
      simp only [Mask.binaryUpdate]
      ring
    have ih' := ih (Mask.binaryUpdate x c a b) (x * Δ + u₀ + x * (1 + x) * u₁)
    simp only [runOpening] at ih' ⊢
    simp only [List.map_cons, List.foldl_cons, OpenRound.sent, OpenRound.clear, hstep, ih',
      Mask.maskWeights, openingWeights, openingPads, List.flatMap_cons, List.cons_append,
      List.nil_append, List.zipWith_cons_cons, List.sum_cons]
    ring

end Opening

/-! ## Trace zero from the claim before trace packing

The clear words of trace packing have trace zero exactly when the claim that trace packing
receives holds. The verifier's trace check enforces the claim in this way, and an honest prover
passes it for this reason. The statement needs the basis of `trace_packing.rs:16-69` to be
trace-dual, which `DualBasis` states. -/

section TraceZero

variable {B ι κ : Type} [Field B] [Fintype ι] [Fintype κ] {n : ℕ} {coord : B → ι → B}
  {basis dual : ι → B} {rho : B}

/-- **A trace-dual basis.** `coord x i` is coordinate `i` of the word `x` in the basis `basis`.
The trace of `dual i * x` is that coordinate, and `rho` has trace one. The Rust builds `dual` by
inverting the Gram matrix of the trace form and tests the first property
(`trace_packing.rs:38-63`, `:166-173`). -/
structure DualBasis (n : ℕ) (coord : B → ι → B) (basis dual : ι → B) (rho : B) : Prop where
  /-- The dual basis extracts each coordinate. -/
  tr_dual : ∀ i x, Trace.tr n (dual i * x) = coord x i
  /-- `rho` has trace one. -/
  tr_rho : Trace.tr n rho = 1
  /-- A word is the sum of its coordinates times the basis words. -/
  expand : ∀ x, ∑ a, coord x a * basis a = x

variable [CharP B 2]

namespace DualBasis

variable (D : DualBasis n coord basis dual rho)

include D

/-- A coordinate is additive. -/
theorem coord_add (x y : B) (i : ι) : coord (x + y) i = coord x i + coord y i := by
  rw [← D.tr_dual, mul_add, Trace.tr_add, D.tr_dual, D.tr_dual]

omit [CharP B 2] in
/-- The coordinates of zero are zero. -/
theorem coord_zero (i : ι) : coord (0 : B) i = 0 := by
  rw [← D.tr_dual, mul_zero, Trace.tr_zero]

/-- A coordinate of a finite sum is the sum of the coordinates. -/
theorem coord_sum {α : Type} (s : Finset α) (f : α → B) (i : ι) :
    coord (∑ j ∈ s, f j) i = ∑ j ∈ s, coord (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.coord_zero i
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.coord_add, ih]

omit [CharP B 2] in
/-- Multiplying a word by `0` or `1` multiplies its coordinates. -/
theorem coord_bit_mul {c : B} (hc : c = 0 ∨ c = 1) (x : B) (i : ι) :
    coord (c * x) i = c * coord x i := by
  rcases hc with rfl | rfl
  · rw [zero_mul, zero_mul, D.coord_zero]
  · rw [one_mul, one_mul]

variable [Fintype B]

/-- A coordinate is `0` or `1`. -/
theorem coord_bit (hn : Fintype.card B = 2 ^ n) (x : B) (i : ι) : coord x i = 0 ∨ coord x i = 1 := by
  rw [← D.tr_dual]
  exact Trace.tr_eq_zero_or_eq_one hn _

end DualBasis

/-- The trace of a finite sum is the sum of the traces. -/
theorem tr_sum {α : Type} (s : Finset α) (f : α → B) :
    Trace.tr n (∑ j ∈ s, f j) = ∑ j ∈ s, Trace.tr n (f j) :=
  map_sum (Trace.trHom n) f s

omit [CharP B 2] in
/-- Multiplying a word by `0` or `1` multiplies its trace. -/
theorem tr_bit_mul {c : B} (hc : c = 0 ∨ c = 1) (x : B) : Trace.tr n (c * x) = c * Trace.tr n x := by
  rcases hc with rfl | rfl
  · rw [zero_mul, zero_mul, Trace.tr_zero]
  · rw [one_mul, one_mul]

variable [Fintype B]

/-- **The trace of a clear word of trace packing.** For a trace-dual basis, the trace of clear
word `i`, as `Trace.clearWord` and `trace_packing.rs:87-115` compute it, is coordinate `i` of the
error of the incoming claim: the mask part plus the target plus the tensor-weighted sum of the
witness bits. Bit `k` of witness word `j` has the weight `wordWeight j * lane k`. -/
theorem tr_clearWord (hn : Fintype.card B = 2 ^ n) (D : DualBasis n coord basis dual rho)
    (lane : ι → B) (target maskEval : B) (wordWeight w : κ → B) (i : ι) :
    Trace.tr n (Trace.clearWord coord basis dual lane rho target maskEval
        (Trace.slices coord wordWeight w) i) =
      coord (maskEval + target + ∑ j, ∑ k, wordWeight j * lane k * coord (w j) k) i := by
  have hbit := D.coord_bit hn
  -- The witness part, coordinate by coordinate.
  have hslice : ∀ a k, Trace.tr n (dual k * Trace.slices coord wordWeight w a) =
      ∑ j, coord (wordWeight j) a * coord (w j) k := fun a k => by
    rw [D.tr_dual, Trace.slices, D.coord_sum]
    exact Finset.sum_congr rfl fun j _ => D.coord_bit_mul (hbit _ _) _ _
  have hwitness : Trace.tr n (Trace.witnessPart coord basis dual lane
      (Trace.slices coord wordWeight w) i) =
        ∑ a, ∑ k, coord (basis a * lane k) i * ∑ j, coord (wordWeight j) a * coord (w j) k := by
    rw [Trace.witnessPart, tr_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tr_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [tr_bit_mul (hbit _ _), hslice]
  -- The same sum from the claim: expand each word weight in the basis.
  have hterm : ∀ j k, coord (wordWeight j * lane k * coord (w j) k) i =
      coord (w j) k * ∑ a, coord (wordWeight j) a * coord (basis a * lane k) i := fun j k => by
    rw [mul_comm, D.coord_bit_mul (hbit _ _)]
    congr 1
    conv_lhs => rw [← D.expand (wordWeight j), Finset.sum_mul, D.coord_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, D.coord_bit_mul (hbit _ _)]
  have hclaim : coord (∑ j, ∑ k, wordWeight j * lane k * coord (w j) k) i =
      ∑ j, ∑ k, coord (w j) k * ∑ a, coord (wordWeight j) a * coord (basis a * lane k) i := by
    rw [D.coord_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D.coord_sum]
    exact Finset.sum_congr rfl fun k _ => hterm j k
  rw [Trace.clearWord, Trace.tr_add, Trace.tr_add, D.tr_dual, mul_comm rho,
    tr_bit_mul (hbit _ _), D.tr_rho, mul_one, hwitness, D.coord_add, D.coord_add, hclaim]
  congr 1
  simp only [Finset.mul_sum]
  calc ∑ a, ∑ k, ∑ j, coord (basis a * lane k) i * (coord (wordWeight j) a * coord (w j) k)
      = ∑ a, ∑ j, ∑ k, coord (basis a * lane k) i * (coord (wordWeight j) a * coord (w j) k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ k, coord (basis a * lane k) i * (coord (wordWeight j) a * coord (w j) k) :=
        Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ a, coord (basis a * lane k) i * (coord (wordWeight j) a * coord (w j) k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun a _ => by ring

/-- **Trace zero from the claim.** If the claim before trace packing holds, that is the target is
the mask part plus the tensor-weighted sum of the witness bits, every clear word of trace packing
has trace zero. This is the fact that `Recovery.Obligations.trace_zero` asks for. -/
theorem tr_clearWord_eq_zero (hn : Fintype.card B = 2 ^ n) (D : DualBasis n coord basis dual rho)
    (lane : ι → B) (target maskEval : B) (wordWeight w : κ → B)
    (hclaim : target = maskEval + ∑ j, ∑ k, wordWeight j * lane k * coord (w j) k) (i : ι) :
    Trace.tr n (Trace.clearWord coord basis dual lane rho target maskEval
        (Trace.slices coord wordWeight w) i) = 0 := by
  rw [tr_clearWord hn D, hclaim]
  have hzero : maskEval + (maskEval + ∑ j, ∑ k, wordWeight j * lane k * coord (w j) k) +
      ∑ j, ∑ k, wordWeight j * lane k * coord (w j) k = 0 := by
    linear_combination (maskEval + ∑ j, ∑ k, wordWeight j * lane k * coord (w j) k) *
      (CharTwo.two_eq_zero (R := B))
  rw [hzero, D.coord_zero]

end TraceZero

/-! ## The words that a form names

`Affine.eval_eq_dense` asks that every term names a word below the length of the dense vector.
The lemmas below give that bound for each form that the verifier builds. -/

section Below

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

/-- Every term of the form names a word below `n`. -/
def Affine.Below (n : ℕ) (a : Affine K) : Prop :=
  ∀ x ∈ a.terms, x.1 < n

omit [Field K] [DecidableEq K] in
/-- A constant names no word. -/
theorem Affine.below_const (n : ℕ) (v : K) : (Affine.const v).Below n := by
  simp [Affine.Below, Affine.const]

omit [DecidableEq K] in
/-- A masked message names its pad. -/
theorem Affine.below_read {i : ℕ} (h : i < n) (m : K) : (Affine.read m i).Below n := by
  simp [Affine.Below, Affine.read, h]

omit [DecidableEq K] in
/-- Scaling keeps the words. -/
theorem Affine.Below.scale {a : Affine K} (h : a.Below n) (w : K) : (a.scale w).Below n := by
  intro x hx
  simp only [Affine.scale, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

omit [DecidableEq K] in
/-- A sum names the words of its two parts. -/
theorem Affine.Below.addScaled {a b : Affine K} (ha : a.Below n) (hb : b.Below n) (w : K) :
    (a.addScaled b w).Below n := by
  intro x hx
  simp only [Affine.addScaled, List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact ha x hx
  · exact hb y hy

/-- A round of a product tree names the words of the claim and of the two messages. -/
theorem below_gkrRoundAffine {claim endpoint high : Affine K} (hc : claim.Below n)
    (he : endpoint.Below n) (hh : high.Below n) (y x : K) :
    (gkrRoundAffine y x claim endpoint high).Below n :=
  ((hc.scale _).addScaled he _).addScaled hh _

omit [DecidableEq K] in
/-- A round of the binary gates names the words of the claim and of the two messages. -/
theorem below_gateRoundAffine {claim constant quadratic : Affine K} (hc : claim.Below n)
    (h0 : constant.Below n) (h2 : quadratic.Below n) (x : K) :
    (gateRoundAffine x claim constant quadratic).Below n :=
  ((hc.scale _).addScaled h0 _).addScaled h2 _

omit [DecidableEq K] in
/-- The joined claim names the words of the two children. -/
theorem below_joinAffine {left right : Affine K} (hl : left.Below n) (hr : right.Below n)
    (z : K) : (joinAffine z left right).Below n :=
  (hl.scale _).addScaled hr _

omit [DecidableEq K] in
/-- The checks of a product name its six words and the words of the required claim. -/
theorem below_productChecks {start : ℕ} (h : start + 5 < n) {required : Affine K}
    (hreq : required.Below n) (left right : Affine K) (τ d e : K) :
    ∀ c ∈ productChecks start left right required τ d e, c.Below n := by
  intro c hc
  simp only [productChecks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine Affine.Below.addScaled (fun x hx => ?_) hreq 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp only <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp only <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

omit [DecidableEq K] in
/-- The batched claim names the words of the claim and of the checks. -/
theorem below_finishAffine {claim : Affine K} {checks : List (Affine K)} (hc : claim.Below n)
    (hs : ∀ c ∈ checks, c.Below n) (batch : List K) :
    (finishAffine claim checks batch).Below n := by
  unfold finishAffine
  induction checks generalizing claim batch with
  | nil => exact hc
  | cons c cs ih =>
    cases batch with
    | nil => exact hc
    | cons w ws =>
      exact ih (hc.addScaled (hs c (List.mem_cons_self ..)) w)
        (fun c' h' => hs c' (List.mem_cons_of_mem _ h')) ws

end Below

end PQZcash.Hinoki.ZK.Checks

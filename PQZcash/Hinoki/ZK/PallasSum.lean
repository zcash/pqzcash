module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import PQZcash.Hinoki.ZK.Fp64Sum

@[expose] public section

/-!
# The algebra of the masked Pallas reduction

The masked Pallas reduction (`proof/reductions/masked_pallas.rs`, zakura-core at `aebabca8`) sends
field elements under pad words and replays them as affine forms in the pad words. This file has
the algebra of that replay and of the bridge to the integers, over any commutative ring, with no
schedule and no prover.

* Forms. `Affine.unmask m i` is a message sent under pad word `i`, with value `m - word i`
  (`Affine::masked`, `masked_pallas.rs:112-117`). `Affine.product` is the form of a masked
  product (`masked_product`, `masked_pallas.rs:249-268`), and `Affine.gateForm`,
  `Affine.roundForm` are the claims after a round.
* The gate sumcheck. `gateSum` is the sum over the cube of the products of the factor tables of
  each group, and `roundPoly` the round polynomial (`add_coefficients`,
  `pallas_gate_sumcheck/mod.rs:304-330`). `gateUpdate_sentCoeffs` and `roundPoly_eval` say that
  the claim after an honest round is the sum of the bound tables.
* Canonical representatives. `Canon K m` gives each element of `K` an integer below `m`, and
  `Canon.cong_holds` turns an equation of `K` in committed bits into a congruence modulo `m`.
* Digits. `sum_colTerms`: the column sums of limbs against the digits of public weights, with
  the powers of the radix, are the sum of the limb values times the weights
  (`column_sums`, `fp64_bit_sumcheck.rs:138-148`).
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset Polynomial

/-! ## Forms in the pad words -/

namespace Affine

variable {K : Type} [CommRing K] (mask : ℕ → K)

/-- The form of a message `m` that was sent as a clear value plus pad word `i`: its value is
`m - word i` (`Affine::masked`, `masked_pallas.rs:112-117`). -/
def unmask (m : K) (i : ℕ) : Affine K := ⟨m, [(i, -1)]⟩

/-- The form of pad word `i`. -/
def word (i : ℕ) : Affine K := ⟨0, [(i, 1)]⟩

/-- The form of the product of two operands sent as `x` and `y` under the pad words `s` and
`s + 1`, with the product of the two pads at `s + 2` (`masked_product`,
`masked_pallas.rs:261-267`). -/
def product (x y : K) (s : ℕ) : Affine K := ⟨x * y, [(s, -y), (s + 1, -x), (s + 2, 1)]⟩

/-- The sum of forms with weights. -/
def sumScaled (l : List (K × Affine K)) : Affine K :=
  l.foldr (fun x acc => acc.addScaled x.2 x.1) (const 0)

/-- The claim after a round of the gate sumcheck: the claim scaled by the challenge `r`, plus
the sent coefficients under the pad words from `n` with the weights `Mask.gateWeight`
(`reduce_masked`, `pallas_gate_sumcheck/mod.rs:197-216`). -/
def gateForm {d : ℕ} (r : K) (claim : Affine K) (m : Fin d → K) (n : ℕ) : Affine K :=
  (claim.scale r).addScaled
    (sumScaled ((List.finRange d).map fun k : Fin d =>
      (Mask.gateWeight r k, unmask (m k) (n + k)))) 1

/-- The claim after a round of the product sumcheck, from the forms of the constant and the
quadratic coefficient (`masked_pallas.rs:331-335`). -/
def roundForm (x : K) (claim constant quadratic : Affine K) : Affine K :=
  ((claim.scale x).addScaled constant (1 - 2 * x)).addScaled quadratic (x * (x - 1))

/-- The form `unmask m i` has the value `m - mask i`: the message without its pad. -/
@[simp] theorem eval_unmask (m : K) (i : ℕ) : (unmask m i).eval mask = m - mask i := by
  simp [unmask, eval, sub_eq_add_neg]

/-- The form `word i` has the value of pad word `i`. -/
@[simp] theorem eval_word (i : ℕ) : (word i : Affine K).eval mask = mask i := by
  simp [word, eval]

/-- The value of a masked product, when the operands were sent under their pads and the third
word is the product of the two pads: the product of the clear operands. -/
theorem eval_product {x y : K} {s : ℕ} (h : mask (s + 2) = mask s * mask (s + 1)) :
    (product (x + mask s) (y + mask (s + 1)) s).eval mask = x * y := by
  simp only [product, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h]
  ring

/-- The value of a weighted sum of forms is the weighted sum of their values. Used for
`eval_gateForm`. -/
theorem eval_sumScaled (l : List (K × Affine K)) :
    (sumScaled l).eval mask = (l.map fun x => x.1 * x.2.eval mask).sum := by
  induction l with
  | nil => simp [sumScaled]
  | cons x l ih =>
    simp only [sumScaled, List.foldr_cons, eval_addScaled, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_comm]

/-- The value of the claim after a round of the gate sumcheck is `Mask.gateUpdate` of the value
before it and the values of the sent coefficients. -/
theorem eval_gateForm {d : ℕ} (r : K) (claim : Affine K) (m : Fin d → K) (n : ℕ) :
    (gateForm r claim m n).eval mask =
      Mask.gateUpdate r (claim.eval mask) fun k => m k - mask (n + k) := by
  simp only [gateForm, eval_addScaled, eval_scale, eval_sumScaled, List.map_map, one_mul,
    Mask.gateUpdate, Mask.linUpdate, Fin.sum_univ_def]
  rw [mul_comm]
  congr 2
  exact List.map_congr_left fun k _ => by simp

/-- The value of the claim after a round of the product sumcheck is `evalRound` of the value
before it and the values of the two coefficients. -/
theorem eval_roundForm (x : K) (claim constant quadratic : Affine K) :
    (roundForm x claim constant quadratic).eval mask =
      evalRound (claim.eval mask) ![constant.eval mask, quadratic.eval mask] x := by
  simp only [roundForm, eval_addScaled, eval_scale, evalRound, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- A form with no term for word `i` has weight zero there. -/
theorem weight_eq_zero (a : Affine K) (i : ℕ) (h : ∀ x ∈ a.terms, x.1 ≠ i) : a.weight i = 0 := by
  rw [weight, List.filter_eq_nil_iff.2 fun x hx => by simpa using h x hx]
  rfl

end Affine

/-! ## Pad words in the order drawn -/

section Agree

variable {K : Type}

/-- The words `π` begin with the list `l`. The invariants of the replay speak of every `π` that
begins with the words drawn so far, so they survive later draws. -/
def Agree (π : ℕ → K) (l : List K) : Prop := ∀ i (h : i < l.length), π i = l[i]

/-- Words that begin with `l ++ l'` begin with `l`: an invariant about the words drawn so far
survives later draws. -/
theorem Agree.left {π : ℕ → K} {l l' : List K} (h : Agree π (l ++ l')) : Agree π l :=
  fun i hi => by
    have := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this

/-- Words that begin with `l ++ l'` hold `l'` from position `l.length` on: the words of the
latest draw. -/
theorem Agree.right {π : ℕ → K} {l l' : List K} (h : Agree π (l ++ l')) (i : ℕ)
    (hi : i < l'.length) : π (l.length + i) = l'[i] := by
  have := h (l.length + i) (by rw [List.length_append]; omega)
  simpa [List.getElem_append_right (Nat.le_add_right _ _)] using this

/-- The list `l` read with default `0` begins with `l`: the canonical words that agree with the
draws so far. -/
theorem agree_getD [Zero K] (l : List K) : Agree (fun i => l.getD i 0) l :=
  fun i hi => by simp [hi]

/-- Two vectors that begin with `l` agree below its length. -/
theorem Agree.eq {π π' : ℕ → K} {l : List K} (h : Agree π l) (h' : Agree π' l) {i : ℕ}
    (hi : i < l.length) : π i = π' i :=
  (h i hi).trans (h' i hi).symm

end Agree

/-! ## The gate sumcheck -/

section Gate

variable {K : Type} [CommRing K]

/-- The coefficients that a round with `d` messages sends for the round polynomial `g`: the
constant one, then those of `X ^ 2` up to `X ^ d` (`pallas_gate_sumcheck/mod.rs:197-211`). It is
`Mask.sent` without the successor in its type. -/
def sentCoeffs (d : ℕ) (g : K[X]) : Fin d → K :=
  fun k => if (k : ℕ) = 0 then g.coeff 0 else g.coeff (k + 1)

/-- The update of the claim `g(0) + g(1)` by the sent coefficients of `g` is `g(r)`, for a round
polynomial of degree at most the number `d ≥ 1` of messages. -/
theorem gateUpdate_sentCoeffs {d : ℕ} (hd : 0 < d) (r : K) (g : K[X]) (hg : g.natDegree ≤ d) :
    Mask.gateUpdate r (g.eval 0 + g.eval 1) (sentCoeffs d g) = g.eval r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h : sentCoeffs (d + 1) g = Mask.sent d g := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [sentCoeffs, Mask.sent]
    · simp [sentCoeffs, Mask.sent]
  rw [h]
  exact Mask.gateUpdate_eq_eval r g hg

/-- The sum of the gate over `2 ^ m` entries: for each group `g` with `ds[g]` factors, the sum
of the products of the entries of its factor tables `T g j`. -/
def gateSum (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) : K :=
  ∑ g ∈ range ds.length, ∑ i ∈ range (2 ^ m), ∏ j ∈ range (ds.getD g 0), T g j i

/-- The round polynomial on tables of `2 ^ (m + 1)` entries: each factor is the line through
its entries `2 * i` and `2 * i + 1` (`add_coefficients`,
`pallas_gate_sumcheck/mod.rs:304-330`). -/
noncomputable def roundPoly (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) : K[X] :=
  ∑ g ∈ range ds.length, ∑ i ∈ range (2 ^ m), ∏ j ∈ range (ds.getD g 0),
    (C (T g j (2 * i)) + X * C (T g j (2 * i + 1) - T g j (2 * i)))

/-- The round polynomial at `r` is the sum of the gate on the tables bound to `r`. -/
theorem roundPoly_eval (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) (r : K) :
    (roundPoly ds m T).eval r = gateSum ds m fun g j => bindLow r (T g j) := by
  simp [roundPoly, gateSum, bindLow, eval_finsetSum, eval_prod]

/-- The values of the round polynomial at `0` and `1` sum to the sum of the gate. -/
theorem roundPoly_zero_add_one (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) :
    (roundPoly ds m T).eval 0 + (roundPoly ds m T).eval 1 = gateSum ds (m + 1) T := by
  simp only [roundPoly_eval, gateSum, bindLow, zero_mul, add_zero, one_mul, add_sub_cancel,
    ← sum_add_distrib, pow_succ, mul_comm (2 ^ m) 2, sum_range_two_mul]

/-- The round polynomial has degree at most the largest number of factors of a group. -/
theorem roundPoly_natDegree_le (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) {D : ℕ}
    (h : ∀ d ∈ ds, d ≤ D) : (roundPoly ds m T).natDegree ≤ D := by
  refine natDegree_sum_le_of_forall_le _ _ fun g hg =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans ?_
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (add_le_add natDegree_X_le (natDegree_C _).le)
  · rw [card_range, smul_eq_mul, mul_one, List.getD_eq_getElem _ _ (mem_range.1 hg)]
    exact h _ (List.getElem_mem _)

/-- **An honest round of the gate sumcheck keeps the sum.** The update of the sum of the gate on
`2 ^ (m + 1)` entries by the sent coefficients of the round polynomial is the sum on the tables
bound to the challenge `r`. Conditional on `hd`: there is a message, and no group has more
factors than there are messages. -/
theorem gateUpdate_gateSum {d : ℕ} (hd : 0 < d) (ds : List ℕ) (h : ∀ k ∈ ds, k ≤ d) (m : ℕ)
    (T : ℕ → ℕ → ℕ → K) (r : K) :
    Mask.gateUpdate r (gateSum ds (m + 1) T) (sentCoeffs d (roundPoly ds m T)) =
      gateSum ds m fun g j => bindLow r (T g j) := by
  rw [← roundPoly_zero_add_one, gateUpdate_sentCoeffs hd r _ (roundPoly_natDegree_le ds m T h),
    roundPoly_eval]

/-- The value at a point of a table of linear forms in `v` is the linear form of the values of
the coefficient tables. -/
theorem tableAt_linear (point : List K) (n : ℕ) (c : ℕ → ℕ → K) (v : ℕ → K) :
    tableAt point (fun i => ∑ s ∈ range n, c i s * v s) =
      ∑ s ∈ range n, tableAt point (fun i => c i s) * v s := by
  simp only [tableAt, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring

/-- A sum over a range of a function that is zero from `n` on. -/
theorem sum_range_lt {M : Type} [AddCommMonoid M] {n N : ℕ} (h : n ≤ N) (f : ℕ → M) :
    ∑ k ∈ range N, (if k < n then f k else 0) = ∑ k ∈ range n, f k := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range]
  omega

/-- The sum of a list over a range. -/
theorem sum_map_range' {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

end Gate

/-! ## Canonical representatives -/

/-- The elements of `K` as integers below `m`: each element is the image of exactly one residue.
The Pallas base field is of this form with its modulus (`Canonical`,
`pcs/bitz/prime_fingerprints.rs`). -/
structure Canon (K : Type) [CommRing K] (m : ℕ) where
  /-- The representative of an element. -/
  val : K → ℕ
  /-- A representative is below `m`. -/
  val_lt : ∀ x, val x < m
  /-- An element is the image of its representative. -/
  cast_val : ∀ x, ((val x : ℕ) : K) = x
  /-- An integer that represents an element is its representative modulo `m`. -/
  unique : ∀ (a : ℕ) (x : K), (a : K) = x → a % m = val x

namespace Canon

variable {K : Type} [CommRing K] {m : ℕ} (C : Canon K m)

/-- The terms with the representatives of their weights, without the terms whose representative
is zero (`pcs/bitz/mod.rs:347-349`, read at `8fd5d966`). -/
def terms (ts : List (ℕ × K)) : List (ℕ × ℕ) :=
  ts.filterMap fun t => if C.val t.2 = 0 then none else some (t.1, C.val t.2)

/-- The congruence modulo `m` of the equation `fieldSum b ts = target`. -/
def cong (ts : List (ℕ × K)) (target : K) : Cong where
  terms := C.terms ts
  modulus := m
  target := C.val target

/-- The weighted sum of the bits over `C.terms ts` is the sum of the representatives of the
weights of the set bits: dropping the terms whose representative is zero changes nothing. -/
theorem termSum_terms (b : ℕ → Bool) (ts : List (ℕ × K)) :
    termSum b (C.terms ts) = (ts.map fun t => if b t.1 then C.val t.2 else 0).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [terms, termSum, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h0 : C.val t.2 = 0
    · simp only [h0, ↓reduceIte, ite_self, Nat.zero_add]
      exact ih
    · simp only [h0, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih]

/-- The sum of the representatives is the sum in `K`. -/
theorem cast_termSum_terms (b : ℕ → Bool) (ts : List (ℕ × K)) :
    ((termSum b (C.terms ts) : ℕ) : K) = fieldSum b ts := by
  rw [C.termSum_terms]
  induction ts with
  | nil => simp [fieldSum]
  | cons t ts ih =>
    simp only [fieldSum, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    cases b t.1 <;> simp [C.cast_val]

/-- **An equation of `K` in committed bits gives the congruence of the representatives.** -/
theorem cong_holds {b : ℕ → Bool} {ts : List (ℕ × K)} {target : K}
    (h : fieldSum b ts = target) : (C.cong ts target).Holds b :=
  C.unique _ _ ((C.cast_termSum_terms b ts).trans h)

/-- Each weight of the congruence is below the modulus. -/
theorem cong_weight (ts : List (ℕ × K)) (target : K) :
    ∀ t ∈ (C.cong ts target).terms, t.2 < m := by
  intro t ht
  simp only [cong, terms, List.mem_filterMap] at ht
  obtain ⟨t', -, ht'⟩ := ht
  split at ht'
  · cases ht'
  · obtain rfl := Option.some.inj ht'
    exact C.val_lt _

/-- The congruence has at most the terms of the equation. -/
theorem cong_length (ts : List (ℕ × K)) (target : K) :
    (C.cong ts target).terms.length ≤ ts.length :=
  List.length_filterMap_le _ _

end Canon

/-- The signed bits of a word with weight zero sum to zero, whatever the bits are. -/
theorem fieldSum_signedBits_weight_zero {K : Type} [CommRing K] (b : ℕ → Bool) (s : ℕ) {n : ℕ}
    (w : BitVec n) : fieldSum b (signedBits s (0 : K) w) = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  simp only [signedBits, List.mem_map, List.mem_ofFn] at hx
  obtain ⟨t, ⟨j, rfl⟩, rfl⟩ := hx
  simp

/-! ## Limbs against digits -/

section Digits

/-- Digit `d` of `n` in the radix `2 ^ ρ` (`digits`, `fp64_bit_sumcheck.rs:323-335`). -/
def digit (ρ d n : ℕ) : ℕ := n / 2 ^ (ρ * d) % 2 ^ ρ

/-- A digit in the radix `2 ^ ρ` is below `2 ^ ρ`. -/
theorem digit_lt (ρ d n : ℕ) : digit ρ d n < 2 ^ ρ := Nat.mod_lt _ (by positivity)

/-- An integer below `2 ^ (ρ * L)` is its first `L` digits with the powers of the radix. -/
theorem sum_digits (ρ : ℕ) : ∀ (L n : ℕ), n < 2 ^ (ρ * L) →
    ∑ d ∈ range L, 2 ^ (ρ * d) * digit ρ d n = n
  | 0, n, h => by
    simp only [mul_zero, pow_zero, Nat.lt_one_iff] at h
    simp [h]
  | L + 1, n, h => by
    have hdiv : n / 2 ^ ρ < 2 ^ (ρ * L) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rwa [mul_add, mul_one] at h
    have key : ∀ d, 2 ^ (ρ * (d + 1)) * digit ρ (d + 1) n =
        2 ^ ρ * (2 ^ (ρ * d) * digit ρ d (n / 2 ^ ρ)) := fun d => by
      simp only [digit]
      rw [mul_add, mul_one, add_comm (ρ * d) ρ, pow_add, Nat.div_div_eq_div_mul, mul_assoc]
    rw [sum_range_succ']
    simp only [key]
    rw [← mul_sum, sum_digits ρ L _ hdiv]
    simp only [digit, mul_zero, pow_zero, Nat.div_one, one_mul]
    exact Nat.div_add_mod n (2 ^ ρ)

/-- A limb of a witness slot: `width` bits at `address`, with the weight `2 ^ (ρ * pos)` in the
value of slot `slot` (`with_opening`, `fp64_bit_sumcheck.rs:89-129`). -/
structure Limb where
  /-- The slot of the limb. -/
  slot : ℕ
  /-- The address of its first bit. -/
  address : ℕ
  /-- Its number of bits. -/
  width : ℕ
  /-- Its position in the slot. -/
  pos : ℕ

/-- The integer of a limb in the bits `b`. -/
def limbVal (b : ℕ → Bool) (l : Limb) : ℕ := termSum b (limbTerms l.width l.address 1)

/-- The terms of a limb against the digit `d` sum to the value of the limb times `d`: the digit
is a common factor of the weights. -/
theorem termSum_limbTerms (b : ℕ → Bool) (k a d : ℕ) :
    termSum b (limbTerms k a d) = termSum b (limbTerms k a 1) * d := by
  unfold limbTerms termSum
  induction List.range k with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, ih]
    by_cases h : b (a + j) <;> simp [h]

/-- The terms of column `k`: each limb against each of the `L` digits of the weight of its slot,
where the position of the limb plus that of the digit is `k` (`column_sums`,
`fp64_bit_sumcheck.rs:138-148`). -/
def colTerms (ρ L : ℕ) (limbs : List Limb) (W : ℕ → ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  limbs.flatMap fun l => (List.range L).flatMap fun d =>
    if l.pos + d = k then limbTerms l.width l.address (digit ρ d (W l.slot)) else []

/-- The columns of one limb against the digits of `n`, with the powers of the radix. -/
theorem sum_digitTerms (b : ℕ → Bool) (ρ C pos w a n : ℕ) : ∀ L, pos + L ≤ C →
    ∑ k ∈ range C, 2 ^ (ρ * k) * termSum b ((List.range L).flatMap fun d =>
        if pos + d = k then limbTerms w a (digit ρ d n) else []) =
      2 ^ (ρ * pos) * termSum b (limbTerms w a 1) * ∑ d ∈ range L, 2 ^ (ρ * d) * digit ρ d n
  | 0, _ => by simp [termSum]
  | L + 1, h => by
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, termSum_append, mul_add, sum_add_distrib, sum_range_succ]
    rw [sum_digitTerms b ρ C pos w a n L (by omega)]
    congr 1
    rw [sum_eq_single (pos + L)]
    · simp only [↓reduceIte]
      rw [termSum_limbTerms]
      ring
    · intro k _ hk
      simp [Ne.symm hk, termSum]
    · intro hmem
      exact absurd (mem_range.2 (by omega)) hmem

/-- **The column sums are the limbs times the weights.** The sums of the columns with the powers
of the radix are, over the integers, the sum over the limbs of the limb value at its position
times the weight of its slot. Conditional on `h`: a limb and its `L` digits stay in the `C`
columns. On `hW`: a weight has `L` digits. -/
theorem sum_colTerms (b : ℕ → Bool) (ρ L C : ℕ) (W : ℕ → ℕ) : ∀ limbs : List Limb,
    (∀ l ∈ limbs, l.pos + L ≤ C) → (∀ l ∈ limbs, W l.slot < 2 ^ (ρ * L)) →
    ∑ k ∈ range C, 2 ^ (ρ * k) * termSum b (colTerms ρ L limbs W k) =
      (limbs.map fun l => 2 ^ (ρ * l.pos) * limbVal b l * W l.slot).sum
  | [], _, _ => by simp [colTerms, termSum]
  | l :: ls, h, hW => by
    have ih := sum_colTerms b ρ L C W ls (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => hW x (List.mem_cons_of_mem _ hx))
    simp only [colTerms, List.flatMap_cons, termSum_append, mul_add, sum_add_distrib,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, sum_digitTerms b ρ C l.pos l.width l.address (W l.slot) L
      (h l (List.mem_cons_self ..)), sum_digits ρ L _ (hW l (List.mem_cons_self ..))]
    rfl

/-- The terms of a column read bits of the limbs only. -/
theorem colTerms_address {ρ L : ℕ} {limbs : List Limb} {W : ℕ → ℕ} {k N : ℕ}
    (h : ∀ l ∈ limbs, l.address + l.width ≤ N) : ∀ t ∈ colTerms ρ L limbs W k, t.1 < N := by
  intro t ht
  simp only [colTerms, List.mem_flatMap, List.mem_range] at ht
  obtain ⟨l, hl, d, -, ht⟩ := ht
  split at ht
  · simp only [limbTerms, List.mem_map, List.mem_range] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    have := h l hl
    change l.address + j < N
    omega
  · simp at ht

/-- The integer of slot `s`: its limbs at their positions. -/
def slotVal (ρ : ℕ) (b : ℕ → Bool) (limbs : List Limb) (s : ℕ) : ℕ :=
  ((limbs.filter fun l => l.slot = s).map fun l => 2 ^ (ρ * l.pos) * limbVal b l).sum

/-- A linear form in the slot values is the sum over the limbs, when the limbs name the first
`n` slots. -/
theorem sum_slotVal {K : Type} [CommRing K] (ρ : ℕ) (b : ℕ → Bool) (n : ℕ) (W : ℕ → K) :
    ∀ limbs : List Limb, (∀ l ∈ limbs, l.slot < n) →
    ∑ s ∈ range n, W s * (slotVal ρ b limbs s : K) =
      (limbs.map fun l => W l.slot * ((2 ^ (ρ * l.pos) * limbVal b l : ℕ) : K)).sum
  | [], _ => by simp [slotVal]
  | l :: ls, h => by
    have ih := sum_slotVal ρ b n W ls fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hl := h l (List.mem_cons_self ..)
    have key : ∀ s, (slotVal ρ b (l :: ls) s : K) =
        (if l.slot = s then ((2 ^ (ρ * l.pos) * limbVal b l : ℕ) : K) else 0) +
          (slotVal ρ b ls s : K) := fun s => by
      by_cases hs : l.slot = s <;> simp [slotVal, hs]
    simp only [key, mul_add, sum_add_distrib, ih, List.map_cons, List.sum_cons, mul_ite,
      mul_zero, sum_ite_eq, mem_range, hl, ↓reduceIte]

end Digits

end PQZcash.Hinoki.ZK.Checks

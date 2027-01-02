module

public import PQZcash.Hinoki.ZK.FingerprintRows
public import PQZcash.Hinoki.ZK.OpeningSum

@[expose] public section

/-!
# The clear 64-bit sumcheck on tables, and its equation in committed bits

Rows 11 to 13 of `notes/schedule.md` prove a claim `∑ a, A a * B a = c` over the quadratic
extension of the 64-bit field: `A` holds the public weight of each witness bit and `B` the bits.
Row 17 then checks one equation of that field as two integer congruences. This file has the
algebra of both, over any commutative ring, without a prover and without a schedule. The source
is `zakura-core/common` at `aebabca8`.

## Objects

* `bindLow x A` binds the lowest index bit of the table `A` to `x`: entry `i` becomes
  `A (2 i) + x (A (2 i + 1) - A (2 i))` (`fold`, `proof/reductions/sumcheck.rs:152-160`).
  `bindAll point A` binds the bits from the lowest up.
* `dotRound m A B` are the two coefficients that a round sends for tables with `2 ^ (m + 1)`
  entries: the constant and the quadratic one (`dot_round`, `sumcheck.rs:164-176`).
* `evalRound c m x` is the next claim from the claim `c`, the coefficients `m` and the challenge
  `x` (`eval_round`, `sumcheck.rs:133-135`).
* `eqW point i` is the weight of entry `i` at `point`, with `1 - x` for a zero bit
  (`eq_table`, `sumcheck.rs:25-37`), and `tableAt point A` the value of the table at the point.
* `terminalWeights point` are the weights of the pads of the rounds in the final claim, and the
  product of the challenges (`terminal`, `proof/reductions/fp64_bit_sumcheck.rs:274-281`).
  `defect δ rs` is the public claim minus the clear claim after the rounds `rs`, from the
  difference `δ` before them.
* `fieldSum b ts` is the sum of the weights of the terms `(address, weight)` whose bit is set, in
  the ring. `signedBits s w m` are the terms of the bits at `s + j` with the weight `w * 2 ^ j`,
  negated where bit `j` of `m` is set (`Fp64Equation::append`, `pcs/bitz/mod.rs:414-428`).
* `Quadratic K q` gives the two coordinates of an element as integers below `q`, and
  `Quadratic.cong X k ts target` is the congruence of coordinate `k` of the equation
  `fieldSum b ts = target` (`pcs/bitz/mod.rs:538-553`).
* `addrWeight terms a` is the total weight of the address `a` in a list of integer terms.

## Results

* `evalRound_cubeSum`: an honest round keeps the sum: `evalRound` of the sum of `2 ^ (m + 1)`
  products and `dotRound` is the sum of the `2 ^ m` products of the bound tables.
* `bindAll_zero`, `tableAt_append`: after all coordinates, entry zero is the value at the point,
  and the value at a point of two parts is a sum over rows and columns.
* `evalRound_add`, `defect_eq`: the claim update is affine, so the public claim minus the clear
  claim after the rounds is the initial difference times all challenges plus the pads with the
  weights `terminalWeights`.
* `fieldSum_signedBits_masked`, `fieldSum_signedBits_zero`: the signed bits of a masked integer
  sum to `w * (clear - masked)`, and the plain bits of a word to `w` times the word.
* `Quadratic.cong_holds`: an equation of the ring in committed bits gives the congruence of each
  coordinate.
* `sum_addrWeight`: a table of total weights by address sums as its terms.

## What is not here

That the packed kernels of `proof/reductions/bit_sumcheck.rs` compute `dotRound` of the bound
tables is the reading of that file. No theorem compares the model with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset

/-! ## Tables, rounds and the value at a point -/

section Tables

variable {K : Type} [CommRing K]

/-- Bind the lowest index bit of the table `A` to `x` (`fold`, `sumcheck.rs:152-160`). -/
def bindLow (x : K) (A : ℕ → K) : ℕ → K :=
  fun i => A (2 * i) + x * (A (2 * i + 1) - A (2 * i))

/-- Bind the index bits from the lowest up to the coordinates of `point`. -/
def bindAll (point : List K) (A : ℕ → K) : ℕ → K :=
  point.foldl (fun A x => bindLow x A) A

/-- The two coefficients of a round on tables with `2 ^ (m + 1)` entries: the value at zero and
the quadratic coefficient of the round polynomial (`dot_round`, `sumcheck.rs:164-176`). -/
def dotRound (m : ℕ) (A B : ℕ → K) : Fin 2 → K :=
  ![∑ i ∈ range (2 ^ m), A (2 * i) * B (2 * i),
    ∑ i ∈ range (2 ^ m), (A (2 * i + 1) - A (2 * i)) * (B (2 * i + 1) - B (2 * i))]

/-- The next claim, from the claim `c`, the two coefficients `m` and the challenge `x`
(`eval_round`, `sumcheck.rs:133-135`). -/
def evalRound (c : K) (m : Fin 2 → K) (x : K) : K :=
  m 0 + x * (c - m 0 - m 0 + m 1 * (x - 1))

/-- The weight of entry `i` at `point`. The first coordinate belongs to the lowest bit of `i`. An
index with a bit beyond the coordinates has weight zero (`eq_table`, `sumcheck.rs:25-37`). -/
def eqW : List K → ℕ → K
  | [], i => if i = 0 then 1 else 0
  | x :: xs, i => (if i % 2 = 0 then 1 - x else x) * eqW xs (i / 2)

/-- The value at `point` of the table `A`: its first `2 ^ point.length` entries with the weights
`eqW`. -/
def tableAt (point : List K) (A : ℕ → K) : K :=
  ∑ i ∈ range (2 ^ point.length), eqW point i * A i

/-- One more coordinate binds once more. -/
theorem bindAll_concat (point : List K) (x : K) (A : ℕ → K) :
    bindAll (point ++ [x]) A = bindLow x (bindAll point A) := by
  simp [bindAll]

/-- **An honest round keeps the sum.** `evalRound` at the challenge `x`, of the sum of
`2 ^ (m + 1)` products and the two round coefficients, is the sum of the `2 ^ m` products of the
bound tables. -/
theorem evalRound_cubeSum (m : ℕ) (x : K) (A B : ℕ → K) :
    evalRound (cubeSum (m + 1) A B) (dotRound m A B) x =
      cubeSum m (bindLow x A) (bindLow x B) := by
  simp only [cubeSum, dotRound, evalRound, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ,
    mul_comm (2 ^ m) 2, sum_range_two_mul, bindLow, mul_sum, sum_mul, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **Entry zero after all coordinates** is the value of the table at the point. -/
theorem bindAll_zero (point : List K) (A : ℕ → K) : bindAll point A 0 = tableAt point A := by
  induction point generalizing A with
  | nil => simp [bindAll, tableAt, eqW]
  | cons x xs ih =>
    have h := ih (bindLow x A)
    simp only [bindAll, List.foldl_cons, tableAt] at h ⊢
    rw [h, List.length_cons, pow_succ, mul_comm, sum_range_two_mul]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp only [eqW, bindLow, Nat.mul_mod_right, ↓reduceIte, h1, h2, Nat.one_ne_zero,
      Nat.mul_div_cancel_left i Nat.two_pos]
    ring

/-- The weight at a point of two parts: the low index bits take the coordinates `lo` and the high
bits the coordinates `hi`. -/
theorem eqW_append (lo hi : List K) (i : ℕ) :
    eqW (lo ++ hi) i = eqW lo (i % 2 ^ lo.length) * eqW hi (i / 2 ^ lo.length) := by
  induction lo generalizing i with
  | nil => simp [eqW, Nat.mod_one]
  | cons x lo ih =>
    rw [List.cons_append, eqW, ih, eqW, List.length_cons, pow_succ, mul_comm (2 ^ lo.length) 2,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl),
      mul_assoc]

/-- **The value at a point of two parts is a sum over rows and columns.** With the index
`c * 2 ^ lo.length + r`, the low coordinates weigh the row `r` and the high ones the column
`c`. -/
theorem tableAt_append (lo hi : List K) (A : ℕ → K) :
    tableAt (lo ++ hi) A = ∑ c ∈ range (2 ^ hi.length), eqW hi c *
      ∑ r ∈ range (2 ^ lo.length), eqW lo r * A (c * 2 ^ lo.length + r) := by
  rw [tableAt, List.length_append, pow_add, mul_comm, sum_range_mul_add]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r < 2 ^ lo.length := mem_range.mp hr
  rw [eqW_append, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr',
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr', Nat.zero_add]
  ring

/-- **The claim update is affine.** With the claim `c + δ` and the coefficients `m + u`, the
update exceeds the clear one by `x * δ` plus the pads with the weights `1 - 2 x` and
`x (x - 1)`. -/
theorem evalRound_add (c δ : K) (m u : Fin 2 → K) (x : K) :
    evalRound (c + δ) (m + u) x =
      evalRound c m x + (x * δ + (1 - (x + x)) * u 0 + x * (x - 1) * u 1) := by
  simp only [evalRound, Pi.add_apply]
  ring

/-! ## The pads of the rounds in the final claim -/

/-- The weights of the pads of the rounds in the final claim, a pair for each round in the order
of the rounds, and the product of all challenges (`terminal`,
`fp64_bit_sumcheck.rs:274-281`). The Rust computes them from the last round to the first with a
running product. -/
def terminalWeights : List K → List (K × K) × K
  | [] => ([], 1)
  | x :: xs =>
    (((terminalWeights xs).2 * (1 - (x + x)), (terminalWeights xs).2 * x * (x - 1)) ::
      (terminalWeights xs).1, (terminalWeights xs).2 * x)

/-- One round of the difference between the public and the clear claim: the difference `δ`
before the round, the challenge `r.1` and the pads `r.2`. -/
def defectStep (δ : K) (r : K × (Fin 2 → K)) : K :=
  r.1 * δ + (1 - (r.1 + r.1)) * r.2 0 + r.1 * (r.1 - 1) * r.2 1

/-- The difference between the public and the clear claim after the rounds `rs`, from the
difference `δ` before them. -/
def defect (δ : K) (rs : List (K × (Fin 2 → K))) : K :=
  rs.foldl defectStep δ

/-- One more round after some rounds. -/
theorem defect_concat (δ : K) (rs : List (K × (Fin 2 → K))) (r : K × (Fin 2 → K)) :
    defect δ (rs ++ [r]) = defectStep (defect δ rs) r := by
  simp [defect]

/-- The pads of the rounds `us` with the weights `ws`. -/
def padSum (ws : List (K × K)) (us : List (Fin 2 → K)) : K :=
  (List.zipWith (fun w u => w.1 * u 0 + w.2 * u 1) ws us).sum

/-- There is one pair of weights for each round. -/
theorem terminalWeights_length (point : List K) :
    (terminalWeights point).1.length = point.length := by
  induction point with
  | nil => rfl
  | cons x xs ih => simp [terminalWeights, ih]

/-- **The difference after the rounds**: the difference before them times all challenges, plus
the pads with the weights `terminalWeights`. -/
theorem defect_eq (δ : K) (rs : List (K × (Fin 2 → K))) :
    defect δ rs = (terminalWeights (rs.map Prod.fst)).2 * δ +
      padSum (terminalWeights (rs.map Prod.fst)).1 (rs.map Prod.snd) := by
  induction rs generalizing δ with
  | nil => simp [defect, terminalWeights, padSum]
  | cons r rs ih =>
    have h := ih (defectStep δ r)
    simp only [defect, List.foldl_cons, padSum, List.map_cons, terminalWeights,
      List.zipWith_cons_cons, List.sum_cons] at h ⊢
    rw [h, defectStep]
    ring

end Tables

/-! ## Sums of committed bits in a ring -/

section Field

variable {K : Type} [CommRing K]

/-- The sum of the weights of the terms `(address, weight)` whose bit is set. -/
def fieldSum (b : ℕ → Bool) (ts : List (ℕ × K)) : K :=
  (ts.map fun t => if b t.1 then t.2 else 0).sum

/-- The sum over two lists of terms. -/
theorem fieldSum_append (b : ℕ → Bool) (s t : List (ℕ × K)) :
    fieldSum b (s ++ t) = fieldSum b s + fieldSum b t := by
  simp [fieldSum]

/-- The sum over the lists of a family. -/
theorem fieldSum_flatMap {ι : Type} (b : ℕ → Bool) (L : List ι) (f : ι → List (ℕ × K)) :
    fieldSum b (L.flatMap f) = (L.map fun i => fieldSum b (f i)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.flatMap_cons, fieldSum_append, ih, List.map_cons, List.sum_cons]

/-- The sum over the lists of a finite family. -/
theorem fieldSum_finRange (b : ℕ → Bool) {n : ℕ} (f : Fin n → List (ℕ × K)) :
    fieldSum b ((List.finRange n).flatMap f) = ∑ i, fieldSum b (f i) := by
  rw [fieldSum_flatMap, Fin.sum_univ_def]

/-- The terms of the bits at `s + j` with the weight `w * 2 ^ j`, negated where bit `j` of the
public word `m` is set (`Fp64Equation::append`, `pcs/bitz/mod.rs:414-428`). -/
def signedBits (s : ℕ) (w : K) {n : ℕ} (m : BitVec n) : List (ℕ × K) :=
  List.ofFn fun j : Fin n => (s + j, w * Xor.coeff K m j)

/-- There is one term for each bit of the word. -/
theorem length_signedBits (s : ℕ) (w : K) {n : ℕ} (m : BitVec n) :
    (signedBits s w m).length = n := by
  simp [signedBits]

/-- The addresses of the signed bits are `s + j`. -/
theorem signedBits_address (s : ℕ) (w : K) {n : ℕ} (m : BitVec n) {N : ℕ} (h : s + n ≤ N) :
    ∀ t ∈ signedBits s w m, t.1 < N := by
  intro t ht
  simp only [signedBits, List.mem_ofFn] at ht
  obtain ⟨j, rfl⟩ := ht
  have := j.isLt
  change s + j < N
  omega

/-- The signed bits, when the bits at `s + j` are those of `pad`. -/
theorem fieldSum_signedBits (b : ℕ → Bool) (s : ℕ) (w : K) {n : ℕ} (m pad : BitVec n)
    (hb : ∀ j : Fin n, b (s + j) = pad.getLsbD j) :
    fieldSum b (signedBits s w m) = w * ∑ j : Fin n, Xor.coeff K m j * Xor.bit K pad j := by
  rw [fieldSum, signedBits, List.map_ofFn, List.sum_ofFn, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp, hb j, Xor.bit]
  cases pad.getLsbD j <;> simp

/-- **The signed bits of a masked integer undo the mask.** For the clear value `v` that fits `n`
bits, its masked word `v XOR pad`, and the pad bits at `s + j`: the terms sum to
`w * (v - masked)`. This is `Xor.cast_clear_eq`. -/
theorem fieldSum_signedBits_masked (b : ℕ → Bool) (s : ℕ) (w : K) {n : ℕ} {v : ℕ}
    (hv : v < 2 ^ n) (pad : BitVec n) (hb : ∀ j : Fin n, b (s + j) = pad.getLsbD j) :
    fieldSum b (signedBits s w (BitVec.ofNat n v ^^^ pad)) =
      w * ((v : K) - ((BitVec.ofNat n v ^^^ pad).toNat : K)) := by
  rw [fieldSum_signedBits b s w _ pad hb, Xor.cast_clear_eq K hv pad]
  ring

/-- **The plain bits of a word** sum to `w` times the word: the case of the public word zero. -/
theorem fieldSum_signedBits_zero (b : ℕ → Bool) (s : ℕ) (w : K) {n : ℕ} (pad : BitVec n)
    (hb : ∀ j : Fin n, b (s + j) = pad.getLsbD j) :
    fieldSum b (signedBits s w (0 : BitVec n)) = w * (pad.toNat : K) := by
  rw [fieldSum_signedBits b s w _ pad hb, Xor.cast_toNat_eq_sum K pad]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp [Xor.coeff, Xor.bit]

/-! ## Two coordinates over the integers -/

/-- The two coordinates of the elements of `K` as integers below `q`, for an element `u`: each
element is `a + u * b` for exactly one pair of residues. The quadratic extension of the 64-bit
field is of this form with its generator (`fp64_field.rs:91-97`). -/
structure Quadratic (K : Type) [CommRing K] (q : ℕ) where
  /-- The second element of the basis. -/
  u : K
  /-- The two coordinates of an element. -/
  coord : K → Fin 2 → ℕ
  /-- A coordinate is below `q`. -/
  coord_lt : ∀ x k, coord x k < q
  /-- An element is its coordinates on the basis `1, u`. -/
  eq_coord : ∀ x, x = (coord x 0 : K) + u * (coord x 1 : K)
  /-- Integers that represent an element are its coordinates modulo `q`. -/
  unique : ∀ (a b : ℕ) (x : K), (a : K) + u * (b : K) = x →
    a % q = coord x 0 ∧ b % q = coord x 1

namespace Quadratic

variable {q : ℕ} (X : Quadratic K q)

/-- The terms of coordinate `k`: each term with the coordinate of its weight, without the terms
whose coordinate is zero (`pcs/bitz/mod.rs:421-425`). -/
def terms (k : Fin 2) (ts : List (ℕ × K)) : List (ℕ × ℕ) :=
  ts.filterMap fun t => if X.coord t.2 k = 0 then none else some (t.1, X.coord t.2 k)

/-- The congruence of coordinate `k` of the equation `fieldSum b ts = target`: the terms of the
coordinate, the modulus `q` and the coordinate of the target (`pcs/bitz/mod.rs:538-553`). -/
def cong (k : Fin 2) (ts : List (ℕ × K)) (target : K) : Cong where
  terms := X.terms k ts
  modulus := q
  target := X.coord target k

/-- The terms of a coordinate sum as the coordinates of all terms. -/
theorem termSum_terms (k : Fin 2) (b : ℕ → Bool) (ts : List (ℕ × K)) :
    termSum b (X.terms k ts) = (ts.map fun t => if b t.1 then X.coord t.2 k else 0).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [terms, termSum, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h0 : X.coord t.2 k = 0
    · simp only [h0, ↓reduceIte, ite_self, Nat.zero_add]
      exact ih
    · simp only [h0, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih]

/-- A sum of terms of the ring is the two sums of their coordinates on the basis `1, u`. -/
theorem fieldSum_eq (b : ℕ → Bool) (ts : List (ℕ × K)) :
    fieldSum b ts = ((termSum b (X.terms 0 ts) : ℕ) : K) +
      X.u * ((termSum b (X.terms 1 ts) : ℕ) : K) := by
  rw [X.termSum_terms, X.termSum_terms]
  induction ts with
  | nil => simp [fieldSum]
  | cons t ts ih =>
    simp only [fieldSum, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    cases b t.1
    · simp
    · simp only [↓reduceIte]
      conv_lhs => rw [X.eq_coord t.2]
      ring

/-- **An equation of the ring in committed bits gives the congruence of each coordinate.** -/
theorem cong_holds {b : ℕ → Bool} {ts : List (ℕ × K)} {target : K}
    (h : fieldSum b ts = target) (k : Fin 2) : (X.cong k ts target).Holds b := by
  have hu := X.unique _ _ _ ((X.fieldSum_eq b ts).symm.trans h)
  match k with
  | 0 => exact hu.1
  | 1 => exact hu.2

/-- Each weight of the congruence of a coordinate is below the modulus. -/
theorem cong_weight (k : Fin 2) (ts : List (ℕ × K)) (target : K) :
    ∀ t ∈ (X.cong k ts target).terms, t.2 < q := by
  intro t ht
  simp only [cong, terms, List.mem_filterMap] at ht
  obtain ⟨t', -, ht'⟩ := ht
  split at ht'
  · cases ht'
  · obtain rfl := Option.some.inj ht'
    exact X.coord_lt _ _

/-- The congruence of a coordinate has at most the terms of the equation. -/
theorem cong_length (k : Fin 2) (ts : List (ℕ × K)) (target : K) :
    (X.cong k ts target).terms.length ≤ ts.length :=
  List.length_filterMap_le _ _

/-- The addresses of the congruence of a coordinate are those of the equation. -/
theorem cong_address (k : Fin 2) {ts : List (ℕ × K)} (target : K) {N : ℕ}
    (h : ∀ t ∈ ts, t.1 < N) : ∀ t ∈ (X.cong k ts target).terms, t.1 < N := by
  intro t ht
  simp only [cong, terms, List.mem_filterMap] at ht
  obtain ⟨t', ht', hs⟩ := ht
  split at hs
  · cases hs
  · obtain rfl := Option.some.inj hs
    exact h t' ht'

end Quadratic

/-! ## The weight of an address -/

/-- The total weight of the address `a` in a list of terms. -/
def addrWeight (terms : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  termSum (fun a' => decide (a' = a)) terms

/-- **A table of total weights by address sums as its terms**, when each address is below `N`. -/
theorem sum_addrWeight (terms : List (ℕ × ℕ)) {N : ℕ} (h : ∀ t ∈ terms, t.1 < N) (f : ℕ → K) :
    ∑ a ∈ range N, (addrWeight terms a : K) * f a = (terms.map fun t => (t.2 : K) * f t.1).sum := by
  induction terms with
  | nil => simp [addrWeight, termSum]
  | cons t ts ih =>
    have ht := h t (List.mem_cons_self ..)
    have ih' := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    simp only [addrWeight, termSum, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
      sum_add_distrib] at ih' ⊢
    rw [ih']
    congr 1
    have hite : ∀ a, (((if decide (t.1 = a) = true then t.2 else 0 : ℕ) : K)) * f a =
        if t.1 = a then (t.2 : K) * f a else 0 := fun a => by
      by_cases ha : t.1 = a <;> simp [ha]
    simp only [hite]
    rw [sum_ite_eq]
    simp [ht]

/-- The total weights by address against the indicator of the bits sum to the weighted sum of
the bits. -/
theorem sum_addrWeight_bits (terms : List (ℕ × ℕ)) {N : ℕ} (h : ∀ t ∈ terms, t.1 < N)
    (b : ℕ → Bool) :
    ∑ a ∈ range N, (addrWeight terms a : K) * (if b a then 1 else 0) =
      ((termSum b terms : ℕ) : K) := by
  rw [sum_addrWeight terms h, cast_termSum]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  split <;> simp

end Field

end PQZcash.Hinoki.ZK.Checks

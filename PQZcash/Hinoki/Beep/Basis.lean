import PQZcash.Hinoki.Bitz.Claim

/-!
# The BEEP opening: the basis of its code

BEEP commits to a message of field elements as a codeword. The message is cut into rows of
lanes, each lane is the coefficients of a polynomial in a basis of subspace polynomials, and a
position of the codeword holds the value of every lane's polynomial at one point. So the value of
a lane at a point is a weighted sum of its coefficients, and the verifier of the opening computes
those weights. This file has them, with the other sums that the verifier takes over lists of
elements of the field with `2 ^ 128` elements.

The specification, `writeups/PIOP.md` of halo2, says of the code only that the prover
"Reed–Solomon encodes the interleaved message". So the basis follows the Rust alone, under
`halo2_proofs/src/plonk/hinoki/`:

| Here | The Rust |
| --- | --- |
| `Beep.fieldOfNat`, `Beep.fieldBytes` | `F128::from_bits`, `F128::to_bytes` in `binary_field.rs` |
| `Beep.dot`, `Beep.interpolate` | `dot`, `interpolate` in `binary_field.rs` |
| `Beep.bindLow` | `bind_low` in `pcs/beep/mod.rs` |
| `Beep.NovelBasis.new` | `NovelBasis::new` in `pcs/commitment.rs` |
| `Beep.NovelBasis.scaledWeights`, `Beep.NovelBasis.weights` | `scaled_at`, `at` |
| `Beep.interleavedWeights` | `interleaved_evaluation_weights` in `pcs/beep/mod.rs` |
| `Beep.omittedLane`, `Beep.reconstruct` | `Transcript::final_rows` in `pcs/beep/mod.rs` |

The weights of the points of a Boolean cube are `Bitz.eqTable`, which is the Rust's
`equality_table`.

## The basis

The Rust says what the basis is, at `NovelBasis`: "The normalized subspace polynomial `S_i` is
zero on the span of `1, X, ..., X^(i-1)`, and `S_i(X^i)` is one. The basis polynomial with index
`j` is the product of `S_i` over the set bits `i` of `j`." The weights at a point are the values
there of the basis polynomials, in the order of their indices.

## The product

The opening for the Recovery key takes about 770,000 products of the field. As in
`PQZcash/Hinoki/Bitz/Claim.lean`, the computations take the product as a function, `mul`: the
verifier computes with `F128.mulFast`, which is the product of the field, and the statements are
about the field's own.

## What is proved

With the product of the field:

* the scaled weights are the weights, each times the scale (`NovelBasis.scaledWeights_eq_map`),
  and the weights of `log` coordinates are `2 ^ log` (`NovelBasis.length_weights`);
* the weights of the points of a Boolean cube sum to 1 (`sum_eqTable`), so one of them is not
  zero, and a row of the final level has a lane to leave out (`omittedLane_eqTable_isSome`);
* a row that is reconstructed folds to the value that it was reconstructed for
  (`dot_reconstruct`).

That the weights are the values of the basis polynomials is not proved, and neither is anything
about the code. `§ Small cases` has the kernel check the two sentences of the Rust on a basis of
five coordinates: the value of `S_i` at an element of the span of `1, …, X ^ i` is the element's
bit `i`, and every weight is the product of the weights of its index's bits. It also checks that
no normalizer of a basis of 18 coordinates is zero, which is the largest that key generation
takes, so every inverse that the basis of a key takes is of an element that is not zero.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly CompPoly.Bytes
open PQZcash.Fields BF128Ghash

/-- The element of the field whose bits are those of an integer: bit `i` is the coefficient of
`X ^ i` (`F128::from_bits`). -/
def fieldOfNat (n : ℕ) : F128 := ofBitVec (BitVec.ofNat 128 n)

/-- The 16 bytes of an element of the field, least significant first (`F128::to_bytes`). -/
def fieldBytes (x : F128) : List UInt8 := toListLE 16 x.toBitVec.toNat

/-- The 16 bytes of an element spell the element. -/
theorem fieldOfBytes_fieldBytes (x : F128) : Bitz.fieldOfBytes (fieldBytes x) = x := by
  have hlt : x.toBitVec.toNat < 256 ^ 16 := by
    have h := x.toBitVec.isLt
    have h256 : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
    rw [h256]
    exact h
  rw [Bitz.fieldOfBytes, fieldBytes, ofListLE_toListLE_of_lt hlt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, ofBitVec_toBitVec]

section Product

variable (mul : F128 → F128 → F128)

/-- The product that the computations of this section take. -/
local infixl:70 " ⊗ " => mul

/-- The sum of the products of two lists, entry by entry (`dot`). The longer list counts as far
as the shorter one goes. -/
def dot (left right : List F128) : F128 := (List.zipWith mul left right).sum

/-- The value at `x` of the line through `lo` at 0 and `hi` at 1 (`interpolate`). -/
def interpolate (lo hi x : F128) : F128 := lo + x ⊗ (hi + lo)

/-- **Fold a list at a challenge** (`bind_low`): each pair of entries becomes the value at `x`
of the line through them. An entry without a partner is dropped. -/
def bindLow (x : F128) : List F128 → List F128
  | lo :: hi :: rest => interpolate mul lo hi x :: bindLow x rest
  | _ => []

/-! ## The basis of subspace polynomials -/

/-- The basis of the code (`NovelBasis`), for a number of coordinates: for each coordinate `i`,
the value at `X ^ i` of the polynomial that vanishes on the span of `1, …, X ^ (i - 1)`, and its
inverse. -/
structure NovelBasis where
  /-- The values of the subspace polynomials, each at the first element outside its subspace. -/
  normalizers : List F128
  /-- The inverses of the normalizers. -/
  inverses : List F128

/-- **The basis of `log` coordinates** (`NovelBasis::new`). The polynomial of the coordinate
`i + 1` is the one of the coordinate `i` times itself plus its normalizer, so the normalizer of a
coordinate is `X ^ i` taken through the polynomials before it. The inverse is a power
(`Bitz.inverse`), which is zero for zero, where the Rust stops. `§ Small cases` checks that no
normalizer is zero in the bases that key generation takes. That none is zero in a larger basis
is not proved. -/
def NovelBasis.new (log : ℕ) : NovelBasis :=
  let normalizers := (List.range log).foldl
    (fun found i =>
      found ++ [found.foldl (fun value normalizer => value ⊗ (value + normalizer))
        (fieldOfNat (2 ^ i))]) []
  { normalizers := normalizers, inverses := normalizers.map (Bitz.inverse mul) }

/-- The weights of a point, from the weights of the coordinates so far and the point taken
through their polynomials: each further coordinate doubles the weights, the new half being the
old one times the normalized value of the coordinate's polynomial. -/
def spread : List F128 → List F128 → F128 → List F128 → List F128
  | normalizer :: normalizers, inverse :: inverses, value, weights =>
    spread normalizers inverses (value ⊗ (value + normalizer))
      (weights ++ weights.map (· ⊗ (value ⊗ inverse)))
  | _, _, _, weights => weights

/-- **The weights of a point, each times `scale`** (`scaled_at`), over the first `log`
coordinates of the basis: entry `j` is `scale` times the value at the point of the basis
polynomial with index `j`. -/
def NovelBasis.scaledWeights (b : NovelBasis) (log : ℕ) (point scale : F128) : List F128 :=
  spread mul (b.normalizers.take log) (b.inverses.take log) point [scale]

/-- **The weights of a point** (`at`): entry `j` is the value at the point of the basis polynomial
with index `j`. The value at the point of a lane's polynomial is the sum of the lane's
coefficients with these weights. -/
def NovelBasis.weights (b : NovelBasis) (log : ℕ) (point : F128) : List F128 :=
  b.scaledWeights mul log point 1

/-- The powers of `z` from `power` on, `count` of them. -/
def powersFrom (z : F128) : ℕ → F128 → List F128
  | 0, _ => []
  | count + 1, power => power :: powersFrom z count (power ⊗ z)

/-- **The weights of one evaluation of a whole message** (`interleaved_evaluation_weights`), for
a message of `2 ^ log` words in rows of `2 ^ lanesLog` lanes. With `P_l` the polynomial of the
lane `l`, the evaluation is the sum over the lanes of `z ^ l * P_l(z ^ (2 ^ lanesLog))`. So the
word in the row `j` and the lane `l` has the weight of `j` at `z ^ (2 ^ lanesLog)`, times
`z ^ l`. -/
def interleavedWeights (b : NovelBasis) (log lanesLog : ℕ) (z : F128) : List F128 :=
  let lanePoint := (fun value => value ⊗ value)^[lanesLog] z
  let lanes := powersFrom mul z (2 ^ lanesLog) 1
  (b.weights mul (log - lanesLog) lanePoint).flatMap fun weight => lanes.map (weight ⊗ ·)

/-! ## The rows of the final level

At its final level the opening has the final message, which fixes what each queried row folds
to. So the prover leaves one lane out of each row, and the verifier reconstructs it. -/

/-- The lane that a row of the final level leaves out (`final_rows`): the first one whose fold
weight is not zero. -/
def omittedLane (foldBasis : List F128) : Option ℕ := foldBasis.findIdx? (· != 0)

/-- **A row of the final level, with the lane that was left out** (`final_rows`). `others` are
the lanes that the prover sent, in order, and the lane `omitted` is the one that makes the row
fold to `expected` under the fold weights: the difference of `expected` and what the other lanes
fold to, over the fold weight of the lane. -/
def reconstruct (foldBasis : List F128) (omitted : ℕ) (expected : F128) (others : List F128) :
    List F128 :=
  let sent := dot mul (others.take omitted ++ 0 :: others.drop omitted) foldBasis
  others.take omitted
    ++ ((expected + sent) ⊗ Bitz.inverse mul (foldBasis.getD omitted 0)) :: others.drop omitted

end Product

/-! ## What the sums are, with the product of the field -/

/-- The sum of products of two lists that start with an entry each. -/
theorem dot_cons (a b : F128) (left right : List F128) :
    dot (· * ·) (a :: left) (b :: right) = a * b + dot (· * ·) left right := by
  simp [dot]

/-- The sum of products with no entries on the left is zero. -/
theorem dot_nil_left (right : List F128) : dot (· * ·) [] right = 0 := by
  simp [dot]

/-- The sum of products with no entries on the right is zero. -/
theorem dot_nil_right (left : List F128) : dot (· * ·) left [] = 0 := by
  simp [dot]

/-- The sum of products of two lists in two parts each is the sum over the first parts plus the
sum over the second, if the first parts are as long as each other. -/
theorem dot_append {left₁ right₁ : List F128} (h : left₁.length = right₁.length)
    (left₂ right₂ : List F128) :
    dot (· * ·) (left₁ ++ left₂) (right₁ ++ right₂)
      = dot (· * ·) left₁ right₁ + dot (· * ·) left₂ right₂ := by
  simp [dot, List.zipWith_append h]

/-- The sum of products is the same with the two lists exchanged. -/
theorem dot_comm (left right : List F128) : dot (· * ·) left right = dot (· * ·) right left := by
  induction left generalizing right with
  | nil => rw [dot_nil_left, dot_nil_right]
  | cons a left ih =>
    cases right with
    | nil => rw [dot_nil_left, dot_nil_right]
    | cons b right => rw [dot_cons, dot_cons, ih, mul_comm]

/-! ## The weights of a point -/

/-- Doubling the weights commutes with scaling them. -/
theorem spread_map (scale : F128) (normalizers inverses : List F128) (value : F128)
    (weights : List F128) :
    spread (· * ·) normalizers inverses value (weights.map (scale * ·))
      = (spread (· * ·) normalizers inverses value weights).map (scale * ·) := by
  induction normalizers generalizing inverses value weights with
  | nil => simp [spread]
  | cons normalizer normalizers ih =>
    cases inverses with
    | nil => simp [spread]
    | cons inverse inverses =>
      rw [spread, spread, ← ih]
      congr 1
      simp [List.map_append, List.map_map, Function.comp_def, mul_assoc]

/-- **The scaled weights are the weights, each times the scale.** So where the opening adds the
scaled weights of a position to the weights of its claim, it adds the weights of the position
times a challenge. -/
theorem NovelBasis.scaledWeights_eq_map (b : NovelBasis) (log : ℕ) (point scale : F128) :
    b.scaledWeights (· * ·) log point scale = (b.weights (· * ·) log point).map (scale * ·) := by
  have h := spread_map scale (b.normalizers.take log) (b.inverses.take log) point [1]
  simpa [NovelBasis.weights, NovelBasis.scaledWeights] using h

/-- Each coordinate doubles the weights. -/
theorem length_spread (mul : F128 → F128 → F128) (normalizers inverses : List F128)
    (value : F128) (weights : List F128) :
    (spread mul normalizers inverses value weights).length
      = weights.length * 2 ^ min normalizers.length inverses.length := by
  induction normalizers generalizing inverses value weights with
  | nil => simp [spread]
  | cons normalizer normalizers ih =>
    cases inverses with
    | nil => simp [spread]
    | cons inverse inverses =>
      rw [spread, ih]
      simp only [List.length_append, List.length_map, List.length_cons, Nat.succ_min_succ]
      rw [pow_succ]
      ring

/-- A basis of `log` coordinates has `log` normalizers. -/
theorem NovelBasis.length_normalizers (mul : F128 → F128 → F128) (log : ℕ) :
    (NovelBasis.new mul log).normalizers.length = log := by
  have h : ∀ (count : ℕ) (start : List F128),
      ((List.range count).foldl
        (fun found i =>
          found ++ [found.foldl (fun value normalizer => mul value (value + normalizer))
            (fieldOfNat (2 ^ i))]) start).length = start.length + count := by
    intro count
    induction count with
    | zero => simp
    | succ count ih =>
      intro start
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        ih, List.length_singleton, Nat.add_assoc]
  simpa [NovelBasis.new] using h log []

/-- A basis has an inverse for each normalizer. -/
theorem NovelBasis.length_inverses (mul : F128 → F128 → F128) (log : ℕ) :
    (NovelBasis.new mul log).inverses.length = log := by
  have h := NovelBasis.length_normalizers mul log
  simpa [NovelBasis.new] using h

/-- **The weights over `log` coordinates of a basis that has them are `2 ^ log`**, one for each
word of a lane. -/
theorem NovelBasis.length_scaledWeights (mul : F128 → F128 → F128) {log size : ℕ}
    (h : log ≤ size) (point scale : F128) :
    ((NovelBasis.new mul size).scaledWeights mul log point scale).length = 2 ^ log := by
  rw [NovelBasis.scaledWeights, length_spread, List.length_take, List.length_take,
    NovelBasis.length_normalizers, NovelBasis.length_inverses]
  simp [Nat.min_eq_left h]

/-- The weights over `log` coordinates of a basis that has them are `2 ^ log`. -/
theorem NovelBasis.length_weights (mul : F128 → F128 → F128) {log size : ℕ} (h : log ≤ size)
    (point : F128) : ((NovelBasis.new mul size).weights mul log point).length = 2 ^ log :=
  NovelBasis.length_scaledWeights mul h point 1

/-! ## The weights of a Boolean cube -/

/-- A list added to its image entry by entry sums to the sum of the two. -/
theorem sum_zipWith_add_map (list : List F128) (f : F128 → F128) :
    (List.zipWith (· + ·) list (list.map f)).sum = list.sum + (list.map f).sum := by
  induction list with
  | nil => simp
  | cons a list ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
    ring

/-- **The weights of the points of a Boolean cube sum to 1**, at every point: each coordinate
`x` cuts a weight into its parts for `1 + x` and for `x`. -/
theorem sum_eqTable (point : List F128) : (Bitz.eqTable (· * ·) point).toList.sum = 1 := by
  have h : ∀ (table : Array F128),
      (point.foldl (fun table coordinate =>
        let high := table.map (· * coordinate)
        Array.zipWith (· + ·) table high ++ high) table).toList.sum = table.toList.sum := by
    induction point with
    | nil => intro table; rfl
    | cons coordinate point ih =>
      intro table
      rw [List.foldl_cons, ih]
      simp only [Array.toList_append, Array.toList_zipWith, Array.toList_map, List.sum_append,
        sum_zipWith_add_map]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [Bitz.eqTable, h]
  simp

/-- **A row of the final level has a lane to leave out**: one of the fold weights, which are the
weights of a Boolean cube at the fold point, is not zero. So the opening never stops for want of
such a lane, where the Rust has a refusal. -/
theorem omittedLane_eqTable_isSome (point : List F128) :
    (omittedLane (Bitz.eqTable (· * ·) point).toList).isSome = true := by
  rw [omittedLane, List.findIdx?_isSome, List.any_eq_true]
  by_contra hnone
  have hzero : ∀ x ∈ (Bitz.eqTable (· * ·) point).toList, x = 0 := by
    intro x hx
    by_contra hne
    exact hnone ⟨x, hx, by simpa using hne⟩
  have hsum := sum_eqTable point
  rw [List.sum_eq_zero hzero] at hsum
  exact zero_ne_one hsum

/-- The lane that a row leaves out is one of the fold weights' places, and its fold weight is not
zero. -/
theorem of_omittedLane {foldBasis : List F128} {omitted : ℕ}
    (h : omittedLane foldBasis = some omitted) :
    omitted < foldBasis.length ∧ foldBasis.getD omitted 0 ≠ 0 := by
  rw [omittedLane, List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hlt, hne, -⟩ := h
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem _ _ hlt]
  simpa using hne

/-! ## A reconstructed row -/

/-- The sum of products of a list with one entry replaced: the parts before and after the entry,
and the entry's own product. -/
theorem dot_take_cons_drop {others basis : List F128} {omitted : ℕ}
    (homitted : omitted ≤ others.length) (hbasis : omitted < basis.length) (value : F128) :
    dot (· * ·) (others.take omitted ++ value :: others.drop omitted) basis
      = dot (· * ·) (others.take omitted) (basis.take omitted) + value * basis.getD omitted 0
        + dot (· * ·) (others.drop omitted) (basis.drop (omitted + 1)) := by
  have hsplit : basis
      = basis.take omitted ++ basis.getD omitted 0 :: basis.drop (omitted + 1) := by
    rw [List.getD_eq_getElem _ _ hbasis, ← List.drop_eq_getElem_cons hbasis,
      List.take_append_drop]
  have hlength : (others.take omitted).length = (basis.take omitted).length := by
    rw [List.length_take, List.length_take]
    omega
  conv_lhs => rw [hsplit]
  rw [dot_append hlength, dot_cons, add_assoc]

/-- **A reconstructed row folds to what it was reconstructed for.** If the fold weight of the
lane that was left out is not zero, the row with that lane reconstructed has the sum `expected`
with the fold weights. So the verifier need not check the rows of the final level against the
final message: they are made to agree with it, and only their Merkle check can fail. -/
theorem dot_reconstruct {foldBasis others : List F128} {omitted : ℕ} (expected : F128)
    (homitted : omitted ≤ others.length) (hbasis : omitted < foldBasis.length)
    (hne : foldBasis.getD omitted 0 ≠ 0) :
    dot (· * ·) (reconstruct (· * ·) foldBasis omitted expected others) foldBasis
      = expected := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  rw [reconstruct, dot_take_cons_drop homitted hbasis, dot_take_cons_drop homitted hbasis,
    Bitz.inverse_eq_inv hne]
  have hcancel : (foldBasis.getD omitted 0)⁻¹ * foldBasis.getD omitted 0 = 1 :=
    inv_mul_cancel₀ hne
  linear_combination
    (expected + dot (· * ·) (others.take omitted) (foldBasis.take omitted)
      + dot (· * ·) (others.drop omitted) (foldBasis.drop (omitted + 1))) * hcancel
    + (dot (· * ·) (others.take omitted) (foldBasis.take omitted)
      + dot (· * ·) (others.drop omitted) (foldBasis.drop (omitted + 1))) * h2

/-! ## Small cases

The basis against the two sentences that the Rust gives for it, and the sums on small lists. The
kernel checks them, with the product that the verifier takes. -/

/-- No normalizer of a basis of 18 coordinates is zero. Key generation takes a committed message
of `2 ^ 18` words at most (`Policy.new?`), and a basis of fewer coordinates has the first
normalizers of this one, so the opening of a key never inverts zero. -/
example : (NovelBasis.new F128.mulFast 18).normalizers.all (· != 0) = true := by decide +kernel

/-- "The normalized subspace polynomial `S_i` is zero on the span of `1, X, ..., X^(i-1)`, and
`S_i(X^i) is one": on a basis of five coordinates, the value of `S_i` at the element with the
bits of `p`, for `p` below `2 ^ (i + 1)`, is bit `i` of `p`. That value is the weight at the
index `2 ^ i`. -/
example :
    let basis := NovelBasis.new F128.mulFast 5
    (List.range 5).all (fun i =>
      (List.range (2 ^ (i + 1))).all fun p =>
        (basis.weights F128.mulFast 5 (fieldOfNat p)).getD (2 ^ i) 0
          == if p.testBit i then 1 else 0) = true := by
  decide +kernel

/-- "The basis polynomial with index `j` is the product of `S_i` over the set bits `i` of `j`":
at a point with bits throughout, every weight of a basis of five coordinates is the product of
the weights at the powers of two of its index's bits. -/
example :
    let basis := NovelBasis.new F128.mulFast 5
    let weights := basis.weights F128.mulFast 5 (fieldOfNat 0x9E3779B97F4A7C15F39CC0605CEDC835)
    (List.range 32).all (fun j =>
      weights.getD j 0
        == (List.range 5).foldl
          (fun product i => if j.testBit i then product * weights.getD (2 ^ i) 0 else product)
          1) = true := by
  decide +kernel

/-- The weights of one evaluation of a message of 8 words in rows of 2 lanes: the weight of a
row at the square of the point, times 1 for the first lane and the point for the second. -/
example :
    let basis := NovelBasis.new F128.mulFast 3
    let z := fieldOfNat 0x1234567
    let rows := basis.weights F128.mulFast 2 (z * z)
    interleavedWeights F128.mulFast basis 3 1 z
      = rows.flatMap fun weight => [weight, weight * z] := by
  decide +kernel

/-- A fold of five entries at `X`: the line through 1 and 3 at `X` is `1 + X * 2`, the line
through 7 and 7 is 7, and the fifth entry has no partner. -/
example :
    bindLow F128.mulFast (fieldOfNat 2) ([1, 3, 7, 7, 9].map fieldOfNat)
      = [5, 7].map fieldOfNat := by
  decide +kernel

/-- A row of four lanes whose first fold weight is zero leaves out its second lane. With that
lane reconstructed, the row folds to the value that it was reconstructed for. -/
example :
    let foldBasis := [0, 11, 3, 1].map fieldOfNat
    let row := reconstruct F128.mulFast foldBasis 1 (fieldOfNat 77) ([5, 6, 7].map fieldOfNat)
    omittedLane foldBasis = some 1 ∧ row.length = 4
      ∧ row.take 1 = [fieldOfNat 5] ∧ row.drop 2 = [6, 7].map fieldOfNat
      ∧ dot F128.mulFast row foldBasis = fieldOfNat 77 := by
  decide +kernel

end PQZcash.Hinoki.Beep

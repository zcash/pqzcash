module

public import PQZcash.Hinoki.ZK.OpeningSum

@[expose] public section

/-!
# A table model of the product trees

The product trees of `pcs/gkr/mod.rs` reduce a public root to one claim about the leaves, one
layer at a time. `ClaimLocal.lean` assumes two facts about the honest prover's clear values in
these layers: the children of a layer multiply to the clear claim (`GkrProducts`), and the claim
after the last layer is a weighted sum of the committed bits (`LeafProjection`). This file has the
algebra from which both follow for a prover that sends the round messages of its tables. The
source is `zakura-core/common` at `aebabca8`.

## Tables and coordinates

A table is a function `ℕ → K`, and a point is a list of coordinates. Coordinate `j` of the point
belongs to bit `j` of the index, as in `Checks.eqAt`. `mle point A` is the value at `point` of the
multilinear table `A`. This fixes the names of the variables only. How the Rust stores a table is
not modelled.

## One layer

A layer has a parent table and two child tables `L`, `R` with `parent i = L i * R i`. Its claim is
`mle point parent`. The rounds bind the coordinates of the point from the last to the first
(`pcs/gkr/mod.rs:1000-1003`, `:1057-1073`), and each challenge replaces its coordinate.

* `bindAbove point m A` is the table `A` with the coordinates from `m` up bound to those of
  `point`. After a round these are challenges.
* `layerSum point m L R` is the claim when the coordinates from `m` up are bound: the sum over the
  lower index bits of the equality weight times the two bound children. The equality factor of a
  bound coordinate is dropped, as `reduce_round` does (`pcs/gkr/mod.rs:1126-1149`).
* `layerRound point m L R` is the message of the round that binds coordinate `m`: one endpoint of
  the round polynomial and its leading coefficient.

`gkrUpdate_layerSum` is the round: `Mask.gkrUpdate` of the claim and the message is the claim with
one more coordinate bound. `layerSum_length` and `layerSum_zero` are the two ends: the claim
before the first round is `mle point parent`, and after the last round it is the product of the
two children at the point of the challenges.

## The tree

`level N leaf n` is the table with `2 ^ n` entries above the leaf table with `2 ^ N` entries:
entry `i` is the product of the entries `i` and `i + 2 ^ n` one level below (`level_succ`). The
scalar that joins two children becomes the last coordinate, so the joined claim is the value of
the level below at the longer point (`mle_concat`).

## The leaves

A leaf is a `Factor` (`pcs/bitz/mod.rs:770-801`): a constant, or one plus a coefficient times a
committed bit. `leafForm point fs` is the value of the leaf table at `point` as an affine form in
the committed bits (`mle_leaves`). Its coefficients are the arithmetic weights and its constant is
the constant of the leaves (`pcs/bitz/mod.rs:660-679`, `:803-815`, `pcs/bitz/integer_folds.rs:122`).

## What is not here

* A prover or a schedule. `ClaimTables.lean` builds the prover model and runs the induction.
* That the Rust computes these messages. The Rust streams and packs its tables
  (`pcs/gkr/mod.rs:869-1014`). The model takes the round polynomial of the full tables.
* That the root of a tree is the public root. It is a hypothesis of `ClaimTables.lean`.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset

/-! ## Affine forms in the committed bits -/

section Forms

variable {K : Type} [CommRing K]

/-- An affine form in the committed bits: a constant and a coefficient for each bit. -/
structure Form (K : Type) where
  /-- The constant. -/
  const : K
  /-- The coefficient of each bit. -/
  coef : ℕ → K

/-- The value of the form on the first `B` entries of the bit table. -/
def Form.eval (f : Form K) (B : ℕ) (bits : ℕ → K) : K :=
  f.const + ∑ a ∈ range B, f.coef a * bits a

/-- The sum of two forms. -/
def Form.add (f g : Form K) : Form K :=
  ⟨f.const + g.const, fun a => f.coef a + g.coef a⟩

/-- The form times a scalar. -/
def Form.smul (f : Form K) (c : K) : Form K :=
  ⟨c * f.const, fun a => c * f.coef a⟩

/-- The combination of the forms `F 0, …, F (n - 1)` with the weights `c`. -/
def combine (n : ℕ) (c : ℕ → K) (F : ℕ → Form K) : Form K :=
  ⟨∑ j ∈ range n, c j * (F j).const, fun a => ∑ j ∈ range n, c j * (F j).coef a⟩

/-- The value of a sum of forms. -/
theorem Form.eval_add (f g : Form K) (B : ℕ) (bits : ℕ → K) :
    (f.add g).eval B bits = f.eval B bits + g.eval B bits := by
  simp only [Form.eval, Form.add, add_mul, sum_add_distrib]
  ring

/-- The value of a scaled form. -/
theorem Form.eval_smul (f : Form K) (c : K) (B : ℕ) (bits : ℕ → K) :
    (f.smul c).eval B bits = c * f.eval B bits := by
  simp only [Form.eval, Form.smul, mul_add, mul_sum, mul_assoc]

/-- The value of a combination of forms is the combination of their values. -/
theorem eval_combine (n B : ℕ) (c : ℕ → K) (F : ℕ → Form K) (bits : ℕ → K) :
    (combine n c F).eval B bits = ∑ j ∈ range n, c j * (F j).eval B bits := by
  simp only [combine, Form.eval, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => mul_assoc _ _ _

/-- In characteristic two, a value that is a form plus its constant is the weighted sum of the
bits. This is how a projection moves its public constant to the target. -/
theorem Form.eval_add_const [CharP K 2] (f : Form K) (B : ℕ) (bits : ℕ → K) :
    f.eval B bits + f.const = ∑ a ∈ range B, f.coef a * bits a := by
  rw [Form.eval, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end Forms

/-! ## The value of a multilinear table at a point -/

section Mle

variable {K : Type} [CommRing K]

/-- The value at `point` of the multilinear table `A`: the entries with the weights `eqAt`. -/
def mle (point : List K) (A : ℕ → K) : K :=
  ∑ i ∈ range (2 ^ point.length), eqAt point i * A i

/-- The value at the empty point is entry zero. -/
theorem mle_nil (A : ℕ → K) : mle [] A = A 0 := by
  simp [mle, eqAt]

/-- The value depends on the first `2 ^ point.length` entries only. -/
theorem mle_congr (point : List K) {A A' : ℕ → K} (h : ∀ i < 2 ^ point.length, A i = A' i) :
    mle point A = mle point A' :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- The first coordinate splits the table into its even and its odd entries. -/
theorem mle_cons (x : K) (xs : List K) (A : ℕ → K) :
    mle (x :: xs) A =
      (1 + x) * mle xs (fun h => A (2 * h)) + x * mle xs fun h => A (2 * h + 1) := by
  simp only [mle, List.length_cons, pow_succ, mul_comm (2 ^ xs.length) 2, sum_range_two_mul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp only [eqAt, Nat.mul_mod_right, ↓reduceIte, h1, h2, Nat.one_ne_zero,
    Nat.mul_div_cancel_left i Nat.two_pos]
  ring

/-- **The last coordinate splits the table into its two halves**: the value at `point ++ [z]` is
the lower half at `point` with weight `1 + z` plus the upper half with weight `z`. This is the
join of two children by the scalar `z` (`pcs/gkr/mod.rs:1037-1041`). -/
theorem mle_concat (point : List K) (z : K) (A : ℕ → K) :
    mle (point ++ [z]) A =
      (1 + z) * mle point A + z * mle point fun i => A (i + 2 ^ point.length) := by
  have hlen : (point ++ [z]).length = point.length + 1 := by simp
  have hw : ∀ j k, k < 2 ^ point.length →
      eqAt (point ++ [z]) (j * 2 ^ point.length + k) = eqAt point k * eqAt [z] j :=
    fun j k hk => eqAt_append_add point [z] j k hk
  simp only [mle]
  rw [hlen, pow_succ, mul_comm, sum_range_mul_add, sum_range_succ, sum_range_one, mul_sum, mul_sum,
    zero_mul, one_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k hk => ?_) (sum_congr rfl fun k hk => ?_)
  · have h := hw 0 k (mem_range.mp hk)
    rw [zero_mul] at h
    rw [h, eqAt_singleton, zero_add]
    simp only [↓reduceIte]
    ring
  · have h := hw 1 k (mem_range.mp hk)
    rw [one_mul] at h
    rw [h, eqAt_singleton, add_comm k]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    ring

end Mle

/-! ## One layer -/

section Layer

variable {K : Type} [CommRing K]

/-- The table `A` with the coordinates from `m` up bound to those of `point`: entry `i` is the
value at the upper coordinates of the entries `i + h * 2 ^ m`. For `i < 2 ^ m` these are the
entries whose lower index bits are `i`. -/
def bindAbove (point : List K) (m : ℕ) (A : ℕ → K) (i : ℕ) : K :=
  mle (point.drop m) fun h => A (i + h * 2 ^ m)

/-- The claim of a layer when the coordinates from `m` up are bound: the sum over the lower
index bits of the equality weight of the lower coordinates times the two bound children
(`pcs/gkr/mod.rs:1126-1128`). -/
def layerSum (point : List K) (m : ℕ) (L R : ℕ → K) : K :=
  mle (point.take m) fun j => bindAbove point m L j * bindAbove point m R j

/-- The round polynomial at zero, for the round that binds coordinate `m`. -/
def layerAtZero (point : List K) (m : ℕ) (L R : ℕ → K) : K :=
  mle (point.take m) fun j => bindAbove point (m + 1) L j * bindAbove point (m + 1) R j

/-- The round polynomial at one. -/
def layerAtOne (point : List K) (m : ℕ) (L R : ℕ → K) : K :=
  mle (point.take m) fun j =>
    bindAbove point (m + 1) L (j + 2 ^ m) * bindAbove point (m + 1) R (j + 2 ^ m)

/-- The leading coefficient of the round polynomial. -/
def layerHigh (point : List K) (m : ℕ) (L R : ℕ → K) : K :=
  mle (point.take m) fun j =>
    (bindAbove point (m + 1) L j + bindAbove point (m + 1) L (j + 2 ^ m)) *
      (bindAbove point (m + 1) R j + bindAbove point (m + 1) R (j + 2 ^ m))

/-- The honest message of the round that binds coordinate `m`
(`pcs/gkr/mod.rs:1126-1136`): the endpoint of the round polynomial whose complement has a
nonzero weight, which is the value at one when the coordinate is zero and the value at zero
otherwise, and then the leading coefficient. -/
def layerRound [DecidableEq K] (point : List K) (m : ℕ) (L R : ℕ → K) : Fin 2 → K :=
  ![if point.getD m 0 = 0 then layerAtOne point m L R else layerAtZero point m L R,
    layerHigh point m L R]

/-- With no coordinate bound the table is unchanged. -/
theorem bindAbove_length (point : List K) (A : ℕ → K) (i : ℕ) :
    bindAbove point point.length A i = A i := by
  simp [bindAbove, mle_nil]

/-- With every coordinate bound, entry zero is the value at the point. -/
theorem bindAbove_zero (point : List K) (A : ℕ → K) : bindAbove point 0 A 0 = mle point A := by
  simp [bindAbove]

/-- Binding one more coordinate. The table with the coordinates from `m` up bound, where
coordinate `m` is `x`, interpolates two entries of the table with the coordinates above `m`
bound (`interpolate`, `binary_field.rs:330`). -/
theorem bindAbove_set (point : List K) {m : ℕ} (hm : m < point.length) (x : K) (A : ℕ → K)
    (i : ℕ) :
    bindAbove (point.set m x) m A i =
      bindAbove point (m + 1) A i +
        x * (bindAbove point (m + 1) A i + bindAbove point (m + 1) A (i + 2 ^ m)) := by
  have hdrop : (point.set m x).drop m = x :: point.drop (m + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [List.length_set]; exact hm), List.getElem_set_self,
      List.drop_set_of_lt (Nat.lt_succ_self m)]
  simp only [bindAbove, hdrop, mle_cons]
  have h0 : ∀ h : ℕ, i + 2 * h * 2 ^ m = i + h * 2 ^ (m + 1) := fun h => by rw [pow_succ]; ring
  have h1 : ∀ h : ℕ, i + (2 * h + 1) * 2 ^ m = i + 2 ^ m + h * 2 ^ (m + 1) := fun h => by
    rw [pow_succ]; ring
  simp only [h0, h1]
  ring

/-- The claim before the first round is the value of the parent table at the point. -/
theorem layerSum_length (point : List K) (L R : ℕ → K) :
    layerSum point point.length L R = mle point fun j => L j * R j := by
  simp only [layerSum, List.take_length, bindAbove_length]

/-- **The claim after the last round** is the product of the two children at the point, whose
coordinates are then the challenges (`pcs/gkr/mod.rs:1116-1124`, `:1029-1037`). -/
theorem layerSum_zero (point : List K) (L R : ℕ → K) :
    layerSum point 0 L R = mle point L * mle point R := by
  simp only [layerSum, List.take_zero, mle_nil, bindAbove_zero]

/-- The claim with the coordinates from `m + 1` up bound, by the two endpoints of the round
polynomial: `(1 + y) q(0) + y q(1)` for the coordinate `y` (`pcs/gkr/mod.rs:1126-1127`). -/
theorem layerSum_succ (point : List K) {m : ℕ} (hm : m < point.length) (L R : ℕ → K) :
    layerSum point (m + 1) L R =
      (1 + point.getD m 0) * layerAtZero point m L R +
        point.getD m 0 * layerAtOne point m L R := by
  have htake : point.take (m + 1) = point.take m ++ [point.getD m 0] := by
    rw [List.take_succ_eq_append_getElem hm, List.getD_eq_getElem _ _ hm]
  have hlen : (point.take m).length = m := List.length_take_of_le (Nat.le_of_lt hm)
  rw [layerSum, htake, mle_concat, hlen]
  rfl

variable [CharP K 2]

/-- The claim with coordinate `m` bound to `x`, as the round polynomial at `x`. -/
theorem layerSum_set (point : List K) {m : ℕ} (hm : m < point.length) (x : K) (L R : ℕ → K) :
    layerSum (point.set m x) m L R =
      layerAtZero point m L R +
        (layerAtZero point m L R + layerAtOne point m L R + layerHigh point m L R) * x +
          layerHigh point m L R * x ^ 2 := by
  have htake : (point.set m x).take m = point.take m := List.take_set_of_le (Nat.le_refl m)
  simp only [layerSum, layerAtZero, layerAtOne, layerHigh, htake, bindAbove_set point hm, mle,
    add_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination
    (-(eqAt (point.take m) j * x * bindAbove point (m + 1) L (j + 2 ^ m) *
      bindAbove point (m + 1) R (j + 2 ^ m))) * CharTwo.two_eq_zero (R := K)

end Layer

section Round

variable {K : Type} [Field K] [DecidableEq K] [CharP K 2]

/-- **An honest round of a layer keeps the claim.** Let the claim be `layerSum point (m + 1) L R`:
the coordinates above `m` are bound. Then `Mask.gkrUpdate` at the coordinate `point[m]` and the
challenge `x`, of this claim and the honest message `layerRound point m L R`, is the claim with
coordinate `m` bound to `x`. The proof is `Mask.gkrUpdate_eq_eval` for the round polynomial. -/
theorem gkrUpdate_layerSum (point : List K) {m : ℕ} (hm : m < point.length) (x : K)
    (L R : ℕ → K) :
    Mask.gkrUpdate (point.getD m 0) x (layerSum point (m + 1) L R) (layerRound point m L R) =
      layerSum (point.set m x) m L R := by
  have hone : layerAtZero point m L R +
      (layerAtZero point m L R + layerAtOne point m L R + layerHigh point m L R) +
        layerHigh point m L R = layerAtOne point m L R := by
    linear_combination (layerAtZero point m L R + layerHigh point m L R) *
      CharTwo.two_eq_zero (R := K)
  have h := Mask.gkrUpdate_eq_eval (point.getD m 0) x (layerAtZero point m L R)
    (layerAtZero point m L R + layerAtOne point m L R + layerHigh point m L R)
    (layerHigh point m L R)
  rw [hone] at h
  have hsent : Mask.gkrSent (point.getD m 0) (layerAtZero point m L R)
      (layerAtZero point m L R + layerAtOne point m L R + layerHigh point m L R)
      (layerHigh point m L R) = layerRound point m L R := by
    simp only [Mask.gkrSent, layerRound, hone]
  rw [hsent, ← layerSum_succ point hm] at h
  rw [h, layerSum_set point hm]

end Round

/-! ## The tree -/

section Tree

variable {K : Type} [CommRing K]

/-- The upper half of a table with `2 ^ (n + 1)` entries: the right children of a layer with
`2 ^ n` entries. -/
def upper (n : ℕ) (A : ℕ → K) : ℕ → K :=
  fun i => A (i + 2 ^ n)

/-- The parent table of a table with `2 ^ (n + 1)` entries: the products of the two halves. -/
def halve (n : ℕ) (A : ℕ → K) : ℕ → K :=
  fun i => A i * A (i + 2 ^ n)

/-- The table `k` levels above a table with `2 ^ N` entries. -/
def above (N : ℕ) : ℕ → (ℕ → K) → ℕ → K
  | 0, A => A
  | k + 1, A => halve (N - (k + 1)) (above N k A)

/-- The table with `2 ^ n` entries of the product tree over the leaf table with `2 ^ N`
entries. Entry `i` is the product of the leaves whose lower `n` index bits are `i`. -/
def level (N : ℕ) (leaf : ℕ → K) (n : ℕ) : ℕ → K :=
  above N (N - n) leaf

/-- The lowest level is the leaf table. -/
theorem level_self (N : ℕ) (leaf : ℕ → K) : level N leaf N = leaf := by
  rw [level, Nat.sub_self]
  rfl

/-- A level is the pointwise product of the two halves of the level below. So the two
children of the layer with `2 ^ n` entries are the lower and the upper half of the next level. -/
theorem level_succ {N n : ℕ} (h : n < N) (leaf : ℕ → K) (i : ℕ) :
    level N leaf n i = level N leaf (n + 1) i * upper n (level N leaf (n + 1)) i := by
  have hk : N - n = N - (n + 1) + 1 := by omega
  have hn : N - (N - (n + 1) + 1) = n := by omega
  rw [level, hk, above, hn]
  rfl

/-- The value of a level at a point is the claim of its layer before the first round. -/
theorem mle_level {N : ℕ} (point : List K) (h : point.length < N) (leaf : ℕ → K) :
    mle point (level N leaf point.length) =
      layerSum point point.length (level N leaf (point.length + 1))
        (upper point.length (level N leaf (point.length + 1))) := by
  rw [layerSum_length]
  exact mle_congr point fun i _ => level_succ h leaf i

/-- **The join of the two children is the value of the level below at the longer point.** -/
theorem join_level (N : ℕ) (point : List K) (z : K) (leaf : ℕ → K) :
    (1 + z) * mle point (level N leaf (point.length + 1)) +
        z * mle point (upper point.length (level N leaf (point.length + 1))) =
      mle (point ++ [z]) (level N leaf (point.length + 1)) :=
  (mle_concat point z _).symm

end Tree

/-! ## The leaves -/

section Leaves

variable {K : Type} [CommRing K]

/-- A leaf of a product tree (`Factor`, `pcs/bitz/mod.rs:770-801`): a constant, or one plus a
coefficient times the committed bit at an address. The leaf `1 + (g ^ u - 1) b` of a column fold and
the leaves of the congruences have the second form (`pcs/bitz/integer_folds.rs:102`,
`pcs/bitz/mod.rs:519-530`). -/
inductive Factor (K : Type) where
  /-- A public constant. -/
  | const (c : K)
  /-- One plus `coef` times the bit at `address`. -/
  | bit (address : ℕ) (coef : K)

/-- The value of a leaf on the table of the committed bits (`Factor::value`). -/
def Factor.value (bits : ℕ → K) : Factor K → K
  | .const c => c
  | .bit a k => 1 + k * bits a

/-- The leaf as an affine form in the committed bits. -/
def Factor.form : Factor K → Form K
  | .const c => ⟨c, fun _ => 0⟩
  | .bit a k => ⟨1, fun a' => if a' = a then k else 0⟩

/-- The address of a leaf is below `B`. A constant has no address. -/
def Factor.Below (B : ℕ) : Factor K → Prop
  | .const _ => True
  | .bit a _ => a < B

/-- The form of a leaf has the value of the leaf, when its address is among the bits summed. -/
theorem Factor.eval_form (f : Factor K) {B : ℕ} (h : f.Below B) (bits : ℕ → K) :
    f.form.eval B bits = f.value bits := by
  cases f with
  | const c => simp [Factor.form, Factor.value, Form.eval]
  | bit a k =>
    have ha : a ∈ range B := mem_range.mpr h
    simp [Factor.form, Factor.value, Form.eval, ha]

/-- The table of the values of the leaves `fs`. -/
def leafTable (fs : ℕ → Factor K) (bits : ℕ → K) : ℕ → K :=
  fun i => (fs i).value bits

/-- The form of each leaf. -/
def leafForms (fs : ℕ → Factor K) : ℕ → Form K :=
  fun i => (fs i).form

/-- The value of the leaf table at a point, as an affine form in the committed bits
(`pcs/bitz/mod.rs:643-716`): the forms of the leaves with the equality weights of the point. Its
coefficients are the weights of the bits in the arithmetic claim, and its constant is the constant
that the projection adds to the target. -/
def leafForm (point : List K) (fs : ℕ → Factor K) : Form K :=
  combine (2 ^ point.length) (eqAt point) (leafForms fs)

/-- **The claim about the leaves is a claim about the committed bits.** If every leaf below
`2 ^ point.length` has its address below `B`, the value of the leaf table at `point` is the value
of `leafForm point fs` on the first `B` bits. -/
theorem mle_leaves (point : List K) (fs : ℕ → Factor K) {B : ℕ}
    (h : ∀ i < 2 ^ point.length, (fs i).Below B) (bits : ℕ → K) :
    mle point (leafTable fs bits) = (leafForm point fs).eval B bits := by
  rw [leafForm, eval_combine]
  exact sum_congr rfl fun i hi => by
    rw [leafForms, (fs i).eval_form (h i (mem_range.mp hi)), leafTable]

end Leaves

end PQZcash.Hinoki.ZK.Checks

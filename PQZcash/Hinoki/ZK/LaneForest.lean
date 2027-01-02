module

public import PQZcash.Hinoki.ZK.ProductTree

@[expose] public section

/-!
# Product trees whose leaves are powers of one element

The leaves of Hinoki's product trees are powers of a fixed element `g` of the binary field
(`pcs/bitz/integer_folds.rs:203-240`): a constant `g ^ e`, or `g ^ e` when a committed bit is set
and one otherwise. A product of such leaves is `g` to the sum of the exponents of the set bits. So
the statement that a lane of the trees has a given root is an equation between integers. This file
proves that reduction. The source is `zakura-core/common` at `aebabca8`.

## Objects

* `ExpLeaf` is a leaf by its exponent, `ExpLeaf.factor g` is the `Checks.Factor` of
  `ProductTree.lean`, and `ExpLeaf.exponent b` is the exponent that the leaf contributes for the
  Boolean bits `b`.
* `Lane` holds the leaves of one lane, by row: those of the block of the data lanes (`head`),
  those of the second block (`tail`), and the exponent of the public root of the lane (`root`).
  Rows beyond a list are the constant one, as in `pcs/gkr/auxiliary.rs:1-3`.
* `laneFactors g m lanes` is the leaf table for `2 ^ m` lanes. The index of a leaf is its lane,
  then its block, then its row, from the lowest bit. This is the order of the point of
  `Replay.lean`: lane coordinates, the coordinate that joins the two blocks, row coordinates.

## Results

* `level_eq_prod`: an entry of a level of a product tree is the product of the leaves below it.
* `level_lanes`: for the Boolean bits `b`, the product of a lane is `g` to the sum of the
  exponents of its two lists.
* `mle_level_lanes`: if for each lane that sum is the exponent of its root, the multilinear
  table of the lane products is the table of the roots.

## What is not here

That the Rust keeps leaf `r` of a tree at row `r`, and the two blocks at the indices `ℓ` and
`ℓ + 2 ^ m`, is the reading of `pcs/gkr/mod.rs:823-838` and `pcs/gkr/auxiliary.rs:21-35`. No
theorem compares the model with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset

/-! ## A level as a product of leaves -/

section Level

variable {K : Type} [CommRing K]

/-- A product over `2 * N` entries is the product over the `N` pairs of neighbours. -/
theorem prod_range_two_mul (N : ℕ) (f : ℕ → K) :
    ∏ i ∈ range (2 * N), f i = ∏ i ∈ range N, (f (2 * i) * f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, prod_range_succ, prod_range_succ, ih, prod_range_succ, mul_assoc]

/-- **An entry of a level is the product of the leaves below it.** Entry `i` of the level with
`2 ^ n` entries, `d` levels above the leaves, is the product of the leaves `i + k * 2 ^ n` for
`k < 2 ^ d`. -/
theorem level_eq_prod (N : ℕ) (leaf : ℕ → K) : ∀ (d n : ℕ), n + d = N → ∀ i,
    level N leaf n i = ∏ k ∈ range (2 ^ d), leaf (i + k * 2 ^ n)
  | 0, n, h, i => by
    obtain rfl : n = N := h
    rw [level_self]
    simp
  | d + 1, n, h, i => by
    rw [level_succ (by omega : n < N), upper, level_eq_prod N leaf d (n + 1) (by omega),
      level_eq_prod N leaf d (n + 1) (by omega), pow_succ 2 d, mul_comm (2 ^ d) 2,
      prod_range_two_mul, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    congr 2 <;> ring

end Level

/-! ## Leaves by their exponents -/

/-- A leaf of a product tree by its exponent: the constant `g ^ e`, or the leaf that is `g ^ e`
when the bit at `address` is set and one otherwise (`Factor::power`,
`pcs/bitz/mod.rs:785-791`). -/
inductive ExpLeaf where
  /-- The constant `g ^ e`. -/
  | const (e : ℤ)
  /-- `g ^ e` if the bit at `address` is set, and one otherwise. -/
  | bit (address : ℕ) (e : ℤ)

namespace ExpLeaf

/-- The exponent that a leaf contributes for the bits `b`. -/
def exponent (b : ℕ → Bool) : ExpLeaf → ℤ
  | .const e => e
  | .bit a e => if b a then e else 0

/-- The address of a leaf is below `B`. A constant has no address. -/
def Below (B : ℕ) : ExpLeaf → Prop
  | .const _ => True
  | .bit a _ => a < B

variable {K : Type} [CommRing K]

/-- The leaf as a `Factor`. The Rust stores `g ^ e + 1` as the coefficient of a bit
(`pcs/bitz/mod.rs:789`). -/
def factor (g : Kˣ) : ExpLeaf → Factor K
  | .const e => .const ((g ^ e : Kˣ) : K)
  | .bit a e => .bit a (((g ^ e : Kˣ) : K) + 1)

/-- The address of the `Factor` of a leaf is that of the leaf. -/
theorem factor_below (g : Kˣ) {B : ℕ} {l : ExpLeaf} (h : l.Below B) : (l.factor g).Below B := by
  cases l <;> exact h

end ExpLeaf

/-- The table of field elements of the Boolean bits `b`: one where the bit is set. -/
def bitsOf {K : Type} [CommRing K] (b : ℕ → Bool) : ℕ → K :=
  fun a => if b a then 1 else 0

section Leaves

variable {K : Type} [CommRing K] [CharP K 2]

/-- The value of a leaf on Boolean bits is `g` to the exponent that it contributes. -/
theorem ExpLeaf.value_factor (g : Kˣ) (b : ℕ → Bool) (l : ExpLeaf) :
    (l.factor g).value (bitsOf b) = ((g ^ l.exponent b : Kˣ) : K) := by
  cases l with
  | const e => rfl
  | bit a e =>
    simp only [ExpLeaf.factor, Factor.value, ExpLeaf.exponent, bitsOf]
    split
    · linear_combination CharTwo.two_eq_zero (R := K)
    · simp

end Leaves

/-! ## Trees and lanes -/

/-- The sum of the exponents that the leaves `t` contribute for the bits `b`. -/
def exponentSum (b : ℕ → Bool) (t : List ExpLeaf) : ℤ :=
  (t.map (ExpLeaf.exponent b)).sum

/-- Leaf `r` of the tree with the leaves `t`: the constant one beyond the list. -/
def treeLeaf (t : List ExpLeaf) (r : ℕ) : ExpLeaf :=
  t.getD r (.const 0)

/-- A leaf of a tree is one of its listed leaves or the constant one. -/
theorem treeLeaf_mem (t : List ExpLeaf) (r : ℕ) : treeLeaf t r ∈ t ∨ treeLeaf t r = .const 0 := by
  by_cases h : r < t.length
  · left
    rw [treeLeaf, List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · right
    exact List.getD_eq_default _ _ (Nat.le_of_not_lt h)

/-- The exponents of the first `n` rows of a tree sum to the exponents of its leaves, when the
tree has at most `n` leaves. -/
theorem sum_treeLeaf (b : ℕ → Bool) : ∀ (t : List ExpLeaf) (n : ℕ), t.length ≤ n →
    ∑ r ∈ range n, (treeLeaf t r).exponent b = exponentSum b t
  | [], n, _ => by
    simp [treeLeaf, exponentSum, ExpLeaf.exponent]
  | x :: t, 0, h => by simp at h
  | x :: t, n + 1, h => by
    rw [sum_range_succ', exponentSum, List.map_cons, List.sum_cons, add_comm]
    congr 1
    exact sum_treeLeaf b t n (by simpa using h)

/-- A product of powers of `g` is `g` to the sum of the exponents. -/
theorem prod_zpow_range {G : Type} [CommGroup G] (g : G) (e : ℕ → ℤ) (n : ℕ) :
    ∏ r ∈ range n, g ^ e r = g ^ ∑ r ∈ range n, e r := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, sum_range_succ, ih, zpow_add]

/-- **The product of a tree is `g` to the sum of its exponents**, for Boolean bits and a tree
with at most `n` leaves. -/
theorem prod_treeLeaf {K : Type} [CommRing K] [CharP K 2] (g : Kˣ) (b : ℕ → Bool)
    (t : List ExpLeaf) {n : ℕ} (h : t.length ≤ n) :
    ∏ r ∈ range n, ((treeLeaf t r).factor g).value (bitsOf b) =
      ((g ^ exponentSum b t : Kˣ) : K) := by
  simp only [ExpLeaf.value_factor]
  rw [← sum_treeLeaf b t n h, ← prod_zpow_range, Units.coe_prod]

/-- One lane of the product trees. `head` and `tail` are its leaves by row in the two blocks of
lanes, and `root` is the exponent of its public root. -/
structure Lane where
  /-- The leaves in the block of the data lanes. -/
  head : List ExpLeaf
  /-- The leaves in the second block. -/
  tail : List ExpLeaf
  /-- The exponent of the public root. -/
  root : ℤ

/-- The lane without leaves, with root one. -/
def Lane.unit : Lane :=
  ⟨[], [], 0⟩

/-- The leaf at index `i` of the table with `2 ^ m` lanes. The lane is `i % 2 ^ m`, the block is
the next bit of `i`, and the row is `i / 2 ^ (m + 1)`. -/
def laneLeaf (m : ℕ) (lanes : ℕ → Lane) (i : ℕ) : ExpLeaf :=
  treeLeaf (if i / 2 ^ m % 2 = 0 then (lanes (i % 2 ^ m)).head else (lanes (i % 2 ^ m)).tail)
    (i / 2 ^ (m + 1))

/-- The leaf table of `2 ^ m` lanes, as `Factor`s. -/
def laneFactors {K : Type} [CommRing K] (g : Kˣ) (m : ℕ) (lanes : ℕ → Lane) : ℕ → Factor K :=
  fun i => (laneLeaf m lanes i).factor g

/-- The addresses of the leaf table are below `B` when those of every lane are. -/
theorem laneFactors_below {K : Type} [CommRing K] (g : Kˣ) (m : ℕ) (lanes : ℕ → Lane) {B : ℕ}
    (h : ∀ ℓ, (∀ l ∈ (lanes ℓ).head, l.Below B) ∧ ∀ l ∈ (lanes ℓ).tail, l.Below B) (i : ℕ) :
    (laneFactors (K := K) g m lanes i).Below B := by
  refine ExpLeaf.factor_below g ?_
  unfold laneLeaf
  split
  · rcases treeLeaf_mem (lanes (i % 2 ^ m)).head (i / 2 ^ (m + 1)) with hm | hm
    · exact (h _).1 _ hm
    · rw [hm]
      trivial
  · rcases treeLeaf_mem (lanes (i % 2 ^ m)).tail (i / 2 ^ (m + 1)) with hm | hm
    · exact (h _).2 _ hm
    · rw [hm]
      trivial

/-- Row `k` of the first block of lane `ℓ`. -/
theorem laneLeaf_head (m : ℕ) (lanes : ℕ → Lane) {ℓ : ℕ} (hℓ : ℓ < 2 ^ m) (k : ℕ) :
    laneLeaf m lanes (ℓ + k * 2 ^ (m + 1)) = treeLeaf (lanes ℓ).head k := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1 : ℓ + k * 2 ^ (m + 1) = ℓ + (k * 2) * 2 ^ m := by rw [pow_succ]; ring
  have hmod : (ℓ + k * 2 ^ (m + 1)) % 2 ^ m = ℓ := by
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ]
  have hdiv : (ℓ + k * 2 ^ (m + 1)) / 2 ^ m = k * 2 := by
    rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hℓ, Nat.zero_add]
  have hrow : (ℓ + k * 2 ^ (m + 1)) / 2 ^ (m + 1) = k := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (by rw [pow_succ]; omega), Nat.zero_add]
  rw [laneLeaf, hmod, hdiv, hrow, Nat.mul_mod_left]
  rfl

/-- Row `k` of the second block of lane `ℓ`. -/
theorem laneLeaf_tail (m : ℕ) (lanes : ℕ → Lane) {ℓ : ℕ} (hℓ : ℓ < 2 ^ m) (k : ℕ) :
    laneLeaf m lanes (ℓ + 2 ^ m + k * 2 ^ (m + 1)) = treeLeaf (lanes ℓ).tail k := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1 : ℓ + 2 ^ m + k * 2 ^ (m + 1) = ℓ + (1 + k * 2) * 2 ^ m := by rw [pow_succ]; ring
  have hmod : (ℓ + 2 ^ m + k * 2 ^ (m + 1)) % 2 ^ m = ℓ := by
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ]
  have hdiv : (ℓ + 2 ^ m + k * 2 ^ (m + 1)) / 2 ^ m = 1 + k * 2 := by
    rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hℓ, Nat.zero_add]
  have hrow : (ℓ + 2 ^ m + k * 2 ^ (m + 1)) / 2 ^ (m + 1) = k := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (by rw [pow_succ]; omega), Nat.zero_add]
  rw [laneLeaf, hmod, hdiv, hrow, Nat.add_mul_mod_self_right]
  rfl

section Lanes

variable {K : Type} [CommRing K] [CharP K 2]

/-- **The product of a lane is `g` to the sum of its exponents.** For the Boolean bits `b`, the
entry of lane `ℓ` at the level with one entry for each lane is `g` to the sum of the exponents of
the two lists of the lane, when each list has at most `2 ^ R` leaves. -/
theorem level_lanes (g : Kˣ) (m R : ℕ) (lanes : ℕ → Lane) (b : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < 2 ^ m)
    (hhead : (lanes ℓ).head.length ≤ 2 ^ R) (htail : (lanes ℓ).tail.length ≤ 2 ^ R) :
    level (m + 1 + R) (leafTable (laneFactors g m lanes) (bitsOf b)) m ℓ =
      ((g ^ (exponentSum b (lanes ℓ).head + exponentSum b (lanes ℓ).tail) : Kˣ) : K) := by
  rw [level_succ (by omega : m < m + 1 + R), upper,
    level_eq_prod (m + 1 + R) _ R (m + 1) (by omega),
    level_eq_prod (m + 1 + R) _ R (m + 1) (by omega), zpow_add, Units.val_mul,
    ← prod_treeLeaf g b _ hhead, ← prod_treeLeaf g b _ htail]
  refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => ?_) (prod_congr rfl fun k _ => ?_)
  · rw [leafTable, laneFactors, laneLeaf_head m lanes hℓ]
  · rw [leafTable, laneFactors, laneLeaf_tail m lanes hℓ]

/-- **The table of the lane products is the table of the roots**, when each lane satisfies its
integer equation. Let each list of each lane have at most `2 ^ R` leaves (`hlen`), and let the
exponents of each lane sum to the exponent of its root for the bits `b` (`hsum`). Then at a point
with one coordinate for each lane bit, the multilinear table of the lane products has the value
of the table `ℓ ↦ g ^ root ℓ`. -/
theorem mle_level_lanes (g : Kˣ) (m R : ℕ) (lanes : ℕ → Lane) (b : ℕ → Bool) (point : List K)
    (hpoint : point.length = m)
    (hlen : ∀ ℓ < 2 ^ m, (lanes ℓ).head.length ≤ 2 ^ R ∧ (lanes ℓ).tail.length ≤ 2 ^ R)
    (hsum : ∀ ℓ < 2 ^ m,
      exponentSum b (lanes ℓ).head + exponentSum b (lanes ℓ).tail = (lanes ℓ).root) :
    mle point (level (m + 1 + R) (leafTable (laneFactors g m lanes) (bitsOf b)) m) =
      mle point fun ℓ => ((g ^ (lanes ℓ).root : Kˣ) : K) := by
  refine mle_congr point fun ℓ hℓ => ?_
  rw [hpoint] at hℓ
  rw [level_lanes g m R lanes b hℓ (hlen ℓ hℓ).1 (hlen ℓ hℓ).2, hsum ℓ hℓ]

end Lanes

end PQZcash.Hinoki.ZK.Checks

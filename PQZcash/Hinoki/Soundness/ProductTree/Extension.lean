module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The product tree: tables, their extensions, and the polynomial of a round

The product tree of the BitZ reduction is over tables of `2 ^ n` elements of the field with
`2 ^ 128` elements. Entry `i` of a table is at the vertex of the Boolean cube whose coordinate `j`
is bit `j` of `i`. A layer of the tree binds the coordinates of a point from the last to the
first, so a point is a list here with its **last coordinate first**.

* `extension` is the multilinear extension of a table at a point. The weight of an entry is the
  product, over the coordinates, of the coordinate if the entry's bit is set and of one plus the
  coordinate if not, which is the weight of the Rust's `equality_table` in characteristic two.
* `weighted` is the same sum of the products of two tables, entry by entry. It is what a layer's
  sumcheck is about: the extension of a table of products (`weighted_eq_extension`).
* `roundSum` is the polynomial of a round, for two tables and the coordinates that are left: its
  value at `x` is the weighted sum of the two tables with their last coordinate bound to `x`
  (`eval_roundSum`). Its degree is at most 2 (`natDegree_roundSum_le`), and its values at 0 and
  at 1 are the two halves of the weighted sum before the round (`eval_roundSum_zero`,
  `eval_roundSum_one`).
* `subtree` is a node of a product tree over a table of leaves: the product of the leaves below
  it (`subtree_eq_prod`).

Nothing here is about the verifier. `PQZcash/Hinoki/Soundness/ProductTree.lean` says what is
proved with it.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open _root_.Polynomial

variable {R : Type*} [CommRing R]

/-! ## The extension of a table -/

/-- The multilinear extension of a table at a point, which is given with its last coordinate
first: the last coordinate `y` joins the half of the table whose top bit is clear, with the
weight `1 + y`, and the half whose top bit is set, with the weight `y`. -/
def extension : (ℕ → R) → List R → R
  | table, [] => table 0
  | table, y :: ys =>
    (1 + y) * extension table ys + y * extension (fun i => table (i + 2 ^ ys.length)) ys

/-- The extension is linear in the table. -/
theorem extension_linear (a b : R) (t u : ℕ → R) :
    ∀ ys : List R,
      extension (fun i => a * t i + b * u i) ys = a * extension t ys + b * extension u ys
  | [] => rfl
  | y :: ys => by
    simp only [extension]
    rw [extension_linear a b t u ys,
      extension_linear a b (fun i => t (i + 2 ^ ys.length)) (fun i => u (i + 2 ^ ys.length)) ys]
    ring

/-- A table of `2 ^ (n + 1)` entries with its last coordinate bound to `x`: a table of `2 ^ n`
entries. -/
def bindTop (x : R) (n : ℕ) (table : ℕ → R) : ℕ → R :=
  fun i => (1 + x) * table i + x * table (i + 2 ^ n)

/-- The extension at a point is the extension, at the other coordinates, of the table with its
last coordinate bound. -/
theorem extension_cons (table : ℕ → R) (x : R) (xs : List R) :
    extension table (x :: xs) = extension (bindTop x xs.length table) xs := by
  rw [extension]
  unfold bindTop
  rw [extension_linear]

/-- Binding the last coordinate to 0 leaves the half of the table whose top bit is clear. -/
theorem bindTop_zero (n : ℕ) (table : ℕ → R) : bindTop 0 n table = table := by
  funext i
  simp [bindTop]

/-- Binding the last coordinate to 1 leaves the half of the table whose top bit is set, in
characteristic two. -/
theorem bindTop_one [CharP R 2] (n : ℕ) (table : ℕ → R) :
    bindTop 1 n table = fun i => table (i + 2 ^ n) := by
  funext i
  simp [bindTop, CharTwo.add_self_eq_zero]

/-- The extension of a table of ones is one, in characteristic two: the weights of the entries
sum to one. -/
theorem extension_one [CharP R 2] : ∀ ys : List R, extension (fun _ => (1 : R)) ys = 1
  | [] => rfl
  | y :: ys => by
    rw [extension, extension_one ys]
    linear_combination y * CharTwo.two_eq_zero (R := R)

/-! ## The weighted sum of the products of two tables -/

/-- The sum, over the entries of two tables, of the product of the two entries with the weight
of their place at a point, which is given with its last coordinate first. -/
def weighted : (ℕ → R) → (ℕ → R) → List R → R
  | left, right, [] => left 0 * right 0
  | left, right, y :: ys =>
    (1 + y) * weighted left right ys
      + y * weighted (fun i => left (i + 2 ^ ys.length)) (fun i => right (i + 2 ^ ys.length)) ys

/-- The weighted sum of the products of two tables is the extension of the table of the
products. -/
theorem weighted_eq_extension {left right table : ℕ → R} :
    ∀ {ys : List R}, (∀ i < 2 ^ ys.length, table i = left i * right i) →
      weighted left right ys = extension table ys
  | [], h => (h 0 (by simp)).symm
  | y :: ys, h => by
    have hlow : ∀ i < 2 ^ ys.length, table i = left i * right i := fun i hi =>
      h i (by rw [List.length_cons, pow_succ]; omega)
    have hhigh : ∀ i < 2 ^ ys.length,
        table (i + 2 ^ ys.length) = left (i + 2 ^ ys.length) * right (i + 2 ^ ys.length) :=
      fun i hi => h _ (by rw [List.length_cons, pow_succ]; omega)
    rw [weighted, extension, weighted_eq_extension hlow, weighted_eq_extension hhigh]

/-- A homomorphism of rings takes the weighted sum to the weighted sum of the images. -/
theorem map_weighted {S : Type*} [CommRing S] (f : R →+* S) (left right : ℕ → R) :
    ∀ ys : List R,
      f (weighted left right ys)
        = weighted (fun i => f (left i)) (fun i => f (right i)) (ys.map f)
  | [] => by simp [weighted]
  | y :: ys => by
    simp only [weighted, List.map_cons, List.length_map, map_add, map_mul, map_one]
    rw [map_weighted f left right ys,
      map_weighted f (fun i => left (i + 2 ^ ys.length)) (fun i => right (i + 2 ^ ys.length)) ys]

/-! ## The polynomial of a round -/

/-- **The polynomial of a round**, for two tables and the coordinates `ys` that are left after
the one that the round binds: the weighted sum of the two tables with that coordinate bound to
the variable. -/
noncomputable def roundSum (left right : ℕ → R) (ys : List R) : R[X] :=
  weighted (fun i => C (left i) + X * C (left i + left (i + 2 ^ ys.length)))
    (fun i => C (right i) + X * C (right i + right (i + 2 ^ ys.length))) (ys.map C)

/-- The value of a round's polynomial at `x` is the weighted sum of the two tables with their
last coordinate bound to `x`. -/
theorem eval_roundSum (left right : ℕ → R) (ys : List R) (x : R) :
    (roundSum left right ys).eval x
      = weighted (bindTop x ys.length left) (bindTop x ys.length right) ys := by
  have h := map_weighted (evalRingHom x)
    (fun i => C (left i) + X * C (left i + left (i + 2 ^ ys.length)))
    (fun i => C (right i) + X * C (right i + right (i + 2 ^ ys.length))) (ys.map C)
  have hmap : (ys.map C).map (evalRingHom x) = ys := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ys]
    exact List.map_congr_left fun y _ => by simp
  have htable : ∀ t : ℕ → R,
      (fun i => evalRingHom x (C (t i) + X * C (t i + t (i + 2 ^ ys.length))))
        = bindTop x ys.length t := by
    intro t
    funext i
    simp only [coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, bindTop]
    ring
  rw [hmap, htable, htable] at h
  exact h

/-- A weighted sum of products of two tables of polynomials of degree at most 1, at a point of
constants, has degree at most 2. -/
theorem natDegree_weighted_le :
    ∀ (ys : List R) {left right : ℕ → R[X]}, (∀ i, (left i).natDegree ≤ 1) →
      (∀ i, (right i).natDegree ≤ 1) → (weighted left right (ys.map C)).natDegree ≤ 2
  | [], left, right, hleft, hright =>
    natDegree_mul_le.trans (add_le_add (hleft 0) (hright 0))
  | y :: ys, left, right, hleft, hright => by
    rw [List.map_cons, weighted, ← C_1, ← C_add]
    exact natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (natDegree_weighted_le ys hleft hright))
      ((natDegree_C_mul_le _ _).trans
        (natDegree_weighted_le ys (fun i => hleft _) (fun i => hright _)))

/-- **The polynomial of a round has degree at most 2.** -/
theorem natDegree_roundSum_le (left right : ℕ → R) (ys : List R) :
    (roundSum left right ys).natDegree ≤ 2 := by
  have hlinear : ∀ a b : R, (C a + X * C b).natDegree ≤ 1 := fun a b =>
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simpa using natDegree_X_le (R := R)))
  exact natDegree_weighted_le ys (fun i => hlinear _ _) (fun i => hlinear _ _)

/-- The value at 0 of a round's polynomial is the weighted sum of the halves of the two tables
whose top bit is clear. -/
theorem eval_roundSum_zero (left right : ℕ → R) (ys : List R) :
    (roundSum left right ys).eval 0 = weighted left right ys := by
  rw [eval_roundSum, bindTop_zero, bindTop_zero]

/-- The value at 1 of a round's polynomial is the weighted sum of the halves of the two tables
whose top bit is set, in characteristic two. -/
theorem eval_roundSum_one [CharP R 2] (left right : ℕ → R) (ys : List R) :
    (roundSum left right ys).eval 1
      = weighted (fun i => left (i + 2 ^ ys.length)) (fun i => right (i + 2 ^ ys.length)) ys := by
  rw [eval_roundSum, bindTop_one, bindTop_one]

/-! ## A product tree -/

/-- **A node of a product tree** over a table of leaves. The node at the place `i` of the layer
of `2 ^ n` nodes, with `height` layers below it, is the product of its two children, which are
at the places `i` and `i + 2 ^ n` of the layer below. With no layer below it is the leaf `i`. -/
def subtree (leaves : ℕ → R) : ℕ → ℕ → ℕ → R
  | 0, _, i => leaves i
  | height + 1, n, i =>
    subtree leaves height (n + 1) i * subtree leaves height (n + 1) (i + 2 ^ n)

/-- A product over the first `2 m` numbers is the product over the first `m` of the two terms at
`2 k` and `2 k + 1`. -/
theorem prod_range_two_mul (f : ℕ → R) (m : ℕ) :
    ∏ k ∈ Finset.range (2 * m), f k = ∏ k ∈ Finset.range m, f (2 * k) * f (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

/-- **A node is the product of the leaves below it**: with `height` layers below it, the node
at the place `i` of the layer of `2 ^ n` nodes is the product of the `2 ^ height` leaves at the
places `i + 2 ^ n * k`. -/
theorem subtree_eq_prod (leaves : ℕ → R) :
    ∀ height n i : ℕ,
      subtree leaves height n i = ∏ k ∈ Finset.range (2 ^ height), leaves (i + 2 ^ n * k)
  | 0, n, i => by simp [subtree]
  | height + 1, n, i => by
    rw [subtree, subtree_eq_prod leaves height (n + 1) i,
      subtree_eq_prod leaves height (n + 1) (i + 2 ^ n),
      show 2 ^ (height + 1) = 2 * 2 ^ height from pow_succ' 2 height, prod_range_two_mul,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show i + 2 ^ n * (2 * k) = i + 2 ^ (n + 1) * k by ring,
      show i + 2 ^ n * (2 * k + 1) = i + 2 ^ n + 2 ^ (n + 1) * k by ring]

end PQZcash.Hinoki.Bitz.ProductTree

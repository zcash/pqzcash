module

public import PQZcash.Hinoki.ZK.ProductTree

@[expose] public section

/-!
# A table model of the binary gates

The binary gate reduction of `proof/reductions/binary_sumcheck.rs`, `masked_circuit`, proves all
gates of the binary circuit with one sumcheck over the products of the circuit, and then projects
its claim onto the committed bits. `ClaimLocal.lean` assumes two facts about the honest prover's
clear values here: the two terminals multiply to the clear claim (`GateProduct`), and the claim
plus a public constant is a weighted sum of the committed bits (`GateProjection`). This file has
the algebra from which both follow. The source is `zakura-core/common` at `aebabca8`.

## The circuit

`Circuit` holds what the reduction reads of the relation. A gate is the equation
`output + linear = left * right` in the field with two elements, where the product is absent for
a gate without one. Each side is an affine form in the committed bits (`Checks.Form`):

* `linear g` is the output of gate `g` plus its linear part (`binary_sumcheck.rs:882-890`);
* `left i`, `right i` are the two operands of product `i`, and `gateOf i` is its gate
  (`binary_sumcheck.rs:891-909`);
* `binding k` is a cell binding: a bit plus the bit or the constant it is bound to
  (`binary_sumcheck.rs:643-680`, `:942`).

`Circuit.Holds` says that the committed bits satisfy every gate and every binding.

## The sumcheck

The gates are batched with the weights `w` of the gate point. The prover's tables are
`leftTable`, the left operand of each product, and `rightTable w`, the right operand times the
weight of its gate (`ProductSource::pair`, `binary_sumcheck.rs:172-182`). The initial claim is
their inner product `Checks.cubeSum` (`first_round`, `:184-198`, `:81-82`). A round sends
`Checks.roundCoeffs` of the folded tables and binds the lowest index bit
(`binary_sumcheck.rs:88-101`, `:272-294`), exactly as the opening sumcheck does. So the round
lemma is `Checks.binaryUpdate_cubeSum` of `OpeningSum.lean`, and the terminals are entry zero of
the two folded tables.

## The projection

`Circuit.form w r η bw` is the affine form of `binary_sumcheck.rs:812-943` for the gate weights
`w`, the point `r` of the rounds, the scalar `η` and the binding weights `bw`: the linear parts
with the gate weights, `η` times the left operands and `η²` times the weighted right operands
with the equality weights of `r`, and the bindings with their weights.

`Circuit.projection`: for bits that satisfy the circuit, the initial claim plus `η` times the left
terminal plus `η²` times the right terminal is the value of this form. Its coefficients are the
weights of the bits in the binary claim and its constant is `gateConst`.

## What is not here

* A prover or a schedule: see `ClaimTables.lean`.
* That the Rust computes these messages. It keeps the left bits packed for three rounds
  (`ProductTables`, `binary_sumcheck.rs:201-304`). The model takes the round coefficients of the
  full tables.
* The permutation of the products and the compact decoding (`binary_sumcheck.rs:48-77`), the
  derived wires (`:911-921`) and the map from circuit slots to bit addresses (`:923-940`). A
  `Form` is in the committed bits directly.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset

section Gates

variable {K : Type} [CommRing K]

/-- What the binary gate reduction reads of the circuit. Gates, products and bindings are
numbered from zero, and only the first `gates`, `products` and `bindings` of each are read. -/
structure Circuit (K : Type) where
  /-- The number of gates. -/
  gates : ℕ
  /-- The number of products. -/
  products : ℕ
  /-- The gate of each product. -/
  gateOf : ℕ → ℕ
  /-- The output plus the linear part of each gate. -/
  linear : ℕ → Form K
  /-- The left operand of each product. -/
  left : ℕ → Form K
  /-- The right operand of each product. -/
  right : ℕ → Form K
  /-- The number of cell bindings. -/
  bindings : ℕ
  /-- Each cell binding, as a form that must vanish. -/
  binding : ℕ → Form K

namespace Circuit

variable (c : Circuit K)

/-- The product of the two operands of product `i`, if its gate is `g`, and zero otherwise. -/
def productAt (B : ℕ) (bits : ℕ → K) (g i : ℕ) : K :=
  if c.gateOf i = g then (c.left i).eval B bits * (c.right i).eval B bits else 0

/-- The committed bits satisfy the circuit: the linear part of each gate is the sum of the
products of that gate, and each binding vanishes. -/
structure Holds (B : ℕ) (bits : ℕ → K) : Prop where
  /-- Each gate. -/
  gate : ∀ g < c.gates,
    (c.linear g).eval B bits = ∑ i ∈ range c.products, c.productAt B bits g i
  /-- Each binding. -/
  binding : ∀ k < c.bindings, (c.binding k).eval B bits = 0

/-- The shape of the circuit fits `m` rounds: the gate of each product is a gate, and there are
at most `2 ^ m` products. -/
structure WellFormed (m : ℕ) : Prop where
  /-- The gate of each product is a gate. -/
  gateOf_lt : ∀ i < c.products, c.gateOf i < c.gates
  /-- The products fit the rounds. -/
  products_le : c.products ≤ 2 ^ m

/-- The prover's left table: the left operand of each product, and zero beyond the products
(`binary_sumcheck.rs:172-182`). -/
def leftTable (B : ℕ) (bits : ℕ → K) : ℕ → K :=
  fun i => if i < c.products then (c.left i).eval B bits else 0

/-- The prover's right table for the gate weights `w`: the right operand of each product times
the weight of its gate (`binary_sumcheck.rs:177-179`). -/
def rightTable (w : ℕ → K) (B : ℕ) (bits : ℕ → K) : ℕ → K :=
  fun i => if i < c.products then w (c.gateOf i) * (c.right i).eval B bits else 0

/-- The weight of the right operand of product `i` in the projection: the equality weight of the
point times the weight of its gate. -/
def rightWeight (w : ℕ → K) (r : List K) : ℕ → K :=
  fun i => eqAt r i * w (c.gateOf i)

/-- The projected claim of the binary gates as an affine form in the committed bits
(`binary_sumcheck.rs:812-943`), for the gate weights `w`, the point `r` of the
rounds, the scalar `η` and the binding weights `bw`. -/
def form (w : ℕ → K) (r : List K) (η : K) (bw : ℕ → K) : Form K :=
  (((combine c.gates w c.linear).add ((combine c.products (eqAt r) c.left).smul η)).add
    ((combine c.products (c.rightWeight w r) c.right).smul (η * η))).add
      (combine c.bindings bw c.binding)

variable {c}

/-- A sum over `2 ^ m` entries of a table that vanishes beyond the products. -/
theorem sum_products {m : ℕ} (hw : c.WellFormed m) (f : ℕ → K) :
    ∑ i ∈ range (2 ^ m), (if i < c.products then f i else 0) = ∑ i ∈ range c.products, f i := by
  rw [← sum_range_eq_of_vanish (N := c.products) (N' := 2 ^ m)
    (f := fun i => if i < c.products then f i else 0)
    (fun i hi => by simp only [Nat.not_lt.mpr hi, ↓reduceIte])
    (fun i hi => by simp only [Nat.not_lt.mpr (hw.products_le.trans hi), ↓reduceIte])]
  exact sum_congr rfl fun i hi => by simp only [mem_range.mp hi, ↓reduceIte]

/-- The initial claim is the batched products. The inner product of the two tables is the sum
over the products of the two operands with the weight of the gate (`binary_sumcheck.rs:184-198`,
`:81-82`). -/
theorem cubeSum_tables {m : ℕ} (hw : c.WellFormed m) (w : ℕ → K) (B : ℕ) (bits : ℕ → K) :
    cubeSum m (c.leftTable B bits) (c.rightTable w B bits) =
      ∑ i ∈ range c.products,
        w (c.gateOf i) * ((c.left i).eval B bits * (c.right i).eval B bits) := by
  rw [← sum_products hw, cubeSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [leftTable, rightTable]
  split_ifs
  · ring
  · rw [zero_mul]

/-- The batched linear parts of the gates are the batched products, for bits that satisfy the
circuit. -/
theorem sum_linear {m : ℕ} (hw : c.WellFormed m) {B : ℕ} {bits : ℕ → K} (h : c.Holds B bits)
    (w : ℕ → K) :
    ∑ g ∈ range c.gates, w g * (c.linear g).eval B bits =
      ∑ i ∈ range c.products,
        w (c.gateOf i) * ((c.left i).eval B bits * (c.right i).eval B bits) := by
  have h1 : ∑ g ∈ range c.gates, w g * (c.linear g).eval B bits =
      ∑ g ∈ range c.gates, ∑ i ∈ range c.products, w g * c.productAt B bits g i :=
    sum_congr rfl fun g hg => by rw [h.gate g (mem_range.mp hg), mul_sum]
  rw [h1, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single (c.gateOf i)]
  · simp only [productAt, ↓reduceIte]
  · intro g _ hg
    simp only [productAt, Ne.symm hg, ↓reduceIte, mul_zero]
  · intro hmem
    exact absurd (mem_range.mpr (hw.gateOf_lt i (mem_range.mp hi))) hmem

/-- **The projection of the binary gates.** Let the bits satisfy the circuit, and let the point
`r` have one coordinate for each round. Then the initial claim, plus `η` times the left terminal,
plus `η²` times the right terminal, is the value of `c.form w r η bw` on the bits. The terminals
are entry zero of the two tables folded by `r` (`binary_sumcheck.rs:103-118`, `:296-303`). -/
theorem projection {r : List K} (hw : c.WellFormed r.length) {B : ℕ} {bits : ℕ → K}
    (h : c.Holds B bits) (w : ℕ → K) (η : K) (bw : ℕ → K) :
    cubeSum r.length (c.leftTable B bits) (c.rightTable w B bits) +
        η * foldAll r (c.leftTable B bits) 0 + η * η * foldAll r (c.rightTable w B bits) 0 =
      (c.form w r η bw).eval B bits := by
  have hL : foldAll r (c.leftTable B bits) 0 =
      ∑ i ∈ range c.products, eqAt r i * (c.left i).eval B bits := by
    rw [foldAll_zero, ← sum_products hw]
    refine sum_congr rfl fun i _ => ?_
    simp only [leftTable, mul_ite, mul_zero]
  have hR : foldAll r (c.rightTable w B bits) 0 =
      ∑ i ∈ range c.products, c.rightWeight w r i * (c.right i).eval B bits := by
    rw [foldAll_zero, ← sum_products hw]
    refine sum_congr rfl fun i _ => ?_
    simp only [rightTable, rightWeight, mul_ite, mul_zero, mul_assoc]
  have hB : ∑ k ∈ range c.bindings, bw k * (c.binding k).eval B bits = 0 :=
    sum_eq_zero fun k hk => by rw [h.binding k (mem_range.mp hk), mul_zero]
  rw [form, Form.eval_add, Form.eval_add, Form.eval_add, Form.eval_smul, Form.eval_smul,
    eval_combine, eval_combine, eval_combine, eval_combine, hB, add_zero, sum_linear hw h,
    cubeSum_tables hw, hL, hR]

end Circuit

end Gates

end PQZcash.Hinoki.ZK.Checks

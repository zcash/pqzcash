module
public import PQZcash.Hinoki.Spec.Keygen.Relation

@[expose] public section

/-!
# The rows of the field sumcheck, from a relation record

`Relation.groupRows` counts the groups and the rows of the field sumcheck of a record. This
file lists the rows themselves, as data, in the order in which `PallasRun.readGates` and
`PallasRun.readExtra` push them:

* `Relation.bitRuns R`: the bit products in runs of one right operand. Each run is one row.
* `Relation.GateRow`: a row is a product, a run of bit products, or one of the 64 table rows
  of a selection row.
* `Relation.gateGroups R`: for each group its degree and its rows. The groups of the runs of
  products come first; the first of them also has the rows of the bit products, after its
  products. Then one group of degree 3 for each selection, with 64 rows for each of its rows.
* `Relation.gateShape R`: the degree and the number of rows of each group. It is compared
  with `Relation.groupRows` by the checker, and proved equal to it in
  `ZK/RelationGateExtra.lean`.
* `Relation.bitRowsOk R`: if there are bit products, the first run of products exists and has
  degree 2. `PallasRun.readExtra` rejects a key without this.
* `Relation.extraBits R`: every slot that the optional section names has width 1.
* `Relation.subsetsOk R`, `Relation.unitOk R`: every entry of a side of a selection row at a
  mask with more than one bit is defined by a bit product as the product of two entries of
  smaller masks, and entry 0 of every side is a slot that an equation fixes to one.

## What is not claimed

These are definitions and executable tests. That the rows are the ones the Rust prover forms
is by reading `PallasRun.readExtra` and the Rust (`pallas_gate_sumcheck/mod.rs`,
`lookup_selection.rs`), not by a theorem. Where the Rust differs: when there are bit products
and the first run of products does not have degree 2, the Rust inserts a new first group of
degree 2 for them; `groupRows` and `gateGroups` do not, and `bitRowsOk` excludes the case.
`extraBits`, `subsetsOk` and `unitOk` are used by no theorem about the gate: the gate sum
(`RelationModel.gateSum_gateOfExtra`) needs none of them. They are three conditions under
which the tables that `PallasRun.readExtra` builds agree with the rows of this file on a
witness of the equations; that agreement is not proved. `Relation.tableDiff`
(`RelationGateEval.lean`) evaluates it on one run.
-/

namespace PQZcash.Hinoki.Spec

namespace Relation

/-- The bit products in runs of one right operand, in the order of the section. Each run is
one row of the first group (`PallasRun.readExtra` starts a new row when the right operand
changes; the Rust uses `chunk_by` on the right operand). -/
def bitRuns (R : Relation) : List (List BitProduct) :=
  R.bitProducts.toList.splitBy fun a b => a.right == b.right

/-- A row of the field sumcheck. -/
inductive GateRow where
  /-- The row of a product. -/
  | product (P : Product)
  /-- The row of a run of bit products with one right operand. -/
  | bits (run : List BitProduct)
  /-- Row `j` of the 64 table rows of a selection row. -/
  | select (table : Array Nat) (row : SelectionRow) (j : Nat)

/-- The groups of the field sumcheck: the degree and the rows of each. -/
def gateGroups (R : Relation) : List (Nat × List GateRow) :=
  (match R.runs with
    | [] => []
    | run :: rest =>
      ((run.head?.map (·.factors.size)).getD 0,
          run.map GateRow.product ++ R.bitRuns.map GateRow.bits) ::
        rest.map fun run => ((run.head?.map (·.factors.size)).getD 0, run.map GateRow.product)) ++
    R.selections.toList.map fun s =>
      (3, s.rows.toList.flatMap fun row => (List.range 64).map (GateRow.select s.table row))

/-- The degree and the number of rows of each group of `gateGroups`. -/
def gateShape (R : Relation) : List (Nat × Nat) := R.gateGroups.map fun g => (g.1, g.2.length)

/-- If there are bit products, the first run of products exists and every product of it has
two factors. -/
def bitRowsOk (R : Relation) : Bool :=
  R.bitProducts.isEmpty || match R.runs with
    | run :: _ => run.all fun P => P.factors.size == 2
    | [] => false

/-- The width of slot `s`, zero for a slot that does not exist. -/
def slotWidth (R : Relation) (s : Nat) : Nat := ((R.slots[s]?).map (·.width)).getD 0

/-- Every slot that a bit product or a selection row names has width 1. Such a slot has the
value 0 or 1 on every grid. -/
def extraBits (R : Relation) : Bool :=
  (R.bitProducts.all fun b =>
    R.slotWidth b.out == 1 && R.slotWidth b.left == 1 && R.slotWidth b.right == 1) &&
  R.selections.all fun s => s.rows.all fun r =>
    (r.low ++ r.mid ++ r.high).all fun o => o.all fun x => R.slotWidth x == 1

/-! ## The subset monomials of the selection rows

The two tests below are about the entries of the sides of the selection rows. With
`extraBits` they are what makes the tables of the prover, which `PallasRun.readExtra` builds
from entry 0 and the single-bit entries of a side, agree with the rows above, which use every
entry. No theorem uses them: they are premises of the proposition
`RelationModel.ExtraTablesFromSpec`, which is open for a record with bit products or
selections and proved for a record with neither. -/

/-- For each equation, the number of terms that the products, the public cells, the bit
products and the selection rows add to it. An index outside the equations is not counted. -/
def equationLoad (R : Relation) : Array Nat :=
  let bump (acc : Array Nat) (i : Nat) : Array Nat := acc.modify i (· + 1)
  let acc := R.products.foldl (fun acc P => bump acc P.eq) (Array.replicate R.equations.size 0)
  let acc := R.publics.foldl (fun acc c => bump acc c.eq) acc
  let acc := R.bitProducts.foldl (fun acc b => bump acc b.eq) acc
  R.selections.foldl (fun acc s =>
    s.rows.foldl (fun acc r => bump (bump acc r.eq) (r.eq + 1)) acc) acc

/-- Coefficient `i` of the coefficient table, reduced modulo the field. -/
def coeffMod (R : Relation) (i : Nat) : Nat := R.coeffs.getD i 0 % FieldRelation.modulus

/-- For each slot, whether an equation of the record fixes it to one: an equation that gets
no term from a product, a public cell, a bit product or a selection row, whose linear part is
one term `a * slot` with `a` nonzero, and whose constant `c` has `c + a = 0` in the field. -/
def fixedOne (R : Relation) : Array Bool :=
  let load := R.equationLoad
  (List.range R.equations.size).foldl (fun acc i =>
    let q := R.equations.getD i default
    let t := q.linear.getD 0 default
    if load.getD i 1 == 0 && q.linear.size == 1 && R.coeffMod t.coeff != 0 &&
        (R.coeffMod q.constant + R.coeffMod t.coeff) % FieldRelation.modulus == 0 then
      acc.setIfInBounds t.slot true
    else acc) (Array.replicate R.slots.size false)

/-- For each slot, the operands of a bit product that defines it: a bit product with this
output that is the only term of its equation (no other product, public cell, bit product or
selection row, no linear part, constant zero). Of several such bit products the last one is
kept. -/
def productOf (R : Relation) : Array (Option (Nat × Nat)) :=
  let load := R.equationLoad
  R.bitProducts.foldl (fun acc b =>
    let q := R.equations.getD b.eq default
    if load.getD b.eq 0 == 1 && q.linear.size == 0 && R.coeffMod q.constant == 0 then
      acc.setIfInBounds b.out (some (b.left, b.right))
    else acc) (Array.replicate R.slots.size none)

/-- One side of a selection row with `bits` index bits: every entry at a mask with more than
one bit is a slot that `prods` defines as the product of the entry at the mask without its
lowest bit and the entry at its lowest bit, in either order. -/
def sideProducts (prods : Array (Option (Nat × Nat))) (bits : Nat)
    (side : Array (Option Nat)) : Bool :=
  (List.range (2 ^ bits)).all fun mask =>
    let rest := mask &&& (mask - 1)
    rest == 0 ||
      match side.getD mask none, side.getD rest none, side.getD (mask - rest) none with
      | some o, some a, some c =>
        let pr := prods.getD o none
        pr == some (a, c) || pr == some (c, a)
      | _, _, _ => false

/-- Every entry of a side of a selection row at a mask with more than one bit is defined by a
bit product of the record as the product of two entries of smaller masks (`sideProducts`,
`productOf`). With the equations of the record this makes each such entry the product of the
single-bit entries of its mask. -/
def subsetsOk (R : Relation) : Bool :=
  let prods := R.productOf
  R.selections.all fun s => s.rows.all fun r =>
    sideProducts prods 3 r.low && sideProducts prods 3 r.mid && sideProducts prods 4 r.high

/-- Entry 0 of every side of every selection row is a slot that an equation of the record
fixes to one (`fixedOne`). -/
def unitOk (R : Relation) : Bool :=
  let ones := R.fixedOne
  let one (side : Array (Option Nat)) : Bool := match side.getD 0 none with
    | some u => ones.getD u false
    | none => false
  R.selections.all fun s => s.rows.all fun r => one r.low && one r.mid && one r.high

end Relation

end PQZcash.Hinoki.Spec

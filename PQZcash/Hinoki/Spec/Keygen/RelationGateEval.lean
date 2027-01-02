module
public import PQZcash.Hinoki.Spec.Keygen.RelationGateRows
public import PQZcash.Hinoki.Spec.Keygen.RelationEval
public import PQZcash.Hinoki.Spec.Keygen.PallasTables

@[expose] public section

/-!
# The factors of the rows of the field sumcheck, evaluated from a relation record

`RelationGateRows.lean` lists the rows of the field sumcheck of a record as data
(`Relation.gateGroups`). This file evaluates a factor of a row on slot values, as an integer,
with the linear forms of the terminal claim: for a side of a selection row, inclusion and
exclusion on every entry of the side (`FieldRelation.indicators`).

* `Relation.rowValue`: factor `j` of a row, for weights `ws` of the equations and a
  coordinate mix `mix`. `RelationModel.rowValue_cast` (`ZK/RelationGateTables.lean`) proves
  that its cast to a ring in which the modulus is zero is `RelationModel.rowVal`, and
  `RelationModel.table_gateOfExtra_rowValue` that it is the entry of `Gate.table` of the
  gate `RelationModel.gateOfExtra`.
* `Relation.tableDiff`: compares these factors, row by row, with the tables that the prover
  of the specification builds (`PallasRun.readGates`, then `PallasRun.readExtra`), which for a
  side of a selection row read entry 0 and the single-bit entries only.

`hinoki-check tables` runs `tableDiff` on a capture. It is the executable test of the
proposition `RelationModel.ExtraTablesFromSpec`. No theorem is stated about the loop of
`tableDiff`; the theorems are about `rowValue`.
-/

namespace PQZcash.Hinoki.Spec

namespace Relation

/-- The table of a selection at the coordinate mix `mix`, as an integer: for row `i` of the
64 and the high index `h`, the first coordinate of the entry plus `mix` times the difference
of the second and the first. The difference is taken by adding the modulus first. -/
def mixedNat (table : Array Nat) (mix i h : Nat) : Nat :=
  table.getD (i * 32 + 0 + h) 0 +
    mix * (table.getD (i * 32 + 16 + h) 0 + FieldRelation.modulus -
      table.getD (i * 32 + 0 + h) 0 % FieldRelation.modulus)

/-- Factor `j` of a row of the field sumcheck on the slot values `vals`, as an integer, for
the weights `ws` of the equations and the coordinate mix `mix`. It is not reduced modulo the
field. `vals` must be below the modulus for the selection rows (`FieldRelation.indicators`
subtracts by adding the modulus first).

* The row of a product: the linear form of factor `j`, times the coefficient of the product
  and the weight of its equation on the last factor.
* The row of a run of bit products: the right operand of the run, then the sum of the left
  operands with the weights of their equations.
* Row `i` of a selection row: the indicator of the low side at `i % 8`, the indicator of the
  middle side at `i / 8`, and the sum over the high index of the mixed table times the
  indicator of the high side, times the sum of the weights of the two equations. -/
def rowValue (R : Relation) (ws : Array Nat) (mix : Nat) (vals : Array Nat) (row : GateRow)
    (j : Nat) : Nat :=
  match row with
  | .product P =>
    (if j + 1 = P.factors.size then R.coeffs.getD P.coeff 0 * ws.getD P.eq 0 else 1) *
      termsNat R.coeffs vals (P.factors.getD j #[])
  | .bits run =>
    if j = 0 then (run.head?.map fun b => vals.getD b.right 0).getD 0
    else if j = 1 then (run.map fun b => ws.getD b.eq 0 * vals.getD b.left 0).sum
    else 0
  | .select table r i =>
    if j = 0 then (FieldRelation.indicators 3 (sideNat vals r.low)).getD (i % 8) 0
    else if j = 1 then (FieldRelation.indicators 3 (sideNat vals r.mid)).getD (i / 8) 0
    else if j = 2 then
      let high := FieldRelation.indicators 4 (sideNat vals r.high)
      (ws.getD r.eq 0 + ws.getD (r.eq + 1) 0) *
        ((List.range 16).map fun h => mixedNat table mix i h * high.getD h 0).sum
    else 0

/-- Compare the tables `groups` of a batch of the prover of the specification with the
factors `rowValue` of the rows `Relation.gateGroups`, modulo the field: the number of groups,
the degree and the number of rows of each group, the number of factors of each row, and every
factor. It returns the number of factors compared, or a message for the first difference.
`vals` are slot values below the modulus.

It is the loop of `hinoki-check tables`; no theorem is stated about it. -/
def tableDiff (R : Relation) (ws : Array Nat) (mix : Nat) (vals : Array Nat)
    (groups : Array PallasRun.Group) : Except String Nat := do
  let gs := R.gateGroups.toArray
  unless groups.size == gs.size do
    throw s!"{groups.size} groups in the batch, {gs.size} in the gate"
  let mut count := 0
  for g in [:gs.size] do
    let (deg, rows) := gs.getD g (0, [])
    let batch := groups.getD g default
    unless batch.degree == deg && batch.rows.size == rows.length do
      throw s!"group {g}: degree {batch.degree} and {batch.rows.size} rows in the batch, \
        degree {deg} and {rows.length} rows in the gate"
    let mut i := 0
    for row in rows do
      let factors := batch.rows.getD i #[]
      unless factors.size == deg do
        throw s!"group {g}, row {i}: {factors.size} factors in the batch, degree {deg}"
      for j in [:deg] do
        unless factors.getD j 0 % FieldRelation.modulus ==
            R.rowValue ws mix vals row j % FieldRelation.modulus do
          throw s!"group {g}, row {i}, factor {j}: the batch and the gate differ"
        count := count + 1
      i := i + 1
  return count

end Relation

end PQZcash.Hinoki.Spec

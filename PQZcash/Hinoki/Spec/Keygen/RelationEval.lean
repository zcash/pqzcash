module
public import PQZcash.Hinoki.Spec.Keygen.Relation

@[expose] public section

/-!
# Evaluating a relation record on a grid

`Relation.lean` reads the compiled sections of a key into a record and evaluates nothing. This
file evaluates the record on a packed witness grid and the public cells of an instance.

* `Relation.gridBit grid a`: bit `a` of a packed grid (`SeparatedBindings.bitAt`).
* `Relation.publicCells R shape x`: the public cells of the instance `x`, by address. It calls
  `FieldRelation.readShape`, the reader that `FieldRelation.readFields` calls, and indexes its
  result as `readFields` does.
* `Relation.evalField R pub grid`: every Pallas equation of the record is zero modulo the Pallas
  base field, on the integers of the slot bits and the public cells `pub`. The bit products
  and the selections of the optional section are left out.
* `Relation.evalFieldExtra R pub grid`: the same with the bit products and the selections
  (`Relation.extraSums`), so every term that `FieldRelation.check` adds to an equation. For a
  record with no bit product and no selection it is `evalField`.
* `Relation.evalBinary R grid`: every gate and every binding of the record holds on the grid.
* `Relation.eval R pub grid`: both.

## What is and is not claimed

`ZK/RelationEval.lean` proves that `evalField` and `evalBinary` return `true` exactly when
`RelationModel.PallasHolds` and `RelationModel.BinaryHolds` hold, for every record. Nothing in
this file or that one relates the evaluator to `Spec.Satisfies`. That a grid accepted by
`FieldRelation.check` is accepted by `evalField` on the record that `parse` returns is proved
in `ZK/RelationSatisfiesField.lean`, for a record with no bit product and no selection; that
a grid accepted by `Binary.evaluate` is accepted by `evalBinary` is proved in
`ZK/RelationSatisfiesBinary.lean`, for every record that `parse` returns. Neither converse is
proved. The checker runs both on captures (`hinoki-check holds`); a run is an evaluation on
one capture.

For a record with bit products or selections (`R.plain = false`), `evalField` evaluates
equations that lack those terms, so it is not the field relation of the key; `evalFieldExtra`
has them. What a bit product and a selection add to an equation was read from
`FieldRelation.readExtra` and `FieldRelation.readSelection`. `evalFieldExtra` decides
`RelationModel.PallasHoldsExtra` (`evalFieldExtra_iff`) and accepts what the field check of
the specification accepts on the sections of the record (`evalFieldExtra_of_checkField`);
the checker also runs it next to the specification on captures. `evalBinary` leaves out what
`BinaryHolds` leaves out: the word additions and the comparison of the binary input wires
with the supplied inputs.
-/

namespace PQZcash.Hinoki.Spec

namespace Relation

/-- Bit `a` of a packed grid: bit `a % 8` of byte `a / 8`. -/
def gridBit (grid : ByteArray) (a : Nat) : Bool := SeparatedBindings.bitAt grid a == 1

/-- The integer of the `w` bits of the grid from bit `a`, lowest bit first. -/
def bitsNat (grid : ByteArray) : Nat → Nat → Nat
  | _, 0 => 0
  | a, w + 1 => (if gridBit grid a then 1 else 0) + 2 * bitsNat grid (a + 1) w

/-- The integer of each slot on the grid. It is not reduced modulo the field. -/
def slotValues (R : Relation) (grid : ByteArray) : Array Nat :=
  R.slots.map fun s => bitsNat grid s.bit s.width

/-- The public cells of the instance `x` with the instance shape `shape`, by the address that
the public cells of the record use: cell `c` is row `(c - R.advice) % R.rows` of instance
column `(c - R.advice) / R.rows`, and zero past the declared prefix of its column. The columns
are those that `FieldRelation.readShape` returns for `R.columns` columns of at most `R.rows`
rows, which is the call that `FieldRelation.readFields` makes. If `readShape` rejects the
instance, every cell is zero; `FieldRelation.check` rejects such an instance. -/
def publicCells (R : Relation) (shape x : ByteArray) : Nat → Nat :=
  match FieldRelation.readShape shape x R.columns R.rows with
  | .ok cols => fun c => (cols[(c - R.advice) / R.rows]!).getD ((c - R.advice) % R.rows) 0
  | .error _ => fun _ => 0

/-- How the public cells are read from the instance: when `FieldRelation.readShape` accepts
the instance and returns the columns `cols`, cell `c` is the entry of `cols` that
`FieldRelation.readFields` subtracts for a public cell with address `c`. -/
theorem publicCells_of_readShape {R : Relation} {shape x : ByteArray} {cols : Array (Array Nat)}
    (h : FieldRelation.readShape shape x R.columns R.rows = .ok cols) (c : Nat) :
    R.publicCells shape x c =
      (cols[(c - R.advice) / R.rows]!).getD ((c - R.advice) % R.rows) 0 := by
  unfold publicCells
  rw [h]

/-- The value of a linear form over the slots, as an integer: the sum of each coefficient times
its slot value. An index outside a table reads zero. -/
def termsNat (coeffs vals : Array Nat) (ts : Array Term) : Nat :=
  ts.foldl (fun acc t => acc + coeffs.getD t.coeff 0 * vals.getD t.slot 0) 0

/-- The value of a product, as an integer: its coefficient times the product of its factors. -/
def productNat (coeffs vals : Array Nat) (P : Product) : Nat :=
  coeffs.getD P.coeff 0 * P.factors.foldl (fun acc f => acc * termsNat coeffs vals f) 1

/-- Add `x` to entry `i` of an array of sums. An index outside the array changes nothing. -/
def addAt (acc : Array Nat) (i x : Nat) : Array Nat := acc.modify i (· + x)

/-- For each equation, the sum of its constant, its linear part and its products, as an
integer. -/
def fieldSums (R : Relation) (vals : Array Nat) : Array Nat :=
  R.products.foldl (fun acc P => addAt acc P.eq (productNat R.coeffs vals P))
    (R.equations.map fun e => R.coeffs.getD e.constant 0 + termsNat R.coeffs vals e.linear)

/-- For each equation, the sum of its public cells, as an integer. -/
def publicSums (R : Relation) (pub : Nat → Nat) : Array Nat :=
  R.publics.foldl (fun acc c => addAt acc c.eq (pub c.cell)) (Array.replicate R.equations.size 0)

/-- Every Pallas equation of the record holds on the grid, with the public cells `pub`: for
each equation, the sum of the constant, the linear part and the products equals the sum of the
public cells modulo the Pallas base field. The bit products and the selections of the optional
section are left out. -/
def evalField (R : Relation) (pub : Nat → Nat) (grid : ByteArray) : Bool :=
  let pos := R.fieldSums (R.slotValues grid)
  let neg := R.publicSums pub
  (List.range R.equations.size).all fun i =>
    pos.getD i 0 % FieldRelation.modulus == neg.getD i 0 % FieldRelation.modulus

/-! ## The optional section

`FieldRelation.readExtra` adds two kinds of terms to the equations.

* A bit product `(eq, out, left, right)` adds `left * right - out`, on slot values.
* A selection has a table of `64 * 2 * 16` field elements and rows. A row has an equation
  pair `eq`, `eq + 1` and three sides of 8, 8 and 16 entries, each entry a slot or absent.
  `FieldRelation.indicators` applies inclusion and exclusion to the entries of a side. With
  the results `low`, `mid`, `high`, the row adds to equation `eq` the sum over `j < 64` and
  `h < 16` of `low[j % 8] * mid[j / 8] * high[h] * table[32 * j + h]`, and to equation
  `eq + 1` the same with `table[32 * j + 16 + h]`.

What the entries of a side are is not fixed by the reader: it takes any slots. In the relation
that the Rust compiles, entry `m` of a side is the subset monomial of its index bits, the
product of the bits in the mask `m`, and entry 0 is the constant one, or an enable flag on the
low side of a tagged lookup, which then multiplies every entry of that side. When entry 0 is
one, the entries are these products and the bits are 0 or 1, inclusion and exclusion gives
the indicator of each exact assignment of the bits, and the row adds the two coordinates of
the table entry that the ten bits select. Nothing in this file says that the entries have
these values; that is a property of the compiled relation, which constrains them by other
equations of the record. `Relation.extraBits`, `Relation.subsetsOk` and `Relation.unitOk`
(`RelationGateRows.lean`) are executable tests of the record for it.

The definitions below follow the two readers term by term, on slot values reduced modulo the
field (as `FieldRelation.readSlots` returns them). -/

/-- The entries of one side of a selection row: the value of the slot, zero for an absent
entry. -/
def sideNat (vals : Array Nat) (side : Array (Option Nat)) : Array Nat :=
  side.map fun o =>
    match o with
    | none => 0
    | some s => vals.getD s 0

/-- One coordinate of what a selection row adds: the sum over `j < 64` and `h < 16` of
`low[j % 8] * mid[j / 8] * high[h] * table[32 * j + off + h]`, with the products of the
indicators reduced modulo the field as `FieldRelation.readSelection` reduces them. `off` is 0
for the first equation of the pair and 16 for the second. -/
def selectionSum (table low mid high : Array Nat) (off : Nat) : Nat :=
  (List.range 64).foldl (fun acc j =>
    (List.range 16).foldl (fun acc h =>
      acc + low.getD (j % 8) 0 * mid.getD (j / 8) 0 % FieldRelation.modulus * high.getD h 0 %
        FieldRelation.modulus * table.getD (j * 32 + off + h) 0) acc) 0

/-- Add what one selection row adds to its two equations. -/
def addRow (table vals : Array Nat) (acc : Array Nat) (row : SelectionRow) : Array Nat :=
  let low := FieldRelation.indicators 3 (sideNat vals row.low)
  let mid := FieldRelation.indicators 3 (sideNat vals row.mid)
  let high := FieldRelation.indicators 4 (sideNat vals row.high)
  addAt (addAt acc row.eq (selectionSum table low mid high 0)) (row.eq + 1)
    (selectionSum table low mid high 16)

/-- Add the bit products and the selections of the record to the sums `acc` of the equations.
`vals` are slot values below the modulus. A bit product adds `left * right + modulus - out`. -/
def extraSums (R : Relation) (vals : Array Nat) (acc : Array Nat) : Array Nat :=
  let acc := R.bitProducts.foldl (fun acc b =>
    addAt acc b.eq (vals.getD b.left 0 * vals.getD b.right 0 + FieldRelation.modulus -
      vals.getD b.out 0)) acc
  R.selections.foldl (fun acc s => s.rows.foldl (addRow s.table vals) acc) acc

/-- Every Pallas equation of the record holds on the grid, with the public cells `pub` and
with the bit products and the selections of the optional section: for each equation, the sum
of the constant, the linear part, the products, the bit products and the selection rows
equals the sum of the public cells modulo the Pallas base field.

This is the evaluator for a record with an optional section (join-split).
`RelationModel.evalFieldExtra_iff` relates it to the model statement `PallasHoldsExtra`, and
`RelationModel.evalFieldExtra_of_checkField` to the specification, in one direction; see the
module documentation. -/
def evalFieldExtra (R : Relation) (pub : Nat → Nat) (grid : ByteArray) : Bool :=
  let vals := R.slotValues grid
  let pos := R.extraSums (vals.map (· % FieldRelation.modulus)) (R.fieldSums vals)
  let neg := R.publicSums pub
  (List.range R.equations.size).all fun i =>
    pos.getD i 0 % FieldRelation.modulus == neg.getD i 0 % FieldRelation.modulus

/-- The first equation that does not hold in `evalFieldExtra`, if there is one. It is a
diagnostic for the checker, which prints it next to the equation that
`FieldRelation.check` reports; no theorem is stated about it. -/
def extraFailure (R : Relation) (pub : Nat → Nat) (grid : ByteArray) : Option Nat :=
  let vals := R.slotValues grid
  let pos := R.extraSums (vals.map (· % FieldRelation.modulus)) (R.fieldSums vals)
  let neg := R.publicSums pub
  (List.range R.equations.size).find? fun i =>
    pos.getD i 0 % FieldRelation.modulus != neg.getD i 0 % FieldRelation.modulus

/-- The value of a wire on the grid: the grid bit of a logical wire, or the value `aux[j]` of
derived wire `j`. -/
def wireBit (R : Relation) (grid : ByteArray) (aux : Array Bool) : Wire → Bool
  | .grid i => gridBit grid (R.address.getD i 0)
  | .derived j => aux.getD j false

/-- The value of a binary form on the grid: the exclusive or of its constant and its wires. -/
def formBit (R : Relation) (grid : ByteArray) (aux : Array Bool) (f : Form) : Bool :=
  f.wires.foldl (fun acc w => acc ^^ wireBit R grid aux w) f.const

/-- The values of the derived wires on the grid, each from the earlier ones. -/
def derivedBits (R : Relation) (grid : ByteArray) : Array Bool :=
  R.derived.foldl (fun aux f => aux.push (formBit R grid aux f)) #[]

/-- The gate holds on the grid: its output wire is its affine part, exclusive or the
conjunction of the two operands of its product if it has one. -/
def gateOk (R : Relation) (grid : ByteArray) (aux : Array Bool) (g : Gate) : Bool :=
  gridBit grid (R.address.getD g.output 0) ==
    (formBit R grid aux g.linear ^^
      match g.product with
      | none => false
      | some f => formBit R grid aux f.left && formBit R grid aux f.right)

/-- The binding holds on the grid: wire `j` of the binding is bit `j` of the cell, or zero
beyond the width of the cell, or bit `j` of the constant. -/
def bindingOk (R : Relation) (grid : ByteArray) (B : Binding) : Bool :=
  (List.range B.width).all fun j =>
    gridBit grid (R.address.getD (B.start + j) 0) ==
      match B.source with
      | .cell bit width => decide (j < width) && gridBit grid (bit + j)
      | .constant v => v.testBit j

/-- Every gate and every binding of the record holds on the grid. The word additions and the
binary inputs are not read. -/
def evalBinary (R : Relation) (grid : ByteArray) : Bool :=
  let aux := R.derivedBits grid
  R.gates.all (gateOk R grid aux) && R.bindings.all (bindingOk R grid)

/-- The equations, the gates and the bindings of the record hold on the grid, with the public
cells `pub`. -/
def eval (R : Relation) (pub : Nat → Nat) (grid : ByteArray) : Bool :=
  R.evalField pub grid && R.evalBinary grid

end Relation

end PQZcash.Hinoki.Spec

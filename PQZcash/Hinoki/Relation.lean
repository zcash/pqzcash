module

public import CompElliptic.Fields.Pasta
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# The compiled circuit

A Hinoki key holds a compiled circuit: halo2's `Relation`, which key generation compiles a Halo 2
circuit into. `Relation` here is what the circuit digest hashes of it, part for part
(`relation_input` in `halo2_proofs/src/plonk/hinoki/proof/keygen.rs`), and
`PQZcash/Hinoki/Relation/Bytes.lean` reads it from those bytes.

The Pallas side is held in full: the slots, the linear equations over them, the products of
linear forms, the public cells, the bit products and the point selections. The binary circuit is
most of a key, 273 MB of the Recovery key's 292, and it is kept as its bytes with the numbers that
were counted in it. The stage of the verifier that checks it will read them.

## What the verifier takes from it

* `Relation.acceptsInstance` is the verifier's first stage: it refuses public inputs that the key
  does not take (`writeups/PIOP.md`, "Witness commitment": "The verifier rejects an instance that
  the key does not accept").
* `Relation.compactWork` says whether the proofs of work of the two reductions carry their nonces
  in two bytes.
* The layouts that fix the lengths of the parts of a proof are derived from it in
  `PQZcash/Hinoki/Layout.lean`.

The specification gives no layout of the compiled circuit. So these follow the Rust alone:
`accepts_instance` in `halo2_proofs/src/plonk/hinoki/circuit/relation/mod.rs` and
`InstanceShape::accepts` in `halo2_proofs/src/plonk/hinoki/instance.rs`.
-/

namespace PQZcash.Hinoki

open CompElliptic.Fields.Pasta

/-- The number of rounds of a sumcheck over `n` terms: the least `k` with `n ≤ 2 ^ k`, and 0 for
no term (`arity` in `halo2_proofs/src/plonk/hinoki/proof/reductions/sumcheck.rs`). -/
def arity (n : ℕ) : ℕ := (n - 1).size

/-- `arity n` rounds are enough for `n` terms. -/
theorem le_two_pow_arity (n : ℕ) : n ≤ 2 ^ arity n := by
  have h := Nat.lt_size_self (n - 1)
  unfold arity
  omega

namespace Relation

/-- A range of witness bits that holds one value (`Slot`). -/
structure Slot where
  /-- The first bit. -/
  bit : ℕ
  /-- The number of bits. -/
  width : ℕ
  deriving DecidableEq

/-- A term of a linear form: a slot, by its index, with a coefficient. -/
structure Term where
  /-- The index of the slot. -/
  slot : ℕ
  /-- The coefficient of the slot's value. -/
  coefficient : PallasBaseField
  deriving DecidableEq

/-- A linear equation over the slots: a constant and a linear form (`Equation`). A product adds to
it, and so does a public cell. -/
structure Equation where
  /-- The constant. -/
  constant : PallasBaseField
  /-- The linear form. -/
  linear : List Term
  deriving DecidableEq

/-- A product of linear forms, added to an equation with a coefficient (`Product`). There are two
forms, and more only in a key with factored gates. -/
structure Product where
  /-- The index of the equation that the product is added to. -/
  equation : ℕ
  /-- The linear forms that are multiplied. -/
  forms : List (List Term)
  /-- The coefficient of the product. -/
  coefficient : PallasBaseField
  deriving DecidableEq

/-- A public cell that an equation reads (`Relation::public`). -/
structure PublicCell where
  /-- The index of the equation. -/
  equation : ℕ
  /-- The cell, by its index among the cells of the Halo 2 circuit. -/
  cell : ℕ
  deriving DecidableEq

/-- A product of two bits, kept apart from the other products (`BitProduct`). -/
structure BitProduct where
  /-- The index of the equation. -/
  equation : ℕ
  /-- The slot of the product. -/
  output : ℕ
  /-- The slot of the left bit. -/
  left : ℕ
  /-- The slot of the right bit. -/
  right : ℕ
  deriving DecidableEq

/-- What a key allows one public input to be (`InstanceValue`). -/
inductive InstanceValue
  /-- Any element of the Pallas base field. -/
  | field
  /-- An unsigned integer of at most this many bits. -/
  | unsigned (bits : ℕ)
  /-- A signed integer of this many bits, with a negative one as the negation of its absolute
  value in the field. -/
  | signed (bits : ℕ)
  deriving DecidableEq

/-- What a key declares of its public inputs. -/
inductive InstanceRule
  /-- The cells of each column, with a bound for each (`InstanceShape`). -/
  | shape (columns : List (List InstanceValue))
  /-- No cells are declared, and a column may have at most this many (`usable_rows_end`). -/
  | rowLimit (rows : ℕ)
  /-- The circuit has no instance column. -/
  | none
  deriving DecidableEq

/-- One query of a point selection: its equation, and the slots of the products of its index bits
(`SelectionRow`). The bits are in groups of three, three and four, and a group has a slot, or
none, for each subset of its bits. -/
structure SelectionRow where
  /-- The index of the equation of the first coordinate. The second one's follows it. -/
  equation : ℕ
  /-- The 8 subsets of the low three bits. -/
  low : List (Option ℕ)
  /-- The 8 subsets of the middle three bits. -/
  middle : List (Option ℕ)
  /-- The 16 subsets of the high four bits. -/
  high : List (Option ℕ)
  deriving DecidableEq

/-- The queries of one table of points, with the table as coefficients (`SplitSelection`). -/
structure Selection where
  /-- The 2048 coefficients: 16 for each of the two coordinates of each of the 64 pairs of
  subsets of the low and the middle bits. -/
  coefficients : List PallasBaseField
  /-- The queries. -/
  rows : List SelectionRow
  deriving DecidableEq

/-- The binary circuit's part of a compiled circuit: where it starts in the witness, its bytes as
the circuit digest hashes them, and what was counted in them. -/
structure BinarySection where
  /-- The first witness bit of the binary circuit (`binary_start`). -/
  start : ℕ
  /-- The bytes of the binary circuit, and of its placement if it is separated. -/
  bytes : ByteArray
  /-- The number of bits of the binary circuit. -/
  bits : ℕ
  /-- The number of derived wires. -/
  derived : ℕ
  /-- The number of input slots. -/
  inputs : ℕ
  /-- The number of gates. -/
  gates : ℕ
  /-- The number of gates that have a product. -/
  products : ℕ
  /-- The number of word additions. -/
  additions : ℕ
  /-- The number of bindings to cells. -/
  bindings : ℕ
  /-- The number of bits of the arithmetic witness, if the binary witness is placed apart from
  it (`SeparatedBinary::arithmetic_bits`). -/
  arithmeticBits : Option ℕ
  deriving DecidableEq

end Relation

open PQZcash.Hinoki.Relation in
/-- A compiled circuit, as the circuit digest hashes it (`Relation` and `relation_input`). -/
structure Relation where
  /-- The number of witness bits. -/
  bits : ℕ
  /-- The number of rows of the Halo 2 circuit. -/
  rows : ℕ
  /-- The number of advice cells. -/
  adviceLength : ℕ
  /-- The slots. -/
  slots : Array Slot
  /-- The equations. -/
  equations : Array Equation
  /-- Whether a product may have more than two forms. -/
  factored : Bool
  /-- The products. -/
  products : Array Product
  /-- The public cells that the equations read. -/
  publicCells : Array PublicCell
  /-- The number of instance columns. -/
  instanceColumns : ℕ
  /-- What the key declares of its public inputs. -/
  instanceRule : InstanceRule
  /-- The binary circuit, if there is one. -/
  binary : Option BinarySection
  /-- The products of two bits. -/
  bitProducts : Array BitProduct
  /-- The point selections. -/
  selections : Array Selection
  /-- Select S1 upper-limb gate challenges after loading the compiled relation.
  The legacy interchange format carries only circuit data. -/
  upperLimbs : Bool := false
  deriving DecidableEq

namespace Relation

/-! ## The public inputs -/

/-- Whether a public input is within its bound (`InstanceShape::accepts`). An unsigned integer of
`n` bits is below `2 ^ n`. A signed one is `m` or `-m` in the field, for `m` below `2 ^ (n - 1)`
or, negated, at most `2 ^ (n - 1)`. A bound of no bits allows zero only. -/
def InstanceValue.accepts : InstanceValue → PallasBaseField → Bool
  | .field, _ => true
  | .unsigned bits, v => v.val.size ≤ bits
  | .signed 0, v => v = 0
  | .signed (bits + 1), v => v.val.size < bits + 1 || (-v - 1).val.size < bits + 1

/-- An unsigned bound of `bits` bits allows the integers below `2 ^ bits`. -/
theorem InstanceValue.accepts_unsigned (bits : ℕ) (v : PallasBaseField) :
    (InstanceValue.unsigned bits).accepts v = true ↔ v.val < 2 ^ bits := by
  simp [InstanceValue.accepts, Nat.size_le]

/-- A signed bound of `bits + 1` bits allows `v` if `v` is below `2 ^ bits`, or if `-v - 1` is:
`v` is then `-m` for an `m` from 1 to `2 ^ bits`. -/
theorem InstanceValue.accepts_signed (bits : ℕ) (v : PallasBaseField) :
    (InstanceValue.signed (bits + 1)).accepts v = true
      ↔ v.val < 2 ^ bits ∨ (-v - 1).val < 2 ^ bits := by
  simp [InstanceValue.accepts, Nat.size_le]

/-- Whether public inputs have the cells that a shape declares, each within its bound: the same
number of columns, the same number of cells in each, and every bound kept. -/
def acceptsShape (columns : List (List InstanceValue))
    (publicInputs : List (List PallasBaseField)) : Bool :=
  columns.length == publicInputs.length
    && (columns.zip publicInputs).all fun (cells, values) =>
      cells.length == values.length
        && (cells.zip values).all fun (cell, value) => cell.accepts value

/-- Whether a key that declares `rule` of its `columns` instance columns takes public inputs.
They have that number of columns. With a declared shape, each column has exactly the declared
cells, each within its bound. Without one, no column is longer than the usable rows. -/
def InstanceRule.accepts (rule : InstanceRule) (columns : ℕ)
    (publicInputs : List (List PallasBaseField)) : Bool :=
  publicInputs.length == columns
    && match rule with
      | .shape cells => acceptsShape cells publicInputs
      | .rowLimit rows => publicInputs.all (·.length ≤ rows)
      | .none => true

/-- **The verifier's check of the public inputs** (`accepts_instance`), which is its first stage.

The Rust also asks that no column is longer than the usable rows when a shape is declared. A
compiled circuit with a shape does not hold that number: key generation refuses a shape that does
not fit the usable rows, so a column of the declared length is within them. -/
def acceptsInstance (r : Relation) (publicInputs : List (List PallasBaseField)) : Bool :=
  r.instanceRule.accepts r.instanceColumns publicInputs

/-! ### The tests of the Rust

The cases of `signed_bounds_are_asymmetric` and of `lengths_and_unsigned_bounds` in
`halo2_proofs/src/plonk/hinoki/instance.rs`, which the kernel checks. A signed bound of `n` bits
takes the integers from `-2 ^ (n - 1)` to `2 ^ (n - 1) - 1`, and no bits take zero only. -/

/-- A signed bound of no bits takes zero, and not `-1`. -/
example :
    (InstanceValue.signed 0).accepts 0 = true ∧ (InstanceValue.signed 0).accepts (-1) = false := by
  decide +kernel

/-- A signed bound of `bits` bits takes `0`, `2 ^ (bits - 1) - 1`, `-1` and `-2 ^ (bits - 1)`, and
neither `2 ^ (bits - 1)` nor `-2 ^ (bits - 1) - 1`: the widths of the Rust's test. -/
example :
    [1, 2, 8, 64, 128, 254].all (fun bits =>
      let limit : PallasBaseField := 2 ^ (bits - 1)
      let bound := InstanceValue.signed bits
      [0, limit - 1, -1, -limit].all bound.accepts
        && [limit, -limit - 1].all (!bound.accepts ·)) = true := by
  decide +kernel

/-- A shape of two columns: a zero and any field element, and then an integer of 4 bits. It takes
`15` in the second column and not `16`, it refuses a first cell that is not zero, a column that is
short, and a column that is missing. -/
example :
    let shape := InstanceRule.shape [[.unsigned 0, .field], [.unsigned 4]]
    shape.accepts 2 [[0, -1], [15]] = true ∧ shape.accepts 2 [[0, -1], [16]] = false
      ∧ shape.accepts 2 [[1, 0], [0]] = false ∧ shape.accepts 2 [[0, -1], []] = false
      ∧ shape.accepts 2 [[0, -1]] = false := by
  decide +kernel

/-! ## The proofs of work of the reductions -/

/-- Whether the proofs of work of the two reductions carry their nonces in two bytes: whether the
circuit has a point selection (`compact_opening_work`). -/
def compactWork (r : Relation) : Bool := !r.selections.isEmpty

end Relation

end PQZcash.Hinoki

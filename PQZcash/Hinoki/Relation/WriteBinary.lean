module

public import PQZcash.Hinoki.Relation.WriteBytes

@[expose] public section

/-!
# The binary circuit as a structure, and halo2's writer of it

A compiled circuit holds its binary circuit as bytes (`Relation.BinarySection`,
`PQZcash/Hinoki/Relation.lean`). This file gives the binary circuit as halo2 holds it, with the
fields that halo2 writes, and transcribes the writer: `BinaryCircuit::absorb`
(`circuit/binary_circuit/mod.rs:415-472`), with `Addition::absorb` and `Bit::absorb`
(`circuit/binary_circuit/word_additions.rs:23-30`, `:67-80`), and `SeparatedBinary::absorb`
(`circuit/relation/separated_binary.rs:179-206`), which `relation_input` writes after it
(`proof/keygen.rs:209-215`). The paths are under `halo2_proofs/src/plonk/hinoki/`.

`Binary.Circuit.write` is the writer, and `Binary.Circuit.section` the binary section that a
compiled circuit holds for a circuit: the writer's bytes and the circuit's counts.

halo2 keeps the wires of its affine forms packed, with offsets from bases
(`BinaryCircuit::wires`, `:264-268`), and the gates' schedule of derived wires as steps
(`derivation_steps`, `scheduled_gates`, `:398-413`). This structure keeps what `absorb` writes
of them: the wires of each form, absolute, and for each gate the number of derived wires that
are computed before it (`through`).
-/

namespace PQZcash.Hinoki.Relation.Binary

/-- A wire of an affine form (`Wire`, `circuit/binary_circuit/mod.rs:15-18`): a bit of the
circuit, or a derived wire, by its index, a `u32`. -/
inductive Wire where
  /-- A bit of the circuit (`Wire::Witness`). -/
  | witness (index : ℕ)
  /-- A derived wire (`Wire::Derived`). -/
  | derived (index : ℕ)
  deriving DecidableEq

/-- An affine form (`Affine`, `:90-94`): a constant bit and the wires that are added to it. -/
structure Affine where
  /-- The constant (`Affine::constant`). -/
  constant : Bool
  /-- The wires, absolute (`BinaryCircuit::wires`). -/
  wires : List Wire
  deriving DecidableEq

/-- The two factors of a gate's product (`product_factors`, `:169`). -/
structure Factors where
  /-- The left factor. -/
  left : Affine
  /-- The right factor. -/
  right : Affine
  deriving DecidableEq

/-- A gate (`Gate`, `:143-147`, with what `scheduled_gates` gives it): its output bit, a `u32`,
the number of derived wires computed before it, its affine form, and its factors if it has a
product. -/
structure Gate where
  /-- The output bit (`Gate::output`). -/
  output : ℕ
  /-- The number of derived wires that are computed before the gate (`scheduled_gates`). -/
  through : ℕ
  /-- The affine form (`Gate::linear`). -/
  linear : Affine
  /-- The factors, if the gate has a product (`gates_with_products`). -/
  factors : Option Factors
  deriving DecidableEq

/-- A bit of a word addition (`Bit`, `circuit/binary_circuit/word_additions.rs:9-13`): a
constant, or a bit of the circuit, a `u32`, perhaps inverted. -/
inductive AdditionBit where
  /-- A constant bit (`Bit::Constant`). -/
  | constant (value : Bool)
  /-- A bit of the circuit (`Bit::Witness`). -/
  | witness (slot : ℕ) (inverted : Bool)
  deriving DecidableEq

/-- A word addition (`Addition`, `word_additions.rs:33-40`). -/
structure Addition where
  /-- The width of a word. -/
  width : ℕ
  /-- The first bit of the output, a `u32`. -/
  output : ℕ
  /-- The width of the carry. -/
  carryWidth : ℕ
  /-- The gate before which the addition is evaluated. -/
  beforeGate : ℕ
  /-- The bits of the input words, one word after another. -/
  inputs : List AdditionBit
  deriving DecidableEq

/-- A binding of bits to a cell of the field circuit (`Binding`, `:150-158`): its first bit, its
number of bits, and the cell's column and row (`CellAddress`, `circuit/layout.rs:14`). halo2
does not write its context. -/
structure Binding where
  /-- The first bit. -/
  start : ℕ
  /-- The number of bits. -/
  bits : ℕ
  /-- The first coordinate of the cell. -/
  column : ℕ
  /-- The second coordinate of the cell. -/
  row : ℕ
  deriving DecidableEq

/-- What bits of a placed binary witness are bound to (`BoundBits`,
`circuit/relation/separated_binary.rs:14-17`): a slot of the field circuit, its first bit and
width, or 32 constant bytes. -/
inductive BoundBits where
  /-- A slot (`BoundBits::Cell`). -/
  | cell (bit width : ℕ)
  /-- Constant bytes (`BoundBits::Constant`). -/
  | constant (bytes : List UInt8)
  deriving DecidableEq

/-- A binding of a placed binary witness (`BinaryEquality`, `separated_binary.rs:19-23`). -/
structure Equality where
  /-- The first bit. -/
  start : ℕ
  /-- The number of bits. -/
  width : ℕ
  /-- What the bits are bound to. -/
  bits : BoundBits
  deriving DecidableEq

/-- The placement of a binary witness apart from the arithmetic one (`SeparatedBinary`,
`separated_binary.rs:147-153`). -/
structure Placement where
  /-- The number of bits of the arithmetic witness. -/
  arithmeticBits : ℕ
  /-- The first bit of the projection. -/
  projectionStart : ℕ
  /-- The end. -/
  stop : ℕ
  /-- The address of each binary slot, a `u32` (`BinaryAddresses::address`, `:134`). -/
  addresses : List ℕ
  /-- The bindings. -/
  bindings : List Equality
  deriving DecidableEq

/-- **A binary circuit** (`BinaryCircuit`, `circuit/binary_circuit/mod.rs:165-185`), with what
`absorb` writes of it, and its placement if the binary witness is placed apart
(`Relation::separated_binary`). -/
structure Circuit where
  /-- The derived wires (`derived`). -/
  derived : List Affine
  /-- The number of bits (`bits`). -/
  bits : ℕ
  /-- The input bits, `u32`s (`inputs`). -/
  inputs : List ℕ
  /-- The gates, with their factors and schedule (`scheduled_gates`). -/
  gates : List Gate
  /-- The word additions (`additions`). -/
  additions : List Addition
  /-- The bindings to cells (`bindings`). -/
  bindings : List Binding
  /-- The placement, if the binary witness is placed apart. -/
  placement : Option Placement
  deriving DecidableEq

/-! ## The writer -/

/-- One byte. -/
def byte (n : ℕ) : ByteArray := leBytes 1 n

/-- The bytes of a wire (`absorb`, `:421-428`): its tag, 0 for a bit and 1 for a derived wire,
in a circuit with derived wires, and its index in 4 bytes. -/
def Wire.bytes (hasDerived : Bool) : Wire → ByteArray
  | .witness index => (if hasDerived then byte 0 else .empty) ++ leBytes 4 index
  | .derived index => (if hasDerived then byte 1 else .empty) ++ leBytes 4 index

/-- The bytes of an affine form (`absorb`, the closure `affine`, `:417-430`): its constant in a
byte, the number of its wires in 8, and the wires. -/
def Affine.bytes (hasDerived : Bool) (form : Affine) : ByteArray :=
  byte (if form.constant then 1 else 0) ++ leBytes 8 form.wires.length
    ++ catMap (Wire.bytes hasDerived) form.wires

/-- The bytes of a gate (`absorb`, `:446-457`): its output in 4 bytes, the number of derived
wires before it in 8 in a circuit with derived wires, its form, a byte that says whether it has
a product, and its two factors if it has. -/
def Gate.bytes (hasDerived : Bool) (gate : Gate) : ByteArray :=
  leBytes 4 gate.output ++ (if hasDerived then leBytes 8 gate.through else .empty)
    ++ gate.linear.bytes hasDerived ++ byte (if gate.factors.isSome then 1 else 0)
    ++ (match gate.factors with
      | some factors => factors.left.bytes hasDerived ++ factors.right.bytes hasDerived
      | none => .empty)

/-- The bytes of a bit of a word addition (`Bit::absorb`, `word_additions.rs:23-30`): a
constant as its byte, and a bit of the circuit as 2, or 3 if it is inverted, and its slot in 4
bytes. -/
def AdditionBit.bytes : AdditionBit → ByteArray
  | .constant value => byte (if value then 1 else 0)
  | .witness slot inverted => byte (if inverted then 3 else 2) ++ leBytes 4 slot

/-- The bytes of a word addition (`Addition::absorb`, `word_additions.rs:67-80`): five numbers
of 8 bytes, the last the number of input bits, and the input bits. -/
def Addition.bytes (addition : Addition) : ByteArray :=
  leBytes 8 addition.width ++ leBytes 8 addition.output ++ leBytes 8 addition.carryWidth
    ++ leBytes 8 addition.beforeGate ++ leBytes 8 addition.inputs.length
    ++ catMap AdditionBit.bytes addition.inputs

/-- The bytes of a binding (`absorb`, `:466-471`): its first bit, its number of bits and the
two coordinates of its cell, in 8 bytes each. -/
def Binding.bytes (binding : Binding) : ByteArray :=
  leBytes 8 binding.start ++ leBytes 8 binding.bits ++ leBytes 8 binding.column
    ++ leBytes 8 binding.row

/-- The bytes of what bits of a placed witness are bound to (`SeparatedBinary::absorb`,
`separated_binary.rs:194-203`): 0 and a slot's first bit and width in 8 bytes each, or 1 and the
constant bytes. -/
def BoundBits.bytes : BoundBits → ByteArray
  | .cell bit width => byte 0 ++ leBytes 8 bit ++ leBytes 8 width
  | .constant bytes => byte 1 ++ bytes.toByteArray

/-- The bytes of a binding of a placed witness (`separated_binary.rs:192-203`). -/
def Equality.bytes (equality : Equality) : ByteArray :=
  leBytes 8 equality.start ++ leBytes 8 equality.width ++ equality.bits.bytes

/-- The bytes of a placement (`SeparatedBinary::absorb`, `separated_binary.rs:179-206`): its
tag, four numbers of 8 bytes, the addresses in 4 bytes each, the number of bindings and the
bindings. -/
def Placement.bytes (placement : Placement) : ByteArray :=
  "separated binary witness v1".toUTF8 ++ leBytes 8 placement.arithmeticBits
    ++ leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop
    ++ leBytes 8 placement.addresses.length ++ catMap (leBytes 4) placement.addresses
    ++ leBytes 8 placement.bindings.length ++ catMap Equality.bytes placement.bindings

/-- Whether a circuit has derived wires (`absorb`, `:416`). -/
def Circuit.hasDerived (c : Circuit) : Bool := !c.derived.isEmpty

/-- **The bytes of a binary circuit**, as `BinaryCircuit::absorb` writes them
(`circuit/binary_circuit/mod.rs:415-472`), followed by those of its placement
(`SeparatedBinary::absorb`, written after it by `relation_input`, `proof/keygen.rs:212-214`):
the tag, with the derived wires if there are some (`:432-440`); the number of bits, the inputs
and the gates (`:441-458`); the word additions if there are some (`:459-465`); the bindings
(`:466-471`); and the placement. -/
def Circuit.write (c : Circuit) : ByteArray :=
  (if c.hasDerived then
      "bitz-binary-circuit-v2".toUTF8 ++ leBytes 8 c.derived.length
        ++ catMap (Affine.bytes true) c.derived
    else "bitz-binary-circuit-v1".toUTF8)
    ++ leBytes 8 c.bits ++ leBytes 8 c.inputs.length ++ catMap (leBytes 4) c.inputs
    ++ leBytes 8 c.gates.length ++ catMap (Gate.bytes c.hasDerived) c.gates
    ++ (if c.additions.isEmpty then .empty
      else "bitz-word-additions-v1".toUTF8 ++ leBytes 8 c.additions.length
        ++ catMap Addition.bytes c.additions)
    ++ leBytes 8 c.bindings.length ++ catMap Binding.bytes c.bindings
    ++ (match c.placement with
      | some placement => placement.bytes
      | none => .empty)

/-- **The binary section of a compiled circuit for a binary circuit** whose first witness bit is
`start`: the writer's bytes, and the circuit's counts. -/
def Circuit.section (c : Circuit) (start : ℕ) : BinarySection where
  start := start
  bytes := c.write
  bits := c.bits
  derived := c.derived.length
  inputs := c.inputs.length
  gates := c.gates.length
  products := (c.gates.filter (·.factors.isSome)).length
  additions := c.additions.length
  bindings := c.bindings.length
  arithmeticBits := c.placement.map (·.arithmeticBits)

end PQZcash.Hinoki.Relation.Binary

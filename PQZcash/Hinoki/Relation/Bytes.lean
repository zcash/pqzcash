module

public import PQZcash.Hash.Blake3.Bytes
public import PQZcash.Hinoki.Relation
meta import PQZcash.Hinoki.Relation

@[expose] public section

/-!
# The bytes of a compiled circuit

The circuit digest is the hash of a compiled circuit as bytes, which halo2's `relation_input`
writes (`halo2_proofs/src/plonk/hinoki/proof/keygen.rs`). `Relation.encode` writes the same
bytes, `Relation.parse` reads them, and `Relation.digest` hashes them. A key file holds them
(`PQZcash/Hinoki/Capture/Key.lean`).

```text
eight numbers: the witness bits, the rows, the advice cells, and the numbers of slots, of
  equations, of products and of public cells, and the instance columns
each slot: its first bit and its width
each equation: its constant, the number of its terms, and each term as a slot and a coefficient
"factored Pallas gates v1", in a key with factored gates
each product: its equation, the number of its forms in a key with factored gates, each form as
  the number of its terms and the terms, and its coefficient
each public cell: its equation and the cell
"BitZ instance shape v1" and the declared cells, or "BitZ instance row limit v1" and the limit
"binary circuit placement v1", the first bit of the binary circuit, and the binary circuit
"batched Pallas bit products v1", their number, and each as an equation and three slots
"shared Pallas point selection v2", their number, and each as its queries and coefficients
```

A number is 8 bytes, a slot in a term or a cell is 4, and a coefficient is the 32 bytes of an
element of the Pallas base field, all least significant byte first. Each of the last four parts
is there only if the circuit has what it holds.

## What is read of the binary circuit

`parse` walks the binary circuit to find its end and to count its gates, and keeps its bytes. It
does not keep the wires of its affine forms, which are most of a key. It reads each one, and
refuses a circuit with a wire that names no bit of the circuit and none of its derived wires,
and one with a derived wire that names itself or a later derived wire. halo2's `validate`, in
`halo2_proofs/src/plonk/hinoki/circuit/binary_circuit/mod.rs`, asks for an index below the
numbers of bits and of derived wires that there are when a form is made: for a derived wire that
is the second rule, and for a gate the reader asks less, an index below the numbers at the end.
The other numbers of the binary circuit are not checked against each other: the outputs of its
gates, its inputs, its word additions and its bindings.

What `parse` keeps of the binary circuit is its first bit, its bytes, and eight numbers that it
counts in the bytes (`Relation.BinarySection`). `encode` writes the first bit and the bytes, and
not the eight numbers. So `parse` counts a second time, in the bytes of the section read alone,
and refuses a circuit whose section is not what that gives (`Relation.binaryCounted`).

## What is refused that halo2 does not write

Beside bytes that are no encoding, `parse` refuses the shapes below, which no compiled circuit
of halo2 has. That halo2 writes none of them is read from the Rust, at the lines below, and is
not proved: the key check reads the Recovery key with `parse`. The paths are under
`halo2_proofs/src/plonk/hinoki/`.

* An index that names nothing that the circuit has (`Relation.inRange`).
* A product with fewer than two forms (`Relation.productsHaveTwoForms`). halo2's type of a
  product has a left form and a right form (`FactoredProduct`, `circuit/relation/mod.rs:127`).
* A query of a point selection whose first equation is odd (`Relation.evenEquations`). halo2's
  compiler gives each query an even equation and the next (`split_lookup`,
  `circuit/relation/split_lookup.rs:147`).
* A slot wider than 255 bits (`Relation.slotsWithinField`). Every place of halo2's compiler that
  makes a slot gives it the width of a cell, which is a `u8`, of a binding or of a word, which it
  tests, or a constant (`Compiler::view`, `circuit/relation/mod.rs:895`).
* A derived wire of the binary circuit that names itself or a later derived wire
  (`Relation.BinarySection.derivedInOrder`). halo2 checks the form of a derived wire against
  the derived wires that there are before it adds the wire (`BinaryCircuitBuilder::derive`,
  `circuit/binary_circuit/mod.rs:635`).
* A binary circuit with the tag of one that has derived wires, and none of them. halo2 writes
  the other tag for a circuit without derived wires (`BinaryCircuit::absorb`,
  `circuit/binary_circuit/mod.rs:416`), so these would be other bytes for the same circuit.

It does not compare a slot with the bits that the bit sumcheck counts. Each shape above is
ruled out by a type of halo2, by a test, or by the one place of its compiler that makes it. The
slots are placed in many places of the compiler, which together leave every slot among the
counted bits, and no line tests that. So the condition stays one that is computed for a key
(`Key.slotsCounted`, `PQZcash/Hinoki/Soundness/KeyConditions/Checks.lean`).

## What is proved, and what is checked

`parse` writes what it has read again, and refuses bytes that are not what `encode` gives for it.
So a compiled circuit that `parse` returns encodes to the bytes that it was read from
(`Relation.encode_of_parse`), and its digest is the hash of those bytes. For what `encode`
writes, the reader is not trusted to be right: a wrong reading is refused.

Writing again does not test the eight counts of the binary circuit, which `encode` does not
write. The second count does: the section of a compiled circuit that `parse` returns is what
the reader gives for the section's own first bit and bytes (`Relation.binary_of_parse`, in
`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`), so the bytes fix the counts. That is not
a test that the reader counts what halo2 counts. `RingSwitch.Circuit.read?` finds the parts of
the section's bytes in its own way and compares the numbers of derived wires, of bits, of gates
and of products (`PQZcash/Hinoki/RingSwitch/Circuit.lean`). Nothing but this reader gives the
number of bits of the arithmetic witness, which the layout of the BitZ reduction is derived
from, or the numbers of inputs and of bindings, which nothing reads.

That a compiled circuit that `parse` returns has none of these shapes is proved, but for the
last: `inRange_of_parse` in `PQZcash/Hinoki/Soundness/Lookup/Projection.lean` for the first, and
`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean` for the next four. The last is refused
while the binary circuit is read, and no theorem states it apart.

Two compiled circuits that `parse` returns have different bytes
(`Relation.eq_of_encode_eq_of_parse`). Two that it does not return can have the same: `encode`
writes a number in 8 bytes, whatever its size, and does not write the counts of the binary
circuit. `parse` takes the encoding of every circuit that has what it checks and whose numbers
fit in their bytes (`Relation.parse_encode`, in `PQZcash/Hinoki/Relation/WriteBytes.lean`).

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` reads the Recovery key with `parse`, which has to take
every byte, and compares `Relation.digest` with the circuit digest that the key and the fixtures
carry. `§ A small circuit` tests reading and writing on a small circuit when this file is built.
-/

namespace PQZcash.Hinoki

open CompElliptic.Fields.Pasta

namespace Relation

/-! ## Writing -/

/-- Append the `width` bytes of a number, least significant first. -/
def putLE (out : ByteArray) : ℕ → ℕ → ByteArray
  | 0, _ => out
  | width + 1, n => putLE (out.push (UInt8.ofNat (n % 256))) width (n / 256)

/-- Append a number of 8 bytes. -/
def putU64 (out : ByteArray) (n : ℕ) : ByteArray := putLE out 8 n

/-- Append a slot index or a cell, of 4 bytes. -/
def putU32 (out : ByteArray) (n : ℕ) : ByteArray := putLE out 4 n

/-- Append an element of the Pallas base field: its least residue in 32 bytes. -/
def putField (out : ByteArray) (x : PallasBaseField) : ByteArray := putLE out 32 x.val

/-- Append a linear form: the number of its terms, and each as a slot and a coefficient. -/
def putForm (out : ByteArray) (form : List Term) : ByteArray :=
  form.foldl (fun out term => putField (putU32 out term.slot) term.coefficient)
    (putU64 out form.length)

/-- Append a list of optional slots: a byte 1 and the slot, or a byte 0. -/
def putOptions (out : ByteArray) (slots : List (Option ℕ)) : ByteArray :=
  slots.foldl (fun out slot =>
    match slot with
    | some slot => putU32 (out.push 1) slot
    | none => out.push 0) out

/-- Append what a key declares of its public inputs. -/
def putInstanceRule (out : ByteArray) : InstanceRule → ByteArray
  | .shape columns =>
    columns.foldl (fun out column =>
      column.foldl (fun out cell =>
        match cell with
        | .field => (out.push 0).push 0
        | .unsigned bits => (out.push 1).push (UInt8.ofNat bits)
        | .signed bits => (out.push 2).push (UInt8.ofNat bits)) (putU64 out column.length))
      (putU64 (out ++ "BitZ instance shape v1".toUTF8) columns.length)
  | .rowLimit rows => putU64 (out ++ "BitZ instance row limit v1".toUTF8) rows
  | .none => out

end Relation

open PQZcash.Hinoki.Relation in
/-- **The bytes of a compiled circuit**, which the circuit digest hashes (`relation_input`).

Two compiled circuits can have the same bytes. A number is written in 8 bytes, a slot index or a
cell in 4 and the bits of a declared cell in one, each modulo what the bytes hold, and the counts
of the binary circuit are not written. Two that `Relation.parse` returns have different bytes
(`Relation.eq_of_encode_eq_of_parse`). -/
def Relation.encode (r : Relation) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for n in [r.bits, r.rows, r.adviceLength, r.slots.size, r.equations.size, r.products.size,
      r.publicCells.size, r.instanceColumns] do
    out := putU64 out n
  for slot in r.slots do
    out := putU64 (putU64 out slot.bit) slot.width
  for equation in r.equations do
    out := putForm (putField out equation.constant) equation.linear
  if r.factored then
    out := out ++ "factored Pallas gates v1".toUTF8
  for product in r.products do
    out := putU64 out product.equation
    if r.factored then
      out := putU64 out product.forms.length
    for form in product.forms do
      out := putForm out form
    out := putField out product.coefficient
  for cell in r.publicCells do
    out := putU32 (putU64 out cell.equation) cell.cell
  out := putInstanceRule out r.instanceRule
  if let some binary := r.binary then
    out := putU64 (out ++ "binary circuit placement v1".toUTF8) binary.start ++ binary.bytes
  if !r.bitProducts.isEmpty then
    out := putU64 (out ++ "batched Pallas bit products v1".toUTF8) r.bitProducts.size
    for product in r.bitProducts do
      out := putU32 (putU32 (putU32 (putU64 out product.equation) product.output) product.left)
        product.right
  if !r.selections.isEmpty then
    out := putU64 (out ++ "shared Pallas point selection v2".toUTF8) r.selections.size
    for selection in r.selections do
      out := putU64 out selection.rows.length
      for coefficient in selection.coefficients do
        out := putField out coefficient
      for row in selection.rows do
        out := putOptions (putOptions (putOptions (putU64 out row.equation) row.low) row.middle)
          row.high
  return out

namespace Relation

/-! ## Reading -/

/-- A reader of a byte array: it holds the position that it reads from, and fails with what it
did not find. -/
abbrev Reader := ReaderT ByteArray (StateT ℕ (Except String))

namespace Reader

/-- The number that `width` bytes spell from `start`, least significant first. A byte past the
end counts as 0, and the readers check the length first. -/
def leAt (bytes : ByteArray) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | width + 1 => bytes[start]!.toNat + 256 * leAt bytes (start + 1) width

/-- Read a number of `width` bytes. -/
def number (width : ℕ) : Reader ℕ := do
  let bytes ← read
  let start ← get
  if start + width ≤ bytes.size then
    set (start + width)
    return leAt bytes start width
  else throw s!"the compiled circuit ends at byte {bytes.size}, inside a number at {start}"

/-- Read a number of 8 bytes. -/
def u64 : Reader ℕ := number 8

/-- Read a slot index or a cell, of 4 bytes. -/
def u32 : Reader ℕ := number 4

/-- Read one byte. -/
def u8 : Reader ℕ := number 1

/-- Pass over `count` bytes. -/
def skip (count : ℕ) : Reader Unit := do
  let bytes ← read
  let start ← get
  if start + count ≤ bytes.size then set (start + count)
  else throw s!"the compiled circuit ends at byte {bytes.size}, inside {count} bytes at {start}"

/-- Read an element of the Pallas base field: 32 bytes that spell an integer below the modulus. -/
def field : Reader PallasBaseField := do
  let start ← get
  let n ← number 32
  if n < PALLAS_BASE_CARD then return (n : PallasBaseField)
  else throw s!"the field element at byte {start} is not canonical"

/-- Read a tag if the next bytes are it, and say whether they were. -/
def tag? (tag : String) : Reader Bool := do
  let bytes ← read
  let start ← get
  let expected := tag.toUTF8
  if bytes.extract start (start + expected.size) == expected then
    set (start + expected.size)
    return true
  else return false

/-- Read `count` values one after another. -/
def many {α : Type} (count : ℕ) (item : Reader α) : Reader (Array α) := do
  let mut values := #[]
  for _ in [0:count] do
    values := values.push (← item)
  return values

/-- Read `count` values and return nothing. -/
def pass (count : ℕ) (item : Reader Unit) : Reader Unit := do
  for _ in [0:count] do
    item

/-- Read a linear form: the number of its terms, and each as a slot and a coefficient. -/
def form : Reader (List Term) := do
  let terms ← many (← u64) do
    let slot ← u32
    let coefficient ← field
    return ({ slot := slot, coefficient := coefficient } : Term)
  return terms.toList

/-- Read `count` optional slots: a byte 1 and the slot, or a byte 0. -/
def options (count : ℕ) : Reader (List (Option ℕ)) := do
  let slots ← many count do
    let start ← get
    match ← u8 with
    | 0 => return none
    | 1 => return some (← u32)
    | _ => throw s!"the byte at {start} does not say whether a slot follows"
  return slots.toList

/-- Read what a key declares of its public inputs, for a circuit with `columns` instance columns.
A shape is behind its tag, and a row limit behind its own. A circuit with instance columns has one
of the two, and a circuit without has no row limit. -/
def instanceRule (columns : ℕ) : Reader InstanceRule := do
  if ← tag? "BitZ instance shape v1" then
    let shape ← many (← u64) do
      let cells ← many (← u64) do
        let start ← get
        let kind ← u8
        let bits ← u8
        match kind, bits with
        | 0, 0 => return InstanceValue.field
        | 1, bits => return InstanceValue.unsigned bits
        | 2, bits => return InstanceValue.signed bits
        | _, _ => throw s!"the two bytes at {start} are no bound of a public input"
      return cells.toList
    return .shape shape.toList
  else if ← tag? "BitZ instance row limit v1" then
    if columns = 0 then throw "a circuit without instance columns has a row limit"
    return .rowLimit (← u64)
  else
    if columns ≠ 0 then throw "a circuit with instance columns declares nothing of them"
    return .none

/-- What wires need of a binary circuit: a number of bits and a number of derived wires, each one
more than the greatest that a wire names. -/
structure WireNeeds where
  /-- The number of bits. -/
  bits : ℕ
  /-- The number of derived wires. -/
  derived : ℕ

/-- What `count` wires from byte `position` need of a binary circuit, and at least `needs`. A
wire is the 4 bytes of an index. In a circuit with derived wires it has a byte before them, which
is 0 for a bit of the circuit and 1 for a derived wire (`Wire`), and another byte gives `none`.
The bytes are there: the reader has checked. -/
def wireNeeds (bytes : ByteArray) (hasDerived : Bool) : ℕ → ℕ → WireNeeds → Option WireNeeds
  | 0, _, needs => some needs
  | count + 1, position, needs =>
    if hasDerived then
      match bytes[position]! with
      | 0 =>
        wireNeeds bytes hasDerived count (position + 5)
          { needs with bits := max needs.bits (leAt bytes (position + 1) 4 + 1) }
      | 1 =>
        wireNeeds bytes hasDerived count (position + 5)
          { needs with derived := max needs.derived (leAt bytes (position + 1) 4 + 1) }
      | _ => none
    else
      wireNeeds bytes hasDerived count (position + 4)
        { needs with bits := max needs.bits (leAt bytes position 4 + 1) }

/-- Whether each of the `count` derived wires from byte `position` on names only derived wires
before itself, where the first of them is the derived wire `index`. A derived wire is an affine
form: a byte, the number of its wires, and the wires in 5 bytes each. -/
def derivedInOrder (bytes : ByteArray) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, index, position =>
    let wires := leAt bytes (position + 1) 8
    match wireNeeds bytes true wires (position + 9) { bits := 0, derived := 0 } with
    | some needs =>
      needs.derived ≤ index && derivedInOrder bytes count (index + 1) (position + 9 + 5 * wires)
    | none => false

/-- Pass over an affine form of the binary circuit: its constant bit, the number of its wires,
and the wires, which are 4 bytes each and 5 in a circuit with derived wires. `needs` is what the
wires before it need of the circuit, and the result is what they and its own need
(`wireNeeds`). -/
def affine (hasDerived : Bool) (needs : WireNeeds) : Reader WireNeeds := do
  let start ← get
  if 1 < (← u8) then throw s!"the constant of the affine form at byte {start} is not a bit"
  let count ← u64
  let position ← get
  skip (count * (if hasDerived then 5 else 4))
  match wireNeeds (← read) hasDerived count position needs with
  | some needs => return needs
  | none => throw s!"a wire of the affine form at byte {start} is neither a bit nor derived"

/-- Read a binary circuit, and its placement if the binary witness is separated
(`BinaryCircuit::absorb` and `SeparatedBinary::absorb`), into the section whose first bit is
`start`. The parts are counted and passed over, and their bytes are kept. Every wire is read,
and a circuit with a wire that names a bit or a derived wire that it does not have is refused.
Of a placement, the number of bits of the arithmetic witness is read, which is its first number
(`separated_binary.rs:184`). A circuit that has the tag of one with derived wires and no derived
wire is refused: halo2 writes that tag only for a circuit that has some
(`circuit/binary_circuit/mod.rs:416`, `:432-440`). -/
def binaryCircuit (start : ℕ) : Reader BinarySection := do
  let first ← get
  let hasDerived ← tag? "bitz-binary-circuit-v2"
  let mut derived := 0
  let mut needs : WireNeeds := { bits := 0, derived := 0 }
  if hasDerived then
    derived ← u64
    if derived = 0 then throw "a binary circuit without derived wires has the tag of one with them"
    for _ in [0:derived] do
      needs ← affine hasDerived needs
  else if !(← tag? "bitz-binary-circuit-v1") then
    throw s!"no binary circuit at byte {first}"
  let bits ← u64
  if bits = 0 then throw "a binary circuit without bits is written"
  let inputs ← u64
  skip (4 * inputs)
  let gates ← u64
  let mut products := 0
  for _ in [0:gates] do
    skip (if hasDerived then 12 else 4)
    needs ← affine hasDerived needs
    let position ← get
    match ← u8 with
    | 0 => pure ()
    | 1 =>
      needs ← affine hasDerived needs
      needs ← affine hasDerived needs
      products := products + 1
    | _ => throw s!"the byte at {position} does not say whether a gate has a product"
  if bits < needs.bits then
    throw s!"a wire of the binary circuit names bit {needs.bits - 1}, and the circuit has \
      {bits}"
  if derived < needs.derived then
    throw s!"a wire of the binary circuit names the derived wire {needs.derived - 1}, and the \
      circuit has {derived}"
  let mut additions := 0
  if ← tag? "bitz-word-additions-v1" then
    additions ← u64
    if additions = 0 then throw "word additions are announced, and there are none"
    for _ in [0:additions] do
      skip 32
      for _ in [0:← u64] do
        let position ← get
        match ← u8 with
        | 0 | 1 => pure ()
        | 2 | 3 => skip 4
        | _ => throw s!"the byte at {position} is no bit of a word addition"
  let bindings ← u64
  skip (32 * bindings)
  let mut arithmeticBits := none
  if ← tag? "separated binary witness v1" then
    arithmeticBits := some (← u64)
    skip 16
    skip (4 * (← u64))
    for _ in [0:← u64] do
      skip 16
      let position ← get
      match ← u8 with
      | 0 => skip 16
      | 1 => skip 32
      | _ => throw s!"the byte at {position} does not say what a binding is bound to"
  let last ← get
  return {
    start := start
    bytes := (← read).extract first last
    bits := bits
    derived := derived
    inputs := inputs
    gates := gates
    products := products
    additions := additions
    bindings := bindings
    arithmeticBits := arithmeticBits }

/-- Read the binary circuit's part: the first bit, then the circuit and its placement. -/
def binarySection : Reader BinarySection := do
  binaryCircuit (← u64)

/-- Read a compiled circuit. -/
def relation : Reader Relation := do
  let bits ← u64
  let rows ← u64
  let adviceLength ← u64
  let slotCount ← u64
  let equationCount ← u64
  let productCount ← u64
  let publicCount ← u64
  let instanceColumns ← u64
  let slots ← many slotCount do
    let bit ← u64
    let width ← u64
    return ({ bit := bit, width := width } : Slot)
  let equations ← many equationCount do
    let constant ← field
    let linear ← form
    return ({ constant := constant, linear := linear } : Equation)
  let factored ← tag? "factored Pallas gates v1"
  let products ← many productCount do
    let equation ← u64
    let forms ← many (← if factored then u64 else pure 2) form
    let coefficient ← field
    return ({ equation := equation, forms := forms.toList, coefficient := coefficient } : Product)
  let publicCells ← many publicCount do
    let equation ← u64
    let cell ← u32
    return ({ equation := equation, cell := cell } : PublicCell)
  let instanceRule ← instanceRule instanceColumns
  let mut binary := none
  if ← tag? "binary circuit placement v1" then
    binary := some (← binarySection)
  let mut bitProducts := #[]
  if ← tag? "batched Pallas bit products v1" then
    let count ← u64
    if count = 0 then throw "bit products are announced, and there are none"
    bitProducts ← many count do
      let equation ← u64
      let output ← u32
      let left ← u32
      let right ← u32
      return ({ equation := equation, output := output, left := left, right := right } : BitProduct)
  let mut selections := #[]
  if ← tag? "shared Pallas point selection v2" then
    let count ← u64
    if count = 0 then throw "point selections are announced, and there are none"
    selections ← many count do
      let rowCount ← u64
      let coefficients ← many 2048 field
      let rows ← many rowCount do
        let equation ← u64
        let low ← options 8
        let middle ← options 8
        let high ← options 16
        return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow)
      return ({ coefficients := coefficients.toList, rows := rows.toList } : Selection)
  return {
    bits := bits
    rows := rows
    adviceLength := adviceLength
    slots := slots
    equations := equations
    factored := factored
    products := products
    publicCells := publicCells
    instanceColumns := instanceColumns
    instanceRule := instanceRule
    binary := binary
    bitProducts := bitProducts
    selections := selections }

end Reader

end Relation

/-- Whether every product has two forms at least. In halo2 a product is a left form, a right form
and a list of more (`FactoredProduct { left, right, extra }`, `circuit/relation/mod.rs:127-133`),
and a key with factored gates carries their number, `2 + extra.len()` (`:136-138`, written at
`proof/keygen.rs:180-182`). So halo2 writes no smaller number. -/
def Relation.productsHaveTwoForms (r : Relation) : Bool :=
  r.products.all fun product => 2 ≤ product.forms.length

/-- Whether the first equation of each query of each point selection has an even index. The
third stage gives a query's two equations one weight and mixes the two coordinates, which is
right for the equations `2 * j` and `2 * j + 1` alone. halo2's compiler builds every query that
way, in the one place that builds one: it brings the number of equations to an even one, and
then gives each query the next two (`split_lookup`, `circuit/relation/split_lookup.rs:147-157`,
and the comment on the field at `:21`). -/
def Relation.evenEquations (r : Relation) : Bool :=
  r.selections.all fun selection => selection.rows.all fun row => row.equation % 2 == 0

/-- Whether every slot is at most 255 bits wide, the bits of an element of the Pallas base field
(`Fp::NUM_BITS`). halo2 makes a slot in one place (`Compiler::view`,
`circuit/relation/mod.rs:895-899`), and every caller gives a width that is 255 at most:

* the width of a cell or of a column of a lookup, which is a `u8` (`:917`, `:1138`, `:1191`);
* 1, or `Fp::NUM_BITS` (`:570`, `:890`, `:969`, `:1079`, `:1234`);
* fewer bits than a slot that there is (`circuit/relation/split_lookup.rs:211-212`);
* the bits of a binding, which `bind_range` and `Layout::bound` refuse outside
  `1..=Fp::NUM_BITS` (`circuit/binary_circuit/mod.rs:481-483`, `circuit/layout.rs:650-652`);
* a width of a word addition, which is 64 at most: `add_words` refuses another word than one of
  32 or 64 bits and another number of words than 2 or 3
  (`circuit/binary_circuit/word_additions.rs:112-114`, `:141-152`).

halo2's `Slot::read` fills four words of 64 bits (`circuit/relation/mod.rs:281-287`), so it
reads the first 256 bits of a slot, and its verifier admits a slot of up to 260
(`proof/reductions/fp64_bit_sumcheck.rs:78`). -/
def Relation.slotsWithinField (r : Relation) : Bool :=
  r.slots.all fun slot => slot.width ≤ 255

/-- Whether every derived wire of a binary circuit names only derived wires before itself. The
derived wires start at byte 30 of the circuit's bytes, after a tag of 22 bytes and their number.
A circuit without derived wires has another tag, and `derived` is 0.

halo2 checks the form of a derived wire before it adds the wire, against the number of derived
wires that there are then (`BinaryCircuitBuilder::derive`, `circuit/binary_circuit/mod.rs:635-647`,
with `validate`, `:581-594`). Its verifier computes the derived wires in their order and indexes
those that it has, so for a wire that names itself or a later one the index is out of range
(`project_constants`, `:188-197`, and `BinaryEvaluation::evaluate` with `evaluate_affine`,
`proof/reductions/binary_sumcheck.rs:383-396`). `RingSwitch.Circuit.derive` gives such a wire
the value zero. -/
def Relation.BinarySection.derivedInOrder (binary : Relation.BinarySection) : Bool :=
  Relation.Reader.derivedInOrder binary.bytes binary.derived 0 30

/-- The binary section that the reader gives for bytes that hold a binary circuit, its placement
if it has one, and nothing else, with `start` as the first bit: those bytes, and what is counted
in them. It is `none` if the bytes are not that, read from the first to the last. -/
def Relation.BinarySection.ofBytes (start : ℕ) (bytes : ByteArray) :
    Option Relation.BinarySection :=
  match ((Relation.Reader.binaryCircuit start).run bytes).run 0 with
  | .ok (binary, last) => if last = bytes.size then some binary else none
  | .error _ => none

/-- Whether the binary section of a compiled circuit is what the reader gives for the section's
own first bit and bytes (`Relation.BinarySection.ofBytes`). `Relation.encode` writes those two
and not the section's eight counts, so a compiled circuit with other counts has the same bytes
and the same digest. One of the eight is the number of bits of the arithmetic witness, which
the layout of the BitZ reduction is derived from. -/
def Relation.binaryCounted (r : Relation) : Bool :=
  r.binary.all fun binary =>
    Relation.BinarySection.ofBytes binary.start binary.bytes == some binary

/-- Read a compiled circuit from its bytes, all of them: bytes after the last part are refused.
So are shapes that no compiled circuit of halo2 has: a product with fewer than two forms
(`Relation.productsHaveTwoForms`), a query of a point selection whose first equation is odd
(`Relation.evenEquations`), a slot wider than 255 bits (`Relation.slotsWithinField`), and a
derived wire of the binary circuit that names itself or a later derived wire
(`Relation.BinarySection.derivedInOrder`). The binary circuit is counted a second time, in its
own bytes, and a circuit whose section is not what that gives is refused
(`Relation.binaryCounted`). `Relation.parse` checks what this reads. -/
def Relation.read (bytes : ByteArray) : Except String Relation := do
  let (relation, last) ← (Relation.Reader.relation.run bytes).run 0
  if last ≠ bytes.size then
    throw s!"the compiled circuit has {bytes.size - last} bytes after its last part"
  if !relation.productsHaveTwoForms then
    throw "a product of the compiled circuit has fewer than two forms"
  if !relation.evenEquations then
    throw "the first equation of a query of a point selection is odd"
  if !relation.binaryCounted then
    throw "the binary circuit, counted in its own bytes, is not what was read"
  if !relation.slotsWithinField then
    throw "a slot of the compiled circuit is wider than 255 bits"
  if !relation.binary.all (·.derivedInOrder) then
    throw "a derived wire of the binary circuit names itself or a later derived wire"
  return relation

/-- Whether every index of the Pallas side of a compiled circuit names something that the circuit
has: the slot of every term, the equation of every product, public cell, bit product and query,
the slots of a bit product and of a query, the equation after a query's, which is that of its
second coordinate, and the cell of a public cell, which is a cell of an instance column. halo2's
compiler builds a circuit that way, and its verifier indexes without asking. -/
def Relation.inRange (r : Relation) : Bool :=
  let slot (index : ℕ) : Bool := index < r.slots.size
  let equation (index : ℕ) : Bool := index < r.equations.size
  let form (terms : List Relation.Term) : Bool := terms.all (slot ·.slot)
  r.equations.all (form ·.linear)
    && r.products.all (fun product => equation product.equation && product.forms.all form)
    && r.publicCells.all (fun cell =>
      equation cell.equation && r.adviceLength ≤ cell.cell
        && cell.cell - r.adviceLength < r.rows * r.instanceColumns)
    && r.bitProducts.all (fun product =>
      equation product.equation && slot product.output && slot product.left
        && slot product.right)
    && r.selections.all (fun selection => selection.rows.all fun row =>
      equation (row.equation + 1) && (row.low ++ row.middle ++ row.high).all (·.all slot))

/-- **Read a compiled circuit from its bytes.** What `Relation.read` reads is written again, and
it is refused if that does not give the bytes back. It is also refused if an index of its Pallas
side names nothing that the circuit has (`Relation.inRange`). `Relation.read` refuses the other
shapes that halo2 cannot build, and counts the binary circuit a second time. -/
def Relation.parse (bytes : ByteArray) : Except String Relation := do
  let relation ← Relation.read bytes
  if !relation.inRange then throw "an index of the compiled circuit is out of range"
  if relation.encode = bytes then return relation
  else throw "the compiled circuit, written again, is not the bytes that were read"

/-- **What is read is what was written.** A compiled circuit that `parse` returns encodes to the
bytes that it was read from. -/
theorem Relation.encode_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : r.encode = bytes := by
  unfold Relation.parse at h
  cases hread : Relation.read bytes with
  | error message =>
    rw [hread] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok relation =>
    rw [hread] at h
    by_cases hrange : relation.inRange = true
    · by_cases hbytes : relation.encode = bytes
      · have hr : relation = r := by
          simpa [bind, Except.bind, hrange, hbytes, pure, Except.pure] using h
        rw [← hr]
        exact hbytes
      · exact absurd h
          (by simp [bind, Except.bind, hrange, hbytes, throw, throwThe, MonadExceptOf.throw])
    · exact absurd h
        (by simp [bind, Except.bind, hrange, throw, throwThe, MonadExceptOf.throw])

/-- **The bytes fix a compiled circuit that `parse` returns.** Two compiled circuits that `parse`
returns and that have the same bytes are equal: each was read from its bytes, so both were read
from the same. Without `parse` it fails: `Relation.encode` gives two compiled circuits the same
bytes if they differ by `2 ^ 64` in a number. -/
theorem Relation.eq_of_encode_eq_of_parse {bytes₁ bytes₂ : ByteArray} {r₁ r₂ : Relation}
    (h₁ : Relation.parse bytes₁ = .ok r₁) (h₂ : Relation.parse bytes₂ = .ok r₂)
    (h : r₁.encode = r₂.encode) : r₁ = r₂ := by
  have hbytes : bytes₁ = bytes₂ := by
    rw [← Relation.encode_of_parse h₁, ← Relation.encode_of_parse h₂, h]
  rw [hbytes, h₂] at h₁
  exact (Except.ok.inj h₁).symm

/-! ## The circuit digest -/

/-- The context string of the circuit digest (`CIRCUIT_DIGEST_CONTEXT` in
`halo2_proofs/src/plonk/hinoki/proof/keygen.rs`). -/
def circuitDigestContext : String := "zcash/halo2-bitz/native-pallas-key/v1"

/-- **The circuit digest of a compiled circuit** (`relation_digest`): BLAKE3's key derivation,
under `circuitDigestContext`, of the bytes of the compiled circuit. It is computed chunk by
chunk, from the byte array. -/
def Relation.digest (r : Relation) : Vector UInt8 32 :=
  ((Hash.Blake3.Mode.deriveKey circuitDigestContext.toUTF8.toList).rootOfBytes r.encode).digest

/-- The circuit digest is BLAKE3's hash of the list of the bytes of the compiled circuit, as
`PQZcash/Hash/Blake3.lean` defines it. -/
theorem Relation.digest_eq (r : Relation) :
    r.digest = ((Hash.Blake3.Mode.deriveKey circuitDigestContext.toUTF8.toList).root
      r.encode.data.toList).digest := by
  rw [Relation.digest, Hash.Blake3.Mode.rootOfBytes_eq]

/-! ## A small circuit

A compiled circuit with every part. `#guard` evaluates each test when this file is built: the
circuit is read back from its bytes, and bytes that are not the bytes of a compiled circuit are
refused. These are tests and prove nothing. The kernel does not run them: it takes several
gigabytes for a circuit of 500 bytes. -/

namespace Relation

/-- The bytes of a binary circuit of one bit, with no wire, gate or binding. -/
def testBinaryBytes : ByteArray :=
  putU64 (putU64 (putU64 (putU64 "bitz-binary-circuit-v1".toUTF8 1) 0) 0) 0

/-- A compiled circuit with every part: two slots, two equations, a product of three forms, a
public cell, a declared shape, a binary circuit, a bit product, and a point selection of one
query. -/
def testRelation : Relation where
  bits := 12
  rows := 8
  adviceLength := 3
  slots := #[{ bit := 0, width := 4 }, { bit := 4, width := 8 }]
  equations := #[{ constant := 7, linear := [{ slot := 0, coefficient := -1 }] },
    { constant := 0, linear := [] }]
  factored := true
  products := #[{
    equation := 0
    forms := [[{ slot := 0, coefficient := 2 }], [{ slot := 1, coefficient := 3 }], []]
    coefficient := 5 }]
  publicCells := #[{ equation := 0, cell := 9 }]
  instanceColumns := 2
  instanceRule := .shape [[.unsigned 128, .field], [.signed 64]]
  binary := some {
    start := 11
    bytes := testBinaryBytes
    bits := 1
    derived := 0
    inputs := 0
    gates := 0
    products := 0
    additions := 0
    bindings := 0
    arithmeticBits := none }
  bitProducts := #[{ equation := 0, output := 1, left := 0, right := 1 }]
  selections := #[{
    coefficients := List.replicate 2048 4
    rows := [{
      equation := 0
      low := List.replicate 8 none
      middle := some 1 :: List.replicate 7 none
      high := List.replicate 16 (some 0) }] }]

-- The small circuit is read back from its bytes.
#guard Relation.parse testRelation.encode = .ok testRelation

-- With `2 ^ 64` more witness bits it has the same bytes: the bytes fix a compiled circuit that
-- is read, and not every compiled circuit.
#guard ({ testRelation with bits := testRelation.bits + 2 ^ 64 } : Relation).encode
  = testRelation.encode

/-- The bytes of a binary circuit of two bits with a derived wire, which is the first bit, and
one gate. The gate's output is the second bit, and its linear form has two wires: the bit
`slot`, and the derived wire `index`. -/
def testWiredBytes (slot index : ℕ) (tag : UInt8 := 1) : ByteArray :=
  let derived := putU32 ((putU64 ((putU64 "bitz-binary-circuit-v2".toUTF8 1).push 0) 1).push 0) 0
  let head := putU64 (putU32 (putU64 (putU64 derived 2) 1) 0) 1
  let gate := putU64 ((putU64 (putU32 head 1) 1).push 0) 2
  let wires := putU32 ((putU32 (gate.push 0) slot).push tag) index
  putU64 (wires.push 0) 0

/-- The small circuit with that binary circuit. -/
def testWired (slot index : ℕ) (tag : UInt8 := 1) : Relation :=
  { testRelation with
    binary := some {
      start := 11
      bytes := testWiredBytes slot index tag
      bits := 2
      derived := 1
      inputs := 1
      gates := 1
      products := 0
      additions := 0
      bindings := 0
      arithmeticBits := none } }

-- With wires that name the first bit and the derived wire, it is read back.
#guard Relation.parse (testWired 0 0).encode = .ok (testWired 0 0)

/-- The bytes of a binary circuit of one bit with two derived wires and no gate. The first
derived wire has one wire, which is the bit `index` for the `kind` 0 and the derived wire `index`
for the `kind` 1. The second is the first. -/
def testDerivedBytes (kind : UInt8) (index : ℕ) : ByteArray :=
  let first :=
    putU32 ((putU64 ((putU64 "bitz-binary-circuit-v2".toUTF8 2).push 0) 1).push kind) index
  let second := putU32 ((putU64 (first.push 0) 1).push 1) 0
  putU64 (putU64 (putU64 (putU64 second 1) 0) 0) 0

/-- The small circuit with that binary circuit. -/
def testDerived (kind : UInt8) (index : ℕ) : Relation :=
  { testRelation with
    binary := some {
      start := 11
      bytes := testDerivedBytes kind index
      bits := 1
      derived := 2
      inputs := 0
      gates := 0
      products := 0
      additions := 0
      bindings := 0
      arithmeticBits := none } }

-- With a first derived wire that is the bit, it is read back: the second names the first.
#guard Relation.parse (testDerived 0 0).encode = .ok (testDerived 0 0)

-- With a first derived wire that is itself, or that is the second, it is refused. Both name a
-- derived wire that the circuit has.
#guard (Relation.parse (testDerived 1 0).encode).toOption.isNone
#guard (Relation.parse (testDerived 1 1).encode).toOption.isNone

-- A binary circuit of one bit that has the tag of a circuit with derived wires and none of
-- them is refused. With the other tag, and without the number of the derived wires, it is the
-- binary circuit of the small circuit.
#guard
  let tagged := putU64 (putU64 (putU64 (putU64 (putU64 "bitz-binary-circuit-v2".toUTF8 0) 1) 0) 0) 0
  (Relation.parse ({ testRelation with
    binary := testRelation.binary.map ({ · with bytes := tagged }) } : Relation).encode
      ).toOption.isNone

/-- The bytes of a binary circuit of two bits that is placed apart: no gate, a word addition of
two input bits, which are a constant and the first bit, a binding, and a placement with an
arithmetic witness of 8 bits, an address, and two bindings, to a cell and to a constant. -/
def testPlacedBytes : ByteArray :=
  let circuit := putU64 (putU64 (putU64 "bitz-binary-circuit-v1".toUTF8 2) 0) 0
  let addition := putU64 (putLE (putU64 (circuit ++ "bitz-word-additions-v1".toUTF8) 1) 32 0) 2
  let bindings := putLE (putU64 (putU32 ((addition.push 1).push 2) 0) 1) 32 0
  let placement := putLE (putU64 (bindings ++ "separated binary witness v1".toUTF8) 8) 16 0
  let addresses := putU64 (putU32 (putU64 placement 1) 0) 2
  let cell := putLE ((putLE addresses 16 0).push 0) 16 0
  putLE ((putLE cell 16 0).push 1) 32 0

/-- The small circuit with that binary circuit. -/
def testPlaced : Relation :=
  { testRelation with
    binary := some {
      start := 11
      bytes := testPlacedBytes
      bits := 2
      derived := 0
      inputs := 0
      gates := 0
      products := 0
      additions := 1
      bindings := 1
      arithmeticBits := some 8 } }

-- It is read back: the reader counts the word addition, the binding and the bits of the
-- arithmetic witness, and counts the same in the section's bytes read alone.
#guard Relation.parse testPlaced.encode = .ok testPlaced

-- Without the number of bits of the arithmetic witness, with another one, or with another
-- count of its bindings, it has the same bytes, and it is not what the reader counts in them.
#guard
  let counts (change : BinarySection → BinarySection) : Relation :=
    { testPlaced with binary := testPlaced.binary.map change }
  [counts ({ · with arithmeticBits := none }), counts ({ · with arithmeticBits := some 9 }),
      counts ({ · with bindings := 2 })].all fun other =>
    other.encode = testPlaced.encode && !other.binaryCounted

-- With a wire that names a third bit, or a second derived wire, or with another tag than 0 and
-- 1, it is refused.
#guard (Relation.parse (testWired 2 0).encode).toOption.isNone
#guard (Relation.parse (testWired 0 1).encode).toOption.isNone
#guard (Relation.parse (testWired 0 0 2).encode).toOption.isNone

-- So is the same circuit with no optional part.
#guard
  let plain : Relation := { testRelation with
    factored := false
    products := #[{
      equation := 0
      forms := [[], [{ slot := 1, coefficient := 3 }]]
      coefficient := 1 }]
    publicCells := #[]
    instanceColumns := 0
    instanceRule := .none
    binary := none
    bitProducts := #[]
    selections := #[] }
  Relation.parse plain.encode = .ok plain

-- With a byte after it, it is refused.
#guard (Relation.parse (testRelation.encode.push 0)).toOption.isNone

-- With a term that names a third slot, or a product on a third equation, it is refused: the
-- circuit has two slots and two equations.
#guard (Relation.parse ({ testRelation with
  equations := #[{ constant := 7, linear := [{ slot := 2, coefficient := -1 }] },
    { constant := 0, linear := [] }] } : Relation).encode).toOption.isNone
#guard (Relation.parse ({ testRelation with
  products := #[{ equation := 2, forms := [[], [], []], coefficient := 5 }] }
    : Relation).encode).toOption.isNone

-- With a product of one form, or of none, it is refused: a product of halo2 has two at least.
#guard (Relation.parse ({ testRelation with
  products := #[{ equation := 0, forms := [[]], coefficient := 5 }] } : Relation).encode
    ).toOption.isNone
#guard (Relation.parse ({ testRelation with
  products := #[{ equation := 0, forms := [], coefficient := 5 }] } : Relation).encode
    ).toOption.isNone

-- With a third equation and its query on the equations 1 and 2, it is refused: halo2 gives a
-- query an even equation and the next. With the query on the equations 0 and 1 it is read back.
#guard
  let longer : Relation := { testRelation with
    equations := testRelation.equations.push { constant := 0, linear := [] } }
  let odd : Relation := { longer with
    selections := longer.selections.map fun selection =>
      { selection with rows := selection.rows.map fun row => { row with equation := 1 } } }
  Relation.parse longer.encode = .ok longer && (Relation.parse odd.encode).toOption.isNone

-- With a slot of 256 bits it is refused: halo2 builds none that is wider than the 255 bits of a
-- field element. With one of 255 bits it is read back.
#guard
  let wide (width : ℕ) : Relation :=
    { testRelation with slots := #[{ bit := 0, width := 4 }, { bit := 4, width := width }] }
  Relation.parse (wide 255).encode = .ok (wide 255)
    && (Relation.parse (wide 256).encode).toOption.isNone

-- Without its last byte, it is refused.
#guard (Relation.parse
  (testRelation.encode.extract 0 (testRelation.encode.size - 1))).toOption.isNone

-- With a coefficient that is not below the modulus, it is refused: the constant of its equation
-- is the 32 bytes after the eight numbers and the two slots, and here they are all ones.
#guard (Relation.parse ((testRelation.encode.extract 0 96 ++ ByteArray.mk (Array.replicate 32 255))
  ++ testRelation.encode.extract 128 testRelation.encode.size)).toOption.isNone

end Relation

end PQZcash.Hinoki

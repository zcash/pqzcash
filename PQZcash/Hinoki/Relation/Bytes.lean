import PQZcash.Hash.Blake3.Bytes
import PQZcash.Hinoki.Relation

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
which is the rule of `validate` in
`halo2_proofs/src/plonk/hinoki/circuit/binary_circuit/mod.rs`. The other numbers of the binary
circuit are not checked against each other: the outputs of its gates, its inputs, its word
additions and its bindings.

## What is proved, and what is checked

`parse` writes what it has read again, and refuses bytes that are not what `encode` gives for it.
So a compiled circuit that `parse` returns encodes to the bytes that it was read from
(`Relation.encode_of_parse`), and its digest is the hash of those bytes: the reader is not
trusted to be right, and a wrong reading is refused. It is not proved that `parse` takes every
encoding, or that two compiled circuits have different bytes.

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
/-- **The bytes of a compiled circuit**, which the circuit digest hashes (`relation_input`). -/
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

/-- Read the binary circuit's part: the first bit, then the circuit, and its placement if the
binary witness is separated (`BinaryCircuit::absorb` and `SeparatedBinary::absorb`). The parts
are counted and passed over, and their bytes are kept. Every wire is read, and a circuit with a
wire that names a bit or a derived wire that it does not have is refused. Of a placement, the
number of bits of the arithmetic witness is read, which is its first number. -/
def binarySection : Reader BinarySection := do
  let start ← u64
  let first ← get
  let hasDerived ← tag? "bitz-binary-circuit-v2"
  let mut derived := 0
  let mut needs : WireNeeds := { bits := 0, derived := 0 }
  if hasDerived then
    derived ← u64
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

/-- Read a compiled circuit from its bytes, all of them: bytes after the last part are refused.
`Relation.parse` checks what this reads. -/
def Relation.read (bytes : ByteArray) : Except String Relation := do
  let (relation, last) ← (Relation.Reader.relation.run bytes).run 0
  if last = bytes.size then return relation
  else throw s!"the compiled circuit has {bytes.size - last} bytes after its last part"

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
side names nothing that the circuit has (`Relation.inRange`). -/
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

-- Without its last byte, it is refused.
#guard (Relation.parse
  (testRelation.encode.extract 0 (testRelation.encode.size - 1))).toOption.isNone

-- With a coefficient that is not below the modulus, it is refused: the constant of its equation
-- is the 32 bytes after the eight numbers and the two slots, and here they are all ones.
#guard (Relation.parse ((testRelation.encode.extract 0 96 ++ ByteArray.mk (Array.replicate 32 255))
  ++ testRelation.encode.extract 128 testRelation.encode.size)).toOption.isNone

end Relation

end PQZcash.Hinoki

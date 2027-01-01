module

public import PQZcash.Hinoki.Bitz.Claim
public import PQZcash.Hinoki.Relation.Bytes
meta import PQZcash.Hinoki.Bitz.Claim

@[expose] public section

/-!
# The binary circuit, read from its bytes

A key holds its binary circuit as the bytes that the circuit digest hashes
(`PQZcash/Hinoki/Relation.lean`). The sixth stage of Hinoki's verifier needs two values of it,
and this file computes both by reading the bytes, one gate after another.

## The circuit

The binary circuit is a list of gates over bits. A gate says that its output bit is an affine
form of bits plus, for some gates, the product of two more affine forms. An affine form is a
constant and a list of wires. A wire is a bit of the circuit or a derived wire, which is itself
an affine form of bits and of earlier derived wires.

The verifier batches the gates with weights that it samples, and what is left is a claim that a
weighted sum of the witness bits is a target. So it needs:

* the constant of that sum, which goes into the target (`Circuit.constant`);
* the value of the bits' weights at one point of the witness grid (`Circuit.linear`). It never
  needs the weights themselves.

Both are one pass over the gates, `Circuit.pass`, which takes a value for each bit of the circuit
and a value for the constant of a form. With zero for every bit and one for the constant it gives
the first. With the value of each bit's place at the point, and zero for the constant, it gives
the second.

## The Rust

The specification, `writeups/PIOP.md` of halo2, says of this only that the sumcheck "reduces the
hash checks to a claim on committed bits". So everything here follows the Rust alone, under
`halo2_proofs/src/plonk/hinoki/`:

| Here | The Rust |
| --- | --- |
| `Circuit.read?` | `BinaryCircuit::absorb`, `SeparatedBinary::absorb`, which write the bytes |
| `Halves` | `GateWeights` in `proof/reductions/binary_sumcheck.rs` |
| `Circuit.form` | `evaluate_affine`, with `fold_wires` |
| `Circuit.pass` | `BinaryEvaluation::evaluate`, with `evaluate_blocks` |
| `Circuit.constant` | `BinaryEvaluation::constant`, with `project_constants` |
| `Circuit.slotValues`, `Circuit.linear` | `BinaryWeights::evaluate`, for the verifier |
| `Circuit.address` | `SeparatedBinary::address` |

The pass differs from the Rust in four ways, none of which changes what a field gives.

* The Rust keeps the gates as a structure, and its pass walks that. Here the pass walks the
  bytes, which are the same gates in the same order.
* The Rust takes the constant from a list of the gates whose forms have a constant, which key
  generation makes, and sums the weights of those gates one by one. Here the constant is the
  pass itself at the witness that is all zeros: the same sum, taken block by block.
* For the right factor of a product, the Rust multiplies the two weights and then the value.
  Here the value is multiplied by one weight and then by the other, so that a value of zero or
  one costs no product.
* The Rust runs the pass in several threads and adds what they return. Here it is the pass of
  one thread.

## Eight bytes at a time

Under Lean's interpreter the pass spends its time on reading the 45 million wires of the
Recovery key. So it reads a wire with one call of the core library that takes eight bytes
(`load`), wherever eight bytes are left. `wiresTagged` and `wiresPlain` do that, and `wires`
reads byte by byte.

## Bytes that are no circuit

The pass is for a circuit that `Circuit.read?` returns. The parts of such a circuit end where
its bytes do, so each of its forms ends within the bytes. In other bytes a form could spell any
number of wires. Where the pass reads byte by byte, it reads no more wires than the bytes after
the form hold (`Circuit.wiresLeft`), which leaves out no wire of a form that ends within the
bytes (`Circuit.min_wiresLeft`). So a form costs no more work than the bytes are long, on any
bytes. A pass that read a form at a wrong place would read as many wires as the bytes there
happen to spell: with the bound, a test of such a pass fails, where it would not end.

## What is proved, and what is checked

Nothing is proved of what the pass computes. A value that was taken from the circuit before is
the circuit's answer (`Circuit.answerWith_eq`), and the pass with `F128.mulFast` is the pass
with the product of the field (`Circuit.answer_eq`).

`§ Small circuits` checks, when this file is built, that the pass over the bytes of a small
circuit gives the sum that it is for, which is written there from the circuit's structure with
no blocks. It also checks what `Circuit.read?` finds and refuses, that the two halves of an
equality table are the table, and that eight bytes in one call are the eight bytes.
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the pass on the Recovery key, where the recorded
runs have the constant in a target and the value at two points.

## What is not checked of a circuit

`Circuit.read?` finds the parts of a circuit in its bytes, and refuses bytes that do not end
where their parts end. It checks that the outputs of the gates, the addresses and the bindings
name bits that there are, that no binding is wider than 255 bits, and that the first witness
bit and the number of bits add up to less than `2 ^ 64`.

It does not read the wires: `Relation.parse` has, for the circuit of a key that it returns. A
wire that named no bit would count as zero here, where the Rust would stop. So would a wire of
a derived wire that named that derived wire or a later one (`Circuit.derive`). `Relation.parse`
returns no circuit with either (`Relation.BinarySection.derivedInOrder`, in
`PQZcash/Hinoki/Relation/Bytes.lean`).

It takes a circuit that has the tag of one with derived wires and none of them, which halo2
does not write. `Relation.parse` returns no such circuit either.
-/

namespace PQZcash.Hinoki.RingSwitch

open PQZcash.Fields

/-! ## Reading numbers -/

/-- The byte at `position`, as a number, and 0 past the end. -/
def byteAt (bytes : ByteArray) (position : ℕ) : ℕ := (bytes[position]?.getD 0).toNat

/-- The number that `width` bytes spell from `position`, least significant first. A byte past the
end counts as 0. -/
def numberAt (bytes : ByteArray) (position : ℕ) : ℕ → ℕ
  | 0 => 0
  | width + 1 => byteAt bytes position + 256 * numberAt bytes (position + 1) width

/-- The number that the eight bytes from `position` spell, least significant first, in one call
of the core library. It is for a position with eight bytes after it: with fewer,
`ByteArray.toUInt64LE!` gives 0. -/
def load (bytes : ByteArray) (position : ℕ) : ℕ :=
  (bytes.extract position (position + 8)).toUInt64LE!.toNat

/-- The number that the eight bytes from `position` spell, least significant first, wherever
`position` is: bytes past the end count as 0. -/
def wordAt (bytes : ByteArray) (position : ℕ) : ℕ :=
  if position + 8 ≤ bytes.size then load bytes position else numberAt bytes position 8

/-- Whether the bytes from `position` on start with a tag. -/
def hasTag (bytes : ByteArray) (position : ℕ) (tag : String) : Bool :=
  position + tag.toUTF8.size ≤ bytes.size
    && bytes.extract position (position + tag.toUTF8.size) == tag.toUTF8

/-! ## A circuit in its bytes -/

/-- What bits of the binary circuit are bound to (`BoundBits`). -/
inductive Bound
  /-- A cell of the Pallas circuit: the witness bits from `bit` on, `width` of them. -/
  | cell (bit width : ℕ)
  /-- A constant, as the integer that its 32 bytes spell, least significant first. -/
  | constant (value : ℕ)
  deriving DecidableEq

/-- A binding (`BinaryEquality`): `width` bits of the binary circuit, from its bit `start` on, are
the bits of a cell or of a constant, least significant first. -/
structure Binding where
  /-- The first bit, among the bits of the binary circuit. -/
  start : ℕ
  /-- The number of bits. -/
  width : ℕ
  /-- What the bits are bound to. -/
  bits : Bound
  deriving DecidableEq

/-- Where the bits of a binary circuit lie in the witness, for a circuit that is placed apart
from the arithmetic witness (`SeparatedBinary`). -/
structure Placement where
  /-- The first witness bit that the claim of the binary circuit may weigh (`projection_start`). -/
  projectionStart : ℕ
  /-- The first witness bit after the binary circuit's (`end`). -/
  stop : ℕ
  /-- Where the addresses are in the bytes: four bytes for each bit of the circuit, which spell
  the witness bit that it is. -/
  addressesAt : ℕ
  /-- The bindings. -/
  bindings : Array Binding

/-- A binary circuit, as the bytes that the circuit digest hashes, with the places of its parts
in them. -/
structure Circuit where
  /-- The bytes (`BinarySection.bytes`). -/
  bytes : ByteArray
  /-- Whether the circuit has derived wires. A wire is then five bytes, of which the first says
  whether it is derived, and four bytes if not. -/
  tagged : Bool
  /-- The first witness bit of the circuit, if it is not placed apart (`binary_start`). -/
  start : ℕ
  /-- The number of bits. -/
  bits : ℕ
  /-- The number of derived wires. -/
  derived : ℕ
  /-- Where the first derived wire is in the bytes. -/
  derivedAt : ℕ
  /-- The number of gates. -/
  gates : ℕ
  /-- Where the first gate is in the bytes. -/
  gatesAt : ℕ
  /-- The number of gates that have a product. -/
  products : ℕ
  /-- The placement, if the circuit is placed apart from the arithmetic witness. -/
  placement : Option Placement

namespace Circuit

/-- The number of bytes of a wire. -/
def wireBytes (tagged : Bool) : ℕ := if tagged then 5 else 4

/-- The position after the affine form at `position`: a byte for its constant, eight for the
number of its wires, and the wires. -/
def afterForm (bytes : ByteArray) (tagged : Bool) (position : ℕ) : ℕ :=
  position + 9 + wordAt bytes (position + 1) * wireBytes tagged

/-- The position after `count` affine forms from `position`. -/
def afterForms (bytes : ByteArray) (tagged : Bool) : ℕ → ℕ → ℕ
  | 0, position => position
  | count + 1, position => afterForms bytes tagged count (afterForm bytes tagged position)

/-- The gates of a circuit, passed over: where they end, how many have a product, and whether
every gate was well formed. -/
structure Skipped where
  /-- The position after the gates. -/
  next : ℕ
  /-- The number of gates that have a product. -/
  products : ℕ
  /-- Whether the output of every gate names a bit of the circuit, and the byte that says
  whether a gate has a product is 0 or 1. -/
  valid : Bool

/-- Pass over `count` gates from `s.next`. A gate is the four bytes of its output, eight more in
a circuit with derived wires, its affine form, a byte that says whether it has a product, and
the two forms of the product if it has. -/
def skipGates (bytes : ByteArray) (tagged : Bool) (bits : ℕ) : ℕ → Skipped → Skipped
  | 0, s => s
  | count + 1, s =>
    let output := wordAt bytes s.next % 4294967296
    let flagAt := afterForm bytes tagged (s.next + if tagged then 12 else 4)
    let flag := byteAt bytes flagAt
    let valid := s.valid && decide (output < bits) && decide (flag ≤ 1)
    if flag = 1 then
      skipGates bytes tagged bits count
        { next := afterForms bytes tagged 2 (flagAt + 1), products := s.products + 1
          valid := valid }
    else skipGates bytes tagged bits count { s with next := flagAt + 1, valid := valid }

/-- The position after `count` bits of a word addition from `position`, or `none` if one of them
is no bit. A bit is a byte, which is 0 or 1 for a constant and 2 or 3 for a bit of the circuit,
whose four bytes follow. -/
def afterAdditionBits (bytes : ByteArray) : ℕ → ℕ → Option ℕ
  | 0, position => some position
  | count + 1, position =>
    let kind := byteAt bytes position
    if kind ≤ 1 then afterAdditionBits bytes count (position + 1)
    else if kind ≤ 3 then afterAdditionBits bytes count (position + 5)
    else none

/-- The position after `count` word additions from `position`, or `none` if one of them does not
fit the bytes. A word addition is five numbers, of which the last is the number of its bits, and
the bits. -/
def afterAdditions (bytes : ByteArray) : ℕ → ℕ → Option ℕ
  | 0, position => some position
  | count + 1, position =>
    let inputs := wordAt bytes (position + 32)
    if position + 40 + inputs ≤ bytes.size then
      (afterAdditionBits bytes inputs (position + 40)).bind (afterAdditions bytes count)
    else none

/-- The bindings of a placement, read: the bindings, and the position after them. -/
structure Bindings where
  /-- The bindings so far. -/
  found : Array Binding
  /-- The position after them. -/
  next : ℕ

/-- Read `count` bindings of a placement from `b.next`, or `none` if one of them is none. A
binding is its first bit and its width, and then a byte 0 and the first bit and the width of a
cell, or a byte 1 and the 32 bytes of a constant. -/
def readBindings (bytes : ByteArray) : ℕ → Bindings → Option Bindings
  | 0, b => some b
  | count + 1, b =>
    let start := wordAt bytes b.next
    let width := wordAt bytes (b.next + 8)
    match byteAt bytes (b.next + 16) with
    | 0 =>
      readBindings bytes count
        { found := b.found.push
            { start := start, width := width
              bits := .cell (wordAt bytes (b.next + 17)) (wordAt bytes (b.next + 25)) }
          next := b.next + 33 }
    | 1 =>
      readBindings bytes count
        { found := b.found.push
            { start := start, width := width, bits := .constant (numberAt bytes (b.next + 17) 32) }
          next := b.next + 49 }
    | _ => none

/-- Whether each of the `count` addresses from `position` is below `stop`. An address is four
bytes. -/
def addressesBelow (bytes : ByteArray) (stop : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, position =>
    wordAt bytes position % 4294967296 < stop && addressesBelow bytes stop count (position + 4)

/-- Read the placement of a circuit of `bits` bits from `position`, if the bytes go on with one,
and return it with the position after it. It is `none` if the bytes go on with a placement that
is not one for this circuit: it has an address for each bit, every address is below its end, and
a binding is of bits of the circuit, to a cell whose bits are below its end.

It is `none` as well for a binding wider than 255 bits, which halo2 cannot build: `bind_range`
refuses a binding outside `1..=Fp::NUM_BITS` (`circuit/binary_circuit/mod.rs:481-483`), and
`Layout::bound` refuses the same again (`circuit/layout.rs:650-652`). halo2's verifier reads bit
`i` of a constant from its 32 bytes, so it stops at bit 256 of a wider binding
(`BindingWeights::apply`, `proof/reductions/binary_sumcheck.rs:507`), where `boundConstant` takes
the bit for zero. -/
def readPlacement (bytes : ByteArray) (bits position : ℕ) : Option (Option Placement × ℕ) :=
  if hasTag bytes position "separated binary witness v1" then
    let header := position + 27
    let stop := wordAt bytes (header + 16)
    let addressesAt := header + 32
    let bindingsAt := addressesAt + 4 * bits
    let count := wordAt bytes bindingsAt
    if wordAt bytes (header + 24) = bits ∧ bindingsAt + 8 + 33 * count ≤ bytes.size
        ∧ addressesBelow bytes stop bits addressesAt then
      (readBindings bytes count { found := Array.mkEmpty count, next := bindingsAt + 8 }).bind
        fun bindings =>
          if bindings.found.all fun binding =>
              binding.start + binding.width ≤ bits && binding.width ≤ 255
                && match binding.bits with
                  | .cell bit width => bit + min binding.width width ≤ stop
                  | .constant _ => true then
            some (some
              { projectionStart := wordAt bytes (header + 8), stop := stop
                addressesAt := addressesAt, bindings := bindings.found }, bindings.next)
          else none
    else none
  else some (none, position)

/-- **Find the parts of a binary circuit in its bytes** (`BinaryCircuit::absorb` and
`SeparatedBinary::absorb`, which write them). The bytes are a tag, the derived wires in a
circuit that has them, the number of bits, the inputs, the gates, the word additions if there
are any, the bindings, and the placement if the circuit is placed apart. It is `none` if the
bytes are not those parts and nothing more, if they do not have the numbers of derived wires, of
bits, of gates and of products that the section counts, or if the output of a gate, an address
or a binding names a bit that there is not. The wires are not read.

It is `none` as well if the first witness bit and the number of bits add up to `2 ^ 64` or more.
halo2's verifier adds the two in a machine word before it looks at the placement, and refuses
every proof if the sum does not fit (`project`, `proof/reductions/binary_sumcheck.rs:580`),
where `reduce` compares the end of the placement alone. Key generation keeps the sum at most
the number of witness bits: it is that number for a circuit that is not placed apart, from a
checked sum (`circuit/relation/mod.rs:773-776`), and below an end that fits 32 bits for one that
is (`circuit/relation/separated_binary.rs:263-276`). -/
def read? (binary : Relation.BinarySection) : Option Circuit :=
  let bytes := binary.bytes
  let tagged := hasTag bytes 0 "bitz-binary-circuit-v2"
  if !tagged && !hasTag bytes 0 "bitz-binary-circuit-v1" then none
  else
    let derived := if tagged then wordAt bytes 22 else 0
    let derivedAt := if tagged then 30 else 22
    let bitsAt := afterForms bytes tagged binary.derived derivedAt
    let inputs := wordAt bytes (bitsAt + 8)
    let gatesAt := bitsAt + 16 + 4 * inputs + 8
    let skipped := skipGates bytes tagged binary.bits binary.gates
      { next := gatesAt, products := 0, valid := true }
    let additions :=
      if hasTag bytes skipped.next "bitz-word-additions-v1" then
        if wordAt bytes (skipped.next + 22) = binary.additions then
          afterAdditions bytes binary.additions (skipped.next + 30)
        else none
      else some skipped.next
    additions.bind fun bindingsAt =>
      (readPlacement bytes binary.bits (bindingsAt + 8 + 32 * wordAt bytes bindingsAt)).bind
        fun (placement, last) =>
          if derived = binary.derived ∧ wordAt bytes bitsAt = binary.bits
              ∧ wordAt bytes (gatesAt - 8) = binary.gates ∧ skipped.valid
              ∧ skipped.products = binary.products ∧ last = bytes.size
              ∧ binary.start + binary.bits < 2 ^ 64 then
            some
              { bytes := bytes, tagged := tagged, start := binary.start
                bits := binary.bits, derived := derived, derivedAt := derivedAt
                gates := binary.gates, gatesAt := gatesAt, products := skipped.products
                placement := placement }
          else none

/-- **The witness bit that a bit of the circuit is** (`SeparatedBinary::address`): its address in
the placement, or its place after the first bit of a circuit that is not placed apart. -/
def address (c : Circuit) (slot : ℕ) : ℕ :=
  match c.placement with
  | some placement => wordAt c.bytes (placement.addressesAt + 4 * slot) % 4294967296
  | none => c.start + slot

/-- The first witness bit after the circuit's: the end of its placement, or the bit after its
last one if it is not placed apart. The verifier refuses a circuit whose bits are not all in the
witness grid. -/
def stop (c : Circuit) : ℕ :=
  match c.placement with
  | some placement => placement.stop
  | none => c.start + c.bits

/-- The bindings of the circuit, and none for a circuit that is not placed apart. -/
def bindings (c : Circuit) : Array Binding := (c.placement.map (·.bindings)).getD #[]

/-- The number of bound bits: the widths of the bindings together. -/
def boundBits (c : Circuit) : ℕ := c.bindings.foldl (fun count binding => count + binding.width) 0

end Circuit

/-! ## The weights of the gates -/

/-- An equality table in two halves (`GateWeights`): the weights of the low coordinates of an
index, and those of the high ones. The weight of the index `i` is `low[i % low.size]` times
`high[i / low.size]`. -/
structure Halves where
  /-- The weights of the low coordinates. -/
  low : Array F128
  /-- The weights of the high coordinates. -/
  high : Array F128
  deriving DecidableEq

/-- The equality table of a point, in two halves (`GateWeights::factored`): the low half has the
first coordinates, one more than the high half if their number is odd. -/
def Halves.of (mul : F128 → F128 → F128) (point : List F128) : Halves :=
  let split := (point.length + 1) / 2
  { low := Bitz.eqTable mul (point.take split), high := Bitz.eqTable mul (point.drop split) }

/-- The weights that batch the gates of the binary circuit (`BinaryEvaluation`, without the
circuit). -/
structure Projection where
  /-- The weights of the gates: the equality table of the point that batches them. -/
  gate : Halves
  /-- The weights of the products: the equality table of the point that the sumcheck over the
  products ends at, the high half times `eta`. -/
  product : Halves
  /-- The challenge that joins the two factors of the products to the gates. -/
  eta : F128
  deriving DecidableEq

/-- **The products that a pass takes.** A pass multiplies the value of a form by the weight of a
place in a block of gates or of products, and takes a few products more for each block. The
three are apart so that a product by a weight, of which there are few, may be computed from a
table that is made once. -/
structure Scale where
  /-- The weight of place `place` of a block of gates, times a value. -/
  gate : ℕ → F128 → F128
  /-- The weight of place `place` of a block of products, times a value. -/
  product : ℕ → F128 → F128
  /-- A product of two elements. -/
  mul : F128 → F128 → F128

/-- A weight times a value, by `mul`, which is not asked for a value of zero or of one. -/
def timesValue (mul : F128 → F128 → F128) (weight value : F128) : F128 :=
  if value = 0 then 0 else if value = 1 then weight else mul weight value

/-- **The products of a pass, by a product of the field.** -/
def Scale.of (mul : F128 → F128 → F128) (weights : Projection) : Scale where
  gate place value := timesValue mul (weights.gate.low.getD place 0) value
  product place value := timesValue mul (weights.product.low.getD place 0) value
  mul := mul

namespace Circuit

/-! ## The value of a form -/

/-- **The sum of the values of `count` wires from `position`**, added to `sum`, byte by byte. A
wire of a circuit with derived wires is a byte, which is 0 for a bit of the circuit and 1 for a
derived wire, and the four bytes of an index. A wire that names nothing counts as zero. -/
def wires (bytes : ByteArray) (tagged : Bool) (slots derived : Array F128) : ℕ → ℕ → F128 → F128
  | 0, _, sum => sum
  | count + 1, position, sum =>
    if tagged then
      let index := numberAt bytes (position + 1) 4
      wires bytes tagged slots derived count (position + 5)
        (sum + if byteAt bytes position = 0 then slots.getD index 0 else derived.getD index 0)
    else
      wires bytes tagged slots derived count (position + 4)
        (sum + slots.getD (numberAt bytes position 4) 0)

/-- `wires` for a circuit with derived wires, eight bytes at a time. Every wire has to have
eight bytes after its first. -/
def wiresTagged (bytes : ByteArray) (slots derived : Array F128) : ℕ → ℕ → F128 → F128
  | 0, _, sum => sum
  | count + 1, position, sum =>
    let word := load bytes position
    let index := word / 256 % 4294967296
    wiresTagged bytes slots derived count (position + 5)
      (sum + if word % 256 = 0 then slots.getD index 0 else derived.getD index 0)

/-- `wires` for a circuit without derived wires, eight bytes at a time. Every wire has to have
eight bytes after its first. -/
def wiresPlain (bytes : ByteArray) (slots : Array F128) : ℕ → ℕ → F128 → F128
  | 0, _, sum => sum
  | count + 1, position, sum =>
    wiresPlain bytes slots count (position + 4)
      (sum + slots.getD (load bytes position % 4294967296) 0)

/-- The number of wires that the bytes from `position` on hold. -/
def wiresLeft (bytes : ByteArray) (tagged : Bool) (position : ℕ) : ℕ :=
  (bytes.size - position) / wireBytes tagged

/-- **The wires of a form that ends within the bytes are no more than the bytes hold.** So the
bound on the wires that `form` reads byte by byte leaves out no wire of such a form. -/
theorem min_wiresLeft {bytes : ByteArray} {tagged : Bool} {position count : ℕ}
    (h : position + count * wireBytes tagged ≤ bytes.size) :
    min count (wiresLeft bytes tagged position) = count := by
  have hwire : 0 < wireBytes tagged := by
    unfold wireBytes
    split <;> decide
  apply Nat.min_eq_left
  unfold wiresLeft
  rw [Nat.le_div_iff_mul_le hwire]
  omega

/-- The value of an affine form, and where the form ends. -/
structure Form where
  /-- The value. -/
  value : F128
  /-- The position after the form. -/
  next : ℕ

/-- **The value of the affine form at `position`** (`evaluate_affine`), for the values of the
bits and of the derived wires, and for the value `unit` of a constant: `unit` if the form has a
constant, plus the values of its wires. The wires are read eight bytes at a time if the bytes go
on for four bytes after the form, and byte by byte if not. Byte by byte, no more wires are read
than the bytes after the form's header hold, so that a form that runs past the end of the bytes
costs no more work than the bytes are long (`min_wiresLeft`). -/
def form (c : Circuit) (slots derived : Array F128) (unit : F128) (position : ℕ) : Form :=
  let count := wordAt c.bytes (position + 1)
  let next := position + 9 + count * wireBytes c.tagged
  let constant := if byteAt c.bytes position = 0 then 0 else unit
  { value :=
      if next + 4 ≤ c.bytes.size then
        if c.tagged then wiresTagged c.bytes slots derived count (position + 9) constant
        else wiresPlain c.bytes slots count (position + 9) constant
      else
        wires c.bytes c.tagged slots derived
          (min count (wiresLeft c.bytes c.tagged (position + 9))) (position + 9) constant
    next := next }

/-- The values of the derived wires so far, and where the next one is in the bytes. -/
structure Derived where
  /-- The values. -/
  values : Array F128
  /-- The position of the next derived wire. -/
  next : ℕ

/-- **The values of `count` more derived wires**: each is the value of its affine form, over the
bits and the derived wires before it. A wire of the form that names a derived wire that is not
before it counts as zero. The Rust would stop there, and `Relation.parse` returns no circuit
with such a wire. -/
def derive (c : Circuit) (slots : Array F128) (unit : F128) : ℕ → Derived → Derived
  | 0, d => d
  | count + 1, d =>
    let value := c.form slots d.values unit d.next
    derive c slots unit count { values := d.values.push value.value, next := value.next }

/-! ## The pass -/

/-- The sums of a pass, at a gate (`evaluate_blocks`). -/
structure Sums where
  /-- The sum of the blocks that are done. -/
  total : F128
  /-- The sum over the gates of the block of gates so far, each by the weight of its place. -/
  gates : F128
  /-- The sum over the left factors since a block of products ended. -/
  left : F128
  /-- The sum over the right factors since a block of products or of gates ended. -/
  right : F128
  /-- The number of gates so far that have a product. -/
  products : ℕ
  /-- The position of the next gate. -/
  next : ℕ

/-- **One gate of a pass**, the gate `index` of `count`.

The gate's value is that of its output bit plus that of its affine form, and joins the sum of its
block with the weight of its place. If the gate has a product, the values of the two factors
join their sums with the weight of the product's place, the right one also with the weight of
the gate's place. When a block of products ends, the two sums join the total with the high
weight of that block, the right one also with `eta` times the high weight of the gate's block.
When a block of gates ends, its sum joins the total with the block's high weight, and so does
what there is of the right sum. -/
def gate (c : Circuit) (s : Scale) (w : Projection) (slots derived : Array F128) (unit : F128)
    (count index : ℕ) (sums : Sums) : Sums :=
  let place := index % w.gate.low.size
  let high := w.gate.high.getD (index / w.gate.low.size) 0
  let output := wordAt c.bytes sums.next % 4294967296
  let linear := c.form slots derived unit (sums.next + if c.tagged then 12 else 4)
  let gates := sums.gates + s.gate place (slots.getD output 0 + linear.value)
  let after : Sums :=
    if byteAt c.bytes linear.next = 1 then
      let left := c.form slots derived unit (linear.next + 1)
      let right := c.form slots derived unit left.next
      let productPlace := sums.products % w.product.low.size
      let lefts := sums.left + s.product productPlace left.value
      let rights := sums.right + s.product productPlace (s.gate place right.value)
      if productPlace + 1 = w.product.low.size then
        let productHigh := w.product.high.getD (sums.products / w.product.low.size) 0
        { total := sums.total + s.mul lefts productHigh
            + s.mul rights (s.mul productHigh (s.mul w.eta high))
          gates := gates, left := 0, right := 0, products := sums.products + 1
          next := right.next }
      else
        { sums with
          gates := gates, left := lefts, right := rights, products := sums.products + 1
          next := right.next }
    else { sums with gates := gates, next := linear.next + 1 }
  if place + 1 = w.gate.low.size ∨ index + 1 = count then
    let total := after.total + s.mul after.gates high
    { after with
      total :=
        if after.products % w.product.low.size = 0 then total
        else
          total + s.mul after.right
            (s.mul (w.product.high.getD (after.products / w.product.low.size) 0)
              (s.mul w.eta high))
      gates := 0, right := 0 }
  else after

/-- The gates from `index` on, `remaining` of them, of `count`. -/
def gatesFrom (c : Circuit) (s : Scale) (w : Projection) (slots derived : Array F128)
    (unit : F128) (count : ℕ) : ℕ → ℕ → Sums → Sums
  | 0, _, sums => sums
  | remaining + 1, index, sums =>
    gatesFrom c s w slots derived unit count remaining (index + 1)
      (c.gate s w slots derived unit count index sums)

/-- **A pass over the circuit** (`BinaryEvaluation::evaluate`, with `evaluate_blocks`), for the
weights that batch the gates, the value of each bit of the circuit, and the value `unit` of a
form's constant. The derived wires get their values first, and then the gates are taken one
after another. What is left of the sum of the left factors joins the total at the end.

The pass is for one sum: over the gates, the weight of the gate times the value of its output
plus its form, and over the products, the weight of the product times the value of the left
factor, and times `eta`, the weight of the product's gate and the value of the right factor.
That it is that sum is checked on small circuits (`§ Small circuits`), and proved in
`PQZcash/Hinoki/Soundness/BinaryGates/Pass.lean` (`RingSwitch.Gates.pass_eq_flat`). -/
def pass (c : Circuit) (s : Scale) (w : Projection) (slots : Array F128) (unit : F128) : F128 :=
  let derived :=
    c.derive slots unit c.derived { values := Array.mkEmpty c.derived, next := c.derivedAt }
  let sums := c.gatesFrom s w slots derived.values unit c.gates c.gates 0
    { total := 0, gates := 0, left := 0, right := 0, products := 0, next := c.gatesAt }
  if sums.products % w.product.low.size = 0 then sums.total
  else
    sums.total
      + s.mul sums.left (w.product.high.getD (sums.products / w.product.low.size) 0)

/-- **The constant of the claim of the binary circuit** (`BinaryEvaluation::constant`): the pass
at the witness that is all zeros, with one for the constant of a form. A form then has the value
of its constant with those of its derived wires, which is what key generation keeps of it
(`project_constants`), and the pass sums the weights of the gates and of the factors that have
one. -/
def constant (c : Circuit) (s : Scale) (w : Projection) : F128 :=
  c.pass s w (Array.replicate c.bits 0) 1

/-- **The value of each bit of the circuit at a point of the witness grid**
(`BinaryWeights::evaluate`): the weight of the bit's column times the weight of its row, for the
weights of the rows and of the columns at the point. -/
def slotValues (c : Circuit) (mul : F128 → F128 → F128) (rows columns : Array F128) :
    Array F128 :=
  (Array.range c.bits).map fun slot =>
    let bit := c.address slot
    mul (columns.getD (bit / rows.size) 0) (rows.getD (bit % rows.size) 0)

/-- **The value of the weights that the gates give the witness bits, at a point of the witness
grid** (`BinaryEvaluation::evaluate`): the pass at the values of the bits' places, with zero for
the constant of a form. A pass is linear in the values of the bits, so this is the sum, over the
bits, of the bit's weight times the value of its place. -/
def linear (c : Circuit) (s : Scale) (w : Projection) (rows columns : Array F128) : F128 :=
  c.pass s w (c.slotValues s.mul rows columns) 0

end Circuit

/-! ## What the verifier asks of the circuit -/

/-- A value that the verifier takes from the binary circuit. -/
inductive Query
  /-- The constant of the claim, for the weights that batch the gates. -/
  | constant (weights : Projection)
  /-- The value of the weights of the witness bits at a point, for the weights that batch the
  gates and the weights of the rows and of the columns at the point. -/
  | linear (weights : Projection) (rows columns : Array F128)
  deriving DecidableEq

/-- **What the verifier takes from the binary circuit**, with the product `mul`. -/
def Circuit.answerBy (mul : F128 → F128 → F128) (c : Circuit) : Query → F128
  | .constant weights => c.constant (Scale.of mul weights) weights
  | .linear weights rows columns => c.linear (Scale.of mul weights) weights rows columns

/-- **What the verifier takes from the binary circuit**: computed with `F128.mulFast`. -/
def Circuit.answer (c : Circuit) (query : Query) : F128 := c.answerBy F128.mulFast query

/-- **The verifier's values are the ones that the product of the field gives.** `F128.mulFast`
is that product, so a pass with it is the pass with the field's own. -/
theorem Circuit.answer_eq : Circuit.answer = Circuit.answerBy (· * ·) := by
  funext c query
  rw [Circuit.answer, F128.mulFast_eq_mul]

/-- A value that was taken from the binary circuit before, with what was asked. -/
structure Answer where
  /-- What was asked. -/
  query : Query
  /-- The value. -/
  value : F128
  deriving DecidableEq

/-- A value that was taken before for the same question, or what `answer` gives. -/
def answerOr (known : List Answer) (answer : Query → F128) (query : Query) : F128 :=
  match known.find? (·.query = query) with
  | some found => found.value
  | none => answer query

/-- **A value that was taken before is the value.** If each known value is what `answer` gives
for its question, then `answerOr` is `answer`. -/
theorem answerOr_eq {known : List Answer} {answer : Query → F128}
    (h : ∀ found ∈ known, found.value = answer found.query) : answerOr known answer = answer := by
  funext query
  unfold answerOr
  split
  · rename_i found hfound
    have hquery : found.query = query := by simpa using List.find?_some hfound
    rw [h found (List.mem_of_find?_eq_some hfound), hquery]
  · rfl

/-- What the verifier takes from the binary circuit, or a value that was taken before for the
same question. A program that runs the stage on several proofs that ask the same of the circuit
passes over it once. -/
def Circuit.answerWith (known : List Answer) (c : Circuit) : Query → F128 :=
  answerOr known c.answer

/-- **A value that was taken from the circuit before is the circuit's.** If each known value is
the circuit's answer to its question, then `answerWith` is `answer`. -/
theorem Circuit.answerWith_eq {known : List Answer} {c : Circuit}
    (h : ∀ found ∈ known, found.value = c.answer found.query) :
    c.answerWith known = c.answer :=
  answerOr_eq h

/-! ## Small circuits

A small circuit is written here as a structure, and to the bytes that the pass reads. The pass
over those bytes has to give the sum that it is for, which is taken here from the structure, gate
by gate, with no blocks: for each gate the weight of its index times the value of its output
plus its form, and for each product the weight of its index times the value of its left factor,
and times `eta`, the weight of its gate and the value of its right factor. `#guard` evaluates
each test when this file is built. These are tests and prove nothing. -/

namespace Circuit

/-- A wire of a small circuit. -/
inductive TestWire
  /-- A bit of the circuit. -/
  | bit (index : ℕ)
  /-- A derived wire. -/
  | derived (index : ℕ)

/-- An affine form of a small circuit. -/
structure TestForm where
  /-- Whether the form has a constant. -/
  constant : Bool
  /-- The wires. -/
  wires : List TestWire

/-- The two factors of a product of a small circuit. -/
structure TestFactors where
  /-- The left factor. -/
  left : TestForm
  /-- The right factor. -/
  right : TestForm

/-- A gate of a small circuit. -/
structure TestGate where
  /-- The output bit. -/
  output : ℕ
  /-- The affine form. -/
  linear : TestForm
  /-- The factors of the product, if the gate has one. -/
  factors : Option TestFactors

/-- A small circuit. With derived wires it is written as a circuit that has them, and without
as one that has none. -/
structure TestCircuit where
  /-- The derived wires. -/
  derived : List TestForm
  /-- The number of bits. -/
  bits : ℕ
  /-- The gates. -/
  gates : List TestGate
  /-- For a circuit that is placed apart: the witness bit that each bit of the circuit is. -/
  addresses : Option (List ℕ)
  /-- The bindings of a circuit that is placed apart. -/
  bindings : List Binding
  /-- The first witness bit after those of a circuit that is placed apart, if it is written as
  another than the one after the largest address. -/
  stop : Option ℕ
  /-- The inputs that the bytes list, each four bytes. -/
  inputs : List ℕ
  /-- The number of bindings to cells that the bytes list, each 32 bytes, which are zeros. -/
  cells : ℕ

open PQZcash.Hinoki.Relation in
/-- Append an affine form: its constant, the number of its wires, and the wires. -/
def putTestForm (tagged : Bool) (out : ByteArray) (form : TestForm) : ByteArray :=
  form.wires.foldl (fun out wire =>
    match wire with
    | .bit index => putU32 (if tagged then out.push 0 else out) index
    | .derived index => putU32 (out.push 1) index)
    (putU64 (out.push (if form.constant then 1 else 0)) form.wires.length)

open PQZcash.Hinoki.Relation in
/-- The bytes of a small circuit, as `BinaryCircuit::absorb` writes a circuit: with its inputs,
one word addition of three bits if `addition` is set, a constant and two bits of the circuit of
either kind, and its bindings to cells. The placement follows for a circuit that is placed
apart: no arithmetic bit, the first weighed bit 5, and its end, which is the bit after the
largest address, or `t.stop`. -/
def TestCircuit.bytes (t : TestCircuit) (addition : Bool) : ByteArray := Id.run do
  let tagged := !t.derived.isEmpty
  let mut out :=
    if tagged then
      t.derived.foldl (putTestForm tagged)
        (putU64 "bitz-binary-circuit-v2".toUTF8 t.derived.length)
    else "bitz-binary-circuit-v1".toUTF8
  out := putU64 (putU64 out t.bits) t.inputs.length
  for input in t.inputs do
    out := putU32 out input
  out := putU64 out t.gates.length
  for gate in t.gates do
    out := putU32 out gate.output
    if tagged then out := putU64 out 0
    out := putTestForm tagged out gate.linear
    match gate.factors with
    | some factors =>
      out := putTestForm tagged (putTestForm tagged (out.push 1) factors.left) factors.right
    | none => out := out.push 0
  if addition then
    out := putU64 (out ++ "bitz-word-additions-v1".toUTF8) 1
    for number in [1, 0, 1, 0, 3] do
      out := putU64 out number
    out := putU32 ((putU32 ((out.push 1).push 2) 0).push 3) 0
  out := putU64 out t.cells ++ ByteArray.mk (Array.replicate (32 * t.cells) 0)
  if let some addresses := t.addresses then
    out := out ++ "separated binary witness v1".toUTF8
    for number in [0, 5, t.stop.getD (addresses.foldl max 0 + 1), addresses.length] do
      out := putU64 out number
    for address in addresses do
      out := putU32 out address
    out := putU64 out t.bindings.length
    for binding in t.bindings do
      out := putU64 (putU64 out binding.start) binding.width
      match binding.bits with
      | .cell bit width => out := putU64 (putU64 (out.push 0) bit) width
      | .constant value => out := putLE (out.push 1) 32 value
  return out

/-- The binary circuit's part of a compiled circuit, for a small circuit whose first witness bit
is `start`. -/
def TestCircuit.section (t : TestCircuit) (start : ℕ) (addition : Bool) :
    Relation.BinarySection where
  start := start
  bytes := t.bytes addition
  bits := t.bits
  derived := t.derived.length
  inputs := t.inputs.length
  gates := t.gates.length
  products := (t.gates.filter (·.factors.isSome)).length
  additions := if addition then 1 else 0
  bindings := t.cells
  arithmeticBits := t.addresses.map fun _ => 0

/-- The value of a form of a small circuit, from the structure. -/
def TestForm.value (form : TestForm) (slots derived : Array F128) (unit : F128) : F128 :=
  form.wires.foldl (fun sum wire =>
    match wire with
    | .bit index => sum + slots.getD index 0
    | .derived index => sum + derived.getD index 0) (if form.constant then unit else 0)

/-- **The sum that a pass is for**, from the structure of a small circuit, with the product of
the field and no blocks. -/
def TestCircuit.sum (t : TestCircuit) (w : Projection) (slots : Array F128) (unit : F128) :
    F128 := Id.run do
  let weight (halves : Halves) (index : ℕ) : F128 :=
    halves.low.getD (index % halves.low.size) 0 * halves.high.getD (index / halves.low.size) 0
  let mut derived : Array F128 := #[]
  for form in t.derived do
    derived := derived.push (form.value slots derived unit)
  let mut total : F128 := 0
  let mut index := 0
  let mut product := 0
  for gate in t.gates do
    total := total
      + weight w.gate index * (slots.getD gate.output 0 + gate.linear.value slots derived unit)
    if let some factors := gate.factors then
      total := total + weight w.product product * factors.left.value slots derived unit
        + weight w.product product * (w.eta * weight w.gate index)
          * factors.right.value slots derived unit
      product := product + 1
    index := index + 1
  return total

/-- A form for the tests, by a number: up to three bits among the first `bits`, up to two derived
wires among the first `derived`, and a constant for one number in three. -/
def testForm (bits derived k : ℕ) : TestForm where
  constant := k % 3 = 1
  wires :=
    ((List.range (k % 4)).filterMap fun i =>
        if bits = 0 then none else some (TestWire.bit ((5 * k + 3 * i + 1) % bits)))
      ++ (List.range (k % 3)).filterMap fun i =>
        if derived = 0 then none else some (TestWire.derived ((k + 2 * i) % derived))

/-- A circuit for the tests, of `gates` gates, `derived` derived wires and `inputs` bits that no
gate gives, which the bytes list as its inputs. Two gates in three have a product. It is not
placed apart, and binds no cell. -/
def testCircuit (inputs derived gates : ℕ) : TestCircuit where
  derived := (List.range derived).map fun d => testForm inputs d (7 * d + 2)
  bits := inputs + gates
  gates := (List.range gates).map fun g =>
    { output := inputs + g
      linear := testForm (inputs + g) derived (3 * g + 1)
      factors :=
        if g % 3 = 0 then none
        else some
          { left := testForm (inputs + g) derived (5 * g + 2)
            right := testForm (inputs + g) derived (7 * g + 3) } }
  addresses := none
  bindings := []
  stop := none
  inputs := List.range inputs
  cells := 0

/-- Weights for the tests: equality tables of a point of `gateLog` coordinates for the gates and
of `productLog` coordinates for the products. -/
def testWeights (gateLog productLog : ℕ) : Projection :=
  let eta := Bitz.caseField 31
  let product :=
    Halves.of F128.mulFast ((List.range productLog).map fun k => Bitz.caseField (50 + k))
  { gate := Halves.of F128.mulFast ((List.range gateLog).map fun k => Bitz.caseField (40 + k))
    product := { product with high := product.high.map (F128.mulFast · eta) }
    eta := eta }

/-- **Whether the pass over the bytes of a small circuit gives the sum that it is for**, at
values of the bits that are all different, with zero for the constant of a form and with one,
and at the witness that is all zeros. -/
def testPass (t : TestCircuit) (w : Projection) : Bool :=
  match read? (t.section 0 false) with
  | some c =>
    let slots := (Array.range t.bits).map fun k => Bitz.caseField (100 + k)
    let s := Scale.of F128.mulFast w
    c.pass s w slots 0 == t.sum w slots 0 && c.pass s w slots 1 == t.sum w slots 1
      && c.constant s w == t.sum w (Array.replicate t.bits 0) 1
  | none => false

-- The two halves of an equality table are the table: the weight of an index is the entry of
-- its low coordinates times the entry of its high ones, for a point of five coordinates, whose
-- low half has three, and for points of none and of one.
#guard [0, 1, 5].all fun length =>
  let point := (List.range length).map fun k => Bitz.caseField (60 + k)
  let halves := Halves.of F128.mulFast point
  let table := Bitz.eqTable F128.mulFast point
  halves.low.size * halves.high.size == table.size
    && (List.range table.size).all fun index =>
      halves.low.getD (index % halves.low.size) 0 * halves.high.getD (index / halves.low.size) 0
        == table.getD index 0

-- Eight bytes in one call are the number that the eight bytes spell: at every position of the
-- bytes of a small circuit that has eight bytes after it.
#guard
  let bytes := (testCircuit 5 6 13).bytes true
  (List.range (bytes.size - 7)).all fun position =>
    load bytes position == numberAt bytes position 8 && wordAt bytes position == load bytes position

-- Thirteen gates in blocks of 4, with their 8 products in blocks of 2: every block of products
-- ends inside a block of gates or with one, and the last block of gates is short.
#guard testPass (testCircuit 5 6 13) (testWeights 4 3)

-- The same gates in one block, and in blocks of 2 with products in blocks of 4, where blocks of
-- gates end inside a block of products and the last block of products is short.
#guard testPass (testCircuit 5 6 13) (testWeights 8 4)
#guard testPass (testCircuit 5 6 13) (testWeights 3 5)

-- One gate, which no point batches: both tables are the one weight 1.
#guard testPass (testCircuit 3 2 1) (testWeights 0 0)

-- A circuit without derived wires, whose wires are four bytes, and one without gates.
#guard testPass (testCircuit 4 0 11) (testWeights 4 3)
#guard testPass (testCircuit 4 3 0) (testWeights 0 0)

-- The pass reads a form byte by byte where fewer than four bytes follow it. A circuit cut after
-- its last gate has such a form, and it is read as in the whole circuit.
#guard
  let t := testCircuit 5 6 13
  let w := testWeights 4 3
  let slots := (Array.range t.bits).map fun k => Bitz.caseField (100 + k)
  match read? (t.section 0 false) with
  | some c =>
    let cut : Circuit := { c with bytes := c.bytes.extract 0 (c.bytes.size - 8) }
    cut.pass (Scale.of F128.mulFast w) w slots 1 == t.sum w slots 1
  | none => false

-- A form that spells more wires than the bytes hold is read to the end of the bytes, and no
-- further: here it spells two bits, and the bytes end after the first.
#guard
  let slots := (Array.range 8).map Bitz.caseField
  let spelled := putTestForm true .empty { constant := false, wires := [.bit 5, .bit 6] }
  match read? ((testCircuit 5 6 13).section 0 false) with
  | some c =>
    ({ c with bytes := spelled.extract 0 14 }.form slots #[] 1 0).value == Bitz.caseField 5
  | none => false

/-- A small circuit that is placed apart, with a word addition: its eight bits are witness bits
from 9 on in two runs, and two bindings bind bits to a cell and to a constant. -/
def testPlaced : TestCircuit :=
  { testCircuit 3 2 5 with
    addresses := some [9, 10, 11, 20, 21, 22, 23, 12]
    bindings :=
      [{ start := 1, width := 3, bits := .cell 4 2 },
        { start := 6, width := 2, bits := .constant 2 }] }

-- The parts of the circuit that is placed apart are found: its addresses and its bindings.
#guard
  match read? (testPlaced.section 0 true) with
  | some c =>
    (List.range 8).map c.address == [9, 10, 11, 20, 21, 22, 23, 12]
      && (c.placement.map fun p => (p.projectionStart, p.stop, p.bindings.toList))
        == some (5, 24, testPlaced.bindings)
      && c.products == 3
  | none => false

-- The value of the weights at a point is the pass at the values of the bits' places: the weight
-- of the row times the weight of the column of each bit's address, in a grid of 8 rows.
#guard
  let w := testWeights 3 2
  let rows := (Array.range 8).map fun k => Bitz.caseField (200 + k)
  let columns := (Array.range 4).map fun k => Bitz.caseField (300 + k)
  match read? (testPlaced.section 0 true) with
  | some c =>
    let places := (Array.range 8).map fun slot =>
      columns.getD (c.address slot / 8) 0 * rows.getD (c.address slot % 8) 0
    c.answer (.linear w rows columns) == testPlaced.sum w places 0
      && c.answer (.constant w) == testPlaced.sum w (Array.replicate 8 0) 1
  | none => false

-- A circuit that is not placed apart has its bits from its first witness bit on, and ends
-- after the last of them.
#guard ((read? ((testCircuit 3 2 5).section 40 false)).map fun c =>
    (c.address 0, c.address 7, c.stop))
  == some (40, 47, 48)

-- The inputs and the bindings to cells that the bytes list are passed over: the pass over a
-- circuit that lists three inputs and two such bindings gives its sum, with a word addition
-- after its gates too.
#guard testPass { testCircuit 5 6 13 with inputs := [0, 2, 4], cells := 2 } (testWeights 4 3)
#guard
  let t : TestCircuit := { testCircuit 5 6 13 with inputs := [0, 2, 4], cells := 2 }
  (read? (t.section 0 true)).isSome

-- An output and a wire name a bit by four bytes. In a circuit of 70,000 bits the first gate
-- gives the bit 69,999 and its form has the bit 69,998, where the low two bytes alone name
-- other bits: with derived wires, and without.
#guard [testCircuit 5 6 13, testCircuit 4 0 11].all fun t =>
  testPass
    { t with
      bits := 70000
      gates := t.gates.modify 0 fun gate =>
        { gate with
          output := 69999
          linear := { gate.linear with wires := .bit 69998 :: gate.linear.wires } } }
    (testWeights 4 3)

-- The three ways of reading wires give the same: eight bytes at a time with tags and without,
-- and byte by byte. Here the wires are the bit 70,000, the derived wire 70,001 and the bit 3,
-- in bytes that go on for eight more.
#guard
  let slots := (Array.range 70002).map Bitz.caseField
  let derived := (Array.range 70002).map fun k => Bitz.caseField (80000 + k)
  let more := ByteArray.mk (Array.replicate 8 0)
  let tagged :=
    putTestForm true .empty { constant := false, wires := [.bit 70000, .derived 70001, .bit 3] }
      ++ more
  let plain :=
    putTestForm false .empty { constant := false, wires := [.bit 70000, .bit 3] } ++ more
  wiresTagged tagged slots derived 3 9 0
      == Bitz.caseField 70000 + Bitz.caseField 150001 + Bitz.caseField 3
    && wires tagged true slots derived 3 9 0 == wiresTagged tagged slots derived 3 9 0
    && wiresPlain plain slots 2 9 0 == Bitz.caseField 70000 + Bitz.caseField 3
    && wires plain false slots derived 2 9 0 == wiresPlain plain slots 2 9 0

-- An address is four bytes: here the last bit of the circuit is the witness bit 70,000.
#guard (read? ({ testPlaced with
    addresses := some [9, 10, 11, 20, 21, 22, 23, 70000] }.section 0 true)).map (·.address 7)
  == some 70000

-- A constant is read whole, all 32 bytes of it.
#guard
  let constant := 2 ^ 254 + 2 ^ 130 + 5
  (read? ({ testPlaced with
      bindings := [{ start := 6, width := 2, bits := .constant constant }] }.section 0
    true)).map (·.bindings.toList)
    == some [{ start := 6, width := 2, bits := .constant constant }]

/-- The first position at which the bytes go on with a tag, for the tests, and the number of the
bytes if there is none. -/
def tagAt (bytes : ByteArray) (tag : String) : ℕ :=
  ((List.range bytes.size).find? fun position => hasTag bytes position tag).getD bytes.size

/-- A section with one of its bytes set, for the tests. -/
def withByte (binary : Relation.BinarySection) (position : ℕ) (byte : UInt8) :
    Relation.BinarySection :=
  { binary with bytes := binary.bytes.set! position byte }

-- What is refused: bytes with a byte more or less, a section that counts another number of
-- gates, of products, of derived wires or of bits, a placement with fewer addresses than the
-- circuit has bits, a binding of bits that the circuit does not have, and a binding to a cell
-- whose bits are not all below the end.
#guard
  let binary := testPlaced.section 0 true
  (read? { binary with bytes := binary.bytes.push 0 }).isNone
    && (read? { binary with bytes := binary.bytes.extract 0 (binary.bytes.size - 1) }).isNone
    && (read? { binary with gates := binary.gates + 1 }).isNone
    && (read? { binary with products := binary.products + 1 }).isNone
    && (read? { binary with derived := binary.derived + 1 }).isNone
    && (read? { binary with bits := binary.bits - 1 }).isNone
    && (read? ({ testPlaced with addresses := some [9, 10, 11, 20, 21, 22, 23] }.section 0
      true)).isNone
    && (read? ({ testPlaced with
      bindings := [{ start := 6, width := 3, bits := .constant 2 }] }.section 0 true)).isNone
    && (read? ({ testPlaced with
      bindings := [{ start := 1, width := 3, bits := .cell 22 3 }] }.section 0 true)).isNone

-- Each number that the bytes carry is refused if it alone is changed, in the bytes of the
-- circuit that is read: the number of derived wires, of bits, of gates and of word additions,
-- and the number of the addresses of the placement. So is a byte that says whether a gate has
-- a product and is 2, a bit of a word addition of a kind that there is not, and a binding
-- that is neither to a cell nor to a constant.
#guard
  let binary := testPlaced.section 0 true
  let additions := tagAt binary.bytes "bitz-word-additions-v1"
  let placement := tagAt binary.bytes "separated binary witness v1" + 27
  match read? binary with
  | some c =>
    [(22, 3), (c.gatesAt - 24, 9), (c.gatesAt - 8, 6),
        (afterForm binary.bytes true (c.gatesAt + 12), 2), (additions + 22, 2),
        (additions + 71, 4), (placement + 24, 7), (placement + 88, 2)].all
      fun (position, byte) =>
        position < binary.bytes.size && binary.bytes.get! position != byte
          && (read? (withByte binary position byte)).isNone
  | none => false

-- A circuit without derived wires is read by its own tag, and not with another byte in it.
#guard
  let binary := (testCircuit 4 0 11).section 0 false
  (read? binary).isSome && (read? (withByte binary 21 0x33)).isNone

-- A gate whose output is no bit of the circuit is refused, with nothing else changed: the
-- first gate or the last one gives bit 8 of the circuit's eight bits. With bit 7 for either,
-- the circuit is read.
#guard
  let withOutput (gate output : ℕ) : TestCircuit :=
    { testPlaced with
      gates := testPlaced.gates.modify gate fun g => { g with output := output } }
  [0, 4].all fun gate =>
    (read? ((withOutput gate 7).section 0 true)).isSome
      && (read? ((withOutput gate 8).section 0 true)).isNone

-- An address that is not below the end of the placement is refused, with nothing else changed:
-- the end is written as 23, and the first address, the last one or one between them is 23.
-- With 24 for the end, each of the three is read.
#guard
  [[23, 10, 11, 20, 21, 22, 9, 12], [9, 10, 11, 20, 21, 22, 23, 12],
      [9, 10, 11, 20, 21, 22, 12, 23]].all fun addresses =>
    let placed (stop : ℕ) : TestCircuit :=
      { testPlaced with addresses := some addresses, stop := some stop }
    (read? ((placed 24).section 0 true)).isSome && (read? ((placed 23).section 0 true)).isNone

-- A binding may end with the circuit's last bit, and the bits of its cell with the last bit
-- below the end. Of a binding and its cell, the narrower one counts: the cell ends at bit 24
-- of 24 with the width 2 of either, where the other has 3.
#guard
  [({ start := 5, width := 3, bits := .cell 21 3 } : Binding),
      { start := 1, width := 3, bits := .cell 22 2 },
      { start := 1, width := 2, bits := .cell 22 3 }].all fun binding =>
    (read? ({ testPlaced with bindings := [binding] }.section 0 true)).isSome

-- A binding wider than 255 bits is refused, to a constant or to a cell: halo2 builds none. Of
-- 255 bits it is read. The circuit has 300 bits here, so the binding is of bits that it has.
#guard
  let wide (width : ℕ) (bits : Bound) : TestCircuit :=
    { testPlaced with
      bits := 300
      addresses := some (List.range 300)
      bindings := [{ start := 0, width := width, bits := bits }] }
  [Bound.constant 2, .cell 0 4].all fun bits =>
    (read? ((wide 255 bits).section 0 true)).isSome
      && (read? ((wide 256 bits).section 0 true)).isNone

-- A circuit whose first witness bit and whose eight bits add up to `2 ^ 64` is refused, placed
-- apart or not: halo2's verifier adds the two in a machine word. With one bit less it is read.
#guard
  [(testCircuit 3 2 5, false), (testPlaced, true)].all fun (t, addition) =>
    (read? (t.section (2 ^ 64 - 9) addition)).isSome
      && (read? (t.section (2 ^ 64 - 8) addition)).isNone

-- A value that was taken before is taken again for the same question, and not for another.
#guard
  let w := testWeights 3 2
  match read? (testPlaced.section 0 true) with
  | some c =>
    let known : List Answer := [{ query := .constant w, value := 5 }]
    c.answerWith known (.constant w) == 5
      && c.answerWith known (.constant (testWeights 3 3)) == c.answer (.constant (testWeights 3 3))
  | none => false

end Circuit


end PQZcash.Hinoki.RingSwitch

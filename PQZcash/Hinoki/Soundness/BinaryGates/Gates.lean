module

public import PQZcash.Hinoki.RingSwitch.Claim

@[expose] public section

/-!
# The gates of the binary circuit, and what a claim says of the committed message

The sixth stage of Hinoki's verifier leaves a claim about the bits of the committed message
(`binaryClaim` in `PQZcash/Hinoki/RingSwitch/Claim.lean`). This file says what that claim is
meant to guarantee, and what it is for a claim of the stage to hold. It has definitions only.
`PQZcash/Hinoki/Soundness/BinaryGates.lean` proves the one from the other.

## The committed message

A claim of the stage speaks of two parts of the committed message, and the definitions here take
them as two functions:

* `bit address` is the witness bit at an address of the witness grid, as the element 0 or 1 of
  the field. Bit `address` is in the row `address % rows` and the column `address / rows`.
* `mask word` is a word of the masks: the word `witnessWords + word` of the message, after the
  words that hold the witness and the pads of the BitZ reduction.

Nothing here needs a bit to be 0 or 1, so the lemmas are stated for any values.

## The gates

A gate says that its output bit is its affine form plus, if it has a product, the product of two
more forms (`Gate` in `circuit/binary_circuit/mod.rs`: "In characteristic two the output equals
linear + left * right"). `read` reads a gate from the circuit's bytes exactly as a pass of the
verifier does (`Circuit.gate`), with the verifier's own value of a form (`Circuit.form`). So a
gate here is what the verifier reads, and no second parser of the bytes. `GatesHold` says that
every gate holds of the committed bits, where bit `slot` of the circuit is the witness bit
`Circuit.address slot`.

## The bindings

A binding says that bits of the circuit are the bits of a cell of the Pallas circuit, or of a
constant (`BinaryEquality` in `circuit/relation/separated_binary.rs`). A bit past the width of
the cell is bound to zero. `BindingsHold` says that every bound bit is what it is bound to.

## A claim

A claim gives the witness bits weights, but the verifier never holds them as a table: it has
what gives their value at a point (`Claim.value`). The weight of one bit is the value at the
vertex of the cube that is the bit's row and column (`weightAt`), which `valueAt` takes as the
second part of the stage does. `ClaimHolds` says that the weighted sum of the bits and of the
words of the masks is the claim's target.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields
open Finset

/-! ## The gates, as a pass reads them -/

/-- A gate of the binary circuit at values of the bits, as a pass reads it. -/
structure Read where
  /-- The value of the output bit plus the value of the gate's affine form. -/
  sum : F128
  /-- The values of the two factors of the product, for a gate that has one. -/
  factors : Option (F128 × F128)
  /-- The position of the next gate in the bytes. -/
  next : ℕ

/-- **The gate at `position`**, read as `Circuit.gate` reads it: the output, the affine form, the
byte that says whether the gate has a product, and the two factors if it has. -/
def read (c : Circuit) (slots derived : Array F128) (unit : F128) (position : ℕ) : Read :=
  let output := wordAt c.bytes position % 4294967296
  let linear := c.form slots derived unit (position + if c.tagged then 12 else 4)
  if byteAt c.bytes linear.next = 1 then
    let left := c.form slots derived unit (linear.next + 1)
    let right := c.form slots derived unit left.next
    { sum := slots.getD output 0 + linear.value
      factors := some (left.value, right.value)
      next := right.next }
  else { sum := slots.getD output 0 + linear.value, factors := none, next := linear.next + 1 }

/-- `count` gates, from `position` on. -/
def reads (c : Circuit) (slots derived : Array F128) (unit : F128) : ℕ → ℕ → List Read
  | 0, _ => []
  | count + 1, position =>
    let gate := read c slots derived unit position
    gate :: reads c slots derived unit count gate.next

/-- The values of the derived wires at values of the bits, as a pass computes them first. -/
def derived (c : Circuit) (slots : Array F128) (unit : F128) : Array F128 :=
  (c.derive slots unit c.derived { values := Array.mkEmpty c.derived, next := c.derivedAt }).values

/-- **The gates of the circuit at values of the bits**, in their order, for the value `unit` of
the constant of a form. -/
def readGates (c : Circuit) (slots : Array F128) (unit : F128) : List Read :=
  reads c slots (derived c slots unit) unit c.gates c.gatesAt

/-- **The error of a gate**: the output plus the affine form plus the product of the two
factors. In characteristic two it is zero exactly if the output is the form plus the product. -/
def Read.error (gate : Read) : F128 :=
  gate.sum + match gate.factors with
    | some (left, right) => left * right
    | none => 0

/-- The values of the bits of the circuit in the committed message, in the order of the circuit:
bit `slot` of the circuit is the witness bit `c.address slot`. -/
def slots (c : Circuit) (bit : ℕ → F128) : Array F128 :=
  (Array.range c.bits).map fun slot => bit (c.address slot)

/-- **The gates of the circuit at the committed bits**, with one for the constant of a form. -/
def gatesAt (c : Circuit) (bit : ℕ → F128) : List Read := readGates c (slots c bit) 1

/-- **The gates of the binary circuit hold of the committed bits**: the error of each is zero. -/
def GatesHold (c : Circuit) (bit : ℕ → F128) : Prop := ∀ gate ∈ gatesAt c bit, gate.error = 0

/-! ## Equality weights, and the fold of a table -/

/-- **The weight of the index `k` at a point**: the product, over the coordinates `i`, of
`point[i]` if bit `i` of `k` is set and of `1 + point[i]` if not, and zero for an index that has
a bit past the coordinates. It is entry `k` of the point's equality table (`getD_eqTable`). -/
def eqAt : List F128 → ℕ → F128
  | [], k => if k = 0 then 1 else 0
  | x :: point, k => (if k % 2 = 1 then x else 1 + x) * eqAt point (k / 2)

/-- A table with its lowest variable fixed to `x`: entry `j` is the value at `x` of the line
through the entries `2 j` and `2 j + 1`. -/
def fold (x : F128) (f : ℕ → F128) (j : ℕ) : F128 := (1 + x) * f (2 * j) + x * f (2 * j + 1)

/-- A table with its lowest variables fixed to the coordinates of a point, the first coordinate
first. -/
def foldAll (point : List F128) (f : ℕ → F128) : ℕ → F128 :=
  point.foldl (fun table x => fold x table) f

/-! ## The sum that a pass is for -/

/-- The weight of an index in an equality table in two halves (`GateWeights::at`). -/
def weight (halves : Halves) (index : ℕ) : F128 :=
  halves.low.getD (index % halves.low.size) 0 * halves.high.getD (index / halves.low.size) 0

/-- **The sum that a pass is for**, over gates from the index `index` on, of which the first
that has a product has the index `product` among the products: for each gate the weight of its
index times its output plus its form, and for each product the weight of its index times its
left factor, and times `eta`, the weight of its gate and its right factor. -/
def flat (w : Projection) : List Read → ℕ → ℕ → F128
  | [], _, _ => 0
  | gate :: rest, index, product =>
    weight w.gate index * gate.sum
      + match gate.factors with
        | some (left, right) =>
          weight w.product product * left
            + weight w.product product * (w.eta * weight w.gate index) * right
            + flat w rest (index + 1) (product + 1)
        | none => flat w rest (index + 1) product

/-- The sum of `term index entry` over the entries of a list, of which the first has the index
`index`. -/
def sumFrom {α : Type} (term : ℕ → α → F128) : List α → ℕ → F128
  | [], _ => 0
  | entry :: rest, index => term index entry + sumFrom term rest (index + 1)

/-- The table with the bits zero but the bit `slot`, which is one. -/
def single (slot : ℕ) : Array F128 := (Array.replicate slot 0).push 1

/-- **The weight that the gates give a bit of the circuit**, for the weights that batch the
gates: the pass at the bits that are all zero but this one, with zero for the constant of a
form. -/
def coefficient (c : Circuit) (w : Projection) (slot : ℕ) : F128 :=
  c.pass (Scale.of (· * ·) w) w (single slot) 0

/-! ## The bound bits -/

/-- A bound bit: a bit of the circuit, with what its binding binds and its place in it. -/
structure BoundBit where
  /-- The bit, among the bits of the circuit. -/
  slot : ℕ
  /-- What the binding binds its bits to. -/
  bits : Bound
  /-- The place of the bit in the binding, from the least significant. -/
  offset : ℕ

/-- **The bound bits of the circuit**, in the order of their weights (`BindingWeights::apply`):
binding after binding, and in a binding from the least significant bit. -/
def boundList (c : Circuit) : List BoundBit :=
  c.bindings.toList.flatMap fun binding =>
    (List.range binding.width).map fun offset =>
      { slot := binding.start + offset, bits := binding.bits, offset := offset }

/-- The part of what a bound bit is bound to that is a bit of the committed message: the bit of
the cell, for a cell that is wide enough. -/
def BoundBit.cell (bound : BoundBit) (bit : ℕ → F128) : F128 :=
  match bound.bits with
  | .cell cell width => if bound.offset < width then bit (cell + bound.offset) else 0
  | .constant _ => 0

/-- The part of what a bound bit is bound to that is a constant: the bit of the constant. -/
def BoundBit.constant (bound : BoundBit) : F128 :=
  match bound.bits with
  | .cell _ _ => 0
  | .constant value => if value.testBit bound.offset then 1 else 0

/-- **What a bound bit is bound to**: the bit of the cell, zero past the width of the cell, or
the bit of the constant. -/
def BoundBit.value (bound : BoundBit) (bit : ℕ → F128) : F128 := bound.cell bit + bound.constant

/-- **The bound bits agree with what they are bound to**, in the committed message. -/
def BindingsHold (c : Circuit) (bit : ℕ → F128) : Prop :=
  ∀ bound ∈ boundList c, bit (c.address bound.slot) = bound.value bit

/-! ## What `Circuit.read?` checks of a circuit -/

/-- **What the soundness of the stage needs of a circuit**, all of which `Circuit.read?` checks
of the circuit that it returns (`wellFormed_of_read?`). -/
structure WellFormed (c : Circuit) : Prop where
  /-- The gates that have a product are as many as the circuit counts, whatever the bits. -/
  products : ∀ slots unit,
    ((readGates c slots unit).filter (·.factors.isSome)).length = c.products
  /-- Every bit of the circuit is a witness bit before the circuit's end. -/
  address_lt : ∀ slot < c.bits, c.address slot < c.stop
  /-- Every bound bit is a bit of the circuit. -/
  slot_lt : ∀ bound ∈ boundList c, bound.slot < c.bits
  /-- The bit of a cell that a bit is bound to is a witness bit before the circuit's end. -/
  cell_lt : ∀ bound ∈ boundList c, ∀ cell width, bound.bits = .cell cell width →
    bound.offset < width → cell + bound.offset < c.stop

/-! ## What it is for a claim to hold -/

/-- The weight of the witness bit at `address`, for the weights of the rows and of the columns
at a point: the weight of its row times the weight of its column. -/
def place (rows columns : Array F128) (address : ℕ) : F128 :=
  rows.getD (address % rows.size) 0 * columns.getD (address / rows.size) 0

/-- The table of `size` entries that is one at `index` and zero elsewhere: the weights of the
points of a cube at its vertex `index`. -/
def unit (size index : ℕ) : Array F128 := (Array.range size).map fun k => if k = index then 1 else 0

/-- **The value of a claim's weights at a point**, as the second part of the stage takes it
(`switch`), for the weights of the rows and of the columns at the point: with the product of
the field, and the verifier's passes over the binary circuit. -/
def valueAt (setup : Setup) (claim : Claim) (rows columns : Array F128) : F128 :=
  claim.value (· * ·) setup.circuit rows columns
    (((claim.ask (setup.answers Circuit.answer) rows columns).map (·.value)).getD 0)

/-- **The weight that a claim gives the witness bit at `address`**: the value of the claim's
weights at the vertex of the cube that is the bit's row and column. -/
def weightAt (setup : Setup) (claim : Claim) (address : ℕ) : F128 :=
  valueAt setup claim (unit setup.grid.rows (address % setup.grid.rows))
    (unit setup.grid.columns (address / setup.grid.rows))

/-- **A claim holds of the committed message**: the sum of the bits of the witness grid, each
with the weight that the claim gives it, and of the words of the masks, each with its weight, is
the claim's target. -/
def ClaimHolds (setup : Setup) (claim : Claim) (bit mask : ℕ → F128) : Prop :=
  ∑ address ∈ range (2 ^ setup.grid.logBits), weightAt setup claim address * bit address
      + ∑ word ∈ range claim.maskWeights.size, claim.maskWeights.getD word 0 * mask word
    = claim.target

end PQZcash.Hinoki.RingSwitch.Gates

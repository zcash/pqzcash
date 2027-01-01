module
public import PQZcash.Hinoki.Spec.Keygen.Measure

@[expose] public section

/-!
# The compiled relation as data

`measure` and `Satisfies` read the compiled sections with cursor parsers that evaluate as they
read. Nothing in them names the relation: which slots there are, which equations, which gates.
This file reads the same sections into a record, `Relation`, and states one executable test on
that record, `Relation.wf`.

* `parse s e` reads the sections `s` and the expansion `e` into a `Relation`. It follows the
  readers of `PallasRelation.lean`, `PallasTables.lean`, `BinaryBindings.lean`,
  `BinaryRelation.lean` and `BinarySumcheck.alignment`, field by field, and evaluates nothing.
* `Relation.wf p d R` tests the index bounds and the dimensions of `R` against a profile `p` and
  expected dimensions `d`. `Relation.WF p d R` is the proposition that the test passes. It is
  decidable, and a statement about `R` can take it as a hypothesis, so no theorem has to evaluate
  megabytes of sections in the kernel.
* `checkRelation c s e` is the check a trace checker runs: parse, then `wf` at the profile and
  the expected dimensions of the circuit `c`.

## What is and is not claimed

`parse` is part of the executable specification and is trusted as such: that it returns the
relation that the Rust compiles and that `measure` and `Satisfies` read is not proved here. No
theorem in this file relates `parse` to those readers. `ZK/RelationSatisfies.lean` and
`ZK/RelationSatisfiesExtra.lean` relate it to `Satisfies` in one direction: the equations
(with the bit products and the selections of the optional section), the gates and the
bindings of the record hold on a grid that `Satisfies` accepts.
`parse` does not authenticate the expansion against the digests inside `s.binary` and
`s.placement`; `measure` does that. The test `wf` was run, compiled, on the key captures of
the two pinned circuits; a run is an evaluation, not a theorem.

`Relation.toy` is a hand-made relation with one product and one gate, and `toy_wf` shows that
`WF` holds for it at a small profile, by unfolding the test with `simp`. It is a consistency
check of the definition of `WF`. It holds at the toy profile only: no record in the library
passes `WF` at the profile of a key.
-/

namespace PQZcash.Hinoki.Spec

namespace Relation

/-- A field slot: `width` bits of the grid from bit `bit`, read as an integer. -/
structure Slot where
  /-- The first bit. -/
  bit : Nat
  /-- The number of bits. -/
  width : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A term of a linear form over the slots: the coefficient with index `coeff` times the value
of slot `slot`. -/
structure Term where
  /-- The slot. -/
  slot : Nat
  /-- The index of the coefficient in the coefficient table. -/
  coeff : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The constant and the linear part of one Pallas equation. -/
structure Equation where
  /-- The index of the constant in the coefficient table. -/
  constant : Nat
  /-- The linear part. -/
  linear : Array Term
  deriving DecidableEq, Repr, Inhabited

/-- A product of linear forms, with a coefficient, added to equation `eq`. Its degree is the
number of its factors. -/
structure Product where
  /-- The equation. -/
  eq : Nat
  /-- The factors. -/
  factors : Array (Array Term)
  /-- The index of the coefficient of the product. -/
  coeff : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A public cell subtracted from equation `eq`. `cell` is its address, after the advice. -/
structure PublicCell where
  /-- The equation. -/
  eq : Nat
  /-- The address of the cell. -/
  cell : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A bit product of the optional section: `left * right - out` added to equation `eq`. -/
structure BitProduct where
  /-- The equation. -/
  eq : Nat
  /-- The slot of the product. -/
  out : Nat
  /-- The slot of the left operand. -/
  left : Nat
  /-- The slot of the right operand. -/
  right : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One row of a point selection: the subset-monomial slots of the low, middle and high index
bits (8, 8 and 16 entries, `none` for an absent slot), for the equation pair `eq`, `eq + 1`. -/
structure SelectionRow where
  /-- The first equation of the pair. -/
  eq : Nat
  /-- The slots of the three low bits. -/
  low : Array (Option Nat)
  /-- The slots of the three middle bits. -/
  mid : Array (Option Nat)
  /-- The slots of the four high bits. -/
  high : Array (Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A point selection of the optional section: a table of `64 * 2 * 16` field elements and its
rows. -/
structure Selection where
  /-- The table. -/
  table : Array Nat
  /-- The rows. -/
  rows : Array SelectionRow
  deriving DecidableEq, Repr, Inhabited

/-- A wire of a binary form: a logical wire of the grid, or a derived wire. -/
inductive Wire where
  /-- Logical wire `i` of the binary grid. -/
  | grid (i : Nat)
  /-- Derived wire `i`. -/
  | derived (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- An affine form over the field with two elements: a constant plus the sum of its wires. -/
structure Form where
  /-- The constant. -/
  const : Bool
  /-- The wires. A wire may repeat. -/
  wires : Array Wire
  deriving DecidableEq, Repr, Inhabited

/-- The product of a gate: its index among the products in the order of the product tables, and
its two operands. -/
structure Factors where
  /-- The index of the product in the product tables. -/
  slot : Nat
  /-- The left operand. -/
  left : Form
  /-- The right operand. -/
  right : Form
  deriving DecidableEq, Repr, Inhabited

/-- A binary gate: the wire `output` equals `linear` plus the product, if there is one. `index`
is the index of the gate in the order of the gate weights, and `stop` bounds the derived wires
that its forms may name. -/
structure Gate where
  /-- The index of the gate in the order of the gate weights. -/
  index : Nat
  /-- The logical wire of the output. -/
  output : Nat
  /-- The number of derived wires defined before the gate. -/
  stop : Nat
  /-- The affine part. -/
  linear : Form
  /-- The product, if the gate has one. -/
  product : Option Factors
  deriving DecidableEq, Repr, Inhabited

/-- What a run of logical wires is bound to: bits of an arithmetic cell, or a constant. -/
inductive Source where
  /-- The `width` bits of the grid from `bit`; the wires beyond `width` are bound to zero. -/
  | cell (bit width : Nat)
  /-- The bits of `value`. -/
  | constant (value : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A cell binding: the `width` logical wires from `start` equal the bits of `source`. -/
structure Binding where
  /-- The first logical wire. -/
  start : Nat
  /-- The number of wires. -/
  width : Nat
  /-- What the wires are bound to. -/
  source : Source
  deriving DecidableEq, Repr, Inhabited

/-- An input bit of a word addition: a constant, or a logical wire that may be inverted. -/
inductive AddBit where
  /-- A constant bit. -/
  | const (b : Bool)
  /-- Logical wire `i`, inverted when `inverted`. -/
  | wire (i : Nat) (inverted : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- A word addition: the `width + carry` logical wires from `output` are the integer sum of the
operands, whose bits are `inputs` in rows of `width`. `before` is the number of gates assigned
before it. The binary reduction does not read additions; the Rust enforces them with Pallas
equations on slots (`bind_word_additions`, `circuit/relation/mod.rs`). -/
structure Addition where
  /-- The width of the words, 32 or 64. -/
  width : Nat
  /-- The first logical wire of the sum. -/
  output : Nat
  /-- The number of carry wires after the sum. -/
  carry : Nat
  /-- The number of gates assigned before the addition. -/
  before : Nat
  /-- The bits of the operands. -/
  inputs : Array AddBit
  deriving DecidableEq, Repr, Inhabited

end Relation

/-- The compiled relation of a key: the Pallas equations over the field slots, and the binary
gates over the logical wires, with the place of every slot and wire in the bit grid.

The Pallas equations: equation `i` is the constant and the linear part of `equations[i]`, plus
each product of `products` with that `eq` (its coefficient times the product of its factors),
minus each public cell of `publics` with that `eq`, plus the bit products and selections of the
optional section. A satisfying grid makes every equation zero in the Pallas base field.

The binary gates: logical wire `i` is bit `address[i]` of the grid, derived wire `i` is the form
`derived[i]` in the logical wires and the earlier derived wires, each gate of `gates` is an
equation in the field with two elements, and each binding of `bindings` equates a run of logical
wires with grid bits or a constant. -/
structure Relation where
  /-- The number of bits of the grid. -/
  bits : Nat
  /-- The number of rows of the grid. -/
  rows : Nat
  /-- The number of advice cells: the address of the first public cell. -/
  advice : Nat
  /-- The number of instance columns. -/
  columns : Nat
  /-- The field slots. -/
  slots : Array Relation.Slot
  /-- The coefficient table, canonical Pallas base field elements. -/
  coeffs : Array Nat
  /-- The constant and linear part of each equation. -/
  equations : Array Relation.Equation
  /-- The products, in the order of the section. -/
  products : Array Relation.Product
  /-- The public cells. -/
  publics : Array Relation.PublicCell
  /-- The bit products of the optional section. -/
  bitProducts : Array Relation.BitProduct
  /-- The point selections of the optional section. -/
  selections : Array Relation.Selection
  /-- The first bit after the arithmetic region. -/
  arithmetic : Nat
  /-- The first bit of the cells that bindings may name. -/
  projection : Nat
  /-- The first bit of the word additions. -/
  wordBase : Nat
  /-- The first bit after the binary region. -/
  endBit : Nat
  /-- The grid bit of each logical wire. -/
  address : Array Nat
  /-- The logical wires of the binary inputs. -/
  inputs : Array Nat
  /-- The derived wires. -/
  derived : Array Relation.Form
  /-- The gates, in the order of the section. -/
  gates : Array Relation.Gate
  /-- The word additions. -/
  additions : Array Relation.Addition
  /-- The cell bindings. -/
  bindings : Array Relation.Binding
  deriving DecidableEq, Repr, Inhabited

namespace Relation

open FieldRelation (Read readN failRead available field label takeLabel)
open BlockExpansion (Aligned)

/-! ## Reading the sections -/

/-- A linear form over the slots: a count, then a slot and a coefficient index for each term
(`FieldRelation.linear`). -/
def readTerms : Read (Array Term) := do
  let n ← readN 4
  available (n * 8)
  let mut out := Array.emptyWithCapacity n
  for _ in [:n] do
    let slot ← readN 4
    let coeff ← readN 4
    out := out.push ⟨slot, coeff⟩
  return out

/-- What the field section holds. -/
structure FieldPart where
  /-- The number of bits of the grid. -/
  bits : Nat
  /-- The number of rows. -/
  rows : Nat
  /-- The number of advice cells. -/
  advice : Nat
  /-- The number of instance columns. -/
  columns : Nat
  /-- The slots. -/
  slots : Array Slot
  /-- The coefficient table. -/
  coeffs : Array Nat
  /-- The equations. -/
  equations : Array Equation
  /-- The products. -/
  products : Array Product
  /-- The public cells. -/
  publics : Array PublicCell

/-- Read the field section, in the layout of `FieldRelation.readFields`. -/
def readFields : Read FieldPart := do
  let bits ← readN 8
  let rows ← readN 8
  let advice ← readN 8
  let nSlots ← readN 8
  let nEqs ← readN 8
  let nProducts ← readN 8
  let nPublic ← readN 8
  let columns ← readN 8
  label "Pallas relation in short numbers v1"
  available (nSlots * 8)
  let mut slots := Array.emptyWithCapacity nSlots
  for _ in [:nSlots] do
    let bit ← readN 4
    let width ← readN 4
    slots := slots.push ⟨bit, width⟩
  label "Pallas coefficients by index v1"
  let nCoeff ← readN 8
  available (32 * nCoeff)
  let mut coeffs := Array.emptyWithCapacity nCoeff
  for _ in [:nCoeff] do coeffs := coeffs.push (← field)
  available (8 * nEqs)
  let mut equations := Array.emptyWithCapacity nEqs
  for _ in [:nEqs] do
    let constant ← readN 4
    equations := equations.push ⟨constant, ← readTerms⟩
  let _ ← takeLabel "factored Pallas gates v1"
  available (12 * nProducts)
  let mut products := Array.emptyWithCapacity nProducts
  for _ in [:nProducts] do
    let eq ← readN 4
    let degree ← readN 4
    available (4 * degree + 4)
    let mut factors := Array.emptyWithCapacity degree
    for _ in [:degree] do factors := factors.push (← readTerms)
    products := products.push ⟨eq, factors, ← readN 4⟩
  available (12 * nPublic)
  let mut publics := Array.emptyWithCapacity nPublic
  for _ in [:nPublic] do
    let eq ← readN 8
    publics := publics.push ⟨eq, ← readN 4⟩
  return ⟨bits, rows, advice, columns, slots, coeffs, equations, products, publics⟩

/-- The subset-monomial slots of `bits` index bits (`FieldRelation.readSide`, before the
inclusion and exclusion). -/
def readSide (bits : Nat) : Read (Array (Option Nat)) := do
  let mut side := Array.emptyWithCapacity (2 ^ bits)
  for _ in [:2 ^ bits] do
    match ← readN 1 with
    | 0 => side := side.push none
    | 1 => side := side.push (some (← readN 4))
    | n => failRead s!"invalid selection slot tag {n}"
  return side

/-- Read the optional section, in the layout of `FieldRelation.readExtra`. -/
def readOptional : Read (Array BitProduct × Array Selection) := do
  let mut bitProducts := #[]
  if ← takeLabel "batched Pallas bit products v1" then
    let count ← readN 8
    available (count * 20)
    for _ in [:count] do
      let eq ← readN 8
      let out ← readN 4
      let left ← readN 4
      bitProducts := bitProducts.push ⟨eq, out, left, ← readN 4⟩
  let mut selections := #[]
  if ← takeLabel "shared Pallas point selection v2" then
    let count ← readN 8
    available (count * (8 + 64 * 2 * 16 * 32))
    for _ in [:count] do
      let nRows ← readN 8
      available (64 * 2 * 16 * 32 + nRows * (8 + 8 + 8 + 16))
      let mut table := Array.emptyWithCapacity (64 * 2 * 16)
      for _ in [:64 * 2 * 16] do table := table.push (← field)
      let mut rows := Array.emptyWithCapacity nRows
      for _ in [:nRows] do
        let eq ← readN 8
        let low ← readSide 3
        let mid ← readSide 3
        rows := rows.push ⟨eq, low, mid, ← readSide 4⟩
      selections := selections.push ⟨table, rows⟩
  return (bitProducts, selections)

/-- What the placement section holds, with the grid bit of each logical wire. -/
structure PlacementPart where
  /-- The first bit after the arithmetic region. -/
  arithmetic : Nat
  /-- The first bit of the cells that bindings may name. -/
  projection : Nat
  /-- The first bit of the word additions. -/
  wordBase : Nat
  /-- The first bit after the binary region. -/
  endBit : Nat
  /-- The grid bit of each logical wire. -/
  address : Array Nat
  /-- The cell bindings. -/
  bindings : Array Binding

/-- Read the placement section, in the layout of `SeparatedBindings.read`, and compute the grid
bit of each logical wire from the address blocks as `BinaryProject.place` does: a one in a
block's mask takes the next bit of the word additions, a zero the next binary-only bit, and the
segments then put the packing order into logical order. The digests of the address blocks are
skipped, not compared; `measure` compares them. -/
def readPlacement (blocks : ByteArray) : Read PlacementPart := do
  label "separated binary witness v4"
  let arithmetic ← readN 8
  let projection ← readN 8
  let endBit ← readN 8
  let n ← readN 8
  let segments ← SeparatedBindings.segments n
  let count := (n + 63) / 64
  unless blocks.size == 16 * count do failRead "address block byte length differs from slot count"
  let digests := 33 * ((blocks.size + 65535) / 65536) + 9
  available digests
  modify fun s => {s with pos := s.pos + digests}
  let wordBase := if n == 0 then arithmetic else FieldRelation.le blocks 12 4
  let mut words := wordBase
  let mut binary := arithmetic
  let mut packed := Array.emptyWithCapacity n
  for b in [:count] do
    let mask := FieldRelation.le blocks (16 * b) 8
    let len := min 64 (n - 64 * b)
    unless mask >>> len == 0 && FieldRelation.le blocks (16 * b + 8) 4 == binary &&
        FieldRelation.le blocks (16 * b + 12) 4 == words do
      failRead s!"invalid binary address block {b}"
    for j in [:len] do
      if mask.testBit j then
        packed := packed.push words
        words := words + 1
      else
        packed := packed.push binary
        binary := binary + 1
  let mut address := packed
  if !segments.isEmpty then
    address := Array.emptyWithCapacity n
    for seg in segments do
      for i in [:seg.stop - seg.start] do
        let some a := packed[seg.first + i * seg.stride]?
          | failRead s!"segment destination {seg.first + i * seg.stride} outside the wires"
        address := address.push a
  let nBindings ← readN 8
  available (33 * nBindings)
  let mut bindings := Array.emptyWithCapacity nBindings
  for i in [:nBindings] do
    let start ← readN 8
    let width ← readN 8
    let tag ← readN 1
    if tag == 0 then
      let bit ← readN 8
      bindings := bindings.push ⟨start, width, .cell bit (← readN 8)⟩
    else if tag == 1 then
      bindings := bindings.push ⟨start, width, .constant (← field)⟩
    else failRead s!"unknown source tag {tag} for binding {i}"
  return ⟨arithmetic, projection, wordBase, endBit, address, bindings⟩

/-- Read one affine form over the wires, in the layout of `Binary.form`: a header with the
constant in its low bit and the count above it, then a tag and an index for each wire. -/
def readForm : Read Form := do
  let head ← Binary.varint
  let count := head / 2
  available (5 * count)
  let s ← get
  let mut wires := Array.emptyWithCapacity count
  for i in [:count] do
    let off := s.pos + 5 * i
    let tag := s.bytes[off]!
    let ix := FieldRelation.le s.bytes (off + 1) 4
    if tag == 0 then wires := wires.push (.grid ix)
    else if tag == 1 then wires := wires.push (.derived ix)
    else failRead s!"wire tag {tag}"
  set {s with pos := s.pos + 5 * count}
  return ⟨head % 2 == 1, wires⟩

/-- Read the `n` forms of the derived wires (`Binary.derivations`). -/
def readDerived (n : Nat) : Read (Array Form) := do
  available n
  let mut out := Array.emptyWithCapacity n
  for _ in [:n] do out := out.push (← readForm)
  return out

/-- The interleaving of gates and products of `BinarySumcheck.alignment`: the blocks of the
prefix of the binary section, or the one identity block of a flat circuit. -/
def readAlignment (binary : ByteArray) : Except String (Array Aligned) := do
  let label := "hinoki-interleaved-projections-v1".toUTF8
  if binary.extract 0 label.size != label then
    let identity := "bitz-binary-circuit-v8".toUTF8
    unless binary.extract 0 identity.size == identity do
      throw "unrecognized binary circuit encoding"
    return #[⟨0, 0, 0, 0, 1, 0⟩]
  unless label.size + 8 ≤ binary.size do throw "truncated binary alignment header"
  let n := readLE binary label.size 8
  unless n > 0 && label.size + 8 + 48 * n ≤ binary.size do
    throw "invalid binary alignment block count"
  let mut result := Array.emptyWithCapacity n
  for i in [:n] do
    let entry := fun j => readLE binary (label.size + 8 + 48 * i + 8 * j) 8
    result := result.push ⟨entry 0, entry 1, entry 2, entry 3, entry 4, entry 5⟩
  return result

/-- Read the `ng` gates in the order of the section, in the layout of `Binary.gates`, and give
each gate and each product its index in the interleaved order, as `BinarySumcheck.operands`
computes them from the alignment blocks. -/
def readGates (blocks : Array Aligned) (ng np : Nat) : Read (Array Gate) := do
  available (7 * ng)
  let mut out := Array.emptyWithCapacity ng
  let mut gate := 0
  let mut prod := 0
  for t in [:blocks.size] do
    let a := blocks[t]!
    unless a.gate == gate && a.product == prod && a.lane < a.width do failRead "alignment origins"
    let stop := (blocks[t + 1]?).elim ng (·.gate)
    unless gate ≤ stop && stop ≤ ng do failRead "alignment gate range"
    for i in [gate:stop] do
      let output ← readN 4
      let limit ← Binary.varint
      let linear ← readForm
      let tag ← readN 1
      let index := a.gateBase + a.lane + (i - a.gate) * a.width
      if tag == 1 then
        let left ← readForm
        let right ← readForm
        let slot := a.productBase + a.lane + (prod - a.product) * a.width
        out := out.push ⟨index, output, limit, linear, some ⟨slot, left, right⟩⟩
        prod := prod + 1
      else if tag == 0 then out := out.push ⟨index, output, limit, linear, none⟩
      else failRead s!"gate {i} product tag"
    gate := stop
  unless gate == ng && prod == np do failRead "gate or product count"
  return out

/-- Read the word additions until the section ends, each in the layout of `Binary.additions`.
The specification reads their count from the binary section; a section that it accepts holds
exactly that many. -/
def readAdditions : Read (Array Addition) := do
  let size := (← get).bytes.size
  let mut out := #[]
  for i in [:size / 40 + 1] do
    if (← get).pos == size then break
    let width ← readN 8
    let output ← readN 8
    let carry ← readN 8
    let before ← readN 8
    let len ← readN 8
    available len
    let mut inputs := Array.emptyWithCapacity len
    for j in [:len] do
      let tag ← readN 1
      if tag < 2 then inputs := inputs.push (.const (tag == 1))
      else if tag < 4 then inputs := inputs.push (.wire (← readN 4) (tag == 3))
      else failRead s!"addition {i} input {j}"
    out := out.push ⟨width, output, carry, before, inputs⟩
  return out

end Relation

/-- Read the compiled sections and the expansion into a `Relation`. Every section has to be
consumed to its end. Nothing is evaluated and no bound is tested beyond what reading needs;
`Relation.wf` tests the record. -/
def parse (s : Sections) (e : Expansion) : Except String Relation := do
  let f ← FieldRelation.exact "fields" s.fields Relation.readFields
  let (bitProducts, selections) ← FieldRelation.exact "optional" s.optional Relation.readOptional
  let p ← FieldRelation.exact "placement" s.placement (Relation.readPlacement e.addresses)
  unless e.counts.size == 48 do throw "relation counts"
  let n := readLE e.counts 0 8
  let ni := readLE e.counts 8 8
  let nd := readLE e.counts 16 8
  let ng := readLE e.counts 24 8
  let np := readLE e.counts 32 8
  unless n == p.address.size && e.slots.size == 4 * ni do throw "binary wire or input count"
  let inputs := (Array.range ni).map fun i => FieldRelation.le e.slots (4 * i) 4
  let blocks ← Relation.readAlignment s.binary
  let derived ← FieldRelation.exact "derived" e.derived (Relation.readDerived nd)
  let gates ← FieldRelation.exact "gates" e.gates (Relation.readGates blocks ng np)
  let additions ← FieldRelation.exact "additions" e.additions Relation.readAdditions
  return ⟨f.bits, f.rows, f.advice, f.columns, f.slots, f.coeffs, f.equations, f.products,
    f.publics, bitProducts, selections, p.arithmetic, p.projection, p.wordBase, p.endBit,
    p.address, inputs, derived, gates, additions, p.bindings⟩

namespace Relation

/-! ## Dimensions -/

/-- The number of 20-bit limbs of the slots: a slot of `w` bits has `⌈w / 20⌉`. -/
def limbCount (R : Relation) : Nat :=
  (R.slots.toList.map fun s => (s.width + 19) / 20).sum

/-- The number of gates that have a product. -/
def productCount (R : Relation) : Nat :=
  R.gates.toList.countP fun g => g.product.isSome

/-- The products in runs of one degree, in the order of the section. Each run is one group of
the field sumcheck (`PallasRun.readGates`). -/
def runs (R : Relation) : List (List Product) :=
  R.products.toList.splitBy fun a b => a.factors.size == b.factors.size

/-- The degree and the number of rows of each group of the field sumcheck, as
`PallasRun.readGates` and `PallasRun.readExtra` form them: one group for each run of products
of one degree, the bit products as further rows of the first group, one row for each run of
bit products with one right operand, and one group of degree 3 with 64 rows per selection row
for each selection. -/
def groupRows (R : Relation) : List (Nat × Nat) :=
  let groups := R.runs.map fun run => ((run.head?.map (·.factors.size)).getD 0, run.length)
  let extra := ((R.bitProducts.toList.map (·.right)).splitBy (· == ·)).length
  let groups := match groups with
    | [] => []
    | (d, n) :: rest => (d, n + extra) :: rest
  groups ++ R.selections.toList.map fun s => (3, 64 * s.rows.size)

/-- The dimensions of the relation, as `measure` computes them from the sections. -/
def dimensions (R : Relation) : Dimensions :=
  let groups := R.groupRows.map (·.1)
  ⟨ceilLg R.equations.size, ceilLg R.gates.size, ceilLg R.productCount,
    (R.limbCount * 1048575 ^ 2).log2 + 1, groups,
    R.groupRows.foldl (fun r g => max r (ceilLg g.2)) 0, groups.foldl max 0⟩

/-! ## Well-formedness -/

/-- The slot and the coefficient of each term exist. -/
def termsOk (R : Relation) (ts : Array Term) : Bool :=
  ts.all fun t => t.slot < R.slots.size && t.coeff < R.coeffs.size

/-- The field side: the header agrees with the profile, each slot has at most 255 bits inside
the grid, each slot that has a bit is inside the arithmetic columns, and every index of an
equation, product, public cell, bit product and selection is in range.

A slot of width zero is asked to start inside the grid only, not inside the arithmetic
columns. It has no bit and no limb, so nothing reads its position; the key check
(`Intervals.cover`, which skips empty ranges) and the Rust compiler do not constrain it
either. -/
def fieldOk (p : Profile) (R : Relation) : Bool :=
  R.bits == p.fieldBits && R.rows == 2 ^ p.rowLog &&
  (R.slots.all fun s => s.width ≤ 255 &&
    (s.width == 0 || s.bit + s.width ≤ p.columns * 2 ^ p.rowLog) &&
    s.bit + s.width ≤ R.bits) &&
  (R.coeffs.all fun c => c < FieldRelation.modulus) &&
  (R.equations.all fun q => q.constant < R.coeffs.size && R.termsOk q.linear) &&
  (R.products.all fun q => q.eq < R.equations.size && 2 ≤ q.factors.size && q.factors.size ≤ 5 &&
    q.coeff < R.coeffs.size && q.factors.all R.termsOk) &&
  (R.publics.all fun c => c.eq < R.equations.size && R.advice ≤ c.cell &&
    c.cell < R.advice + R.columns * R.rows) &&
  (R.bitProducts.all fun b => b.eq < R.equations.size && b.out < R.slots.size &&
    b.left < R.slots.size && b.right < R.slots.size) &&
  (R.selections.all fun s => s.table.size == 64 * 2 * 16 &&
    (s.table.all fun c => c < FieldRelation.modulus) &&
    s.rows.all fun r => r.eq % 2 == 0 && r.eq + 1 < R.equations.size &&
      r.low.size == 8 && r.mid.size == 8 && r.high.size == 16 &&
      (r.low ++ r.mid ++ r.high).all fun o => o.all (· < R.slots.size))

/-- Every logical wire of the form exists, and every derived wire of the form is below
`limit`. -/
def formOk (R : Relation) (limit : Nat) (f : Form) : Bool :=
  f.wires.all fun w => match w with
    | .grid i => i < R.address.size
    | .derived i => i < limit

/-- The values below `n` of `xs` are pairwise distinct, and all its values are below `n`. -/
def distinctBelow (n : Nat) (xs : Array Nat) : Bool :=
  (xs.foldl (fun (acc : Array Bool × Bool) x =>
    let (seen, ok) := acc
    let fresh := seen.getD x true == false
    (seen.setIfInBounds x true, ok && fresh))
    (Array.replicate n false, true)).2

/-- The binary side: the regions of the grid are in order, every logical wire is a bit of the
grid, every form names existing wires and earlier derived wires, the gates and the products are
numbered without repetition, and every binding, input and addition is in range. -/
def binaryOk (R : Relation) : Bool :=
  let np := R.productCount
  R.projection ≤ R.wordBase && R.wordBase ≤ R.arithmetic && R.arithmetic ≤ R.endBit &&
  R.endBit == R.bits &&
  (R.address.all fun a => a < R.bits) &&
  (R.inputs.all fun i => i < R.address.size) &&
  ((List.range R.derived.size).all fun i => R.formOk i R.derived[i]!) &&
  (R.gates.all fun g => g.index < R.gates.size && g.output < R.address.size &&
    g.stop ≤ R.derived.size && R.formOk g.stop g.linear &&
    g.product.all fun f => f.slot < np && R.formOk g.stop f.left &&
      R.formOk g.stop f.right) &&
  distinctBelow R.gates.size (R.gates.map (·.index)) &&
  distinctBelow np (R.gates.filterMap fun g => g.product.map (·.slot)) &&
  (R.bindings.all fun b => 0 < b.width && b.width ≤ 255 && b.start + b.width ≤ R.address.size &&
    match b.source with
    | .cell bit width => width ≤ b.width &&
        (width == 0 || (R.projection ≤ bit && bit + width ≤ R.wordBase))
    | .constant value => value < FieldRelation.modulus) &&
  (R.additions.all fun a => (a.width == 32 || a.width == 64) &&
    a.output + a.width + a.carry ≤ R.address.size && a.before ≤ R.gates.size &&
    a.inputs.size % a.width == 0 && 0 < a.inputs.size &&
    a.inputs.all fun b => match b with
      | .const _ => true
      | .wire i _ => i < R.address.size)

/-- The executable test of a relation against a profile `p` and expected dimensions `d`: the
field side, the binary side, and the dimensions of the relation are `d`. -/
def wf (p : Profile) (d : Dimensions) (R : Relation) : Bool :=
  R.fieldOk p && R.binaryOk && R.dimensions == d

/-- The relation passes the test `wf` at the profile `p` and the dimensions `d`. It says
nothing of what the relation means, and nothing of the sections it was read from. -/
def WF (p : Profile) (d : Dimensions) (R : Relation) : Prop := R.wf p d = true

/-- `WF` is decided by running the test. -/
instance (p : Profile) (d : Dimensions) (R : Relation) : Decidable (R.WF p d) :=
  inferInstanceAs (Decidable (_ = true))

/-- The optional section is empty: the relation has no bit product and no selection. Both
pinned key switch captures pass this test. -/
def plain (R : Relation) : Bool := R.bitProducts.isEmpty && R.selections.isEmpty

/-! ## A hand-made relation -/

/-- A small profile for `toy`: a grid of 40 bits in rows of 4, with 8 arithmetic columns. Only
its grid dimensions are read by `wf`; it is the profile of no key. -/
def toyProfile : Profile :=
  ⟨40, 32, 2, 8, 2, [2], 0, 0, 0, 0, 0, 0, "toy", [], ByteArray.empty⟩

/-- The dimensions of `toy`. -/
def toyDimensions : Dimensions := ⟨0, 0, 0, 42, [2], 0, 2⟩

/-- A hand-made relation. Three slots of 8 bits `x`, `y`, `z` with the equation
`x * y - z = 0`, and three wires at the bits 32, 33, 34 with one derived wire `w₀ + w₁`, the
gate `w₂ = (w₀ + w₁) + w₀ * w₁` and the first wire bound to bit 0 of `x`. -/
def toy : Relation where
  bits := 40
  rows := 4
  advice := 0
  columns := 0
  slots := #[⟨0, 8⟩, ⟨8, 8⟩, ⟨16, 8⟩]
  coeffs := #[0, 1, FieldRelation.modulus - 1]
  equations := #[⟨0, #[⟨2, 2⟩]⟩]
  products := #[⟨0, #[#[⟨0, 1⟩], #[⟨1, 1⟩]], 1⟩]
  publics := #[]
  bitProducts := #[]
  selections := #[]
  arithmetic := 32
  projection := 0
  wordBase := 32
  endBit := 40
  address := #[32, 33, 34]
  inputs := #[0, 1]
  derived := #[⟨false, #[.grid 0, .grid 1]⟩]
  gates := #[⟨0, 2, 1, ⟨false, #[.derived 0]⟩, some ⟨0, ⟨false, #[.grid 0]⟩, ⟨false, #[.grid 1]⟩⟩⟩]
  additions := #[]
  bindings := #[⟨0, 1, .cell 0 1⟩]

/-- `WF` holds for the hand-made relation, at the small profile: the test is satisfiable. This
says nothing about the relation of a key. -/
theorem toy_wf : toy.WF toyProfile toyDimensions := by
  simp +decide [WF, wf, fieldOk, binaryOk, termsOk, formOk, distinctBelow, dimensions, groupRows,
    runs, productCount, limbCount, ceilLg, toy, toyProfile, toyDimensions]

end Relation

/-- Read the relation of a circuit from its sections and expansion, and test it at the profile
and the expected dimensions of the circuit. This is the check a trace checker runs on a captured
key. Acceptance is an evaluation of `parse` and `Relation.wf`; it is not compared with
`measure` here. -/
def checkRelation (c : Circuit) (s : Sections) (e : Expansion) : Except String Relation :=
  match parse s e with
  | .error msg => .error msg
  | .ok R =>
    if R.fieldOk (profile c) then
      if R.binaryOk then
        if R.dimensions == expectedDimensions c then .ok R
        else .error s!"relation: dimensions {repr R.dimensions}"
      else .error "relation: binary side out of range"
    else .error "relation: field side out of range"

/-- What acceptance by `checkRelation` is: `parse` returned the relation, and the relation
passes the test at the profile and the expected dimensions of the circuit. -/
theorem checkRelation_eq_ok {c : Circuit} {s : Sections} {e : Expansion} {R : Relation} :
    checkRelation c s e = .ok R ↔
      parse s e = .ok R ∧ R.WF (profile c) (expectedDimensions c) := by
  unfold checkRelation Relation.WF Relation.wf
  cases parse s e with
  | error msg => simp
  | ok R' =>
    by_cases h₁ : R'.fieldOk (profile c) = true <;>
      by_cases h₂ : R'.binaryOk = true <;>
        by_cases h₃ : (R'.dimensions == expectedDimensions c) = true <;>
          simp [h₁, h₂, h₃] <;> rintro rfl <;> simp_all

end PQZcash.Hinoki.Spec

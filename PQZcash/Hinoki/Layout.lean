module

public import PQZcash.Hinoki.Relation
meta import PQZcash.Hinoki.Relation

@[expose] public section

/-!
# The layouts that a key fixes

Key generation derives layouts from a compiled circuit and a witness grid: how many messages each
reduction sends, and where its masks lie in the committed message. They fix the length of every
part of a proof but the Merkle hashes, and a verifier needs them before it reads one: decoding
refuses a stream that has another length (`PQZcash/Hinoki/Proof.lean`).

This file follows `HinokiKey::from_relation` in `halo2_proofs/src/plonk/hinoki/proof/keygen.rs`,
layout by layout:

| Here | The Rust, under `halo2_proofs/src/plonk/hinoki/` |
| --- | --- |
| `Relation.gateGroups` and what follows it | `Layout::new` in `pallas_gate_sumcheck/mod.rs` |
| `PallasLayout` | `Layout` in `proof/reductions/masked_pallas.rs` |
| `Relation.columnBits` | `Layout::with_opening` in `proof/reductions/fp64_bit_sumcheck.rs` |
| `Grid` | `Shape` in `pcs/mod.rs` |
| `MaskLayout` | `Layout` in `pcs/gkr/transcript_masks.rs` |
| `BitzLayout` | `Layout` in `pcs/bitz/mod.rs` |
| `BinaryMasks` | `BinaryMasks` in `pcs/mod.rs` |

The specification, `writeups/PIOP.md`, gives the reductions and not these numbers, so the layouts
follow the Rust alone. `PQZcash/Hinoki/Key.lean` puts them together for a key, and
`PQZcash/Hinoki/Beep/Policy.lean` has the opening's own.

## What is checked

Nothing here is proved: these are the numbers of an implementation, and they are compared with
that implementation.

* `scripts/check-layouts-against-halo2.py` has halo2's own functions, cut from the pinned source,
  recompute the layouts on a grid of parameters (`PQZcash/Hinoki/Fixtures/LayoutCases.lean`):
  whether there is a layout, the grid that it widens to, the columns of its folds, its words,
  and the lengths of the streams. CI runs it.
* `§ The Recovery circuit` computes each layout from the numbers of the Recovery circuit, and
  compares it with what the recorded proofs and keys have.
* `PQZcash/Hinoki/Fixtures/KeyCheck.lean` computes them from the Recovery key itself.

One number has a theorem elsewhere. The degree of the gate sumcheck is the one that halo2's
formula gives for the same groups, for every compiled circuit that `Relation.parse` returns
(`Relation.gateDegree_eq_of_parse` in `PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`).

The grid starts from the numbers of a masked Pallas reduction and of the bridge. What gives
those from a compiled circuit, the gate sumcheck's groups and the limbs of the slots, is
compared at the Recovery circuit only.
-/

namespace PQZcash.Hinoki

/-- `a` divided by `b`, rounded up (`div_ceil`). -/
def divCeil (a b : ℕ) : ℕ := (a + b - 1) / b

/-- The least multiple of `m` that is at least `n` (`next_multiple_of`). -/
def nextMultiple (n m : ℕ) : ℕ := divCeil n m * m

namespace Relation

/-! ## The gate sumcheck

The masked Pallas reduction runs one sumcheck over the products, grouped by their number of
forms (`Layout::new` in `pallas_gate_sumcheck/mod.rs`). -/

/-- A group of products with the same number of forms (`Group`). -/
structure GateGroup where
  /-- The number of products. -/
  terms : ℕ
  /-- The number of forms of each. -/
  degree : ℕ
  /-- The number of groups of bit products that are folded into this group. -/
  bitGroups : ℕ
  deriving DecidableEq

/-- The groups of the gate sumcheck: the products, in runs of neighbours with the same number of
forms (`chunk_by` in the Rust, `List.splitBy` here). The bit products, in runs with the same right
bit, go with a first group of two forms, which is added if there is none. A transcription of
`Layout::new`, line for line, gives the same groups (`Relation.gateGroups_eq_halo2`, in
`PQZcash/Hinoki/Relation/WriteGroups.lean`). -/
def gateGroups (r : Relation) : List GateGroup :=
  let groups := ((r.products.toList.map (·.forms.length)).splitBy (· == ·)).filterMap fun run =>
    run.head?.map fun degree =>
      ({ terms := run.length, degree := degree, bitGroups := 0 } : GateGroup)
  let bitGroups := ((r.bitProducts.toList.map (·.right)).splitBy (· == ·)).length
  if bitGroups = 0 then groups
  else
    match groups with
    | first :: rest =>
      if first.degree = 2 then { first with bitGroups := bitGroups } :: rest
      else { terms := 0, degree := 2, bitGroups := bitGroups } :: first :: rest
    | [] => [{ terms := 0, degree := 2, bitGroups := bitGroups }]

/-- The degree of the gate sumcheck: the largest number of forms, at least 2, and at least 3 with
a point selection. halo2 takes the largest number of forms as it is, and 2 without a group
(`halo2GateDegree`), which is the same degree when no product has fewer than two forms. -/
def gateDegree (r : Relation) : ℕ :=
  let degree := (r.gateGroups.map (·.degree)).foldl max 2
  if r.selections.isEmpty then degree else max degree 3

/-- An upper-limb round uses the low 126 bits. A residue has at most
this many preimages in the base field. -/
def gateMultiplicity (r : Relation) : ℕ :=
  if r.upperLimbs && r.gateDegree ≤ 256 then 2 ^ 129 else 1

def gateBound (r : Relation) : ℕ := r.gateDegree * r.gateMultiplicity

/-- **The degree of the gate sumcheck, as halo2 computes it** (`Layout::new`,
`proof/reductions/pallas_gate_sumcheck/mod.rs:119-138`), line for line:

```text
let selections = relation.selections.len();
let degree = groups.iter().map(|g| g.degree).max().unwrap_or(2);
degree: if selections == 0 { degree } else { degree.max(3) },
```

It differs from `gateDegree` only if there is a group and every group has fewer than two forms.
halo2's type of a product has two forms at least, and a compiled circuit that `Relation.parse`
returns has them (`Relation.gateDegree_eq_of_parse`,
`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`). -/
def halo2GateDegree (r : Relation) : ℕ :=
  let selections := r.selections.size
  let degree := (r.gateGroups.map (·.degree)).max?.getD 2
  if selections = 0 then degree else max degree 3

/-- The number of rounds of the gate sumcheck: enough for the largest group, and for the queries
of each point selection with the 6 bits of its two low groups. -/
def gateRounds (r : Relation) : ℕ :=
  let groups := arity ((r.gateGroups.map fun g => g.terms + g.bitGroups).foldl max 1)
  let selections := (r.selections.toList.map fun s => 6 + arity s.rows.length).foldl max 0
  max groups selections

/-- The number of values that the gate sumcheck ends with: one for each form of each group, and
three for each point selection. -/
def gateTerminals (r : Relation) : ℕ :=
  (r.gateGroups.map (·.degree)).sum + 3 * r.selections.size

/-- The number of products that are left to check after the gate sumcheck. -/
def terminalProducts (r : Relation) : ℕ :=
  r.gateTerminals - r.gateGroups.length - r.selections.size

end Relation

/-! ## The masked Pallas reduction -/

/-- The numbers of the masked Pallas reduction (`masked_pallas::Layout`). -/
structure PallasLayout where
  /-- The number of messages of the gate sumcheck. -/
  messages : ℕ
  /-- The number of products that are left to check after the gate sumcheck. -/
  products : ℕ
  /-- The number of rounds of the gate sumcheck. -/
  gateRounds : ℕ
  deriving DecidableEq

namespace PallasLayout

/-- Whether the products that are left are checked in one batch: from four of them on. -/
def batched (l : PallasLayout) : Bool := 4 ≤ l.products

/-- **The length of the Pallas stream of a proof**, in bytes (`proof_len`). The stream holds field
elements of 32 bytes: the messages of the gate sumcheck, two masked operands for each product that
is left, and the check of those products. It also holds a nonce of 8 bytes for each round of the
gate sumcheck and two more. -/
def proofLength (l : PallasLayout) : ℕ :=
  let checks := if l.batched then 2 * arity l.products + 4 else 2 * l.products
  (l.messages + 2 * l.products + checks) * 32 + (l.gateRounds + 2) * 8

/-- The number of Pallas masks of the reduction, each a field element in the committed message
(`words`): one for each message, and a triple for each product that is left. A product that is
checked alone has a second triple, and a batch has two masks for each of its rounds and two
triples. -/
def words (l : PallasLayout) : ℕ :=
  if l.batched then l.messages + 3 * l.products + 2 * arity l.products + 6
  else l.messages + 6 * l.products

end PallasLayout

namespace Relation

/-- The masked Pallas reduction of a compiled circuit (`masked_pallas::Layout::new`). -/
def pallasLayout (r : Relation) : PallasLayout where
  messages := 1 + r.gateDegree * r.gateRounds + r.gateTerminals
  products := r.terminalProducts
  gateRounds := r.gateRounds

/-! ## The bridge to the fp64 field

The bit sumcheck splits every slot into limbs of 20 bits, and the bridge sums products of two
limbs in 25 columns (`Layout::with_opening`). -/

/-- The number of limbs of 20 bits that the slots split into. -/
def limbs (r : Relation) : ℕ := r.slots.foldl (fun sum slot => sum + divCeil slot.width 20) 0

/-- The number of bits of a column of the bridge: the length in bits of
`limbs * (2 ^ 20 - 1) ^ 2`, which bounds a sum of that many products of two limbs, and 1 for no
limb. -/
def columnBits (r : Relation) : ℕ := max 1 (r.limbs * (2 ^ 20 - 1) ^ 2).size

/-- Whether every slot splits into limbs: none is wider than 13 limbs, and every limb starts
within the 25 bits of an address in the witness (the first refusals of `with_opening`). -/
def slotsSplit (r : Relation) : Bool :=
  r.slots.all fun slot =>
    slot.width ≤ 260 && (slot.width == 0 || slot.bit + 20 * ((slot.width - 1) / 20) < 2 ^ 25)

/-! ## The binary circuit -/

/-- The number of rounds of the sumcheck over the products of the binary circuit, if the circuit
has one (`binary_arity`). -/
def binaryArity (r : Relation) : Option ℕ := r.binary.map fun binary => arity binary.products

/-- The number of gates of the binary circuit, and 0 without one. -/
def binaryGates (r : Relation) : ℕ := (r.binary.map (·.gates)).getD 0

/-- The number of bits of the arithmetic witness, if the binary witness is placed apart from
it. -/
def arithmeticBits (r : Relation) : Option ℕ := r.binary.bind (·.arithmeticBits)

end Relation

/-! ## The witness grid -/

/-- The witness grid (`Shape`): the witness bits lie in rows and columns, and both numbers are
powers of two. -/
structure Grid where
  /-- The base-two logarithm of the number of rows. -/
  logRows : ℕ
  /-- The base-two logarithm of the number of columns. -/
  logColumns : ℕ
  deriving DecidableEq

namespace Grid

/-- The base-two logarithm of the number of bits. -/
def logBits (g : Grid) : ℕ := g.logRows + g.logColumns

/-- The number of rows. -/
def rows (g : Grid) : ℕ := 2 ^ g.logRows

/-- The number of columns. -/
def columns (g : Grid) : ℕ := 2 ^ g.logColumns

/-- The base-two logarithm of the number of words of 128 bits (`log_packed_len`). -/
def logWords (g : Grid) : ℕ := g.logBits - 7

/-- Whether key generation takes the grid (`Shape::new`): a row holds a word at least, and the
grid has at most `2 ^ 25` bits. -/
def valid (g : Grid) : Bool := 7 ≤ g.logRows && g.logBits ≤ 25

end Grid

/-! ## The masks of a GKR transcript -/

/-- The masks of a GKR transcript, in words of the committed message
(`transcript_masks::Layout`): the masks of the rounds, and for each layer a multiplication triple
and a second one that is sacrificed to check it. -/
structure MaskLayout where
  /-- The number of masks of the rounds. -/
  roundWords : ℕ
  /-- The number of layers. -/
  layers : ℕ
  deriving DecidableEq

namespace MaskLayout

/-- The masks of the product tree over a grid (`new`): a layer for each bit of a row address. The
layer at depth `d` has two masks for each of its rounds, of which there are `d` more than the
bits of a column address and of the four lanes of a fold. -/
def ofGrid (g : Grid) : MaskLayout where
  roundWords := ((List.range g.logRows).map fun depth => 2 * (g.logColumns + 2 + depth)).sum
  layers := g.logRows

/-- The same with `treeLog` more layers, over lanes of `2 ^ laneLog` (`with_tree`). -/
def withTree (l : MaskLayout) (laneLog treeLog : ℕ) : MaskLayout where
  roundWords := l.roundWords + ((List.range treeLog).map fun depth => 2 * (laneLog + depth)).sum
  layers := l.layers + treeLog

/-- The masks of the sumcheck over the products of a binary circuit, of `arity` rounds
(`for_circuit`): one for its first message, and two for each round. -/
def forCircuit (arity : ℕ) : MaskLayout where
  roundWords := 1 + 2 * arity
  layers := 1

/-- The number of masks (`words`). -/
def words (l : MaskLayout) : ℕ := l.roundWords + 6 * l.layers

/-- The length of the transcript in a proof, in bytes (`proof_len`): a field element of 16 bytes
for each mask of a round and four more for each layer, and a nonce of `workBytes` bytes for each
two masks of the rounds, two for each layer, and one more. -/
def proofLength (l : MaskLayout) (workBytes : ℕ) : ℕ :=
  (l.roundWords + 4 * l.layers) * 16 + (l.roundWords / 2 + 2 * l.layers + 1) * workBytes

end MaskLayout

/-! ## The BitZ reduction

The pads of the reductions lie after the witness bits, in this order: a word of 128 bits for
each integer fold, 64 bits for each of the 25 columns of the bridge, two words for each round of
the bit sumcheck, 256 bits for each Pallas mask, and 64 bits for each of 6 quotients. -/

/-- The layout of the BitZ reduction (`bitz::Layout`). -/
structure BitzLayout where
  /-- The witness grid. -/
  grid : Grid
  /-- The first bit after the witness: the number of witness bits, up to a word. -/
  firstBit : ℕ
  /-- The masked Pallas reduction, for the number of its masks. -/
  pallas : PallasLayout
  /-- The number of columns of the grid that the integer folds are over. -/
  activeColumns : ℕ
  /-- The number of bits of a column of the bridge. -/
  columnBits : ℕ
  deriving DecidableEq

namespace BitzLayout

/-- The number of integer folds: one for each active column and each of the two coordinates of
the fp64 extension. -/
def folds (l : BitzLayout) : ℕ := l.activeColumns * 2

/-- The number of bits of an integer fold: a sum of 64-bit weights over a column's rows. -/
def foldBits (l : BitzLayout) : ℕ := 64 + l.grid.logRows

/-- The bytes of the integers that the reduction sends (`integer_bytes`): a masked fold for each
active column and coordinate, and 6 quotients of 3 bytes, which are one for the Pallas bridge and
one for each of 5 congruences. -/
def integerBytes (l : BitzLayout) : ℕ := l.folds * divCeil l.foldBits 8 + 6 * 3

/-- The first bit of the pads of the bridge's columns (`column_start`). -/
def columnStart (l : BitzLayout) : ℕ := l.firstBit + l.folds * 128

/-- The first bit of the pads of the bit sumcheck's rounds (`round_start`). -/
def roundStart (l : BitzLayout) : ℕ := nextMultiple (l.columnStart + 25 * 64) 128

/-- The first bit of the Pallas masks (`pallas_start`). -/
def pallasStart (l : BitzLayout) : ℕ := l.roundStart + l.grid.logBits * 2 * 128

/-- The first bit of the pads of the quotients (`quotient_start`). -/
def quotientStart (l : BitzLayout) : ℕ := l.pallasStart + l.pallas.words * 256

/-- The number of words that hold the witness and these pads (`end_word`). -/
def endWord (l : BitzLayout) : ℕ := divCeil (l.quotientStart + 6 * 64) 128

/-- The masks of the reduction's GKR transcript (`gkr_layout`): the product tree over the grid,
and one layer more over all its lanes. -/
def gkr (l : BitzLayout) : MaskLayout :=
  (MaskLayout.ofGrid l.grid).withTree (l.grid.logColumns + 2 + l.grid.logRows) 1

/-- The layout on a grid, as the loop of `Layout::new` builds it before it tests whether it fits.
The integer folds are over every column, or over the columns that hold the arithmetic witness if
the binary witness is placed apart from it. -/
def onGrid (grid : Grid) (witnessBits : ℕ) (pallas : PallasLayout) (columnBits : ℕ)
    (arithmeticBits : Option ℕ) : BitzLayout where
  grid := grid
  firstBit := nextMultiple witnessBits 128
  pallas := pallas
  activeColumns :=
    match arithmeticBits with
    | none => grid.columns
    | some bits => max 1 (divCeil bits grid.rows)
  columnBits := columnBits

/-- Whether the layout fits its grid: there is a column for each of the 5 congruences, and the
witness and the pads are within the words of the grid. -/
def fits (l : BitzLayout) : Bool := 5 ≤ l.grid.columns && l.endWord ≤ 2 ^ l.grid.logWords

/-- Widen a grid by columns until the layout fits it, or until key generation does not take the
grid (the loop of `Layout::new`). A grid has at most `2 ^ 25` bits, so the loop ends within 26
steps, which is the fuel that `new?` gives it. -/
def widen (witnessBits : ℕ) (pallas : PallasLayout) (columnBits : ℕ) (arithmeticBits : Option ℕ) :
    ℕ → Grid → Option BitzLayout
  | 0, _ => none
  | fuel + 1, grid =>
    let layout := onGrid grid witnessBits pallas columnBits arithmeticBits
    if layout.fits then some layout
    else
      let wider : Grid := { grid with logColumns := grid.logColumns + 1 }
      if wider.valid then widen witnessBits pallas columnBits arithmeticBits fuel wider else none

/-- **The layout of the BitZ reduction** (`Layout::new`), from the grid that key generation
starts with: the grid is widened until the layout fits. It is refused if the folds are over more
columns than the grid has, if a column of the bridge has no bit or more than 63, or if a product
tree of the reduction has more leaves than twice the rows, or `2 ^ 24` of them. -/
def new? (grid : Grid) (witnessBits : ℕ) (pallas : PallasLayout) (columnBits : ℕ)
    (arithmeticBits : Option ℕ) : Option BitzLayout :=
  (widen witnessBits pallas columnBits arithmeticBits 26 grid).filter fun l =>
    let pallasTerms := 25 * columnBits + pallas.words * 256 + 24
    let fp64Terms := l.folds * l.foldBits + l.grid.logBits * 2 * 128 + 25 * columnBits
    let maxLeaves := max pallasTerms fp64Terms + 24 + 1
    l.activeColumns ≤ l.grid.columns && 0 < columnBits && columnBits ≤ 63
      && maxLeaves ≤ 2 * l.grid.rows && maxLeaves < 2 ^ 24

end BitzLayout

/-! ## The masks of the opening -/

/-- The number of masks of the ring switch (`MASK_WORDS`): one for each of the 128 lanes of a
word, and two more. -/
def ringSwitchMaskWords : ℕ := 130

/-- The length of the ring switch in a proof, in bytes (`ring_switch::proof_len`): two field
elements of 16 bytes for each round, one for each of the 128 lanes and one more, and a nonce of
`workBytes` bytes for each round and two more. -/
def ringSwitchProofLength (rounds workBytes : ℕ) : ℕ :=
  (2 * rounds + 128 + 1) * 16 + (rounds + 2) * workBytes

/-- What the committed message holds after the witness bits (`BinaryMasks`). -/
structure BinaryMasks where
  /-- The number of words that hold the witness and the pads of the BitZ reduction. -/
  witnessWords : ℕ
  /-- The number of rounds of the ring switch: the bits of an address in the witness grid. -/
  rounds : ℕ
  /-- The masks of the BitZ reduction's GKR transcript. -/
  gkr : MaskLayout
  /-- The masks of the sumcheck over the products of the binary circuit, if there is one. -/
  circuit : Option MaskLayout
  deriving DecidableEq

namespace BinaryMasks

/-- The masks of a key (`BinaryMasks::new`). -/
def ofLayout (layout : BitzLayout) (binaryArity : Option ℕ) : BinaryMasks where
  witnessWords := layout.endWord
  rounds := layout.grid.logBits
  gkr := layout.gkr
  circuit := binaryArity.map MaskLayout.forCircuit

/-- The number of masks of the two transcripts (`affine_words`). -/
def affineWords (m : BinaryMasks) : ℕ := m.gkr.words + (m.circuit.map (·.words)).getD 0

/-- **The number of words that hold the witness and its masks** (`committed_words`): the witness
and the pads of the BitZ reduction, the masks of the two transcripts, two masks for each round of
the ring switch, and the ring switch's own. -/
def committedWords (m : BinaryMasks) : ℕ :=
  m.witnessWords + m.affineWords + 2 * m.rounds + ringSwitchMaskWords

/-- The two lengths of a proof that the masks fix, in bytes. -/
structure StreamLengths where
  /-- The length of the BitZ reduction stream. -/
  reduction : ℕ
  /-- The length of the opening stream before BEEP's part. -/
  openingPrefix : ℕ
  deriving DecidableEq

/-- **The length of the BitZ reduction stream, and of the opening stream before BEEP's part**, in
bytes (`proof_lengths`). A nonce is 2 bytes if the proofs of work are compact, and 8 if not. The
reduction stream holds the integers, a nonce, and the GKR transcript. The opening stream starts
with the sumcheck over the binary circuit, if there is one, which has a nonce more when the
circuit has several gates, and then holds the ring switch. -/
def proofLengths (m : BinaryMasks) (layout : BitzLayout) (binaryGates : ℕ) (compactWork : Bool) :
    StreamLengths :=
  let workBytes := if compactWork then 2 else 8
  let binary :=
    match m.circuit with
    | none => 0
    | some circuit => (if 1 < binaryGates then workBytes else 0) + circuit.proofLength workBytes
  { reduction := layout.integerBytes + workBytes + m.gkr.proofLength workBytes
    openingPrefix := binary + ringSwitchProofLength m.rounds workBytes }

end BinaryMasks

/-! ## The Recovery circuit

The layouts of the Recovery circuit, from its numbers alone, on its grid of `2 ^ 16` rows and
`2 ^ 6` columns:

* 18,752 products of two forms, 10,764 of three, 3,104 of four and 1,048 of five, then 9,253 bit
  products whose right bit changes 3,409 times, and one point selection of 487 queries;
* 3,702,958 witness bits, of which the first 2,883,584 are the arithmetic witness, in slots that
  split into 222,961 limbs;
* a binary circuit of 1,049,872 gates, of which 777,994 have a product.

They give what the recorded runs have: a Pallas stream of 4,264 bytes and a BitZ reduction stream
of 11,306 in every recorded proof, and the 30,231 words of the witness and its masks that the
Rust exporter writes in every capture's key (`KeyCapture.dataWords`).

The tests are in two steps. `#guard` evaluates what reads the arrays of a compiled circuit, when
the file is built: the groups of the gate sumcheck, the masked Pallas reduction and the bits of
a column of the bridge. The kernel checks the rest, which is arithmetic on those few numbers.
These are tests of an implementation's numbers: `PQZcash/Hinoki/Fixtures/KeyCheck.lean` reads the
numbers from the key itself. -/

/-- A compiled circuit with the numbers of the Recovery circuit that the layouts depend on, and
nothing else of it. -/
def testRecovery : Relation where
  bits := 3702958
  rows := 65536
  adviceLength := 0
  slots := Array.replicate 222961 { bit := 0, width := 20 }
  equations := #[]
  factored := true
  products :=
    ([(18752, 2), (10764, 3), (3104, 4), (1048, 5)].flatMap fun (count, forms) =>
      List.replicate count
        ({ equation := 0, forms := List.replicate forms [], coefficient := 0 } :
          Relation.Product)).toArray
  publicCells := #[]
  instanceColumns := 0
  instanceRule := .none
  binary := some {
    start := 0
    bytes := ByteArray.empty
    bits := 1301396
    derived := 0
    inputs := 0
    gates := 1049872
    products := 777994
    additions := 0
    bindings := 0
    arithmeticBits := some 2883584 }
  bitProducts := (Array.range 9253).map fun i =>
    { equation := 0, output := 0, left := 0, right := min i 3408 }
  selections := #[{
    coefficients := []
    rows := List.replicate 487 { equation := 0, low := [], middle := [], high := [] } }]

-- The gate sumcheck: four groups, with the bit products in the first, of degree 5 and 15 rounds.
#guard testRecovery.gateGroups.map (fun g => [g.terms, g.degree, g.bitGroups])
  = [[18752, 2, 3409], [10764, 3, 0], [3104, 4, 0], [1048, 5, 0]]
#guard testRecovery.gateDegree = 5 ∧ testRecovery.gateRounds = 15
#guard testRecovery.halo2GateDegree = 5

-- The masked Pallas reduction has 93 messages and 12 products, and a column of the bridge has 58
-- bits.
#guard testRecovery.pallasLayout = { messages := 93, products := 12, gateRounds := 15 }
#guard testRecovery.columnBits = 58

-- What the layouts take of the binary circuit: 20 rounds for its products, its gates, and the
-- bits of the arithmetic witness. The proofs of work are compact.
#guard testRecovery.binaryArity = some 20 ∧ testRecovery.binaryGates = 1049872
  ∧ testRecovery.arithmeticBits = some 2883584 ∧ testRecovery.compactWork = true

/-- The masked Pallas reduction of the Recovery circuit. -/
def testPallasLayout : PallasLayout := { messages := 93, products := 12, gateRounds := 15 }

/-- The BitZ layout of the Recovery circuit on a grid of `2 ^ 16` rows, from the numbers above, if
it has one. -/
def testRecoveryLayout (logColumns columnBits : ℕ) : Option BitzLayout :=
  BitzLayout.new? { logRows := 16, logColumns := logColumns } 3702958 testPallasLayout columnBits
    (some 2883584)

/-- The Pallas stream is 4,264 bytes, and the reduction has 143 masks. -/
example : testPallasLayout.proofLength = 4264 ∧ testPallasLayout.words = 143 := by decide +kernel

/-- The BitZ layout fits the grid of 64 columns as it is: its folds are over 44 of them, and the
witness and its pads take 29,364 words of the 32,768. -/
example :
    (testRecoveryLayout 6 58).map (fun l => (l.grid, l.activeColumns, l.endWord))
      = some ({ logRows := 16, logColumns := 6 }, 44, 29364) := by
  decide +kernel

/-- The witness and its masks take 30,231 words. The BitZ reduction stream is 11,306 bytes, and
the opening stream has 3,584 before BEEP's part. -/
example :
    (testRecoveryLayout 6 58).map (fun l =>
      let masks := BinaryMasks.ofLayout l (some 20)
      (masks.committedWords, masks.proofLengths l 1049872 true))
      = some (30231, { reduction := 11306, openingPrefix := 3584 }) := by
  decide +kernel

/-- From a grid of one column, the same circuit is given the 64: the grid is widened until the
witness and its pads fit. -/
example :
    (testRecoveryLayout 0 58).map (·.grid) = some { logRows := 16, logColumns := 6 } := by
  decide +kernel

/-- With 64 bits in a column of the bridge, it has no layout. -/
example : testRecoveryLayout 6 64 = none := by decide +kernel

end PQZcash.Hinoki

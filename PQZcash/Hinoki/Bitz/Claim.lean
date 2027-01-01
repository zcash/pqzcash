module

public import PQZcash.Fields.Binary128.Generator
public import PQZcash.Hinoki.Bitz
meta import PQZcash.Fields.Binary128.Generator
meta import PQZcash.Hinoki.Bitz

@[expose] public section

/-!
# The BitZ reduction: the claim that it leaves

`PQZcash/Hinoki/Bitz.lean` has what goes through the transcript of the fifth stage of Hinoki's
verifier. This file has what the verifier computes with it: from the claims of the masked Pallas
reduction and of the fp64 bit sumcheck, and from the messages and the challenges of the exchange,
one claim that a weighted sum of the bits of the committed message is a value of the field with
`2 ^ 128` elements. The stages after it open that claim.

The specification is `writeups/PIOP.md` of halo2, "BitZ integer folds, fingerprints, and GKR". It
says what the reduction is for:

* "Given integer weights `d_i` and witness bits `b_i` in a column, the fold is `s = Σ d_i b_i`.
  The product tree has leaves `1 + (g^{d_i} - 1) b_i`, so its claimed root is `g^s`."
* "The prover announces the row fold sums XORed with their pads. The bridge column sums from
  before the bit sumcheck also have to recompose the Pallas claim, including its mask
  corrections. The prover binds a masked quotient for the multiple of the Pallas modulus in the
  lifted integer equation. This fixes the integer residual before both sides derive three
  distinct 64-bit primes from the transcript. Each prime gives a fingerprint of the same
  equality. Two further congruences check the fp64 terminal claim by recombining the row folds
  with the column weights and mask corrections, one congruence per base-field coordinate."
* "Masked GKR batches the row-fold products and the auxiliary product checks for those
  congruences. It reduces them to a binary-field weighted sum of witness and pad bits for the
  shared opening."

It gives no formula for any of it. So every formula here follows the Rust alone, under
`halo2_proofs/src/plonk/hinoki/pcs/`:

| Here | The Rust |
| --- | --- |
| `Bitz.Powers` | `Powers` in `bitz/integer_folds.rs` |
| `Bitz.Inputs.of` | `opening_weights`, `open_claim` in `proof/mod.rs` |
| `Bitz.pallasBridge`, `Bitz.fingerprints` | `pallas_bridge`, `fingerprint_bridge` |
| `Bitz.fp64Congruences` | `fp64_equation`, `reduce` in `bitz/mod.rs` |
| `Bitz.congruence` | `congruence` in `bitz/mod.rs` |
| `Bitz.roundClaim`, `Bitz.Replay.endLayer` | `reduce_round`, `finish_layer` in `gkr/mod.rs` |
| `Bitz.layerChecks` | `State::product` in `gkr/transcript_masks.rs` |
| `Bitz.tree` | `reduce_witness_with_auxiliary`, `reduce_forest`, with `State::finish` |
| `Bitz.claim` | `reduce` in `bitz/mod.rs`, with `row_claim` in `bitz/integer_folds.rs` |

## The product

A reduction for the Recovery key takes more than a million products of the field, and the
product as CompPoly has it takes a tenth of a millisecond under Lean's interpreter. So the
computations here take the product as a function, `mul`. The verifier computes with
`F128.mulFast` (`Bitz.claimOf`), which is proved to be the product of the field
(`F128.mulFast_eq`), so its claim is the one that the field's own product gives
(`claimOf_eq`).

## What is proved, and what is checked

Five things are proved here. The verifier's claim is the one that the field's own product gives
(`claimOf_eq`). The count that the exchange refuses by is the number of leaves of the
congruences that are laid out (`size_congruences`), so none of the congruences of an accepted
stage has more leaves than two lanes hold (`Key.of_bitzReductionWithin`), and such a congruence
is laid out whole, in trees that have a row for each leaf (`mem_layOut`,
`size_le_of_mem_layOut`). A round of the product tree does what a round of a sumcheck does: the
claim after it is the value of the round's polynomial at the challenge
(`eval_roundClaim_of_ne_zero`, `eval_roundClaim_zero`), where the inverse that the round takes,
which is computed as a power, is the inverse of the field (`inverse_eq_inv`). At the end of a
layer, the forms that have to be zero say that the claim is the product of the two children, if
the triple that is sacrificed is a product (`eval_claim_of_layerChecks`), and the claim after is
the two children joined at the challenge (`eval_claim_endLayer`). And the bound on the
candidates of a prime only refuses (`Key.bitzReductionWithin_mono`).

`PQZcash/Hinoki/Bitz/Congruence.lean` proves what the leaves mean. The images are powers of the
generator, which has the order of the group (`F128.orderOf_generator`). The leaves of a
congruence multiply to 1 exactly if its integer equation holds with the quotient that its mask
hides (`prod_congruence_eq_one_iff`), and the lane of a fold multiplies to the image of the
masked fold exactly if the witness's fold is what the mask hides (`fold_mul_prod_eq_iff`).

That the claim means what the reduction is for is proved in other files. The rounds and the
layers are put together into the product tree in `PQZcash/Hinoki/Soundness/ProductTree.lean`:
the products of the leaves are what the claim takes them to be, or a challenge is in a small
set. What the terms of the congruences say of the claims that the stages before left is in
`PQZcash/Hinoki/Soundness/Bridge.lean`. No chance is bounded in these files: not that of a challenge
that hides an error, nor that of a sacrificed triple that hides one, nor that of three primes that
divide a residual. The composition bounds the chance of each class of the stage
(`Composition.BitzTie.bitzWays_le`, in `PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz.lean`).

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` computes the claim for the Recovery key on every recorded
run that got past the stage, and compares it with the claim that the run records
(`Capture.sumClaimMatches` in `PQZcash/Hinoki/Capture/Key.lean`): the target, the weight of each
mask, the numbers of rows and of columns of each term, the weight of each column, and the
weights of the rows by their value at a recorded point and at the six recorded samples. The runs
that got past the stage read the same reduction. For the Recovery key the pads lie in columns
that no fold is over, so the weights that the claim takes away from the pads are zero, and the
recorded runs do not test that part of `Bitz.claim`. `§ A small case` tests it, on a layout
whose pads begin in a column that the folds are over: the weights of the claim are those of the
leaves.
-/

namespace PQZcash.Hinoki.Bitz

open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Fields BF128Ghash

/-- An element of the extension of the fp64 field, by its two coordinates. -/
local notation "Fq2" => BitWeights.Coordinates

/-! ## The claim -/

/-- A term of a sum claim: a weight for each row of the witness grid, and a weight for each
column. The bit in row `r` and column `c` has the weight `rows[r] * columns[c]`. -/
structure SumTerm where
  /-- The weight of each row. -/
  rows : Array F128
  /-- The weight of each column. -/
  columns : Array F128

/-- A claim that a weighted sum of the bits of the committed message is `target`
(`SumClaimGf`): the bits of the witness grid have the weights of the terms, and the words of the
masks have their own. -/
structure SumClaim where
  /-- The claimed sum. -/
  target : F128
  /-- The terms. -/
  terms : Array SumTerm
  /-- The weight of each word of the masks of the product tree. -/
  maskWeights : Array F128

/-! ## What the reduction takes from the stages before it -/

/-- What the reduction takes from the masked Pallas reduction and from the fp64 bit sumcheck
(`bitz::Claim`). -/
structure Inputs where
  /-- For each row, the first coordinate of its weight, as an integer below the order of the
  fp64 field. -/
  rowsConstant : Array ℕ
  /-- For each row, the second coordinate of its weight. -/
  rowsRoot : Array ℕ
  /-- The weight of each column, in the extension of the fp64 field. -/
  columns : Array Fq2
  /-- The value that the bit sumcheck ended with. -/
  terminal : Fq2
  /-- The weights of the coefficients of the bit sumcheck's rounds. -/
  roundWeights : List Fq2
  /-- The weights of the bridge columns. -/
  bridgeWeights : List Fq2
  /-- The bridge columns that the proof announces. -/
  announcedColumns : List ℕ
  /-- The constant of the Pallas claim, as an integer below the Pallas modulus. -/
  pallasTarget : ℕ
  /-- The weight of each Pallas pad. -/
  pallasWeights : List ℕ
  deriving DecidableEq

/-- **The inputs of the reduction** (`opening_weights` and `open_claim`), for a grid. The point of
the bit sumcheck is cut into the coordinates of a row and those of a column. A row has the
weight of its place at the row coordinates, and a column the weight of its place at the column
coordinates, times the weight of the terminal. -/
def Inputs.of (grid : Grid) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal)
    (bits : BitSumcheckProof) : Inputs :=
  let point := terminal.point.map BitWeights.Coordinates.ofField
  let rows := BitWeights.eqTable (point.take grid.logRows)
  let weight := BitWeights.Coordinates.ofField terminal.weight
  { rowsConstant := rows.map (·.constant.val)
    rowsRoot := rows.map (·.root.val)
    columns := (BitWeights.eqTable (point.drop grid.logRows)).map (·.mul weight)
    terminal := BitWeights.Coordinates.ofField terminal.value
    roundWeights := terminal.roundWeights.map BitWeights.Coordinates.ofField
    bridgeWeights := terminal.bridgeWeights.map BitWeights.Coordinates.ofField
    announcedColumns := bits.columns.toList.map (·.toNat)
    pallasTarget := pallas.announced.val
    pallasWeights := pallas.weights.toList.map (·.val) }

/-! ## Integers and their images

A product tree works with the powers of the generator `g = X` of the field's multiplicative
group (`F128.generator`, with `F128.orderOf_generator`). An integer `e` has the image
`g ^ e`. -/

/-- A bit of the committed message with an integer coefficient: a term of a congruence. -/
structure BitTerm where
  /-- The address of the bit. -/
  bit : ℕ
  /-- The coefficient. -/
  coefficient : ℕ

/-- A leaf of a product tree (`Factor`). With no bit it is the constant `coefficient`. With a bit
`b` it is `1 + coefficient * b`: 1 if the bit is clear, and `1 + coefficient` if it is set. -/
structure Factor where
  /-- The address of the bit, if the leaf has one. -/
  bit : Option ℕ
  /-- The coefficient. -/
  coefficient : F128

/-- The leaf that is `selected` if the bit is set, and 1 if not (`Factor::power`). -/
def Factor.ofBit (bit : ℕ) (selected : F128) : Factor :=
  { bit := some bit, coefficient := selected + 1 }

/-- The constant leaf (`Factor::constant`). -/
def Factor.constant (value : F128) : Factor := { bit := none, coefficient := value }

/-- A product tree: the lane that it is in, and its leaves from the first row on. -/
structure Tree where
  /-- The lane. -/
  lane : ℕ
  /-- The leaves. -/
  factors : Array Factor

/-- A term of a form in the masks of the product tree: a word of the masks, with a weight. -/
structure MaskTerm where
  /-- The index of the word. -/
  word : ℕ
  /-- The weight. -/
  weight : F128

/-- A value that the verifier knows up to the masks (`Affine` in `gkr/transcript_masks.rs`): the
announced element plus a form in the words of the masks. -/
structure Affine where
  /-- The announced element. -/
  announced : F128
  /-- The words of the masks, each with its weight. -/
  terms : Array MaskTerm

/-- The tables of powers of the generator (`Powers`): for an exponent of 64 bits by windows of 16
bits, and for one of 128 bits by bytes. Table `w` of a family has `g ^ (v * 2 ^ (k * w))` at
`v`, for windows of `k` bits. The Rust takes windows of 12 bits for the first family, and so
five products for an image where the wider windows here take three. Either way an image is the
power of the generator: `PQZcash/Hinoki/Bitz/Congruence.lean` proves it of these tables. -/
structure Powers where
  /-- The four tables for exponents below `2 ^ 64`. -/
  words : Array (Array F128)
  /-- The sixteen tables for exponents below `2 ^ 128`. -/
  bytes : Array (Array F128)

/-- The Pallas modulus. -/
def pallasModulus : ℕ := PALLAS_BASE_CARD

/-- The order of the fp64 field. -/
def fp64Modulus : ℕ := Fields.Fp64.modulus

/-- An inverse in the middle of its computation: the last square, and the product of the squares
so far. -/
structure Squares where
  /-- The last square. -/
  square : F128
  /-- The product of the squares so far. -/
  product : F128

section Product

variable (mul : F128 → F128 → F128)

/-- The product that the computations of this section take. -/
local infixl:70 " ⊗ " => mul

/-- The weights of the points of a Boolean cube at a point (`equality_table`): entry `k` is the
product, over the coordinates `i`, of `point[i]` if bit `i` of `k` is set and of `1 + point[i]`
if not. -/
def eqTable (point : List F128) : Array F128 :=
  point.foldl (fun table coordinate =>
    let high := table.map (· ⊗ coordinate)
    Array.zipWith (· + ·) table high ++ high) #[1]

/-- The inverse of a nonzero element, as its power `2 ^ 128 - 2`: the product of its squares
`y ^ (2 ^ i)` for `i` from 1 to 127. -/
def inverse (y : F128) : F128 :=
  ((List.range 126).foldl
    (fun (s : Squares) _ =>
      { square := s.square ⊗ s.square, product := s.product ⊗ (s.square ⊗ s.square) })
    { square := y ⊗ y, product := y ⊗ y }).product

/-- The powers of `base` from `value` on, `count` of them, after the entries of `table`. -/
def powersFrom (base : F128) : ℕ → F128 → Array F128 → Array F128
  | 0, _, table => table
  | count + 1, value, table => powersFrom base count (value ⊗ base) (table.push value)

/-- The powers `1, base, base ^ 2, …` of `base`, `count` of them. -/
def powersOf (base : F128) (count : ℕ) : Array F128 :=
  powersFrom mul base count 1 (Array.mkEmpty count)

/-- Tables of powers of the generator, by windows of `windowBits` bits (`power_tables`): table
`w` has `g ^ (v * 2 ^ (windowBits * w))` at `v`. Its base is the generator squared
`windowBits * w` times. -/
def powerTables (windows windowBits : ℕ) : Array (Array F128) :=
  (Array.range windows).map fun window =>
    powersOf mul ((fun x => x ⊗ x)^[windowBits * window] F128.generator) (2 ^ windowBits)

/-- The tables of powers. -/
def Powers.new : Powers :=
  { words := powerTables mul 4 16, bytes := powerTables mul 16 8 }

/-- The image `g ^ e` of an integer below `2 ^ 64` (`word_image`). -/
def Powers.word (p : Powers) (e : ℕ) : F128 :=
  let window (i : ℕ) : F128 := (p.words.getD i #[]).getD ((e >>> (16 * i)) &&& 65535) 1
  (window 0 ⊗ window 1) ⊗ (window 2 ⊗ window 3)

/-- The image `g ^ e` of an integer below `2 ^ 128` (`at`). -/
def Powers.power (p : Powers) (e : ℕ) : F128 :=
  (List.range 16).foldl (fun total i =>
    let byte := (e >>> (8 * i)) &&& 255
    if byte = 0 then total else total ⊗ (p.bytes.getD i #[]).getD byte 1) 1

/-- The image `g ^ -e` of an integer below `2 ^ 128` (`negative_image`): the group has
`2 ^ 128 - 1` elements. -/
def Powers.negative (p : Powers) (e : ℕ) : F128 := p.power mul (2 ^ 128 - 1 - e)

/-! ## The congruences -/

/-- **The leaves for the bits of a mask**: the prover sent an integer masked, as `masked`, by the
`bits` bits of the committed message from `start` on, and the integer counts `unit` times. The
leaf of bit `i` takes away `unit * 2 ^ i` if bit `i` of `masked` is clear, and adds it if the bit
is set, so the leaves turn the image of `unit * masked` into the image of `unit` times the
integer that the mask hides (`prod_maskLeaves` in `PQZcash/Hinoki/Bitz/Congruence.lean`). -/
def maskLeaves (p : Powers) (unit start bits masked : ℕ) : Array Factor :=
  (Array.range bits).map fun i =>
    Factor.ofBit (start + i)
      (if masked.testBit i then p.power mul (unit <<< i) else p.negative mul (unit <<< i))

/-- **The leaves of a congruence** (`congruence`). The congruence says that the sum of the
coefficients of the set bits is `target` modulo `modulus`, with the quotient that the prover sent
masked, as `masked`, by the 24 bits of the committed message from `pad` on. As a product of
images: a constant leaf for `-(target + modulus * masked)`, a leaf for each term, and the leaves
of the quotient's mask, which count `modulus` times. The product of the leaves is 1 exactly if
the sum is `target` plus `modulus` times the quotient that the mask hides, the integers being
small (`prod_congruence_eq_one_iff` in `PQZcash/Hinoki/Bitz/Congruence.lean`). -/
def congruence (p : Powers) (terms : Array BitTerm) (target modulus pad masked : ℕ) :
    Array Factor :=
  #[Factor.constant (p.negative mul (target + modulus * masked))]
    ++ terms.map (fun term => Factor.ofBit term.bit (p.word mul term.coefficient))
    ++ maskLeaves mul p modulus pad 24 masked

/-- A congruence has a leaf for each term, and 25 more. -/
theorem size_congruence (p : Powers) (terms : Array BitTerm) (target modulus pad masked : ℕ) :
    (congruence mul p terms target modulus pad masked).size = terms.size + 25 := by
  simp [congruence, maskLeaves]
  omega

end Product

/-- An integer equation over the bits of the committed message: its terms, and its target. -/
structure Equation where
  /-- The terms. -/
  terms : Array BitTerm
  /-- The target. -/
  target : ℕ

/-- **The Pallas bridge** (`pallas_bridge`), as an equation modulo the Pallas modulus. The bridge
columns recompose the Pallas claim: column `i` has the weight `2 ^ (20 i)`. A column is announced
masked by its pad, so its announced value leaves the target, and each bit of its pad has the
column's weight times its place, with the sign that the announced bit gives. Each Pallas pad has
its weight in the claim, negated, at each of its 256 bits. -/
def pallasBridge (layout : BitzLayout) (x : Inputs) : Equation := Id.run do
  let modulus := pallasModulus
  let mut terms := Array.mkEmpty (25 * layout.columnBits + 256 * x.pallasWeights.length)
  let mut target := x.pallasTarget % modulus
  let mut weight := 1
  let mut index := 0
  for masked in x.announcedColumns do
    target := (target + modulus - weight * (masked % modulus) % modulus) % modulus
    let start := layout.columnStart + 64 * index
    let mut coefficient := weight
    for j in [0:layout.columnBits] do
      let signed := if masked.testBit j then (modulus - coefficient) % modulus else coefficient
      terms := terms.push { bit := start + j, coefficient := signed }
      coefficient := coefficient * 2 % modulus
    weight := weight * 2 ^ 20 % modulus
    index := index + 1
  index := 0
  for padWeight in x.pallasWeights do
    if padWeight % modulus ≠ 0 then
      let start := layout.pallasStart + 256 * index
      let mut coefficient := (modulus - padWeight % modulus) % modulus
      for j in [0:256] do
        terms := terms.push { bit := start + j, coefficient := coefficient }
        coefficient := coefficient * 2 % modulus
    index := index + 1
  return { terms := terms, target := target }

/-- The terms of the two coordinates of an equation in the extension of the fp64 field. -/
structure CoordinateTerms where
  /-- The terms of the first coordinate. -/
  constant : Array BitTerm
  /-- The terms of the second coordinate. -/
  root : Array BitTerm

/-- Add to the terms the `width` bits from `bit` on, the first with the weight `weight` and each
next one with twice the weight of the one before (`Fp64Equation::append`). A bit whose place is
set in `complemented` has the weight negated. A coordinate of a weight that is zero adds no
term. -/
def CoordinateTerms.append (t : CoordinateTerms) (bit width : ℕ) (weight : Fq2)
    (complemented : ℕ) : CoordinateTerms := Id.run do
  let zero : Fq2 := { constant := 0, root := 0 }
  let mut constant := t.constant
  let mut root := t.root
  let mut current := weight
  for offset in [0:width] do
    let signed := if complemented.testBit offset then zero.sub current else current
    if signed.constant.val ≠ 0 then
      constant := constant.push { bit := bit + offset, coefficient := signed.constant.val }
    if signed.root.val ≠ 0 then
      root := root.push { bit := bit + offset, coefficient := signed.root.val }
    current := current.add current
  return { constant := constant, root := root }

/-- The equation of the bit sumcheck's terminal, in the extension of the fp64 field: the terms of
its two coordinates, and its target. -/
structure Fp64Equation where
  /-- The terms. -/
  terms : CoordinateTerms
  /-- The target. -/
  target : Fq2

/-- **The equation of the bit sumcheck's terminal** (`fp64_equation`). The terminal's value is the
sum of the folds, each with the weight of its column, and the second coordinate's folds also
with `u`. A fold is announced masked, so its announced value leaves the target and the bits of
its pad have the weights. The pads of the rounds' coefficients have the round weights, and the
pads of the bridge columns the bridge weights. -/
def fp64Equation (layout : BitzLayout) (x : Inputs) (folds : List ℕ) : Fp64Equation := Id.run do
  let u : Fq2 := { constant := 0, root := 1 }
  let zero : Fq2 := { constant := 0, root := 0 }
  let mut target := x.terminal
  let mut terms : CoordinateTerms := { constant := #[], root := #[] }
  let mut index := 0
  for masked in folds do
    let column := x.columns.getD (index % layout.activeColumns) zero
    let weight := if index < layout.activeColumns then column else column.mul u
    target := target.sub (weight.scale ((masked : ℕ) : Fields.Fp64.Fq))
    terms := terms.append (layout.firstBit + 128 * index) layout.foldBits weight masked
    index := index + 1
  index := 0
  for weight in x.roundWeights do
    let start := layout.roundStart + 128 * index
    terms := (terms.append start 64 weight 0).append (start + 64) 64 (weight.mul u) 0
    index := index + 1
  index := 0
  for (weight, masked) in x.bridgeWeights.zip x.announcedColumns do
    terms := terms.append (layout.columnStart + 64 * index) layout.columnBits weight masked
    index := index + 1
  return { terms := terms, target := target }

/-- The terms of a fingerprint of the bridge: the bridge's terms modulo the prime, and the 24
bits of the mask of the bridge's quotient, each with the Pallas modulus times its place, modulo
the prime. It is taken away if the bit of the announced quotient is clear, and added if the bit
is set. -/
def fingerprintTerms (bridge : Equation) (pad announced prime : ℕ) : Array BitTerm :=
  let residue := pallasModulus % prime
  bridge.terms.map (fun term => { term with coefficient := term.coefficient % prime })
    ++ (Array.range 24).map fun j =>
      let shifted := (residue <<< j) % prime
      { bit := pad + j
        coefficient := if announced.testBit j then shifted else (prime - shifted) % prime }

/-- **The number of leaves of each of the five congruences**, for the folds that were read: the
three fingerprints of the bridge, and the two coordinates of the terminal's equation. -/
def leafCounts (layout : BitzLayout) (x : Inputs) (folds : List ℕ) : List ℕ :=
  let bridge := (pallasBridge layout x).terms.size + 24 + 25
  let equation := (fp64Equation layout x folds).terms
  [bridge, bridge, bridge, equation.constant.size + 25, equation.root.size + 25]

/-- **Whether the congruences fit the product tree** (`reduce`): none has more leaves than two
lanes hold. The exchange is refused if they do not (`Bitz.exchange`). -/
def fits (layout : BitzLayout) (x : Inputs) (folds : List ℕ) : Bool :=
  (leafCounts layout x folds).all (· ≤ 2 * layout.grid.rows)

/-- **A congruence in the lanes of the product tree** (`reduce`): its first `rows` leaves in the
lane `lane` of the first block, and the rest, if there are any, in the same lane of the second
block, which is `width` lanes on. -/
def layOut (rows width lane : ℕ) (factors : Array Factor) : Array Tree :=
  (if rows < factors.size then
      #[{ lane := width + lane, factors := factors.extract rows factors.size }]
    else #[])
    ++ #[{ lane := lane, factors := factors.extract 0 rows }]

/-- A congruence that fits is laid out in trees of at most `rows` leaves, so the claim, which
gives a tree's leaf `k` the weight of the row `k`, has a row for each. -/
theorem size_le_of_mem_layOut {rows width lane : ℕ} {factors : Array Factor}
    (h : factors.size ≤ 2 * rows) {tree : Tree} (hmem : tree ∈ layOut rows width lane factors) :
    tree.factors.size ≤ rows := by
  have hhead : (factors.extract 0 rows).size ≤ rows := by
    simp only [Array.size_extract]
    omega
  have htail : (factors.extract rows factors.size).size ≤ rows := by
    simp only [Array.size_extract]
    omega
  unfold layOut at hmem
  split at hmem
  · simp at hmem
    rcases hmem with rfl | rfl
    · exact htail
    · exact hhead
  · simp at hmem
    rw [hmem]
    exact hhead

/-- **Every leaf of a congruence is laid out.** Leaf `k` is at the row `k` of the tree in the
lane `lane` if `k` is below `rows`, and at the row `k - rows` of the tree in the same lane of
the second block if not. -/
theorem mem_layOut (rows width lane : ℕ) (factors : Array Factor) {k : ℕ}
    (hk : k < factors.size) :
    ∃ tree ∈ layOut rows width lane factors,
      if k < rows then tree.lane = lane ∧ tree.factors[k]? = factors[k]?
      else tree.lane = width + lane ∧ tree.factors[k - rows]? = factors[k]? := by
  by_cases hrow : k < rows
  · refine ⟨{ lane := lane, factors := factors.extract 0 rows }, ?_, ?_⟩
    · unfold layOut
      simp
    · simp only [hrow, ↓reduceIte, true_and]
      have hlt : k < min rows factors.size - 0 := by omega
      rw [Array.getElem?_extract]
      simp only [hlt, ↓reduceIte, Nat.zero_add]
  · have hlong : rows < factors.size := by omega
    refine ⟨{ lane := width + lane, factors := factors.extract rows factors.size }, ?_, ?_⟩
    · unfold layOut
      simp [hlong]
    · simp only [hrow, ↓reduceIte, true_and]
      have hsum : rows + (k - rows) = k := by omega
      have hlt : k - rows < factors.size - rows := by omega
      rw [Array.getElem?_extract, hsum, Nat.min_self]
      simp only [hlt, ↓reduceIte]

section Product

variable (mul : F128 → F128 → F128)

/-- The product that the computations of this section take. -/
local infixl:70 " ⊗ " => mul

/-- **The three fingerprints of the Pallas bridge** (`fingerprint_bridge`): the bridge's equation
modulo each prime. The quotient of the equation by the Pallas modulus was sent masked, as
`m.bridgeQuotient`, by 24 bits of the committed message. Its announced value joins the target,
and the bits of its mask are terms. Each fingerprint is a congruence with a quotient of its
own. -/
def fingerprints (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) :
    Array (Array Factor) :=
  let bridge := pallasBridge layout x
  let pad := layout.quotientStart
  (m.primes.zipIdx.map fun (prime, index) =>
    congruence mul p (fingerprintTerms bridge pad m.bridgeQuotient prime)
      ((bridge.target % prime + pallasModulus % prime * m.bridgeQuotient) % prime) prime
      (pad + 64 * (1 + index)) (m.quotients.getD index 0)).toArray

/-- **The two congruences of the bit sumcheck's terminal** (`reduce`): the equation of the
terminal, coordinate by coordinate, modulo the order of the fp64 field. -/
def fp64Congruences (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) :
    Array (Array Factor) :=
  let equation := fp64Equation layout x m.folds
  let pad := layout.quotientStart
  #[congruence mul p equation.terms.constant equation.target.constant.val fp64Modulus
      (pad + 64 * 4) (m.quotients.getD 3 0),
    congruence mul p equation.terms.root equation.target.root.val fp64Modulus (pad + 64 * 5)
      (m.quotients.getD 4 0)]

/-- **The count of the leaves is of the congruences that are laid out.** With three primes, the
five congruences have the numbers of leaves that `leafCounts` gives, which the exchange refuses
by. -/
theorem size_congruences (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (h : m.primes.length = 3) :
    (fingerprints mul p layout x m ++ fp64Congruences mul p layout x m).toList.map (·.size)
      = leafCounts layout x m.folds := by
  obtain ⟨first, second, third, hprimes⟩ : ∃ a b c, m.primes = [a, b, c] := by
    match hm : m.primes, h with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  simp [fingerprints, fp64Congruences, leafCounts, fingerprintTerms, size_congruence, hprimes,
    List.zipIdx]

/-- **The product trees of the reduction** (`reduce`). A fold has the tree of the leaves of its
mask (`maskLeaves`), which turn the image of the announced fold into the image of the fold. It
is in the second block of lanes, at the lane of its fold and its column. A congruence is in the
third fold's lanes of the first block, and what is past a lane's rows goes on in the same lane
of the second block (`layOut`). A congruence with more leaves than the two lanes hold is not
laid out whole: the exchange refuses it (`fits`). -/
def trees (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) : Array Tree := Id.run do
  let columns := layout.grid.columns
  let rows := layout.grid.rows
  let width := columns * 4
  let mut trees : Array Tree := #[]
  let mut index := 0
  for masked in m.folds do
    let start := layout.firstBit + 128 * index
    let lane := index / layout.activeColumns * columns + index % layout.activeColumns
    trees := trees.push
      { lane := width + lane, factors := maskLeaves mul p 1 start layout.foldBits masked }
    index := index + 1
  index := 0
  for factors in fingerprints mul p layout x m ++ fp64Congruences mul p layout x m do
    trees := trees ++ layOut rows width (2 * columns + index) factors
    index := index + 1
  return trees

/-! ## The product tree, with its masks -/

/-- The form times a weight (`scale`). -/
def Affine.scale (a : Affine) (weight : F128) : Affine :=
  { announced := a.announced ⊗ weight
    terms := a.terms.map fun term => { term with weight := term.weight ⊗ weight } }

/-- The form plus a weight times another (`add_scaled`). -/
def Affine.addScaled (a b : Affine) (weight : F128) : Affine :=
  { announced := a.announced + weight ⊗ b.announced
    terms := a.terms ++ b.terms.map fun term => { term with weight := term.weight ⊗ weight } }

/-- A masked field element that the prover sent: the announced element, plus the word of the
masks that masks it. -/
def Affine.masked (announced : F128) (word : ℕ) : Affine :=
  { announced := announced, terms := #[{ word := word, weight := 1 }] }

/-- **The claim after a round** (`reduce_round`), for the claim before it, the coordinate `y` of
the point that the round is for, the round's two masked fields at the words `word` and
`word + 1`, and its challenge `x`. The round's polynomial `q` has `(1 + y) q(0) + y q(1)` for
the claim before. The prover sends its leading coefficient, and `q(1)` if `y` is zero and `q(0)`
if not. The claim after is `q(x)`. -/
def roundClaim (claim : Affine) (y : F128) (round : Round) (word : ℕ) : Affine :=
  let x := round.challenge
  let prior := if y = 0 then 1 + x else x ⊗ inverse mul y
  let endpoint := if y = 0 then x else 1 + x + (1 + y) ⊗ prior
  (((Affine.scale mul claim prior).addScaled mul (Affine.masked round.endpoint word)
    endpoint).addScaled mul (Affine.masked round.high (word + 1)) (x ⊗ (1 + x)))

/-- The product tree in the middle of its replay (`State`, with the point): the claim, the point,
the number of rounds so far, and the forms that have to be zero. -/
structure Replay where
  /-- The claim. -/
  claim : Affine
  /-- The point. -/
  point : Array F128
  /-- The number of rounds so far. Round `k` has the words `2 k` and `2 k + 1` of the masks. -/
  rounds : ℕ
  /-- The forms that the prover claims are zero. -/
  checks : Array Affine

/-- A round for the coordinate `index` of `point`, which the round's challenge replaces. -/
def Replay.round (s : Replay) (point : Array F128) (index : ℕ) (round : Round) : Replay :=
  { s with
    claim := roundClaim mul s.claim (point.getD index 0) round (2 * s.rounds)
    rounds := s.rounds + 1 }

/-- The four forms that the end of a layer says are zero (`State::product`). -/
structure LayerChecks where
  /-- The product of the two children, by the first triple of the masks, plus the claim. -/
  product : Affine
  /-- The first difference of the sacrifice, plus its masks. -/
  first : Affine
  /-- The second difference of the sacrifice, plus its masks. -/
  second : Affine
  /-- The product of the two differences, plus its masks: the first triple against the second. -/
  third : Affine

/-- **The forms that the end of a layer says are zero** (`State::product`), for the claim before
it and the six words of the masks from `start` on: a triple `a`, `b`, `c` and a second one `a'`,
`b'`, `c'`, which is sacrificed. The prover sent the two children masked by `a` and `b`. Their
product has to be the claim, which is checked with `c`: the form of the product, plus the claim,
has to be zero. That `c` is the product of `a` and `b` is checked against the second triple: the
prover sent `a + tau a'` and `b + b'`, and the product of the two has its own form. -/
def layerChecks (claim : Affine) (start : ℕ) (layer : Layer) : LayerChecks :=
  let product : Affine :=
    { announced := layer.left ⊗ layer.right
      terms := #[{ word := start, weight := layer.right },
        { word := start + 1, weight := layer.left }, { word := start + 2, weight := 1 }] }
  { product := product.addScaled mul claim 1
    first :=
      { announced := layer.first
        terms := #[{ word := start, weight := 1 }, { word := start + 3, weight := layer.tau }] }
    second :=
      { announced := layer.second
        terms := #[{ word := start + 1, weight := 1 }, { word := start + 4, weight := 1 }] }
    third :=
      { announced := layer.first ⊗ layer.second
        terms := #[{ word := start + 2, weight := 1 }, { word := start + 5, weight := layer.tau },
          { word := start + 3, weight := layer.tau ⊗ layer.second },
          { word := start + 4, weight := layer.first }] } }

/-- **The end of a layer** (`finish_layer`), at the six words of the masks from `start` on. The
four forms of `layerChecks` join the forms that have to be zero. The claim after is the two
children, which the prover sent masked, joined at the layer's last challenge. -/
def Replay.endLayer (s : Replay) (start : ℕ) (layer : Layer) : Replay :=
  let left := Affine.masked layer.left start
  let right := Affine.masked layer.right (start + 1)
  let checks := layerChecks mul s.claim start layer
  { s with
    claim := (Affine.scale mul left (1 + layer.join)).addScaled mul right layer.join
    checks :=
      (((s.checks.push checks.product).push checks.first).push checks.second).push checks.third }

/-- What the product tree leaves: the point, the coordinate that joined the two blocks of lanes
as the last layer has it, the announced part of the claim, and the weight of each word of the
masks. -/
structure TreeClaim where
  /-- The point: the coordinates of a lane, and then those of a row. -/
  point : Array F128
  /-- The coordinate between the two blocks of lanes. -/
  branch : F128
  /-- The announced part of the claim. -/
  target : F128
  /-- The weight of each word of the masks. -/
  maskWeights : Array F128

/-- **The product tree** (`reduce_witness_with_auxiliary`, `reduce_forest` and `State::finish`),
from its root and what went through the transcript. The first layer has a round for each
coordinate of a lane, from the last to the first, and its last challenge is the coordinate
between the two blocks of lanes. A later layer has a round for each coordinate of a row so far,
from the last to the first, then one for the coordinate between the blocks and one for each
coordinate of a lane, and its last challenge is a new coordinate of a row. At the end the forms
that have to be zero are added to the claim, each with a challenge of the last block. -/
def tree (grid : Grid) (root : F128) (m : Messages) : TreeClaim := Id.run do
  let lanes := grid.logColumns + 2
  let roundWords := 2 * (layerRounds grid).sum
  let empty : Layer :=
    { rounds := [], left := 0, right := 0, tau := 0, first := 0, second := 0, join := 0 }
  let mut s : Replay :=
    { claim := { announced := root, terms := #[] }, point := m.point.toArray, rounds := 0,
      checks := #[] }
  let first := m.layers.headD empty
  let mut index := lanes
  for round in first.rounds do
    index := index - 1
    s := { s.round mul s.point index round with point := s.point.set! index round.challenge }
  s := s.endLayer mul roundWords first
  let mut branch := first.join
  let mut depth := 0
  for layer in m.layers.drop 1 do
    let mut rounds := layer.rounds
    let mut row := s.point.size
    for _ in [0:depth] do
      row := row - 1
      if let round :: rest := rounds then
        s := { s.round mul s.point row round with point := s.point.set! row round.challenge }
        rounds := rest
    let mut lanePoint := (s.point.extract 0 lanes).push branch
    let mut lane := lanes + 1
    for _ in [0:lanes + 1] do
      lane := lane - 1
      if let round :: rest := rounds then
        s := s.round mul lanePoint lane round
        lanePoint := lanePoint.set! lane round.challenge
        rounds := rest
    branch := lanePoint.getD lanes 0
    let mut point := s.point
    for coordinate in [0:lanes] do
      point := point.set! coordinate (lanePoint.getD coordinate 0)
    s := { (s.endLayer mul (roundWords + 6 * (1 + depth)) layer) with
      point := point.push layer.join }
    depth := depth + 1
  let mut claim := s.claim
  for (check, weight) in s.checks.toList.zip m.batch do
    claim := claim.addScaled mul check weight
  let mut weights := Array.replicate (roundWords + 6 * (grid.logRows + 1)) (0 : F128)
  for term in claim.terms do
    weights := weights.modify term.word (· + term.weight)
  return { point := s.point, branch := branch, target := claim.announced, maskWeights := weights }

/-- **The root of the product tree** (`reduce`): the lanes' roots, each with the weight of its
lane at the root point. The lane of a fold has the image of the announced fold, and every other
lane has 1. -/
def root (p : Powers) (layout : BitzLayout) (m : Messages) : F128 := Id.run do
  let columns := layout.grid.columns
  let weights := eqTable mul m.point
  let mut root : F128 := 0
  for lane in [0:weights.size] do
    let fold := lane / columns
    let column := lane % columns
    let value : F128 :=
      if fold < 2 ∧ column < layout.activeColumns then
        p.power mul (m.folds.getD (fold * layout.activeColumns + column) 0)
      else 1
    root := root + weights.getD lane 0 ⊗ value
  return root

/-- **The claim that the reduction leaves** (`reduce`, with `row_claim`), for the tables of
powers, the layout of the key, the inputs from the stages before, and what went through the
transcript.

The product tree leaves a point and a claim about the leaves of every lane at that point. A leaf
of a fold's tree or of a congruence is a constant or is linear in a bit of the pads, so it adds
to the target or to the weight of its bit. The leaves of the witness's lanes are `1 +
(g ^ d - 1) b` for the bit `b` of a row and a column, with the image of the row's weight, so the
rows and the columns have weights in tables: the first term. The pads lie in the witness grid
too, where the first term gives them weights that they do not have, so those are taken away, and
the weights of the pads are a term for each column that they are in. -/
def claim (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) : SumClaim :=
  Id.run do
    let grid := layout.grid
    let columns := grid.columns
    let rowCount := grid.rows
    let width := columns * 4
    let lanesLog := grid.logColumns + 2
    let t := tree mul grid (root mul p layout m) m
    let point := t.point.toList
    let lanes := eqTable mul (point.take lanesLog)
    let rows := eqTable mul (point.drop lanesLog)
    let branches : Array F128 := #[1 + t.branch, t.branch]
    let mut target := t.target
    let mut padding := Array.replicate (layout.endWord * 128 - layout.firstBit) (0 : F128)
    for tree in trees mul p layout x m do
      let scale := branches.getD (tree.lane / width) 0 ⊗ lanes.getD (tree.lane % width) 0
      let mut row := 0
      for factor in tree.factors do
        let weight := scale ⊗ rows.getD row 0
        match factor.bit with
        | some bit =>
          if factor.coefficient ≠ 0 then
            padding := padding.modify (bit - layout.firstBit) (· + weight ⊗ factor.coefficient)
        | none =>
          if factor.coefficient ≠ 1 then target := target + weight ⊗ (factor.coefficient + 1)
        row := row + 1
    let folds := eqTable mul ((point.drop grid.logColumns).take 2)
    let first := folds.getD 0 0 ⊗ branches.getD 0 0
    let second := folds.getD 1 0 ⊗ branches.getD 0 0
    let rowTable := (Array.range rowCount).map fun row =>
      rows.getD row 0
        ⊗ (first ⊗ (p.word mul (x.rowsConstant.getD row 0) + 1)
          + second ⊗ (p.word mul (x.rowsRoot.getD row 0) + 1))
    let columnTable := (eqTable mul (point.take grid.logColumns)).mapIdx fun column weight =>
      if column < layout.activeColumns then weight else 0
    let mut offset := 0
    for _ in [0:padding.size] do
      let bit := layout.firstBit + offset
      padding := padding.modify offset
        (· + rowTable.getD (bit % rowCount) 0 ⊗ columnTable.getD (bit / rowCount) 0)
      offset := offset + 1
    let mut terms : Array SumTerm := #[{ rows := rowTable, columns := columnTable }]
    let mut column := layout.firstBit / rowCount
    let mut row := layout.firstBit % rowCount
    let mut done := 0
    for _ in [0:columns] do
      if done < padding.size then
        let length := min (rowCount - row) (padding.size - done)
        terms := terms.push
          { rows := Array.replicate row (0 : F128) ++ padding.extract done (done + length)
              ++ Array.replicate (rowCount - row - length) 0
            columns := (Array.replicate columns (0 : F128)).set! column 1 }
        done := done + length
        column := column + 1
        row := 0
    return { target := target + 1, terms := terms, maskWeights := t.maskWeights }

end Product

/-- The tables of powers that the verifier computes with: by `F128.mulFast`, once. -/
def powers : Powers := Powers.new F128.mulFast

/-- **The claim of the verifier**, computed with `F128.mulFast`. -/
def claimOf (layout : BitzLayout) (x : Inputs) (m : Messages) : SumClaim :=
  claim F128.mulFast powers layout x m

/-- **The verifier's claim is the one that the product of the field gives.** `F128.mulFast` is
that product, so the computation with it is the computation with the field's own. -/
theorem claimOf_eq (layout : BitzLayout) (x : Inputs) (m : Messages) :
    claimOf layout x m = claim (· * ·) (Powers.new (· * ·)) layout x m := by
  rw [claimOf, powers, F128.mulFast_eq_mul]

/-- A claim that was computed before, with the layout, the inputs and the messages that it was
computed from. -/
structure Known where
  /-- The layout. -/
  layout : BitzLayout
  /-- The inputs. -/
  inputs : Inputs
  /-- The messages. -/
  messages : Messages
  /-- The claim that was computed from them. -/
  claim : SumClaim

/-- The claim of the verifier, or a claim that was computed before from the same layout, inputs
and messages. A program that runs the stage on several proofs that read the same reduction
computes the claim once. -/
def claimOfWith (known : Option Known) (layout : BitzLayout) (x : Inputs) (m : Messages) :
    SumClaim :=
  match known with
  | some k =>
    if k.layout = layout ∧ k.inputs = x ∧ k.messages = m then k.claim else claimOf layout x m
  | none => claimOf layout x m

/-- **A claim that was computed before is the claim.** If the known claim is the verifier's
claim of what it is known for, then `claimOfWith` is `claimOf`. -/
theorem claimOfWith_eq {known : Option Known}
    (h : ∀ k, known = some k → k.claim = claimOf k.layout k.inputs k.messages) :
    claimOfWith known = claimOf := by
  funext layout x m
  unfold claimOfWith
  split
  · rename_i k
    split
    · rename_i hsame
      obtain ⟨hlayout, hinputs, hmessages⟩ := hsame
      rw [h k rfl, hlayout, hinputs, hmessages]
    · rfl
  · rfl

/-- The squares and the product that `inverse` carries, with the product of the field: after `n`
steps, `y ^ (2 ^ (n + 1))` and `y ^ (2 ^ (n + 2) - 2)`. -/
theorem inverse_fold (y : F128) (n : ℕ) :
    (List.range n).foldl
        (fun (s : Squares) _ =>
          { square := s.square * s.square, product := s.product * (s.square * s.square) })
        { square := y * y, product := y * y }
      = { square := y ^ (2 ^ (n + 1)), product := y ^ (2 ^ (n + 2) - 2) } := by
  induction n with
  | zero => simp [pow_two]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    have hle : 2 ≤ 2 ^ (n + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [List.foldl_cons, List.foldl_nil, Squares.mk.injEq]
    constructor
    · rw [← pow_add]
      congr 1
      rw [pow_succ]
      ring
    · rw [← pow_add, ← pow_add]
      congr 1
      have h3 : 2 ^ (n + 1 + 2) = 2 ^ (n + 2) + 2 ^ (n + 2) := by rw [pow_succ]; ring
      have h1 : 2 ^ (n + 1 + 1) = 2 ^ (n + 2) := rfl
      omega

/-- With the product of the field, `inverse` is the power `2 ^ 128 - 2`. -/
theorem inverse_eq_pow (y : F128) : inverse (· * ·) y = y ^ (2 ^ 128 - 2) := by
  have h := inverse_fold y 126
  unfold inverse
  rw [h]

/-- **With the product of the field, `inverse` is the inverse**, of an element that is not
zero. So the weight that a round gives the claim before it is the round's challenge over the
coordinate that the round is for, as the Rust has it. -/
theorem inverse_eq_inv {y : F128} (hy : y ≠ 0) : inverse (· * ·) y = y⁻¹ := by
  rw [inverse_eq_pow]
  have hone : y ^ (2 ^ 128 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one y hy
    rwa [F128.card] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ]
  exact hone

/-! ## What a round and the end of a layer do

With the product of the field, the forms in the masks have values. The claim after a round is
the value of the round's polynomial at the challenge. At the end of a layer, the forms that have
to be zero say that the claim is the product of the two children, if the triple that is
sacrificed is a product, and the claim after is the two children joined at the challenge. -/

/-- The value of a form at the masks. -/
def Affine.eval (a : Affine) (masks : ℕ → F128) : F128 :=
  a.announced + (a.terms.toList.map fun term => term.weight * masks term.word).sum

/-- The weighted masks of a list of terms, each weight times `weight`, sum to `weight` times the
sum without it. -/
private theorem sum_scaled (terms : List MaskTerm) (weight : F128) (masks : ℕ → F128) :
    ((terms.map fun term => { term with weight := term.weight * weight }).map
      fun term => term.weight * masks term.word).sum
      = (terms.map fun term => term.weight * masks term.word).sum * weight := by
  induction terms with
  | nil => simp
  | cons head tail ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    ring

/-- The value of a form times a weight is its value times the weight. -/
theorem Affine.eval_scale (a : Affine) (weight : F128) (masks : ℕ → F128) :
    (Affine.scale (· * ·) a weight).eval masks = a.eval masks * weight := by
  simp only [Affine.eval, Affine.scale, Array.toList_map, sum_scaled]
  ring

/-- The value of a form plus a weight times another is the sum of the values, the second times
the weight. -/
theorem Affine.eval_addScaled (a b : Affine) (weight : F128) (masks : ℕ → F128) :
    (Affine.addScaled (· * ·) a b weight).eval masks = a.eval masks + weight * b.eval masks := by
  simp only [Affine.eval, Affine.addScaled, Array.toList_append, Array.toList_map,
    List.map_append, List.sum_append, sum_scaled]
  ring

/-- A masked field element stands for the announced element plus its mask. -/
theorem Affine.eval_masked (announced : F128) (word : ℕ) (masks : ℕ → F128) :
    (Affine.masked announced word).eval masks = announced + masks word := by
  simp [Affine.eval, Affine.masked]

/-- **The claim after a round is the round's polynomial at the challenge**, for a coordinate `y`
that is not zero. Let the polynomial be `c0 + c1 X + c2 X ^ 2`. If the claim before the round is
`(1 + y)` times its value at 0 plus `y` times its value at 1, and the two masked fields of the
round stand for its value at 0 and for its leading coefficient, then the claim after the round
has its value at the challenge. -/
theorem eval_roundClaim_of_ne_zero {claim : Affine} {y : F128} (hy : y ≠ 0) {round : Round}
    {word : ℕ} {masks : ℕ → F128} {c0 c1 c2 : F128}
    (hclaim : claim.eval masks = (1 + y) * c0 + y * (c0 + c1 + c2))
    (hendpoint : round.endpoint + masks word = c0)
    (hhigh : round.high + masks (word + 1) = c2) :
    (roundClaim (· * ·) claim y round word).eval masks
      = c0 + c1 * round.challenge + c2 * round.challenge ^ 2 := by
  simp only [roundClaim, hy, ↓reduceIte, Affine.eval_addScaled, Affine.eval_scale,
    Affine.eval_masked, inverse_eq_inv hy, hclaim, hendpoint, hhigh]
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  have hprior : round.challenge * y⁻¹ * y = round.challenge := by field_simp
  linear_combination (c0 + c1 + c2) * hprior
    + (round.challenge * y⁻¹ * (1 + y) * c0 + round.challenge * c0 + round.challenge * c2) * h2

/-- **The claim after a round is the round's polynomial at the challenge**, for a coordinate that
is zero. The claim before the round is then the polynomial's value at 0, and the first masked
field of the round stands for its value at 1. -/
theorem eval_roundClaim_zero {claim : Affine} {round : Round} {word : ℕ} {masks : ℕ → F128}
    {c0 c1 c2 : F128} (hclaim : claim.eval masks = c0)
    (hendpoint : round.endpoint + masks word = c0 + c1 + c2)
    (hhigh : round.high + masks (word + 1) = c2) :
    (roundClaim (· * ·) claim 0 round word).eval masks
      = c0 + c1 * round.challenge + c2 * round.challenge ^ 2 := by
  simp only [roundClaim, ↓reduceIte, Affine.eval_addScaled, Affine.eval_scale,
    Affine.eval_masked, hclaim, hendpoint, hhigh]
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  linear_combination (round.challenge * c0 + round.challenge * c2) * h2

/-- **The first form of a layer's end**: the product of the two children, plus the error of the
first triple, plus the claim. The error of a triple `a`, `b`, `c` is `c + a b`, which is zero if
`c` is the product. So with a triple that is a product, the form is zero exactly if the claim is
the product of the children. -/
theorem eval_product_layerChecks (claim : Affine) (start : ℕ) (layer : Layer)
    (masks : ℕ → F128) :
    (layerChecks (· * ·) claim start layer).product.eval masks
      = (layer.left + masks start) * (layer.right + masks (start + 1))
        + (masks (start + 2) + masks start * masks (start + 1)) + claim.eval masks := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  simp only [layerChecks, Affine.eval_addScaled]
  simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linear_combination (-(masks start * masks (start + 1))) * h2

/-- **The sacrifice.** If the two differences are the ones that the prover sent, the third form
is the error of the first triple plus `tau` times the error of the second. So it is zero only if
the first error is `tau` times the second, and `tau` is sampled after both triples are
committed. -/
theorem eval_third_layerChecks {claim : Affine} {start : ℕ} {layer : Layer} {masks : ℕ → F128}
    (hfirst : (layerChecks (· * ·) claim start layer).first.eval masks = 0)
    (hsecond : (layerChecks (· * ·) claim start layer).second.eval masks = 0) :
    (layerChecks (· * ·) claim start layer).third.eval masks
      = (masks (start + 2) + masks start * masks (start + 1))
        + layer.tau * (masks (start + 5) + masks (start + 3) * masks (start + 4)) := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  simp only [layerChecks, Affine.eval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at hfirst hsecond ⊢
  linear_combination (layer.second + masks (start + 4)) * hfirst - masks start * hsecond
    - (layer.tau * masks (start + 3) * masks (start + 4)) * h2

/-- **The two triples of the masks at the end of a layer are triples of a product**, for the
six words from `start` on: the third word of each is the product of the first two. An honest
prover commits to such triples. -/
def TriplesHold (masks : ℕ → F128) (start : ℕ) : Prop :=
  masks (start + 2) = masks start * masks (start + 1)
    ∧ masks (start + 5) = masks (start + 3) * masks (start + 4)

/-- **What the end of a layer checks.** If the four forms are zero, and the triple that is
sacrificed is a product, then the claim before the layer's end is the product of the two
children. That the sacrificed triple is a product is not checked: an error in it, and one in the
first triple that is `tau` times it, pass. -/
theorem eval_claim_of_layerChecks {claim : Affine} {start : ℕ} {layer : Layer}
    {masks : ℕ → F128}
    (hproduct : (layerChecks (· * ·) claim start layer).product.eval masks = 0)
    (hfirst : (layerChecks (· * ·) claim start layer).first.eval masks = 0)
    (hsecond : (layerChecks (· * ·) claim start layer).second.eval masks = 0)
    (hthird : (layerChecks (· * ·) claim start layer).third.eval masks = 0)
    (hsacrificed : masks (start + 5) = masks (start + 3) * masks (start + 4)) :
    claim.eval masks = (layer.left + masks start) * (layer.right + masks (start + 1)) := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  rw [eval_third_layerChecks hfirst hsecond, hsacrificed] at hthird
  rw [eval_product_layerChecks] at hproduct
  linear_combination hproduct - hthird
    + (layer.tau * (masks (start + 3) * masks (start + 4))
      - (layer.left + masks start) * (layer.right + masks (start + 1))) * h2

/-- **The claim after the end of a layer is the two children joined at the challenge**: the
value at the challenge of the line through the left child at 0 and the right child at 1. -/
theorem eval_claim_endLayer (s : Replay) (start : ℕ) (layer : Layer) (masks : ℕ → F128) :
    (s.endLayer (· * ·) start layer).claim.eval masks
      = (1 + layer.join) * (layer.left + masks start)
        + layer.join * (layer.right + masks (start + 1)) := by
  simp only [Replay.endLayer, Affine.eval_addScaled, Affine.eval_scale, Affine.eval_masked]
  ring

/-! ## A small case: the claim against the leaves

The recorded runs of the Recovery key do not test the weights that the claim takes away from the
pads, since its pads lie in columns that no fold is over. Here is a layout whose pads begin in a
column that the folds are over, with messages that no prover sent.

Whatever the messages are, the weights of the claim have to be those of the leaves. Let the
product tree leave a point and a form with the announced part `a`. Every leaf of every lane has
a weight at the point, and the weights of all of them sum to 1. So for any bits of the committed
message, the weighted sum of the bits, plus the claim's target, plus `a`, is the sum over the
leaves of their weight times their value. The interpreter checks it for one choice of the bits,
with the product that the verifier takes. It takes the trees as `trees` lays them out: that a
congruence is laid out whole is `mem_layOut`. -/

/-- A field element for the small case: the low 128 bits of a multiple of `k + 1`. -/
def caseField (k : ℕ) : F128 :=
  ofBitVec (BitVec.ofNat 128 ((k + 1) * 0x9E3779B97F4A7C15F39CC0605CEDC835))

/-- A bit of the committed message for the small case: two addresses in five have it set. -/
def caseBit (address : ℕ) : Bool := (address * 2654435761 + 40503) % 5 < 2

/-- The layout of the small case: `2 ^ 11` rows and 8 columns, a witness of one column, and
folds over two columns. The pads are in the columns from the second on, so those of the second
column are in a column that the folds are over. -/
def caseLayout : BitzLayout where
  grid := { logRows := 11, logColumns := 3 }
  firstBit := 2048
  pallas := { messages := 3, products := 0, gateRounds := 0 }
  activeColumns := 2
  columnBits := 3

/-- The inputs of the small case: weights of the rows, of the two columns, of the 14 rounds of
a bit sumcheck and of the bridge, and three Pallas pads, of which the second has no weight. -/
def caseInputs : Inputs :=
  let coordinates (constant root : ℕ) : Fq2 :=
    { constant := (constant : Fields.Fp64.Fq), root := (root : Fields.Fp64.Fq) }
  { rowsConstant :=
      (Array.range 2048).map fun row => (row + 1) * 0x9E3779B97F4A7C15 % fp64Modulus
    rowsRoot := (Array.range 2048).map fun row => (row + 3) * 0xC2B2AE3D27D4EB4F % fp64Modulus
    columns := #[coordinates 3 5, coordinates 7 11]
    terminal := coordinates 13 17
    roundWeights := (List.range 14).map fun i => coordinates (i + 19) (2 * i + 23)
    bridgeWeights := (List.range 25).map fun i => coordinates (3 * i + 29) (i + 31)
    announcedColumns := (List.range 25).map (· % 8)
    pallasTarget := 12345678901234567890
    pallasWeights := [5, 0, 7] }

/-- The messages of the small case: four folds, the quotients, three primes, a root point of
five coordinates, the 12 layers of the product tree with their rounds, and the last block. -/
def caseMessages : Messages :=
  { folds := [0x5a5a5a5a5a5a5a5a5a5, 0x123456789abcdef0123, 7, 2 ^ 75 - 1]
    bridgeQuotient := 0xabcdef
    primes := [9695168670446674043, 10011876158827045183, 12705235227038245691]
    quotients := [1, 0x800001, 0xffffff, 0, 0x123456]
    point := (List.range 5).map fun k => caseField (100 + k)
    layers := (layerRounds caseLayout.grid).zipIdx.map fun (count, index) =>
      { rounds := (List.range count).map fun k =>
          { endpoint := caseField (1000 * index + 3 * k)
            high := caseField (1000 * index + 3 * k + 1)
            challenge := caseField (1000 * index + 3 * k + 2) }
        left := caseField (1000 * index + 900)
        right := caseField (1000 * index + 901)
        tau := caseField (1000 * index + 902)
        first := caseField (1000 * index + 903)
        second := caseField (1000 * index + 904)
        join := caseField (1000 * index + 905) }
    batch := (List.range 48).map fun k => caseField (20000 + k) }

/-- **Whether a claim has the weights of the leaves**, for a layout, the inputs, the messages, and
a choice of the bits of the committed message. `weighted` is the sum of the claim's weights of
the bits that are set: a bit has, for each term, the weight of its row times the weight of its
column. `leaves` is the sum, over the leaves of the trees, of the leaf's weight at the point
times its value less one. `witness` is the same sum over the leaves of the witness's lanes,
where a leaf is `1 + (g ^ d - 1) b` for the bit `b` of its row and column, and the pads count as
clear. The weights of all the leaves sum to 1, so the claim has the weights of the leaves if
`weighted`, the claim's target, the announced part that the product tree left, and 1 sum to
`leaves` and `witness`. -/
def holdsLeaves (layout : BitzLayout) (x : Inputs) (m : Messages) (bit : ℕ → Bool) : Bool :=
  let grid := layout.grid
  let mul := F128.mulFast
  let claim := claimOf layout x m
  let t := tree mul grid (root mul powers layout m) m
  let point := t.point.toList
  let lanes := eqTable mul (point.take (grid.logColumns + 2))
  let rows := eqTable mul (point.drop (grid.logColumns + 2))
  let branches : Array F128 := #[1 + t.branch, t.branch]
  let width := 4 * grid.columns
  let weighted := (List.range (grid.rows * grid.columns)).foldl (fun sum address =>
    if bit address then
      claim.terms.foldl (fun sum term =>
        let column := term.columns.getD (address / grid.rows) 0
        if column = 0 then sum else sum + mul (term.rows.getD (address % grid.rows) 0) column) sum
    else sum) 0
  let leaves := (trees mul powers layout x m).foldl (fun sum tree =>
    let scale := mul (branches.getD (tree.lane / width) 0) (lanes.getD (tree.lane % width) 0)
    tree.factors.zipIdx.foldl (fun sum (factor, row) =>
      let lessOne : F128 :=
        match factor.bit with
        | some address => if bit address then factor.coefficient else 0
        | none => factor.coefficient + 1
      sum + mul (mul scale (rows.getD row 0)) lessOne) sum) 0
  let witness := (List.range (2 * layout.activeColumns * grid.rows)).foldl (fun sum index =>
    let fold := index / (layout.activeColumns * grid.rows)
    let column := index / grid.rows % layout.activeColumns
    let row := index % grid.rows
    let address := column * grid.rows + row
    if address < layout.firstBit ∧ bit address then
      let exponent := if fold = 0 then x.rowsConstant.getD row 0 else x.rowsRoot.getD row 0
      sum + mul (mul (mul (branches.getD 0 0) (lanes.getD (fold * grid.columns + column) 0))
        (rows.getD row 0)) (powers.word mul exponent + 1)
    else sum) 0
  weighted + claim.target + t.target + 1 == leaves + witness

/-- The congruences of the small case fit the product tree, and its claim has the weights of the
leaves. -/
def caseHolds : Bool :=
  fits caseLayout caseInputs caseMessages.folds
    && holdsLeaves caseLayout caseInputs caseMessages caseBit

#guard caseHolds

/-- What the fifth stage leaves: what its exchange leaves, and its claim. -/
structure Reduction where
  /-- What the exchange leaves: the context, the two transcripts, and the messages. -/
  exchange : Output
  /-- The claim. -/
  claim : SumClaim

/-- The verifier at the end of its fifth stage, on a proof that the masked Pallas reduction
took. -/
structure Run where
  /-- The verifier through its fourth stage. -/
  through : BitSumcheck.Run
  /-- What the fifth stage left, or the state where it was refused. It is `none` if the bit
  sumcheck was refused, or if the key has no layout. -/
  reduction : Option (Except Refusal Reduction)

end PQZcash.Hinoki.Bitz

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The BitZ reduction for a key, within a bound on the candidates of a prime**
(`verify_inner`, from the sample of the context to `verify_reduction`), from the circuit
transcript after the bit sumcheck, for the claim of the masked Pallas reduction and the terminal
of the bit sumcheck, and with the function `claimOf` for the claim. The exchange runs on the
proof's reduction stream (`Bitz.runExchange`), and is refused if the congruences do not fit the
product tree (`Bitz.fits`). The claim is computed from what the exchange leaves. The result is
`none` if the key has no layout for the reduction. If not, it is what the stage leaves, or the
state where it was refused. -/
def Key.bitzReductionUsing (key : Key)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim) (attempts : ℕ)
    (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal) (proof : Proof)
    (circuit : Transcript) : Blake3Comp (Option (Except Bitz.Refusal Bitz.Reduction)) :=
  match key.bitz? with
  | none => Pure.pure none
  | some layout =>
    let inputs := Bitz.Inputs.of layout.grid pallas terminal proof.bits
    Bitz.runExchange attempts layout (Bitz.fits layout inputs) key.frame
        key.relation.compactWork proof circuit >>= fun result =>
      Pure.pure (some (result.map fun output =>
        { exchange := output, claim := claimOf layout inputs output.messages }))

/-- **The BitZ reduction for a key, within a bound on the candidates of a prime**: with the
verifier's claim, `Bitz.claimOf`. -/
def Key.bitzReductionWithin (key : Key) (attempts : ℕ) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (proof : Proof) (circuit : Transcript) :
    Blake3Comp (Option (Except Bitz.Refusal Bitz.Reduction)) :=
  key.bitzReductionUsing Bitz.claimOf attempts pallas terminal proof circuit

/-- **The BitZ reduction for a key**: within the verifier's bound on the candidates of a prime,
`Bitz.primeAttempts`. -/
def Key.bitzReduction (key : Key) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal)
    (proof : Proof) (circuit : Transcript) :
    Blake3Comp (Option (Except Bitz.Refusal Bitz.Reduction)) :=
  key.bitzReductionWithin Bitz.primeAttempts pallas terminal proof circuit

/-- What `bitzReductionWithin` computes, against fixed oracles, for a key with a layout: the
exchange from the circuit transcript, and the claim from what it leaves. -/
theorem Key.runTables_bitzReductionWithin (O : blake3.Tables) {key : Key} {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) (attempts : ℕ) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (proof : Proof) (circuit : Transcript) :
    (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (((Bitz.runExchange attempts layout
          (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)) key.frame
          key.relation.compactWork proof circuit).runTables O).map fun output =>
        { exchange := output
          claim := Bitz.claimOf layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)
            output.messages }) := by
  unfold Key.bitzReductionWithin Key.bitzReductionUsing
  rw [hlayout]
  dsimp only
  rw [runTables_bind, runTables_pure]

/-- **With more candidates for a prime, the stage accepts whatever it accepted with fewer, and
leaves the same.** The bound, which the Rust does not have, only refuses. -/
theorem Key.bitzReductionWithin_mono {O : blake3.Tables} {key : Key} {few many : ℕ}
    (hle : few ≤ many) {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {reduction : Bitz.Reduction}
    (h : (key.bitzReductionWithin few pallas terminal proof circuit).runTables O
      = some (.ok reduction)) :
    (key.bitzReductionWithin many pallas terminal proof circuit).runTables O
      = some (.ok reduction) := by
  cases hlayout : key.bitz? with
  | none =>
    unfold Key.bitzReductionWithin Key.bitzReductionUsing at h
    rw [hlayout] at h
    exact absurd h (by simp [runTables_pure])
  | some layout =>
    rw [Key.runTables_bitzReductionWithin O hlayout] at h ⊢
    cases hexchange : (Bitz.runExchange few layout
        (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)) key.frame
        key.relation.compactWork proof circuit).runTables O with
    | error refusal =>
      rw [hexchange] at h
      exact absurd h (by simp [Except.map])
    | ok output =>
      rw [hexchange] at h
      rw [Bitz.runExchange_mono hle hexchange]
      exact h

/-- **What an accepted stage read**, for any bound on the candidates of a prime: folds and
quotients in their ranges, and three primes, no two of them the same, each of which passes the
test of primality and is an integer of 64 bits with its top bit set (`Bitz.Read`). And none of
the five congruences that the claim is computed from has more leaves than two lanes of the
product tree hold, whatever the product and the tables of powers. -/
theorem Key.of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction)) :
    Bitz.Read layout (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
        reduction.exchange.messages
      ∧ ∀ (mul : Fields.F128 → Fields.F128 → Fields.F128) (p : Bitz.Powers),
        ∀ leaves ∈
          Bitz.fingerprints mul p layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)
              reduction.exchange.messages
            ++ Bitz.fp64Congruences mul p layout
              (Bitz.Inputs.of layout.grid pallas terminal proof.bits)
              reduction.exchange.messages,
          leaves.size ≤ 2 * layout.grid.rows := by
  rw [Key.runTables_bitzReductionWithin O hlayout] at h
  cases hexchange : (Bitz.runExchange attempts layout
      (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)) key.frame
      key.relation.compactWork proof circuit).runTables O with
  | error refusal =>
    rw [hexchange] at h
    exact absurd h (by simp [Except.map])
  | ok output =>
    rw [hexchange] at h
    simp only [Except.map, Option.some.injEq, Except.ok.injEq] at h
    have hread := Bitz.of_runExchange hexchange
    rw [← h]
    refine ⟨hread, fun mul p leaves hleaves => ?_⟩
    have hsizes := Bitz.size_congruences mul p layout
      (Bitz.Inputs.of layout.grid pallas terminal proof.bits) output.messages hread.primes_length
    have hmem : leaves.size ∈ Bitz.leafCounts layout
        (Bitz.Inputs.of layout.grid pallas terminal proof.bits) output.messages.folds := by
      rw [← hsizes]
      exact List.mem_map.mpr ⟨leaves, Array.mem_toList_iff.mpr hleaves, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hread.fits _ hmem)

/-- **The verifier through the BitZ reduction, on the bytes of a proof**, with the function
`claimOf` for the claim: the verifier through the fp64 bit sumcheck (`Key.bitSumcheckOfBytes`),
and then the reduction on the claims and from the transcript that the stages before leave. The
result is `none` if a stage before the masked Pallas reduction refuses, and the state of the
exchange where that reduction was refused if it was. If not, it is what the stages leave, where
the bit sumcheck or the BitZ reduction may have been refused. -/
def Key.bitzOfBytesUsing (key : Key)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange Bitz.Run)) :=
  key.bitSumcheckOfBytes publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.bits with
      | .ok bits =>
        key.bitzReductionUsing claimOf Bitz.primeAttempts through.pallas.claim bits.terminal
            through.proof bits.transcript
          >>= fun reduction =>
            Pure.pure (some (.ok { through := through, reduction := reduction }))
      | .error _ => Pure.pure (some (.ok { through := through, reduction := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier through the BitZ reduction, on the bytes of a proof**: with the verifier's
claim, `Bitz.claimOf`. -/
def Key.bitzOfBytes (key : Key) (publicInputs : List (List CompElliptic.Fields.Pasta.Fp))
    (bytes : List UInt8) : Blake3Comp (Option (Except Pallas.Exchange Bitz.Run)) :=
  key.bitzOfBytesUsing Bitz.claimOf publicInputs bytes

/-- What `bitzOfBytes` computes, against fixed oracles: the verifier through the bit sumcheck,
and then the reduction on what the stages before left. -/
theorem Key.runTables_bitzOfBytes (O : blake3.Tables) (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    (key.bitzOfBytes publicInputs bytes).runTables O
      = ((key.bitSumcheckOfBytes publicInputs bytes).runTables O).map fun result =>
        result.map fun through =>
          { through := through
            reduction :=
              match through.bits with
              | .ok bits =>
                (key.bitzReduction through.pallas.claim bits.terminal through.proof
                  bits.transcript).runTables O
              | .error _ => none } := by
  unfold Key.bitzOfBytes Key.bitzOfBytesUsing
  rw [runTables_bind]
  cases (key.bitSumcheckOfBytes publicInputs bytes).runTables O with
  | none => rfl
  | some result =>
    cases result with
    | error exchange => rfl
    | ok through =>
      cases hbits : through.bits with
      | error stopped =>
        simp only [hbits, Option.map_some, Except.map]
        rfl
      | ok bits =>
        simp only [hbits, Option.map_some, Except.map]
        show ((key.bitzReduction through.pallas.claim bits.terminal through.proof
          bits.transcript >>= fun reduction =>
            Pure.pure (some (Except.ok
              ({ through := through, reduction := reduction } : Bitz.Run)))) :
              Blake3Comp (Option (Except Pallas.Exchange Bitz.Run))).runTables O = _
        rw [runTables_bind, runTables_pure]

end PQZcash.Hinoki

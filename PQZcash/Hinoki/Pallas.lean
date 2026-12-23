import PQZcash.Hinoki.Key

/-!
# The masked Pallas reduction

The third stage of Hinoki's verifier. It batches the equations of the compiled circuit, follows
the masked sumcheck over their products, and leaves one claim: a weighted sum of the values of
the witness slots is an affine form in the Pallas pads, which the prover committed with the
witness. The stages after it open that claim.

The specification is `writeups/PIOP.md` of halo2, "Pallas gates, lookups, and the bit sumcheck".
Of this stage it gives what the transcript takes, under "Transcript and encoding":

* "After the nonce in the proof header, the verifier samples the weights that batch the Pallas
  equations. The masked gate reduction then absorbs the tag `masked Pallas circuit reduction
  v2`."
* "A Pallas message is a canonical 32-byte encoding. The verifier rejects any other encoding and
  absorbs each message as it reads it."
* "A Pallas challenge reduces 64 sampled bytes modulo the field order."
* "A work check precedes the challenge of each gate sumcheck round, the projection challenge,
  and the final challenge that batches the mask checks. The sacrifice challenges and the
  challenges of the batched product check have none."
* "The verifier rejects a sacrifice challenge `τ = 0`."

What is computed with the messages and the challenges it does not give, so that follows the Rust
alone, under `halo2_proofs/src/plonk/hinoki/proof/`:

| Here | The Rust |
| --- | --- |
| `Pallas.Batch`, `Relation.batch` | `Batch`, `HinokiKey::batch` in `mod.rs` |
| `Pallas.Affine`, `Pallas.Exchange`, its steps | `reductions/masked_pallas.rs` |
| `Pallas.gateRounds`, `Pallas.project` | `reductions/pallas_gate_sumcheck/mod.rs` |
| `Pallas.projectSelection` | `reductions/pallas_gate_sumcheck/lookup_selection.rs` |
| `Pallas.reduce`, `Key.pallasReduction` | `reduce`, `verify` in `reductions/masked_pallas.rs` |

## What it leaves

`Pallas.Output` is the claim, the batch with the weights of the slots, and the transcript. The
claim is `Pallas.Claim`: a constant and a weight for each pad. A refusal is the state of the
exchange where it stopped, so that a refused run can be compared too.

## What is proved

The masking, in three steps. `Affine.eval` is the value of a form at the pads, and the forms'
operations are those of their values. A product that the prover sends through a triple is the
product, if the two forms that say what was sent are zero and the triple is right
(`eval_productForm`). The forms of a sacrifice are zero only if the error of a triple is the
challenge times the error of the sacrificed one (`triple_error_of_sacrifice`). And forms that
are zero do not change the claim that they are batched into (`eval_batchFrom`).

That the claim holds only if the equations do is not proved: the sumcheck, the batching of the
forms by a challenge, and the chance of a challenge that hides an error are not stated.

## What is checked

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the stage for the Recovery key on every recorded
run that got to it, with BLAKE3 for the oracles, and compares it with the run
(`Capture.pallasAgreesWith` in `PQZcash/Hinoki/Capture/Key.lean`): the claim, with each of its
143 weights, every byte that the transcript hashed, and, for the two runs that the Rust refused
in this stage, where it stopped. One of the two has a proof of work that fails, and the other a
message that is not canonical. `§ Small cases` has the kernel check the two tables and the
refusals of a message, and `§ A small run` runs the stage on a small key when this file is built.
That run is accepted, which says nothing of whether its claim is the right one: the recorded
runs do, and they are for a key that is not committed.

No run records the weights of the slots, and they do not reach the transcript or the claim of
this stage. The bit sumcheck reads them, and a run records the claim that its bit sumcheck ended
with. `Capture.slotWeightsAgree` compares the weights with that claim, through the one part of
the bit sumcheck that reads them (`PQZcash/Hinoki/BitWeights.lean`).

The stage indexes the slots and the equations of the compiled circuit as halo2's verifier does,
without asking whether they are there, and an index that names nothing is passed over. A
compiled circuit that `Relation.parse` returns has none (`Relation.inRange`).
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Pallas

/-- The Pallas base field, which this stage computes in. -/
local notation "Fp" => PallasBaseField

/-- The weights of the points of a Boolean cube at a point (`eq_table`): entry `k` is the product,
over the coordinates `i`, of `point[i]` if bit `i` of `k` is set and of `1 - point[i]` if not. -/
def eqTable (point : List Fp) : Array Fp :=
  point.foldl (fun table coordinate =>
    let high := table.map (· * coordinate)
    Array.zipWith (· - ·) table high ++ high) #[1]

/-- A Pallas challenge: 64 sampled bytes, reduced modulo the field order. -/
def challengeOf (bytes : Vector UInt8 64) : Fp := ((ofListLE bytes.toList : ℕ) : Fp)

/-! ## The batch of the equations -/

/-- The equations of a compiled circuit, batched (`Batch`): the weight of each equation, the
first coordinate of the point that the weights are at, the weight that the batch gives each slot,
and its constant. -/
structure Batch where
  /-- The weight of each equation: the table of a sampled point. -/
  equations : Array Fp
  /-- The first coordinate of that point, which mixes the two coordinates of a selected point. -/
  coordinateMix : Fp
  /-- The weight of each slot. -/
  words : Array Fp
  /-- The constant. -/
  constant : Fp

end Pallas

open Pallas in
/-- The public input that a cell of the Halo 2 circuit holds (`public_cell`): the cells of the
instance columns follow the advice cells, column after column, and a cell past the end of its
column holds zero. -/
def Relation.publicCell (r : Relation) (publicInputs : List (List PallasBaseField)) (cell : ℕ) :
    PallasBaseField :=
  let index := cell - r.adviceLength
  ((publicInputs[index / r.rows]?).bind (·[index % r.rows]?)).getD 0

open Pallas in
/-- **Batch the equations** (`HinokiKey::batch`). The transcript gives a point, with a coordinate
for each bit of an equation's index, and an equation's weight is the point's weight at its index.
A slot gets the weighted sum of its coefficients in the linear forms. The product of a bit
product is subtracted at its output slot, and a public cell is subtracted from the constant. -/
def Relation.batch (r : Relation) (publicInputs : List (List PallasBaseField)) (t : Transcript) :
    Blake3Comp (Batch × Transcript) := do
  let mut t := t
  let mut point := #[]
  for _ in [0:arity r.equations.size] do
    let (bytes, next) ← t.sample 64
    t := next
    point := point.push (challengeOf bytes)
  let equations := eqTable point.toList
  let mut words := Array.replicate r.slots.size (0 : PallasBaseField)
  let mut constant : PallasBaseField := 0
  for (equation, weight) in r.equations.zip equations do
    constant := constant + weight * equation.constant
    for term in equation.linear do
      words := words.modify term.slot (· + weight * term.coefficient)
  for product in r.bitProducts do
    words := words.modify product.output (· - equations[product.equation]!)
  for cell in r.publicCells do
    constant := constant - equations[cell.equation]! * r.publicCell publicInputs cell.cell
  let batch : Batch := {
    equations := equations
    coordinateMix := (point[0]?).getD 0
    words := words
    constant := constant }
  return (batch, t)

namespace Pallas

/-! ## Affine forms in the pads -/

/-- An affine form in the Pallas pads (`Affine`): `announced + Σ weight * pad`, with a pad by its
index among the pads. The verifier does not have the pads. It carries the forms, and the opening
checks them against the committed pads. -/
structure Affine where
  /-- The constant, which the prover announced or the verifier computed. -/
  announced : Fp
  /-- The pads of the form, each with its weight. A pad can be there more than once. -/
  terms : Array (ℕ × Fp)

namespace Affine

/-- A form with no pad. -/
def «public» (value : Fp) : Affine := { announced := value, terms := #[] }

/-- What a masked message stands for: the announced value less the pad that masks it. -/
def masked (announced : Fp) (index : ℕ) : Affine where
  announced := announced
  terms := #[(index, -1)]

/-- The form times a weight. -/
def scale (a : Affine) (weight : Fp) : Affine where
  announced := a.announced * weight
  terms := a.terms.map fun (index, coefficient) => (index, coefficient * weight)

/-- The form plus a weight times another. -/
def addScaled (a b : Affine) (weight : Fp) : Affine where
  announced := a.announced + b.announced * weight
  terms := a.terms ++ b.terms.map fun (index, coefficient) => (index, coefficient * weight)

/-- The value of a form at the pads. -/
def eval (a : Affine) (pads : ℕ → Fp) : Fp :=
  a.announced + (a.terms.toList.map fun term => term.2 * pads term.1).sum

/-- A form with no pad has its constant for value. -/
theorem eval_public (value : Fp) (pads : ℕ → Fp) : (Affine.public value).eval pads = value := by
  simp [eval, Affine.public]

/-- A masked message stands for the announced value less its pad. -/
theorem eval_masked (announced : Fp) (index : ℕ) (pads : ℕ → Fp) :
    (masked announced index).eval pads = announced - pads index := by
  simp [eval, masked]
  ring

/-- The weighted pads of a list of terms, each coefficient times `weight`, sum to `weight` times
the sum without it. -/
private theorem sum_scaled (terms : List (ℕ × Fp)) (weight : Fp) (pads : ℕ → Fp) :
    ((terms.map fun (index, coefficient) => (index, coefficient * weight)).map
      fun term => term.2 * pads term.1).sum
      = (terms.map fun term => term.2 * pads term.1).sum * weight := by
  induction terms with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The value of a form times a weight is its value times the weight. -/
theorem eval_scale (a : Affine) (weight : Fp) (pads : ℕ → Fp) :
    (a.scale weight).eval pads = a.eval pads * weight := by
  simp only [eval, scale, Array.toList_map, sum_scaled]
  ring

/-- The value of a form plus a weight times another is the sum of the values, the second times
the weight. -/
theorem eval_addScaled (a b : Affine) (weight : Fp) (pads : ℕ → Fp) :
    (a.addScaled b weight).eval pads = a.eval pads + b.eval pads * weight := by
  simp only [eval, addScaled, Array.toList_append, Array.toList_map, List.map_append,
    List.sum_append, sum_scaled]
  ring

end Affine

/-- The claim that the reduction leaves (`Claim`): the weighted sum of the slots' values is
`announced + Σ weights[i] * pad[i]`. -/
structure Claim where
  /-- The constant. -/
  announced : Fp
  /-- The weight of each pad. -/
  weights : Array Fp

/-! ## The exchange -/

end Pallas

/-- The first pad of the triple of product `index` (`product_start`): the pads of the messages
come first, and a product has 3 pads if the products are checked in a batch, and 6 if not. -/
def PallasLayout.productStart (l : PallasLayout) (index : ℕ) : ℕ :=
  l.messages + (if l.batched then 3 else 6) * index

namespace Pallas

/-- The verifier's side of the masked exchange (`Exchange`): the transcript, what is left of the
Pallas stream, how many messages of the gate sumcheck and how many products have been read, and
the forms that have to be zero. -/
structure Exchange where
  /-- The circuit transcript. -/
  transcript : Transcript
  /-- What is left of the Pallas stream. -/
  bytes : List UInt8
  /-- The numbers of the reduction, from the key. -/
  layout : PallasLayout
  /-- The number of messages of the gate sumcheck that have been read. -/
  messages : ℕ
  /-- The number of products that have been read. -/
  products : ℕ
  /-- The forms that the prover claims are zero, which `finish` batches. -/
  checks : Array Affine

/-- A step of the exchange. It goes on with a new state, or it refuses, and a refusal is the state
where it stopped. -/
abbrev Step := StateT Exchange (ExceptT Exchange Blake3Comp)

/-- Refuse, at the state as it is. -/
def refuse {α : Type} : Step α := do throw (← get)

/-- Read a Pallas message: 32 bytes that are the canonical encoding of a field element, which the
transcript absorbs (`read`). -/
def read : Step Fp := do
  let e ← get
  match readBytes 32 e.bytes with
  | some (message, rest) =>
    match (ByteCodec.ofBytesList? message : Option Fp) with
    | some value =>
      set { e with bytes := rest, transcript := e.transcript.absorb message }
      return value
    | none => refuse
  | none => refuse

/-- Read the masked message that the pad `index` masks (`mask_at`). -/
def maskAt (index : ℕ) : Step Affine := do
  return Affine.masked (← read) index

/-- Read the next masked message of the gate sumcheck (`private`). It is refused if the sumcheck
has had all its messages. -/
def message : Step Affine := do
  let e ← get
  if e.messages = e.layout.messages then refuse
  set { e with messages := e.messages + 1 }
  maskAt e.messages

/-- Sample a Pallas challenge (`challenge`). -/
def challenge : Step Fp := do
  let e ← get
  let (bytes, transcript) ← e.transcript.sample 64
  set { e with transcript := transcript }
  return challengeOf bytes

/-- Check a proof of work on the next 8 bytes of the stream, and then sample a challenge
(`grind`). A refused proof of work leaves the transcript with the seed that it sampled. -/
def grind : Step Fp := do
  let e ← get
  match readBytes 8 e.bytes with
  | some (nonce, rest) =>
    match ← e.transcript.checkCircuitWork (UInt64.ofNat (ofListLE nonce)) with
    | some transcript =>
      set { e with bytes := rest, transcript := transcript }
      challenge
    | none =>
      let (_, transcript) ← e.transcript.sample 32
      throw { e with bytes := rest, transcript := transcript }
  | none => refuse

/-- Add a form that has to be zero (`constrain`). -/
def constrain (value : Affine) : Step Unit :=
  modify fun e => { e with checks := e.checks.push value }

/-- The form that has to be zero for a masked operand to be what the prover says: the operand's
form, masked by the pad `index`, is the announced value `sent`. -/
def operandCheck (sent : Fp) (index : ℕ) (operand : Affine) : Affine :=
  (Affine.masked sent index).addScaled operand (-1)

/-- The product of two operands that were sent masked as `x` and `y`, as a form in the pads of
the triple at `start`. -/
def productForm (x y : Fp) (start : ℕ) : Affine where
  announced := x * y
  terms := #[(start, -y), (start + 1, -x), (start + 2, 1)]

/-- **A triple gives the product.** If the two operands were sent masked by the first two pads
of a triple, and the third pad is the product of those two, then `productForm` has the value of
the product of the operands. -/
theorem eval_productForm {left right : Affine} {x y : Fp} {start : ℕ} {pads : ℕ → Fp}
    (hx : (operandCheck x start left).eval pads = 0)
    (hy : (operandCheck y (start + 1) right).eval pads = 0)
    (htriple : pads (start + 2) = pads start * pads (start + 1)) :
    (productForm x y start).eval pads = left.eval pads * right.eval pads := by
  rw [operandCheck, Affine.eval_addScaled, Affine.eval_masked] at hx hy
  have hleft : left.eval pads = x - pads start := by linear_combination -hx
  have hright : right.eval pads = y - pads (start + 1) := by linear_combination -hy
  rw [hleft, hright]
  simp only [productForm, Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    htriple]
  ring

/-- The product of two forms, from a multiplication triple at the pads `start`, `start + 1` and
`start + 2` (`masked_product`). The prover sends each form masked by a pad of the triple, and the
two forms that say so are added to those that have to be zero. The product is then a form in the
triple's pads (`eval_productForm`). -/
def maskedProduct (left right : Affine) (start : ℕ) : Step Affine := do
  let x ← read
  let y ← read
  constrain (operandCheck x start left)
  constrain (operandCheck y (start + 1) right)
  return productForm x y start

/-- The three forms that a sacrifice asks to be zero, for the challenge `tau` and the two values
`d` and `e` that the prover sent: `d` and `e` are the differences of the first and of the second
pads of the two triples, the first with the sacrificed one times `tau`, and the third pads
differ by what that makes of the products. -/
def sacrificeChecks (tau d e : Fp) (start : ℕ) : List Affine :=
  [{ announced := d, terms := #[(start, -1), (start + 3, tau)] },
    { announced := e, terms := #[(start + 1, -1), (start + 4, 1)] },
    { announced := d * e
      terms := #[(start + 2, -1), (start + 5, tau), (start + 3, tau * e), (start + 4, d)] }]

/-- **What a sacrifice shows.** If its three forms are zero at the pads, the error of the triple
at `start` is `tau` times the error of the sacrificed one. So if the sacrificed triple is right,
the triple is. And a triple that is wrong passes for one value of `tau` only, which is sampled
after the pads are committed. -/
theorem triple_error_of_sacrifice {tau d e : Fp} {start : ℕ} {pads : ℕ → Fp}
    (h : ∀ check ∈ sacrificeChecks tau d e start, check.eval pads = 0) :
    pads (start + 2) - pads start * pads (start + 1)
      = tau * (pads (start + 5) - pads (start + 3) * pads (start + 4)) := by
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2 h3
  linear_combination pads (start + 1) * h1 + (d + tau * pads (start + 3)) * h2 - h3

/-- Check the triple at `start` against a second one after it, which is sacrificed
(`sacrifice`). The challenge that ties the two has no proof of work, and zero is refused. -/
def sacrifice (start : ℕ) : Step Unit := do
  let tau ← challenge
  if tau = 0 then refuse
  let d ← read
  let e ← read
  for check in sacrificeChecks tau d e start do
    constrain check

/-- The product of two forms, with the next triple (`mul`). A product that is not checked in the
batch has its own sacrifice. It is refused if every product has been read. -/
def mul (left right : Affine) : Step Affine := do
  let e ← get
  if e.products = e.layout.products then refuse
  let start := e.layout.productStart e.products
  set { e with products := e.products + 1 }
  let product ← maskedProduct left right start
  if !e.layout.batched then sacrifice start
  return product

/-- Check all the triples in one batch (`check_batched_products`): a sumcheck, over the products,
of the claim that a random combination of the third pads is that of the products of the first
two. Its challenges have no proof of work. It ends with one product of two forms in the pads,
which has a triple and a sacrifice of its own. -/
def checkBatchedProducts : Step Unit := do
  let layout := (← get).layout
  let rounds := arity layout.products
  let mut mix := #[]
  for _ in [0:rounds] do
    mix := mix.push (← challenge)
  let weights := eqTable mix.toList
  let starts := (Array.range layout.products).map layout.productStart
  let mut claim : Affine := {
    announced := 0
    terms := (starts.zip weights).map (fun (start, weight) => (start + 2, weight)) }
  let batchStart := layout.productStart layout.products
  let mut point := #[]
  for round in [0:rounds] do
    let constant ← maskAt (batchStart + 2 * round)
    let quadratic ← maskAt (batchStart + 2 * round + 1)
    let coordinate ← challenge
    claim := ((claim.scale coordinate).addScaled constant (1 - 2 * coordinate)).addScaled
      quadratic (coordinate * (coordinate - 1))
    point := point.push coordinate
  let terminalWeights := eqTable point.toList
  let left : Affine := { announced := 0, terms := starts.zip terminalWeights }
  let right : Affine := {
    announced := 0
    terms := ((starts.zip terminalWeights).zip weights).map
      (fun ((start, weight), mixed) => (start + 1, weight * mixed)) }
  let start := batchStart + 2 * rounds
  let product ← maskedProduct left right start
  sacrifice start
  constrain (product.addScaled claim (-1))

/-- A form with the forms `checks` added to it, each with the next power of `eta`, from `power`
on. -/
def batchFrom (value : Affine) (power eta : Fp) : List Affine → Affine
  | [] => value
  | check :: checks => batchFrom (value.addScaled check power) (power * eta) eta checks

/-- **Forms that are zero leave the value as it is.** If every form of `checks` is zero at the
pads, the batch has the value of the form that they were added to. -/
theorem eval_batchFrom {checks : List Affine} {pads : ℕ → Fp}
    (h : ∀ check ∈ checks, check.eval pads = 0) (value : Affine) (power eta : Fp) :
    (batchFrom value power eta checks).eval pads = value.eval pads := by
  induction checks generalizing value power with
  | nil => rfl
  | cons check checks ih =>
    rw [batchFrom, ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), Affine.eval_addScaled,
      h check (List.mem_cons_self ..), zero_mul, add_zero]

/-- End the exchange (`finish`): every message and every product has been read, the triples are
checked, and the forms that have to be zero are added to the claim with the powers of a last
challenge, which has a proof of work (`batchFrom`). The claim is then one weight for each pad. -/
def finish (value : Affine) : Step Claim := do
  let e ← get
  if e.messages ≠ e.layout.messages ∨ e.products ≠ e.layout.products then refuse
  if e.layout.batched then checkBatchedProducts
  let eta ← grind
  let value := batchFrom value eta eta (← get).checks.toList
  let weights := value.terms.foldl (fun weights (index, coefficient) =>
    weights.modify index (· + coefficient)) (Array.replicate e.layout.words (0 : Fp))
  return { announced := value.announced, weights := weights }

/-! ## The gate sumcheck -/

end Pallas

/-- The number of forms of each product that the gate sumcheck ends with (`degrees`): the groups'
degrees, and 3 for each point selection. -/
def Relation.gateDegrees (r : Relation) : List ℕ :=
  r.gateGroups.map (·.degree) ++ List.replicate r.selections.size 3

namespace Pallas

/-- **The rounds of the gate sumcheck** (`reduce_masked`), from the claim `claim` about the sum
of the gate products. A round reads the masked coefficients of its polynomial but the linear one,
which the claim gives, and a challenge behind a proof of work, and the claim becomes the
polynomial's value at the challenge. Then the prover sends the values of the forms at the point,
masked, the products of each group's forms are taken with triples, and their sum has to be the
claim. The result is the point and the forms' values. -/
def gateRounds (r : Relation) (claim : Affine) : Step (List Fp × Array Affine) := do
  let mut claim := claim
  let mut point := #[]
  for _ in [0:r.gateRounds] do
    let mut masked := #[]
    for _ in [0:r.gateDegree] do
      masked := masked.push (← message)
    let coordinate ← grind
    claim := (claim.scale coordinate).addScaled (masked[0]?.getD (Affine.public 0))
      (1 - 2 * coordinate)
    let mut power := coordinate * coordinate
    for coefficient in masked.toList.drop 1 do
      claim := claim.addScaled coefficient (power - coordinate)
      power := power * coordinate
    point := point.push coordinate
  let mut factors := #[]
  let mut terminal := Affine.public 0
  for degree in r.gateDegrees do
    let mut product ← message
    factors := factors.push product
    for _ in [1:degree] do
      let factor ← message
      product ← mul product factor
      factors := factors.push factor
    terminal := terminal.addScaled product 1
  constrain (terminal.addScaled claim (-1))
  return (point.toList, factors)

/-- Turn values at the points of a cube of `bits` coordinates into the coefficients of the
monomials (`monomial_coefficients`): for each coordinate, a point with the coordinate set loses
the value at the point without it. -/
def monomialCoefficients (values : Array Fp) (bits : ℕ) : Array Fp :=
  (List.range bits).foldl (fun values bit =>
    (Array.range values.size).map fun mask =>
      if mask / 2 ^ bit % 2 = 1 then values[mask]! - values[mask - 2 ^ bit]! else values[mask]!)
    values

/-- Add to the slots' weights what a point selection gives them (`project` in
`lookup_selection.rs`), for the weights `a`, `b` and `c` of its three factors. The point's first
6 coordinates are over the subsets of the low and of the middle index bits, and the others over
the queries. A query's slots of the low subsets get the monomial coefficients of the low
coordinates' table, its slots of the middle subsets those of the middle one, and its slots of
the high subsets get the selection's coefficients, with the two coordinates of a point mixed,
contracted with the table of the 6 coordinates. -/
def projectSelection (selection : Relation.Selection) (point : List Fp) (a b c : Fp)
    (batch : Batch) : Batch := Id.run do
  let indices := point.take 6
  let low := monomialCoefficients (eqTable (indices.take 3)) 3
  let middle := monomialCoefficients (eqTable (indices.drop 3)) 3
  let selectionWeights := eqTable indices
  let coefficients := selection.coefficients.toArray
  let mut contracted := Array.replicate 16 (0 : Fp)
  for pair in [0:64] do
    let weight := selectionWeights[pair]!
    for i in [0:16] do
      let x := coefficients[32 * pair + i]!
      let y := coefficients[32 * pair + 16 + i]!
      contracted := contracted.modify i (· + weight * (x + batch.coordinateMix * (y - x)))
  contracted := monomialCoefficients contracted 4
  let mut words := batch.words
  for (row, asked) in selection.rows.zip (eqTable (point.drop 6)).toList do
    for (slot, weight) in row.low.zip low.toList do
      if let some slot := slot then words := words.modify slot (· + a * asked * weight)
    for (slot, weight) in row.middle.zip middle.toList do
      if let some slot := slot then words := words.modify slot (· + b * asked * weight)
    let high := c * asked
      * (batch.equations[row.equation]! + batch.equations[row.equation + 1]!)
    for (slot, coefficient) in row.high.zip contracted.toList do
      if let some slot := slot then words := words.modify slot (· + high * coefficient)
  return { batch with words := words }

/-- **Project the forms' values onto the slots** (`project_factors`). Each value that the gate
sumcheck ended with gets a power of `eta`, and is added to the claim with it. A form is linear in
the slots, so its value at the point is a weighted sum of slots, and those weights are added to
the batch's. The weight of a product's form is the product's weight at the point, and its last
form also has the weight of its equation and its coefficient. -/
def project (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch) (factors : Array Affine)
    (claim : Affine) : Batch × Affine := Id.run do
  let eq := eqTable point
  let mut words := batch.words
  let mut claim := claim
  let mut next := 0
  let mut power : Fp := 1
  let mut first := 0
  for group in r.gateGroups do
    let mut weights := #[]
    for _ in [0:group.degree] do
      power := power * eta
      weights := weights.push power
      claim := claim.addScaled (factors[next]?.getD (Affine.public 0)) power
      next := next + 1
    for index in [0:group.terms] do
      if let some product := r.products[first + index]? then
        let w := eq[index]!
        let last := w * batch.equations[product.equation]! * product.coefficient
        let mut i := 0
        for form in product.forms do
          let coefficient := weights[i]! * (if i + 1 = group.degree then last else w)
          for term in form do
            words := words.modify term.slot (· + coefficient * term.coefficient)
          i := i + 1
    if group.bitGroups ≠ 0 then
      let runs := r.bitProducts.toList.splitBy (·.right == ·.right)
      let mut index := group.terms
      for run in runs do
        let w := eq[index]!
        if let some head := run.head? then
          words := words.modify head.right (· + weights[0]! * w)
        for product in run do
          words := words.modify product.left
            (· + weights[1]! * w * batch.equations[product.equation]!)
        index := index + 1
    first := first + group.terms
  let mut batch := { batch with words := words }
  for selection in r.selections do
    let mut weights := #[]
    for _ in [0:3] do
      power := power * eta
      weights := weights.push power
      claim := claim.addScaled (factors[next]?.getD (Affine.public 0)) power
      next := next + 1
    batch := projectSelection selection point weights[0]! weights[1]! weights[2]! batch
  return (batch, claim)

/-! ## The reduction -/

/-- What the stage leaves: the claim, the batch with the weights of the slots, and the
transcript. -/
structure Output where
  /-- The claim about the pads. -/
  claim : Claim
  /-- The batch, with the weights of the slots that the claim is about. -/
  batch : Batch
  /-- The circuit transcript after the stage. -/
  transcript : Transcript

/-- **The masked reduction** (`reduce`). The prover first sends the weighted sum of the slots'
values, masked. What the batch leaves for the gate products to sum to is then a form, and the
gate sumcheck reduces it to the values of the products' forms at a point. Those are projected
onto the slots with a challenge behind a proof of work, and the exchange ends. -/
def reduce (r : Relation) (batch : Batch) : Step (Claim × Batch) := do
  let linear ← message
  let initial := (Affine.public (-batch.constant)).addScaled linear (-1)
  let (point, factors) ← gateRounds r initial
  let eta ← grind
  let (batch, claim) := project r point eta batch factors linear
  return (← finish claim, batch)

end Pallas

open Pallas in
/-- **The masked Pallas reduction for a key**, from the circuit transcript after the first proof
of work (`verify_inner`, from `batch` to `masked_pallas::verify`). The equations are batched with
weights from the transcript, which then absorbs the tag of the reduction, and the exchange is
run on the proof's Pallas stream, which it has to use up. The result is what the stage leaves, or
the state of the exchange where it was refused. -/
def Key.pallasReduction (key : Key) (publicInputs : List (List PallasBaseField)) (proof : Proof)
    (t : Transcript) : Blake3Comp (Except Exchange Output) := do
  let (batch, t) ← key.relation.batch publicInputs t
  let exchange : Exchange := {
    transcript := t.absorb "masked Pallas circuit reduction v2".toUTF8.toList
    bytes := proof.pallas
    layout := key.relation.pallasLayout
    messages := 0
    products := 0
    checks := #[] }
  match ← ((reduce key.relation batch).run exchange).run with
  | .ok ((claim, batch), exchange) =>
    return if exchange.bytes.isEmpty then
      .ok { claim := claim, batch := batch, transcript := exchange.transcript }
    else .error exchange
  | .error exchange => return .error exchange

/-- **The verifier through the masked Pallas reduction, on the bytes of a proof**: the proof is
decoded for the key, the public inputs are checked, the circuit transcript is started, and the
reduction runs (`Key.startOfBytes`, then `Key.pallasReduction`). The result is the decoded proof
with what the reduction leaves, or `none` if a stage refuses. -/
def Key.pallasOfBytes (key : Key) (publicInputs : List (List PallasBaseField))
    (bytes : List UInt8) : Blake3Comp (Option (Proof × Pallas.Output)) := do
  match ← key.startOfBytes publicInputs bytes with
  | some (proof, t) =>
    match ← key.pallasReduction publicInputs proof t with
    | .ok output => return some (proof, output)
    | .error _ => return none
  | none => return none

namespace Pallas

/-! ## Small cases

The two tables of this stage on small points, and two refusals of the exchange that need no
hash. The kernel checks them. -/

/-- The table of a point of two coordinates: the first coordinate is the low bit of an index. -/
example :
    eqTable [2, 3] = #[(1 - 2) * (1 - 3), 2 * (1 - 3), (1 - 2) * 3, 2 * 3] := by
  decide +kernel

/-- The table of no coordinate is one weight of 1, and the weights of a table add up to 1. -/
example : eqTable [] = #[1] ∧ (eqTable [5, 7, 11]).foldl (· + ·) 0 = 1 := by decide +kernel

/-- The monomial coefficients of the values 5, 7, 11 and 20 at the points of a square: 5, then 2
and 6 for the two coordinates, then 7 for their product. -/
example : monomialCoefficients #[5, 7, 11, 20] 2 = #[5, 2, 6, 7] := by decide +kernel

/-- An exchange that has read nothing, on a stream. -/
def testExchange (bytes : List UInt8) : Exchange where
  transcript := Transcript.new .circuitProof
  bytes := bytes
  layout := { messages := 1, products := 0, gateRounds := 0 }
  messages := 0
  products := 0
  checks := #[]

/-- Whether a step is refused on a stream, with BLAKE3 for the oracles. -/
def testRefuses {α : Type} (step : Step α) (bytes : List UInt8) : Bool :=
  match ((step.run (testExchange bytes)).run).runTables blake3Tables with
  | .ok _ => false
  | .error _ => true

/-- A message is read from 32 bytes, and it is refused on 31. -/
example :
    testRefuses message (List.replicate 32 0) = false
      ∧ testRefuses message (List.replicate 31 0) = true := by
  decide +kernel

/-- A message that is not below the modulus is refused: 32 bytes of ones spell `2 ^ 256 - 1`. -/
example : testRefuses message (List.replicate 32 255) = true := by decide +kernel

/-- A second message of the gate sumcheck is refused when the layout has one. -/
example :
    testRefuses (do let _ ← message; message) (List.replicate 64 0) = true := by
  decide +kernel

/-! ## A small run

The stage on a small key: three slots, two equations, two products of two forms each, and a
public cell. Its gate sumcheck has one round, and its one product is checked alone, with a
sacrifice. The verifier does not check what the messages say, only how they are encoded, so the
messages of the stream are the numbers 1 to 9. The three nonces were searched for: each is the
least one that its proof of work takes. `#guard` evaluates the run when this file is built. It is
a test and proves nothing. -/

/-- A key with a small compiled circuit. -/
def testKey : Key where
  domain := []
  circuitDigest := Vector.replicate 32 0
  logRows := 16
  logBits := 22
  frame := Vector.replicate 6 0
  relation := {
    bits := 12
    rows := 4
    adviceLength := 0
    slots := #[{ bit := 0, width := 4 }, { bit := 4, width := 4 }, { bit := 8, width := 4 }]
    equations := #[{ constant := 7, linear := [{ slot := 0, coefficient := 2 }] },
      { constant := 0, linear := [{ slot := 2, coefficient := -1 }] }]
    factored := false
    products := #[
      { equation := 0
        forms := [[{ slot := 0, coefficient := 1 }], [{ slot := 1, coefficient := 3 }]]
        coefficient := 5 },
      { equation := 1
        forms := [[{ slot := 1, coefficient := 1 }], [{ slot := 2, coefficient := 1 }]]
        coefficient := 1 }]
    publicCells := #[{ equation := 0, cell := 0 }]
    instanceColumns := 1
    instanceRule := .none
    binary := none
    bitProducts := #[]
    selections := #[] }

/-- The Pallas stream of a run on the small key, with three nonces: the masked sum, the two
coefficients of the round and its nonce, the two values of the forms, the two masked operands of
their product and the two messages of its sacrifice, and the nonces of the projection and of the
last challenge. -/
def testStream (first second third : ℕ) : List UInt8 :=
  let message (n : ℕ) : List UInt8 := toListLE 32 n
  message 1 ++ message 2 ++ message 3 ++ toListLE 8 first ++ message 4 ++ message 5 ++ message 6
    ++ message 7 ++ message 8 ++ message 9 ++ toListLE 8 second ++ toListLE 8 third

/-- The stage on the small key and a stream, from a new circuit transcript, with BLAKE3 for the
oracles. -/
def testRun (stream : List UInt8) : Except Exchange Output :=
  (testKey.pallasReduction [[7]] { testProof with pallas := stream }
    (Transcript.new .circuitProof)).runTables blake3Tables

-- The layout of the small key: 5 messages of the gate sumcheck, and one product.
#guard testKey.relation.pallasLayout = { messages := 5, products := 1, gateRounds := 1 }

-- The run is accepted: it leaves a weight for each of the 11 pads and for each of the 3 slots.
#guard (testRun (testStream 240 517 515)).toOption.any fun output =>
  output.claim.weights.size = 11 ∧ output.batch.words.size = 3

-- With another nonce at any of its three proofs of work, it is refused.
#guard (testRun (testStream 241 517 515)).toOption.isNone
#guard (testRun (testStream 240 518 515)).toOption.isNone
#guard (testRun (testStream 240 517 516)).toOption.isNone

-- With a byte after the stream, it is refused: the stream is not used up.
#guard (testRun (testStream 240 517 515 ++ [0])).toOption.isNone

-- Without its last byte, it is refused: the last nonce is short.
#guard (testRun (testStream 240 517 515).dropLast).toOption.isNone

end Pallas

end PQZcash.Hinoki

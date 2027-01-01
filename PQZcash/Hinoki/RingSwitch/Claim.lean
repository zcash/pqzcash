module

public import PQZcash.Hinoki.Bitz.Claim
public import PQZcash.Hinoki.RingSwitch
public import PQZcash.Hinoki.RingSwitch.Circuit
meta import PQZcash.Hinoki.RingSwitch
meta import PQZcash.Hinoki.RingSwitch.Circuit

@[expose] public section

/-!
# The binary circuit and the ring switch: the claim that they leave

`PQZcash/Hinoki/RingSwitch.lean` has what goes through the transcript of the sixth stage of
Hinoki's verifier. This file has what the verifier computes with it, and the stage itself, which
puts the two in their order.

The stage takes the claim of the BitZ reduction: a weighted sum of the bits of the committed
message is a value. It leaves the packed claim, which BEEP opens: an inner product of weights
with the words of the committed message is a value. In between:

1. The sumcheck over the products of the binary circuit leaves a second claim about the bits,
   whose weights are those that the gates of the circuit give them (`binaryClaim`).
2. A challenge batches the two claims into one (`batch`).
3. The opening's sumcheck, a round for each bit of an address in the witness grid, turns that
   claim into one about the value of the bits' multilinear extension at a point, with the value
   of the claim's weights at that point for a weight (`claimAfter`, `Claim.value`).
4. The trace packing turns that into the inner product with the words (`pack`).

## The Rust

The specification, `writeups/PIOP.md` of halo2, describes the four under "Binary hash checks"
and "Masked ring switch and trace packing", and gives no formula for any of them. So every
formula here follows the Rust alone, under `halo2_proofs/src/plonk/hinoki/`:

| Here | The Rust |
| --- | --- |
| `binarySumcheck` | `masked_circuit` in `proof/reductions/binary_sumcheck.rs` |
| `projectionOf`, `binaryClaim` | `project`, and `masked_binary_claim` in `pcs/mod.rs` |
| `Circuit.boundConstant`, `Circuit.boundSums` | `BindingWeights::apply` |
| `Weights.value` | `BinaryWeights::evaluate` |
| `batch` | `batch` in `pcs/mod.rs` |
| `claimAfter`, `Claim.value` | `message_round`, `verify_bit_sumcheck` in `pcs/ring_switch/mod.rs` |
| `sumcheckMaskWeights` | `sumcheck_mask_weights` in `pcs/ring_switch/mod.rs` |
| `pack` | `reduce_masked`, and `reduce` in `pcs/ring_switch/trace_packing.rs` |
| `reduce`, `switch`, `run` | `verify_opening` in `pcs/mod.rs`, to `PackedClaim` |

## The product, and the circuit

As in the BitZ reduction, the computations take the product of the field as a function, `mul`.
The verifier computes with `F128.mulFast`, which is that product (`run_mulFast`).

The two values that the stage takes from the binary circuit are passes over a million gates
(`PQZcash/Hinoki/RingSwitch/Circuit.lean`). The stage takes them through a function, `answer`,
and keeps what it asked with the answers (`Output.asked`). So a program that runs it on several
proofs that ask the same may pass over the circuit once (`Circuit.answerWith`), and that is
still the verifier's stage (`Key.ringSwitchUsing_answerWith`).

## What the stage refuses

The stage refuses what the Rust refuses, at the same place: a stream that ends early, a proof of
work, a sacrifice challenge that is zero, a binary circuit whose bits are not all in the witness
grid, a claim whose masks are not as many as the layout has, and a value of the trace packing
whose trace is not zero. A refusal is the state of the exchange where the stage stopped, with
the two claims if the stage had them.

Two of these are of keys and of claims that the verifier is not expected to meet: key generation
puts the bits of the circuit in the grid, and the BitZ reduction computes a claim with the masks
of its layout. Neither is proved here, so the stage tests both, as the Rust does.

## What it leaves

`Output.packed` is the packed claim: the root, the mixer seed and the binding values of the
proof, the context that the transcript samples last, the weights and the target. `Output.rest`
is what is left of the opening stream, which is BEEP's.

## What is proved, and what is not

* A round of either sumcheck takes the claim to the value of the round's polynomial at the
  challenge (`eval_binaryRound`, `claimAfter_round`). The end of the sumcheck over the products
  is the end of a layer of the product tree, whose four forms say that the claim is the product
  of the two children if the sacrificed triple is a product (`Bitz.eval_claim_of_layerChecks`).
* The claim after the rounds of the opening's sumcheck is linear in what the prover sent, with
  the weights that `pack` gives the masks (`claimAfter_eq`).
* An accepted stage read what it has to (`of_run`): a round for each bit of an address, and 128
  values of trace zero. Its packed claim has a weight for each word of the witness and its
  masks, the number that the key's layouts give (`Key.dataWords?_of_ringSwitchUsing`).

These are put together in other files, each up to a challenge in a small set. That the claim
of the binary circuit holds only if the gates do is proved in
`PQZcash/Hinoki/Soundness/BinaryGates.lean`. That the batched claim holds only if both claims do is
proved in `PQZcash/Hinoki/Soundness/RingSwitch/Batch.lean`, and that the packed claim holds only if
the batched one does, with the trace packing, in `PQZcash/Hinoki/Soundness/RingSwitch.lean`. No
chance is bounded in these files: not that of a challenge that hides an error, nor that of a
sacrificed triple that hides one. The composition bounds the chance of each class of the stage
(`Composition.RingSwitchTie.sixthTies`, in
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch.lean`).

## What is checked

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the stage for the Recovery key on every recorded
run that got to it, and compares what it leaves with the run
(`PQZcash/Hinoki/Capture/RingSwitch.lean`). `§ A small stage` runs it on a small circuit when
this file is built, for what it refuses and for what the Recovery key does not have: a key
without a binary circuit, a circuit that is not placed apart from the arithmetic witness, and a
circuit whose bits are not all in the grid.
-/

namespace PQZcash.Hinoki.RingSwitch

open CompPoly CompPoly.Bytes
open PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (refuse)
open Bitz (Affine)

/-! ## Claims -/

/-- The weights that the binary circuit gives the witness bits, as the verifier holds them
(`BinaryWeights`): not as a table, but as what gives their value at a point. -/
structure Weights where
  /-- The weights that batch the gates. -/
  projection : Projection
  /-- The weight of each bound bit, in the order of the bindings. -/
  bindings : Array F128
  /-- A factor of all the weights. -/
  scale : F128
  deriving DecidableEq

/-- A claim that a weighted sum of the bits of the committed message is `target`
(`SumClaimGf`). The bits of the witness grid have the weights of the terms and those of the
binary circuit, and the words of the masks have their own. -/
structure Claim where
  /-- The claimed sum. -/
  target : F128
  /-- The terms, each a weight for every row and one for every column. -/
  terms : Array Bitz.SumTerm
  /-- The weights of the binary circuit, if the claim has them. -/
  binary : Option Weights
  /-- The weight of each word of the masks. -/
  maskWeights : Array F128

/-- The claim of the BitZ reduction, which has no weights of the binary circuit. -/
def Claim.ofArithmetic (arithmetic : Bitz.SumClaim) : Claim where
  target := arithmetic.target
  terms := arithmetic.terms
  binary := none
  maskWeights := arithmetic.maskWeights

namespace Circuit

/-- **The constant of the bindings** (what `BindingWeights::apply` returns): the sum of the
weights of the bits that are bound to a set bit of a constant. -/
def boundConstant (c : Circuit) (weights : Array F128) : F128 := Id.run do
  let mut sum : F128 := 0
  let mut index := 0
  for binding in c.bindings do
    for offset in [0:binding.width] do
      if let .constant value := binding.bits then
        if value.testBit offset then
          sum := sum + weights.getD index 0
      index := index + 1
  return sum

end Circuit

section Product

variable (mul : F128 → F128 → F128)

/-- The sum of the products of the entries of two tables, place by place (`dot`). An entry of
the second that is zero costs no product. -/
def dot (left right : Array F128) : F128 :=
  (left.zip right).foldl (fun sum (a, b) => if b = 0 then sum else sum + mul a b) 0

namespace Circuit

/-- **The weights of the bound bits, summed by column at a point** (`BindingWeights::apply` in
`BinaryWeights::evaluate`). A binding says that bits of the binary circuit are the bits of a cell
or of a constant. Each of its bits has a weight, at the bit of the circuit and, for a cell that
is wide enough, at the cell's bit. Entry `column` is the sum, over the bits in that column, of
the bit's weight times the weight of its row. -/
def boundSums (c : Circuit) (weights rows : Array F128) (columns : ℕ) : Array F128 := Id.run do
  let mut sums := Array.replicate columns (0 : F128)
  let mut index := 0
  for binding in c.bindings do
    for offset in [0:binding.width] do
      let weight := weights.getD index 0
      let bit := c.address (binding.start + offset)
      sums := sums.modify (bit / rows.size) (· + mul weight (rows.getD (bit % rows.size) 0))
      if let .cell cell width := binding.bits then
        if offset < width then
          sums := sums.modify ((cell + offset) / rows.size)
            (· + mul weight (rows.getD ((cell + offset) % rows.size) 0))
      index := index + 1
  return sums

end Circuit

/-- **The value of the weights of the binary circuit at a point** (`BinaryWeights::evaluate`),
for the weights of the rows and of the columns at the point, and the value `linear` of the
weights that the gates give (`Circuit.linear`): the weights of the bound bits are added, and the
sum has the factor of the weights. -/
def Weights.value (c : Circuit) (weights : Weights) (rows columns : Array F128) (linear : F128) :
    F128 :=
  mul (dot mul (c.boundSums mul weights.bindings rows columns.size) columns + linear)
    weights.scale

/-- What the weights of a claim ask of the binary circuit at a point, with the answer of
`answer`. A claim without weights of the binary circuit asks nothing. -/
def Claim.ask (answer : Query → F128) (claim : Claim) (rows columns : Array F128) :
    Option Answer :=
  claim.binary.map fun weights =>
    { query := .linear weights.projection rows columns
      value := answer (.linear weights.projection rows columns) }

/-- The value of the rows' weights of each term of a claim, for the weights of the rows at a
point. -/
def Claim.rowValues (claim : Claim) (rows : Array F128) : Array F128 :=
  claim.terms.map fun term => dot mul rows term.rows

/-- The value of all the weights of a claim at a point, from the values of the rows' weights of
its terms: for each term, that value times the value of its columns' weights, and the value of
the weights of the binary circuit, for which `linear` is the circuit's answer. -/
def Claim.valueFrom (c : Option Circuit) (claim : Claim) (rowValues rows columns : Array F128)
    (linear : F128) : F128 :=
  (rowValues.zip claim.terms).foldl
      (fun value (rowValue, term) => value + mul rowValue (dot mul columns term.columns)) 0
    + match claim.binary, c with
      | some weights, some c => weights.value mul c rows columns linear
      | _, _ => 0

/-- **The value of all the weights of a claim at a point** (`verify_bit_sumcheck`), for the
weights of the rows and of the columns at the point: for each term, the value of its rows'
weights times the value of its columns', and the value of the weights of the binary circuit,
for which `linear` is the circuit's answer. -/
def Claim.value (c : Option Circuit) (claim : Claim) (rows columns : Array F128) (linear : F128) :
    F128 :=
  claim.valueFrom mul c (claim.rowValues mul rows) rows columns linear

/-! ## The sumcheck over the products of the binary circuit -/

/-- **The claim of the sumcheck over the products after a round** (`masked_circuit`), for the
claim before it, the round's two masked fields at the words `word` and `word + 1`, and its
challenge `x`. The round's polynomial `q` has `q(0) + q(1)` for the claim before. The prover
sends its constant and its leading coefficient, and the claim after is `q(x)`. -/
def binaryRound (claim : Affine) (round : Bitz.Round) (word : ℕ) : Affine :=
  let x := round.challenge
  ((Affine.scale mul claim x).addScaled mul (Affine.masked round.endpoint word) 1).addScaled mul
    (Affine.masked round.high (word + 1)) (mul x (1 + x))

/-- The claim of the sumcheck over the products after `rounds`, the first of which has its two
masked fields at the words `word` and `word + 1`. -/
def binaryRounds (claim : Affine) : List Bitz.Round → ℕ → Affine
  | [], _ => claim
  | round :: rounds, word => binaryRounds (binaryRound mul claim round word) rounds (word + 2)

/-- What the sumcheck over the products leaves: the announced part of its claim, and the weight
of each word of its masks. -/
structure Sumcheck where
  /-- The announced part of the claim. -/
  target : F128
  /-- The weight of each word of the masks. -/
  maskWeights : Array F128

/-- **The sumcheck over the products of the binary circuit** (`masked_circuit`, to
`State::finish`). The masks are a word for the linear term, two for each round, and six for the
end: a triple, and a second one that is sacrificed.

The claim starts as the linear term, and each round takes it to the value of the round's
polynomial at the challenge. At the end it has to be the product of the two children, which the
four forms of `Bitz.layerChecks` say. The linear term then takes the children, the left one
times `eta` and the right one times `eta` squared, and the four forms join it, each with a
challenge of the last block. What the prover announced of the result is the target, and the
words of the masks have the weights that are left. -/
def binarySumcheck (m : BinaryMessages) : Sumcheck :=
  let roundWords := 1 + 2 * m.layer.rounds.length
  let linear := Affine.masked m.linear 0
  let checks := Bitz.layerChecks mul (binaryRounds mul linear m.layer.rounds 1) roundWords m.layer
  let eta := m.layer.join
  let joined :=
    (linear.addScaled mul (Affine.masked m.layer.left roundWords) eta).addScaled mul
      (Affine.masked m.layer.right (roundWords + 1)) (mul eta eta)
  let batched :=
    ([checks.product, checks.first, checks.second, checks.third].zip m.batch).foldl
      (fun claim (check, weight) => claim.addScaled mul check weight) joined
  { target := batched.announced
    maskWeights :=
      batched.terms.foldl (fun weights term => weights.modify term.word (· + term.weight))
        (Array.replicate (roundWords + 6) 0) }

/-- **The weights that batch the gates** (`project`): the equality table of the point that
batches the gates, and that of the point that the sumcheck over the products ends at, the high
half times `eta`. -/
def projectionOf (m : BinaryMessages) : Projection :=
  let eta := m.layer.join
  let product := Halves.of mul (m.layer.rounds.map (·.challenge))
  { gate := Halves.of mul m.point
    product := { product with high := product.high.map (mul · eta) }
    eta := eta }

/-- **The claim of the binary circuit** (`masked_circuit` with `project`, and
`masked_binary_claim`), for the circuit's constant under the weights that batch the gates, the
weights of the bound bits, and the number of words of the masks of the BitZ reduction. Its
target is what the sumcheck announced, with the constant of the circuit and that of the
bindings. It has no term: its weights are those of the binary circuit. The masks of the sumcheck
lie after those of the BitZ reduction, which have no weight in it. -/
def binaryClaim (c : Circuit) (gkrWords : ℕ) (m : BinaryMessages) (constant : F128)
    (bindings : Array F128) : Claim :=
  let sumcheck := binarySumcheck mul m
  { target := sumcheck.target + constant + c.boundConstant bindings
    terms := #[]
    binary := some { projection := projectionOf mul m, bindings := bindings, scale := 1 }
    maskWeights := Array.replicate gkrWords 0 ++ sumcheck.maskWeights }

/-! ## The batch -/

/-- **The two claims as one** (`batch`): the arithmetic claim plus `beta` times the binary one,
in the target, in the weight of each mask, where the shorter list counts as zeros, and in the
weights of the bits. -/
def batch (beta : F128) (arithmetic : Bitz.SumClaim) (binary : Claim) : Claim where
  target := arithmetic.target + mul beta binary.target
  terms := arithmetic.terms
    ++ binary.terms.map fun term => { term with columns := term.columns.map (mul · beta) }
  binary := binary.binary.map fun weights => { weights with scale := mul weights.scale beta }
  maskWeights :=
    (Array.range (max arithmetic.maskWeights.size binary.maskWeights.size)).map fun word =>
      arithmetic.maskWeights.getD word 0 + mul beta (binary.maskWeights.getD word 0)

/-! ## The opening's sumcheck -/

/-- **The claim after the rounds of the opening's sumcheck** (`message_round`). A round's
polynomial `q` has `q(0) + q(1)` for the claim before. The prover sends its constant `c0` and its
leading coefficient `c2`, and the claim after is `q(x) = c0 + x (claim + (x + 1) c2)`. -/
def claimAfter (claim : F128) (rounds : List Bitz.Round) : F128 :=
  rounds.foldl
    (fun claim round =>
      round.endpoint + mul round.challenge (claim + mul (round.challenge + 1) round.high))
    claim

/-- The weights of the masks of some rounds, with the product of the challenges of those
rounds. -/
structure MaskTail where
  /-- The weights: two for each round. -/
  weights : List F128
  /-- The product of the challenges. -/
  tail : F128

/-- **The weights of the masks of the opening's sumcheck** (`sumcheck_mask_weights`): the masks
of the round `i` have the weights `t` and `t (x i ^ 2 + x i)`, where `t` is the product of the
challenges after `x i`. -/
def sumcheckMaskWeights (point : List F128) : List F128 :=
  (point.foldr
    (fun x (t : MaskTail) =>
      { weights := t.tail :: mul t.tail (mul x x + x) :: t.weights, tail := mul t.tail x })
    { weights := [], tail := 1 }).weights

/-- What the opening's sumcheck ends with (`Terminal` in `ring_switch/mod.rs`). -/
structure Terminal where
  /-- The point: the challenges of the rounds. -/
  point : List F128
  /-- The claim after the rounds. -/
  target : F128
  /-- The value of the claim's weights at the point. -/
  weight : F128

/-! ## The trace packing -/

/-- The weights and the target of the packed claim. -/
structure Packed where
  /-- A weight for each word of the witness and its masks. -/
  weights : Array F128
  /-- The claimed inner product. -/
  target : F128

/-- The 128 coefficients of the bit-linear map. The compact opening absorbs
these coefficients before it expands them to one weight per occupied word. -/
def packingCoefficients (dual : Array F128) (terminal : Terminal) (batch : BitLinear) :
    Array F128 :=
  let laneWeights := (Bitz.eqTable mul (terminal.point.take 7)).map (mul · terminal.weight)
  (Array.range 128).map fun lane =>
    (laneWeights.zip dual).foldl
      (fun sum (weight, d) => sum + mul d (batch.at (mul (fieldOfNat (2 ^ lane)) weight))) 0

/-- **The packed claim** (`reduce_masked`, and `reduce` in `trace_packing.rs`), for the dual
basis, the number of words that hold the witness and the pads of the BitZ reduction, what the
opening's sumcheck ended with, the weights of the masks of the claim that went into it, and what
the trace packing read and sampled.

The first seven coordinates of the point are for the bit of a word, and the others for the word.
A word of the witness has the weight that a map which is linear in the bits of the word's place
gives. The masks before the opening's sumcheck have their weights times the product of the
point's coordinates, and the masks of its rounds follow. All of them are then times one
multiplier. The 128 seeds of the trace packing and its two blinds have the last weights. -/
def pack (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (m : TraceMessages) : Packed :=
  let packedEq := Bitz.eqTable mul (terminal.point.drop 7)
  let tail := terminal.point.foldl mul 1
  let sumcheckWeights :=
    maskWeights.map (mul · tail) ++ (sumcheckMaskWeights mul terminal.point).toArray
  let delta := m.delta.toArray
  let gamma := delta.map fun d => mul d d
  let batch := BitLinear.new gamma
  let packedMap := BitLinear.new (packingCoefficients mul dual terminal batch)
  let multiplier := dot mul dual gamma
  { target := dot mul gamma m.values.toArray + mul rho (batch.at terminal.target)
      + mul m.blinded m.blinded + mul m.eta m.blinded
    weights := (packedEq.extract 0 witnessWords).map packedMap.at
      ++ sumcheckWeights.map (mul · multiplier)
      ++ (delta.zip gamma).map (fun (d, g) => g + mul m.eta d) ++ #[m.eta, 1] }

/-! ## The stage -/

/-- What the stage takes from a key: the witness grid, what the committed message holds after
the witness, and the binary circuit, if the key has one. -/
structure Setup where
  /-- The witness grid. -/
  grid : Grid
  /-- What the committed message holds after the witness. -/
  masks : BinaryMasks
  /-- The binary circuit. -/
  circuit : Option Circuit

/-- **What the binary circuit of a setup answers**, by a function that answers for a circuit. A
setup without a circuit is asked nothing. -/
def Setup.answers (setup : Setup) (answer : Circuit → Query → F128) : Query → F128 :=
  match setup.circuit with
  | some c => answer c
  | none => fun _ => 0

/-- The claims that go into the opening's sumcheck. -/
structure Reduced where
  /-- The claim of the binary circuit, for a key that has one. -/
  binary : Option Claim
  /-- The arithmetic claim, with the binary one added to it if there is one. -/
  batched : Claim
  /-- What was asked of the binary circuit, with the answer. -/
  asked : List Answer

/-- **The first part of the stage** (`verify_opening`, to `batch`): the claim of the binary
circuit, and the batch of the two claims. Without a binary circuit the claim of the BitZ
reduction goes on as it is, and nothing goes through the transcript.

With one, the sumcheck over the products goes through the transcript. The stage is refused there
if the bits of the circuit are not all in the witness grid. The weights of the bound bits are
read, for a circuit that is placed apart. The claim is computed, with the constant that `answer`
gives for the circuit, and a challenge batches it with the arithmetic claim. -/
def reduce (setup : Setup) (answer : Query → F128) (arithmetic : Bitz.SumClaim) :
    Bitz.Step Reduced :=
  match setup.circuit with
  | none =>
    Pure.pure { binary := none, batched := Claim.ofArithmetic arithmetic, asked := [] }
  | some c =>
    binaryExchange c.gates c.products >>= fun m =>
      if 2 ^ setup.grid.logBits < c.stop then refuse
      else
        (match c.placement with
          | some _ => bindingExchange c.boundBits >>= fun bindings => Pure.pure bindings.weights
          | none => Pure.pure #[]) >>= fun weights =>
          let constant : Answer :=
            { query := .constant (projectionOf mul m)
              value := answer (.constant (projectionOf mul m)) }
          let binary := binaryClaim mul c setup.masks.gkr.words m constant.value weights
          batchExchange arithmetic.target binary.target >>= fun beta =>
            Pure.pure
              { binary := some binary, batched := batch mul beta arithmetic binary
                asked := [constant] }

/-- What the second part of the stage leaves. -/
structure Switched where
  /-- What the opening's sumcheck ended with. -/
  terminal : Terminal
  /-- What the trace packing read and sampled. -/
  trace : TraceMessages
  /-- The weights and the target of the packed claim. -/
  packed : Packed
  /-- The context that the transcript samples last, for BEEP. -/
  context : Vector UInt8 32
  /-- What was asked of the binary circuit, with the answer. -/
  asked : List Answer

/-- **The second part of the stage** (`reduce_masked`, and the context): the opening's sumcheck
and the trace packing, for the dual basis and the claim that the first part left. The stage is
refused if the claim's masks are not as many as the layout has. The rounds go through the
transcript, one for each bit of an address in the witness grid. The weights of the claim are
evaluated where the rounds end, with what `answer` gives for the binary circuit. The trace
packing goes through the transcript, the packed claim is computed, and the transcript samples
the context for BEEP. -/
def switch (setup : Setup) (answer : Query → F128) (dual : Array F128) (claim : Claim) :
    Bitz.Step Switched :=
  if claim.maskWeights.size ≠ setup.masks.affineWords then refuse
  else
    Bitz.rounds setup.grid.logBits >>= fun rounds =>
      let point := rounds.map (·.challenge)
      let rows := Bitz.eqTable mul (point.take setup.grid.logRows)
      let columns := Bitz.eqTable mul (point.drop setup.grid.logRows)
      let asked := claim.ask answer rows columns
      let terminal : Terminal :=
        { point := point
          target := claimAfter mul claim.target rounds
          weight := claim.value mul setup.circuit rows columns ((asked.map (·.value)).getD 0) }
      traceExchange >>= fun m =>
        sampleContext >>= fun context =>
          Pure.pure
            { terminal := terminal, trace := m
              packed := pack mul dual setup.masks.witnessWords terminal claim.maskWeights m
              context := context, asked := asked.toList }

/-- **The packed claim that BEEP opens** (`PackedClaim` in `pcs/beep/mod.rs`): the inner product
of `weights` with the words of the committed message is `target`. -/
structure PackedClaim where
  /-- The root of the commitment, from the proof. -/
  root : Vector UInt8 32
  /-- The seed of the mask mixer, from the proof. -/
  mixerSeed : Vector UInt8 32
  /-- The two binding evaluations, from the proof. -/
  bindingValues : Vector UInt8 32
  /-- The context that the ring switch's transcript sampled last. -/
  context : Vector UInt8 32
  /-- A weight for each word of the witness and its masks. -/
  weights : Array F128
  /-- The claimed inner product. -/
  target : F128

/-- What the stage leaves. -/
structure Output where
  /-- The claim of the binary circuit and the batched claim. -/
  reduced : Reduced
  /-- What the opening's sumcheck ended with. -/
  terminal : Terminal
  /-- What the trace packing read and sampled. -/
  trace : TraceMessages
  /-- The packed claim, for BEEP. -/
  packed : PackedClaim
  /-- The ring switch's transcript, after it sampled the context. It is not used again. -/
  transcript : Transcript
  /-- What is left of the opening stream: BEEP's part. -/
  rest : List UInt8
  /-- What the stage asked of the binary circuit, with the answers. -/
  asked : List Answer

/-- A refused stage: the state of the exchange where it stopped, and the two claims if it had
them. -/
structure Refusal where
  /-- The exchange where the stage stopped. -/
  exchange : Bitz.Exchange
  /-- The claim of the binary circuit and the batched claim, if the stage got past the batch. -/
  reduced : Option Reduced

/-- **The stage, from the claim of the BitZ reduction** (`verify_opening`, to `PackedClaim`),
for what the stage takes from the key, the function `answer` for the binary circuit, the frame of
the opening's parameters, whether the nonces are compact, the proof, the context that the
circuit transcript sampled for the two reductions, and the arithmetic claim. The transcript
absorbs its header and the proof's reduction stream (`start`). The two parts of the stage run on
the proof's opening stream, and what is left of it is BEEP's. -/
def run (setup : Setup) (answer : Query → F128) (frame : Vector UInt8 6) (compactWork : Bool)
    (proof : Proof) (context : Vector UInt8 32) (arithmetic : Bitz.SumClaim) :
    Blake3Comp (Except Refusal Output) :=
  ((reduce mul setup answer arithmetic).run
      (start context proof setup.grid frame compactWork)).run >>= fun
    | .error stopped => Pure.pure (.error { exchange := stopped, reduced := none })
    | .ok (reduced, state) =>
      ((switch mul setup answer (dualBasis mul) reduced.batched).run state).run >>= fun
        | .error stopped => Pure.pure (.error { exchange := stopped, reduced := some reduced })
        | .ok (switched, last) =>
          Pure.pure (.ok
            { reduced := reduced
              terminal := switched.terminal
              trace := switched.trace
              packed :=
                { root := proof.root, mixerSeed := proof.mixerSeed
                  bindingValues := proof.bindingValues, context := switched.context
                  weights := switched.packed.weights, target := switched.packed.target }
              transcript := last.transcript
              rest := last.bytes
              asked := reduced.asked ++ switched.asked })

end Product

/-! ## What the rounds do

With the product of the field, a round of either sumcheck takes the claim to the value of the
round's polynomial at the challenge, and the claim after the rounds of the opening's sumcheck is
linear in what the prover sent, with the weights that the packed claim gives the masks. -/

/-- **A round of the opening's sumcheck.** Let the round's polynomial be
`c0 + c1 X + c2 X ^ 2`. If the claim before the round is its value at 0 plus its value at 1, then
what `claimAfter` makes of the claim is its value at the challenge. -/
theorem claimAfter_round (claim c0 c1 c2 x : F128) (hclaim : claim = c0 + (c0 + c1 + c2)) :
    c0 + x * (claim + (x + 1) * c2) = c0 + c1 * x + c2 * x ^ 2 := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  rw [hclaim]
  linear_combination (x * c0 + x * c2) * h2

/-- **A round of the sumcheck over the products.** Let the round's polynomial be
`c0 + c1 X + c2 X ^ 2`. If the claim before the round stands for its value at 0 plus its value at
1, and the two masked fields of the round stand for its constant and its leading coefficient,
then the claim after the round stands for its value at the challenge. -/
theorem eval_binaryRound {claim : Affine} {round : Bitz.Round} {word : ℕ} {masks : ℕ → F128}
    {c0 c1 c2 : F128} (hclaim : claim.eval masks = c0 + (c0 + c1 + c2))
    (hconstant : round.endpoint + masks word = c0)
    (hhigh : round.high + masks (word + 1) = c2) :
    (binaryRound (· * ·) claim round word).eval masks
      = c0 + c1 * round.challenge + c2 * round.challenge ^ 2 := by
  simp only [binaryRound, Bitz.Affine.eval_addScaled, Bitz.Affine.eval_scale,
    Bitz.Affine.eval_masked, hclaim, hconstant, hhigh]
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  linear_combination (round.challenge * c0 + round.challenge * c2) * h2

/-- The masks of the rounds of a point, with the product of its coordinates, as
`sumcheckMaskWeights` builds them. -/
def maskTail (point : List F128) : MaskTail :=
  point.foldr
    (fun x (t : MaskTail) =>
      { weights := t.tail :: t.tail * (x * x + x) :: t.weights, tail := t.tail * x })
    { weights := [], tail := 1 }

/-- The product that `maskTail` carries is the product of the coordinates. -/
theorem tail_maskTail (point : List F128) : (maskTail point).tail = point.prod := by
  induction point with
  | nil => rfl
  | cons x point ih =>
    rw [maskTail, List.foldr_cons, ← maskTail, List.prod_cons, ih]
    exact _root_.mul_comm _ _

/-- The weights of the masks of the rounds, a round at a time: the masks of the first round have
the product of the later challenges, the second of them also `x ^ 2 + x`. -/
theorem sumcheckMaskWeights_cons (x : F128) (point : List F128) :
    sumcheckMaskWeights (· * ·) (x :: point)
      = point.prod :: point.prod * (x * x + x) :: sumcheckMaskWeights (· * ·) point := by
  show (maskTail (x :: point)).weights = _ :: _ :: (maskTail point).weights
  rw [maskTail, List.foldr_cons, ← maskTail, tail_maskTail]

/-- There are two weights for each round. -/
theorem length_sumcheckMaskWeights (mul : F128 → F128 → F128) (point : List F128) :
    (sumcheckMaskWeights mul point).length = 2 * point.length := by
  unfold sumcheckMaskWeights
  induction point with
  | nil => rfl
  | cons x point ih =>
    rw [List.foldr_cons, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

/-- **The claim after the rounds is linear in what the prover sent.** It is the claim before
them times the product of the challenges, plus the two masked fields of each round with the
weights of `sumcheckMaskWeights`. So if a form in the masks stands for the claim before the
rounds, the same form times the product of the challenges, with those weights for the masks of
the rounds, stands for the claim after: which is how `pack` weighs the masks. -/
theorem claimAfter_eq (claim : F128) (rounds : List Bitz.Round) :
    claimAfter (· * ·) claim rounds
      = (rounds.map (·.challenge)).prod * claim
        + (List.zipWith (· * ·) (sumcheckMaskWeights (· * ·) (rounds.map (·.challenge)))
          (rounds.flatMap fun round => [round.endpoint, round.high])).sum := by
  induction rounds generalizing claim with
  | nil => simp [claimAfter, sumcheckMaskWeights]
  | cons round rounds ih =>
    rw [claimAfter, List.foldl_cons, ← claimAfter, ih, List.map_cons, sumcheckMaskWeights_cons,
      List.flatMap_cons, List.prod_cons]
    simp only [List.cons_append, List.nil_append, List.zipWith_cons_cons, List.sum_cons]
    ring

/-! ## The number of the weights -/

/-- An equality table has an entry for each point of the cube. -/
theorem size_eqTable (mul : F128 → F128 → F128) (point : List F128) :
    (Bitz.eqTable mul point).size = 2 ^ point.length := by
  have hfold : ∀ table : Array F128,
      (point.foldl (fun table coordinate =>
        let high := table.map (mul · coordinate)
        Array.zipWith (· + ·) table high ++ high) table).size = table.size * 2 ^ point.length := by
    induction point with
    | nil => intro table; simp
    | cons x point ih =>
      intro table
      rw [List.foldl_cons, ih, List.length_cons, pow_succ]
      simp only [Array.size_append, Array.size_zipWith, Array.size_map, Nat.min_self]
      ring
  rw [Bitz.eqTable, hfold]
  simp

/-- **The packed claim has a weight for each word that the layout counts**: for the words of the
witness, of which the point's coordinates after the seventh have to give enough, the masks that
the claim had before the opening's sumcheck, two masks for each round, a seed for each challenge
of the trace packing, and two blinds. -/
theorem size_weights_pack (mul : F128 → F128 → F128) (dual : Array F128) (witnessWords : ℕ)
    (terminal : Terminal) (maskWeights : Array F128) (m : TraceMessages) :
    (pack mul dual witnessWords terminal maskWeights m).weights.size
      = min witnessWords (2 ^ (terminal.point.length - 7))
        + (maskWeights.size + 2 * terminal.point.length) + m.delta.length + 2 := by
  simp only [pack, Array.size_append, Array.size_map, Array.size_extract, size_eqTable,
    List.length_drop, List.size_toArray, length_sumcheckMaskWeights, Array.size_zip,
    Nat.min_self, List.length_cons, List.length_nil]
  generalize 2 ^ (terminal.point.length - 7) = table
  omega

/-! ## What an accepted stage leaves -/

/-- What the first part of the stage asked of the binary circuit is what `answer` gives. -/
theorem asked_of_reduce {O : blake3.Tables} {mul : F128 → F128 → F128} {setup : Setup}
    {answer : Query → F128} {arithmetic : Bitz.SumClaim} {e last : Bitz.Exchange}
    {reduced : Reduced}
    (h : (reduce mul setup answer arithmetic).result O e = .ok (reduced, last)) :
    ∀ found ∈ reduced.asked, found.value = answer found.query := by
  unfold reduce at h
  split at h
  · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  · obtain ⟨m, state, -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
    · obtain ⟨weights, state, -, h⟩ := Step.of_result_bind h
      obtain ⟨beta, state, -, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      intro found hfound
      rw [List.mem_singleton] at hfound
      rw [hfound]

/-- **What an accepted second part of the stage leaves.** -/
theorem of_switch {O : blake3.Tables} {mul : F128 → F128 → F128} {setup : Setup}
    {answer : Query → F128} {dual : Array F128} {claim : Claim} {e last : Bitz.Exchange}
    {switched : Switched}
    (h : (switch mul setup answer dual claim).result O e = .ok (switched, last)) :
    claim.maskWeights.size = setup.masks.affineWords
      ∧ switched.terminal.point.length = setup.grid.logBits
      ∧ TraceRead switched.trace
      ∧ switched.packed
        = pack mul dual setup.masks.witnessWords switched.terminal claim.maskWeights
          switched.trace
      ∧ ∀ found ∈ switched.asked, found.value = answer found.query := by
  unfold switch at h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · rename_i hsize
    obtain ⟨rounds, state, hrounds, h⟩ := Step.of_result_bind h
    obtain ⟨m, state, htrace, h⟩ := Step.of_result_bind h
    obtain ⟨context, state, -, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    refine ⟨by simpa using hsize, ?_, of_traceExchange htrace, rfl, ?_⟩
    · simp [Bitz.length_of_rounds hrounds]
    · intro found hfound
      simp only [Claim.ask, Option.mem_toList, Option.map_eq_some_iff] at hfound
      obtain ⟨weights, -, rfl⟩ := hfound
      rfl

/-- What `run` computes, against fixed oracles: the first part of the stage from the exchange at
its start, and the second from the state that the first leaves. -/
theorem runTables_run (O : blake3.Tables) (mul : F128 → F128 → F128) (setup : Setup)
    (answer : Query → F128) (frame : Vector UInt8 6) (compactWork : Bool) (proof : Proof)
    (context : Vector UInt8 32) (arithmetic : Bitz.SumClaim) :
    (run mul setup answer frame compactWork proof context arithmetic).runTables O
      = match (reduce mul setup answer arithmetic).result O
          (start context proof setup.grid frame compactWork) with
        | .error stopped => .error { exchange := stopped, reduced := none }
        | .ok (reduced, state) =>
          match (switch mul setup answer (dualBasis mul) reduced.batched).result O state with
          | .error stopped => .error { exchange := stopped, reduced := some reduced }
          | .ok (switched, last) =>
            .ok
              { reduced := reduced
                terminal := switched.terminal
                trace := switched.trace
                packed :=
                  { root := proof.root, mixerSeed := proof.mixerSeed
                    bindingValues := proof.bindingValues, context := switched.context
                    weights := switched.packed.weights, target := switched.packed.target }
                transcript := last.transcript
                rest := last.bytes
                asked := reduced.asked ++ switched.asked } := by
  unfold run
  rw [runTables_bind]
  unfold Step.result
  cases ((reduce mul setup answer arithmetic).run
      (start context proof setup.grid frame compactWork)).run.runTables O with
  | error stopped => rfl
  | ok first =>
    obtain ⟨reduced, state⟩ := first
    dsimp only
    rw [runTables_bind]
    cases ((switch mul setup answer (dualBasis mul) reduced.batched).run state).run.runTables O with
    | error stopped => rfl
    | ok second => rfl

/-- **What an accepted stage leaves**, for what the stage takes from a key and the function that
answers for the binary circuit. -/
structure Left (setup : Setup) (answer : Query → F128) (output : Output) : Prop where
  /-- The batched claim has a weight for each mask of the two transcripts before it. -/
  maskWeights_size : output.reduced.batched.maskWeights.size = setup.masks.affineWords
  /-- The opening's sumcheck had a round for each bit of an address in the witness grid. -/
  point_length : output.terminal.point.length = setup.grid.logBits
  /-- The trace packing read 128 values of trace zero, and sampled 128 challenges. -/
  trace : TraceRead output.trace
  /-- The packed claim has a weight for each word of the witness that the point reaches, for
  each mask before the opening's sumcheck, two for each of its rounds, and 130 more. -/
  weights_size : output.packed.weights.size
    = min setup.masks.witnessWords (2 ^ (setup.grid.logBits - 7))
      + (setup.masks.affineWords + 2 * setup.grid.logBits) + 130
  /-- What the stage asked of the binary circuit is what `answer` gives. -/
  asked : ∀ found ∈ output.asked, found.value = answer found.query

/-- **What an accepted stage leaves.** The batched claim has a weight for each mask before the
opening's sumcheck, which had a round for each bit of an address in the witness grid. The trace
packing read 128 values of trace zero. The packed claim has the weights that the layout counts.
And what the stage asked of the binary circuit is what `answer` gives. -/
theorem of_run {O : blake3.Tables} {mul : F128 → F128 → F128} {setup : Setup}
    {answer : Query → F128} {frame : Vector UInt8 6} {compactWork : Bool} {proof : Proof}
    {context : Vector UInt8 32} {arithmetic : Bitz.SumClaim} {output : Output}
    (h : (run mul setup answer frame compactWork proof context arithmetic).runTables O
      = .ok output) : Left setup answer output := by
  rw [runTables_run] at h
  split at h
  · exact absurd h (by simp)
  · rename_i reduced state hreduce
    split at h
    · exact absurd h (by simp)
    · rename_i switched last hswitch
      rw [Except.ok.injEq] at h
      obtain ⟨hsize, hpoint, htrace, hpacked, hasked⟩ := of_switch hswitch
      rw [← h]
      exact
        { maskWeights_size := hsize
          point_length := hpoint
          trace := htrace
          weights_size := by
            show switched.packed.weights.size = _
            rw [hpacked, size_weights_pack, hpoint, hsize, htrace.delta_length]
          asked := fun found hfound => by
            rcases List.mem_append.mp hfound with hfound | hfound
            · exact asked_of_reduce hreduce found hfound
            · exact hasked found hfound }

/-- **What a refused stage asked of the binary circuit is what `answer` gives**, if it had got
to its claims. -/
theorem asked_of_refused {O : blake3.Tables} {mul : F128 → F128 → F128} {setup : Setup}
    {answer : Query → F128} {frame : Vector UInt8 6} {compactWork : Bool} {proof : Proof}
    {context : Vector UInt8 32} {arithmetic : Bitz.SumClaim} {refusal : Refusal}
    {reduced : Reduced}
    (h : (run mul setup answer frame compactWork proof context arithmetic).runTables O
      = .error refusal) (hreduced : refusal.reduced = some reduced) :
    ∀ found ∈ reduced.asked, found.value = answer found.query := by
  rw [runTables_run] at h
  split at h
  · rw [Except.error.injEq] at h
    rw [← h] at hreduced
    exact absurd hreduced (by simp)
  · rename_i first state hreduce
    split at h
    · rw [Except.error.injEq] at h
      rw [← h, Option.some.injEq] at hreduced
      rw [← hreduced]
      exact asked_of_reduce hreduce
    · exact absurd h (by simp)

/-- **The stage is computed with `F128.mulFast`, which is the product of the field.** So what it
leaves is what the field's own product gives. -/
theorem run_mulFast : run F128.mulFast = run (· * ·) := by rw [F128.mulFast_eq_mul]

/-! ## A small stage

The stage on a grid of 128 rows and 2 columns, with a small binary circuit
(`PQZcash/Hinoki/RingSwitch/Circuit.lean`), against oracles that answer with fixed bytes.
`#guard` evaluates each test when this file is built. They test what the stage refuses and
where, and the numbers of what it leaves: the recorded runs of the Recovery key test the values.
A key without a binary circuit, a circuit that is not placed apart and a circuit whose bits are
not all in the grid are tested here only. -/

/-- Oracles for the tests: every proof of work is accepted, a transcript samples bytes of 1, and
the keyed stream of the binding weights is bytes of 3. -/
def testTables : blake3.Tables := fun i =>
  match i with
  | .transcript => Bitz.testTables [] 1 .transcript
  | .merkleLeaf => Bitz.testTables [] 1 .merkleLeaf
  | .merkleSaltedLeaf => Bitz.testTables [] 1 .merkleSaltedLeaf
  | .merkleNode => Bitz.testTables [] 1 .merkleNode
  | .bindingWeights => fun _ => Vector.replicate 64 3

/-- What the stage takes from a key, for the tests: a grid of 128 rows and 2 columns, a witness
of two words, 8 masks of a BitZ reduction, and a binary circuit or none. -/
def testSetup (circuit : Option Circuit) : Setup where
  grid := { logRows := 7, logColumns := 1 }
  masks :=
    { witnessWords := 2, rounds := 8, gkr := { roundWords := 2, layers := 1 }
      circuit := circuit.map fun c => MaskLayout.forCircuit (arity c.products) }
  circuit := circuit

/-- An arithmetic claim for the tests: one term, and `masks` weights of masks. -/
def testArithmetic (masks : ℕ) : Bitz.SumClaim where
  target := Bitz.caseField 1
  terms :=
    #[{ rows := (Array.range 128).map fun k => Bitz.caseField (500 + k)
        columns := #[Bitz.caseField 7, Bitz.caseField 8] }]
  maskWeights := (Array.range masks).map fun k => Bitz.caseField (600 + k)

/-- What a run of the stage leaves, for a test. -/
structure TestOutcome where
  /-- Whether the stage accepted. -/
  accepted : Bool
  /-- The number of steps of the transcript where the stage ended. -/
  steps : ℕ
  /-- The number of bytes that are left of the stream. -/
  left : ℕ
  /-- Whether the stage had its two claims. -/
  claims : Bool
  /-- The number of weights of the bound bits in the claim of the binary circuit. -/
  bound : ℕ
  /-- The number of weights of the packed claim. -/
  weights : ℕ
  /-- The number of values that were asked of the binary circuit and kept. -/
  asked : ℕ
  deriving DecidableEq

/-- The stage for a setup, on an opening stream, with compact nonces and the answers of the
setup's circuit. -/
def testRun (setup : Setup) (masks : ℕ) (stream : List UInt8) : TestOutcome :=
  let bound (reduced : Reduced) : ℕ :=
    (((reduced.binary.bind (·.binary)).map (·.bindings.size))).getD 0
  match (run F128.mulFast setup (setup.answers Circuit.answer) (Vector.replicate 6 0) true
      { testProof with opening := stream } (Vector.replicate 32 0)
      (testArithmetic masks)).runTables testTables with
  | .ok output =>
    { accepted := true, steps := output.transcript.history.length, left := output.rest.length
      claims := true, bound := bound output.reduced, weights := output.packed.weights.size
      asked := output.asked.length }
  | .error refusal =>
    { accepted := false, steps := refusal.exchange.transcript.history.length
      left := refusal.exchange.bytes.length, claims := refusal.reduced.isSome
      bound := (refusal.reduced.map bound).getD 0, weights := 0
      asked := (refusal.reduced.map (·.asked.length)).getD 0 }

/-- The small circuit that is placed apart, read from its bytes. -/
def testPlacedCircuit : Option Circuit := Circuit.read? (Circuit.testPlaced.section 0 true)

/-- An opening stream of zeros for the small circuit: 156 bytes of the sumcheck over the
products, 34 for each of the 8 rounds of the opening's sumcheck, 2,068 of the trace packing, and
three bytes more, which are BEEP's. -/
def testStream : List UInt8 := List.replicate (156 + 8 * 34 + 2068) 0 ++ [9, 9, 9]

-- The stage on the small circuit. Its transcript has 335 steps: 10 for the header and the
-- reduction stream, 27 for the sumcheck over the products, 2 for the seed of the binding
-- weights, 3 for the batch, 4 for each of the 8 rounds, 260 for the trace packing, and the
-- context. The three last bytes are left. The claim of the binary circuit has a weight for
-- each of the 5 bound bits, the packed claim has the 167 weights that the masks count, and the
-- circuit was asked twice.
#guard testPlacedCircuit.isSome
#guard testRun (testSetup testPlacedCircuit) 8 testStream
  = { accepted := true, steps := 335, left := 3, claims := true, bound := 5, weights := 167
      asked := 2 }
#guard (testSetup testPlacedCircuit).masks.committedWords = 167

-- A value of the trace packing whose trace is 1 is refused after the transcript has absorbed
-- it, with the two claims: the first of the 128 values has its top bit set.
#guard testRun (testSetup testPlacedCircuit) 8
    (testStream.take 443 ++ [0x80] ++ testStream.drop 444)
  = { accepted := false, steps := 75, left := 2055, claims := true, bound := 5, weights := 0
      asked := 1 }

-- A stream that ends a byte early is refused where the last nonce is read.
#guard testRun (testSetup testPlacedCircuit) 8 (testStream.take 2495)
  = { accepted := false, steps := 332, left := 1, claims := true, bound := 5, weights := 0
      asked := 1 }

-- An arithmetic claim with more masks than the layout has is refused after the batch, before
-- the first round.
#guard testRun (testSetup testPlacedCircuit) 20 testStream
  = { accepted := false, steps := 42, left := 2343, claims := true, bound := 5, weights := 0
      asked := 1 }

-- A circuit with a bit outside the witness grid is refused after the sumcheck over the
-- products, before the seed of the binding weights: here a bit of the circuit is the witness
-- bit 300, and the grid has 256.
#guard testRun
    (testSetup (Circuit.read?
      ({ Circuit.testPlaced with
        addresses := some [9, 10, 11, 20, 21, 22, 23, 300] }.section 0 true))) 8 testStream
  = { accepted := false, steps := 37, left := 2343, claims := false, bound := 0, weights := 0
      asked := 0 }

-- A circuit whose last bit is the last bit of the grid is taken: here a bit of the circuit is
-- the witness bit 255.
#guard (testRun
    (testSetup (Circuit.read?
      ({ Circuit.testPlaced with
        addresses := some [9, 10, 11, 20, 21, 22, 23, 255] }.section 0 true))) 8
    testStream).accepted

-- A circuit that is not placed apart has no bound bits: the transcript absorbs no tag for them
-- and samples no seed.
#guard testRun (testSetup (Circuit.read? ((Circuit.testCircuit 3 2 5).section 40 false))) 8
    testStream
  = { accepted := true, steps := 333, left := 3, claims := true, bound := 0, weights := 167
      asked := 2 }

-- A circuit that is not placed apart ends after the last of its bits. From the witness bit 249
-- on, its eight bits are not all in the grid of 256, and it is refused where the placed one
-- is. From the bit 248 on it is taken.
#guard testRun (testSetup (Circuit.read? ((Circuit.testCircuit 3 2 5).section 249 false))) 8
    testStream
  = { accepted := false, steps := 37, left := 2343, claims := false, bound := 0, weights := 0
      asked := 0 }
#guard (testRun (testSetup (Circuit.read? ((Circuit.testCircuit 3 2 5).section 248 false))) 8
  testStream).accepted

-- Without a binary circuit the claim of the BitZ reduction goes into the opening's sumcheck as
-- it is, and the circuit is asked nothing.
#guard testRun (testSetup none) 8 (testStream.drop 156)
  = { accepted := true, steps := 303, left := 3, claims := true, bound := 0, weights := 156
      asked := 0 }

-- Without a binary circuit the batched claim is the claim of the BitZ reduction: its target,
-- its terms and the weights of its masks, and no weights of a binary circuit.
#guard
  let arithmetic := testArithmetic 8
  let setup := testSetup none
  match (run F128.mulFast setup (setup.answers Circuit.answer) (Vector.replicate 6 0) true
      { testProof with opening := testStream.drop 156 } (Vector.replicate 32 0)
      arithmetic).runTables testTables with
  | .ok output =>
    let batched := output.reduced.batched
    output.reduced.binary.isNone && batched.binary.isNone
      && batched.target == arithmetic.target && batched.maskWeights == arithmetic.maskWeights
      && batched.terms.map (·.rows) == arithmetic.terms.map (·.rows)
      && batched.terms.map (·.columns) == arithmetic.terms.map (·.columns)
  | .error _ => false

-- The constant of the bindings and the sums of their weights by column, for the small circuit
-- in a grid of 8 rows. Its first binding binds the bits 1 to 3 of the circuit, which are the
-- witness bits 10, 11 and 20, to a cell of two bits from the witness bit 4 on. Its second binds
-- the bits 6 and 7, which are the witness bits 23 and 12, to the constant 2.
#guard
  let weights := (Array.range 5).map fun k => Bitz.caseField (700 + k)
  let rows := (Array.range 8).map fun k => Bitz.caseField (800 + k)
  let weight (k : ℕ) : F128 := weights.getD k 0
  let row (k : ℕ) : F128 := rows.getD k 0
  match testPlacedCircuit with
  | some c =>
    c.boundBits == 5 && c.boundConstant weights == weight 4
      && c.boundSums (· * ·) weights rows 4
        == #[weight 0 * row 4 + weight 1 * row 5,
          weight 0 * row 2 + weight 1 * row 3 + weight 4 * row 4,
          weight 2 * row 4 + weight 3 * row 7, 0]
  | none => false

-- The batch of a claim that has a term, as the Rust's `batch` takes one: the term goes after
-- those of the arithmetic claim, with the weight of each column times `beta`, and the shorter
-- list of the masks' weights counts as zeros. The claim of a binary circuit has no term.
#guard
  let beta := Bitz.caseField 40
  let arithmetic := testArithmetic 2
  let term : Bitz.SumTerm :=
    { rows := #[Bitz.caseField 41], columns := #[Bitz.caseField 42, Bitz.caseField 43] }
  let batched := batch (· * ·) beta arithmetic
    { target := Bitz.caseField 44, terms := #[term], binary := none
      maskWeights := #[Bitz.caseField 45] }
  batched.target == arithmetic.target + beta * Bitz.caseField 44
    && batched.terms.map (·.rows) == arithmetic.terms.map (·.rows) ++ #[term.rows]
    && batched.terms.map (·.columns) == arithmetic.terms.map (·.columns)
      ++ #[#[Bitz.caseField 42 * beta, Bitz.caseField 43 * beta]]
    && batched.maskWeights
      == #[Bitz.caseField 600 + beta * Bitz.caseField 45, Bitz.caseField 601]
    && batched.binary.isNone

-- A cell may lie in two columns. With the cell of the first binding from the witness bit 7 on,
-- its two bits are the last of the first column and the first of the second.
#guard
  let weights := (Array.range 5).map fun k => Bitz.caseField (700 + k)
  let rows := (Array.range 8).map fun k => Bitz.caseField (800 + k)
  let weight (k : ℕ) : F128 := weights.getD k 0
  let row (k : ℕ) : F128 := rows.getD k 0
  match Circuit.read? ({ Circuit.testPlaced with
      bindings :=
        [{ start := 1, width := 3, bits := .cell 7 2 },
          { start := 6, width := 2, bits := .constant 2 }] }.section 0 true) with
  | some c =>
    c.boundSums (· * ·) weights rows 4
      == #[weight 0 * row 7,
        weight 0 * row 2 + weight 1 * row 3 + weight 1 * row 0 + weight 4 * row 4,
        weight 2 * row 4 + weight 3 * row 7, 0]
  | none => false

-- The stage that takes the answers of an earlier run leaves the same packed claim, and asks
-- the circuit nothing new.
#guard
  let setup := testSetup testPlacedCircuit
  let stage (answer : Query → F128) : Except Refusal Output :=
    (run F128.mulFast setup answer (Vector.replicate 6 0) true
      { testProof with opening := testStream } (Vector.replicate 32 0)
      (testArithmetic 8)).runTables testTables
  match stage (setup.answers Circuit.answer) with
  | .ok first =>
    match stage (answerOr first.asked fun _ => 0) with
    | .ok second =>
      second.packed.weights == first.packed.weights && second.packed.target == first.packed.target
        && second.asked == first.asked
    | .error _ => false
  | .error _ => false

/-- The verifier at the end of its sixth stage, on a proof that the masked Pallas reduction
took. -/
structure Run where
  /-- The verifier through its fifth stage. -/
  through : Bitz.Run
  /-- What the sixth stage left, or where it was refused. It is `none` if the BitZ reduction was
  refused or not reached, or if the key has no setup for the stage. -/
  switch : Option (Except Refusal Output)

end PQZcash.Hinoki.RingSwitch

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **What the sixth stage takes from a key**: the grid and the masks of the layout of the BitZ
reduction, and the binary circuit, found in its bytes. It is `none` if the key has no layout, or
if its binary circuit does not read (`RingSwitch.Circuit.read?`). -/
def Key.ringSwitchSetup? (key : Key) : Option RingSwitch.Setup :=
  key.bitz?.bind fun layout =>
    match key.relation.binary with
    | none =>
      some { grid := layout.grid, masks := BinaryMasks.ofLayout layout none, circuit := none }
    | some binary =>
      (RingSwitch.Circuit.read? binary).map fun c =>
        { grid := layout.grid
          masks := BinaryMasks.ofLayout layout key.relation.binaryArity
          circuit := some c }

/-- **The binary circuit and the ring switch for a key** (`verify_opening`, to `PackedClaim`),
from what the BitZ reduction left, with the function `answer` for the binary circuit. The result
is `none` if the key has no setup for the stage. If not, it is what the stage leaves, or where
it was refused. -/
def Key.ringSwitchUsing (key : Key)
    (answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128) (reduction : Bitz.Reduction)
    (proof : Proof) : Blake3Comp (Option (Except RingSwitch.Refusal RingSwitch.Output)) :=
  match key.ringSwitchSetup? with
  | none => Pure.pure none
  | some setup =>
    RingSwitch.run Fields.F128.mulFast setup (setup.answers answer) key.frame
        key.relation.compactWork proof reduction.exchange.context reduction.claim >>= fun result =>
      Pure.pure (some result)

/-- **The binary circuit and the ring switch for a key**: with the verifier's passes over the
binary circuit, `RingSwitch.Circuit.answer`. -/
def Key.ringSwitch (key : Key) (reduction : Bitz.Reduction) (proof : Proof) :
    Blake3Comp (Option (Except RingSwitch.Refusal RingSwitch.Output)) :=
  key.ringSwitchUsing RingSwitch.Circuit.answer reduction proof

/-- **The verifier through the ring switch, on the bytes of a proof**, with the function
`claimOf` for the claim of the BitZ reduction and the function `answer` for the binary circuit:
the verifier through the BitZ reduction (`Key.bitzOfBytesUsing`), and then the stage on what the
reduction left. The result is `none` if a stage before the masked Pallas reduction refuses, and
the state of the exchange where that reduction was refused if it was. If not, it is what the
stages leave, where a stage from the bit sumcheck on may have been refused. -/
def Key.ringSwitchOfBytesUsing (key : Key)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim)
    (answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange RingSwitch.Run)) :=
  key.bitzOfBytesUsing claimOf publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.reduction with
      | some (.ok reduction) =>
        key.ringSwitchUsing answer reduction through.through.proof >>= fun switch =>
          Pure.pure (some (.ok { through := through, switch := switch }))
      | _ => Pure.pure (some (.ok { through := through, switch := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier through the ring switch, on the bytes of a proof**: with the verifier's claim
of the BitZ reduction and its passes over the binary circuit. -/
def Key.ringSwitchOfBytes (key : Key) (publicInputs : List (List CompElliptic.Fields.Pasta.Fp))
    (bytes : List UInt8) : Blake3Comp (Option (Except Pallas.Exchange RingSwitch.Run)) :=
  key.ringSwitchOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer publicInputs bytes

/-! ## What the stage for a key leaves -/

/-- A layout that the widening of a grid returns fits its grid. -/
theorem BitzLayout.fits_of_widen {witnessBits : ℕ} {pallas : PallasLayout} {columnBits : ℕ}
    {arithmeticBits : Option ℕ} {fuel : ℕ} {grid : Grid} {layout : BitzLayout}
    (h : BitzLayout.widen witnessBits pallas columnBits arithmeticBits fuel grid = some layout) :
    layout.fits = true := by
  induction fuel generalizing grid with
  | zero => exact absurd h (by simp [BitzLayout.widen])
  | succ fuel ih =>
    rw [BitzLayout.widen] at h
    dsimp only at h
    split at h
    · rename_i hfits
      rw [Option.some.injEq] at h
      rw [← h]
      exact hfits
    · split at h
      · exact ih h
      · exact absurd h (by simp)

/-- The witness and the pads of the layout of a key are within the words of its grid. -/
theorem Key.endWord_le_of_bitz? {key : Key} {layout : BitzLayout} (h : key.bitz? = some layout) :
    layout.endWord ≤ 2 ^ layout.grid.logWords := by
  unfold Key.bitz? at h
  dsimp only at h
  split at h
  · obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨grid, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    have hfits := BitzLayout.fits_of_widen h
    simp only [BitzLayout.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
    exact hfits.2
  · exact absurd h (by simp)

/-- What the sixth stage takes from a key is of the key's layout: its grid, and the masks that
the layout gives with the binary circuit's sumcheck. -/
theorem Key.of_ringSwitchSetup? {key : Key} {setup : RingSwitch.Setup}
    (h : key.ringSwitchSetup? = some setup) :
    ∃ layout, key.bitz? = some layout ∧ setup.grid = layout.grid
      ∧ setup.masks = BinaryMasks.ofLayout layout key.relation.binaryArity := by
  unfold Key.ringSwitchSetup? at h
  obtain ⟨layout, hlayout, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨layout, hlayout, ?_⟩
  split at h
  · rename_i hbinary
    rw [Option.some.injEq] at h
    rw [← h, Relation.binaryArity, hbinary]
    exact ⟨rfl, rfl⟩
  · obtain ⟨c, -, h⟩ := Option.map_eq_some_iff.mp h
    rw [← h]
    exact ⟨rfl, rfl⟩

/-- What `ringSwitchUsing` computes, against fixed oracles, for a key with a setup: the stage,
with the answers of the setup's circuit. -/
theorem Key.runTables_ringSwitchUsing (O : blake3.Tables) {key : Key} {setup : RingSwitch.Setup}
    (hsetup : key.ringSwitchSetup? = some setup)
    (answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128) (reduction : Bitz.Reduction)
    (proof : Proof) :
    (key.ringSwitchUsing answer reduction proof).runTables O
      = some ((RingSwitch.run Fields.F128.mulFast setup (setup.answers answer) key.frame
        key.relation.compactWork proof reduction.exchange.context
        reduction.claim).runTables O) := by
  unfold Key.ringSwitchUsing
  rw [hsetup]
  dsimp only
  rw [runTables_bind, runTables_pure]

/-- **What an accepted stage for a key leaves**: what `RingSwitch.Left` says, for what the stage
takes from the key and the answers of the key's binary circuit. -/
theorem Key.of_ringSwitchUsing {O : blake3.Tables} {key : Key}
    {answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128} {reduction : Bitz.Reduction}
    {proof : Proof} {output : RingSwitch.Output}
    (h : (key.ringSwitchUsing answer reduction proof).runTables O = some (.ok output)) :
    ∃ setup, key.ringSwitchSetup? = some setup
      ∧ RingSwitch.Left setup (setup.answers answer) output := by
  cases hsetup : key.ringSwitchSetup? with
  | none =>
    unfold Key.ringSwitchUsing at h
    rw [hsetup] at h
    exact absurd h (by simp [runTables_pure])
  | some setup =>
    rw [Key.runTables_ringSwitchUsing O hsetup, Option.some.injEq] at h
    exact ⟨setup, rfl, RingSwitch.of_run h⟩

/-- **The packed claim of an accepted stage has a weight for each word of the witness and its
masks**: the number that the key's layouts give (`Key.dataWords?`), which the policy of the
opening is for. -/
theorem Key.dataWords?_of_ringSwitchUsing {O : blake3.Tables} {key : Key}
    {answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128} {reduction : Bitz.Reduction}
    {proof : Proof} {output : RingSwitch.Output}
    (h : (key.ringSwitchUsing answer reduction proof).runTables O = some (.ok output)) :
    key.dataWords? = some output.packed.weights.size := by
  obtain ⟨setup, hsetup, hleft⟩ := Key.of_ringSwitchUsing h
  obtain ⟨layout, hlayout, hgrid, hmasks⟩ := Key.of_ringSwitchSetup? hsetup
  have hfits := Key.endWord_le_of_bitz? hlayout
  rw [Key.dataWords?, Key.masks?, hlayout, Option.map_some, Option.map_some, hleft.weights_size,
    hmasks, hgrid]
  simp only [BinaryMasks.committedWords, BinaryMasks.ofLayout, ringSwitchMaskWords, Grid.logWords,
    Option.some.injEq] at hfits ⊢
  omega

/-- **A run of the stage with values that were taken before is the verifier's run.** If each
known value is the answer of the key's binary circuit to its question, the stage that takes them
is the stage. -/
theorem Key.ringSwitchUsing_answerWith (key : Key) {known : List RingSwitch.Answer}
    (h : ∀ setup c, key.ringSwitchSetup? = some setup → setup.circuit = some c →
      ∀ found ∈ known, found.value = c.answer found.query) :
    key.ringSwitchUsing (RingSwitch.Circuit.answerWith known) = key.ringSwitch := by
  funext reduction proof
  unfold Key.ringSwitch Key.ringSwitchUsing
  cases hsetup : key.ringSwitchSetup? with
  | none => rfl
  | some setup =>
    have hanswers : setup.answers (RingSwitch.Circuit.answerWith known)
        = setup.answers RingSwitch.Circuit.answer := by
      unfold RingSwitch.Setup.answers
      cases hcircuit : setup.circuit with
      | none => rfl
      | some c => exact RingSwitch.Circuit.answerWith_eq (h setup c hsetup hcircuit)
    dsimp only
    rw [hanswers]

/-- What `ringSwitchOfBytes` computes, against fixed oracles: the verifier through the BitZ
reduction, and then the stage on what the reduction left. -/
theorem Key.runTables_ringSwitchOfBytes (O : blake3.Tables) (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    (key.ringSwitchOfBytes publicInputs bytes).runTables O
      = ((key.bitzOfBytes publicInputs bytes).runTables O).map fun result =>
        result.map fun through =>
          { through := through
            switch :=
              match through.reduction with
              | some (.ok reduction) =>
                (key.ringSwitch reduction through.through.proof).runTables O
              | _ => none } := by
  unfold Key.ringSwitchOfBytes Key.ringSwitchOfBytesUsing
  rw [runTables_bind]
  have hbitz : (key.bitzOfBytesUsing Bitz.claimOf publicInputs bytes).runTables O
      = (key.bitzOfBytes publicInputs bytes).runTables O := rfl
  rw [hbitz]
  cases (key.bitzOfBytes publicInputs bytes).runTables O with
  | none => rfl
  | some result =>
    cases result with
    | error exchange => rfl
    | ok through =>
      cases hreduction : through.reduction with
      | none =>
        simp only [hreduction, Option.map_some, Except.map]
        rfl
      | some reduction =>
        cases reduction with
        | error refusal =>
          simp only [hreduction, Option.map_some, Except.map]
          rfl
        | ok reduction =>
          simp only [hreduction, Option.map_some, Except.map]
          show ((key.ringSwitch reduction through.through.proof >>= fun switch =>
            Pure.pure (some (Except.ok
              ({ through := through, switch := switch } : RingSwitch.Run)))) :
              Blake3Comp (Option (Except Pallas.Exchange RingSwitch.Run))).runTables O = _
          rw [runTables_bind, runTables_pure]

end PQZcash.Hinoki

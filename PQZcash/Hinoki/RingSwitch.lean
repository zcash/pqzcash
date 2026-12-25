import PQZcash.Hinoki.Bitz
import PQZcash.Hinoki.RingSwitch.Trace

/-!
# The binary circuit and the ring switch: what goes through the transcript

The sixth stage of Hinoki's verifier takes the claim of the BitZ reduction, which is about a
weighted sum of the bits of the committed message, and leaves a claim about an inner product
with its words of 128 bits, which BEEP opens. On the way it checks the binary circuit: a sumcheck
over the products of the circuit's gates leaves a second claim about the bits, and the two are
batched. This file has what goes through the stage's transcript: the messages that the verifier
reads from the opening stream, in order, and the challenges that it samples. What it computes
with them is in `PQZcash/Hinoki/RingSwitch/Claim.lean`, which also puts the parts in their
order, since two of the messages that the transcript absorbs are computed.

The specification is `writeups/PIOP.md` of halo2. Under "Masked ring switch and trace packing":

* "The opening stream has the third transcript, with the domain `Halo2 BitZ ring switch v1`. It
  absorbs the same header as the reduction transcript, then the whole reduction stream as one
  message. It uses the same challenge blocks, work check, and nonce width."
* "When the circuit has binary gates, the binary hash sumcheck runs first, followed by the scalar
  that batches it with the arithmetic claim. Each round of the binary opening sumcheck sends two
  masked coefficients and samples one scalar. The prover then sends the 128 trace-zero values,
  and the verifier rejects any value whose trace is not zero. A block of 128 challenges gives the
  batch weights. The prover sends the blinded combination, and one more scalar follows."
* "The verifier then samples a 32-byte context from this transcript for BEEP. The rest of the
  opening stream is the BEEP proof."

And under "Binary hash checks":

* "The binary hash sumcheck runs in the ring switch transcript, after the tag
  `masked binary gate sumcheck v1`." "A circuit with more than one gate first samples a challenge
  block that batches the gates."
* "The sumcheck sends a masked linear term, then two masked coefficients for each round, and
  samples one scalar per round. The product check sends two masked children, samples a sacrifice
  challenge `τ`, and sends two differences. The verifier rejects `τ = 0`. One more scalar
  combines the children with the linear term, and a final block of four challenges batches the
  mask checks."
* "For the separated cell bindings the transcript absorbs the tag
  `Halo2 BitZ binary cell bindings v1` and samples a 32-byte seed. Keyed BLAKE3 expands the seed
  into one 16-byte weight for each bound bit. To batch the binary claim with the arithmetic
  claim, the transcript absorbs the arithmetic target and the binary target, then samples one
  scalar. Neither step has a work check."

It does not give the numbers of the rounds. Those follow the Rust, under
`halo2_proofs/src/plonk/hinoki/`: the gates are batched by a block of `arity gates` challenges,
the sumcheck over the products has `arity products` rounds, and the opening's sumcheck has a
round for each bit of an address in the witness grid.

| Here | The Rust |
| --- | --- |
| `start` | `exchange` and `verify_opening` in `pcs/mod.rs` |
| `binaryExchange` | `masked_circuit` in `proof/reductions/binary_sumcheck.rs`, to `finish` |
| `bindingExchange` | `BindingWeights::new` and `apply` |
| `batchExchange` | `batch` in `pcs/mod.rs` |
| `traceExchange` | `reduce` in `pcs/ring_switch/trace_packing.rs` |
| `sampleContext` | `Exchange::context` in `pcs/mod.rs` |

The messages and the challenge blocks are those of the BitZ reduction (`Bitz.field`,
`Bitz.challenge`), and the sumcheck over the products ends as a layer of the product tree does
(`Bitz.layer`): two masked children, a sacrifice, and a challenge that joins them.

## One difference, and a test of counts

The Rust expands the seed of the binding weights twice: when it takes the constant of the
bindings, and again when it takes the value of their weights. The stream is a function of the
seed, so `bindingExchange` reads the weights once, and both uses take them from there.

The Rust also tests, before the last block of the sumcheck over the products, that it read all
the masks of the rounds that the layout has and made four checks. Both hold of what
`binaryExchange` reads (`masks_of_binaryExchange`), so there is no such test here.

## What is proved

What an accepted exchange read is as long as it has to be: the block that batches the gates, the
rounds of the sumcheck over the products, the four challenges of its checks, the weights of the
bound bits, and the 128 values and 128 challenges of the trace packing. The sacrifice challenge
is not zero, and each of the 128 values has the trace zero (`of_binaryExchange`,
`of_bindingExchange`, `of_traceExchange`).

## What is checked

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the stage for the Recovery key on every recorded
run that got to it, with BLAKE3 for the oracles, and compares every byte that the transcript
hashed with the run (`Capture.ringSwitchMatches` in `PQZcash/Hinoki/Capture/RingSwitch.lean`).
`§ Small cases` has the kernel check the parts of the exchange against oracles that answer with
fixed bytes: what each reads, and what it refuses.
-/

namespace PQZcash.Hinoki.RingSwitch

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (refuse)
open Bitz (Exchange)

/-- The 16 bytes of an element of the field with `2 ^ 128` elements, least significant first
(`F128::to_bytes`). -/
def fieldBytes (x : F128) : List UInt8 := toListLE 16 x.toBitVec.toNat

/-! ## The parts of the exchange -/

/-- Absorb a message that the verifier has: a tag, or a value that it computed. -/
def absorb (message : List UInt8) : Bitz.Step Unit :=
  modify fun e => { e with transcript := e.transcript.absorb message }

/-- Sample 32 bytes, with no proof of work. -/
def sampleContext : Bitz.Step (Vector UInt8 32) :=
  get >>= fun e =>
    (e.transcript.sample 32 : Blake3Comp _) >>= fun (bytes, sampled) =>
      set { e with transcript := sampled } >>= fun _ => Pure.pure bytes

/-- **The exchange at the start of the stage** (`exchange` and `verify_opening`): the ring
switch's transcript, which has absorbed the header of the reduction's transcript and then the
proof's whole reduction stream, on the proof's opening stream. -/
def start (context : Vector UInt8 32) (proof : Proof) (grid : Grid) (frame : Vector UInt8 6)
    (compactWork : Bool) : Exchange where
  transcript :=
    ((Transcript.new .ringSwitch).absorbAll
      (Bitz.header context proof grid frame compactWork)).absorb proof.reduction
  bytes := proof.opening
  compactWork := compactWork

/-- What the verifier reads and samples in the sumcheck over the products of the binary
circuit. -/
structure BinaryMessages where
  /-- The point that batches the gates: a challenge for each bit of the index of a gate. -/
  point : List F128
  /-- The masked linear term. -/
  linear : F128
  /-- The rounds, whose two masked fields are the constant and the leading coefficient of the
  round's polynomial, and the end of the sumcheck: the two masked children, the sacrifice, and
  the challenge that joins the children to the linear term. -/
  layer : Bitz.Layer
  /-- The four challenges that batch the checks of the masks. -/
  batch : List F128
  deriving DecidableEq

/-- **The sumcheck over the products of the binary circuit, as it goes through the transcript**
(`masked_circuit`), for a circuit of `gates` gates of which `products` have a product. The
transcript absorbs a tag. A block of challenges batches the gates, and is empty for a circuit of
one gate. The masked linear term is read, and then the rounds, the two masked children and the
sacrifice, which is refused if its challenge is zero, and the challenge that joins the children
(`Bitz.layer`). A block of four challenges batches the checks of the masks. -/
def binaryExchange (gates products : ℕ) : Bitz.Step BinaryMessages :=
  absorb "masked binary gate sumcheck v1".toUTF8.toList >>= fun _ =>
    Bitz.challenge (arity gates) >>= fun point =>
      Bitz.field >>= fun linear =>
        Bitz.layer (arity products) >>= fun layer =>
          Bitz.challenge 4 >>= fun batch =>
            Pure.pure { point := point, linear := linear, layer := layer, batch := batch }

/-- The weights of `count` more bound bits, from the weight `index` of the keyed expansion of
`seed` on, after those found. -/
def weightsFrom (seed : Digest) : ℕ → ℕ → Array F128 → Blake3Comp (Array F128)
  | 0, _, found => Pure.pure found
  | count + 1, index, found =>
    bindingWeightBytes seed index >>= fun bytes =>
      weightsFrom seed count (index + 1) (found.push (Bitz.fieldOfBytes bytes.toList))

/-- The weights of the bound bits (`BindingWeights`): the seed that the transcript sampled, and
the weights that it expands to. -/
structure Bindings where
  /-- The seed. -/
  seed : Vector UInt8 32
  /-- The weight of each bound bit, in the order of the bindings. -/
  weights : Array F128

/-- **The weights of the bound bits** (`BindingWeights::new` and `apply`), for `count` bound
bits. The transcript absorbs a tag and samples a seed of 32 bytes, with no proof of work. The
keyed mode of BLAKE3 expands the seed into 16 bytes for each bound bit, which are its weight. -/
def bindingExchange (count : ℕ) : Bitz.Step Bindings :=
  absorb "Halo2 BitZ binary cell bindings v1".toUTF8.toList >>= fun _ =>
    sampleContext >>= fun seed =>
      (weightsFrom seed count 0 (Array.mkEmpty count) : Blake3Comp _) >>= fun weights =>
        Pure.pure { seed := seed, weights := weights }

/-- **The challenge that batches the two claims** (`batch`): the transcript absorbs the target of
the arithmetic claim and the target of the binary claim, and samples one field element, with no
proof of work. -/
def batchExchange (arithmetic binary : F128) : Bitz.Step F128 :=
  absorb (fieldBytes arithmetic) >>= fun _ =>
    absorb (fieldBytes binary) >>= fun _ =>
      Bitz.fields 1 >>= fun sampled => Pure.pure (sampled.headD 0)

/-- Read `count` field elements, each of which has to pass the test of its trace: one that does
not is refused after the transcript has absorbed it. -/
def traceValues : ℕ → Bitz.Step (List F128)
  | 0 => Pure.pure []
  | count + 1 =>
    Bitz.field >>= fun value =>
      if traceZero value then traceValues count >>= fun rest => Pure.pure (value :: rest)
      else refuse

/-- What the verifier reads and samples in the trace packing. -/
structure TraceMessages where
  /-- The 128 values, each of trace zero. -/
  values : List F128
  /-- The 128 challenges that batch them. -/
  delta : List F128
  /-- The blinded combination of the seeds. -/
  blinded : F128
  /-- The challenge that joins the two checks. -/
  eta : F128
  deriving DecidableEq

/-- **The trace packing, as it goes through the transcript** (`reduce` in `trace_packing.rs`):
128 values, each refused unless its trace is zero, a block of 128 challenges, the blinded
combination, and one more challenge. -/
def traceExchange : Bitz.Step TraceMessages :=
  traceValues 128 >>= fun values =>
    Bitz.challenge 128 >>= fun delta =>
      Bitz.field >>= fun blinded =>
        Bitz.scalar >>= fun eta =>
          Pure.pure { values := values, delta := delta, blinded := blinded, eta := eta }

/-! ## What an accepted exchange read -/

/-- A step that only changes the state accepts, with the new state. -/
theorem result_modify {σ : Type} (f : σ → σ) (O : blake3.Tables) (s : σ) :
    (modify f : Hinoki.Step σ Unit).result O s = .ok ((), f s) := rfl

/-- A step that stops at a state is refused with that state. -/
theorem result_throw {σ α : Type} (stopped : σ) (O : blake3.Tables) (s : σ) :
    (throw stopped : Hinoki.Step σ α).result O s = .error stopped := rfl

/-- Sampled field elements are as many as were asked for. -/
theorem length_of_fields {O : blake3.Tables} {count : ℕ} {e last : Exchange}
    {sampled : List F128} (h : (Bitz.fields count).result O e = .ok (sampled, last)) :
    sampled.length = count := by
  induction count generalizing e sampled last with
  | zero =>
    rw [Bitz.fields, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ count ih =>
    rw [Bitz.fields] at h
    obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨⟨bytes, drawn⟩, state, -, h⟩ := Step.of_result_bind h
    dsimp only at h
    obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, ih hrest]

/-- A block of challenges is as long as was asked for. -/
theorem length_of_challenge {O : blake3.Tables} {coordinates : ℕ} {e last : Exchange}
    {block : List F128} (h : (Bitz.challenge coordinates).result O e = .ok (block, last)) :
    block.length = coordinates := by
  unfold Bitz.challenge at h
  split at h
  · rename_i hzero
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, hzero]
    rfl
  · obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    split at h
    · obtain ⟨checked, state, -, h⟩ := Step.of_result_bind h
      split at h
      · obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
        exact length_of_fields h
      · rw [result_throw] at h
        exact absurd h (by simp)
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)

/-- Rounds that were read are as many as were asked for. -/
theorem length_of_rounds {O : blake3.Tables} {count : ℕ} {e last : Exchange}
    {rounds : List Bitz.Round} (h : (Bitz.rounds count).result O e = .ok (rounds, last)) :
    rounds.length = count := by
  induction count generalizing e rounds last with
  | zero =>
    rw [Bitz.rounds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ count ih =>
    rw [Bitz.rounds] at h
    obtain ⟨first, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, ih hrest]

/-- An accepted layer has as many rounds as were asked for, and its sacrifice challenge is not
zero. -/
theorem of_layer {O : blake3.Tables} {count : ℕ} {e last : Exchange} {layer : Bitz.Layer}
    (h : (Bitz.layer count).result O e = .ok (layer, last)) :
    layer.rounds.length = count ∧ layer.tau ≠ 0 := by
  unfold Bitz.layer at h
  obtain ⟨rounds, state, hrounds, h⟩ := Step.of_result_bind h
  obtain ⟨left, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨right, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨tau, state, -, h⟩ := Step.of_result_bind h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · rename_i htau
    obtain ⟨first, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨second, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨join, state, -, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ⟨length_of_rounds hrounds, htau⟩

/-- **What an accepted sumcheck over the products read**, for a circuit of `gates` gates of which
`products` have a product. -/
structure BinaryRead (gates products : ℕ) (m : BinaryMessages) : Prop where
  /-- The point that batches the gates has a coordinate for each bit of the index of a gate. -/
  point_length : m.point.length = arity gates
  /-- There is a round for each bit of the index of a product. -/
  rounds_length : m.layer.rounds.length = arity products
  /-- The sacrifice challenge is not zero. -/
  tau_ne_zero : m.layer.tau ≠ 0
  /-- Four challenges batch the checks of the masks. -/
  batch_length : m.batch.length = 4

/-- **What an accepted sumcheck over the products read**: a point with a coordinate for each
bit of the index of a gate, a round for each bit of the index of a product, a sacrifice challenge
that is not zero, and four challenges for the checks of the masks. -/
theorem of_binaryExchange {O : blake3.Tables} {gates products : ℕ} {e last : Exchange}
    {m : BinaryMessages} (h : (binaryExchange gates products).result O e = .ok (m, last)) :
    BinaryRead gates products m := by
  unfold binaryExchange at h
  obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨point, state, hpoint, h⟩ := Step.of_result_bind h
  obtain ⟨linear, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨layer, state, hlayer, h⟩ := Step.of_result_bind h
  obtain ⟨batch, state, hbatch, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact
    { point_length := length_of_challenge hpoint
      rounds_length := (of_layer hlayer).1
      tau_ne_zero := (of_layer hlayer).2
      batch_length := length_of_challenge hbatch }

/-- **The sumcheck over the products reads the masks that the layout counts**: a mask for the
linear term and two for each round are the masks of the rounds that the layout has, and the
layout has one layer, which has the four checks. The Rust tests both counts before it batches
the checks (`State::finish`). With what `binaryExchange` reads, the test never refuses, so the
exchange does not make it. -/
theorem masks_of_binaryExchange {O : blake3.Tables} {gates products : ℕ} {e last : Exchange}
    {m : BinaryMessages} (h : (binaryExchange gates products).result O e = .ok (m, last)) :
    1 + 2 * m.layer.rounds.length = (MaskLayout.forCircuit (arity products)).roundWords
      ∧ (MaskLayout.forCircuit (arity products)).layers = 1 := by
  rw [(of_binaryExchange h).rounds_length]
  exact ⟨rfl, rfl⟩

/-- The weights that are read are as many more as were asked for. -/
theorem size_weightsFrom (O : blake3.Tables) (seed : Digest) (count index : ℕ)
    (found : Array F128) :
    ((weightsFrom seed count index found).runTables O).size = found.size + count := by
  induction count generalizing index found with
  | zero => rfl
  | succ count ih =>
    rw [weightsFrom, runTables_bind, ih, Array.size_push]
    omega

/-- A computation that only asks the oracles leaves the state as it is. -/
theorem result_lift {σ α : Type} (ask : Blake3Comp α) (O : blake3.Tables) (s : σ) :
    (liftM ask : Hinoki.Step σ α).result O s = .ok (ask.runTables O, s) := by
  show (((Except.ok <$> ask : Blake3Comp (Except σ α)) >>= ExceptT.bindCont fun a =>
    (Pure.pure (a, s) : ExceptT σ Blake3Comp (α × σ))) : Blake3Comp _).runTables O = _
  have hmap : (Except.ok <$> ask : Blake3Comp (Except σ α)).runTables O
      = .ok (ask.runTables O) := by
    show (ask >>= fun a => Pure.pure (Except.ok a)).runTables O = _
    rw [runTables_bind, runTables_pure]
  rw [runTables_bind, hmap]
  rfl

/-- **The weights of the bound bits are as many as the bound bits.** -/
theorem of_bindingExchange {O : blake3.Tables} {count : ℕ} {e last : Exchange}
    {bindings : Bindings} (h : (bindingExchange count).result O e = .ok (bindings, last)) :
    bindings.weights.size = count := by
  unfold bindingExchange at h
  obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨seed, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨weights, state, hweights, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hweights
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1, ← hweights.1, size_weightsFrom]
  simp

/-- Values of the trace packing that were read are as many as were asked for, and each passes
the test of its trace. -/
theorem of_traceValues {O : blake3.Tables} {count : ℕ} {e last : Exchange} {values : List F128}
    (h : (traceValues count).result O e = .ok (values, last)) :
    values.length = count ∧ ∀ value ∈ values, traceZero value = true := by
  induction count generalizing e values last with
  | zero =>
    rw [traceValues, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  | succ count ih =>
    rw [traceValues] at h
    obtain ⟨value, state, -, h⟩ := Step.of_result_bind h
    split at h
    · rename_i hzero
      obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hlength, hall⟩ := ih hrest
      rw [← h.1]
      refine ⟨by simp [hlength], fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hzero
      · exact hall v hv
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)

/-- **What an accepted trace packing read.** -/
structure TraceRead (m : TraceMessages) : Prop where
  /-- There are 128 values. -/
  values_length : m.values.length = 128
  /-- Each value has the trace zero. -/
  values_trace : ∀ value ∈ m.values, trace value = 0
  /-- There are 128 challenges. -/
  delta_length : m.delta.length = 128

/-- **What an accepted trace packing read**: 128 values, each of trace zero, and 128
challenges. -/
theorem of_traceExchange {O : blake3.Tables} {e last : Exchange} {m : TraceMessages}
    (h : traceExchange.result O e = .ok (m, last)) : TraceRead m := by
  unfold traceExchange at h
  obtain ⟨values, state, hvalues, h⟩ := Step.of_result_bind h
  obtain ⟨delta, state, hdelta, h⟩ := Step.of_result_bind h
  obtain ⟨blinded, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨eta, state, -, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact
    { values_length := (of_traceValues hvalues).1
      values_trace := fun value hvalue =>
        (traceZero_iff value).mp ((of_traceValues hvalues).2 value hvalue)
      delta_length := length_of_challenge hdelta }

/-! ## Small cases

The parts of the exchange against oracles that answer with fixed bytes
(`Bitz.testTables`, which accepts every proof of work, and `Pallas.testTables`, whose work
hashes have 7 leading zero bits). The kernel checks them. -/

/-- A part of the exchange from a new transcript of the ring switch, on a stream with compact
nonces: the number of steps of its transcript, the bytes that are left of the stream, and
whether it was refused. -/
def testStep {α : Type} (step : Bitz.Step α) (O : blake3.Tables) (stream : List UInt8) :
    Bitz.TestOutcome :=
  match step.result O
      { transcript := Transcript.new .ringSwitch, bytes := stream, compactWork := true } with
  | .ok (_, last) =>
    { steps := last.transcript.history.length, left := last.bytes.length, refused := false }
  | .error stopped =>
    { steps := stopped.transcript.history.length, left := stopped.bytes.length, refused := true }

/-- **The sumcheck over the products of a circuit of 5 gates, of which 3 have a product.** The
gates are batched by a block of 3 challenges, and the sumcheck has 2 rounds. Against oracles that
answer with ones, the exchange uses up a stream of 156 bytes in 27 steps of its transcript: the
tag, 4 for the block, the linear term, 4 for each round, the two children, 2 for the sacrifice
challenge, the two differences, 2 for the challenge that joins the children, and 5 for the last
block. With a byte less it is refused, and with a byte more the byte is left. Against oracles
that answer with zeros, the sacrifice challenge is zero, and the exchange is refused there, with
the two differences and two nonces still in the stream. -/
example :
    testStep (binaryExchange 5 3) (Bitz.testTables [] 1) (List.replicate 156 0)
        = { steps := 27, left := 0, refused := false }
      ∧ (testStep (binaryExchange 5 3) (Bitz.testTables [] 1) (List.replicate 155 0)).refused
        = true
      ∧ testStep (binaryExchange 5 3) (Bitz.testTables [] 1) (List.replicate 157 0)
        = { steps := 27, left := 1, refused := false }
      ∧ testStep (binaryExchange 5 3) (Bitz.testTables [] 0) (List.replicate 156 0)
        = { steps := 18, left := 36, refused := true } := by
  decide +kernel

/-- A circuit of one gate has no block that batches its gates, and no nonce for it: with no
product either, the exchange reads the linear term, the two children, the sacrifice and the
last block, 86 bytes in 15 steps. -/
example :
    testStep (binaryExchange 1 0) (Bitz.testTables [] 1) (List.replicate 86 0)
      = { steps := 15, left := 0, refused := false } := by
  decide +kernel

/-- The weights of the bound bits, the challenge that batches the claims, or a refusal. -/
def testResult {α : Type} (step : Bitz.Step α) (O : blake3.Tables) : Option α :=
  match step.result O
      { transcript := Transcript.new .ringSwitch, bytes := [], compactWork := true } with
  | .ok (value, _) => some value
  | .error _ => none

/-- The weights of 5 bound bits: the transcript absorbs the tag and samples the seed, and each
weight is 16 bytes of the keyed stream, which here are ones. The stream of the proof is not
read. -/
example :
    testStep (bindingExchange 5) (Pallas.testTables 1) [7]
        = { steps := 2, left := 1, refused := false }
      ∧ (testResult (bindingExchange 5) (Pallas.testTables 1)).map (·.weights.toList)
        = some (List.replicate 5 (Bitz.fieldOfBytes (List.replicate 16 1))) := by
  decide +kernel

/-- The batch absorbs the two targets and samples the challenge, in three steps, with no proof
of work and nothing read from the stream. -/
example :
    testStep (batchExchange 3 5) (Pallas.testTables 1) [7]
        = { steps := 3, left := 1, refused := false }
      ∧ testResult (batchExchange 3 5) (Pallas.testTables 1)
        = some (Bitz.fieldOfBytes (List.replicate 16 1)) := by
  decide +kernel

/-- The test of the trace: `X ^ 121`, `X ^ 127` and 1 plus either have the trace 1, and zero, 1,
`X ^ 120` and `X ^ 121 + X ^ 127` have the trace 0. -/
example :
    [2 ^ 121, 2 ^ 127, 2 ^ 121 + 1, 2 ^ 127 + 1].all (fun bits => !traceZero (element bits)) = true
      ∧ [0, 1, 2 ^ 120, 2 ^ 121 + 2 ^ 127].all (fun bits => traceZero (element bits)) = true := by
  decide +kernel

/-- A value whose trace is not zero is refused after the transcript has absorbed it: the second
of three values has its top bit set, so two messages are absorbed and the third value is left.
With the bit `X ^ 121` set as well its trace is zero, and the three values are read. -/
example :
    testStep (traceValues 3) (Bitz.testTables [] 0)
        (List.replicate 16 0 ++ List.replicate 15 0 ++ [0x80] ++ List.replicate 16 0)
        = { steps := 2, left := 16, refused := true }
      ∧ testStep (traceValues 3) (Bitz.testTables [] 0)
        (List.replicate 16 0 ++ List.replicate 15 0 ++ [0x82] ++ List.replicate 16 0)
        = { steps := 3, left := 0, refused := false } := by
  decide +kernel

/-- **The trace packing.** Against oracles that take every proof of work, the exchange uses up
128 values, a nonce, the blinded combination and a nonce, 2,068 bytes, in 260 steps: the values,
129 for the block of challenges, the combination, and 2 for the last challenge. The block of 128
challenges carries 9 bits of work. Against oracles whose work hashes have 7 leading zero bits it
is refused, after the values and with its nonce read. -/
example :
    testStep traceExchange (Bitz.testTables [] 1) (List.replicate 2068 0)
        = { steps := 260, left := 0, refused := false }
      ∧ testStep traceExchange (Pallas.testTables 1) (List.replicate 2068 0)
        = { steps := 128, left := 18, refused := true } := by
  decide +kernel

end PQZcash.Hinoki.RingSwitch

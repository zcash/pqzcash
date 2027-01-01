module

public import PQZcash.Hinoki.Soundness.Pallas

@[expose] public section

/-!
# Completeness of the steps of the masked Pallas reduction

The masked Pallas reduction (`Pallas.reduce`, `Key.pallasReduction`) is a sequence of steps over
the exchange `Pallas.Exchange`: reads of masked messages, challenges, proofs of work, products of
forms with multiplication triples, and sacrifices of triples. This file proves, for each of the
steps that read the proof, that it accepts what an honest prover sends, and that every form that
it adds to those that have to be zero is zero at the prover's pads.

An honest prover holds the pads, which the committed message carries. It sends a value masked by
a pad as the value plus the pad (`Affine.masked`). For a product of two forms it sends each form
masked by a pad of a triple whose third pad is the product of the first two, and for a sacrifice
it sends the two differences that the sacrifice's forms ask for (`sacrificeValues`).

## What is proved

* `read_complete`, `maskAt_complete`: a message is read back from its encoding, and the
  transcript absorbs the encoding.
* `challenge_complete`, `grind_complete`: a challenge is the transcript's sample, and after a
  nonce that passes the proof of work, a challenge follows.
* `result_constrainAll`: adding forms one after another appends them.
* `maskedProduct_complete`: the product of two forms accepts the two honest masked operands, its
  two forms are zero at the pads, and its result is the product of the forms if the triple is
  right (`Pallas.eval_productForm`).
* `sacrifice_complete`: a sacrifice accepts the two honest differences for a challenge that is
  not zero, and its three forms are zero at the pads if both triples are right.
* `message_complete`: a message of the gate sumcheck is read and counted while messages are left.
* `mul_complete`: a product accepts the honest operands at the next triple while products are
  left, and then, if the products are not checked in a batch, runs the triple's sacrifice from
  the state that the product leaves (`afterProduct`).

## What is not proved here

That the whole exchange (`Pallas.reduce`) accepts an honest prover's stream, and that the claim it
leaves holds of the committed message: that is `pallasReduction_complete`
(`Complete/PallasStage.lean`), with the honest prover of `Complete/PallasProver.lean`. Two things
can refuse an honest prover in these steps and are named hypotheses where they are used: a proof
of work whose nonce does not pass for the oracles, and a sacrifice challenge that is zero
(`sacrifice` refuses it, as the Rust does).
-/

namespace PQZcash.Hinoki.Complete

open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Pallas

local notation "Fp" => PallasBaseField

/-- **A message is read back from its encoding.** If the Pallas stream starts with the 32 bytes of
a field element, `read` returns the element, and the transcript absorbs those bytes. -/
theorem read_complete (O : blake3.Tables) (e : Exchange) (x : Fp) (rest : List UInt8)
    (h : e.bytes = Verifier.cellBytes x ++ rest) :
    Pallas.read.result O e
      = .ok (x, { e with bytes := rest, transcript := e.transcript.absorb (Verifier.cellBytes x) })
    := by
  have hread : readBytes 32 e.bytes = some (Verifier.cellBytes x, rest) := by
    rw [h, ← Verifier.length_cellBytes x, readBytes_append]
  have hdecode : (ByteCodec.ofBytesList? (Verifier.cellBytes x) : Option Fp) = some x :=
    ByteCodec.ofBytesList?_toList x
  unfold Pallas.read
  rw [Step.result_bind, Step.result_get]
  simp only [hread, hdecode]
  rw [Step.result_bind, result_set]
  rfl

/-- **The honest masked message**: the value that a form has at the pads, plus the pad `index`
that masks it. -/
def maskedValue (value : Fp) (pads : ℕ → Fp) (index : ℕ) : Fp := value + pads index

/-- The honest masked message stands for the value that it masks. -/
theorem eval_masked_maskedValue (value : Fp) (pads : ℕ → Fp) (index : ℕ) :
    (Affine.masked (maskedValue value pads index) index).eval pads = value := by
  rw [Affine.eval_masked, maskedValue]
  ring

/-- **A masked message is read back from its encoding.** If the stream starts with the honest
masked message of `value` at the pad `index`, `maskAt` accepts, the transcript absorbs it, and the
form that it returns has `value` for value at the pads. -/
theorem maskAt_complete (O : blake3.Tables) (e : Exchange) (value : Fp) (pads : ℕ → Fp)
    (index : ℕ) (rest : List UInt8)
    (h : e.bytes = Verifier.cellBytes (maskedValue value pads index) ++ rest) :
    (maskAt index).result O e
      = .ok (Affine.masked (maskedValue value pads index) index,
        { e with
          bytes := rest
          transcript := e.transcript.absorb (Verifier.cellBytes (maskedValue value pads index)) })
    := by
  unfold maskAt
  rw [Step.result_bind, read_complete O e _ rest h]
  rfl

/-- **A challenge is the transcript's sample**: 64 bytes that the transcript samples, as a field
element, and the transcript after the sample. -/
theorem challenge_complete (O : blake3.Tables) (e : Exchange) :
    challenge.result O e
      = .ok (challengeOf ((e.transcript.sample 64).runTables O).1,
        { e with transcript := ((e.transcript.sample 64).runTables O).2 }) := rfl

/-- **A nonce that passes gives a challenge.** If the stream starts with 8 bytes whose nonce
passes the proof of work after the seed that the transcript samples, `grind` accepts it, absorbs
the nonce, and samples a challenge (`challenge_complete`). -/
theorem grind_complete (O : blake3.Tables) (e : Exchange) (nonce rest : List UInt8)
    (hlength : nonce.length = 8) (h : e.bytes = nonce ++ rest)
    (hwork : 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      ((e.transcript.sample 32).runTables O).1 (UInt64.ofNat (ofListLE nonce))))) :
    grind.result O e
      = challenge.result O { e with
          bytes := rest
          transcript := ((e.transcript.sample 32).runTables O).2.absorb
            (CompPoly.DelimitedCodec.encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat) } := by
  have hread : readBytes 8 e.bytes = some (nonce, rest) := by
    rw [h, ← hlength, readBytes_append]
  have hcheck : (e.transcript.checkCircuitWork (UInt64.ofNat (ofListLE nonce))).runTables O
      = some (((e.transcript.sample 32).runTables O).2.absorb
          (CompPoly.DelimitedCodec.encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)) := by
    show (if 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      ((e.transcript.sample 32).runTables O).1 (UInt64.ofNat (ofListLE nonce))))
        then some _ else none) = _
    split
    · rfl
    · contradiction
  unfold grind
  rw [Step.result_bind, Step.result_get]
  simp only [hread]
  rw [Step.result_bind, result_lift, hcheck]
  dsimp only
  rw [Step.result_bind, result_set]

/-- **Adding forms one after another appends them** to the forms that have to be zero, and
changes nothing else. -/
theorem result_constrainAll (O : blake3.Tables) (forms : List Affine) (e : Exchange) :
    (forIn forms PUnit.unit fun form _ =>
        (constrain form >>= fun _ => Pure.pure (ForInStep.yield PUnit.unit) : Pallas.Step _)).result
        O e
      = .ok (PUnit.unit, { e with checks := e.checks ++ forms.toArray }) := by
  induction forms generalizing e with
  | nil => simp [Step.result_pure]
  | cons form forms ih =>
    rw [List.forIn_cons, Step.result_bind, Step.result_bind, constrain, result_modify]
    simp only [Step.result_pure]
    rw [ih]
    simp

/-- The form of an honest masked operand is zero at the pads. -/
theorem eval_operandCheck (operand : Affine) (pads : ℕ → Fp) (index : ℕ) :
    (operandCheck (maskedValue (operand.eval pads) pads index) index operand).eval pads = 0 := by
  rw [operandCheck, Affine.eval_addScaled, eval_masked_maskedValue]
  ring

/-- **The product of two forms accepts honest operands.** If the stream starts with the two forms
masked by the first two pads of the triple at `start`, `maskedProduct` accepts, the transcript
absorbs the two, and the two forms that it adds are zero at the pads (`eval_operandCheck`). Its
result is the product of the forms if the triple is right (`Pallas.eval_productForm`). -/
theorem maskedProduct_complete (O : blake3.Tables) (e : Exchange) (left right : Affine)
    (start : ℕ) (pads : ℕ → Fp) (rest : List UInt8)
    (h : e.bytes = Verifier.cellBytes (maskedValue (left.eval pads) pads start)
      ++ (Verifier.cellBytes (maskedValue (right.eval pads) pads (start + 1)) ++ rest)) :
    (maskedProduct left right start).result O e
      = .ok (productForm (maskedValue (left.eval pads) pads start)
          (maskedValue (right.eval pads) pads (start + 1)) start,
        { e with
          bytes := rest
          transcript := (e.transcript.absorb
              (Verifier.cellBytes (maskedValue (left.eval pads) pads start))).absorb
            (Verifier.cellBytes (maskedValue (right.eval pads) pads (start + 1)))
          checks := (e.checks.push
              (operandCheck (maskedValue (left.eval pads) pads start) start left)).push
            (operandCheck (maskedValue (right.eval pads) pads (start + 1)) (start + 1) right) })
    := by
  unfold maskedProduct
  rw [Step.result_bind, read_complete O e _ _ h]
  dsimp only
  rw [Step.result_bind, read_complete O _ _ rest rfl]
  rfl

/-- **The honest differences of a sacrifice**, for the challenge `tau` and the two triples at
`start` and `start + 3`: the first pads less `tau` times the sacrificed one's first pad, and the
second pads less the sacrificed one's second pad. -/
def sacrificeValues (tau : Fp) (pads : ℕ → Fp) (start : ℕ) : Fp × Fp :=
  (pads start - tau * pads (start + 3), pads (start + 1) - pads (start + 4))

/-- **The forms of a sacrifice are zero for honest differences**, if both triples are right: the
third pad of each is the product of its first two. -/
theorem eval_sacrificeChecks {tau : Fp} {pads : ℕ → Fp} {start : ℕ}
    (htriple : pads (start + 2) = pads start * pads (start + 1))
    (hsacrificed : pads (start + 5) = pads (start + 3) * pads (start + 4)) :
    ∀ check ∈ sacrificeChecks tau (sacrificeValues tau pads start).1
      (sacrificeValues tau pads start).2 start, check.eval pads = 0 := by
  intro check hcheck
  simp only [sacrificeChecks, sacrificeValues, List.mem_cons, List.not_mem_nil, or_false]
    at hcheck
  rcases hcheck with rfl | rfl | rfl <;>
    simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      htriple, hsacrificed] <;> ring

/-- **A sacrifice accepts the honest differences.** If the challenge that the transcript samples
is not zero and the stream starts with the two honest differences for it, `sacrifice` accepts,
the transcript absorbs the two, and the three forms that it adds are those of the sacrifice
(`eval_sacrificeChecks`: zero at the pads if both triples are right). The challenge is zero for
one sample in the field's order, and the verifier refuses it then, as the Rust does. -/
theorem sacrifice_complete (O : blake3.Tables) (e : Exchange) (start : ℕ) (pads : ℕ → Fp)
    (rest : List UInt8)
    (hnonzero : challengeOf ((e.transcript.sample 64).runTables O).1 ≠ 0)
    (h : e.bytes = Verifier.cellBytes (sacrificeValues
        (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).1
      ++ (Verifier.cellBytes (sacrificeValues
        (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).2 ++ rest)) :
    (sacrifice start).result O e
      = .ok (PUnit.unit,
        { e with
          bytes := rest
          transcript := ((((e.transcript.sample 64).runTables O).2.absorb
              (Verifier.cellBytes (sacrificeValues
                (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).1)).absorb
            (Verifier.cellBytes (sacrificeValues
              (challengeOf ((e.transcript.sample 64).runTables O).1) pads start).2))
          checks := e.checks ++ (sacrificeChecks
              (challengeOf ((e.transcript.sample 64).runTables O).1)
              (sacrificeValues (challengeOf ((e.transcript.sample 64).runTables O).1) pads
                start).1
              (sacrificeValues (challengeOf ((e.transcript.sample 64).runTables O).1) pads
                start).2 start).toArray }) := by
  unfold sacrifice
  rw [Step.result_bind, challenge_complete]
  simp only [hnonzero, ↓reduceIte]
  rw [Step.result_bind,
    read_complete O { e with transcript := ((e.transcript.sample 64).runTables O).2 } _ _ h]
  dsimp only
  rw [Step.result_bind, read_complete O _ _ rest rfl]
  dsimp only
  rw [Step.result_bind, result_constrainAll]
  rfl

/-- **A message of the gate sumcheck is read back from its encoding.** If the sumcheck has
messages left and the stream starts with the honest masked message of `value` at the pad of the
next message, `message` accepts it, counts it, and the transcript absorbs it. -/
theorem message_complete (O : blake3.Tables) (e : Exchange) (value : Fp) (pads : ℕ → Fp)
    (rest : List UInt8) (hleft : e.messages ≠ e.layout.messages)
    (h : e.bytes = Verifier.cellBytes (maskedValue value pads e.messages) ++ rest) :
    message.result O e
      = .ok (Affine.masked (maskedValue value pads e.messages) e.messages,
        { e with
          messages := e.messages + 1
          bytes := rest
          transcript := e.transcript.absorb (Verifier.cellBytes (maskedValue value pads e.messages)) })
    := by
  unfold message
  rw [Step.result_bind, Step.result_get]
  simp only [hleft, ↓reduceIte]
  rw [Step.result_bind, result_set]
  dsimp only
  exact maskAt_complete O { e with messages := e.messages + 1 } value pads e.messages rest h

/-- The state after the honest operands of the product at the next triple: the product is
counted, the stream has the two masked operands taken off, the transcript absorbs them, and the
two forms of `maskedProduct_complete` are added. -/
def afterProduct (e : Exchange) (left right : Affine) (pads : ℕ → Fp)
    (rest : List UInt8) : Exchange :=
  let start := e.layout.productStart e.products
  { e with
    products := e.products + 1
    bytes := rest
    transcript := (e.transcript.absorb
        (Verifier.cellBytes (maskedValue (left.eval pads) pads start))).absorb
      (Verifier.cellBytes (maskedValue (right.eval pads) pads (start + 1)))
    checks := (e.checks.push
        (operandCheck (maskedValue (left.eval pads) pads start) start left)).push
      (operandCheck (maskedValue (right.eval pads) pads (start + 1)) (start + 1) right) }

/-- A step that returns nothing, followed by a value, leaves what the step leaves with that value
for result. -/
theorem result_then_pure {α : Type} (O : blake3.Tables) (step : Pallas.Step Unit) (a : α)
    (s : Exchange) :
    (step >>= fun _ => Pure.pure a).result O s = (step.result O s).map fun r => (a, r.2) := by
  rw [Step.result_bind]
  rcases step.result O s with stopped | ⟨⟨⟩, last⟩ <;> rfl

/-- **A product accepts honest operands.** If products are left and the stream starts with the
two forms masked by the first two pads of the next triple, `mul` accepts them
(`maskedProduct_complete`). If the products are checked in a batch, that is all; if not, the
triple's own sacrifice follows from the state that the product leaves (`sacrifice_complete`), and
the result is the product's form. -/
theorem mul_complete (O : blake3.Tables) (e : Exchange) (left right : Affine) (pads : ℕ → Fp)
    (rest : List UInt8) (hleft : e.products ≠ e.layout.products)
    (h : e.bytes = Verifier.cellBytes
        (maskedValue (left.eval pads) pads (e.layout.productStart e.products))
      ++ (Verifier.cellBytes
        (maskedValue (right.eval pads) pads (e.layout.productStart e.products + 1)) ++ rest)) :
    (mul left right).result O e
      = ((if !e.layout.batched then sacrifice (e.layout.productStart e.products)
          else Pure.pure PUnit.unit).result O (afterProduct e left right pads rest)).map
        fun r => (productForm
          (maskedValue (left.eval pads) pads (e.layout.productStart e.products))
          (maskedValue (right.eval pads) pads (e.layout.productStart e.products + 1))
          (e.layout.productStart e.products), r.2) := by
  unfold mul
  rw [Step.result_bind, Step.result_get]
  simp only [hleft, ↓reduceIte]
  rw [Step.result_bind, result_set]
  dsimp only
  rw [Step.result_bind,
    maskedProduct_complete O { e with products := e.products + 1 } left right _ pads rest h]
  dsimp only
  cases e.layout.batched
  · simp only [Bool.not_false, ↓reduceIte]
    exact result_then_pure O _ _ _
  · rfl

end PQZcash.Hinoki.Complete

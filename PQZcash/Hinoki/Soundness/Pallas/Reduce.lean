module

public import PQZcash.Hinoki.Soundness.Pallas

@[expose] public section

/-!
# The masked Pallas reduction, step by step

The third stage is `reduce`, run for a key by `Key.pallasReduction` (`Hinoki/Pallas.lean`).
This file follows the stage: the steps of `reduce`, and what it means for the claim that the
stage leaves to hold. The lemmas of the steps are in `Hinoki/Soundness/Pallas.lean`.

* `of_reduce` is what `reduce` does: the masked sum of the slots, the gate sumcheck on what the
  batch of the equations leaves, the challenge of the projection, and the end of the exchange
  with the projected claim. `reduce_of_pallasReduction` says that an accepted
  `Key.pallasReduction` is `reduce` from `startOf`.
* `Output.Holds` is what it means for the stage's claim to hold of the committed message: the
  sum of the slots' values with the weights of the batch is the value of the claim at the pads.

Not proved in this file: the stage itself. The projection (that the projected claim and the
groups' values are those of the gate polynomial of the relation at the slots, with the set of
its challenge) is in `Project.lean`. The check of the products in one batch, which every key
with 4 products or more has, is `Composition.triplesAt_or_sampled_of_checkBatchedProducts`, with
its sumcheck and forms in `Products.lean`. That the sum over the cube is the batch of
the equations' values, with a definition of when the equations of a relation hold of the
slots, is in `Equations.lean` and `Gate.lean`. `Stage.lean` has the claim of the gate's tables
after the challenges and the number of the forms. The stage as one lemma is
`Composition.equationsHold_or_pallasWrong`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Steps.lean`).
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## The reduction -/

/-- **What `reduce` does.** When it does not refuse, it reads the masked sum of the slots,
runs the gate sumcheck on what the batch leaves, samples the challenge of the projection behind
its proof of work, and ends the exchange with the projected claim. -/
theorem of_reduce {r : Relation} {batch batch' : Batch} {e last : Exchange} {claim : Claim}
    (h : (reduce r batch).result O e = .ok ((claim, batch'), last)) :
    ∃ (linear : Affine) (point : List Fp) (factors : Array Affine) (eta : Fp)
      (e1 e2 e3 : Exchange), message.result O e = .ok (linear, e1)
        ∧ (gateRounds r ((Affine.public (-batch.constant)).addScaled linear (-1))).result O e1
          = .ok ((point, factors), e2)
        ∧ grind.result O e2 = .ok (eta, e3)
        ∧ (finish (project r point eta batch factors linear).2).result O e3 = .ok (claim, last)
        ∧ batch' = (project r point eta batch factors linear).1 := by
  unfold reduce at h
  obtain ⟨linear, e1, hmessage, h⟩ := Step.of_result_bind h
  obtain ⟨⟨point, factors⟩, e2, hgate, h⟩ := Step.of_result_bind h
  obtain ⟨eta, e3, hgrind, h⟩ := Step.of_result_bind h
  obtain ⟨found, e4, hfinish, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨linear, point, factors, eta, e1, e2, e3, hmessage, hgate, hgrind, hfinish, rfl⟩

/-- The exchange that the masked Pallas reduction of a key starts in, for the transcript after
the batch of the equations: the transcript has absorbed the tag of the reduction, the stream is
the proof's, and no message, product or form has been read. -/
def startOf (key : Key) (proof : Proof) (t : Transcript) : Exchange where
  transcript := t.absorb "masked Pallas circuit reduction v2".toUTF8.toList
  bytes := proof.pallas
  layout := key.relation.pallasLayout
  messages := 0
  products := 0
  checks := #[]

/-- **What the masked Pallas reduction of a key runs.** When it accepts, `reduce` does not
refuse on the batch of the equations from `startOf`, it uses the proof's Pallas stream
up, and what the stage leaves is its claim, its batch and its transcript. -/
theorem reduce_of_pallasReduction {key : Key}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {t : Transcript}
    {output : Output}
    (h : (key.pallasReduction publicInputs proof t).runTables O = .ok output) :
    ∃ last : Exchange,
      (reduce key.relation ((key.relation.batch publicInputs t).runTables O).1).result O
          (startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
        = .ok ((output.claim, output.batch), last)
      ∧ last.bytes = [] ∧ output.transcript = last.transcript := by
  unfold Key.pallasReduction at h
  rw [runTables_bind] at h
  dsimp only at h
  rw [runTables_bind] at h
  split at h
  · rename_i claim batch exchange hresult
    rw [runTables_pure] at h
    split at h
    · rename_i hempty
      rw [Except.ok.injEq] at h
      rw [← h]
      exact ⟨exchange, hresult, by simpa using hempty, rfl⟩
    · exact absurd h (by simp)
  · rw [runTables_pure] at h
    exact absurd h (by simp)

/-- **What the stage leaves holds of the committed message**, for the values of the slots and
the pads: the sum of the slots' values with the weights of the batch is the value of the claim
at the pads. -/
def Output.Holds (output : Output) (slots pads : ℕ → Fp) : Prop :=
  ∑ i ∈ Finset.range output.batch.words.size, output.batch.words.getD i 0 * slots i
    = output.claim.eval pads

end PQZcash.Hinoki.Pallas

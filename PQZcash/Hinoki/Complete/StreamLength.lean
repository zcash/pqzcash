module

public import PQZcash.Hinoki.Complete.KeySetup
public import PQZcash.Hinoki.Complete.LastStages

@[expose] public section

/-!
# How many bytes the honest prover of the ring switch writes

The key fixes the length of the proof's opening stream (`Key.proofShape?`): its first part is the
sumcheck over the products of the binary circuit and the ring switch, of
`BinaryMasks.proofLengths … |>.openingPrefix` bytes. This file counts what the honest prover of
the ring switch (`RingSwitch.Prover.ringSwitch`) writes, and shows that it is that number
(`length_ringSwitch`).

A field element is 16 bytes and a nonce `Bitz.nonceWidth` bytes; a block of challenges has a
nonce unless it is empty, and samples and absorbed messages write nothing. The sumcheck over the
products writes the linear term, two fields for each round, four for its end, and a nonce for each
round, for the sacrifice, the joining challenge and the last block, and one for the point that
batches the gates if the circuit has more than one gate. The second part writes two fields and a
nonce for each round, the 128 values and the blinded combination, and the nonces of the batch
weights and of the last scalar.
-/

namespace PQZcash.Hinoki.Complete.RingSwitch

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Complete.Stream

/-! ## The readers -/

/-- Provers in sequence write one after the other. -/
theorem bytes_bind {α β : Type} (P : Prover α) (Q : α → Prover β) (t : Transcript) :
    (P.bind Q t).bytes = (P t).bytes ++ (Q (P t).value (P t).transcript).bytes := rfl

/-- A field element is 16 bytes. -/
theorem length_field (x : F128) (t : Transcript) : (Prover.field x t).bytes.length = 16 :=
  Bitz.length_fieldBytes x

/-- A block of challenges writes a nonce, unless it is empty. -/
theorem length_challenge_bytes (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (coordinates : ℕ) (t : Transcript) :
    (Prover.challenge O cw nonce coordinates t).bytes.length
      = if coordinates = 0 then 0 else Bitz.nonceWidth cw := by
  by_cases h : coordinates = 0
  · subst h
    rfl
  · simp only [Prover.challenge, h, ↓reduceIte, CompPoly.Bytes.length_toListLE]

/-- One challenge writes a nonce. -/
theorem length_scalar (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (t : Transcript) : (Prover.scalar O cw nonce t).bytes.length = Bitz.nonceWidth cw := by
  rw [Prover.scalar, bytes_bind, List.length_append, length_challenge_bytes]
  rfl

/-- **A round writes two field elements and a nonce.** -/
theorem length_round (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (endpoint high : F128) (t : Transcript) :
    (Prover.round O cw nonce endpoint high t).bytes.length = 32 + Bitz.nonceWidth cw := by
  simp only [Prover.round, bytes_bind, List.length_append, length_field, length_scalar,
    Prover.pure, List.length_nil]
  omega

/-- **The rounds write two field elements and a nonce each.** -/
theorem length_rounds_bytes (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) :
    ∀ (count : ℕ) (f h : ℕ → F128) (word : ℕ) (t : Transcript),
      (Prover.rounds O cw nonce masks f h word count t).bytes.length
        = count * (32 + Bitz.nonceWidth cw)
  | 0, _, _, _, _ => by simp [Prover.rounds, Prover.pure]
  | count + 1, f, h, word, t => by
    simp only [Prover.rounds, bytes_bind, List.length_append, length_round,
      length_rounds_bytes O cw nonce masks count]
    simp only [Prover.pure, List.length_nil]
    ring

/-- **The layer writes its rounds, the two children, the two differences, and three nonces.** -/
theorem length_layer (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (point : List F128) (count : ℕ) (t : Transcript) :
    (Prover.layer O cw nonce c bit masks point count t).bytes.length
      = count * (32 + Bitz.nonceWidth cw) + 64 + 2 * Bitz.nonceWidth cw := by
  simp only [Prover.layer, bytes_bind, List.length_append, length_rounds_bytes, length_field,
    length_scalar, Prover.unless]
  simp only [Prover.pure, List.length_nil]
  ring

/-- **The sumcheck over the products writes what the key counts for it**: the circuit's masks
(`MaskLayout.proofLength` of `MaskLayout.forCircuit`), and a nonce for the point that batches the
gates when the circuit has more than one gate. -/
theorem length_binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (t : Transcript) :
    (Prover.binary O cw nonce c bit masks t).bytes.length
      = (if 1 < c.gates then Bitz.nonceWidth cw else 0)
        + (MaskLayout.forCircuit (arity c.products)).proofLength (Bitz.nonceWidth cw) := by
  have harity : (arity c.gates = 0) ↔ ¬ 1 < c.gates := by
    rw [arity, Nat.size_eq_zero]
    omega
  simp only [Prover.binary, bytes_bind, List.length_append, length_challenge_bytes, length_field,
    length_layer, Prover.absorb, Prover.pure, List.length_nil, MaskLayout.proofLength,
    MaskLayout.forCircuit]
  have hhalf : (1 + 2 * arity c.products) / 2 = arity c.products := by omega
  rw [hhalf]
  by_cases hg : 1 < c.gates
  · simp only [hg, ↓reduceIte, show ¬ arity c.gates = 0 from fun h => harity.mp h hg,
      show (4 : ℕ) ≠ 0 by decide]
    ring
  · simp only [hg, ↓reduceIte, harity.mpr hg, show (4 : ℕ) ≠ 0 by decide]
    ring

/-- The weights of the bound bits write nothing. -/
theorem length_binding (O : blake3.Tables) (c : Circuit) (t : Transcript) :
    (Prover.binding O c t).bytes.length = 0 := by
  unfold Prover.binding
  cases c.placement with
  | none => rfl
  | some _ =>
    simp [bytes_bind, Prover.absorb, Prover.context, Prover.lift, Prover.pure]

/-- **The first part of the stage writes the sumcheck over the products**, if the key has a binary
circuit, and nothing more. -/
theorem length_reduce (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (arithmetic : Bitz.SumClaim) (bit mask : ℕ → F128) (t : Transcript) :
    (Prover.reduce O cw nonce setup arithmetic bit mask t).bytes.length
      = match setup.circuit with
        | none => 0
        | some c => (if 1 < c.gates then Bitz.nonceWidth cw else 0)
            + (MaskLayout.forCircuit (arity c.products)).proofLength (Bitz.nonceWidth cw) := by
  unfold Prover.reduce
  cases hc : setup.circuit with
  | none => rfl
  | some c =>
    simp only [bytes_bind, List.length_append, length_binary, length_binding]
    simp only [Prover.batchScalar, Prover.absorb, Prover.pure, bytes_bind, bytes_sample,
      List.length_append, List.length_nil]
    omega

/-- Field elements written one after another are 16 bytes each. -/
theorem length_fieldList : ∀ (xs : List F128) (t : Transcript),
    (Prover.fieldList xs t).bytes.length = 16 * xs.length
  | [], _ => rfl
  | x :: xs, t => by
    simp only [Prover.fieldList, bytes_bind, List.length_append, length_field,
      length_fieldList xs, Prover.pure, List.length_nil, List.length_cons]
    ring

/-- **The trace packing writes the 128 values, the blinded combination, and two nonces.** -/
theorem length_trace (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (word : ℕ → F128) (t : Transcript) :
    (Prover.trace O cw nonce dual witnessWords terminal maskWeights word t).bytes.length
      = 129 * 16 + 2 * Bitz.nonceWidth cw := by
  simp only [Prover.trace, bytes_bind, List.length_append, length_fieldList, List.length_map,
    List.length_range, length_challenge_bytes, length_field, length_scalar, Prover.pure,
    List.length_nil, show (128 : ℕ) ≠ 0 by decide, ↓reduceIte]
  omega

/-- **The second part of the stage writes what the key counts for the ring switch.** -/
theorem length_switch (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (dual : Array F128) (claim : Claim) (message : List F128) (t : Transcript) :
    (Prover.switch O cw nonce setup dual claim message t).bytes.length
      = ringSwitchProofLength setup.grid.logBits (Bitz.nonceWidth cw) := by
  simp only [Prover.switch, bytes_bind, List.length_append, length_rounds_bytes, length_trace,
    Prover.context, Prover.pure, List.length_nil, ringSwitchProofLength]
  ring

/-- **The honest prover of the stage writes the two parts.** -/
theorem length_ringSwitch (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (arithmetic : Bitz.SumClaim) (message : List F128) (t : Transcript) :
    (Prover.ringSwitch O cw nonce setup arithmetic message t).bytes.length
      = (match setup.circuit with
          | none => 0
          | some c => (if 1 < c.gates then Bitz.nonceWidth cw else 0)
              + (MaskLayout.forCircuit (arity c.products)).proofLength (Bitz.nonceWidth cw))
        + ringSwitchProofLength setup.grid.logBits (Bitz.nonceWidth cw) := by
  simp only [Prover.ringSwitch, bytes_bind, List.length_append, length_reduce, length_switch,
    Prover.pure, List.length_nil, Nat.add_zero]

end PQZcash.Hinoki.Complete.RingSwitch

namespace PQZcash.Hinoki.Complete

open PQZcash.Hinoki.RingSwitch

/-- **The honest ring switch's stream has the length that the key gives the start of the opening
stream** (`BinaryMasks.proofLengths … |>.openingPrefix`), for a key with a layout and a setup. -/
theorem length_ringSwitchSent (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) {key : Key}
    {setup : Setup} (hsetup : key.ringSwitchSetup? = some setup) {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) (reduction : Bitz.Reduction)
    (message : List PQZcash.Fields.F128)
    (proof : Proof) :
    (ringSwitchSent O nonce key setup reduction message proof).bytes.length
      = ((BinaryMasks.ofLayout layout key.relation.binaryArity).proofLengths layout
          key.relation.binaryGates key.relation.compactWork).openingPrefix := by
  obtain ⟨layout', hlayout', hgrid, hmasks⟩ := Key.of_ringSwitchSetup? hsetup
  rw [hlayout, Option.some.injEq] at hlayout'
  subst hlayout'
  obtain ⟨hcircuitMasks, hgates⟩ := Key.masks_of_ringSwitchSetup? hsetup
  have hwidth : Bitz.nonceWidth key.relation.compactWork
      = if key.relation.compactWork then 2 else 8 := rfl
  rw [ringSwitchSent, RingSwitch.length_ringSwitch, BinaryMasks.proofLengths, ← hmasks, hgrid]
  simp only
  rw [show setup.masks.rounds = layout.grid.logBits by rw [hmasks]; rfl, ← hwidth,
    hcircuitMasks]
  cases hc : setup.circuit with
  | none => rfl
  | some c =>
    simp only [Option.map_some, hgates c hc]

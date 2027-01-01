module

public import PQZcash.Hinoki.Key

@[expose] public section

/-!
# Completeness of the start: the statement and the commitment

The first two stages of the verifier (`Key.start`, `Verifier.start`) check the public inputs
against the key, absorb the statement and the commitment into the circuit transcript, and check
the first proof of work on the proof's nonce. `Key.startOfBytes` decodes the proof first.

An honest prover sends a proof that has the key's shape, public inputs that the key takes, and a
nonce that passes the proof of work. Nothing else is asked of it: the header that the transcript
absorbs is a function of the statement and the proof.

## What is proved

* `start_complete`: the start of the verifier accepts a nonce that passes the proof of work,
  and leaves the transcript with the header, the seed that it sampled and the nonce.
* `Key.start_complete`: the same for a key that takes the public inputs.
* `Key.startOfBytes_complete`: the same on the bytes of a proof, for a proof that has the key's
  shape and whose streams fit their lengths: the bytes decode to the proof.

## What is not proved

That a nonce that passes exists for the oracles. The proof of work asks for 10 leading zero bits
of one hash of the seed and the nonce, and there are `2 ^ 64` nonces. For tables of hashes in
which no nonce passes, the honest prover is refused. Completeness is therefore stated for a nonce
that passes (`hwork`), which an honest prover finds by searching when one exists.
-/

namespace PQZcash.Hinoki.Complete

open CompElliptic.Fields.Pasta CompPoly.DelimitedCodec PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The start accepts a nonce that passes.** If the hash of the seed that the circuit transcript
samples after its header, with the proof's nonce, has 10 leading zero bits, the start of the
verifier accepts. It leaves the transcript with the header, the seed and the nonce absorbed. -/
theorem start_complete {O : blake3.Tables} {key : Verifier.KeyHeader}
    {publicInputs : List (List PallasBaseField)} {proof : Proof}
    (hwork : 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      (((Verifier.circuitTranscript key publicInputs proof).sample 32).runTables O).1
      proof.nonce))) :
    (Verifier.start key publicInputs proof).runTables O
      = some ((((Verifier.circuitTranscript key publicInputs proof).sample 32).runTables O).2.absorb
        (encodeU64 proof.nonce.toNat)) := by
  show (if 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      (((Verifier.circuitTranscript key publicInputs proof).sample 32).runTables O).1
      proof.nonce)) then some _ else none) = _
  split
  · rfl
  · contradiction

/-- **The start for a key accepts an honest statement and nonce.** If the key takes the public
inputs and the nonce passes the proof of work, the first two stages accept, and leave the
transcript of `start_complete`. -/
theorem Key.start_complete {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {proof : Proof}
    (htakes : key.relation.acceptsInstance publicInputs = true)
    (hwork : 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      (((Verifier.circuitTranscript key.header publicInputs proof).sample 32).runTables O).1
      proof.nonce))) :
    (key.start publicInputs proof).runTables O
      = some ((((Verifier.circuitTranscript key.header publicInputs proof).sample 32).runTables
        O).2.absorb (encodeU64 proof.nonce.toNat)) := by
  unfold Hinoki.Key.start
  simp only [htakes, ↓reduceIte]
  exact Complete.start_complete hwork

/-- **The start on the bytes of an honest proof accepts.** If a proof has the key's shape and its
streams fit their lengths, its bytes decode to it. If moreover the key takes the public inputs and
the nonce passes the proof of work, the verifier to its first proof of work accepts the bytes,
and leaves the proof with the transcript of `start_complete`. -/
theorem Key.startOfBytes_complete {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {shape : ProofShape}
    (hshape : key.proofShape? = some shape) (hhas : proof.HasShape shape)
    (hfits : proof.Encodable)
    (htakes : key.relation.acceptsInstance publicInputs = true)
    (hwork : 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      (((Verifier.circuitTranscript key.header publicInputs proof).sample 32).runTables O).1
      proof.nonce))) :
    (key.startOfBytes publicInputs proof.encode).runTables O
      = some (proof, (((Verifier.circuitTranscript key.header publicInputs proof).sample
        32).runTables O).2.absorb (encodeU64 proof.nonce.toNat)) := by
  have hdecode : key.decodeProof? proof.encode = some proof :=
    Hinoki.Key.decodeProof?_eq_some_iff.mpr ⟨shape, hshape, rfl, hhas, hfits⟩
  rw [Hinoki.Key.runTables_startOfBytes, hdecode, Option.bind_some, htakes]
  simp only [↓reduceIte, Complete.start_complete hwork, Option.map_some]

end PQZcash.Hinoki.Complete

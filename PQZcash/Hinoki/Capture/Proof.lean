import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Proof

/-!
# The proof of a capture, decoded

A capture carries the proof as the verifier read it. `Capture.decodedProof?` decodes it by the
layout of `PQZcash/Hinoki/Proof.lean`, and `Capture.proofDecodes` says that it decodes.

The checks of `PQZcash/Hinoki/Capture/Replay.lean` read a proof at fixed offsets: its root, its
mixer seed, its binding values and its nonce, and then the length of the Pallas stream, its first
field element, the first column of the bit sumcheck, and the BitZ reduction stream.
`Capture.readers_of_decodedProof?` shows that they read the parts of the decoded proof, for every
proof that decodes. So what those checks establish of a run is about the parts of its decoded
proof.

The readers stay as they are: the checks that use them are stated for a capture alone, and
decoding needs two lengths that a capture does not carry.

The exporter decodes a proof with halo2's `from_bytes` before it runs the verifier, so a proof
that `from_bytes` refuses has no capture. Every capture's proof decodes, then. What decoding
refuses is in `PQZcash/Hinoki/Proof.lean`, `§ A small proof`.

No check reads the rounds of the bit sumcheck yet, or its columns after the first. That a proof
decodes shows that its bytes split by the layout, and not that a round's coefficients are the ones
that the verifier computes with.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec

namespace Capture

/-- The shape of a proof for the key of a capture: a round of the bit sumcheck for each bit of an
address in the witness grid, and the lengths `pallas` and `reduction` of the Pallas stream and of
the BitZ reduction stream. A capture does not carry those two lengths, which the key derives from
the compiled circuit, so they are given. -/
def proofShape (c : Capture) (pallas reduction : ℕ) : ProofShape where
  rounds := c.key.logBits
  pallas := pallas
  reduction := reduction

/-- The proof of a capture, decoded for a key that fixes the lengths `pallas` and `reduction` of
its two streams, or `none` if it does not decode. -/
def decodedProof? (c : Capture) (pallas reduction : ℕ) : Option Proof :=
  Proof.decode? (c.proofShape pallas reduction) (unhex c.proof)

/-- **The proof of a capture decodes**, for a key that fixes the lengths `pallas` and `reduction`
of its two streams. Its bytes are then the encoding of the proof that they decode to
(`Proof.decode?_eq_some_iff`), and the readers of the other checks read the parts of that proof
(`readers_of_decodedProof?`). -/
def proofDecodes (c : Capture) (pallas reduction : ℕ) : Bool :=
  (c.decodedProof? pallas reduction).isSome

/-- `leNat` is CompPoly's `ofListLE`: the two read an integer from bytes in the same way, least
significant byte first. -/
theorem leNat_eq_ofListLE (bytes : List UInt8) : leNat bytes = ofListLE bytes := by
  induction bytes with
  | nil => simp [leNat]
  | cons b bs ih =>
    rw [ofListLE_cons, ← ih]
    simp [leNat, Nat.ofDigits_cons]

/-- `leNat` reads back an integer that is written in `width` bytes, if it fits in them. -/
theorem leNat_toListLE {width n : ℕ} (h : n < 256 ^ width) : leNat (toListLE width n) = n := by
  rw [leNat_eq_ofListLE, ofListLE_toListLE_of_lt h]

/-- The number that a check reads from the proof at `start` is the one that the bytes there
spell, when the proof holds `front` at `start`. -/
theorem proofNumber?_eq_of_drop {c : Capture} {start : ℕ} {front back : List UInt8}
    (h : (unhex c.proof).drop start = front ++ back) :
    c.proofNumber? start front.length = some (leNat front) := by
  rw [proofNumber?, h, readBytes_append]
  rfl

/-- A vector with an entry lists its first entry first. -/
private theorem toList_eq_cons {α : Type} {n : ℕ} (v : Vector α (n + 1)) :
    ∃ rest, v.toList = v[0] :: rest := by
  obtain ⟨⟨list⟩, hsize⟩ := v
  cases list with
  | nil => simp at hsize
  | cons first rest => exact ⟨rest, rfl⟩

/-- **The readers of a capture read the parts of its decoded proof.** If the proof of a capture
decodes, then what the checks of `PQZcash/Hinoki/Capture/Replay.lean` read from it at fixed
offsets are parts of the decoded proof: the root, the mixer seed, the binding values, the nonce,
the length of the Pallas stream and its first field element if it has one, the first column of the
bit sumcheck, and the BitZ reduction stream. -/
theorem readers_of_decodedProof? {c : Capture} {pallas reduction : ℕ} {p : Proof}
    (h : c.decodedProof? pallas reduction = some p) :
    c.root = p.root.toList ∧ c.mixerSeed = p.mixerSeed.toList
      ∧ c.bindingValues = p.bindingValues.toList ∧ c.nonce = p.nonce.toNat
      ∧ c.pallasLength? = some p.pallas.length
      ∧ (32 ≤ p.pallas.length → c.firstPallasElement? = some (leNat (p.pallas.take 32)))
      ∧ c.firstColumn? = some p.bits.columns[0].toNat
      ∧ c.reductionStream? = some p.reduction := by
  obtain ⟨hbytes, hshape, hpallasFits, hreductionFits, -⟩ := Proof.eq_encode_of_decode? h
  have hrounds : p.bits.rounds.length = c.key.logBits := congrArg ProofShape.rounds hshape
  have h256 : (256 : ℕ) ^ 4 = 2 ^ 32 := by norm_num
  have hu64 : ∀ n : UInt64, leNat (encode n) = n.toNat := fun n =>
    leNat_toListLE (by have := n.toNat_lt; norm_num at this ⊢; exact this)
  have hpallas : (unhex c.proof).drop 104 = toListLE 4 p.pallas.length
      ++ (p.pallas ++ (p.bits.encode ++ (writeStream p.reduction ++ writeStream p.opening))) := by
    rw [hbytes, Proof.drop_encode_pallas, writeStream, List.append_assoc]
  have hpallasLength : c.pallasLength? = some p.pallas.length := by
    have hnumber := proofNumber?_eq_of_drop hpallas
    rwa [length_toListLE, leNat_toListLE (by rw [h256]; exact hpallasFits)] at hnumber
  have hbits : (unhex c.proof).drop (108 + p.pallas.length)
      = p.bits.encode ++ (writeStream p.reduction ++ writeStream p.opening) := by
    rw [hbytes, Proof.drop_encode_bits]
  have hreduction : (unhex c.proof).drop (108 + p.pallas.length + 25 * 8 + 40 * c.key.logBits)
      = toListLE 4 p.reduction.length ++ (p.reduction ++ writeStream p.opening) := by
    rw [← hrounds, hbytes, show 108 + p.pallas.length + 25 * 8 + 40 * p.bits.rounds.length
      = 108 + p.pallas.length + (200 + 40 * p.bits.rounds.length) by omega,
      Proof.drop_encode_reduction, writeStream, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, hpallasLength, ?_, ?_, ?_⟩
  · rw [root, hbytes, Proof.take_encode_root]
  · rw [mixerSeed, hbytes, Proof.take_encode_mixerSeed]
  · rw [bindingValues, hbytes, Proof.take_encode_bindingValues]
  · rw [nonce, hbytes, Proof.drop_encode_nonce, List.take_left' (length_encode_u64 _)]
    exact hu64 p.nonce
  · intro h32
    have hfront : (unhex c.proof).drop 108 = p.pallas.take 32 ++ (p.pallas.drop 32
        ++ (p.bits.encode ++ (writeStream p.reduction ++ writeStream p.opening))) := by
      have hdrop := congrArg (List.drop 4) hpallas
      rw [List.drop_drop, List.drop_left' (length_toListLE 4 _)] at hdrop
      rw [hdrop, ← List.append_assoc (p.pallas.take 32) (p.pallas.drop 32),
        List.take_append_drop]
    have hnumber := proofNumber?_eq_of_drop hfront
    rwa [List.length_take_of_le h32] at hnumber
  · obtain ⟨columns, hcolumns⟩ := toList_eq_cons p.bits.columns
    have hfront : (unhex c.proof).drop (108 + p.pallas.length) = encode p.bits.columns[0]
        ++ (encodeList columns ++ (encodeList p.bits.rounds
          ++ (writeStream p.reduction ++ writeStream p.opening))) := by
      rw [hbits, BitSumcheckProof.encode, hcolumns, encodeList_cons, List.append_assoc,
        List.append_assoc]
    have hnumber := proofNumber?_eq_of_drop hfront
    rw [length_encode_u64, hu64] at hnumber
    rw [firstColumn?, hpallasLength, Option.bind_some, hnumber]
  · have hnumber := proofNumber?_eq_of_drop hreduction
    rw [length_toListLE, leNat_toListLE (by rw [h256]; exact hreductionFits)] at hnumber
    have hstream : (unhex c.proof).drop (108 + p.pallas.length + 25 * 8 + 40 * c.key.logBits + 4)
        = p.reduction ++ writeStream p.opening := by
      have hdrop := congrArg (List.drop 4) hreduction
      rwa [List.drop_drop, List.drop_left' (length_toListLE 4 _)] at hdrop
    simp only [reductionStream?, hpallasLength, hnumber, hstream, readBytes_append,
      Option.bind_eq_bind, Option.bind_some, Option.map_some]

end Capture

end PQZcash.Hinoki

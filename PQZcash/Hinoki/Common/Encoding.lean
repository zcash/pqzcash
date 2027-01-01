module

public import PQZcash.Hinoki.Proof

@[expose] public section

/-!
# Seedless S1 proofs

The shared arithmetic stages use a proof record with a legacy seed slot.
Insert a constant there internally. Nothing is read from the proof for
that slot. On the wire the binding values immediately follow the root.
-/

namespace PQZcash.Hinoki.Common

def encodeProof (p : Proof) : List UInt8 :=
  p.root.toList ++ (p.bindingValues.toList ++ (CompPoly.DelimitedCodec.encode p.nonce ++
    (writeStream p.pallas ++ (p.bits.encode ++ (writeStream p.reduction ++ writeStream p.opening)))))

def decodeProof? (shape : ProofShape) (bytes : List UInt8) : Option Proof :=
  if bytes.length < 32 then none else
    Proof.decode? shape (bytes.take 32 ++ (List.replicate 32 0 ++ bytes.drop 32))

theorem of_decodeProof {shape : ProofShape} {bytes : List UInt8} {p : Proof}
    (h : decodeProof? shape bytes = some p) :
    bytes = encodeProof p ∧ p.mixerSeed = Vector.replicate 32 0 ∧ p.HasShape shape ∧ p.Encodable := by
  unfold decodeProof? at h
  split at h
  · cases h
  rename_i len
  obtain ⟨hb, hs, he⟩ := Proof.eq_encode_of_decode? h
  rw [Proof.encode_eq] at hb
  obtain ⟨r, eq⟩ := List.append_inj hb (by simp; omega)
  obtain ⟨z, tail⟩ := List.append_inj eq (by simp)
  refine ⟨?_, Vector.toList_inj.mp (by simpa using z.symm), hs, he⟩
  unfold encodeProof
  rw [← r, ← tail, List.take_append_drop]

theorem decodeProof_encode {shape : ProofShape} {p : Proof}
    (h : p.mixerSeed = Vector.replicate 32 0) (hs : p.HasShape shape) (he : p.Encodable) :
    decodeProof? shape (encodeProof p) = some p := by
  rw [decodeProof?, ite_eq_right (by simp [encodeProof]), Proof.decode?_eq_some_iff]
  refine ⟨?_, hs, he⟩
  rw [encodeProof, List.take_left' p.root.length_toList, List.drop_left' p.root.length_toList,
    Proof.encode_eq, h]
  simp

end PQZcash.Hinoki.Common

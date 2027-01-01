module

public import CompPoly.Data.Bytes.CanonicalNat
public import CompPoly.Data.Bytes.Delimited
public import CompPoly.Fields.Extension.Bytes

@[expose] public section

/-!
# Canonical encodings of field elements

CompPoly's `ByteCodec` gives every element of a field the same number of bytes, with a decoder
that fails on bytes that encode no element. Its law is that an encoded element decodes to itself.
This file proves the converse for the codecs that the proof systems here read field elements
with: bytes that decode are the bytes of the element that they decode to. So an element has one
string of bytes, and a decoder that is built from these codecs accepts no other string for it.

`Canonical` states the converse. It holds of `ZMod p`, whose decoder refuses an integer that is
not below `p`, and it passes to vectors and to CompPoly's extension fields.
`eq_encode_append_of_decode?` restates it for an element that is read from the front of a stream.
-/

namespace PQZcash.Fields.Bytes

open CompPoly CompPoly.Bytes CompPoly.Extension

/-- A codec is canonical if it decodes only encodings: bytes that decode to an element are the
bytes of that element. With the law of `ByteCodec`, decoding and encoding are then inverse to each
other, on the strings that decode. -/
def Canonical (F : Type*) [ByteCodec F] : Prop :=
  ∀ (bytes : List UInt8) (x : F),
    ByteCodec.ofBytesList? bytes = some x → (ByteCodec.toBytes x).toList = bytes

/-- The codec of the integers modulo `p` is canonical. Its decoder reads the bytes as an integer,
least significant byte first, and refuses an integer that is not below `p`, so the only bytes that
decode to a residue are those of its least representative. -/
theorem canonical_zmod (p : ℕ) [NeZero p] : Canonical (ZMod p) := by
  intro bytes x h
  unfold ByteCodec.ofBytesList? at h
  split at h
  · rw [ByteCodec.ofBytes?_zmod, CanonicalNat.ofNat?_eq_some_iff] at h
    have hx : x.val = ofVecLE (⟨bytes.toArray, by assumption⟩ : Vector UInt8 (bytesFor p)) := h.2
    rw [ByteCodec.toBytes_zmod, hx, toVecLE_ofVecLE]
    rfl
  · exact absurd h (by simp)

/-- Bytes that decode as `count` elements of a canonical codec are the bytes of those elements,
one after another. This is the converse of `ByteCodec.decodeList_encodeList`. -/
theorem encodeList_of_decodeList {F : Type*} [ByteCodec F] (hF : Canonical F) :
    ∀ (count : ℕ) (bytes : List UInt8) (xs : List F),
      ByteCodec.decodeList count bytes = some xs →
        ByteCodec.encodeList xs = bytes ∧ xs.length = count
  | 0, [], xs, h => by
    rw [ByteCodec.decodeList, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | 0, _ :: _, xs, h => by
    rw [ByteCodec.decodeList] at h
    exact absurd h (by simp)
  | count + 1, bytes, xs, h => by
    rw [ByteCodec.decodeList] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, rest, hrest, hcons⟩ := h
    rw [Option.some.injEq] at hcons
    subst hcons
    obtain ⟨hbytes, hlength⟩ := encodeList_of_decodeList hF count _ rest hrest
    refine ⟨?_, by rw [List.length_cons, hlength]⟩
    rw [ByteCodec.encodeList_cons, hF _ x hx, hbytes, List.take_append_drop]

/-- A vector of elements of a canonical codec has a canonical codec. -/
theorem canonical_vector {F : Type*} [ByteCodec F] (hF : Canonical F) (n : ℕ) :
    Canonical (Vector F n) := by
  intro bytes v h
  unfold ByteCodec.ofBytesList? at h
  split at h
  · change ((ByteCodec.decodeList n bytes).bind fun xs =>
      if h : xs.length = n then some (⟨xs.toArray, by simp only [List.size_toArray, h]⟩ :
        Vector F n) else none) = some v at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨xs, hxs, hv⟩ := h
    split at hv
    · rw [Option.some.injEq] at hv
      subst hv
      rw [ByteCodec.toList_toBytes_vector]
      exact (encodeList_of_decodeList hF n bytes xs hxs).1
    · exact absurd hv (by simp)
  · exact absurd h (by simp)

/-- An extension field of CompPoly over a field with a canonical codec has a canonical codec: the
bytes of an element are those of its coefficients. -/
theorem canonical_ext {F : Type*} {P : ExtensionParams F} [ByteCodec F] (hF : Canonical F) :
    Canonical (Ext P) := by
  intro bytes x h
  refine canonical_vector hF P.d bytes x.coeffs ?_
  unfold ByteCodec.ofBytesList? at h ⊢
  split at h
  · rename_i hlength
    change (ByteCodec.ofBytes? (F := Vector F P.d) ⟨bytes.toArray, _⟩).map Ext.mk = some x at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    split
    · exact hv
    · exact absurd hlength (by assumption)
  · exact absurd h (by simp)

/-- **An element of a canonical codec is read only from its own bytes.** If the element `x` is
read from the front of a stream and `rest` is left, then the stream is the bytes of `x` and then
`rest`. This is the converse of `DelimitedCodec.decode?_encode_append`. -/
theorem eq_encode_append_of_decode? {F : Type*} [ByteCodec F] (hF : Canonical F)
    {bytes : List UInt8} {x : F} {rest : List UInt8}
    (h : DelimitedCodec.decode? bytes = some (x, rest)) :
    bytes = DelimitedCodec.encode x ++ rest := by
  change (ByteCodec.ofBytesList? (bytes.take (ByteCodec.width F))).map
    (fun x => (x, bytes.drop (ByteCodec.width F))) = some (x, rest) at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨y, hy, hpair⟩ := h
  rw [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  rw [DelimitedCodec.encode_ofByteCodec, hF _ y hy, List.take_append_drop]

end PQZcash.Fields.Bytes

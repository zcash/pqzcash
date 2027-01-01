module

public import CompPoly.Data.Bytes.Delimited
public import CompPoly.Fields.Extension.Bytes
public import PQZcash.Fields.Bytes
public import PQZcash.Fields.Fp64

@[expose] public section

/-!
# The layout of a proof

A Hinoki proof is a string of bytes. `Proof` is that string cut into its parts, `Proof.decode?`
cuts it, and `Proof.encode` joins the parts again.

The layout is the table of a proof's parts in `writeups/PIOP.md` of halo2, "Witness commitment",
and the Rust is `to_bytes` and `from_bytes` in
`halo2_proofs/src/plonk/hinoki/proof/proof_encoding.rs`:

| Part | Bytes |
| --- | --- |
| Merkle root | 32 |
| Mixer seed | 32 |
| Two binding evaluations | 2 × 16 |
| Nonce of the first proof of work | 8 |
| Pallas stream | its length in 4 bytes, then the stream |
| fp64 bit sumcheck | 25 × 8, then 40 for each round |
| BitZ reduction stream | its length in 4 bytes, then the stream |
| Opening stream | its length in 4 bytes, then the stream |

Every integer is least significant byte first.

## What is proved

`Proof.decode?_eq_some_iff` says which bytes decode. At a shape, bytes decode to a proof exactly
if they are its encoding, the proof has that shape, and each of its streams fits the 4 bytes of
its length. So at one shape decoding and encoding are inverse to each other: a proof has one
string of bytes, and a string of bytes is at most one proof (`Proof.encode_inj`).

The specification refuses "trailing bytes, a Pallas or reduction stream whose length differs from
the key's, and a non-canonical fp64 coefficient", and an opening stream whose number of Merkle
siblings is not "between the smallest and largest multiproof for the key's query counts". The
first and the third are what makes a proof's string the only one: with a byte left over, or with
a coefficient that is not canonical, a second string would decode to the same proof.
`lt_modulus_of_decode?_fq2` states the third in the specification's terms: the coordinates of a
coefficient that is read are below the modulus. `§ A small proof` runs each refusal in the
kernel.

The shape is part of the statement. The bit sumcheck has no length of its own, so the same bytes
can be two proofs at two shapes, with the bytes of a round of one in a stream of the other. A
verifier decodes at the one shape that its key fixes.

## What is decoded

This is the frame of a proof, which is what `from_bytes` decodes. The three streams stay bytes:
the stages of the verifier read them as they run, and absorb what they read. The Pallas reduction
reads the Pallas stream and the BitZ reduction the reduction stream, and the ring switch and the
opening share the opening stream. The bit sumcheck is the one part that the frame decodes to
values, and a coefficient of it that is not canonical is refused here.

## What the key fixes

The key fixes the layout, and `ProofShape` holds what it fixes. Two numbers are the lengths of the
Pallas stream and of the BitZ reduction stream: decoding refuses a stream of another length. A
third is the number of rounds of the bit sumcheck, which says how many bytes that part takes.

The length of the opening stream varies with the number of Merkle siblings that BEEP sends,
between bounds that come from the key's query counts. `OpeningLengths` holds the bounds, and
decoding refuses an opening stream outside them. The stage that opens the commitment consumes
that stream exactly.

`Key.proofShape?` derives the shape from a key (`PQZcash/Hinoki/Key.lean`).
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompPoly.Extension
open PQZcash.Fields.Bytes PQZcash.Fields.Fp64

/-! ## Reading and writing the parts

The parts are read with CompPoly's `DelimitedCodec`: a decoder that takes one encoding from the
front of a stream and returns the rest. An element of the extension of the fp64 field has
CompPoly's codec. The two instances here are for an integer of 8 bytes and for a round of the bit
sumcheck. Bytes that are no value, and a stream behind its length, have the readers below.

Each reader has two laws. It reads back what was written, whatever follows. And it reads nothing
else: what it read, written again, is the front of the stream. -/

/-- Read `n` bytes from the front of a stream (`take` in the Rust). -/
def readBytes (n : ℕ) (bytes : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n ≤ bytes.length then some (bytes.take n, bytes.drop n) else none

/-- `readBytes` reads back the bytes that a stream starts with. -/
theorem readBytes_append (part rest : List UInt8) :
    readBytes part.length (part ++ rest) = some (part, rest) := by
  simp [readBytes]

/-- What `readBytes` reads is the front of the stream, and it has the length asked for. -/
theorem eq_append_of_readBytes {n : ℕ} {bytes part rest : List UInt8}
    (h : readBytes n bytes = some (part, rest)) : bytes = part ++ rest ∧ part.length = n := by
  unfold readBytes at h
  split at h
  · rename_i hn
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(List.take_append_drop n bytes).symm, List.length_take_of_le hn⟩
  · exact absurd h (by simp)

/-- A list that is read as a vector is the list of that vector. -/
theorem toList_of_vectorOfList? {α : Type} {n : ℕ} {list : List α} {v : Vector α n}
    (h : vectorOfList? n list = some v) : v.toList = list := by
  unfold vectorOfList? at h
  split at h
  · rw [Option.some.injEq] at h
    subst h
    rfl
  · exact absurd h (by simp)

/-- Read `n` bytes from the front of a stream, as a vector. -/
def readVector (n : ℕ) (bytes : List UInt8) : Option (Vector UInt8 n × List UInt8) :=
  (readBytes n bytes).bind fun (part, rest) => (vectorOfList? n part).map fun v => (v, rest)

/-- `readVector` reads back the vector that a stream starts with. -/
theorem readVector_append {n : ℕ} (v : Vector UInt8 n) (rest : List UInt8) :
    readVector n (v.toList ++ rest) = some (v, rest) := by
  have h := readBytes_append v.toList rest
  rw [Vector.length_toList] at h
  simp [readVector, h]

/-- The vector that `readVector` reads is the front of the stream. -/
theorem eq_append_of_readVector {n : ℕ} {bytes : List UInt8} {v : Vector UInt8 n}
    {rest : List UInt8} (h : readVector n bytes = some (v, rest)) : bytes = v.toList ++ rest := by
  unfold readVector at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨part, rest'⟩, hread, hvector⟩ := h
  rw [Option.map_eq_some_iff] at hvector
  obtain ⟨w, hw, hpair⟩ := hvector
  rw [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  rw [toList_of_vectorOfList? hw]
  exact (eq_append_of_readBytes hread).1

/-- A stream: its length in 4 bytes, least significant first, then its bytes (`write_stream`). -/
def writeStream (stream : List UInt8) : List UInt8 := toListLE 4 stream.length ++ stream

/-- Read a stream: 4 bytes of length, then that many bytes (`read_stream`). -/
def readStream (bytes : List UInt8) : Option (List UInt8 × List UInt8) :=
  (readBytes 4 bytes).bind fun (length, rest) => readBytes (ofListLE length) rest

/-- `readStream` reads back the stream that a stream of bytes starts with, if its length fits in 4
bytes. The Rust does not write a longer one. -/
theorem readStream_append {stream : List UInt8} (h : stream.length < 2 ^ 32)
    (rest : List UInt8) : readStream (writeStream stream ++ rest) = some (stream, rest) := by
  have hread := readBytes_append (toListLE 4 stream.length) (stream ++ rest)
  rw [length_toListLE] at hread
  have hfits : stream.length < 256 ^ 4 := by
    have h256 : (256 : ℕ) ^ 4 = 2 ^ 32 := by norm_num
    rw [h256]
    exact h
  rw [readStream, writeStream, List.append_assoc, hread, Option.bind_some]
  simp only [ofListLE_toListLE_of_lt hfits]
  exact readBytes_append stream rest

/-- The stream that `readStream` reads, behind its length, is the front of the bytes, and its
length fits in 4 bytes. -/
theorem eq_append_of_readStream {bytes stream rest : List UInt8}
    (h : readStream bytes = some (stream, rest)) :
    bytes = writeStream stream ++ rest ∧ stream.length < 2 ^ 32 := by
  unfold readStream at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨length, rest'⟩, hlength, hstream⟩ := h
  obtain ⟨hbytes, hfour⟩ := eq_append_of_readBytes hlength
  obtain ⟨hrest, hcount⟩ := eq_append_of_readBytes hstream
  have hbound := ofListLE_lt length
  rw [hfour] at hbound
  have hprefix : toListLE 4 stream.length = length := by
    rw [hcount, ← hfour]
    exact toListLE_ofListLE length
  refine ⟨?_, ?_⟩
  · rw [hbytes, hrest, writeStream, hprefix, List.append_assoc]
  · rw [hcount]
    have h256 : (256 : ℕ) ^ 4 = 2 ^ 32 := by norm_num
    rw [← h256]
    exact hbound

/-- An integer of 8 bytes, least significant byte first: a `u64` of the Rust. Every such integer
has an encoding, and every 8 bytes are one. -/
scoped instance : DelimitedCodec UInt64 where
  encode n := encodeU64 n.toNat
  decode? bytes := (decodeU64? bytes).map fun (n, rest) => (UInt64.ofNat n, rest)
  Valid _ := True
  decode?_encode_append n rest _ := by
    simp [decodeU64?_encodeU64_append n.toNat_lt rest]

/-- An integer of 8 bytes is read back, whatever follows it. -/
theorem decode?_encode_u64 (n : UInt64) (rest : List UInt8) :
    decode? (encode n ++ rest) = some (n, rest) :=
  decode?_encode_append n rest trivial

/-- An integer of 8 bytes takes 8 bytes. -/
theorem length_encode_u64 (n : UInt64) : (encode n).length = 8 := length_encodeU64 n.toNat

/-- The integer of 8 bytes that is read is the front of the stream. -/
theorem eq_append_of_decode?_u64 {bytes : List UInt8} {n : UInt64} {rest : List UInt8}
    (h : decode? bytes = some (n, rest)) : bytes = encode n ++ rest := by
  change (decodeU64? bytes).map (fun (m, rest) => (UInt64.ofNat m, rest)) = some (n, rest) at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨m, rest'⟩, hm, hpair⟩ := h
  rw [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  unfold decodeU64? at hm
  split at hm
  · rename_i h8
    rw [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hlength : (bytes.take 8).length = 8 := List.length_take_of_le h8
    have hbound := ofListLE_lt (bytes.take 8)
    rw [hlength] at hbound
    have hnat : (UInt64.ofNat (ofListLE (bytes.take 8))).toNat = ofListLE (bytes.take 8) := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by norm_num at hbound ⊢; exact hbound)
    have hfront : encode (UInt64.ofNat (ofListLE (bytes.take 8))) = bytes.take 8 := by
      change toListLE 8 (UInt64.ofNat (ofListLE (bytes.take 8))).toNat = bytes.take 8
      rw [hnat]
      have := toListLE_ofListLE (bytes.take 8)
      rwa [hlength] at this
    rw [hfront, List.take_append_drop]
  · exact absurd hm (by simp)

/-- Reading `count` values reads only their encodings, one after another, if reading one value
reads only its encoding. This is the converse of `DelimitedCodec.decodeN?_encodeList_append`. -/
theorem eq_append_of_decodeN? {α : Type} [DelimitedCodec α]
    (h : ∀ (bytes : List UInt8) (x : α) (rest : List UInt8),
      decode? bytes = some (x, rest) → bytes = encode x ++ rest) :
    ∀ (count : ℕ) (bytes : List UInt8) (xs : List α) (rest : List UInt8),
      decodeN? count bytes = some (xs, rest) → bytes = encodeList xs ++ rest ∧ xs.length = count
  | 0, bytes, xs, rest, hd => by
    rw [decodeN?, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨rfl, rfl⟩
  | count + 1, bytes, xs, rest, hd => by
    rw [decodeN?] at hd
    simp only [Option.bind_eq_some_iff] at hd
    obtain ⟨⟨x, rest₁⟩, hx, ⟨xs', rest₂⟩, hxs, hpair⟩ := hd
    rw [Option.some.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    obtain ⟨hrest, hlength⟩ := eq_append_of_decodeN? h count rest₁ xs' rest₂ hxs
    refine ⟨?_, by rw [List.length_cons, hlength]⟩
    rw [h bytes x rest₁ hx, hrest, encodeList_cons, List.append_assoc]

/-- The values of a list take the same number of bytes each, so the list takes that many for each
of its values. -/
theorem length_encodeList {α : Type} [DelimitedCodec α] {width : ℕ}
    (h : ∀ x : α, (encode x).length = width) (xs : List α) :
    (encodeList xs).length = xs.length * width := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [encodeList_cons, List.length_append, h, ih, List.length_cons]; ring

/-! ## The fp64 bit sumcheck

A coefficient of the sumcheck is an element of the extension of the fp64 field. Its bytes are
CompPoly's encoding of an extension field over `ZMod`, and `encode_ofCoordinates` says that this
is the encoding of `writeups/PIOP.md`, "Pallas gates, lookups, and the bit sumcheck": two
coordinates of 8 bytes, each below the modulus, with the coefficient of `u` second. -/

/-- An element of the fp64 field is 8 bytes: its least residue, least significant byte first. -/
theorem toList_toBytes_fq (a : Fq) : (ByteCodec.toBytes a).toList = toListLE 8 a.val := by
  have h8 : bytesFor modulus = 8 := by decide
  show toListLE (bytesFor modulus) a.val = toListLE 8 a.val
  rw [h8]

/-- **The bytes of an element of the extension** `a + b u` are the 8 bytes of `a` and then the 8
bytes of `b` (`Fq2::to_bytes` in `halo2_proofs/src/plonk/hinoki/fp64_field.rs`). -/
theorem encode_ofCoordinates (a b : Fq) :
    encode (ofCoordinates a b) = toListLE 8 a.val ++ toListLE 8 b.val := by
  rw [encode_ofByteCodec, Ext.toBytes_eq, ByteCodec.toList_toBytes_vector, coeffs_ofCoordinates]
  simp only [ByteCodec.encodeList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    toList_toBytes_fq]

/-- An element of the extension of the fp64 field is read back, whatever follows it. -/
theorem decode?_encode_fq2 (x : Fq2) (rest : List UInt8) :
    decode? (encode x ++ rest) = some (x, rest) :=
  decode?_encode_append x rest trivial

/-- An element of the extension of the fp64 field takes 16 bytes. -/
theorem length_encode_fq2 (x : Fq2) : (encode x).length = 16 := by
  rw [← ofCoordinates_coeff x, encode_ofCoordinates, List.length_append, length_toListLE,
    length_toListLE]

/-- The element of the extension that is read is the front of the stream: the codec of the
extension is canonical, since that of the integers modulo the modulus is. -/
theorem eq_append_of_decode?_fq2 {bytes : List UInt8} {x : Fq2} {rest : List UInt8}
    (h : decode? bytes = some (x, rest)) : bytes = encode x ++ rest :=
  eq_encode_append_of_decode? (canonical_ext (canonical_zmod modulus)) h

/-- **A coefficient that is read is canonical.** If an element of the extension is read from a
stream, the stream starts with its two coordinates, which are integers of 8 bytes below the
modulus. So bytes with a coordinate that is not below the modulus are refused, as
`writeups/PIOP.md` has it: "an element … is two 8-byte coordinates, each below `q`"
(`Fq2::from_bytes`). -/
theorem lt_modulus_of_decode?_fq2 {bytes : List UInt8} {x : Fq2} {rest : List UInt8}
    (h : decode? bytes = some (x, rest)) :
    ofListLE (bytes.take 8) < modulus ∧ ofListLE ((bytes.drop 8).take 8) < modulus := by
  have hbytes := eq_append_of_decode?_fq2 h
  rw [← ofCoordinates_coeff x, encode_ofCoordinates, List.append_assoc] at hbytes
  have hfits : ∀ c : Fq, c.val < 256 ^ 8 := fun c =>
    lt_trans (ZMod.val_lt c) (by unfold modulus; norm_num)
  rw [hbytes, List.take_left' (length_toListLE 8 _), List.drop_left' (length_toListLE 8 _),
    List.take_left' (length_toListLE 8 _), ofListLE_toListLE_of_lt (hfits _),
    ofListLE_toListLE_of_lt (hfits _)]
  exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

/-- A round of the fp64 bit sumcheck, as a proof holds it (`Round` in
`halo2_proofs/src/plonk/hinoki/proof/reductions/sumcheck.rs`): the constant and the quadratic
coefficient of the round's polynomial, and the nonce of the round's proof of work
(`writeups/PIOP.md`, "Pallas gates, lookups, and the bit sumcheck"). -/
structure BitRound where
  /-- The constant coefficient of the round's polynomial. -/
  constant : Fq2
  /-- The quadratic coefficient of the round's polynomial. -/
  quadratic : Fq2
  /-- The nonce of the round's proof of work. -/
  nonce : UInt64

/-- A round is 40 bytes: the two coefficients, 16 bytes each, and the nonce. A coordinate of a
coefficient that is not below the modulus of the fp64 field is refused (`Fq2::from_bytes`), which
is `lt_modulus_of_decode?_fq2`. -/
instance : DelimitedCodec BitRound where
  encode r := encode r.constant ++ encode r.quadratic ++ encode r.nonce
  decode? bytes :=
    (decode? bytes).bind fun ((constant : Fq2), rest) =>
      (decode? rest).bind fun ((quadratic : Fq2), rest) =>
        (decode? rest).map fun ((nonce : UInt64), rest) =>
          ({ constant := constant, quadratic := quadratic, nonce := nonce }, rest)
  Valid _ := True
  decode?_encode_append r rest _ := by
    simp [List.append_assoc, decode?_encode_fq2, decode?_encode_u64]

/-- A round takes 40 bytes. -/
theorem length_encode_round (r : BitRound) : (encode r).length = 40 := by
  change (encode r.constant ++ encode r.quadratic ++ encode r.nonce).length = 40
  rw [List.length_append, List.length_append, length_encode_fq2, length_encode_fq2,
    length_encode_u64]

/-- The round that is read is the front of the stream. -/
theorem eq_append_of_decode?_round {bytes : List UInt8} {r : BitRound} {rest : List UInt8}
    (h : decode? bytes = some (r, rest)) : bytes = encode r ++ rest := by
  change ((decode? bytes).bind fun ((constant : Fq2), rest) =>
    (decode? rest).bind fun ((quadratic : Fq2), rest) =>
      (decode? rest).map fun ((nonce : UInt64), rest) =>
        (({ constant := constant, quadratic := quadratic, nonce := nonce } : BitRound), rest))
    = some (r, rest) at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨constant, rest₁⟩, hconstant, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨quadratic, rest₂⟩, hquadratic, h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨nonce, rest₃⟩, hnonce, hpair⟩ := h
  rw [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  rw [eq_append_of_decode?_fq2 hconstant, eq_append_of_decode?_fq2 hquadratic,
    eq_append_of_decode?_u64 hnonce]
  change _ = (encode constant ++ encode quadratic ++ encode nonce) ++ rest₃
  simp only [List.append_assoc]

/-- The fp64 bit sumcheck's part of a proof (`Proof` in
`halo2_proofs/src/plonk/hinoki/proof/reductions/fp64_bit_sumcheck.rs`). -/
structure BitSumcheckProof where
  /-- The 25 bridge column sums, an integer of 8 bytes each. -/
  columns : Vector UInt64 25
  /-- The rounds, one for each coordinate of a bit address in the witness grid. -/
  rounds : List BitRound

/-- The part as bytes: the columns, then the rounds (`write`). -/
def BitSumcheckProof.encode (b : BitSumcheckProof) : List UInt8 :=
  encodeList b.columns.toList ++ encodeList b.rounds

/-- Read the part, for a sumcheck of `rounds` rounds (`read`). -/
def BitSumcheckProof.read (rounds : ℕ) (bytes : List UInt8) :
    Option (BitSumcheckProof × List UInt8) :=
  (decodeN? 25 bytes).bind fun ((columns : List UInt64), rest) =>
    (vectorOfList? 25 columns).bind fun columns =>
      (decodeN? rounds rest).map fun ((rounds : List BitRound), rest) =>
        ({ columns := columns, rounds := rounds }, rest)

/-- `BitSumcheckProof.read` reads back the part that a stream starts with. -/
theorem BitSumcheckProof.read_append (b : BitSumcheckProof) (rest : List UInt8) :
    BitSumcheckProof.read b.rounds.length (b.encode ++ rest) = some (b, rest) := by
  have hcolumns := decodeN?_encodeList_append (l := b.columns.toList) (fun _ _ => trivial)
    (encodeList b.rounds ++ rest)
  rw [Vector.length_toList] at hcolumns
  have hrounds := decodeN?_encodeList_append (l := b.rounds) (fun _ _ => trivial) rest
  simp [BitSumcheckProof.read, BitSumcheckProof.encode, List.append_assoc, hcolumns, hrounds]

/-- The part that `BitSumcheckProof.read` reads is the front of the stream, and it has the number
of rounds asked for. -/
theorem BitSumcheckProof.eq_append_of_read {rounds : ℕ} {bytes : List UInt8}
    {b : BitSumcheckProof} {rest : List UInt8}
    (h : BitSumcheckProof.read rounds bytes = some (b, rest)) :
    bytes = b.encode ++ rest ∧ b.rounds.length = rounds := by
  unfold BitSumcheckProof.read at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨columns, rest₁⟩, hcolumns, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨vector, hvector, h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨list, rest₂⟩, hlist, hpair⟩ := h
  rw [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨hbytes, -⟩ :=
    eq_append_of_decodeN? (fun _ _ _ => eq_append_of_decode?_u64) 25 bytes columns rest₁ hcolumns
  obtain ⟨hrest, hlength⟩ :=
    eq_append_of_decodeN? (fun _ _ _ => eq_append_of_decode?_round) rounds rest₁ list rest₂ hlist
  have htoList : vector.toList = columns := toList_of_vectorOfList? hvector
  refine ⟨?_, hlength⟩
  rw [hbytes, hrest, BitSumcheckProof.encode, htoList, List.append_assoc]

/-- The part takes 200 bytes for its columns and 40 for each round. -/
theorem BitSumcheckProof.length_encode (b : BitSumcheckProof) :
    b.encode.length = 200 + 40 * b.rounds.length := by
  rw [BitSumcheckProof.encode, List.length_append, length_encodeList length_encode_u64,
    length_encodeList length_encode_round, Vector.length_toList]
  ring

/-! ## The proof -/

/-- A proof, cut into the parts of its layout (`HinokiProof`). -/
structure Proof where
  /-- The Merkle root of the witness commitment. -/
  root : Vector UInt8 32
  /-- The seed of the mask mixer. -/
  mixerSeed : Vector UInt8 32
  /-- The two binding evaluations, 16 bytes each. -/
  bindingValues : Vector UInt8 32
  /-- The nonce of the first proof of work. -/
  nonce : UInt64
  /-- The Pallas stream, which the masked Pallas reduction reads. -/
  pallas : List UInt8
  /-- The fp64 bit sumcheck. -/
  bits : BitSumcheckProof
  /-- The BitZ reduction stream. -/
  reduction : List UInt8
  /-- The opening stream: the binary hash sumcheck, the ring switch, and the BEEP proof. -/
  opening : List UInt8

/-- The lengths of the opening stream that a key takes. Every opening stream has `fixed` bytes:
the binary hash sumcheck, the ring switch, and what BEEP sends but its Merkle hashes. The hashes
follow, of 32 bytes each, and their number varies with the queried positions between two bounds
(`writeups/PIOP.md`, "Witness commitment"; `proof_lengths` in
`halo2_proofs/src/plonk/hinoki/pcs/mod.rs` and `accepts_proof_len` in `pcs/beep/mod.rs`). -/
structure OpeningLengths where
  /-- The bytes that every opening stream has. -/
  fixed : ℕ
  /-- The least number of Merkle hashes. -/
  minHashes : ℕ
  /-- The greatest number of Merkle hashes. -/
  maxHashes : ℕ
  deriving DecidableEq

/-- Whether `length` bytes is one of the lengths of an opening stream. -/
def OpeningLengths.takes (o : OpeningLengths) (length : ℕ) : Bool :=
  o.fixed ≤ length && (length - o.fixed) % 32 == 0
    && o.minHashes ≤ (length - o.fixed) / 32 && (length - o.fixed) / 32 ≤ o.maxHashes

/-- The lengths that are taken are the fixed bytes with a number of hashes within the bounds. -/
theorem OpeningLengths.takes_iff (o : OpeningLengths) (length : ℕ) :
    o.takes length = true
      ↔ ∃ hashes, o.minHashes ≤ hashes ∧ hashes ≤ o.maxHashes
        ∧ length = o.fixed + 32 * hashes := by
  simp only [takes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hfixed, hmod⟩, hmin⟩, hmax⟩
    exact ⟨(length - o.fixed) / 32, hmin, hmax, by omega⟩
  · rintro ⟨hashes, hmin, hmax, rfl⟩
    have hquotient : (o.fixed + 32 * hashes - o.fixed) / 32 = hashes := by omega
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [hquotient]
      exact hmin
    · rw [hquotient]
      exact hmax

/-- What the layout of a proof takes from the key. -/
structure ProofShape where
  /-- The number of rounds of the fp64 bit sumcheck: the base-two logarithm of the number of bits
  of the witness grid. -/
  rounds : ℕ
  /-- The length of the Pallas stream. -/
  pallas : ℕ
  /-- The length of the BitZ reduction stream. -/
  reduction : ℕ
  /-- The lengths of the opening stream that the key takes. -/
  opening : OpeningLengths
  deriving DecidableEq

/-- The proof as bytes (`to_bytes`). -/
def Proof.encode (p : Proof) : List UInt8 :=
  p.root.toList ++ p.mixerSeed.toList ++ p.bindingValues.toList ++ DelimitedCodec.encode p.nonce
    ++ writeStream p.pallas ++ p.bits.encode ++ writeStream p.reduction ++ writeStream p.opening

/-- Decode a proof for a key with the shape `shape` (`from_bytes`). It is refused if a part is
short, if bytes are left over, if a coefficient of the bit sumcheck is not canonical, if the
Pallas stream or the BitZ reduction stream has another length than the key's, or if the opening
stream has none of the key's lengths. -/
def Proof.decode? (shape : ProofShape) (bytes : List UInt8) : Option Proof :=
  (readVector 32 bytes).bind fun (root, bytes) =>
  (readVector 32 bytes).bind fun (mixerSeed, bytes) =>
  (readVector 32 bytes).bind fun (bindingValues, bytes) =>
  (DelimitedCodec.decode? bytes).bind fun ((nonce : UInt64), bytes) =>
  (readStream bytes).bind fun (pallas, bytes) =>
  (BitSumcheckProof.read shape.rounds bytes).bind fun (bits, bytes) =>
  (readStream bytes).bind fun (reduction, bytes) =>
  (readStream bytes).bind fun (opening, bytes) =>
    if bytes.isEmpty && pallas.length == shape.pallas && reduction.length == shape.reduction
        && shape.opening.takes opening.length then
      some {
        root := root
        mixerSeed := mixerSeed
        bindingValues := bindingValues
        nonce := nonce
        pallas := pallas
        bits := bits
        reduction := reduction
        opening := opening }
    else none

/-- A proof has a shape: its bit sumcheck has the shape's rounds, its Pallas stream and its BitZ
reduction stream have the shape's lengths, and its opening stream has one of the shape's. -/
def Proof.HasShape (p : Proof) (shape : ProofShape) : Prop :=
  p.bits.rounds.length = shape.rounds ∧ p.pallas.length = shape.pallas
    ∧ p.reduction.length = shape.reduction ∧ shape.opening.takes p.opening.length = true

/-- The length of each stream of a proof fits in the 4 bytes that the layout gives it. -/
def Proof.Encodable (p : Proof) : Prop :=
  p.pallas.length < 2 ^ 32 ∧ p.reduction.length < 2 ^ 32 ∧ p.opening.length < 2 ^ 32

/-- **Decoding an encoded proof gives it back**, at a shape that the proof has, if the length of
each of its streams fits in 4 bytes. -/
theorem Proof.decode?_encode {p : Proof} {shape : ProofShape} (h : p.Encodable)
    (hshape : p.HasShape shape) : Proof.decode? shape p.encode = some p := by
  obtain ⟨hpallas, hreduction, hopening⟩ := h
  obtain ⟨rounds, pallas, reduction, opening⟩ := shape
  obtain ⟨rfl, rfl, rfl, htakes⟩ := hshape
  have hlast := readStream_append hopening []
  rw [List.append_nil] at hlast
  simp only at htakes
  simp [Proof.decode?, Proof.encode, List.append_assoc, readVector_append,
    decode?_encode_u64, readStream_append hpallas, readStream_append hreduction,
    BitSumcheckProof.read_append, hlast, htakes]

/-- **Decoding accepts only the encoding.** If bytes decode to a proof at a shape, then they are
the encoding of that proof, the proof has that shape, and its streams fit their lengths. A decoder
without one of the refusals of `Proof.decode?` would not have this: bytes left over, or a
coefficient that is not canonical, would give the proof a second string of bytes. -/
theorem Proof.eq_encode_of_decode? {shape : ProofShape} {bytes : List UInt8} {p : Proof}
    (h : Proof.decode? shape bytes = some p) :
    bytes = p.encode ∧ p.HasShape shape ∧ p.Encodable := by
  unfold Proof.decode? at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨root, bytes₁⟩, hroot, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨mixerSeed, bytes₂⟩, hmixerSeed, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨bindingValues, bytes₃⟩, hbindingValues, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨nonce, bytes₄⟩, hnonce, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨pallas, bytes₅⟩, hpallas, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨bits, bytes₆⟩, hbits, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨reduction, bytes₇⟩, hreduction, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨opening, bytes₈⟩, hopening, h⟩ := h
  dsimp only at h
  split at h
  · rename_i hchecks
    rw [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hchecks
    obtain ⟨⟨⟨hempty, hpallasLength⟩, hreductionLength⟩, htakes⟩ := hchecks
    obtain ⟨hpallasBytes, hpallasFits⟩ := eq_append_of_readStream hpallas
    obtain ⟨hbitsBytes, hrounds⟩ := BitSumcheckProof.eq_append_of_read hbits
    obtain ⟨hreductionBytes, hreductionFits⟩ := eq_append_of_readStream hreduction
    obtain ⟨hopeningBytes, hopeningFits⟩ := eq_append_of_readStream hopening
    refine ⟨?_, ?_, hpallasFits, hreductionFits, hopeningFits⟩
    · rw [eq_append_of_readVector hroot, eq_append_of_readVector hmixerSeed,
        eq_append_of_readVector hbindingValues, eq_append_of_decode?_u64 hnonce, hpallasBytes,
        hbitsBytes, hreductionBytes, hopeningBytes, hempty, List.append_nil]
      simp only [Proof.encode, List.append_assoc]
    · exact ⟨hrounds, hpallasLength, hreductionLength, htakes⟩
  · exact absurd h (by simp)

/-- **The bytes that decode.** At a shape, bytes decode to a proof exactly if they are its
encoding, the proof has that shape, and its streams fit their lengths. So decoding and encoding
are inverse to each other at a shape, on the strings that decode. -/
theorem Proof.decode?_eq_some_iff {shape : ProofShape} {bytes : List UInt8} {p : Proof} :
    Proof.decode? shape bytes = some p
      ↔ bytes = p.encode ∧ p.HasShape shape ∧ p.Encodable := by
  refine ⟨Proof.eq_encode_of_decode?, ?_⟩
  rintro ⟨rfl, hshape, hfits⟩
  exact Proof.decode?_encode hfits hshape

/-- At one shape, a string of bytes is the encoding of one proof only: two proofs that have a
shape and the same bytes are the same. At two shapes it is not so, as the module's note has it. -/
theorem Proof.encode_inj {p q : Proof} {shape : ProofShape} (hp : p.Encodable) (hq : q.Encodable)
    (hpshape : p.HasShape shape) (hqshape : q.HasShape shape) (h : p.encode = q.encode) :
    p = q := by
  have hdecode := Proof.decode?_encode hp hpshape
  rw [h, Proof.decode?_encode hq hqshape, Option.some.injEq] at hdecode
  exact hdecode.symm

/-! ## Where the parts are

What the bytes of a proof hold from the offset of each part. The offsets are those of
`HinokiProof::stage_offset` in the Rust, at which a stage of the verifier starts to read. The
checks of `PQZcash/Hinoki/Capture/Replay.lean` read a proof at these offsets, and
`PQZcash/Hinoki/Capture/Proof.lean` uses the lemmas here to show that they read the parts. -/

/-- The bytes of a proof, part after part. -/
theorem Proof.encode_eq (p : Proof) :
    p.encode = p.root.toList ++ (p.mixerSeed.toList ++ (p.bindingValues.toList
      ++ (DelimitedCodec.encode p.nonce ++ (writeStream p.pallas ++ (p.bits.encode
      ++ (writeStream p.reduction ++ writeStream p.opening)))))) := by
  simp only [Proof.encode, List.append_assoc]

/-- Dropping the length of a list and `k` more from the list with another after it drops `k` from
the other. -/
private theorem drop_append_of_length {front back : List UInt8} {n : ℕ} (h : front.length = n)
    (k : ℕ) : (front ++ back).drop (n + k) = back.drop k := by
  subst h
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    Nat.add_sub_cancel_left]

/-- A proof starts with its root. -/
theorem Proof.take_encode_root (p : Proof) : p.encode.take 32 = p.root.toList := by
  rw [Proof.encode_eq, List.take_left' p.root.length_toList]

/-- The mixer seed is the 32 bytes of a proof from byte 32. -/
theorem Proof.take_encode_mixerSeed (p : Proof) :
    (p.encode.drop 32).take 32 = p.mixerSeed.toList := by
  rw [Proof.encode_eq, List.drop_left' p.root.length_toList,
    List.take_left' p.mixerSeed.length_toList]

/-- The binding values are the 32 bytes of a proof from byte 64. -/
theorem Proof.take_encode_bindingValues (p : Proof) :
    (p.encode.drop 64).take 32 = p.bindingValues.toList := by
  rw [Proof.encode_eq, show (64 : ℕ) = 32 + 32 from rfl,
    drop_append_of_length p.root.length_toList, List.drop_left' p.mixerSeed.length_toList,
    List.take_left' p.bindingValues.length_toList]

/-- The bytes of a proof from byte 96: the nonce, and then the Pallas stream and what follows. -/
theorem Proof.drop_encode_nonce (p : Proof) :
    p.encode.drop 96 = DelimitedCodec.encode p.nonce ++ (writeStream p.pallas ++ (p.bits.encode
      ++ (writeStream p.reduction ++ writeStream p.opening))) := by
  rw [Proof.encode_eq, show (96 : ℕ) = 32 + (32 + 32) from rfl,
    drop_append_of_length p.root.length_toList, drop_append_of_length p.mixerSeed.length_toList,
    List.drop_left' p.bindingValues.length_toList]

/-- The bytes of a proof from byte 104: the Pallas stream behind its length, and what follows. -/
theorem Proof.drop_encode_pallas (p : Proof) :
    p.encode.drop 104 = writeStream p.pallas ++ (p.bits.encode
      ++ (writeStream p.reduction ++ writeStream p.opening)) := by
  have h := congrArg (List.drop 8) p.drop_encode_nonce
  rwa [List.drop_drop, List.drop_left' (length_encode_u64 p.nonce)] at h

/-- The bytes of a proof after its Pallas stream: the bit sumcheck, and what follows. -/
theorem Proof.drop_encode_bits (p : Proof) :
    p.encode.drop (108 + p.pallas.length) = p.bits.encode
      ++ (writeStream p.reduction ++ writeStream p.opening) := by
  have h := congrArg (List.drop (4 + p.pallas.length)) p.drop_encode_pallas
  rw [List.drop_drop] at h
  rw [show 108 + p.pallas.length = 104 + (4 + p.pallas.length) by omega, h, writeStream,
    List.append_assoc, drop_append_of_length (length_toListLE 4 _),
    List.drop_left' rfl]

/-- The bytes of a proof after its bit sumcheck: the BitZ reduction stream behind its length, and
then the opening stream behind its own. -/
theorem Proof.drop_encode_reduction (p : Proof) :
    p.encode.drop (108 + p.pallas.length + (200 + 40 * p.bits.rounds.length))
      = writeStream p.reduction ++ writeStream p.opening := by
  have h := congrArg (List.drop (200 + 40 * p.bits.rounds.length)) p.drop_encode_bits
  rw [List.drop_drop] at h
  rw [h, List.drop_left' p.bits.length_encode]

/-! ## A small proof

The refusals of `Proof.decode?`, on a proof that is small enough for the kernel to decode: a few
bytes in each stream, and one round. All are checked by `decide +kernel`, so they add nothing to
what is trusted. A captured proof is too long for that, and the fixtures decode each one with
`native_decide`. -/

/-- A proof with a few bytes in each stream and one round of the bit sumcheck. Its opening stream
is 3 bytes and two hashes. -/
def testProof : Proof where
  root := Vector.replicate 32 1
  mixerSeed := Vector.replicate 32 2
  bindingValues := Vector.replicate 32 3
  nonce := 7
  pallas := [4, 5]
  bits := {
    columns := Vector.replicate 25 9
    rounds := [{ constant := ofCoordinates 1 2, quadratic := ofCoordinates 3 4, nonce := 5 }] }
  reduction := [6]
  opening := [7, 8, 9] ++ List.replicate 64 0

/-- A shape that the small proof has: one round, a Pallas stream of 2 bytes, a BitZ reduction
stream of 1, and an opening stream of 3 bytes and from one to three hashes. -/
def testShape : ProofShape where
  rounds := 1
  pallas := 2
  reduction := 1
  opening := { fixed := 3, minHashes := 1, maxHashes := 3 }

/-- The bytes of `testProof` with the first coordinate of its round set to `value`. The coordinate
is the 8 bytes from byte 310: after the 104 bytes of the root, the mixer seed, the binding values
and the nonce, the 4 and the 2 bytes of the Pallas stream, and the 200 bytes of the columns. -/
def testProofWith (value : ℕ) : List UInt8 :=
  testProof.encode.take 310 ++ toListLE 8 value ++ testProof.encode.drop 318

/-- The small proof is 426 bytes. -/
example : testProof.encode.length = 426 := by decide +kernel

/-- The small proof decodes at its shape. -/
example : (Proof.decode? testShape testProof.encode).isSome = true := by decide +kernel

/-- With a byte after it, it is refused: bytes are left over. -/
example : (Proof.decode? testShape (testProof.encode ++ [0])).isSome = false := by
  decide +kernel

/-- With its last byte left out, it is refused: its last stream is short. -/
example : (Proof.decode? testShape testProof.encode.dropLast).isSome = false := by
  decide +kernel

/-- For a key with another length of the Pallas stream, it is refused. -/
example : (Proof.decode? { testShape with pallas := 3 } testProof.encode).isSome = false := by
  decide +kernel

/-- For a key with another length of the BitZ reduction stream, it is refused. -/
example : (Proof.decode? { testShape with reduction := 2 } testProof.encode).isSome = false := by
  decide +kernel

/-- For a key whose opening streams have three hashes at least, it is refused: it has two. -/
example :
    (Proof.decode? { testShape with opening := { fixed := 3, minHashes := 3, maxHashes := 5 } }
      testProof.encode).isSome = false := by
  decide +kernel

/-- For a key whose opening streams have one hash at most, it is refused. -/
example :
    (Proof.decode? { testShape with opening := { fixed := 3, minHashes := 0, maxHashes := 1 } }
      testProof.encode).isSome = false := by
  decide +kernel

/-- For a key whose opening streams have 4 bytes before the hashes, it is refused: the 63 bytes
after them are not whole hashes. -/
example :
    (Proof.decode? { testShape with opening := { fixed := 4, minHashes := 0, maxHashes := 5 } }
      testProof.encode).isSome = false := by
  decide +kernel

/-- For a key whose opening streams have 68 bytes before the hashes, it is refused: its opening
stream is shorter. -/
example :
    (Proof.decode? { testShape with opening := { fixed := 68, minHashes := 0, maxHashes := 5 } }
      testProof.encode).isSome = false := by
  decide +kernel

/-- With a coordinate equal to the modulus of the fp64 field, it is refused: the coefficient is
not canonical. -/
example : (Proof.decode? testShape (testProofWith modulus)).isSome = false := by
  decide +kernel

/-- With that coordinate one less, the largest value below the modulus, it decodes: only its being
canonical was refused. -/
example : (Proof.decode? testShape (testProofWith (modulus - 1))).isSome = true := by
  decide +kernel

/-! ## The same bytes at two shapes

`Proof.encode_inj` asks for one shape, and it has to. These two proofs are not the same and have
the same bytes. The first has no round, and a reduction stream of 41 bytes. The second reads the
first 40 bytes after the columns as a round, and its reduction stream is the last of those 41
bytes. -/

/-- A proof with no round. Its reduction stream is 36 zeros, then the 4 bytes of the length of a
stream of one byte, then one byte. -/
def testProofNoRound : Proof :=
  { testProof with
    bits := { columns := testProof.bits.columns, rounds := [] }
    reduction := List.replicate 36 0 ++ [1, 0, 0, 0] ++ [9] }

/-- A proof with one round, which is the 4 bytes of the length 41 and then 36 zeros, and with a
reduction stream of one byte. -/
def testProofOneRound : Proof :=
  { testProof with
    bits := {
      columns := testProof.bits.columns
      rounds := [{ constant := ofCoordinates 41 0, quadratic := ofCoordinates 0 0, nonce := 0 }] }
    reduction := [9] }

/-- The two proofs have the same bytes. -/
example : testProofNoRound.encode = testProofOneRound.encode := by decide +kernel

/-- They are not the same: one has no round and the other has one. -/
example :
    testProofNoRound.bits.rounds.length = 0 ∧ testProofOneRound.bits.rounds.length = 1 := by
  decide

end PQZcash.Hinoki

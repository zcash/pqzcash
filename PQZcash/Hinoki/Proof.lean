import CompPoly.Data.Bytes.Delimited
import CompPoly.Fields.Extension.Bytes
import PQZcash.Fields.Fp64

/-!
# The layout of a proof

A Hinoki proof is a string of bytes. `Proof` is that string cut into its parts, `Proof.decode?`
cuts it, and `Proof.encode` joins the parts again. `Proof.decode?_encode` says that decoding an
encoded proof gives it back.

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

## What is decoded

This is the frame of a proof, which is what `from_bytes` decodes. The three streams stay bytes:
each stage of the verifier reads its own stream as it runs, and absorbs what it reads. The bit
sumcheck is the one part that the frame decodes to values, and a coefficient of it that is not
canonical is refused here.

## What the key fixes

The key fixes three numbers of the layout, which `ProofShape` holds. Two are the lengths of the
Pallas stream and of the BitZ reduction stream: decoding refuses a stream of another length. The
third is the number of rounds of the bit sumcheck, which says how many bytes that part takes.
Nothing here derives them from a key: a caller gives them.

The length of the opening stream varies with the number of Merkle siblings that BEEP sends, between
bounds that come from the key's query counts. `from_bytes` checks those bounds, and
`Proof.decode?` does not: it takes an opening stream of any length. The stage that opens the
commitment consumes that stream exactly.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompPoly.Extension
open PQZcash.Fields.Fp64

/-! ## Reading and writing the parts

The parts are read with CompPoly's `DelimitedCodec`: a decoder that takes one encoding from the
front of a stream and returns the rest, with the law that it reads back what was encoded, whatever
follows. An element of the extension of the fp64 field has CompPoly's codec. The two instances
here are for an integer of 8 bytes and for a round of the bit sumcheck. Bytes that are no value,
and a stream behind its length, have the readers below, each with the same law. -/

/-- Read `n` bytes from the front of a stream (`take` in the Rust). -/
def readBytes (n : ℕ) (bytes : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n ≤ bytes.length then some (bytes.take n, bytes.drop n) else none

/-- `readBytes` reads back the bytes that a stream starts with. -/
theorem readBytes_append (part rest : List UInt8) :
    readBytes part.length (part ++ rest) = some (part, rest) := by
  simp [readBytes]

/-- Read `n` bytes from the front of a stream, as a vector. -/
def readVector (n : ℕ) (bytes : List UInt8) : Option (Vector UInt8 n × List UInt8) :=
  (readBytes n bytes).bind fun (part, rest) => (vectorOfList? n part).map fun v => (v, rest)

/-- `readVector` reads back the vector that a stream starts with. -/
theorem readVector_append {n : ℕ} (v : Vector UInt8 n) (rest : List UInt8) :
    readVector n (v.toList ++ rest) = some (v, rest) := by
  have h := readBytes_append v.toList rest
  rw [Vector.length_toList] at h
  simp [readVector, h]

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

/-- An integer of 8 bytes, least significant byte first: a `u64` of the Rust. Every such integer
has an encoding, and every 8 bytes are one. -/
instance : DelimitedCodec UInt64 where
  encode n := encodeU64 n.toNat
  decode? bytes := (decodeU64? bytes).map fun (n, rest) => (UInt64.ofNat n, rest)
  Valid _ := True
  decode?_encode_append n rest _ := by
    simp [decodeU64?_encodeU64_append n.toNat_lt rest]

/-- An integer of 8 bytes is read back, whatever follows it. -/
theorem decode?_encode_u64 (n : UInt64) (rest : List UInt8) :
    decode? (encode n ++ rest) = some (n, rest) :=
  decode?_encode_append n rest trivial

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
coefficient that is not below the modulus of the fp64 field is refused (`Fq2::from_bytes`). -/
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

/-- What the layout of a proof takes from the key. -/
structure ProofShape where
  /-- The number of rounds of the fp64 bit sumcheck: the base-two logarithm of the number of bits
  of the witness grid. -/
  rounds : ℕ
  /-- The length of the Pallas stream. -/
  pallas : ℕ
  /-- The length of the BitZ reduction stream. -/
  reduction : ℕ

/-- The proof as bytes (`to_bytes`). -/
def Proof.encode (p : Proof) : List UInt8 :=
  p.root.toList ++ p.mixerSeed.toList ++ p.bindingValues.toList ++ DelimitedCodec.encode p.nonce
    ++ writeStream p.pallas ++ p.bits.encode ++ writeStream p.reduction ++ writeStream p.opening

/-- Decode a proof for a key with the shape `shape` (`from_bytes`). It is refused if a part is
short, if bytes are left over, if a coefficient of the bit sumcheck is not canonical, or if the
Pallas stream or the BitZ reduction stream has another length than the key's. The bounds on the
length of the opening stream are not checked. -/
def Proof.decode? (shape : ProofShape) (bytes : List UInt8) : Option Proof :=
  (readVector 32 bytes).bind fun (root, bytes) =>
  (readVector 32 bytes).bind fun (mixerSeed, bytes) =>
  (readVector 32 bytes).bind fun (bindingValues, bytes) =>
  (DelimitedCodec.decode? bytes).bind fun ((nonce : UInt64), bytes) =>
  (readStream bytes).bind fun (pallas, bytes) =>
  (BitSumcheckProof.read shape.rounds bytes).bind fun (bits, bytes) =>
  (readStream bytes).bind fun (reduction, bytes) =>
  (readStream bytes).bind fun (opening, bytes) =>
    if bytes.isEmpty && pallas.length == shape.pallas && reduction.length == shape.reduction then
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

/-- The shape that a proof has. -/
def Proof.shape (p : Proof) : ProofShape where
  rounds := p.bits.rounds.length
  pallas := p.pallas.length
  reduction := p.reduction.length

/-- The length of each stream of a proof fits in the 4 bytes that the layout gives it. -/
def Proof.Encodable (p : Proof) : Prop :=
  p.pallas.length < 2 ^ 32 ∧ p.reduction.length < 2 ^ 32 ∧ p.opening.length < 2 ^ 32

/-- **Decoding an encoded proof gives it back**, at the shape that the proof has, if the length of
each of its streams fits in 4 bytes. So the encoding loses nothing, and two such proofs with the
same bytes are the same. -/
theorem Proof.decode?_encode (p : Proof) (h : p.Encodable) :
    Proof.decode? p.shape p.encode = some p := by
  obtain ⟨hpallas, hreduction, hopening⟩ := h
  have hlast := readStream_append hopening []
  rw [List.append_nil] at hlast
  simp [Proof.decode?, Proof.encode, Proof.shape, List.append_assoc, readVector_append,
    decode?_encode_u64, readStream_append hpallas, readStream_append hreduction,
    BitSumcheckProof.read_append, hlast]

end PQZcash.Hinoki

module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# BLAKE2s and BLAKE2Xs

An executable BLAKE2s-256 (RFC 7693) and BLAKE2Xs unknown-output-length XOF
(BLAKE2X specification, Sections 2 and 3) on lists of bytes, with `UInt32` for
its 32-bit words.

The constants and suite helpers match `zakura-core/common` at revision
`901b33cfaafd88405c464aeccec7e9ae6dfbf3a1` (`crates/hinoki/src/suite.rs`,
`crates/hinoki/src/pcs/commitment.rs`, and `crates/hinoki/src/transcript/mod.rs`):

* Labelled digests (`suite::domain`): BLAKE2s-256 with personalization `HinokiS1`,
  absorbing `u64le(len label) ‖ label ‖ message`.
* Transcript/mixer expansion (`suite::expand`): unkeyed BLAKE2Xs with unknown
  output length (`0xFFFF`) applied to the 32-byte digest of the state.
* Keyed streams (`suite::salts`, `suite::masks`, `suite::weights`): keyed
  BLAKE2Xs with unknown output length on `Hinoki/S1/{row-salts,field-masks,binary-weights}`.
* Merkle trees (`pcs/commitment.rs`): BLAKE2s-256 with personalizations
  `HinokiN1` (inner nodes), `HinokiL1` (unsalted test leaves), and `HinokiA1`
  (salted leaves).
* Chunked key-digest sections (`transcript/mod.rs`, `ChunkedSection`):
  BLAKE2s-256 with personalization `HinokiKC`.

This file introduces no `IO`, `@[extern]`, `@[implemented_by]`, or `partial`
declarations. Core Lean's `UInt32` and `Array` primitives have runtime
implementations, so compiled evaluation uses those implementations alongside
the kernel reduction.
-/

namespace PQZcash.Hash.Blake2s

/-! ## Words, bytes, and typed lengths -/

/-- Replace entry `i` of a vector. -/
def upd {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) : Vector α n :=
  v.set i.val x i.isLt

/-- An 8-byte BLAKE2s personalization string (RFC 7693 Section 2.5). -/
abbrev Personal := Vector UInt8 8

/-- The all-zero personalization string (unpersonalized BLAKE2s). -/
def Personal.none : Personal := Vector.replicate 8 0

/-- A BLAKE2s key of at most 32 bytes (RFC 7693 Section 2.5). -/
structure Key where
  /-- Key bytes (length at most 32). -/
  bytes : List UInt8
  /-- Proof that the key does not exceed 32 bytes. -/
  len_le : bytes.length ≤ 32

/-- The empty key, for unkeyed BLAKE2s calls. -/
def Key.empty : Key := ⟨[], by decide⟩

/-- Promote a 32-byte seed to a BLAKE2s key. -/
def Key.ofVector32 (v : Vector UInt8 32) : Key := ⟨v.toList, by simp⟩

/-- Read a 32-bit little-endian word from the first 4 bytes (missing bytes read as 0). -/
def wordLE (bytes : List UInt8) : UInt32 :=
  (bytes.take 4).reverse.foldl (fun word byte => (word <<< 8) ||| byte.toUInt32) 0

/-- Read the first 64 bytes as 16 little-endian words, zero-padded if short. -/
def loadBlock (bytes : List UInt8) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 => wordLE (bytes.drop (4 * i.val))

/-- Convert 8 words to 32 bytes, little-endian. -/
def words32Bytes (words : Vector UInt32 8) : Vector UInt8 32 :=
  Vector.ofFn fun i : Fin 32 =>
    (words.get ⟨i.val / 4, by omega⟩ >>> UInt32.ofNat (8 * (i.val % 4))).toUInt8

/-- Encode a 64-byte block from a validated key (at most 32 bytes), zero-padded on the right. -/
def padKeyBlock (key : Key) : Vector UInt32 16 :=
  loadBlock key.bytes

/-- Read word `offset` (0 or 1) of an 8-byte personalization string as little-endian `UInt32`. -/
def personalWord (p : Personal) (offset : Fin 2) : UInt32 :=
  let base := 4 * offset.val
  (p.get ⟨base, by omega⟩).toUInt32
    ||| ((p.get ⟨base + 1, by omega⟩).toUInt32 <<< 8)
    ||| ((p.get ⟨base + 2, by omega⟩).toUInt32 <<< 16)
    ||| ((p.get ⟨base + 3, by omega⟩).toUInt32 <<< 24)

/-! ## Constants (RFC 7693 Section 2.1, 2.7) -/

/-- The BLAKE2s initial value (identical to SHA-256 IV). -/
def IV : Vector UInt32 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The 10-round message schedule permutation `SIGMA` (RFC 7693 Section 2.7). -/
def sigma : Vector (Vector (Fin 16) 16) 10 :=
  #v[
    #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    #v[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    #v[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    #v[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    #v[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    #v[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    #v[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    #v[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    #v[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    #v[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
  ]

/-! ## Parameters (RFC 7693 Section 2.5) -/

/-- Parameters for a 32-byte BLAKE2s hash call. Output length is fixed at 32 bytes. -/
structure Params where
  /-- Fanout (`1` for sequential mode, `0` for BLAKE2Xs output blocks). -/
  fanout : UInt8
  /-- Maximal depth (`1` for sequential mode, `0` for BLAKE2Xs output blocks). -/
  maxDepth : UInt8
  /-- Maximal leaf byte length (`0` for sequential mode, `32` for BLAKE2Xs output blocks). -/
  leafLength : UInt32
  /-- 48-bit node offset (high 16 bits hold XOF length `0xFFFF` for unknown-length BLAKE2Xs). -/
  nodeOffset : UInt64
  /-- Node depth (`0` for sequential mode and BLAKE2Xs). -/
  nodeDepth : UInt8
  /-- Inner digest length (`0` for sequential mode, `32` for BLAKE2Xs output blocks). -/
  innerLen : UInt8
  /-- 8-byte personalization string. -/
  personal : Personal

/-- The high 16-bit marker stored in `nodeOffset` for unknown-length BLAKE2Xs. -/
def unknownXofOffset : UInt64 := (0xffff : UInt64) <<< 32

/-- Sequential-mode parameters (`fanout = 1`, `maxDepth = 1`) with the given personalization
and node offset. -/
def Params.sequential (personal : Personal) (nodeOffset : UInt64) : Params :=
  { fanout := 1
    maxDepth := 1
    leafLength := 0
    nodeOffset
    nodeDepth := 0
    innerLen := 0
    personal }

/-- Parameters of the BLAKE2Xs unknown-length output block at 32-bit block index `index`. -/
def Params.xofBlock (index : UInt32) : Params :=
  { fanout := 0
    maxDepth := 0
    leafLength := 32
    nodeOffset := unknownXofOffset ||| index.toUInt64
    nodeDepth := 0
    innerLen := 32
    personal := Personal.none }

/-- Build the 8-word parameter block XORed into `IV` to initialize the 32-byte chaining state. -/
def initState (p : Params) (keyLen : UInt8) : Vector UInt32 8 :=
  let w0 : UInt32 :=
    (32 : UInt32)
      ||| (keyLen.toUInt32 <<< 8)
      ||| (p.fanout.toUInt32 <<< 16)
      ||| (p.maxDepth.toUInt32 <<< 24)
  let w1 : UInt32 := p.leafLength
  let w2 : UInt32 := (p.nodeOffset &&& 0xffffffff).toUInt32
  let w3 : UInt32 :=
    (((p.nodeOffset >>> 32) &&& 0xffff).toUInt32)
      ||| (p.nodeDepth.toUInt32 <<< 16)
      ||| (p.innerLen.toUInt32 <<< 24)
  let w6 : UInt32 := personalWord p.personal 0
  let w7 : UInt32 := personalWord p.personal 1
  let param : Vector UInt32 8 := #v[w0, w1, w2, w3, 0, 0, w6, w7]
  Vector.ofFn fun i : Fin 8 => IV.get i ^^^ param.get i

/-! ## Compression (RFC 7693 Section 3.1–3.2) -/

/-- Rotate a 32-bit word right by `n` bits (`1 ≤ n ≤ 31`). -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The BLAKE2s mixing function `G` (RFC 7693 Section 3.1). -/
def mix (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) : Vector UInt32 16 :=
  let va := v.get a + v.get b + x
  let vd := rotr (v.get d ^^^ va) 16
  let vc := v.get c + vd
  let vb := rotr (v.get b ^^^ vc) 12
  let va := va + vb + y
  let vd := rotr (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotr (vb ^^^ vc) 7
  upd (upd (upd (upd v a va) b vb) c vc) d vd

/-- One round of BLAKE2s using schedule row `s`. -/
def round (v : Vector UInt32 16) (m : Vector UInt32 16) (s : Vector (Fin 16) 16) :
    Vector UInt32 16 :=
  let v := mix v 0 4 8 12 (m.get (s.get 0)) (m.get (s.get 1))
  let v := mix v 1 5 9 13 (m.get (s.get 2)) (m.get (s.get 3))
  let v := mix v 2 6 10 14 (m.get (s.get 4)) (m.get (s.get 5))
  let v := mix v 3 7 11 15 (m.get (s.get 6)) (m.get (s.get 7))
  let v := mix v 0 5 10 15 (m.get (s.get 8)) (m.get (s.get 9))
  let v := mix v 1 6 11 12 (m.get (s.get 10)) (m.get (s.get 11))
  let v := mix v 2 7 8 13 (m.get (s.get 12)) (m.get (s.get 13))
  mix v 3 4 9 14 (m.get (s.get 14)) (m.get (s.get 15))

/-- The BLAKE2s compression function `F` (RFC 7693 Section 3.2). -/
def compress (h : Vector UInt32 8) (m : Vector UInt32 16) (t : UInt64) (last : Bool) :
    Vector UInt32 8 :=
  let tLo : UInt32 := (t &&& 0xffffffff).toUInt32
  let tHi : UInt32 := (t >>> 32).toUInt32
  let f0 : UInt32 := if last then 0xffffffff else 0
  let v0 : Vector UInt32 16 :=
    #v[h.get 0, h.get 1, h.get 2, h.get 3,
       h.get 4, h.get 5, h.get 6, h.get 7,
       IV.get 0, IV.get 1, IV.get 2, IV.get 3,
       IV.get 4 ^^^ tLo, IV.get 5 ^^^ tHi, IV.get 6 ^^^ f0, IV.get 7]
  let v := (List.finRange 10).foldl (fun st r => round st m (sigma.get r)) v0
  Vector.ofFn fun i : Fin 8 =>
    h.get i ^^^ v.get ⟨i.val, by omega⟩ ^^^ v.get ⟨i.val + 8, by omega⟩

/-! ## Streaming and one-shot hashing -/

/-- Compress full 64-byte blocks followed by the final block. `more` counts non-final blocks. -/
def hashBlocks : ℕ → Vector UInt32 8 → UInt64 → List UInt8 → Vector UInt32 8
  | 0, h, t, bytes =>
    compress h (loadBlock bytes) (t + UInt64.ofNat bytes.length) true
  | more + 1, h, t, bytes =>
    let t' := t + 64
    let h' := compress h (loadBlock bytes) t' false
    hashBlocks more h' t' (bytes.drop 64)

/-- Compute a 32-byte BLAKE2s digest with parameters `p` and validated `key`. -/
def hashWith (p : Params) (key : Key) (input : List UInt8) : Vector UInt8 32 :=
  let h0 := initState p (UInt8.ofNat key.bytes.length)
  let hFinal :=
    if key.bytes.isEmpty then
      hashBlocks ((input.length - 1) / 64) h0 0 input
    else if input.isEmpty then
      compress h0 (padKeyBlock key) 64 true
    else
      let h1 := compress h0 (padKeyBlock key) 64 false
      hashBlocks ((input.length - 1) / 64) h1 64 input
  words32Bytes hFinal

/-- Unkeyed BLAKE2s-256 with the given 8-byte personalization. -/
def hash (personal : Personal) (input : List UInt8) : Vector UInt8 32 :=
  hashWith (Params.sequential personal 0) Key.empty input

/-- Keyed BLAKE2s-256 with the given 8-byte personalization. Part of the reusable
BLAKE2s suite interface for the forthcoming Hinoki transcript and Merkle port. -/
def hashKeyed (key : Key) (personal : Personal) (input : List UInt8) : Vector UInt8 32 :=
  hashWith (Params.sequential personal 0) key input

/-! ## BLAKE2Xs unknown-output-length XOF (BLAKE2X Sections 2 and 3) -/

/-- Maximum byte length of an unknown-length BLAKE2Xs stream (`2 ^ 32` blocks of 32 bytes),
matching `LIMIT` in `crates/hinoki/src/suite.rs`. -/
def xofMaxBytes : ℕ := 2 ^ 32 * 32

/-- The 32-byte BLAKE2Xs root hash for an unknown-length stream. -/
def xofRoot (key : Key) (message : List UInt8) : Vector UInt8 32 :=
  hashWith (Params.sequential Personal.none unknownXofOffset) key message

/-- Output block `index` (32 bytes) derived from a BLAKE2Xs root hash. -/
def xofBlock (root : Vector UInt8 32) (index : UInt32) : Vector UInt8 32 :=
  hashWith (Params.xofBlock index) Key.empty root.toList

/-- Concatenate `count` 32-byte output blocks of a BLAKE2Xs stream starting at `start`,
preventing block-index wraparound past `2 ^ 32`. -/
def xofBlocksFrom (root : Vector UInt8 32) (start : ℕ) :
    (count : ℕ) → start + count ≤ 2 ^ 32 → List UInt8
  | 0, _ => []
  | n + 1, h =>
    (xofBlock root (UInt32.ofNat start)).toList
      ++ xofBlocksFrom root (start + 1) n (by omega)

/-- First `length` bytes of the BLAKE2Xs unknown-length stream for `(key, message)`, bounded by
`xofMaxBytes` so no 32-bit block index wraps. -/
def xof (key : Key) (message : List UInt8) (length : ℕ) (hLen : length ≤ xofMaxBytes) :
    List UInt8 :=
  let root := xofRoot key message
  let blocks := (length + 31) / 32
  (xofBlocksFrom root 0 blocks (by unfold xofMaxBytes at hLen; omega)).take length

/-! ## Hinoki suite constants and helpers (`crates/hinoki/src/suite.rs`) -/

/-- Personalization `"HinokiS1"` for labelled digests and transcripts
(`PERSONAL` in `crates/hinoki/src/suite.rs`). -/
def hinokiSuitePersonal : Personal :=
  #v[0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x53, 0x31]

/-- Personalization `"HinokiN1"` for Merkle inner nodes
(`NODE_PERSONAL` in `crates/hinoki/src/pcs/commitment.rs`). -/
def hinokiNodePersonal : Personal :=
  #v[0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x4e, 0x31]

/-- Personalization `"HinokiL1"` for unsalted Merkle leaves (tests only;
`LEAF_PERSONAL` in `crates/hinoki/src/pcs/commitment.rs`). Part of the reusable
BLAKE2s suite interface for the forthcoming Hinoki Merkle port. -/
def hinokiLeafPersonal : Personal :=
  #v[0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x4c, 0x31]

/-- Personalization `"HinokiA1"` for salted Merkle leaves
(`SALTED_LEAF_PERSONAL` in `crates/hinoki/src/pcs/commitment.rs`). -/
def hinokiSaltedLeafPersonal : Personal :=
  #v[0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x41, 0x31]

/-- Personalization `"HinokiKC"` for chunked key-digest sections
(`ChunkedSection::PERSONAL` in `crates/hinoki/src/transcript/mod.rs`). Part of the
reusable BLAKE2s suite interface for the forthcoming Hinoki transcript port. -/
def hinokiChunkPersonal : Personal :=
  #v[0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x4b, 0x43]

/-- Encode a natural number as 8 little-endian bytes (`u64::to_le_bytes`). -/
def encodeU64LE (n : ℕ) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)

/-- Hinoki `suite::domain(label)` applied to `message`, with `label` already UTF-8 encoded. -/
def suiteDomainBytes (label : List UInt8) (message : List UInt8) : Vector UInt8 32 :=
  hash hinokiSuitePersonal (encodeU64LE label.length ++ label ++ message)

/-- Hinoki `suite::domain(label)` applied to `message`. -/
def suiteDomain (label : String) (message : List UInt8) : Vector UInt8 32 :=
  suiteDomainBytes label.toUTF8.toList message

/-- Hinoki `suite::expand(&state)` reading `length` bytes from the state's digest. Part of the
reusable BLAKE2s suite interface for the forthcoming Hinoki transcript port. -/
def suiteExpand (digest : Vector UInt8 32) (length : ℕ) (hLen : length ≤ xofMaxBytes) :
    List UInt8 :=
  xof Key.empty digest.toList length hLen

/-! ## Known answers -/

-- RFC 7693 BLAKE2s-256 of empty input `""`.
example : (hash Personal.none []).toList =
    [0x69, 0x21, 0x7a, 0x30, 0x79, 0x90, 0x80, 0x94, 0xe1, 0x11, 0x21, 0xd0,
     0x42, 0x35, 0x4a, 0x7c, 0x1f, 0x55, 0xb6, 0x48, 0x2c, 0xa1, 0xa5, 0x1e,
     0x1b, 0x25, 0x0d, 0xfd, 0x1e, 0xd0, 0xee, 0xf9] := by
  decide +kernel

-- RFC 7693 BLAKE2s-256 of `"abc"`.
example : (hash Personal.none [0x61, 0x62, 0x63]).toList =
    [0x50, 0x8c, 0x5e, 0x8c, 0x32, 0x7c, 0x14, 0xe2, 0xe1, 0xa7, 0x2b, 0xa3,
     0x4e, 0xeb, 0x45, 0x2f, 0x37, 0x45, 0x8b, 0x20, 0x9e, 0xd6, 0x3a, 0x29,
     0x4d, 0x99, 0x9b, 0x4c, 0x86, 0x67, 0x59, 0x82] := by
  decide +kernel

/-- Full 64-byte block `00..3f`, exercising all 16 message words in `sigma`
(`merkle_inputs_match_blake2s_256_vectors` in `crates/hinoki/src/pcs/commitment.rs`). -/
def merkleTestInput : List UInt8 := (List.range 64).map UInt8.ofNat

-- `merkle_inputs_match_blake2s_256_vectors`: `HinokiN1` on `bytes(range(64))`.
example : (hash hinokiNodePersonal merkleTestInput).toList =
    [0x55, 0x79, 0xd7, 0x58, 0xf8, 0xcd, 0x1f, 0x1d, 0xf8, 0x2d, 0xef, 0xb1,
     0xed, 0x1b, 0x6c, 0xdc, 0xd0, 0x28, 0xf1, 0x22, 0x96, 0x3a, 0x5f, 0xf5,
     0x45, 0x73, 0xa2, 0x01, 0xb3, 0xfe, 0x4d, 0x88] := by
  decide +kernel

-- `merkle_inputs_match_blake2s_256_vectors`: `HinokiA1` on `bytes(range(64))`.
example : (hash hinokiSaltedLeafPersonal merkleTestInput).toList =
    [0xe7, 0xce, 0xbf, 0x9c, 0x28, 0x44, 0x7e, 0xe4, 0x98, 0x60, 0x2c, 0x75,
     0x50, 0x69, 0xea, 0xa4, 0x9f, 0x49, 0x70, 0x95, 0xf4, 0x31, 0x6c, 0xbb,
     0x25, 0x38, 0x0b, 0x45, 0xa9, 0xdf, 0x58, 0x51] := by
  decide +kernel

/-- Keyed BLAKE2Xs test seed `00..1f` (`crates/hinoki/src/suite.rs`). -/
def suiteTestSeed : Key :=
  Key.ofVector32 (Vector.ofFn fun i : Fin 32 => UInt8.ofNat i.val)

-- Keyed BLAKE2Xs unknown-length vectors from
-- `seeded_streams_match_blake2xs_across_block_boundaries` in `crates/hinoki/src/suite.rs`
-- (Go `x/crypto/blake2s.NewXOF(OutputLengthUnknown, 00..1f)`).
example : xof suiteTestSeed
    [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x53, 0x31, 0x2f, 0x72, 0x6f,
     0x77, 0x2d, 0x73, 0x61, 0x6c, 0x74, 0x73] 64 (by decide) =
    [0x24, 0x1d, 0x7c, 0x6e, 0x9b, 0xd9, 0x87, 0x1f, 0x99, 0x14, 0x50, 0x0c,
     0x9b, 0x8a, 0xa7, 0xe6, 0x63, 0x63, 0xf6, 0x5d, 0x5b, 0x1e, 0x6f, 0xac,
     0x61, 0x25, 0x0c, 0x12, 0x44, 0x97, 0x2e, 0xc4, 0x1d, 0xf3, 0x66, 0xa8,
     0xd6, 0x5d, 0xb4, 0x4d, 0xb0, 0xc3, 0xe6, 0x1b, 0x28, 0xa8, 0xe0, 0x35,
     0xcb, 0x17, 0x69, 0x27, 0xb5, 0x30, 0x47, 0x94, 0x7c, 0x8d, 0x69, 0x11,
     0xee, 0x4f, 0x73, 0x50] := by
  decide +kernel

example : xof suiteTestSeed
    [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x53, 0x31, 0x2f, 0x66, 0x69,
     0x65, 0x6c, 0x64, 0x2d, 0x6d, 0x61, 0x73, 0x6b, 0x73] 64 (by decide) =
    [0x10, 0x0a, 0x7d, 0x62, 0x6e, 0x59, 0x71, 0x7e, 0xbd, 0x02, 0x49, 0xe3,
     0x9f, 0x20, 0x5c, 0xed, 0x21, 0x58, 0x5c, 0x7f, 0xce, 0xce, 0x88, 0x93,
     0x57, 0x57, 0x8a, 0x7c, 0xc2, 0xa7, 0xf3, 0xd7, 0xa7, 0xba, 0x18, 0x1f,
     0xf9, 0xa1, 0xf6, 0x46, 0x28, 0xf4, 0xe4, 0x8d, 0xa8, 0x6a, 0x3f, 0xc1,
     0xdd, 0xf5, 0x91, 0x67, 0xd9, 0x0b, 0xf8, 0x17, 0x5a, 0x4d, 0x99, 0x95,
     0xb9, 0x25, 0x6a, 0x9e] := by
  decide +kernel

example : xof suiteTestSeed
    [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x53, 0x31, 0x2f, 0x62, 0x69,
     0x6e, 0x61, 0x72, 0x79, 0x2d, 0x77, 0x65, 0x69, 0x67, 0x68, 0x74, 0x73] 64 (by decide) =
    [0xd6, 0xe5, 0x38, 0xee, 0xc6, 0x9a, 0xb4, 0x71, 0x5f, 0x11, 0x1c, 0x3f,
     0xda, 0xb7, 0x18, 0xa9, 0x4f, 0xe4, 0x8d, 0xed, 0xab, 0x3d, 0xd8, 0xfa,
     0x33, 0x9c, 0xaf, 0x66, 0xe1, 0x95, 0x30, 0xac, 0x7a, 0xed, 0xf6, 0x0b,
     0xa2, 0x8a, 0xea, 0xe4, 0x15, 0x1d, 0x85, 0xce, 0x7e, 0xb2, 0x6a, 0x1b,
     0x9c, 0xcd, 0x7b, 0x0a, 0xca, 0x2e, 0x85, 0x40, 0x50, 0x24, 0x70, 0x0e,
     0x42, 0x33, 0xc3, 0x93] := by
  decide +kernel

end PQZcash.Hash.Blake2s

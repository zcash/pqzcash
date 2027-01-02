module

public import Std

@[expose] public section

/-!
# The Hinoki BLAKE2s suite

Domain-separated digests bind serialized records to their role in the protocol.
When the transcript or mask generator needs a stream of bytes, the suite uses
BLAKE2Xs with the unknown-length parameter and returns the requested prefix.
-/

namespace PQZcash.Hinoki.Spec

namespace Blake2s

def digestBytes : Nat := 32
def blockBytes : Nat := 64
def wordBytes : Nat := 4

def iv : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

/-- The ten BLAKE2s message permutations, in round order. -/
def sigma : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
]

@[inline] def rotateRight (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def mix (v : Array UInt32) (a b c d : Nat) (x y : UInt32) :
    Array UInt32 :=
  let va := v[a]! + v[b]! + x
  let vd := rotateRight (v[d]! ^^^ va) 16
  let vc := v[c]! + vd
  let vb := rotateRight (v[b]! ^^^ vc) 12
  let va := va + vb + y
  let vd := rotateRight (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotateRight (vb ^^^ vc) 7
  (((v.set! a va).set! b vb).set! c vc).set! d vd

def compress (chain words : Array UInt32) (bytes : UInt64) (last : Bool) :
    Array UInt32 := Id.run do
  let mut v := chain ++ iv
  v := v.set! 12 (v[12]! ^^^ bytes.toUInt32)
  v := v.set! 13 (v[13]! ^^^ (bytes >>> 32).toUInt32)
  if last then
    v := v.set! 14 (~~~v[14]!)
  for s in sigma do
    v := mix v 0 4 8 12 words[s[0]!]! words[s[1]!]!
    v := mix v 1 5 9 13 words[s[2]!]! words[s[3]!]!
    v := mix v 2 6 10 14 words[s[4]!]! words[s[5]!]!
    v := mix v 3 7 11 15 words[s[6]!]! words[s[7]!]!
    v := mix v 0 5 10 15 words[s[8]!]! words[s[9]!]!
    v := mix v 1 6 11 12 words[s[10]!]! words[s[11]!]!
    v := mix v 2 7 8 13 words[s[12]!]! words[s[13]!]!
    v := mix v 3 4 9 14 words[s[14]!]! words[s[15]!]!
  let mut next := chain
  for i in [:iv.size] do
    next := next.set! i (next[i]! ^^^ v[i]! ^^^ v[i + iv.size]!)
  return next

@[inline] def byteAt (input : @& ByteArray) (index : Nat) : UInt32 :=
  if h : index < input.size then input[index].toUInt32 else 0

@[inline] def wordAt (input : @& ByteArray) (offset : Nat) : UInt32 :=
  byteAt input offset ||| (byteAt input (offset + 1) <<< 8) |||
    (byteAt input (offset + 2) <<< 16) ||| (byteAt input (offset + 3) <<< 24)

def blockWords (input : @& ByteArray) (offset : Nat) : Array UInt32 :=
  Array.ofFn fun i : Fin 16 => wordAt input (offset + wordBytes * i.val)

structure Params where
  fanout : UInt8 := 1
  depth : UInt8 := 1
  leafSize : UInt32 := 0
  nodeIndex : UInt32 := 0
  xofLength : UInt16 := 0
  innerSize : UInt8 := 0
  personalization : ByteArray := ByteArray.empty

/-- The parameter block with zero salt and zero node depth, read as eight LE words. -/
def Params.chain (p : Params) (keyBytes : Nat) : Array UInt32 :=
  let header := digestBytes.toUInt32 ||| (keyBytes.toUInt32 <<< 8) |||
    (p.fanout.toUInt32 <<< 16) ||| (p.depth.toUInt32 <<< 24)
  let tree := p.xofLength.toUInt32 ||| (p.innerSize.toUInt32 <<< 24)
  #[
    iv[0]! ^^^ header, iv[1]! ^^^ p.leafSize, iv[2]! ^^^ p.nodeIndex, iv[3]! ^^^ tree,
    iv[4]!, iv[5]!, iv[6]! ^^^ wordAt p.personalization 0,
    iv[7]! ^^^ wordAt p.personalization wordBytes
  ]

def digestWords (params : Params) (input : @& ByteArray)
    (key : ByteArray := ByteArray.empty) : Array UInt32 := Id.run do
  let mut chain := params.chain key.size
  let mut prefixBytes := 0
  if !key.isEmpty then
    chain := compress chain (blockWords key 0) blockBytes.toUInt64 input.isEmpty
    if input.isEmpty then
      return chain
    prefixBytes := blockBytes
  -- BLAKE2s always compresses a final block, including for an empty message.
  for block in [:(input.size - 1) / blockBytes + 1] do
    let offset := block * blockBytes
    let endOffset := min (offset + blockBytes) input.size
    chain := compress chain (blockWords input offset) (prefixBytes + endOffset).toUInt64
      (endOffset == input.size)
  return chain

def appendDigest (out : ByteArray) (words : @& Array UInt32) (len : Nat) :
    ByteArray := Id.run do
  let mut out := out
  for i in [:len] do
    let shift := (8 * (i % wordBytes)).toUInt32
    out := out.push (words[i / wordBytes]! >>> shift).toUInt8
  return out

/-- In BLAKE2Xs the high two bytes of the BLAKE2s node offset hold the XOF length. -/
def unknownXofLength : UInt16 := 0xffff

/-- Hash one padded root at its BLAKE2Xs output-block index. -/
def xofBlock (rootBlock : @& Array UInt32) (index : UInt32) : Array UInt32 :=
  let params : Params := {
    fanout := 0
    depth := 0
    leafSize := digestBytes.toUInt32
    nodeIndex := index
    xofLength := unknownXofLength
    innerSize := digestBytes.toUInt8
  }
  compress (params.chain 0) rootBlock digestBytes.toUInt64 true

def xof (key message : ByteArray) (len : Nat) : ByteArray := Id.run do
  -- Each of the 2^32 indices selects one full 32-byte output block.
  if len > 2 ^ 32 * digestBytes then
    return ByteArray.empty
  let root := digestWords { xofLength := unknownXofLength } message key
  let words := root ++ Array.replicate root.size 0
  let mut out := ByteArray.emptyWithCapacity len
  for index in [:(len + digestBytes - 1) / digestBytes] do
    let block := xofBlock words index.toUInt32
    out := appendDigest out block (min digestBytes (len - index * digestBytes))
  return out

end Blake2s

open Blake2s

/-- Unpersonalized BLAKE2s-256. -/
def hash (input : ByteArray) : ByteArray :=
  appendDigest ByteArray.empty (digestWords {} input) digestBytes

/-- BLAKE2s-256 with personalization of up to eight bytes. Longer personalization returns empty. -/
def personalizedHash (personal input : ByteArray) : ByteArray :=
  if personal.size ≤ 2 * wordBytes then
    appendDigest ByteArray.empty (digestWords { personalization := personal } input) digestBytes
  else
    ByteArray.empty

/-- Hash the little-endian label length, UTF-8 label and input under `HinokiS1`. -/
def domainHash (label : String) (input : ByteArray) : ByteArray := Id.run do
  let label := label.toUTF8
  let len := label.size.toUInt64
  let mut encodedLen := ByteArray.empty
  for i in [:2 * wordBytes] do
    encodedLen := encodedLen.push (len >>> (8 * i).toUInt64).toUInt8
  return personalizedHash "HinokiS1".toUTF8 (encodedLen ++ label ++ input)

/-- First `len` bytes of `suite::expand` on a 32-byte state digest. -/
def expand (digest : ByteArray) (len : Nat) : ByteArray :=
  if digest.size = digestBytes then xof ByteArray.empty digest len else ByteArray.empty

/-- First `len` bytes of `suite::masks` on a 32-byte seed. -/
def masks (seed : ByteArray) (len : Nat) : ByteArray :=
  if seed.size = digestBytes then xof seed "Hinoki/S1/field-masks".toUTF8 len else ByteArray.empty

end PQZcash.Hinoki.Spec

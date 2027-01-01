module

public import PQZcash.Hash.Blake3

@[expose] public section

/-!
# BLAKE2s-256 and BLAKE2Xs

The two hashes share an IV, a round function and little-endian words with
BLAKE3. BLAKE2s uses ten permutations, a byte counter and a last-block flag.
The BLAKE2Xs parameters below are for streams of unknown length, as in
`crates/hinoki/src/suite.rs`.
-/

namespace PQZcash.Hash.Blake2s

open Blake3 (IV round loadBlock wordLE counterLow counterHigh)

abbrev Digest := Vector UInt8 32

def sigma : List (Vector (Fin 16) 16) :=
  [#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   #v[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
   #v[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
   #v[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
   #v[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
   #v[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
   #v[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
   #v[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
   #v[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
   #v[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

abbrev State := Vector UInt32 8

def compress (h : State) (m : Vector UInt32 16) (bytes : ℕ) (last : Bool) : State :=
  let v := (h ++ IV).set 12 (IV[4] ^^^ counterLow bytes)
  let v := v.set 13 (IV[5] ^^^ counterHigh bytes)
  let v := if last then v.set 14 (~~~IV[6]) else v
  let v := sigma.foldl (fun state s => round (s.map m.get) state) v
  Vector.ofFn fun i : Fin 8 => h[i] ^^^ v[i.val] ^^^ v[i.val + 8]

def blocks : ℕ → State → ℕ → List UInt8 → State
  | 0, h, count, tail => compress h (loadBlock tail) (count + tail.length) true
  | n + 1, h, count, bytes =>
    blocks n (compress h (loadBlock bytes) (count + 64) false) (count + 64) (bytes.drop 64)

def hashWith (params : State) (bytes : List UInt8) : Digest :=
  let h := blocks ((bytes.length - 1) / 64) (IV.zipWith (· ^^^ ·) params) 0 bytes
  Vector.ofFn fun i : Fin 32 =>
    (h[i.val / 4] >>> UInt32.ofNat (8 * (i.val % 4))).toUInt8

/-- Sequential BLAKE2s-256 with an eight-byte personalization. -/
def digest (personal : Vector UInt8 8) (bytes : List UInt8) : Digest :=
  hashWith #v[0x01010020, 0, 0, 0, 0, 0, wordLE personal.toList, wordLE (personal.toList.drop 4)]
    bytes

/-- The root carries the XOF length in the high 16 bits of the node offset.
A key contributes a full padded block to the byte counter. -/
def root (key : Option Digest) (bytes : List UInt8) : Digest :=
  match key with
  | none => hashWith #v[0x01010020, 0, 0, 0xffff, 0, 0, 0, 0] bytes
  | some k => hashWith #v[0x01012020, 0, 0, 0xffff, 0, 0, 0, 0]
      (k.toList ++ List.replicate 32 0 ++ bytes)

/-- An output node has fanout and depth zero, leaf and inner length 32. -/
def output (seed : Digest) (index : UInt32) : Digest :=
  hashWith #v[32, 32, index, 0x2000ffff, 0, 0, 0, 0] seed.toList

end PQZcash.Hash.Blake2s

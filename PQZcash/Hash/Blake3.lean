module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
import all Init.Data.String.Defs

@[expose] public section

/-!
# BLAKE3

An executable BLAKE3 on lists of bytes, with `UInt32` for its 32-bit words: the unkeyed mode, the
keyed mode and key derivation, each with output of any length.

Hinoki hashes with the `blake3` crate. Its transcripts, proofs of work and Merkle trees use key
derivation, and it expands seeds with the keyed mode. `PQZcash/Hinoki/Blake3.lean` models those
uses as random oracles. This module computes the function itself, so that Lean can recompute the
hashes of a captured run of the Rust verifier and compare them.

Nothing here is proved about BLAKE3 as a hash. The definitions are tested: `§ Known answers`
checks them against an example of the specification and against test vectors of the reference
implementation, and the fixtures under `PQZcash/Hinoki/Fixtures/` against the hashes of captured
runs of the Rust verifier. That they agree with the `blake3` crate on any other input is not
proved.

Every definition is a total function by structural recursion on lists, numbers and vectors of
fixed length, with no `IO`, `extern` or `implemented_by`. So the kernel and compiled code evaluate
the same definitions.

## The specification

* "The draft" is (Aumasson–Neves–O'Connor–Wilcox-O'Hearn,
  [The BLAKE3 Hashing Framework](https://www.ietf.org/archive/id/draft-aumasson-blake3-00.html)),
  the Internet-Draft `draft-aumasson-blake3-00`, cited by its section numbers.
* "The paper" is (O'Connor–Aumasson–Neves–Wilcox-O'Hearn, [BLAKE3: one function, fast
  everywhere](https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf)), which the
  draft summarizes, cited by its section numbers.
* The Rust identifiers are those of `reference_impl/reference_impl.rs` in
  [BLAKE3-team/BLAKE3](https://github.com/BLAKE3-team/BLAKE3), the reference implementation.

The definitions follow the draft, except in two places where it contradicts the paper or itself:
the last quarter-round of a round, at `round` below, and the length of the block of an empty
input, at `chunkNode`.
-/

namespace PQZcash.Hash.Blake3

/-! ## Words and bytes -/

/-- Replace entry `i` of a vector. -/
def upd {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) : Vector α n :=
  v.set i.val x i.isLt

/-- The word that the first four bytes of `bytes` spell, least significant first (the draft,
Section 2.2). A byte that is missing reads as zero. -/
def wordLE (bytes : List UInt8) : UInt32 :=
  (bytes.take 4).reverse.foldl (fun word byte => (word <<< 8) ||| byte.toUInt32) 0

/-- The first 64 bytes of `bytes` as sixteen words, with zeros for the bytes that are missing: a
block, padded if it is short (the draft, Section 4.1). -/
def loadBlock (bytes : List UInt8) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 => wordLE (bytes.drop (4 * i.val))

/-- A 32-byte key as eight words. -/
def keyWords (key : Vector UInt8 32) : Vector UInt32 8 :=
  Vector.ofFn fun i : Fin 8 => wordLE (key.toList.drop (4 * i.val))

/-- Sixteen words as 64 bytes, each word least significant byte first. -/
def wordsBytes (words : Vector UInt32 16) : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 =>
    (words.get ⟨i.val / 4, by omega⟩ >>> UInt32.ofNat (8 * (i.val % 4))).toUInt8

/-- The first eight of sixteen words. A chaining value is this half of what a compression
gives. -/
def firstHalf (words : Vector UInt32 16) : Vector UInt32 8 :=
  Vector.ofFn fun i : Fin 8 => words.get ⟨i.val, by omega⟩

/-! ## Constants -/

/-- The initial value (the draft, Section 2.3; `IV`), which is that of SHA-256. -/
def IV : Vector UInt32 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The permutation of the message words between rounds (the draft, Section 2.4;
`MSG_PERMUTATION`): word `i` of the permuted message is word `permutation[i]` of the message. -/
def permutation : Vector (Fin 16) 16 := #v[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-! The flags of a compression (the draft, Section 2.5; the constants of the same names in upper
case). A compression takes the ones that apply, combined by `|||`. -/

/-- The first block of a chunk. -/
def Flag.chunkStart : UInt32 := 0x01

/-- The last block of a chunk. -/
def Flag.chunkEnd : UInt32 := 0x02

/-- A parent node. -/
def Flag.parent : UInt32 := 0x04

/-- The root of the tree, when it gives output. -/
def Flag.root : UInt32 := 0x08

/-- Every compression of the keyed mode. -/
def Flag.keyedHash : UInt32 := 0x10

/-- Every compression that hashes the context string of a key derivation. -/
def Flag.deriveKeyContext : UInt32 := 0x20

/-- Every compression that hashes the key material of a key derivation. -/
def Flag.deriveKeyMaterial : UInt32 := 0x40

/-! ## The compression function -/

/-- Rotate a word right by `n` bits, for `0 < n < 32` (the draft, Section 2.1). -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The quarter-round `G` (the draft, Section 3.2; `g`): mix the message words `x` and `y` into
the words `a`, `b`, `c` and `d` of the state `v`. -/
def g (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) : Vector UInt32 16 :=
  let va := v.get a + v.get b + x
  let vd := rotr (v.get d ^^^ va) 16
  let vc := v.get c + vd
  let vb := rotr (v.get b ^^^ vc) 12
  let va := va + vb + y
  let vd := rotr (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotr (vb ^^^ vc) 7
  upd (upd (upd (upd v a va) b vb) c vc) d vd

/-- One round (the draft, Section 3.3; `round`): `G` on the four columns of the state, then on its
four diagonals, each with the next two words of the message `m`.

The last call takes words 14 and 15, as in the paper (Section 2.2, where quarter-round `i` takes
words `2 * i` and `2 * i + 1`) and in the reference implementation. The pseudocode of the draft
prints word 15 twice, which the test vectors of `§ Known answers` contradict from 64 bytes of
input on. -/
def round (m v : Vector UInt32 16) : Vector UInt32 16 :=
  let v := g v 0 4 8 12 (m.get 0) (m.get 1)
  let v := g v 1 5 9 13 (m.get 2) (m.get 3)
  let v := g v 2 6 10 14 (m.get 4) (m.get 5)
  let v := g v 3 7 11 15 (m.get 6) (m.get 7)
  let v := g v 0 5 10 15 (m.get 8) (m.get 9)
  let v := g v 1 6 11 12 (m.get 10) (m.get 11)
  let v := g v 2 7 8 13 (m.get 12) (m.get 13)
  g v 3 4 9 14 (m.get 14) (m.get 15)

/-- The message with its words permuted (`permute`). -/
def permute (m : Vector UInt32 16) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 => m.get (permutation.get i)

/-- `n` rounds on the state `v`, with the message `m` permuted after each one. -/
def rounds : ℕ → Vector UInt32 16 → Vector UInt32 16 → Vector UInt32 16
  | 0, _, v => v
  | n + 1, m, v => rounds n (permute m) (round m v)

/-- The low word of a 64-bit counter. -/
def counterLow (t : ℕ) : UInt32 := UInt32.ofNat t

/-- The high word of a 64-bit counter. -/
def counterHigh (t : ℕ) : UInt32 := UInt32.ofNat (t / 2 ^ 32)

/-- **A counter below `2 ^ 64` is its two words.** Two numbers below `2 ^ 64` with the same low
word and the same high word are the same. From `2 ^ 64` on the words repeat, so BLAKE3 has no
block of output with such an index. -/
theorem counter_inj {t t' : ℕ} (ht : t < 2 ^ 64) (ht' : t' < 2 ^ 64)
    (hlow : counterLow t = counterLow t') (hhigh : counterHigh t = counterHigh t') : t = t' := by
  have hl := congrArg UInt32.toNat hlow
  have hh := congrArg UInt32.toNat hhigh
  simp only [counterLow, counterHigh, UInt32.toNat_ofNat'] at hl hh
  omega

/-- The compression function (the draft, Section 3.3; `compress`). The state starts as the
chaining value `h`, four words of `IV`, the two words of the counter `t`, the number `len` of
input bytes in the block, and the flags. Seven rounds mix the block `m` into it. The first half of
the result is the two halves of the state added bitwise, and the second half is the second half of
the state added to `h`.

The counter is a natural number until its two words are taken, so that neither is dropped. -/
def compress (h : Vector UInt32 8) (m : Vector UInt32 16) (t : ℕ) (len flags : UInt32) :
    Vector UInt32 16 :=
  let v : Vector UInt32 16 :=
    h ++ #v[IV.get 0, IV.get 1, IV.get 2, IV.get 3, counterLow t, counterHigh t, len, flags]
  let v := rounds 7 m v
  Vector.ofFn fun i : Fin 16 =>
    if hi : i.val < 8 then v.get i ^^^ v.get ⟨i.val + 8, by omega⟩
    else v.get i ^^^ h.get ⟨i.val - 8, by omega⟩

/-! ## Nodes

BLAKE3 hashes its input as a binary tree. A leaf is a chunk of up to 1024 bytes of the input, and
a parent has two children. A node gives 32 bytes, its chaining value, to its parent. The root
gives the output instead, and for that its last compression has another flag and another counter.
So a node is kept here as the inputs of its last compression, which is then run either way. -/

/-- A node of the tree before its last compression (`Output`): the last block of a chunk, or a
parent with the chaining values of its two children. -/
structure Node where
  /-- The chaining value that the last compression starts from. -/
  chaining : Vector UInt32 8
  /-- The block that the last compression takes. -/
  block : Vector UInt32 16
  /-- The counter: the index of the chunk, and zero for a parent. -/
  counter : ℕ
  /-- The number of bytes of input in the block. -/
  length : UInt32
  /-- The flags, without `Flag.root`. -/
  flags : UInt32

/-- The chaining value of a node that is not the root (`Output::chaining_value`). -/
def Node.chainingValue (node : Node) : Vector UInt32 8 :=
  firstHalf (compress node.chaining node.block node.counter node.length node.flags)

/-- Block `index` of the output of a node that is the root, as words (the draft, Section 4.3;
`Output::root_output_bytes`): the last compression with `Flag.root`, and with `index` for its
counter. -/
def Node.rootWords (node : Node) (index : ℕ) : Vector UInt32 16 :=
  compress node.chaining node.block index node.length (node.flags ||| Flag.root)

/-- Block `index` of the output of a node that is the root: bytes `64 * index` to
`64 * index + 63` of the output. -/
def Node.outputBlock (node : Node) (index : ℕ) : Vector UInt8 64 :=
  wordsBytes (node.rootWords index)

/-- The first `length` bytes of the output of a node that is the root (the draft, Section 4.3).
A shorter output is the start of a longer one. -/
def Node.output (node : Node) (length : ℕ) : List UInt8 :=
  ((List.range ((length + 63) / 64)).flatMap fun index => (node.outputBlock index).toList).take
    length

/-- The hash that a root node gives: the first 32 bytes of its output. -/
def Node.digest (node : Node) : Vector UInt8 32 :=
  Vector.ofFn fun i : Fin 32 => (node.outputBlock 0).get ⟨i.val, by omega⟩

/-- The parent of two nodes with the chaining values `left` and `right` (the draft, Section 4.2;
`parent_output`). It starts from the key, and its block is the two chaining values. -/
def parentNode (key : Vector UInt32 8) (flags : UInt32) (left right : Vector UInt32 8) : Node where
  chaining := key
  block := left ++ right
  counter := 0
  length := 64
  flags := flags ||| Flag.parent

/-! ## Chunks -/

/-- The node of chunk `counter`, from the chaining value `h` and with `more` blocks of 64 bytes
before its last block. `start` is `Flag.chunkStart` at the first block and zero after it. -/
def chunkFrom (flags : UInt32) (counter : ℕ) : ℕ → Vector UInt32 8 → UInt32 → List UInt8 → Node
  | 0, h, start, bytes =>
    { chaining := h
      block := loadBlock bytes
      counter := counter
      length := UInt32.ofNat bytes.length
      flags := flags ||| start ||| Flag.chunkEnd }
  | more + 1, h, start, bytes =>
    chunkFrom flags counter more
      (firstHalf (compress h (loadBlock bytes) counter 64 (flags ||| start))) 0 (bytes.drop 64)

/-- The node of chunk `counter` of the input, which is `chunk` (the draft, Section 4.1;
`ChunkState`). The chunk is cut into blocks of 64 bytes. The last block can be shorter, and it is
not empty unless the chunk is, which only the chunk of an empty input is. Every block but the last
is compressed into the chaining value, which starts as the key. The last block is the node.

The draft's Section 3.1 gives the length of a block as at least 1. The block of an empty input has
length 0, which its Section 4.1 allows, and which the reference implementation and its test vector
for no input have. -/
def chunkNode (key : Vector UInt32 8) (flags : UInt32) (counter : ℕ) (chunk : List UInt8) :
    Node :=
  chunkFrom flags counter ((chunk.length - 1) / 64) key Flag.chunkStart chunk

/-! ## The tree

The tree of `n` chunks is fixed by two rules (the draft, Section 4.2): the left subtree of a
parent is complete, with a power of two of chunks, and it has at least as many chunks as the right
one. So the left subtree of the root has the largest power of two below `n`.

The chunks are hashed in order, with the subtrees that are complete so far on a stack (the paper,
Section 5.1.2). A complete subtree of `2 ^ i` chunks waits at entry `i` of the stack for a right
sibling of that size. When one comes, their parent is a complete subtree of `2 ^ (i + 1)` chunks.
So after `k` chunks the stack has an entry for each bit of `k` that is set. The last chunk is not
put on the stack: it and the entries of the stack, smallest first, are the right children of the
nodes down the right edge of the tree. -/

/-- Put the chaining value of a complete subtree on the stack (`add_chunk_chaining_value`). The
subtree has `2 ^ i` chunks, for the index `i` of the first entry of `stack` in the whole stack. -/
def push (key : Vector UInt32 8) (flags : UInt32) :
    List (Option (Vector UInt32 8)) → Vector UInt32 8 → List (Option (Vector UInt32 8))
  | [], subtree => [some subtree]
  | none :: stack, subtree => some subtree :: stack
  | some left :: stack, subtree =>
    none :: push key flags stack (parentNode key flags left subtree).chainingValue

/-- The root, from the node of the last chunk and the stack (`finalize`): each subtree on the
stack, smallest first, is the left sibling of what is to its right. -/
def finish (key : Vector UInt32 8) (flags : UInt32) :
    List (Option (Vector UInt32 8)) → Node → Node
  | [], node => node
  | none :: stack, node => finish key flags stack node
  | some left :: stack, node =>
    finish key flags stack (parentNode key flags left node.chainingValue)

/-- The root of the tree, with `counter` chunks on the stack and `more` chunks of 1024 bytes
before the last chunk in `bytes`. -/
def rootFrom (key : Vector UInt32 8) (flags : UInt32) :
    ℕ → ℕ → List (Option (Vector UInt32 8)) → List UInt8 → Node
  | 0, counter, stack, bytes => finish key flags stack (chunkNode key flags counter bytes)
  | more + 1, counter, stack, bytes =>
    rootFrom key flags more (counter + 1)
      (push key flags stack (chunkNode key flags counter (bytes.take 1024)).chainingValue)
      (bytes.drop 1024)

/-- The root of the tree of `input` (the draft, Sections 4.1 and 4.2; `update` and `finalize`).
The input is cut into chunks of 1024 bytes. The last chunk can be shorter, and it is not empty
unless the input is. -/
def rootNode (key : Vector UInt32 8) (flags : UInt32) (input : List UInt8) : Node :=
  rootFrom key flags ((input.length - 1) / 1024) 0 [] input

/-! ## The modes -/

/-- A mode of BLAKE3 with its parameter (the draft, Section 1.1). -/
inductive Mode
  /-- The unkeyed mode (`hash`). -/
  | hash
  /-- The keyed mode (`keyed_hash`), with its key. -/
  | keyed (key : Vector UInt8 32)
  /-- Key derivation (`derive_key`), with the bytes of its context string. -/
  | deriveKey (context : List UInt8)

/-- The key that a context string gives to key derivation (the draft, Section 2.5;
`new_derive_key`): the hash of the string, with `Flag.deriveKeyContext` on every compression. -/
def contextKey (context : List UInt8) : Vector UInt32 8 :=
  firstHalf ((rootNode IV Flag.deriveKeyContext context).rootWords 0)

/-- The chaining value that a mode starts every chunk and every parent from: `IV`, the key of the
keyed mode, or the key of the context string. -/
def Mode.key : Mode → Vector UInt32 8
  | .hash => IV
  | .keyed key => keyWords key
  | .deriveKey context => contextKey context

/-- The flag that a mode sets on every compression. -/
def Mode.flags : Mode → UInt32
  | .hash => 0
  | .keyed _ => Flag.keyedHash
  | .deriveKey _ => Flag.deriveKeyMaterial

/-- The root of the tree of `input` in a mode. Its `Node.digest` is the hash, and `Node.output`
and `Node.outputBlock` give output of any length. -/
def Mode.root (mode : Mode) (input : List UInt8) : Node := rootNode mode.key mode.flags input

/-! ## The prefixes of a stream

A transcript of Hinoki hashes all that it has absorbed so far for each challenge, so a run hashes
many prefixes of one stream. Their trees share every chunk before the last one of the shorter
prefix, and the stack after those chunks. `Prefixes` keeps the stack before each chunk of a
stream, and `Prefixes.root` hashes a prefix from it with the work of one chunk.
`Prefixes.root_eq` says that this is the root that `Mode.root` gives, so the sharing is a way to
compute and not another definition of the hash. -/

/-- The chaining values of the first `count` chunks of `bytes`, which are chunks `counter` and on
of the input. -/
def chunkValues (key : Vector UInt32 8) (flags : UInt32) :
    ℕ → ℕ → List UInt8 → List (Vector UInt32 8)
  | 0, _, _ => []
  | count + 1, counter, bytes =>
    (chunkNode key flags counter (bytes.take 1024)).chainingValue
      :: chunkValues key flags count (counter + 1) (bytes.drop 1024)

/-- `rootFrom` puts the chaining values of the chunks before the last on the stack, in order, and
finishes with the last chunk. -/
theorem rootFrom_eq (key : Vector UInt32 8) (flags : UInt32) (more counter : ℕ)
    (stack : List (Option (Vector UInt32 8))) (bytes : List UInt8) :
    rootFrom key flags more counter stack bytes =
      finish key flags ((chunkValues key flags more counter bytes).foldl (push key flags) stack)
        (chunkNode key flags (counter + more) (bytes.drop (1024 * more))) := by
  induction more generalizing counter stack bytes with
  | zero => simp [rootFrom, chunkValues]
  | succ more ih =>
    have hdrop : (bytes.drop 1024).drop (1024 * more) = bytes.drop (1024 * (more + 1)) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [rootFrom, ih, chunkValues, List.foldl_cons, hdrop, Nat.add_right_comm counter 1 more]
    rfl

/-- A chunk that lies within the first `n` bytes has the same chaining value in the prefix as in
the whole: it is hashed without what comes after it. -/
theorem chunkValues_take (key : Vector UInt32 8) (flags : UInt32) {count n : ℕ}
    (h : 1024 * count ≤ n) (counter : ℕ) (bytes : List UInt8) :
    chunkValues key flags count counter (bytes.take n) =
      chunkValues key flags count counter bytes := by
  induction count generalizing n counter bytes with
  | zero => rfl
  | succ count ih =>
    rw [chunkValues, chunkValues, List.take_take, List.drop_take, ih (by omega),
      Nat.min_eq_left (by omega)]

/-- The stack before each of the first `count` chunks of `bytes` and after the last of them:
entry `k` is `stack` with the first `k` chunks on it. -/
def stacksFrom (key : Vector UInt32 8) (flags : UInt32) :
    ℕ → ℕ → List (Option (Vector UInt32 8)) → List UInt8 →
      List (List (Option (Vector UInt32 8)))
  | 0, _, stack, _ => [stack]
  | count + 1, counter, stack, bytes =>
    stack :: stacksFrom key flags count (counter + 1)
      (push key flags stack (chunkNode key flags counter (bytes.take 1024)).chainingValue)
      (bytes.drop 1024)

/-- Entry `k` of `stacksFrom` is the stack with the first `k` chunks on it. -/
theorem getElem?_stacksFrom (key : Vector UInt32 8) (flags : UInt32) {k count : ℕ}
    (h : k ≤ count) (counter : ℕ) (stack : List (Option (Vector UInt32 8)))
    (bytes : List UInt8) :
    (stacksFrom key flags count counter stack bytes)[k]? =
      some ((chunkValues key flags k counter bytes).foldl (push key flags) stack) := by
  induction k generalizing count counter stack bytes with
  | zero => cases count <;> simp [stacksFrom, chunkValues]
  | succ k ih =>
    obtain ⟨count, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by omega⟩
    simp [stacksFrom, chunkValues, ih (Nat.le_of_succ_le_succ h)]

/-- A stream with what its hash in `mode` shares with the hashes of its prefixes. -/
structure Prefixes (mode : Mode) where
  /-- The stream. -/
  stream : List UInt8
  /-- The stack before each whole chunk of the stream and after the last one: entry `k` has the
  first `k` chunks on it. -/
  stacks : List (List (Option (Vector UInt32 8)))
  /-- The stacks are those of the stream. -/
  stacks_eq : stacks = stacksFrom mode.key mode.flags (stream.length / 1024) 0 [] stream

/-- Hash the whole chunks of a stream once, for the hashes of its prefixes. -/
def Prefixes.of (mode : Mode) (stream : List UInt8) : Prefixes mode where
  stream := stream
  stacks := stacksFrom mode.key mode.flags (stream.length / 1024) 0 [] stream
  stacks_eq := rfl

/-- The root of the tree of the first `n` bytes of the stream: the stack before the last chunk of
the prefix, finished with that chunk. -/
def Prefixes.root {mode : Mode} (p : Prefixes mode) (n : ℕ) : Node :=
  let chunks := (n - 1) / 1024
  finish mode.key mode.flags (p.stacks.getD chunks [])
    (chunkNode mode.key mode.flags chunks
      ((p.stream.drop (1024 * chunks)).take (n - 1024 * chunks)))

/-- **Sharing gives the same root.** `Prefixes.root` on the first `n` bytes of a stream is the
root that `Mode.root` gives for those bytes. -/
theorem Prefixes.root_eq {mode : Mode} (p : Prefixes mode) {n : ℕ} (hn : n ≤ p.stream.length) :
    p.root n = mode.root (p.stream.take n) := by
  have hchunks : (n - 1) / 1024 ≤ p.stream.length / 1024 := by omega
  have hwithin : 1024 * ((n - 1) / 1024) ≤ n := by omega
  rw [Prefixes.root, Mode.root, rootNode, List.length_take, Nat.min_eq_left hn, rootFrom_eq,
    chunkValues_take _ _ hwithin, Nat.zero_add, List.drop_take, p.stacks_eq,
    List.getD_eq_getElem?_getD, getElem?_stacksFrom _ _ hchunks, Option.getD_some]

/-! ## The shape of the tree

By `rootFrom_eq` the root of `n` chunks is `finish` on the stack of the first `n - 1` and the node
of the last. These are the trees that it gives for three, four and five chunks, for any chaining
values `a`, `b`, `c` and `d` and any last node. They are the trees of the two rules of the draft's
Section 4.2, and between them they take every case of `push` and `finish`. -/

/-- Three chunks: the first two are the left subtree of the root, and the last is its right
child. -/
example (key : Vector UInt32 8) (flags : UInt32) (a b : Vector UInt32 8) (last : Node) :
    finish key flags ([a, b].foldl (push key flags) []) last =
      parentNode key flags (parentNode key flags a b).chainingValue last.chainingValue := rfl

/-- Four chunks: two under each child of the root. -/
example (key : Vector UInt32 8) (flags : UInt32) (a b c : Vector UInt32 8) (last : Node) :
    finish key flags ([a, b, c].foldl (push key flags) []) last =
      parentNode key flags (parentNode key flags a b).chainingValue
        (parentNode key flags c last.chainingValue).chainingValue := rfl

/-- Five chunks: the first four are the left subtree of the root, complete, and the last is its
right child. -/
example (key : Vector UInt32 8) (flags : UInt32) (a b c d : Vector UInt32 8) (last : Node) :
    finish key flags ([a, b, c, d].foldl (push key flags) []) last =
      parentNode key flags
        (parentNode key flags (parentNode key flags a b).chainingValue
          (parentNode key flags c d).chainingValue).chainingValue
        last.chainingValue := rfl

/-! ## Known answers

Example B.1 of the draft, fifteen test vectors of the reference implementation
(`test_vectors/test_vectors.json`), and one output of the `blake3` crate.

A test vector is for `n` bytes of input, of which byte `i` is `i % 251`, and gives the first 131
bytes of the output in each mode. The ones here are:

* for 0, 1, 64 and 65 bytes in each mode, which are an empty block, a short one, a full one, and
  two blocks;
* for 1025 bytes in each mode, which are two chunks under a parent.

The ones for one byte are compared in all 131 bytes, which are three blocks of output, and the
others in their first 32.

All are checked in the kernel, by `decide +kernel`, so they add nothing to what is trusted. The
kernel takes a noticeable fraction of a second and a lot of memory for each compression, which is
why the longer test vectors are not here. `§ The shape of the tree` covers the trees of more
chunks.

`scripts/check-blake3-known-answers.py` computes every known answer of this section again, with a
transcription of the draft's pseudocode into Python, and CI runs it. So the bytes below have a
second source in the tree. -/

/-- The input of a test vector: `n` bytes, of which byte `i` is `i % 251`. -/
def testInput (n : ℕ) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-- The key of the test vectors: the ASCII bytes of `whats the Elvish word for friend`. -/
def testKey : Vector UInt8 32 :=
  #v[0x77, 0x68, 0x61, 0x74, 0x73, 0x20, 0x74, 0x68, 0x65, 0x20, 0x45, 0x6c,
     0x76, 0x69, 0x73, 0x68, 0x20, 0x77, 0x6f, 0x72, 0x64, 0x20, 0x66, 0x6f,
     0x72, 0x20, 0x66, 0x72, 0x69, 0x65, 0x6e, 0x64]

/-- The context string of the test vectors, as bytes. -/
def testContext : List UInt8 := "BLAKE3 2019-12-27 16:29:52 test vectors context".toUTF8.toList

/-- Example B.1 of the draft: the unkeyed hash of the four bytes of `IETF`. -/
example : (Mode.hash.root "IETF".toUTF8.toList).digest.toList =
    [0x83, 0xa2, 0xde, 0x1e, 0xe6, 0xf4, 0xe6, 0xab, 0x68, 0x68, 0x89, 0x24,
     0x8f, 0x4e, 0xc0, 0xcf, 0x4c, 0xc5, 0x70, 0x94, 0x46, 0xa6, 0x82, 0xff,
     0xd1, 0xcb, 0xb4, 0xd6, 0x16, 0x51, 0x81, 0xe2] := by decide +kernel

example : (Mode.hash.root (testInput 0)).output 32 =
    [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea,
     0x36, 0xdc, 0xc9, 0x49, 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
     0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62] := by decide +kernel

example : ((Mode.keyed testKey).root (testInput 0)).output 32 =
    [0x92, 0xb2, 0xb7, 0x56, 0x04, 0xed, 0x3c, 0x76, 0x1f, 0x9d, 0x6f, 0x62,
     0x39, 0x2c, 0x8a, 0x92, 0x27, 0xad, 0x0e, 0xa3, 0xf0, 0x95, 0x73, 0xe7,
     0x83, 0xf1, 0x49, 0x8a, 0x4e, 0xd6, 0x0d, 0x26] := by decide +kernel

example : ((Mode.deriveKey testContext).root (testInput 0)).output 32 =
    [0x2c, 0xc3, 0x97, 0x83, 0xc2, 0x23, 0x15, 0x4f, 0xea, 0x8d, 0xfb, 0x7c,
     0x1b, 0x16, 0x60, 0xf2, 0xac, 0x2d, 0xcb, 0xd1, 0xc1, 0xde, 0x82, 0x77,
     0xb0, 0xb0, 0xdd, 0x39, 0xb7, 0xe5, 0x0d, 0x7d] := by decide +kernel

example : (Mode.hash.root (testInput 1)).output 131 =
    [0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1, 0x4c, 0x88, 0x6e, 0x35,
     0xaf, 0xa0, 0x36, 0x73, 0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1,
     0x51, 0x02, 0x25, 0xd0, 0xf5, 0x92, 0xe2, 0x13, 0xc3, 0xa6, 0xcb, 0x8b,
     0xf6, 0x23, 0xe2, 0x0c, 0xdb, 0x53, 0x5f, 0x8d, 0x1a, 0x5f, 0xfb, 0x86,
     0x34, 0x2d, 0x9c, 0x0b, 0x64, 0xac, 0xa3, 0xbc, 0xe1, 0xd3, 0x1f, 0x60,
     0xad, 0xfa, 0x13, 0x7b, 0x35, 0x8a, 0xd4, 0xd7, 0x9f, 0x97, 0xb4, 0x7c,
     0x3d, 0x5e, 0x79, 0xf1, 0x79, 0xdf, 0x87, 0xa3, 0xb9, 0x77, 0x6e, 0xf8,
     0x32, 0x5f, 0x83, 0x29, 0x88, 0x6b, 0xa4, 0x2f, 0x07, 0xfb, 0x13, 0x8b,
     0xb5, 0x02, 0xf4, 0x08, 0x1c, 0xbc, 0xec, 0x31, 0x95, 0xc5, 0x87, 0x1e,
     0x6c, 0x23, 0xe2, 0xcc, 0x97, 0xd3, 0xc6, 0x9a, 0x61, 0x3e, 0xba, 0x13,
     0x1e, 0x5f, 0x13, 0x51, 0xf3, 0xf1, 0xda, 0x78, 0x65, 0x45, 0xe5] := by decide +kernel

example : ((Mode.keyed testKey).root (testInput 1)).output 131 =
    [0x6d, 0x78, 0x78, 0xdf, 0xff, 0x2f, 0x48, 0x56, 0x35, 0xd3, 0x90, 0x13,
     0x27, 0x8a, 0xe1, 0x4f, 0x14, 0x54, 0xb8, 0xc0, 0xa3, 0xa2, 0xd3, 0x4b,
     0xc1, 0xab, 0x38, 0x22, 0x8a, 0x80, 0xc9, 0x5b, 0x65, 0x68, 0xc0, 0x49,
     0x06, 0x09, 0x41, 0x30, 0x06, 0xfb, 0xd4, 0x28, 0xeb, 0x3f, 0xd1, 0x4e,
     0x77, 0x56, 0xd9, 0x0f, 0x73, 0xa4, 0x72, 0x5f, 0xad, 0x14, 0x7f, 0x7b,
     0xf7, 0x0f, 0xd6, 0x1c, 0x4e, 0x0c, 0xf7, 0x07, 0x48, 0x85, 0xe9, 0x2b,
     0x0e, 0x3f, 0x12, 0x59, 0x78, 0xb4, 0x15, 0x49, 0x86, 0xd4, 0xfb, 0x20,
     0x2a, 0x3f, 0x33, 0x1a, 0x3f, 0xb6, 0xcf, 0x34, 0x9a, 0x3a, 0x70, 0xe4,
     0x99, 0x90, 0xf9, 0x8f, 0xe4, 0x28, 0x97, 0x61, 0xc8, 0x60, 0x2c, 0x4e,
     0x6a, 0xb1, 0x13, 0x8d, 0x31, 0xd3, 0xb6, 0x22, 0x18, 0x07, 0x8b, 0x2f,
     0x3b, 0xa9, 0xa8, 0x8e, 0x1d, 0x08, 0xd0, 0xdd, 0x4c, 0xea, 0x11] := by decide +kernel

example : ((Mode.deriveKey testContext).root (testInput 1)).output 131 =
    [0xb3, 0xe2, 0xe3, 0x40, 0xa1, 0x17, 0xa4, 0x99, 0xc6, 0xcf, 0x23, 0x98,
     0xa1, 0x9e, 0xe0, 0xd2, 0x9c, 0xca, 0x2b, 0xb7, 0x40, 0x4c, 0x73, 0x06,
     0x33, 0x82, 0x69, 0x3b, 0xf6, 0x6c, 0xb0, 0x6c, 0x58, 0x27, 0xb9, 0x1b,
     0xf8, 0x89, 0xb6, 0xb9, 0x7c, 0x54, 0x77, 0xf5, 0x35, 0x36, 0x1c, 0xae,
     0xfc, 0xa0, 0xb5, 0xd8, 0xc4, 0x74, 0x64, 0x41, 0xc5, 0x76, 0x17, 0x11,
     0x19, 0x33, 0x15, 0x89, 0x50, 0x67, 0x0f, 0x9a, 0xa8, 0xa0, 0x5d, 0x79,
     0x1d, 0xaa, 0xe1, 0x0a, 0xc6, 0x83, 0xcb, 0xef, 0x8f, 0xaf, 0x89, 0x7c,
     0x84, 0xe6, 0x11, 0x4a, 0x59, 0xd2, 0x17, 0x3c, 0x3f, 0x41, 0x70, 0x23,
     0xa3, 0x5d, 0x69, 0x83, 0xf2, 0xc7, 0xdf, 0xa5, 0x7e, 0x7f, 0xc5, 0x59,
     0xad, 0x75, 0x1d, 0xbf, 0xb9, 0xff, 0xab, 0x39, 0xc2, 0xef, 0x8c, 0x4a,
     0xaf, 0xeb, 0xc9, 0xae, 0x97, 0x3a, 0x64, 0xf0, 0xc7, 0x65, 0x51] := by decide +kernel

example : (Mode.hash.root (testInput 64)).output 32 =
    [0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4, 0xb7, 0x88, 0x60, 0x6b,
     0xd2, 0x3f, 0x46, 0xe2, 0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d,
     0x1f, 0x4c, 0x6d, 0xc7, 0xf2, 0x51, 0x1b, 0x98] := by decide +kernel

example : ((Mode.keyed testKey).root (testInput 64)).output 32 =
    [0xba, 0x8c, 0xed, 0x36, 0xf3, 0x27, 0x70, 0x0d, 0x21, 0x3f, 0x12, 0x0b,
     0x1a, 0x20, 0x7a, 0x3b, 0x8c, 0x04, 0x33, 0x05, 0x28, 0x58, 0x6f, 0x41,
     0x4d, 0x09, 0xf2, 0xf7, 0xd9, 0xcc, 0xb7, 0xe6] := by decide +kernel

example : ((Mode.deriveKey testContext).root (testInput 64)).output 32 =
    [0xa5, 0xc4, 0xa7, 0x05, 0x3f, 0xa8, 0x6b, 0x64, 0x74, 0x6d, 0x4b, 0xb6,
     0x88, 0xd0, 0x6a, 0xd1, 0xf0, 0x2a, 0x18, 0xfc, 0xe9, 0xaf, 0xd3, 0xe8,
     0x18, 0xfe, 0xfa, 0xa7, 0x12, 0x6b, 0xf7, 0x3e] := by decide +kernel

example : (Mode.hash.root (testInput 65)).output 32 =
    [0xde, 0x1e, 0x5f, 0xa0, 0xbe, 0x70, 0xdf, 0x6d, 0x2b, 0xe8, 0xff, 0xfd,
     0x0e, 0x99, 0xce, 0xaa, 0x8e, 0xb6, 0xe8, 0xc9, 0x3a, 0x63, 0xf2, 0xd8,
     0xd1, 0xc3, 0x0e, 0xcb, 0x6b, 0x26, 0x3d, 0xee] := by decide +kernel

example : ((Mode.keyed testKey).root (testInput 65)).output 32 =
    [0xc0, 0xa4, 0xed, 0xef, 0xa2, 0xd2, 0xac, 0xcb, 0x92, 0x77, 0xc3, 0x71,
     0xac, 0x12, 0xfc, 0xdb, 0xb5, 0x29, 0x88, 0xa8, 0x6e, 0xdc, 0x54, 0xf0,
     0x71, 0x6e, 0x15, 0x91, 0xb4, 0x32, 0x6e, 0x72] := by decide +kernel

example : ((Mode.deriveKey testContext).root (testInput 65)).output 32 =
    [0x51, 0xfd, 0x05, 0xc3, 0xc1, 0xcf, 0xbc, 0x8e, 0xd6, 0x7d, 0x13, 0x9a,
     0xd7, 0x6f, 0x5c, 0xf8, 0x23, 0x6c, 0xd2, 0xac, 0xd2, 0x66, 0x27, 0xa3,
     0x0c, 0x10, 0x4d, 0xfd, 0x9d, 0x3f, 0xf8, 0xa8] := by decide +kernel

example : (Mode.hash.root (testInput 1025)).output 32 =
    [0xd0, 0x02, 0x78, 0xae, 0x47, 0xeb, 0x27, 0xb3, 0x4f, 0xae, 0xcf, 0x67,
     0xb4, 0xfe, 0x26, 0x3f, 0x82, 0xd5, 0x41, 0x29, 0x16, 0xc1, 0xff, 0xd9,
     0x7c, 0x8c, 0xb7, 0xfb, 0x81, 0x4b, 0x84, 0x44] := by decide +kernel

example : ((Mode.keyed testKey).root (testInput 1025)).output 32 =
    [0x35, 0x7d, 0xc5, 0x5d, 0xe0, 0xc7, 0xe3, 0x82, 0xc9, 0x00, 0xfd, 0x6e,
     0x32, 0x0a, 0xcc, 0x04, 0x14, 0x6b, 0xe0, 0x1d, 0xb6, 0xa8, 0xce, 0x72,
     0x10, 0xb7, 0x18, 0x9b, 0xd6, 0x64, 0xea, 0x69] := by decide +kernel

example : ((Mode.deriveKey testContext).root (testInput 1025)).output 32 =
    [0xef, 0xfa, 0xa2, 0x45, 0xf0, 0x65, 0xfb, 0xf8, 0x2a, 0xc1, 0x86, 0x83,
     0x9a, 0x24, 0x97, 0x07, 0xc3, 0xbd, 0xdf, 0x6d, 0x3f, 0xdd, 0xa2, 0x2d,
     0x1b, 0x95, 0xa3, 0xc9, 0x70, 0x37, 0x9b, 0xcb] := by decide +kernel

/-- Block `2 ^ 32` of the output of the unkeyed mode on no bytes, where the high word of the
counter is one. A compression that dropped that word would give block 0 here. The value is from
the `blake3` crate, version 1.8.9: `Hasher::new().finalize_xof()`, read from byte `2 ^ 38`. The
script above computes it as well. -/
example : ((Mode.hash.root []).outputBlock (2 ^ 32)).toList =
    [0xc1, 0x0e, 0xca, 0xc0, 0xca, 0x7d, 0x3f, 0x51, 0xeb, 0x3c, 0x3d, 0x7b,
     0xea, 0xe8, 0xb8, 0x27, 0xe1, 0xf4, 0x6a, 0x56, 0xc5, 0xa9, 0x81, 0xeb,
     0x10, 0x39, 0x85, 0x64, 0x54, 0x48, 0x22, 0x26, 0x9a, 0x8d, 0x33, 0xe5,
     0xef, 0xa3, 0x7b, 0x9d, 0x9c, 0x10, 0xe4, 0xdb, 0x09, 0xb4, 0x8d, 0xc0,
     0x8f, 0xab, 0x66, 0x32, 0x0a, 0x42, 0x63, 0x65, 0xf0, 0x5b, 0x3d, 0xb9,
     0x7e, 0xf3, 0x84, 0xa3] := by decide +kernel

end PQZcash.Hash.Blake3

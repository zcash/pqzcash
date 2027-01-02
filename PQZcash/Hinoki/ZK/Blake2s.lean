module

public import CompPoly.Data.Bytes.Bias
public import CompPoly.Data.Bytes.Delimited
public import PQZcash.Oracle.Comp

@[expose] public section

/-!
# The BLAKE2s suite of Hinoki as independent oracles

Hinoki hashes with BLAKE2s-256 (`crates/hinoki/src/suite.rs` of zakura-core at `8fd5d966`). The
domain labels of the chains are not of that revision: `Context.label` has those of common
`2b8f971e4`, where four of them are `v2` strings. Every hash is 32 bytes. The zero-knowledge
development models the calls that a proof makes as four random oracles. This file has the oracles
and says which call each query stands for. `PQZcash/Hinoki/Blake3.lean` models an older revision of
the Rust, which called BLAKE3; nothing under `PQZcash/Hinoki/ZK/` uses it.

## The calls of the Rust

* A labelled digest, `suite::domain(label)` (`suite.rs:10-16`): BLAKE2s with the personalization
  `HinokiS1` on the length of the label in 8 bytes, the label, and then what the caller absorbs.
  The transcripts and the proofs of work are labelled digests.
* A squeeze, `suite::expand(state)` (`suite.rs:19-21`, `:47-87`): the 32-byte digest of the
  state is hashed to a root, and block `i` of the output is a hash of the root with `i` in its
  parameters.
* A keyed stream, `suite::salts(seed)` (`suite.rs:25-33`): a root is the hash of a label under
  the key `seed`, and the blocks are derived from it as in a squeeze.
* The Merkle hashes (`pcs/commitment.rs:744-751` at zakura-core `18b3a519`, `:344-348` at
  `8fd5d966`): BLAKE2s with the personalization `HinokiN1` for a node, `HinokiL1` for a leaf
  without a salt and `HinokiA1` for a salted leaf. From `e10e6383`, and at `18b3a519`, the tree of
  level 0 has leaves without a salt (`hash_leaf(row, None)`, `LEAF_PERSONAL`, over the 256 bytes
  of a column of 16 elements) and the tree of level 1 keeps its salts (`hash_leaf(row, Some(salt))`,
  `SALTED_LEAF_PERSONAL`, over the 32-byte salt and the 128 bytes of a column of 8 elements;
  `pcs/commitment.rs:957-971` at `18b3a519`). Before `e10e6383` both trees have salted leaves.

## The oracles

* `transcript` answers `(context, input)` with the labelled digest of `input` under the label
  of `context`. It has two more points, for the two calls of a squeeze: `(streamRoot, d)` is
  the root of the stream on the digest `d`, and `(streamBlock, r ++ i)` is block `i` of the
  stream with the root `r`, with `i` in 4 bytes (`Transcript.sample` of
  `Blake2sTranscript.lean`).
* `merkleLeaf` answers for both kinds of Merkle leaf. A query is a kind, `LeafKind.plain` or
  `LeafKind.salted`, and the bytes that the leaf hashes; the kind is the personalization.
  `merkleNode` answers for the inner nodes.
* `rowSalts` answers `(seed, i)` with block `i` of the stream of the salts under `seed`.

`blake2sCall` says which call each query stands for, and `blake2sCall_injective` that no two
queries stand for the same one: the personalizations differ, and under `HinokiS1` the length in
front of the label makes the message determine the label and the input (`domainMessage_inj`).
The two kinds of leaf are one oracle on the disjoint union of their inputs, which is the same as
two independent random functions, one for each personalization.

## What is idealized

* BLAKE2s under different personalizations, keys or tree parameters is taken to be independent
  random functions. Its compression function is not modelled.
* **The stream of the salts.** Block `i` is a random function of the seed and `i`. The Rust
  derives it in two calls: the root is the hash of the label `Hinoki/S1/row-salts` under the
  key `seed`, and block `i` is the block function of a squeeze on that root (`suite.rs:47-87`).
  What an observer of the Rust can do and an observer of the model cannot:
  1. ask the block function on a root of its choice and compare with a salt. The root of the
     stream of the salts is in no proof and no transcript, and it is a hash under a key that
     the observer does not have. A query hits it with probability `1 / 2 ^ 256`;
  2. ask the keyed hash under a seed of its choice. The seed is uniform and is not published.
     A query hits it with probability `1 / 2 ^ 256`;
  3. see that the root of the salts is the root of a squeeze of a transcript, which is public.
     Both are hashes of 32 bytes with different keys, so this has probability `1 / 2 ^ 256`
     for each squeeze of an attempt.
  These are three terms of the form `(queries + squeezes) / 2 ^ 256`. They are not in the
  bounds of this development, and nothing else is lost: with the root and the seed unknown,
  the blocks of the stream are answers at points that the observer has not asked.

## The revision of the citations

The line numbers of `suite.rs`, `transcript/mod.rs`, of the hashes and the salts in
`pcs/commitment.rs`, and of the samples and the work of `proof/reductions/sumcheck.rs` that the
files under `PQZcash/Hinoki/ZK/` cite are those of `8fd5d966`. The other citations of the Rust
are at the revision that their file names, most of them `aebabca8`; `notes/rust-drift.md` maps
those lines to `8fd5d966`. The labels of `Context.label` and their line numbers are those of
common `2b8f971e4`; at `8fd5d966` four of the five labels of the chains were other strings.

## What the oracles leave out

The streams `suite::masks` and `suite::weights`, the stream of the witness masking and the digests
of the keys are not oracles here. For the masks this is covered: the pads of the prover are uniform
randomness of the model. For the weights it is an idealization. The Rust expands the weights
of the cell bindings by `suite::weights(seed)` from a seed that is a public sample of the
circuit transcript: the root is a hash of a label under the key `seed`, and block `i` is the
block function of the squeezes, which the model calls `streamBlock`. In the model the weights
are an argument `bindWeight` that asks no oracle. An observer of the Rust can compute the
weights again from the published proof and the block function; the observer of the model
cannot, and no bound of this development has a term for it.
-/

namespace PQZcash.Hinoki.ZK

open CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- A 32-byte BLAKE2s hash. A salt and a seed have this type too. -/
abbrev Digest := Vector UInt8 32

/-- An answer of the transcript oracle or of a stream: one block of 32 bytes. It is a digest;
the name says that it is read as the block of a round. -/
abbrev Block := Vector UInt8 32

/-- The points of the transcript oracle: the contexts of the transcripts and of the proofs of
work, which are labels of `suite::domain`, and the two calls of a stream, which have no label. -/
inductive Context
  /-- The transcript of the circuit proof (`Blake2sTranscript::new`). -/
  | circuitProof
  /-- The transcript of the fp64 reduction. -/
  | fp64Reduction
  /-- The transcript of the ring switch. -/
  | ringSwitch
  /-- The transcript of the BEEP opening. -/
  | opening
  /-- The transcript that samples the points at which BEEP binds the witness. -/
  | witnessBinding
  /-- The proofs of work in the circuit proof. -/
  | circuitWork
  /-- The proofs of work in the fp64 reduction, the ring switch and the opening. -/
  | openingWork
  /-- The root of the stream of a squeeze: the hash of the digest of the state
  (`Reader::new`, `suite.rs:55`). Not a label. -/
  | streamRoot
  /-- A block of a stream: the hash of the root with the number of the block in the parameters
  (`Reader::fill`, `suite.rs:73-79`). Not a label. -/
  | streamBlock
  deriving DecidableEq

/-- The context is one of the five transcripts. The contexts of the proofs of work and the two
calls of a stream are not. -/
def Context.isChain : Context → Bool
  | circuitProof | fp64Reduction | ringSwitch | opening | witnessBinding => true
  | circuitWork | openingWork | streamRoot | streamBlock => false

/-- The two kinds of Merkle leaf, which differ in the personalization of the hash. -/
inductive LeafKind
  /-- A leaf without a salt: `HinokiL1` (`LEAF_PERSONAL`). From zakura-core `e10e6383` the tree
  of level 0 has these. -/
  | plain
  /-- A leaf with a salt in front of the column: `HinokiA1` (`SALTED_LEAF_PERSONAL`). From
  `e10e6383` the tree of level 1 has these; before it both trees have them, and so do both trees
  of the games of `fsOpenSeededGame` that the statement at `2 ^ 15` words uses. -/
  | salted
  deriving DecidableEq

/-- The uses of BLAKE2s that are modelled as separate oracles. -/
inductive Blake2sOracle
  /-- The labelled digests, which are the transcripts and the proofs of work, and the two
  calls of a squeeze. -/
  | transcript
  /-- Merkle leaves of both kinds. The kind of a query is its personalization. -/
  | merkleLeaf
  /-- Inner nodes of Merkle trees. -/
  | merkleNode
  /-- The keyed stream of the salts of a tree (`suite::salts`). -/
  | rowSalts
  deriving DecidableEq

-- Written out because `deriving Fintype` fails on enumerations in this version of Mathlib.
instance : Fintype Blake2sOracle where
  elems := {.transcript, .merkleLeaf, .merkleNode, .rowSalts}
  complete i := by cases i <;> decide

/-- What the four oracles take and return. A leaf query is its kind and the bytes that it
hashes. -/
def blake2s : OracleSpec Blake2sOracle where
  domain
    | .transcript => Context × List UInt8
    | .merkleLeaf => LeafKind × List UInt8
    | .merkleNode => List UInt8
    | .rowSalts => Digest × ℕ
  range
    | .transcript | .rowSalts => Block
    | .merkleLeaf | .merkleNode => Digest

instance : ∀ i, DecidableEq (blake2s.domain i)
  | .transcript => inferInstanceAs (DecidableEq (Context × List UInt8))
  | .merkleLeaf => inferInstanceAs (DecidableEq (LeafKind × List UInt8))
  | .merkleNode => inferInstanceAs (DecidableEq (List UInt8))
  | .rowSalts => inferInstanceAs (DecidableEq (Digest × ℕ))

instance : ∀ i, DecidableEq (blake2s.range i)
  | .transcript | .rowSalts => inferInstanceAs (DecidableEq Block)
  | .merkleLeaf | .merkleNode => inferInstanceAs (DecidableEq Digest)

-- Noncomputable: compiled, it enumerated all `2 ^ 256` blocks when a program started.
noncomputable instance : ∀ i, Fintype (blake2s.range i)
  | .transcript | .rowSalts => (inferInstance : Fintype Block)
  | .merkleLeaf | .merkleNode => (inferInstance : Fintype Digest)

instance : ∀ i, Nonempty (blake2s.range i)
  | .transcript | .rowSalts => inferInstanceAs (Nonempty Block)
  | .merkleLeaf | .merkleNode => inferInstanceAs (Nonempty Digest)

/-- A computation that uses BLAKE2s only through the four oracles. -/
abbrev Blake2sComp := MultiOracleComp blake2s

/-- Hash an input under one of the contexts of the transcript oracle. -/
def hashInContext (input : Context × List UInt8) : Blake2sComp Block :=
  ask (spec := blake2s) .transcript input

/-- Block `block` of the stream of the salts under `seed`: bytes `32 * block` to
`32 * block + 31` of the stream, which are the salt of column `block`
(`pcs/commitment.rs:105-107`). -/
def rowSaltsBlock (seed : Digest) (block : ℕ) : Blake2sComp Block :=
  ask (spec := blake2s) .rowSalts (seed, block)

/-! ## What the queries stand for

A call of BLAKE2s is fixed by its parameters and its message. The calls of Hinoki differ in the
personalization, or in the key and the block of a stream. `blake2sCall` says which call each
oracle query stands for. -/

/-- The bytes of a label: its UTF-8 encoding. -/
def labelBytes (label : String) : List UInt8 := label.toByteArray.data.toList

/-- Two labels with the same bytes are equal. -/
theorem labelBytes_injective : Function.Injective labelBytes := fun _ _ h =>
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

/-- What a labelled digest hashes when its caller has absorbed `input`: the length of the label
in 8 bytes, the label, and the input (`suite::domain`, `suite.rs:10-16`). -/
def domainMessage (label : String) (input : List UInt8) : List UInt8 :=
  encodeU64 (labelBytes label).length ++ labelBytes label ++ input

/-- **A labelled message determines its label and its input**, for labels shorter than `2 ^ 64`
bytes. The length says where the label ends. -/
theorem domainMessage_inj {l l' : String} {x x' : List UInt8}
    (hl : (labelBytes l).length < 2 ^ 64) (hl' : (labelBytes l').length < 2 ^ 64)
    (h : domainMessage l x = domainMessage l' x') : l = l' ∧ x = x' := by
  simp only [domainMessage, List.append_assoc] at h
  obtain ⟨hlen, h⟩ := List.append_inj h (by simp)
  obtain ⟨hlabel, hx⟩ := List.append_inj h (toListLE_inj_of_lt (by exact hl) (by exact hl') hlen)
  exact ⟨labelBytes_injective hlabel, hx⟩

/-- A call of BLAKE2s, as far as the calls of Hinoki differ. -/
inductive Blake2sCall
  /-- A hash of `message` with an 8-byte personalization, no key and 32 bytes of output. -/
  | personal (personal : String) (message : List UInt8)
  /-- Block `block` of the stream whose root is the hash of `label` under the key `key`. -/
  | keyedBlock (key : Digest) (label : String) (block : ℕ)
  /-- The root of a stream without a key: the hash of `message` with the node offset `UNKNOWN`
  and no personalization (`suite.rs:55`). -/
  | streamRoot (message : List UInt8)
  /-- A block of a stream. `input` is the root and then the number of the block in 4 bytes;
  the Rust hashes the root with that number in the node offset (`suite.rs:73-79`). -/
  | streamBlock (input : List UInt8)
  deriving DecidableEq

/-- The label that Hinoki gives `suite::domain` for a context, and none for the two calls of a
stream. The labels of the five chains are those of the Rust at common `2b8f971e4`
(`transcript/mod.rs:39`, `pcs/mod.rs:35-36`, `pcs/beep/mod.rs:43-44`), and those of the two
searches are `SUMCHECK_WORK_DOMAIN` and `WORK_DOMAIN` (`transcript/mod.rs:26`, `:22`). The
theorems read a label through `label_injective` and `length_label_lt` alone. The earlier
BLAKE3 model (`Hinoki/Blake3.lean`) keeps a table of its own and is not compared with the
Rust. -/
def Context.label : Context → Option String
  | circuitProof => some "Halo2 BitZ circuit proof v1"
  | fp64Reduction => some "Halo2 BitZ reduction v2"
  | ringSwitch => some "Halo2 BitZ ring switch v2"
  | opening => some "Halo2 BEEP opening v2"
  | witnessBinding => some "Halo2 BEEP witness binding v2"
  | circuitWork => some "zcash/halo2-blake2s-bitz/work/v1"
  | openingWork => some "Halo2 BitZ opening proof of work v1"
  | streamRoot => none
  | streamBlock => none

/-- The labels of the contexts differ. -/
theorem Context.label_injective {c c' : Context} {l : String} (h : c.label = some l)
    (h' : c'.label = some l) : c = c' := by
  cases c <;> cases c' <;> simp only [Context.label, Option.some.injEq, reduceCtorEq] at h h' <;>
    first | rfl | exact absurd (h.trans h'.symm) (by decide)

/-- The label of a context is shorter than `2 ^ 64` bytes. -/
theorem Context.length_label_lt {c : Context} {l : String} (h : c.label = some l) :
    (labelBytes l).length < 2 ^ 64 := by
  cases c <;> simp only [Context.label, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    decide

/-- What a query of the transcript oracle asks of BLAKE2s: a labelled digest, or one of the two
calls of a stream. -/
def transcriptCall (context : Context) (input : List UInt8) : Blake2sCall :=
  match context.label with
  | some label => .personal "HinokiS1" (domainMessage label input)
  | none => if context = .streamRoot then .streamRoot input else .streamBlock input

/-- Different queries of the transcript oracle are different calls. -/
theorem transcriptCall_inj {c c' : Context} {x x' : List UInt8}
    (h : transcriptCall c x = transcriptCall c' x') : c = c' ∧ x = x' := by
  unfold transcriptCall at h
  cases hl : c.label with
  | some l =>
    cases hl' : c'.label with
    | some l' =>
      rw [hl, hl'] at h
      simp only [Blake2sCall.personal.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := domainMessage_inj (Context.length_label_lt hl)
        (Context.length_label_lt hl') h
      exact ⟨Context.label_injective hl hl', rfl⟩
    | none =>
      rw [hl, hl'] at h
      split_ifs at h
  | none =>
    cases hl' : c'.label with
    | some l' =>
      rw [hl, hl'] at h
      split_ifs at h
    | none =>
      rw [hl, hl'] at h
      cases c <;> cases c' <;> simp_all [Context.label]

/-- The personalization of a query of the transcript oracle, if it has one, is `HinokiS1`. -/
theorem transcriptCall_personal {c : Context} {x : List UInt8} {p : String} {m : List UInt8}
    (h : transcriptCall c x = .personal p m) : p = "HinokiS1" := by
  unfold transcriptCall at h
  split at h
  · exact (Blake2sCall.personal.inj h).1.symm
  · split_ifs at h

/-- The personalization of a kind of leaf (`LEAF_PERSONAL` and `SALTED_LEAF_PERSONAL`). -/
def LeafKind.personal : LeafKind → String
  | plain => "HinokiL1"
  | salted => "HinokiA1"

/-- The personalizations of the two kinds of leaf differ. -/
theorem LeafKind.personal_injective : Function.Injective LeafKind.personal := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- What a query asks of BLAKE2s. The personalizations are `suite::PERSONAL` (`suite.rs:6`) and
those of `pcs/commitment.rs:344-348` (`:744-746` at zakura-core `18b3a519`); the label of the
stream is that of `suite::salts` (`suite.rs:25-27`). A leaf query is hashed under the
personalization of its kind. -/
def blake2sCall : blake2s.Query → Blake2sCall
  | ⟨.transcript, (context, input)⟩ => transcriptCall context input
  | ⟨.merkleLeaf, (kind, input)⟩ => .personal kind.personal input
  | ⟨.merkleNode, input⟩ => .personal "HinokiN1" input
  | ⟨.rowSalts, (seed, block)⟩ => .keyedBlock seed "Hinoki/S1/row-salts" block

/-- A query of the transcript oracle is no keyed block. -/
theorem transcriptCall_ne_keyedBlock (c : Context) (x : List UInt8) (key : Digest)
    (label : String) (block : ℕ) : transcriptCall c x ≠ .keyedBlock key label block := by
  unfold transcriptCall
  split
  · exact fun h => by cases h
  · split_ifs <;> exact fun h => by cases h

/-- **The oracles are separate.** Different queries stand for different calls of BLAKE2s: the
personalizations differ, a keyed call and a call of a stream are no calls with a
personalization, and under `HinokiS1` the message determines the label and the input. The
keyed block of the salts is one call in this table. In the Rust it is two, and the second is
the block function of a squeeze (the module docstring, "What is idealized"). -/
theorem blake2sCall_injective : Function.Injective blake2sCall := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  cases i <;> cases j
  case transcript.transcript =>
    obtain ⟨c, x⟩ := x
    obtain ⟨c', y⟩ := y
    obtain ⟨rfl, rfl⟩ := transcriptCall_inj h
    rfl
  case rowSalts.rowSalts =>
    obtain ⟨s, b⟩ := x
    obtain ⟨s', b'⟩ := y
    simp only [blake2sCall, Blake2sCall.keyedBlock.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  case merkleLeaf.merkleLeaf =>
    obtain ⟨k, x⟩ := x
    obtain ⟨k', y⟩ := y
    obtain ⟨hk, rfl⟩ := Blake2sCall.personal.inj h
    obtain rfl := LeafKind.personal_injective hk
    rfl
  case merkleNode.merkleNode =>
    obtain rfl : x = y := (Blake2sCall.personal.inj h).2
    rfl
  case transcript.merkleLeaf =>
    obtain ⟨c, x⟩ := x
    obtain ⟨k, y⟩ := y
    have := transcriptCall_personal h
    cases k <;> exact absurd this (by decide)
  case transcript.merkleNode =>
    obtain ⟨c, x⟩ := x
    exact absurd (transcriptCall_personal h) (by decide)
  case merkleLeaf.transcript =>
    obtain ⟨k, x⟩ := x
    obtain ⟨c, y⟩ := y
    have := transcriptCall_personal h.symm
    cases k <;> exact absurd this (by decide)
  case merkleNode.transcript =>
    obtain ⟨c, y⟩ := y
    exact absurd (transcriptCall_personal h.symm) (by decide)
  case transcript.rowSalts =>
    obtain ⟨c, x⟩ := x
    obtain ⟨s, b⟩ := y
    exact absurd h (transcriptCall_ne_keyedBlock _ _ _ _ _)
  case rowSalts.transcript =>
    obtain ⟨s, b⟩ := x
    obtain ⟨c, y⟩ := y
    exact absurd h.symm (transcriptCall_ne_keyedBlock _ _ _ _ _)
  case rowSalts.merkleLeaf =>
    obtain ⟨s, b⟩ := x
    obtain ⟨k, y⟩ := y
    cases h
  case rowSalts.merkleNode =>
    obtain ⟨s, b⟩ := x
    cases h
  case merkleLeaf.rowSalts =>
    obtain ⟨k, x⟩ := x
    obtain ⟨s, b⟩ := y
    cases h
  case merkleNode.rowSalts =>
    obtain ⟨s, b⟩ := y
    cases h
  case merkleLeaf.merkleNode =>
    obtain ⟨k, x⟩ := x
    have := (Blake2sCall.personal.inj h).1
    cases k <;> exact absurd this (by decide)
  case merkleNode.merkleLeaf =>
    obtain ⟨k, y⟩ := y
    have := (Blake2sCall.personal.inj h).1
    cases k <;> exact absurd this (by decide)

end PQZcash.Hinoki.ZK

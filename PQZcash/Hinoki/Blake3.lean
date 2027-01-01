module

public import CompPoly.Data.Bytes.Bias
public import PQZcash.Hash.Blake3
public import PQZcash.Oracle.Comp

@[expose] public section

/-!
# BLAKE3 as independent oracles

Hinoki uses BLAKE3 in two modes. Its transcripts, proofs of work and Merkle trees use the
key-derivation mode, which takes a context string and acts as a separate hash function for each
one. The random weights that tie the Pallas circuit to the binary circuit come from the keyed mode,
which takes a 32-byte key. The formalization models these uses as five oracles that are independent
of each other. halo2's `writeups/PIOP.md` specifies the uses, and the Rust is in
`halo2_proofs/src/plonk/hinoki/`.

## The oracles

* `transcript` answers for every transcript and every proof of work. The context is part of its
  input, so it stands for seven hash functions.
* `merkleLeaf`, `merkleSaltedLeaf` and `merkleNode` answer for the three kinds of Merkle hash.
* `bindingWeights` answers for the keyed mode, which expands a 32-byte seed into a stream of bytes.
  Each query names the seed and a 64-byte block of the stream, by a natural number.
  `bindingWeightBytes` reads the weights from it, 16 bytes each.

`blake3Input` says which query to BLAKE3 each oracle query stands for, and `blake3Input_injective`
that no two name the same mode, input and block. So the five oracles never have to agree with each
other. BLAKE3 counts the blocks of its output in 64 bits, and two blocks below `2 ^ 64` have
different counters (`Hash.Blake3.counter_inj`). The verifier asks for block `k / 4` for the weight
`k` of a bound bit (`queries_bindingWeightBytes`), of which the Recovery key has 16,732
(`Composition.Recovery.boundBits`). A block from `2 ^ 64` on is a point that BLAKE3 does not have:
the model answers it, so its adversary may ask more than BLAKE3 offers.

BLAKE3 can return any number of bytes. Hinoki never samples more than 64 at once from a transcript,
and those are the first output block, so one answer of the transcript oracle is a `Block`.

The model takes all 64 bytes of an answer to be random. BLAKE3 links its blocks through a 32-byte
chaining value, and two inputs that collide in it agree in all of their output. So a bound below
about `q^2 / 2^256` for `q` queries says nothing about the real hash. The bounds for Hinoki's
transcripts and Merkle trees are not below that, but `collision_prob_le` for whole answers of the
transcript oracle would be.

## What the oracles leave out

Hinoki also uses BLAKE3 for the digests of its key, and to expand a seed into the mixer of the
masks. Neither use is modelled here.

The prover also runs the keyed mode on seeds that it keeps secret. It expands them into the salts
of the Merkle leaves (`pcs/commitment.rs`) and into the random values of its masks
(`pcs/beep/mod.rs`). These are queries to the function that `bindingWeights` models, under other
keys, and no definition here says how the prover makes them. They serve hiding, which nothing here
proves.

## BLAKE3 itself

`PQZcash/Hash/Blake3.lean` computes BLAKE3, and `blake3Tables` answers each oracle with it: a
query gets the output that `blake3Input` says that it stands for. No statement about the oracles
uses `blake3Tables`, since those are about random functions. It is there to compare a run of the
model with a run of the Rust verifier, hash for hash, which is what tests that `blake3Input` has
the modes and the context strings of the Rust.
-/

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- A 32-byte BLAKE3 hash. -/
abbrev Digest := Vector UInt8 32

/-- The first 64 bytes of BLAKE3's output. The first 32 of them are the hash of the same input. -/
abbrev Block := Vector UInt8 64

/-- The contexts of the transcripts and of the proofs of work. -/
inductive Context
  /-- The transcript of the circuit proof (`Blake3Transcript::new`). -/
  | circuitProof
  /-- The transcript of the fp64 reduction (`FP64_REDUCTION_DOMAIN`). -/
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
  deriving DecidableEq

/-- The uses of BLAKE3 that are modelled as separate oracles. -/
inductive Blake3Oracle
  /-- The transcripts and the proofs of work. -/
  | transcript
  /-- Merkle leaves without a salt. Only Hinoki's tests hash these, so the verifier never asks this
  oracle. -/
  | merkleLeaf
  /-- Merkle leaves with a salt, as in every commitment that Hinoki makes. -/
  | merkleSaltedLeaf
  /-- Inner nodes of Merkle trees. -/
  | merkleNode
  /-- The keyed mode, for the weights of the separated cell bindings
  (`proof/reductions/binary_sumcheck.rs`). -/
  | bindingWeights
  deriving DecidableEq

-- Written out because `deriving Fintype` fails on enumerations in this version of Mathlib.
instance : Fintype Blake3Oracle where
  elems := {.transcript, .merkleLeaf, .merkleSaltedLeaf, .merkleNode, .bindingWeights}
  complete i := by cases i <;> decide

/-- What the five oracles take and return. -/
def blake3 : OracleSpec Blake3Oracle where
  domain
    | .transcript => Context × List UInt8
    | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => List UInt8
    | .bindingWeights => Digest × ℕ
  range
    | .transcript | .bindingWeights => Block
    | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => Digest

instance : ∀ i, DecidableEq (blake3.domain i)
  | .transcript => inferInstanceAs (DecidableEq (Context × List UInt8))
  | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => inferInstanceAs (DecidableEq (List UInt8))
  | .bindingWeights => inferInstanceAs (DecidableEq (Digest × ℕ))

instance : ∀ i, DecidableEq (blake3.range i)
  | .transcript | .bindingWeights => inferInstanceAs (DecidableEq Block)
  | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => inferInstanceAs (DecidableEq Digest)

instance : ∀ i, Fintype (blake3.range i)
  | .transcript | .bindingWeights => inferInstanceAs (Fintype Block)
  | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => inferInstanceAs (Fintype Digest)

instance : ∀ i, Nonempty (blake3.range i)
  | .transcript | .bindingWeights => inferInstanceAs (Nonempty Block)
  | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => inferInstanceAs (Nonempty Digest)

/-- A computation that uses BLAKE3 only through the five oracles. -/
abbrev Blake3Comp := MultiOracleComp blake3

/-- Hash an input under one of the contexts of the transcript oracle. -/
def hashInContext (input : Context × List UInt8) : Blake3Comp Block :=
  ask (spec := blake3) .transcript input

/-- Block `block` of the keyed expansion of `seed`: bytes `64 * block` to `64 * block + 63` of the
stream. -/
def bindingWeightsBlock (seed : Digest) (block : ℕ) : Blake3Comp Block :=
  ask (spec := blake3) .bindingWeights (seed, block)

/-- Weight `k` of the keyed expansion of `seed`, as its 16 bytes. The verifier reads one weight for
each bound bit, 16 bytes at a time from the start of the stream, and takes each as an element of
the 128-bit field (`proof/reductions/binary_sumcheck.rs`). Block `k / 4` holds weight `k`. -/
def bindingWeightBytes (seed : Digest) (k : ℕ) : Blake3Comp (Vector UInt8 16) := do
  let block ← bindingWeightsBlock seed (k / 4)
  return Vector.ofFn fun i : Fin 16 => block[16 * (k % 4) + i.val]'(by have := i.isLt; omega)

/-- Byte `n` of the keyed expansion of `seed`, for fixed functions: byte `n % 64` of block
`n / 64`. -/
def bindingStreamByte (O : blake3.Tables) (seed : Digest) (n : ℕ) : UInt8 :=
  ((bindingWeightsBlock seed (n / 64)).runTables O)[n % 64]'(Nat.mod_lt n (by decide))

/-- Reading a weight makes one query, for the block that holds it. -/
theorem queries_bindingWeightBytes (O : blake3.Tables) (seed : Digest) (k : ℕ) :
    (bindingWeightBytes seed k).queries O = [⟨.bindingWeights, (seed, k / 4)⟩] := rfl

/-- Byte `i` of weight `k` is byte `16 * k + i` of the stream. So the weights use each byte of the
stream once, in order. -/
theorem getElem_bindingWeightBytes (O : blake3.Tables) (seed : Digest) (k : ℕ) {i : ℕ}
    (hi : i < 16) :
    ((bindingWeightBytes seed k).runTables O)[i] = bindingStreamByte O seed (16 * k + i) := by
  have hblock : (16 * k + i) / 64 = k / 4 := by omega
  have hbyte : (16 * k + i) % 64 = 16 * (k % 4) + i := by omega
  simp only [bindingStreamByte, hblock, hbyte]
  simp [bindingWeightBytes]

/-! ## What the queries stand for

A query to BLAKE3 is a mode with its context or key, an input, and a block of the output.
`blake3Input` says which one each oracle query stands for. The keyed queries have an empty input,
and the block index says which 64 bytes of the stream they read. -/

/-- The modes of BLAKE3 that the protocol uses. -/
inductive Blake3Mode
  /-- Key derivation, with a context string. -/
  | derive (context : String)
  /-- Keyed hashing, with a 32-byte key. -/
  | keyed (key : Digest)
  deriving DecidableEq

/-- The context string that Hinoki gives BLAKE3. -/
def Context.string : Context → String
  | circuitProof => "Halo2 BitZ circuit proof v1"
  | fp64Reduction => "Halo2 BitZ Akita reduction v1"
  | ringSwitch => "Halo2 BitZ ring switch v1"
  | opening => "Halo2 BEEP opening v1"
  | witnessBinding => "Halo2 BEEP witness binding v1"
  | circuitWork => "zcash/halo2-blake3-bitz/work/v1"
  | openingWork => "Halo2 BitZ opening proof of work v1"

/-- What a query asks of BLAKE3: the mode with its context or key, the input, and the block of the
output. The Merkle strings are `LEAF_DOMAIN`, `SALTED_LEAF_DOMAIN` and `NODE_DOMAIN` in Hinoki's
`pcs/commitment.rs`. -/
def blake3Input : blake3.Query → Blake3Mode × List UInt8 × ℕ
  | ⟨.transcript, (context, input)⟩ => (.derive context.string, input, 0)
  | ⟨.merkleLeaf, input⟩ => (.derive "Halo2 BitZ codeword Merkle leaf v1", input, 0)
  | ⟨.merkleSaltedLeaf, input⟩ => (.derive "Halo2 BitZ salted codeword Merkle leaf v1", input, 0)
  | ⟨.merkleNode, input⟩ => (.derive "Halo2 BitZ codeword Merkle node v1", input, 0)
  | ⟨.bindingWeights, (seed, block)⟩ => (.keyed seed, [], block)

/-- **The oracles are separate.** Different queries name different modes, inputs or blocks of
BLAKE3: the context strings all differ, and the keyed mode is another mode. Below `2 ^ 64`,
different blocks are different blocks of BLAKE3's output (`Hash.Blake3.counter_inj`). -/
theorem blake3Input_injective : Function.Injective blake3Input := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  cases i <;> cases j
  case transcript.transcript =>
    obtain ⟨c, x⟩ := x
    obtain ⟨c', y⟩ := y
    obtain ⟨hc, hx⟩ := Prod.mk.inj h
    obtain ⟨rfl, -⟩ := Prod.mk.inj hx
    have : c = c' := by cases c <;> cases c' <;> first | rfl | simp [Context.string] at hc
    rw [this]
  case bindingWeights.bindingWeights =>
    obtain ⟨s, b⟩ := x
    obtain ⟨s', b'⟩ := y
    simp only [blake3Input, Prod.mk.injEq, Blake3Mode.keyed.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  case transcript.merkleLeaf | transcript.merkleSaltedLeaf | transcript.merkleNode
      | transcript.bindingWeights =>
    obtain ⟨c, x⟩ := x
    have hc := (Prod.mk.inj h).1
    cases c <;> simp [Context.string] at hc
  case merkleLeaf.transcript | merkleSaltedLeaf.transcript | merkleNode.transcript
      | bindingWeights.transcript =>
    obtain ⟨c, y⟩ := y
    have hc := (Prod.mk.inj h).1
    cases c <;> simp [Context.string] at hc
  all_goals
    first
    | obtain ⟨-, hx⟩ := Prod.mk.inj h; obtain ⟨rfl, -⟩ := Prod.mk.inj hx; rfl
    | exact absurd (Prod.mk.inj h).1 (by simp)

/-! ## BLAKE3 itself -/

/-- The mode of BLAKE3 that a `Blake3Mode` is. A context string is hashed as its bytes in UTF-8,
as the `blake3` crate hashes it (`Hasher::new_derive_key`). -/
def Blake3Mode.mode : Blake3Mode → Hash.Blake3.Mode
  | .derive context => .deriveKey context.toUTF8.toList
  | .keyed key => .keyed key

/-- What BLAKE3 answers to a query of the transcript oracle or of the keyed mode: the block of
output that `blake3Input` names, in its mode and on its input. -/
def blake3Block (query : blake3.Query) : Block :=
  match blake3Input query with
  | (mode, input, index) => (mode.mode.root input).outputBlock index

/-- What BLAKE3 answers to a query of an oracle of the Merkle tree: the hash, which is the first
32 bytes of the output, in the mode and on the input that `blake3Input` names. -/
def blake3Digest (query : blake3.Query) : Digest :=
  match blake3Input query with
  | (mode, input, _) => (mode.mode.root input).digest

/-- **The oracles, answered by BLAKE3.** Each query gets what `blake3Input` says that it stands
for, computed by `PQZcash/Hash/Blake3.lean`. -/
def blake3Tables : blake3.Tables := fun i =>
  match i with
  | .transcript => fun asked => blake3Block ⟨.transcript, asked⟩
  | .merkleLeaf => fun input => blake3Digest ⟨.merkleLeaf, input⟩
  | .merkleSaltedLeaf => fun input => blake3Digest ⟨.merkleSaltedLeaf, input⟩
  | .merkleNode => fun input => blake3Digest ⟨.merkleNode, input⟩
  | .bindingWeights => fun asked => blake3Block ⟨.bindingWeights, asked⟩

end PQZcash.Hinoki

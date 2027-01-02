module

public import PQZcash.Hinoki.ZK.Blake2s
public import PQZcash.Hinoki.Spec.Hash

@[expose] public section

/-!
# The table of the concrete BLAKE2s

The theorems of the zero-knowledge development hold for every oracle table `O : blake2s.Tables`.
This file defines one table: the answers of BLAKE2s itself. `blake2sTable i q` is the call
`blake2sCall ⟨i, q⟩` that the query stands for (`Blake2s.lean`), evaluated by the executable
BLAKE2s of the specification (`Spec.Blake2s`, `Spec.personalizedHash` of `Spec/Hash.lean`).
It is a function, so it is evaluated at the points that a run asks and at no others.

* A call with a personalization is `Spec.personalizedHash`. The labelled digests of the
  transcripts and of the two searches are such calls, on the message of `domainMessage`.
* The root of a squeeze is BLAKE2s with no key and the node offset of an unknown XOF length
  on the digest, and a block of the stream is the output block of BLAKE2Xs at its number on
  that root: the two halves of `Spec.Blake2s.xof` (`suite.rs`, `Reader::new` and
  `Reader::fill`).
* A keyed block of the salts is block `i` of `Spec.Blake2s.xof` under the key `seed` on the
  label, as `Spec.checkSalts` computes it. The number of a block is a `u32` in the Rust; here
  it is read modulo `2 ^ 32`.

What is tested, and how: `hinoki-transcript` replays the transcripts of captured runs of
the Rust through `Transcript` at this table and compares every sampled byte and every search
(`TraceRefinement/Check/Transcript.lean`). The leaves, the nodes and the salts are not replayed
by that program; their entries here are built from the same functions as `Spec.checkMerkle`
and `Spec.checkSalts`, with which the captures are checked. Nothing here is a theorem about
BLAKE2s, and no statement of the development is specialised to this table.
-/

namespace PQZcash.Hinoki.ZK

namespace Blake2sTable

open Spec.Blake2s

/-- The first 32 bytes of a hash as a block, with zero bytes past the end of a shorter array.
Every hash below has 32 bytes. -/
def blockOf (b : ByteArray) : Vector UInt8 32 := Vector.ofFn fun i => (b[i.val]?).getD 0

/-- Output block `index` of BLAKE2Xs on the 32-byte root `root` (`Reader::fill`). -/
def outputBlock (root : ByteArray) (index : ℕ) : Vector UInt8 32 :=
  blockOf (appendDigest .empty (xofBlock (blockWords root 0) index.toUInt32) digestBytes)

/-- The answer of BLAKE2s to a call. -/
def callAnswer : Blake2sCall → Vector UInt8 32
  | .personal p m => blockOf (Spec.personalizedHash p.toUTF8 m.toByteArray)
  | .keyedBlock key label block =>
    outputBlock
      (appendDigest .empty
        (digestWords { xofLength := unknownXofLength } label.toUTF8 ⟨key.toArray⟩)
        digestBytes)
      block
  | .streamRoot m =>
    blockOf (appendDigest .empty (digestWords { xofLength := unknownXofLength } m.toByteArray)
      digestBytes)
  | .streamBlock input =>
    outputBlock (input.take 32).toByteArray (CompPoly.Bytes.ofListLE (input.drop 32))

end Blake2sTable

/-- **The table of the concrete BLAKE2s**: each query is answered by the call that it stands
for (`blake2sCall`), computed by the BLAKE2s of the specification. -/
def blake2sTable : blake2s.Tables
  | .transcript, q => Blake2sTable.callAnswer (blake2sCall ⟨.transcript, q⟩)
  | .merkleLeaf, q => Blake2sTable.callAnswer (blake2sCall ⟨.merkleLeaf, q⟩)
  | .merkleNode, q => Blake2sTable.callAnswer (blake2sCall ⟨.merkleNode, q⟩)
  | .rowSalts, q => Blake2sTable.callAnswer (blake2sCall ⟨.rowSalts, q⟩)

end PQZcash.Hinoki.ZK

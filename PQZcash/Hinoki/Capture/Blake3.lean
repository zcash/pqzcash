module

public import PQZcash.Hinoki.Capture.Replay

@[expose] public section

/-!
# Replaying a capture with BLAKE3 itself

`Capture.replays` reads the answer to every hash from the capture. The checks here compute the
hashes instead, with the BLAKE3 of `PQZcash/Hash/Blake3.lean`.

* `Capture.replaysBlake3` replays a capture through the model with `blake3Tables` for the
  oracles. So the model hashes with the modes and the context strings of `blake3Input`, and has to
  get every sample, every digest and every proof of work of the run, the root of every Merkle
  check, and the binding weights.
* `Capture.hashesAreBlake3` compares the hashes that a capture records and that the replay does
  not read back: those of the proofs of work, and of the leaves and the nodes of the Merkle checks.
  It also checks two uses of BLAKE3 that the oracles do not model: the mixer of the masks, and the
  point at which the tables of the sum claims are fingerprinted.
* `KeyCapture.digestIsBlake3` is a third such use: the key digest is the hash of the key that the
  capture records. Its strings are short, so the kernel can evaluate it.

Together they compare the context strings of the model, and the order of the bytes that it
hashes, with the Rust: a transcript, a proof of work or a Merkle hash under another string, or of
the bytes in another order, gives other answers than the run has, unless BLAKE3 collides.

## Sharing between prefixes

A transcript hashes all that it has absorbed so far for each sample and each proof of work. The
BEEP transcript of the Recovery proof absorbs close to a megabyte and is hashed more than two
hundred times, so hashing every prefix from its start would take hundreds of megabytes of BLAKE3.
`sharingTables` computes the same answers from one pass over each stream, with
`Hash.Blake3.Prefixes`, and `sharingTables_eq` proves that they are the same: the sharing is a way
to compute `blake3Tables`, and `replaysBlake3_eq` states the replay against `blake3Tables` itself.
-/

namespace PQZcash.Hinoki

open CompPoly.DelimitedCodec
open PQZcash.Oracle

namespace Capture

/-! ## The oracles, with the work of a stream shared -/

/-- The stream of a transcript, hashed once for the hashes of its prefixes. -/
structure SharedStream where
  /-- The context of the transcript. -/
  context : Context
  /-- The stream, with what its hash shares with the hashes of its prefixes. -/
  prefixes : Hash.Blake3.Prefixes (Blake3Mode.derive context.string).mode

/-- What BLAKE3 answers to a query of the transcript oracle. If the bytes are a prefix of a stream
in `shared` with the same context, the answer is computed from what that stream shares. -/
def sharedBlock (shared : List SharedStream) (context : Context) (bytes : List UInt8) : Block :=
  match shared.find? (fun s => s.context = context && bytes.isPrefixOf s.prefixes.stream) with
  | some s => (s.prefixes.root bytes.length).outputBlock 0
  | none => blake3Block ⟨.transcript, (context, bytes)⟩

/-- Sharing does not change an answer of the transcript oracle. -/
theorem sharedBlock_eq (shared : List SharedStream) (context : Context) (bytes : List UInt8) :
    sharedBlock shared context bytes = blake3Block ⟨.transcript, (context, bytes)⟩ := by
  unfold sharedBlock
  split
  · next s hs =>
    obtain ⟨hcontext, hbytes⟩ :
        s.context = context ∧ bytes.isPrefixOf s.prefixes.stream = true := by
      simpa using List.find?_some hs
    have hprefix : bytes <+: s.prefixes.stream := List.isPrefixOf_iff_prefix.mp hbytes
    rw [s.prefixes.root_eq hprefix.length_le, ← List.prefix_iff_eq_take.mp hprefix]
    subst hcontext
    rfl
  · rfl

/-- `blake3Tables`, with the answers of the transcript oracle computed through `shared`. -/
def sharingTables (shared : List SharedStream) : blake3.Tables := fun i =>
  match i with
  | .transcript => fun (context, bytes) => sharedBlock shared context bytes
  | .merkleLeaf => blake3Tables .merkleLeaf
  | .merkleSaltedLeaf => blake3Tables .merkleSaltedLeaf
  | .merkleNode => blake3Tables .merkleNode
  | .bindingWeights => blake3Tables .bindingWeights

/-- **Sharing changes no answer.** Whatever streams are shared, the functions are
`blake3Tables`. -/
theorem sharingTables_eq (shared : List SharedStream) : sharingTables shared = blake3Tables := by
  funext i
  cases i
  case transcript =>
    funext asked
    obtain ⟨context, bytes⟩ := asked
    exact sharedBlock_eq shared context bytes
  all_goals rfl

/-! ## The replay -/

/-- The stream of each transcript of a capture, hashed once. -/
def sharedStreams (c : Capture) : List SharedStream :=
  c.transcripts.filterMap fun t =>
    (context? t.domain).map fun context =>
      ({ context := context
         prefixes := Hash.Blake3.Prefixes.of _ (unhex t.stream) } : SharedStream)

/-- **The model replays the capture with BLAKE3 itself.** It is `replaysWith` against
`blake3Tables`, computed with the work of each stream shared (`replaysBlake3_eq`). The answers are
not the capture's, so the model has to arrive at every sampled byte of each stream, at the
decision of every proof of work and of every Merkle check, and at the binding weights, with
BLAKE3 in the modes and under the context strings of `blake3Input`. -/
def replaysBlake3 (c : Capture) : Bool := c.replaysWith (sharingTables c.sharedStreams)

/-- The replay with BLAKE3 is the replay against `blake3Tables`: the sharing is a way to compute
it. -/
theorem replaysBlake3_eq (c : Capture) : c.replaysBlake3 = c.replaysWith blake3Tables := by
  rw [replaysBlake3, sharingTables_eq]

/-! ## The hashes that a capture records -/

/-- Whether `hash` spells the hash that BLAKE3 gives a proof of work for the bytes that `input`
spells, in the context of that kind of proof of work. -/
def isWorkHash (context : Context) (input hash : String) : Bool :=
  (blake3Block ⟨.transcript, (context, unhex input)⟩).toList.take 32 == unhex hash

/-- Whether every proof of work of a transcript records the hash that BLAKE3 gives its input. -/
def TranscriptCapture.workIsBlake3 (t : TranscriptCapture) : Bool :=
  t.events.all fun
    | .work _ _ input hash _ => isWorkHash .openingWork input hash
    | .circuitWork _ input hash _ => isWorkHash .circuitWork input hash
    | _ => true

/-- Whether a Merkle check records BLAKE3's hashes. Every opened row has a salt and a hash, and
the hash is BLAKE3's of the salt and the row. Every inner node that the check records has
BLAKE3's hash of its two children. Which nodes a check has to hash is for the replay to say
(`OpeningCapture.replays`): this compares the ones that are recorded. -/
def OpeningCapture.hashesAreBlake3 (o : OpeningCapture) : Bool :=
  let leafHashes := chunks 32 (unhex o.leafHashes)
  (unhex o.rows).length == 16 * o.width * o.positions.length
    && (unhex o.salts).length == 32 * o.positions.length
    && (unhex o.leafHashes).length == 32 * o.positions.length
    && o.leafInputs.length == o.positions.length
    && (o.leafInputs.zip leafHashes).all (fun (input, hash) =>
      (blake3Digest ⟨.merkleSaltedLeaf, input⟩).toList == hash)
    && (chunks 96 (unhex o.nodeHashes)).all (fun node =>
      (blake3Digest ⟨.merkleNode, node.take 64⟩).toList == node.drop 64)

/-- The first `length` bytes that BLAKE3's key derivation gives `input` under a context string. -/
def derived (context : String) (input : List UInt8) (length : ℕ) : List UInt8 :=
  ((Blake3Mode.derive context).mode.root input).output length

/-- Whether the start of the mixer's stream is what BLAKE3 derives from its seed (`Layout::visit`
in `halo2_proofs/src/plonk/hinoki/pcs/beep/compact_mask.rs`). The oracles do not model this
stream, so its context string is given here. `writeups/PIOP.md` describes the mixer and does not
say how its stream is derived, so this follows the Rust alone. -/
def ExpansionCapture.isMixer (m : ExpansionCapture) : Bool :=
  derived "Halo2 BEEP compact mixer v1" (unhex m.seed) (unhex m.start).length == unhex m.start

/-- Whether the point of the table fingerprints is the one that the exporter's rule gives
(`fixture_point` in `halo2_proofs/src/plonk/hinoki/fingerprint/mod.rs`): the start of the stream
that BLAKE3 derives from a fixed context string and no input. So the point is fixed before any
run, and a shorter point is the start of a longer one. -/
def pointIsDerived (c : Capture) : Bool :=
  derived "Halo2 Hinoki fixture table fingerprint v1" [] (unhex c.tablePoint).length
    == unhex c.tablePoint

/-- What the key digest hashes, from the key that a capture records (`key_input` in
`halo2_proofs/src/plonk/hinoki/proof/mod.rs`): the length of the domain in 8 bytes, the domain,
the circuit digest, the logarithms of the numbers of rows and of bits of the grid in one byte
each, and the frame of the opening parameters. -/
def KeyCapture.digestInput (key : KeyCapture) : List UInt8 :=
  encodeU64 (unhex key.domain).length ++ unhex key.domain ++ unhex key.circuitDigest
    ++ [UInt8.ofNat key.logRows, UInt8.ofNat key.logBits] ++ unhex key.beepFrame

/-- **The key digest is BLAKE3's hash of the key.** The digest that a capture records is the hash
of the key that it records (`key_digest` in the same file, under `KEY_DIGEST_CONTEXT`), with each
logarithm in its byte. The oracles do not model this hash, so its context string is given here.
The strings of a key are short, so the kernel can evaluate this, and each fixture proves it by
`decide`. The circuit digest is the hash of the compiled circuit, which a capture does not hold,
so it is not checked. -/
def KeyCapture.digestIsBlake3 (key : KeyCapture) : Bool :=
  key.logRows < 256 && key.logBits < 256
    && derived "zcash/halo2-hinoki/key/v1" key.digestInput 32 == unhex key.keyDigest

/-- **The hashes that a capture records are BLAKE3's.** The capture is well formed. Every proof of
work, every opened row and every recorded inner node of a Merkle check records the hash that
BLAKE3 gives its recorded input, in the mode and under the context string that `blake3Input`
gives that kind of hash, and every opened row has a hash. The start of the mixer's stream and the
point of the table fingerprints are what BLAKE3 derives. `replaysBlake3` covers the hashes that
the transcripts read back, the nodes that a Merkle check has to hash, and the binding weights.
`KeyCapture.digestIsBlake3` covers the key digest. -/
def hashesAreBlake3 (c : Capture) : Bool :=
  c.WellFormed
    && c.transcripts.all (·.workIsBlake3)
    && c.openings.all (·.hashesAreBlake3)
    && c.mixer.all (·.isMixer)
    && c.pointIsDerived

/-! ## Other context strings

`blake3Tables` with one context string changed, for the fixtures' tests that a replay depends on
the strings. -/

/-- `blake3Tables`, with the transcript oracle hashing in `context` under the string `string`. -/
def tablesWithContext (context : Context) (string : String) : blake3.Tables := fun i =>
  match i with
  | .transcript => fun (asked, bytes) =>
    if asked = context then ((Blake3Mode.derive string).mode.root bytes).outputBlock 0
    else blake3Block ⟨.transcript, (asked, bytes)⟩
  | .merkleLeaf => blake3Tables .merkleLeaf
  | .merkleSaltedLeaf => blake3Tables .merkleSaltedLeaf
  | .merkleNode => blake3Tables .merkleNode
  | .bindingWeights => blake3Tables .bindingWeights

/-- `blake3Tables`, with the inner nodes of the Merkle trees hashed under the string `string`. -/
def tablesWithNodeString (string : String) : blake3.Tables := fun i =>
  match i with
  | .transcript => blake3Tables .transcript
  | .merkleLeaf => blake3Tables .merkleLeaf
  | .merkleSaltedLeaf => blake3Tables .merkleSaltedLeaf
  | .merkleNode => fun input => ((Blake3Mode.derive string).mode.root input).digest
  | .bindingWeights => blake3Tables .bindingWeights

end Capture

end PQZcash.Hinoki

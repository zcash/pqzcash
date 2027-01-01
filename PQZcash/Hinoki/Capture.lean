module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# Captures of the Rust verifier

A `Capture` is one run of Hinoki's Rust verifier, as halo2's `unstable-hinoki-fingerprint` tooling
records it: every byte that each transcript hashed, the proof-of-work and Merkle checks, the
streams that BLAKE3 expanded, and the claims that each stage handed to the next.

The fixtures under `PQZcash/Hinoki/Fixtures/` are generated terms of this type, so this file is
the interface between the Rust exporter and the formalization. It holds the types only, and
`PQZcash/Hinoki/Capture/Replay.lean` checks the model against a capture.

Bytes are strings of lowercase hexadecimal digits. Field elements are in the encodings of the
proof: 32 little-endian bytes for the Pallas base field, and 16 for the 128-bit field and for the
extension of the fp64 field.

The run follows the protocol that `writeups/PIOP.md` of halo2 specifies. The declarations here
cite its sections by their titles.
-/

namespace PQZcash.Hinoki

namespace Capture

/-! ## What a capture holds -/

/-- A stage of the verifier. Each runs only if the ones before it passed, and each but the last
ends with the claim that it hands to the next. The sections named are those of
`writeups/PIOP.md`. -/
inductive Stage
  /-- The check of the public inputs against the key ("Witness commitment": the verifier rejects
  an instance that the key does not accept). -/
  | publicInputs
  /-- The header of the circuit transcript, and its proof of work ("Witness commitment"). -/
  | circuitWork
  /-- The masked Pallas reduction, which ends with `Claims.pallas` ("Pallas gates, lookups, and
  the bit sumcheck"). -/
  | pallasReduction
  /-- The fp64 bit sumcheck, which ends with `Claims.bits` (the same section). -/
  | bitSumcheck
  /-- The BitZ reduction to the 128-bit field, which ends with `Claims.arithmetic` ("BitZ integer
  folds, fingerprints, and GKR"). -/
  | fp64Reduction
  /-- The binary circuit, the batching and the ring switch, which end with `Claims.packed`
  ("Binary hash checks" and "Masked ring switch and trace packing"). -/
  | ringSwitch
  /-- BEEP's opening of the packed claim ("BEEP opening"). -/
  | opening
  deriving DecidableEq, Repr

/-- One call on a transcript. An event carries lengths, and the bytes are the next ones in the
transcript's stream. `writeups/PIOP.md` gives the framing of a message and of a sample under
"Witness commitment", the proof of work of the circuit transcript under "Pallas gates, lookups,
and the bit sumcheck", and the proof of work of the other transcripts under "BitZ integer folds,
fingerprints, and GKR". -/
inductive Event
  /-- A message of `len` bytes was absorbed. -/
  | absorb (len : ℕ)
  /-- `count` messages of `len` bytes each were absorbed, one after another. -/
  | absorbs (len count : ℕ)
  /-- `len` bytes were sampled. -/
  | sample (len : ℕ)
  /-- A proof of work of the reduction, the ring switch or the opening was checked. `input` is
  what the work hash took, `hash` is what it gave, and an accepted check then absorbed the nonce. -/
  | work (bits nonce : ℕ) (input hash : String) (accepted : Bool)
  /-- A proof of work of the circuit proof was checked. It sampled 32 bytes first. `input` is
  what the work hash took, `hash` is what it gave, and an accepted check then absorbed the nonce. -/
  | circuitWork (nonce : ℕ) (input hash : String) (accepted : Bool)
  deriving DecidableEq

/-- One transcript of the run. -/
structure TranscriptCapture where
  /-- The domain string, which is the context of BLAKE3's key derivation. -/
  domain : String
  /-- Every byte that the transcript fed to its hasher, in order, in hexadecimal. -/
  stream : String
  /-- The calls that produced those bytes, in order. -/
  events : List Event

/-- One Merkle check of opened rows against a root. Its strings are hexadecimal. -/
structure OpeningCapture where
  /-- The root, 32 bytes. -/
  root : String
  /-- The number of leaves of the tree. -/
  leaves : ℕ
  /-- The number of field elements in a row. -/
  width : ℕ
  /-- The positions of the opened rows, in increasing order. -/
  positions : List ℕ
  /-- The opened rows one after another, 16 bytes for each element. -/
  rows : String
  /-- The salts of the opened rows, 32 bytes each. -/
  salts : String
  /-- The hashes of the opened rows with their salts, 32 bytes each. -/
  leafHashes : String
  /-- The digests that the proof adds, 32 bytes each, in the order in which the check uses them. -/
  siblings : String
  /-- The hashes of inner nodes that the check computed, 96 bytes each: the left child, the right
  child, and their parent. -/
  nodeHashes : String
  /-- Whether the Rust check accepted. -/
  accepted : Bool

/-- A stream that BLAKE3 expanded from a seed. The stream is a function of the seed, so a capture
holds only its start. -/
structure ExpansionCapture where
  /-- The 32-byte seed, in hexadecimal. -/
  seed : String
  /-- The number of bytes that the verifier read, from the start of the stream. -/
  length : ℕ
  /-- The first of those bytes, at most 256, in hexadecimal. -/
  start : String

/-- What verification takes from the key. -/
structure KeyCapture where
  /-- The transcript domain of the circuit, in hexadecimal. -/
  domain : String
  /-- The digest of the compiled relation, 32 bytes in hexadecimal. -/
  circuitDigest : String
  /-- The digest of the complete key, 32 bytes in hexadecimal. -/
  keyDigest : String
  /-- The base-two logarithm of the number of rows of the witness grid. -/
  logRows : ℕ
  /-- The base-two logarithm of the number of bits of the witness grid. -/
  logBits : ℕ
  /-- The frame of the opening parameters, 6 bytes in hexadecimal: the opening frame of
  `writeups/PIOP.md`, "Witness commitment" (`frame` in
  `halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`). -/
  beepFrame : String
  /-- The number of words of the committed message. -/
  packedWords : ℕ
  /-- The number of those words that hold the witness and its masks. -/
  dataWords : ℕ
  /-- Whether the proofs of work of the reductions carry their nonces in two bytes. The two
  reductions then absorb a tag for it in their headers. It is a property of the compiled
  relation: whether it has factored lookup checks (`writeups/PIOP.md`, "BitZ integer folds,
  fingerprints, and GKR"). -/
  compactWork : Bool
  deriving DecidableEq

/-- The claim of the Pallas reduction: the affine form `announced + Σ weights[i] * pad[i]` in the
committed Pallas pads. The prover sends its messages masked by the pads, which the verifier does
not have, so the reduction leaves this form and not a value, and the BitZ reduction checks it
against the commitment. Field elements are 32 bytes each, in hexadecimal. -/
structure PallasClaim where
  /-- The constant of the form. -/
  announced : String
  /-- The coefficient of each pad word, one after another. -/
  weights : String

/-- The terminal claim of the fp64 bit sumcheck. Field elements are 16 bytes each, in
hexadecimal. -/
structure BitsClaim where
  /-- The point at which the packed witness is claimed, one coordinate for each round. -/
  point : String
  /-- The weight of the claimed evaluation. -/
  weight : String
  /-- The claimed value. -/
  value : String
  /-- The weights of the rounds' masks. -/
  roundWeights : String
  /-- The weights of the bridge columns. -/
  bridgeWeights : String

/-- A table of 128-bit field elements, by its fingerprint. A table of a sum claim has an entry
for each row or each column of the witness grid, and a row table is too large to hold in full. -/
structure Table where
  /-- The number of entries, a power of two. -/
  length : ℕ
  /-- The multilinear extension of the entries at the first `log₂ length` coordinates of
  `Capture.tablePoint`, 16 bytes in hexadecimal: the sum over `i` of entry `i` times the product,
  over the coordinates `j`, of `point[j]` if bit `j` of `i` is set and `1 + point[j]` if not. -/
  evaluation : String
  /-- Some entries with their indices, 16 bytes each in hexadecimal: the first four, the middle
  one and the last one. -/
  samples : List (ℕ × String)
  /-- All the entries one after another, in hexadecimal, if there are at most 256 of them. -/
  entries : Option String
  deriving DecidableEq

/-- One term of a sum claim: a table of row weights times a table of column weights. -/
structure Term where
  /-- One weight for each row of the witness grid. -/
  rows : Table
  /-- One weight for each column of the witness grid. -/
  columns : Table
  deriving DecidableEq

/-- A claim that a sum over the packed witness bits is `target`. Every bit of the witness grid has
a weight, and the sum is over the bits. The verifier holds the weights in two forms. A term is a
pair of tables, and gives the bit in row `r` and column `c` the weight `rows[r] * columns[c]`. The
weights of the binary circuit are not tables: the verifier evaluates them only where the
opening's sumcheck ends. So a claim can have no term, and `evaluation` records all of its
weights. Field elements are 16 bytes each, in hexadecimal. -/
structure SumClaim where
  /-- The claimed sum. -/
  target : String
  /-- The multilinear extension of the weights of all the bits at `Capture.tablePoint`, which has
  a coordinate for each bit of an address in the witness grid: the first `logRows` of them for the
  row and the rest for the column. It counts the terms and the weights that are not tables. -/
  evaluation : String
  /-- The terms of the sum that the verifier holds as tables. -/
  terms : List Term
  /-- The weights of the committed masks. -/
  maskWeights : String
  deriving DecidableEq

/-- The packed claim that BEEP opens: the inner product of `weights` with the committed message is
`target`. -/
structure PackedClaim where
  /-- The root of the commitment, 32 bytes in hexadecimal. -/
  root : String
  /-- The context that ties the BEEP transcript to the ring switch, 32 bytes in hexadecimal. -/
  context : String
  /-- The number of weights, one for each word of the witness and its masks. The weights
  themselves are the last ones that the BEEP transcript absorbs after its header. -/
  weights : ℕ
  /-- The claimed inner product, 16 bytes in hexadecimal. -/
  target : String

/-- What BEEP derived at one level, when it reached that level's queries. -/
structure LevelClaim where
  /-- The root that this level's rows are opened against, 32 bytes in hexadecimal. -/
  root : String
  /-- The challenges of this level's folds, 16 bytes each. -/
  foldPoint : String
  /-- The running claim after the folds, 16 bytes in hexadecimal. -/
  claim : String
  /-- The positions of the queried rows, in increasing order. -/
  positions : List ℕ

/-- The claims that the stages of the verifier hand on. A stage that the run did not reach left
`none`. -/
structure Claims where
  /-- The claim of the Pallas reduction, in the committed Pallas pads. -/
  pallas : Option PallasClaim
  /-- The terminal claim of the fp64 bit sumcheck. -/
  bits : Option BitsClaim
  /-- The claim on the packed witness that the BitZ reduction leaves. -/
  arithmetic : Option SumClaim
  /-- The claim of the binary circuit, for a circuit that has binary gates. -/
  binary : Option SumClaim
  /-- The claim that goes into the ring switch: the arithmetic claim, with the binary one added
  to it if there is one, scaled by a challenge. -/
  batched : Option SumClaim
  /-- The packed claim that the ring switch leaves for BEEP to open. -/
  packed : Option PackedClaim
  /-- What BEEP derived at each level that it reached. -/
  levels : List LevelClaim

end Capture

/-- One run of the Rust verifier. -/
structure Capture where
  /-- A name for the circuit, chosen by whoever made the capture. -/
  circuitId : String
  /-- Whether the Rust verifier accepted. -/
  accepted : Bool
  /-- The stages that the run entered, in order. A rejected run ends in the stage that rejected
  it. -/
  stages : List Capture.Stage
  /-- What verification took from the key. -/
  key : Capture.KeyCapture
  /-- The public inputs, one string for each column, 32 bytes for each value, in hexadecimal. -/
  publicInputs : List String
  /-- The proof as the verifier read it, in hexadecimal. -/
  proof : String
  /-- The transcripts, in the order in which the verifier created them. -/
  transcripts : List Capture.TranscriptCapture
  /-- The Merkle checks, in order. -/
  openings : List Capture.OpeningCapture
  /-- The keyed stream of the binding weights, for a circuit with separated cell bindings. -/
  bindingWeights : Option Capture.ExpansionCapture
  /-- The stream of the mask mixer. -/
  mixer : Option Capture.ExpansionCapture
  /-- The point at which the tables and the weights of the sum claims are evaluated: field
  elements, 16 bytes each, in hexadecimal. A run that got to a sum claim has a coordinate for each
  bit of an address in the witness grid, of which a table takes the first ones. -/
  tablePoint : String
  /-- The claims that the stages handed on. -/
  claims : Capture.Claims


import Batteries.Data.List.Basic
import Mathlib.Data.Nat.Digits.Defs
import PQZcash.Hinoki.Capture
import PQZcash.Hinoki.Merkle
import PQZcash.Hinoki.Transcript
import PQZcash.Polynomial.MultilinearFold

/-!
# Replaying a capture through the model

`Capture.replays` runs the model of `PQZcash/Hinoki/` over one run of the Rust verifier and
compares.

* Each transcript is replayed call by call through `Transcript.absorb`, `Transcript.sample`,
  `Transcript.checkWork` and `Transcript.checkCircuitWork`. Whenever the model asks for a sample
  or a digest, it must ask for exactly the bytes that the Rust had hashed by then. At every proof
  of work it must hash the input that the Rust hashed and decide as the Rust did. It must end
  with steps whose `Transcript.encode` is the captured stream, byte for byte.
* Each Merkle check is run through `Merkle.Opening.verify`. The model must hash the leaves and
  the nodes that the Rust hashed, in the same order, and decide as the Rust did.
* The first binding weights are read through `bindingWeightBytes`.

`Capture.bindsStatement` then compares the start of each transcript with what the key, the public
inputs and the proof give: the circuit transcript starts with the circuit's digest and the public
inputs, and each transcript of the opening starts with the context that the transcript before it
sampled last. The seeds of the two expanded streams are the proof's and the ring switch's.

`Capture.stagesAgree` checks that the transcripts, the claims and the failed checks of a run are
those of the stages that it entered, and `Capture.tablesAgree` that each table of a sum claim
agrees with its fingerprint: a table held in full must evaluate to it. The tables are what a
Lean verifier will derive and compare. Not every weight of a sum claim is in a table, so each
claim also carries the evaluation of all its weights, and `Capture.batchAgrees` checks that the
batched claim is the arithmetic one plus the binary one, scaled by the challenge that the ring
switch sampled.

A run can also stop at a value that the verifier refuses as it reads it. `Capture.traceOf?`,
`Capture.firstPallasElement?` and `Capture.firstColumn?` read such values from a capture. They and
`Capture.reductionStream?` decode the proof as far as the checks need, and no further.

## The specification

The protocol is specified in `writeups/PIOP.md` of halo2, and the definitions here follow it. They
cite its sections by their titles, next to the Rust identifiers that implement them:

* "Witness commitment", for the layout of a proof, the framing of a transcript's messages and
  samples, the header of the circuit transcript, and the transcript of the witness binding;
* "Pallas gates, lookups, and the bit sumcheck", for the encoding of a Pallas element, the proof of
  work of the circuit transcript, and the columns and rounds of the bit sumcheck;
* "Binary hash checks", for the seed of the binding weights and the challenge that batches the
  binary claim with the arithmetic one;
* "BitZ integer folds, fingerprints, and GKR", for the header of the two reductions and their
  proof of work;
* "Masked ring switch and trace packing", for what the ring switch absorbs and the values that it
  refuses;
* "BEEP opening", for the header of the BEEP transcript and the hashes of its Merkle checks.

The specification does not give what the two digests of the key hash, so
`PQZcash/Hinoki/Capture/Key.lean` cites the Rust alone.

## The oracle

The model asks BLAKE3 through the oracles of `PQZcash/Hinoki/Blake3.lean`, and
`Capture.replaysWith` replays a capture against any functions for them. `Capture.replays` takes
the functions from the capture itself: `Capture.Answers.tables` gives a query the bytes that the
Rust read back for it, and nothing in this file computes BLAKE3. So `Capture.replays` shows that
the model hashes what the Rust hashed and does with the answers what the Rust did. It does not
show that the answers are BLAKE3's, and a capture with other absorbed bytes and the same lengths
would replay as well. `PQZcash/Hinoki/Capture/Blake3.lean` replays a capture against BLAKE3
itself, which does show it.

An answer that the capture does not have is all zeros, which a proof of work accepts and a Merkle
check rejects. So no check here relies on the answer to a query that the Rust did not make: each
compares the model's queries with the capture's before it compares decisions.
-/

namespace PQZcash.Hinoki

open CompPoly.DelimitedCodec
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields

namespace Capture

/-! ## Bytes -/

/-- The value of a lowercase hexadecimal digit, given as its character code. -/
def hexDigit (c : UInt8) : Option UInt8 :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

/-- The bytes that lowercase hexadecimal digits spell, two digits to a byte, after the bytes of
`done` in reverse. The digits are given as their character codes. It is `none` if a code is not
of such a digit, or if one digit is left over. -/
def unhexFrom : List UInt8 → List UInt8 → Option (List UInt8)
  | [], done => some done.reverse
  | [_], _ => none
  | high :: low :: rest, done =>
    match hexDigit high, hexDigit low with
    | some h, some l => unhexFrom rest ((h * 16 + l) :: done)
    | _, _ => none

/-- The bytes that a string of lowercase hexadecimal digits spells, or `none` if it is not one.
It is by structural recursion on the bytes of the string, so that the kernel can evaluate it as
well as compiled code. -/
def unhex? (s : String) : Option (List UInt8) := unhexFrom s.toUTF8.data.toList []

/-- The bytes that a string of hexadecimal digits spells, and no bytes if it is not one.
`Capture.WellFormed` checks that every string of a fixture is one. -/
def unhex (s : String) : List UInt8 := (unhex? s).getD []

/-- Whether a string is hexadecimal. -/
def isHex (s : String) : Bool := (unhex? s).isSome

/-- Whether a string is `n` bytes in hexadecimal. -/
def isBytes (n : ℕ) (s : String) : Bool := (unhex? s).any (·.length == n)

/-- Whether a string is hexadecimal and spells whole pieces of `size` bytes each. -/
def isPieces (size : ℕ) (s : String) : Bool := (unhex? s).any (·.length % size == 0)

/-- Cut a list of bytes into pieces of `size` bytes: `List.toChunks` without a shorter last
piece, and with no piece at all for `size = 0`. So bytes that do not fill a piece spell no value,
where `List.toChunks` would keep them as a short one. -/
def chunks (size : ℕ) (bytes : List UInt8) : List (List UInt8) :=
  if size = 0 then [] else (bytes.toChunks size).filter (·.length == size)

/-- A list of bytes as a vector of `n` bytes, filled with zeros or cut short as needed. -/
def toVector (n : ℕ) (bytes : List UInt8) : Vector UInt8 n := Vector.ofFn fun i => bytes.getD i 0

/-- The integer that bytes spell, least significant first: their value as digits in base 256. -/
def leNat (bytes : List UInt8) : ℕ := Nat.ofDigits 256 (bytes.map (·.toNat))

/-- Split off the next `n` bytes, or `none` if fewer are left. -/
def split? (n : ℕ) (bytes : List UInt8) : Option (List UInt8 × List UInt8) :=
  let (first, rest) := bytes.splitAt n
  if first.length = n then some (first, rest) else none

/-! ## The oracle that a capture gives -/

/-- The context whose string is `domain`, if there is one. -/
def context? (domain : String) : Option Context :=
  [Context.circuitProof, .fp64Reduction, .ringSwitch, .opening, .witnessBinding, .circuitWork,
    .openingWork].find? (·.string = domain)

/-- An input that BLAKE3 hashed, with the hash that it gave. -/
structure Hashed where
  /-- The bytes that were hashed. -/
  input : List UInt8
  /-- The hash of them. -/
  hash : List UInt8

/-- The digest that a proof of work took from its transcript, with where it took it. -/
structure WorkDigest where
  /-- The number of bytes that the transcript had hashed by then. -/
  offset : ℕ
  /-- The digest: the first 32 bytes of what the proof of work hashed. -/
  digest : List UInt8

/-- The digests that a transcript's proofs of work hashed, each with the number of bytes that the
transcript had hashed by then. A message or a sample takes 9 bytes of the stream for its frame,
and an accepted proof of work 17 for its nonce (`writeups/PIOP.md`, "Witness commitment" and "BitZ
integer folds, fingerprints, and GKR"). -/
def TranscriptCapture.digests (t : TranscriptCapture) : List WorkDigest := Id.run do
  let mut offset := 0
  let mut found : Array WorkDigest := #[]
  for event in t.events do
    match event with
    | .absorb len => offset := offset + len + 9
    | .absorbs len count => offset := offset + count * (len + 9)
    | .sample len => offset := offset + len + 9
    | .work _ _ input _ accepted =>
      found := found.push ({ offset := offset, digest := (unhex input).take 32 } : WorkDigest)
      if accepted then offset := offset + 17
    | .circuitWork _ _ _ accepted => offset := offset + 41 + if accepted then 17 else 0
  return found.toList

/-- The inputs and hashes of a transcript's proofs of work. -/
def TranscriptCapture.workHashes (t : TranscriptCapture) : List Hashed :=
  t.events.filterMap fun
    | .work _ _ input hash _ => some ({ input := unhex input, hash := unhex hash } : Hashed)
    | .circuitWork _ input hash _ => some ({ input := unhex input, hash := unhex hash } : Hashed)
    | _ => none

/-- What a capture's oracle reads of one transcript. -/
structure TranscriptAnswers where
  /-- The transcript's context. -/
  context : Context
  /-- The bytes that the transcript hashed. -/
  stream : List UInt8
  /-- The digests that its proofs of work took. -/
  digests : List WorkDigest

/-- The start of a stream that BLAKE3 expanded from a seed. -/
structure Expanded where
  /-- The seed. -/
  seed : List UInt8
  /-- The first bytes of the stream. -/
  stream : List UInt8

/-- What a capture's oracle reads its answers from. -/
structure Answers where
  /-- What each transcript hashed. -/
  transcripts : List TranscriptAnswers
  /-- The inputs and hashes of the proofs of work. -/
  work : List Hashed
  /-- The inputs and hashes of the salted leaves. -/
  leaves : List Hashed
  /-- The inputs and hashes of the inner nodes. -/
  nodes : List Hashed
  /-- The seed of the binding weights and the start of their stream. -/
  weights : Option Expanded

/-- The rows of an opening with their salts: what each leaf hash took. -/
def OpeningCapture.leafInputs (o : OpeningCapture) : List (List UInt8) :=
  List.zipWith (· ++ ·) (chunks 32 (unhex o.salts)) (chunks (16 * o.width) (unhex o.rows))

/-- Collect a capture's answers. -/
def answers (c : Capture) : Answers where
  transcripts := c.transcripts.filterMap fun t =>
    (context? t.domain).map fun context =>
      ({ context := context, stream := unhex t.stream, digests := t.digests } : TranscriptAnswers)
  work := c.transcripts.flatMap (·.workHashes)
  leaves := c.openings.flatMap fun o =>
    List.zipWith Hashed.mk o.leafInputs (chunks 32 (unhex o.leafHashes))
  nodes := c.openings.flatMap fun o =>
    (chunks 96 (unhex o.nodeHashes)).map fun node =>
      ({ input := node.take 64, hash := node.drop 64 } : Hashed)
  weights := c.bindingWeights.map fun w =>
    ({ seed := unhex w.seed, stream := unhex w.start } : Expanded)

/-- The hash that `input` has in a list of inputs and hashes, or no bytes. -/
def lookup (table : List Hashed) (input : List UInt8) : List UInt8 :=
  ((table.find? (·.input == input)).map (·.hash)).getD []

/-- The bytes of a query to the transcript oracle in `context`, and `none` for any other query. -/
def hashed? (context : Context) : blake3.Query → Option (List UInt8)
  | ⟨.transcript, asked, bytes⟩ => if asked = context then some bytes else none
  | _ => none

/-- The answer of the transcript oracle. A proof of work is looked up by the bytes that its hash
took. A transcript's own queries are answered from its stream: the bytes that a sample reads are
the next ones that the transcript hashed, and a digest is the one recorded where the stream is as
long as the query. Such an answer goes by the length of the query alone, so `Cursor.step` compares
the bytes of each of these queries with the stream before it uses the answer. -/
def Answers.transcript (a : Answers) (context : Context) (bytes : List UInt8) : List UInt8 :=
  match context with
  | .openingWork | .circuitWork => lookup a.work bytes
  | context =>
    match a.transcripts.find? (·.context = context) with
    | none => []
    | some entry =>
      let offset := bytes.length
      match entry.digests.find? (·.offset = offset) with
      | some found => found.digest
      | none => (entry.stream.drop offset).take 64

/-- The functions that answer the model's queries from a capture. -/
def Answers.tables (a : Answers) : blake3.Tables := fun i =>
  match i with
  | .transcript => fun (context, bytes) => toVector 64 (a.transcript context bytes)
  | .merkleLeaf => fun _ => toVector 32 []
  | .merkleSaltedLeaf => fun input => toVector 32 (lookup a.leaves input)
  | .merkleNode => fun input => toVector 32 (lookup a.nodes input)
  | .bindingWeights => fun (seed, block) =>
    match a.weights with
    | some expanded =>
      toVector 64
        (if seed.toList == expanded.seed then (expanded.stream.drop (64 * block)).take 64 else [])
    | none => toVector 64 []

/-! ## Replaying a transcript -/

/-- A transcript in the middle of a replay: the model's state, the captured stream, and how much
of the stream the events so far account for. -/
structure Cursor where
  /-- The model's transcript. -/
  transcript : Transcript
  /-- The whole captured stream. -/
  stream : List UInt8
  /-- The number of bytes of the stream that the events so far account for: what the Rust had
  hashed by now. -/
  hashed : ℕ
  /-- The rest of the stream: `stream` without its first `hashed` bytes. -/
  rest : List UInt8

/-- Account for the next `n` bytes of the stream, with the model's transcript now `transcript`.
`none` if the stream has fewer left. -/
def Cursor.advance (c : Cursor) (n : ℕ) (transcript : Transcript) : Option Cursor :=
  (split? n c.rest).map fun (_, rest) => { c with transcript, hashed := c.hashed + n, rest }

/-- Whether `query` asks the transcript oracle, in the cursor's context, for exactly the first
`length` bytes of the stream: what the Rust had hashed at that point. -/
def Cursor.hashesPrefix (c : Cursor) (query : blake3.Query) (length : ℕ) : Bool :=
  match hashed? c.transcript.context query with
  | some bytes => bytes.length == length && bytes.isPrefixOf c.stream
  | none => false

/-- Whether `query` asks the transcript oracle in `context` for the bytes that `input` spells. -/
def hashesInput (query : blake3.Query) (context : Context) (input : String) : Bool :=
  hashed? context query == unhex? input

/-- Replay one absorbed message: its bytes are in the stream after the 9 bytes of its tag and
length. -/
def Cursor.absorb (c : Cursor) (len : ℕ) : Option Cursor := do
  let (frame, _) ← split? (len + 9) c.rest
  c.advance (len + 9) (c.transcript.absorb (frame.drop 9))

/-- Replay `count` absorbed messages of `len` bytes each. They are absorbed with
`Transcript.absorbAll`, which is `Transcript.absorb` for each in turn
(`Transcript.absorbAll_eq_foldl`) and does not copy the history for each. -/
def Cursor.absorbs (c : Cursor) (len count : ℕ) : Option Cursor := do
  let (frames, _) ← split? (count * (len + 9)) c.rest
  c.advance (count * (len + 9))
    (c.transcript.absorbAll ((chunks (len + 9) frames).map (·.drop 9)))

/-- A transcript after one replayed event. -/
structure Stepped where
  /-- The cursor after the event. -/
  cursor : Cursor
  /-- Whether the transcript goes on. A proof of work that the Rust rejected ends it. -/
  goesOn : Bool

/-- The transcript goes on from this cursor. -/
def Cursor.continues (c : Cursor) : Stepped := { cursor := c, goesOn := true }

/-- The transcript ends at this cursor, with a proof of work that the Rust rejected. -/
def Cursor.ends (c : Cursor) : Stepped := { cursor := c, goesOn := false }

/-- Replay one event through the model. The result is `none` if the model cannot follow the
capture: the stream runs out, a sample is longer than a block, the model asks for a hash of
other bytes than the Rust hashed, or a proof of work is decided differently. A rejected proof of
work ends the transcript.

Every query of the model is compared with the capture here. A sample must ask for the stream up
to its own frame, a proof of work for the digest of the stream so far, and a work hash for the
input that the capture records.

The numbers of bytes are those of the specification's framing (`writeups/PIOP.md`, "Witness
commitment", "Pallas gates, lookups, and the bit sumcheck" and "BitZ integer folds, fingerprints,
and GKR"). A message or a sample has a frame of 9 bytes, a byte and a length of 8. An accepted
proof of work absorbs its nonce of 8 bytes, 17 with the frame. The circuit's proof of work first
samples a seed of 32 bytes, 41 with the frame, which makes 58 with the nonce. -/
def Cursor.step (O : blake3.Tables) (c : Cursor) : Event → Option Stepped
  | .absorb len => (c.absorb len).map Cursor.continues
  | .absorbs len count => (c.absorbs len count).map Cursor.continues
  | .sample len =>
    if h : len ≤ 64 then
      let sample := c.transcript.sample len h
      match sample.queries O with
      | [asked] =>
        if c.hashesPrefix asked (c.hashed + 9) then
          let (_, sampled) := sample.runTables O
          (c.advance (len + 9) sampled).map Cursor.continues
        else none
      | _ => none
    else none
  | .work bits nonce input _ accepted =>
    let check := c.transcript.checkWork bits (UInt64.ofNat nonce)
    match check.queries O with
    | [digest, work] =>
      if nonce < 2 ^ 64 && c.hashesPrefix digest c.hashed && hashesInput work .openingWork input
      then
        match check.runTables O, accepted with
        | some transcript, true => (c.advance 17 transcript).map Cursor.continues
        | none, false => some c.ends
        | _, _ => none
      else none
    | _ => none
  | .circuitWork nonce input _ accepted =>
    let check := c.transcript.checkCircuitWork (UInt64.ofNat nonce)
    match check.queries O with
    | [seed, work] =>
      if nonce < 2 ^ 64 && c.hashesPrefix seed (c.hashed + 9)
          && hashesInput work .circuitWork input then
        match check.runTables O, accepted with
        | some transcript, true => (c.advance 58 transcript).map Cursor.continues
        | none, false =>
          -- The check sampled its seed before it rejected, and the model's state has that sample.
          let (_, sampled) := (c.transcript.sample 32).runTables O
          (c.advance 41 sampled).map Cursor.ends
        | _, _ => none
      else none
    | _ => none

/-- Replay a transcript's events through the model, from an empty transcript. The result is the
model's final state, if the model follows every event and a rejected proof of work is the last
one. -/
def TranscriptCapture.replay (O : blake3.Tables) (t : TranscriptCapture) : Option Cursor := do
  let context ← context? t.domain
  let stream := unhex t.stream
  let mut cursor : Cursor := ⟨Transcript.new context, stream, 0, stream⟩
  let mut goesOn := true
  for event in t.events do
    if !goesOn then failure
    let stepped ← cursor.step O event
    cursor := stepped.cursor
    goesOn := stepped.goesOn
  return cursor

/-- **A transcript replays.** The model follows every event, accounts for the whole stream, and
ends with a history whose encoding is the stream that the Rust hashed. -/
def TranscriptCapture.replays (O : blake3.Tables) (t : TranscriptCapture) : Bool :=
  match t.replay O with
  | some cursor =>
    cursor.rest.isEmpty && Transcript.encode cursor.transcript.history == cursor.stream
  | none => false

/-! ## Replaying a Merkle check -/

/-- The field element that 16 bytes spell, least significant first. -/
def f128 (bytes : List UInt8) : F128 := BF128Ghash.ofBitVec (BitVec.ofNat 128 (leNat bytes))

/-- The opening that a captured Merkle check read. -/
def OpeningCapture.opening (o : OpeningCapture) : Merkle.Opening where
  rows :=
    (o.positions.zip ((chunks (16 * o.width) (unhex o.rows)).zip (chunks 32 (unhex o.salts)))).map
      fun (position, row, salt) => ⟨position, (chunks 16 row).map f128, toVector 32 salt⟩
  siblings := (chunks 32 (unhex o.siblings)).map (toVector 32)

/-- A hash of a Merkle check (`writeups/PIOP.md`, "BEEP opening": a leaf hashes a salt and a row,
and a node its two children). -/
structure TreeHash where
  /-- Whether it is of an inner node, and not of a leaf. -/
  isNode : Bool
  /-- The bytes that it took. -/
  input : List UInt8
  deriving DecidableEq

/-- The hash that a query to an oracle of the Merkle tree asks for. A query to another oracle is
`none`, and so is a leaf without a salt, which the verifier never hashes. -/
def treeHash? : blake3.Query → Option TreeHash
  | ⟨.merkleSaltedLeaf, input⟩ => some ({ isNode := false, input := input } : TreeHash)
  | ⟨.merkleNode, input⟩ => some ({ isNode := true, input := input } : TreeHash)
  | _ => none

/-- The hashes that the Rust computed in a Merkle check, in its order: the leaf of each opened
row, then the nodes. -/
def OpeningCapture.hashes (o : OpeningCapture) : List TreeHash :=
  o.leafInputs.map (fun input => ({ isNode := false, input := input } : TreeHash))
    ++ (chunks 96 (unhex o.nodeHashes)).map fun node =>
      ({ isNode := true, input := node.take 64 } : TreeHash)

/-- **A Merkle check replays.** The tree has `2 ^ height` leaves for some `height`, every opened
row has a salt, and `Merkle.Opening.verify` hashes what the Rust hashed, in the same order, and
decides as the Rust did. -/
def OpeningCapture.replays (O : blake3.Tables) (o : OpeningCapture) : Bool :=
  let height := Nat.log2 o.leaves
  let check := o.opening.verify (toVector 32 (unhex o.root)) height
  2 ^ height == o.leaves
    && (unhex o.rows).length == 16 * o.width * o.positions.length
    && (unhex o.salts).length == 32 * o.positions.length
    && (unhex o.leafHashes).length == 32 * o.positions.length
    && (check.queries O).map treeHash? == o.hashes.map some
    && check.runTables O == o.accepted

/-! ## Replaying the binding weights -/

/-- **The binding weights replay.** `bindingWeightBytes` reads each weight in the start of the
stream as the Rust read it. -/
def ExpansionCapture.replaysWeights (O : blake3.Tables) (w : ExpansionCapture) : Bool :=
  let seed := toVector 32 (unhex w.seed)
  let weights := chunks 16 (unhex w.start)
  w.length % 16 == 0 && (unhex w.start).length == min w.length 256
    && (List.range weights.length).all fun k =>
      ((bindingWeightBytes seed k).runTables O).toList == weights.getD k []

/-! ## The whole capture -/

/-- The seed of an expanded stream is 32 bytes, and its start is all that the verifier read of
the stream, up to 256 bytes. -/
def ExpansionCapture.WellFormed (e : ExpansionCapture) : Bool :=
  isBytes 32 e.seed && isBytes (min e.length 256) e.start

/-- Every string of the claims is hexadecimal and spells whole values: 32 bytes for a root, a
context or an element of the Pallas base field, and 16 for an element of the 128-bit field or of
the extension of the fp64 field. The tables of the sum claims are left to `Table.agrees`. -/
def Claims.WellFormed (claims : Claims) : Bool :=
  claims.pallas.all (fun p => isBytes 32 p.announced && isPieces 32 p.weights)
    && claims.bits.all (fun b =>
      isPieces 16 b.point && isBytes 16 b.weight && isBytes 16 b.value
        && isPieces 16 b.roundWeights && isPieces 16 b.bridgeWeights)
    && [claims.arithmetic, claims.binary, claims.batched].all (·.all fun sum =>
      isBytes 16 sum.target && isBytes 16 sum.evaluation && isPieces 16 sum.maskWeights)
    && claims.packed.all (fun p => isBytes 32 p.root && isBytes 32 p.context && isBytes 16 p.target)
    && claims.levels.all (fun level =>
      isBytes 32 level.root && isPieces 16 level.foldPoint && isBytes 16 level.claim)

/-- Every string of the capture is hexadecimal, and has the length that its field says: 32 bytes
for a digest, a root, a salt or a seed, whole field elements for the public inputs, the rows and
the claims, 44 and 40 bytes for what the two proofs of work hash, and 96 for a node with its two
children. -/
def WellFormed (c : Capture) : Bool :=
  isHex c.key.domain && isBytes 32 c.key.circuitDigest && isBytes 32 c.key.keyDigest
    && isBytes 6 c.key.beepFrame && c.publicInputs.all (isPieces 32) && isHex c.proof
    && isPieces 16 c.tablePoint
    && c.transcripts.all (fun t => isHex t.stream && t.events.all fun
      | .work _ _ input hash _ => isBytes 44 input && isBytes 32 hash
      | .circuitWork _ input hash _ => isBytes 40 input && isBytes 32 hash
      | _ => true)
    && c.openings.all (fun o =>
      isBytes 32 o.root && isPieces 16 o.rows && isPieces 32 o.salts && isPieces 32 o.leafHashes
        && isPieces 32 o.siblings && isPieces 96 o.nodeHashes)
    && c.bindingWeights.all (·.WellFormed) && c.mixer.all (·.WellFormed)
    && c.claims.WellFormed

/-- **The model replays the capture against the functions `O`.** The capture is well formed,
every transcript, every Merkle check and the binding weights replay with the answers of `O`, and
every transcript has a context that the model knows. -/
def replaysWith (c : Capture) (O : blake3.Tables) : Bool :=
  c.WellFormed
    && c.transcripts.all (fun t => (context? t.domain).isSome && t.replays O)
    && c.openings.all (·.replays O)
    && (c.bindingWeights.map (·.replaysWeights O)).getD true

/-- **The model replays the capture**, against the capture's own answers. -/
def replays (c : Capture) : Bool := c.replaysWith c.answers.tables

/-- A capture that is not well formed does not replay: `replays` asks for `WellFormed` first. A
fixture's test of a malformed capture proves the first by computation and gets the second from
this. -/
theorem replays_eq_false_of_not_wellFormed (c : Capture) (h : c.WellFormed = false) :
    c.replays = false := by
  simp [replays, replaysWith, h]

/-! ## Changing a capture

The checks above compare a capture with the model. These edits make captures that the checks must
refuse, for the fixtures' own tests of the checks. -/

/-- Change the hexadecimal digit at `index`: `0` becomes `1`, and any other digit becomes `0`. -/
def flipDigit (s : String) (index : ℕ) : String :=
  String.ofList (s.toList.modify index fun c => if c = '0' then '1' else '0')

/-- Apply `f` to the first transcript of a capture. -/
def mapFirstTranscript (c : Capture) (f : TranscriptCapture → TranscriptCapture) : Capture :=
  { c with transcripts := c.transcripts.modifyHead f }

/-- Apply `f` to every proof of work of the circuit proof in a transcript. -/
def TranscriptCapture.mapCircuitWork (t : TranscriptCapture)
    (f : ℕ → String → String → Bool → Event) : TranscriptCapture :=
  { t with events := t.events.map fun
      | .circuitWork nonce input hash accepted => f nonce input hash accepted
      | event => event }

/-! ## The statement that a run is bound to -/

/-- The transcript with the context `context`, if the run got to it. -/
def transcript? (c : Capture) (context : Context) : Option TranscriptCapture :=
  c.transcripts.find? (·.domain = context.string)

/-- The root of the witness commitment: the first 32 bytes of the proof. A proof starts with the
root, the mixer seed, the two binding evaluations and the nonce of the first proof of work
(`writeups/PIOP.md`, "Witness commitment"; `to_bytes` in
`halo2_proofs/src/plonk/hinoki/proof/proof_encoding.rs`). -/
def root (c : Capture) : List UInt8 := (unhex c.proof).take 32

/-- The seed of the mask mixer: the next 32 bytes of the proof. -/
def mixerSeed (c : Capture) : List UInt8 := ((unhex c.proof).drop 32).take 32

/-- The binding values: the next 32 bytes of the proof. -/
def bindingValues (c : Capture) : List UInt8 := ((unhex c.proof).drop 64).take 32

/-- The nonce of the first proof of work: the next 8 bytes of the proof, least significant
first. -/
def nonce (c : Capture) : ℕ := leNat (((unhex c.proof).drop 96).take 8)

/-- The messages that the circuit transcript absorbs before its proof of work (`writeups/PIOP.md`,
"Witness commitment", which lists them; `transcript` and `verify_inner` in
`halo2_proofs/src/plonk/hinoki/proof/`): the key's domain, the circuit's digest, the number of
rows, each column of public inputs behind its length, the root, the parameters of the opening,
the mixer seed and the binding values, between fixed tags. -/
def circuitHeader (c : Capture) : List (List UInt8) :=
  [unhex c.key.domain, unhex c.key.circuitDigest, encodeU64 c.key.logRows]
    ++ c.publicInputs.flatMap (fun column =>
      let values := chunks 32 (unhex column)
      encodeU64 values.length :: values)
    ++ [c.root, unhex c.key.beepFrame, "masked binary reduction v1".toUTF8.toList, c.mixerSeed,
      c.bindingValues, "Halo2 BitZ masked Akita bridge v1".toUTF8.toList]

/-- Whether a call absorbs: one message, or several of one length. -/
def Event.isAbsorb : Event → Bool
  | .absorb _ | .absorbs .. => true
  | _ => false

/-- The messages that a transcript absorbs before its first call of another kind. -/
structure AbsorbedFirst where
  /-- How many messages they are. -/
  messages : ℕ
  /-- How many bytes of the stream they take, with their frames. -/
  bytes : ℕ

/-- Count the messages that a transcript absorbs before its first call of another kind, and the
bytes of the stream that they take. -/
def TranscriptCapture.absorbedFirst (t : TranscriptCapture) : AbsorbedFirst :=
  (t.events.takeWhile (·.isAbsorb)).foldl
    (fun (absorbed : AbsorbedFirst) event =>
      match event with
      | .absorb len =>
        ({ messages := absorbed.messages + 1, bytes := absorbed.bytes + (len + 9) } :
          AbsorbedFirst)
      | .absorbs len count =>
        ({ messages := absorbed.messages + count,
           bytes := absorbed.bytes + count * (len + 9) } : AbsorbedFirst)
      | _ => absorbed)
    ({ messages := 0, bytes := 0 } : AbsorbedFirst)

/-- The 32 bytes that a transcript sampled last, if its last call sampled 32 bytes. The verifier
ends a transcript this way to get the context that the next one starts with. -/
def sampledLast? (c : Capture) (context : Context) : Option (List UInt8) := do
  let t ← c.transcript? context
  match t.events.getLast? with
  | some (.sample 32) =>
    let stream := unhex t.stream
    return stream.drop (stream.length - 32)
  | _ => none

/-- Whether a transcript's stream starts with the bytes of absorbing `messages`. -/
def TranscriptCapture.startsWith (t : TranscriptCapture) (messages : List (List UInt8)) : Bool :=
  (Transcript.encode (messages.map .absorbed)).isPrefixOf (unhex t.stream)

/-- The number of bytes that absorbing `messages` hashes. -/
def absorbedLength (messages : List (List UInt8)) : ℕ := (messages.map (·.length + 9)).sum

/-- The messages that the transcript of the witness binding absorbs, and that the BEEP transcript
absorbs first (`writeups/PIOP.md`, "Witness commitment" and "BEEP opening"; `bind_policy` in
`halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`). -/
def policyHeader (c : Capture) : List (List UInt8) :=
  [c.root, unhex c.key.beepFrame, encodeU64 c.key.dataWords, c.mixerSeed]

/-- The messages that the BEEP transcript absorbs before the weights of its claim
(`writeups/PIOP.md`, "BEEP opening"; `prove_or_verify` in
`halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`). -/
def beepHeader (c : Capture) (context : List UInt8) : List (List UInt8) :=
  c.policyHeader ++ [c.bindingValues, context]

/-- The weights of the claim that BEEP opens, 16 bytes each: one for each word of the committed
message, read from the BEEP transcript, which absorbs them after its header. The last
`dataWords` of them are the weights of the packed claim. The ones before weigh the pads of the
opening's mask, and the mixer derives them from the others. -/
def openedWeights (c : Capture) : List (List UInt8) :=
  match c.transcript? .opening, c.sampledLast? .ringSwitch with
  | some t, some context =>
    ((chunks 25 ((unhex t.stream).drop (absorbedLength (c.beepHeader context)))).take
      c.key.packedWords).map (·.drop 9)
  | _, _ => []

/-- **The circuit transcript is bound to the statement.** Its stream starts with
`circuitHeader`, which the key, the public inputs and the proof give. The header is all that the
transcript absorbs before its first challenge: the call after it is the proof of work, on the
proof's nonce. -/
def bindsCircuit (c : Capture) : Bool :=
  isHex c.proof && 104 ≤ (unhex c.proof).length && c.publicInputs.all (isPieces 32)
    && [c.key.domain, c.key.circuitDigest, c.key.beepFrame].all isHex
    && match c.transcript? .circuitProof with
      | some t =>
        t.startsWith c.circuitHeader
          && t.absorbedFirst.messages == c.circuitHeader.length
          && t.absorbedFirst.bytes == absorbedLength c.circuitHeader
          && (match t.events.find? (!·.isAbsorb) with
            | some (.circuitWork nonce ..) => nonce == c.nonce
            | _ => false)
      | none => c.transcripts.isEmpty

/-- The integer that `length` bytes of the proof spell from `start`, least significant first, or
`none` if the proof is shorter than that. -/
def proofNumber? (c : Capture) (start length : ℕ) : Option ℕ :=
  (split? length ((unhex c.proof).drop start)).map fun (bytes, _) => leNat bytes

/-- The length of the Pallas reduction's part of the proof: the 4 bytes after the nonce. The part
itself follows them (`writeups/PIOP.md`, "Witness commitment", the table of a proof's parts). -/
def pallasLength? (c : Capture) : Option ℕ := c.proofNumber? 104 4

/-- The integer that the first 32 bytes of the Pallas reduction's part spell. They are the first
field element that the reduction reads, which it refuses unless the integer is below the modulus
of the Pallas base field (`writeups/PIOP.md`, "Pallas gates, lookups, and the bit sumcheck": a
Pallas message is a canonical 32-byte encoding). -/
def firstPallasElement? (c : Capture) : Option ℕ := c.proofNumber? 108 32

/-- The first column that the bit sumcheck announces: the 8 bytes after the Pallas reduction's
part, as an integer. The sumcheck refuses a column that is not below a power of two, which is at
most `2 ^ 63` (`writeups/PIOP.md`, "Pallas gates, lookups, and the bit sumcheck", on the bridge
column sums; `projection` in
`halo2_proofs/src/plonk/hinoki/proof/reductions/fp64_bit_sumcheck.rs`). -/
def firstColumn? (c : Capture) : Option ℕ :=
  c.pallasLength?.bind fun length => c.proofNumber? (108 + length) 8

/-- The BitZ reduction's part of the proof: its length in 4 bytes, and then that many bytes. It
follows the bit sumcheck's part, which is 25 columns of 8 bytes and then 40 bytes for each round,
with one round for each bit of an address in the witness grid (`writeups/PIOP.md`, "Witness
commitment", the table of a proof's parts; `to_bytes` in
`halo2_proofs/src/plonk/hinoki/proof/proof_encoding.rs`). -/
def reductionStream? (c : Capture) : Option (List UInt8) := do
  let offset := 108 + (← c.pallasLength?) + 25 * 8 + 40 * c.key.logBits
  let length ← c.proofNumber? offset 4
  (split? length ((unhex c.proof).drop (offset + 4))).map fun (stream, _) => stream

/-- The messages that each of the two reductions absorbs first (`writeups/PIOP.md`, "BitZ integer
folds, fingerprints, and GKR" and "Masked ring switch and trace packing"; `exchange` in
`halo2_proofs/src/plonk/hinoki/pcs/mod.rs`): the context, the root, the mixer seed and the binding
values, the logarithms of the grid's rows and columns as a byte each, the parameters of the
opening, and fixed tags. The first tag is there only for a key whose reductions have compact
proofs of work, which `KeyCapture.compactWork` says. -/
def reductionHeader (c : Capture) (context : List UInt8) : List (List UInt8) :=
  [context, c.root, c.mixerSeed, c.bindingValues,
    [UInt8.ofNat c.key.logRows, UInt8.ofNat (c.key.logBits - c.key.logRows)],
    unhex c.key.beepFrame]
    ++ (if c.key.compactWork then ["compact opening work v1".toUTF8.toList] else [])
    ++ ["masked binary reduction v1".toUTF8.toList, "masked GKR products v1".toUTF8.toList]

/-- The tag that the ring switch absorbs before it samples the seed of the binding weights
(`writeups/PIOP.md`, "Binary hash checks";
`halo2_proofs/src/plonk/hinoki/proof/reductions/binary_sumcheck.rs`). -/
def bindingsTag : List UInt8 := "Halo2 BitZ binary cell bindings v1".toUTF8.toList

/-- The `len` bytes that a transcript sampled right after it absorbed `messages` one after
another, the first time that it did so. -/
def TranscriptCapture.sampledAfter? (t : TranscriptCapture) (messages : List (List UInt8))
    (len : ℕ) : Option (List UInt8) := Id.run do
  let mut rest := unhex t.stream
  -- The last messages absorbed with no other call between them, newest first, and no more of
  -- them than `messages` has.
  let mut recent : List (List UInt8) := []
  for event in t.events do
    match event with
    | .absorb size =>
      recent := ((rest.drop 9).take size :: recent).take messages.length
      rest := rest.drop (size + 9)
    | .absorbs size count =>
      let kept := min count messages.length
      let last := (rest.drop ((count - kept) * (size + 9))).take (kept * (size + 9))
      recent := (((chunks (size + 9) last).map (·.drop 9)).reverse ++ recent).take messages.length
      rest := rest.drop (count * (size + 9))
    | .sample size =>
      if size == len && recent.reverse == messages then return some ((rest.drop 9).take len)
      recent := []
      rest := rest.drop (size + 9)
    | .work _ _ _ _ accepted =>
      recent := []
      rest := rest.drop (if accepted then 17 else 0)
    | .circuitWork _ _ _ accepted =>
      recent := []
      rest := rest.drop (41 + if accepted then 17 else 0)
  return none

/-- **The opening is bound to the circuit proof.** Each transcript of the opening starts with the
context that the one before it sampled last, and with the root, the mixer seed and the binding
values of the proof.

* The two reductions start with `reductionHeader` on the context of the circuit transcript. The
  next message of each is what the prover sent: the BitZ reduction absorbs the first message of
  its part of the proof, a masked sum of `⌈(64 + logRows) / 8⌉` bytes, and the ring switch
  absorbs that whole part as one message. So the header is all that either absorbs of its own.
* BEEP starts with `beepHeader` on the context of the second reduction. It then absorbs a weight
  for each word of the committed message and the target of the packed claim, and the packed claim
  names the same root and context.
* The transcript of the witness binding starts with `policyHeader`.
* The mixer of the opening's mask expands the proof's mixer seed, and the binding weights expand
  the seed that the ring switch samples after `bindingsTag`. The weights are there exactly if the
  ring switch got to that sample.

A transcript that the run did not get to is not checked, and a transcript must not be there
without the context that it starts with. `stagesAgree` says which transcripts and streams a run
must have, so that an accepted run cannot pass here by lacking them. -/
def bindsOpening (c : Capture) : Bool :=
  let reductions := [Context.fp64Reduction, .ringSwitch].filterMap c.transcript?
  (match c.sampledLast? .circuitProof with
    | some context =>
      let header := c.reductionHeader context
      c.key.logRows ≤ c.key.logBits && c.key.logBits < 256
        && (reductions.isEmpty || c.reductionStream?.any fun stream =>
          ((c.transcript? .fp64Reduction).all
              (·.startsWith (header ++ [stream.take ((64 + c.key.logRows + 7) / 8)])))
            && (c.transcript? .ringSwitch).all (·.startsWith (header ++ [stream])))
    | none => reductions.isEmpty)
    && ((c.transcript? .witnessBinding).map (·.startsWith c.policyHeader)).getD true
    && c.mixer.all (fun mixer => unhex mixer.seed == c.mixerSeed)
    && (c.bindingWeights.map fun weights => unhex weights.seed)
      == (c.transcript? .ringSwitch).bind (·.sampledAfter? [bindingsTag] 32)
    && match c.transcript? .opening, c.sampledLast? .ringSwitch, c.claims.packed with
      | some t, some context, some packed =>
        let weights := absorbedLength (c.beepHeader context) + 25 * c.key.packedWords
        t.startsWith (c.beepHeader context)
          && unhex packed.root == c.root && unhex packed.context == context
          && packed.weights == c.key.dataWords && c.key.dataWords ≤ c.key.packedWords
          && c.openedWeights.length == c.key.packedWords
          && c.openedWeights.all (·.length == 16)
          && (Transcript.encode [.absorbed (unhex packed.target)]).isPrefixOf
            ((unhex t.stream).drop weights)
      | none, _, _ => true
      | some _, _, _ => false

/-- **The claims of the levels are the ones that the Merkle checks opened.** Each Merkle check is
against the root and at the positions of its level's claim, and the first level's root is the
proof's. -/
def bindsLevels (c : Capture) : Bool :=
  c.openings.length ≤ c.claims.levels.length
    && (c.claims.levels.zip c.openings).all (fun (level, opening) =>
      level.root == opening.root && level.positions == opening.positions)
    && ((c.claims.levels.head?.map fun level => unhex level.root == c.root).getD true)

/-- **The run is bound to its statement.** See `bindsCircuit`, `bindsOpening` and
`bindsLevels`. -/
def bindsStatement (c : Capture) : Bool := c.bindsCircuit && c.bindsOpening && c.bindsLevels

/-! ## The stages of a run -/

/-- Every stage, in the order in which the verifier runs them. -/
def Stage.all : List Stage :=
  [.publicInputs, .circuitWork, .pallasReduction, .bitSumcheck, .fp64Reduction, .ringSwitch,
    .opening]

/-- Whether the run entered `stage`. -/
def entered (c : Capture) (stage : Stage) : Bool := c.stages.contains stage

/-- The stage that rejected the run, or `none` if the verifier accepted. -/
def rejectedIn (c : Capture) : Option Stage := if c.accepted then none else c.stages.getLast?

/-- The stage that starts a transcript. -/
def stageOf : Context → Stage
  | .circuitProof | .circuitWork => .circuitWork
  | .fp64Reduction => .fp64Reduction
  | .ringSwitch => .ringSwitch
  | .opening | .witnessBinding | .openingWork => .opening

/-- Whether a transcript ends with a proof of work that the Rust rejected. -/
def TranscriptCapture.rejectsWork (t : TranscriptCapture) : Bool :=
  match t.events.getLast? with
  | some (.work _ _ _ _ accepted) | some (.circuitWork _ _ _ accepted) => !accepted
  | _ => false

/-- The number of proofs of work that a transcript checked. -/
def TranscriptCapture.works (t : TranscriptCapture) : ℕ :=
  t.events.countP fun
    | .work .. | .circuitWork .. => true
    | _ => false

/-- Whether a run whose transcript `t` ends with a rejected proof of work stops in `stage`. The
circuit transcript's first proof of work is the circuit's own, and the Pallas reduction and the
bit sumcheck check the later ones in the same transcript. Every other transcript is one stage's. -/
def TranscriptCapture.stopsIn (t : TranscriptCapture) (stage : Stage) : Bool :=
  match context? t.domain with
  | some .circuitProof =>
    if t.works ≤ 1 then stage == .circuitWork
    else stage == .pallasReduction || stage == .bitSumcheck
  | some context => stage == stageOf context
  | none => false

/-- **The stages agree with the run.** The stages are a prefix of `Stage.all`, and all of it if the
verifier accepted.

* The transcripts are the verifier's, each once and in the order in which it creates them. A
  stage's transcript is there exactly if the run entered the stage. The transcript of the witness
  binding comes later in the opening, after BEEP's.
* A stage's claim is there exactly if the run went on to the next stage. The binary and batched
  claims and the binding weights are in the ring switch, and the levels, the Merkle checks and
  the mixer are in the opening.
* BEEP expands the mixer and makes the transcript of the witness binding before its first proof
  of work (`prove_or_verify` in `halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`), so a run with
  the claim of a level has both. A run that the verifier accepted has a level, and the Merkle
  check of every level. So an accepted capture without its mixer, without the transcript of the
  witness binding or without a level does not agree, where the checks of those parts would pass
  it for want of anything to check.
* A rejected proof of work or Merkle check ends the run in its own stage, and a run that stops
  before the reductions stops at the public inputs or at the circuit's proof of work. A check of
  an equation leaves no record of its own, so the stage is the only record of where such a run
  stopped. -/
def stagesAgree (c : Capture) : Bool :=
  !c.stages.isEmpty && c.stages.isPrefixOf Stage.all
    && (!c.accepted || c.stages == Stage.all)
    && (c.transcripts.map (·.domain)).isPrefixOf
      ([Context.circuitProof, .fp64Reduction, .ringSwitch, .opening, .witnessBinding].map
        Context.string)
    && ([Context.circuitProof, .fp64Reduction, .ringSwitch, .opening].all fun context =>
      (c.transcript? context).isSome == c.entered (stageOf context))
    && c.claims.pallas.isSome == c.entered .bitSumcheck
    && c.claims.bits.isSome == c.entered .fp64Reduction
    && c.claims.arithmetic.isSome == c.entered .ringSwitch
    && c.claims.packed.isSome == c.entered .opening
    && (c.entered .ringSwitch
      || (c.claims.binary.isNone && c.claims.batched.isNone && c.bindingWeights.isNone))
    && (if c.entered .opening then c.claims.batched.isSome
      else c.claims.levels.isEmpty && c.openings.isEmpty && c.mixer.isNone)
    && (c.claims.levels.isEmpty || (c.mixer.isSome && (c.transcript? .witnessBinding).isSome))
    && (!c.accepted
      || (!c.claims.levels.isEmpty && c.openings.length == c.claims.levels.length))
    && c.transcripts.all (fun t => !t.rejectsWork || (c.rejectedIn.map t.stopsIn).getD false)
    && (c.openings.all (·.accepted) || c.rejectedIn == some .opening)
    && (c.rejectedIn != some .publicInputs || c.transcripts.isEmpty)
    && (c.rejectedIn != some .circuitWork
      || ((c.transcript? .circuitProof).map fun t => t.rejectsWork && t.works == 1).getD false)

/-! ## Values that the verifier refuses

The verifier checks some values of a proof as it reads them, without a hash: a field element must
be canonical, a column that the bit sumcheck announces must be in range, and a value of the ring
switch's trace packing must have trace zero. A run that fails such a check has no failed hash
check to show for it. These read the values from a capture, so that a fixture of such a run can
say which value was refused, and why. The values of the proof itself are read by
`firstPallasElement?` and `firstColumn?`, with the other readers of the proof above. -/

/-- The sum of the first `count` conjugates of `x`: `x`, `x ^ 2`, `x ^ 4` and so on, each the
square of the one before. -/
def conjugateSum (x : F128) : ℕ → F128
  | 0 => 0
  | count + 1 => x + conjugateSum (x * x) count

/-- The trace of a field element over the field of two elements: the sum of its 128 conjugates
`x ^ 2 ^ i`, which is `0` or `1`. The ring switch refuses a value of its trace packing whose
trace is not `0` (`writeups/PIOP.md`, "Masked ring switch and trace packing"; `trace_zero` in
`halo2_proofs/src/plonk/hinoki/pcs/ring_switch/trace_packing.rs`). The rule is the verifier's
trace check in the zero-knowledge trace packing protocol
(Frigo–shelat, [Sumcheck bit packing](https://eprint.iacr.org/2026/2770), Figure 2, step 3). -/
def trace (x : F128) : F128 := conjugateSum x 128

/-- The trace of the field element that 16 bytes spell, and `none` for any other number of
bytes. -/
def traceOf? (bytes : List UInt8) : Option F128 :=
  if bytes.length = 16 then some (trace (f128 bytes)) else none

/-- The message that a transcript absorbed last, if its last call absorbed. -/
def TranscriptCapture.absorbedLast? (t : TranscriptCapture) : Option (List UInt8) :=
  match t.events.getLast? with
  | some (.absorb len) | some (.absorbs len _) =>
    let stream := unhex t.stream
    some (stream.drop (stream.length - len))
  | _ => none

/-- The messages of the first run of exactly `count` messages of `len` bytes that a transcript
absorbed one after another. -/
def TranscriptCapture.run? (t : TranscriptCapture) (len count : ℕ) :
    Option (List (List UInt8)) := Id.run do
  let mut rest := unhex t.stream
  for event in t.events do
    match event with
    | .absorb size => rest := rest.drop (size + 9)
    | .absorbs size messages =>
      if size == len && messages == count then
        return some ((chunks (len + 9) (rest.take (count * (len + 9)))).map (·.drop 9))
      rest := rest.drop (messages * (size + 9))
    | .sample size => rest := rest.drop (size + 9)
    | .work _ _ _ _ accepted => rest := rest.drop (if accepted then 17 else 0)
    | .circuitWork _ _ _ accepted => rest := rest.drop (41 + if accepted then 17 else 0)
  return none

/-! ## The tables of the sum claims -/

/-- The field elements that bytes spell, 16 bytes each. -/
def f128s (bytes : List UInt8) : List F128 := (chunks 16 bytes).map f128

/-- **A table agrees with its fingerprint.** Its length is a power of two, with a coordinate of
`point` for each bit of an index, and its evaluation and samples are field elements, at indices
below its length. If the fixture holds all of its entries, its samples are among them and its
evaluation is their multilinear extension, `Polynomial.multilinear` of
`PQZcash/Polynomial/MultilinearFold.lean`. -/
def Table.agrees (point : List F128) (t : Table) : Bool :=
  let log := Nat.log2 t.length
  2 ^ log == t.length && log ≤ point.length && isBytes 16 t.evaluation
    && t.samples.all (fun (i, v) => i < t.length && isBytes 16 v)
    && match t.entries with
      | none => true
      | some e =>
        let entries := unhex e
        isBytes (16 * t.length) e
          && t.samples.all (fun (i, v) => (chunks 16 entries).getD i [] == unhex v)
          && Polynomial.multilinear (f128s entries) (point.take log) == f128 (unhex t.evaluation)

/-- The sum claims of a capture: the arithmetic, the binary and the batched one. -/
def sumClaims (c : Capture) : List SumClaim :=
  [c.claims.arithmetic, c.claims.binary, c.claims.batched].filterMap id

/-- The tables of the capture's sum claims. -/
def tables (c : Capture) : List Table :=
  c.sumClaims.flatMap fun claim => claim.terms.flatMap fun term => [term.rows, term.columns]

/-- The evaluation of the terms of a sum claim at `point`, from the fingerprints of their row
tables and the entries of their column tables. The fingerprint of a row table is its evaluation
at the first `logRows` coordinates, and a column table is evaluated at the coordinates after
those. The product of the two is the evaluation of the term's weights over the grid, and the
evaluation is additive over the terms (`Polynomial.multilinear_grid` and
`Polynomial.multilinear_zipWith_add` in `PQZcash/Polynomial/MultilinearFold.lean`). `none` if a
column table is not held in full. -/
def SumClaim.termsEvaluation? (claim : SumClaim) (point : List F128) (logRows : ℕ) :
    Option F128 :=
  claim.terms.foldlM (fun sum term =>
    term.columns.entries.map fun entries =>
      sum + f128 (unhex term.rows.evaluation)
        * Polynomial.multilinear (f128s (unhex entries)) (point.drop logRows)) 0

/-- **The tables and the arithmetic claim agree with their evaluations**, at the capture's
`tablePoint`.

* Each table agrees with its fingerprint, and each term has a weight for each row and for each
  column of the key's grid.
* A run that got to a sum claim has a point with a coordinate for each bit of an address in the
  grid.
* The arithmetic claim has a term and holds all its weights in tables, so its evaluation is that
  of its terms. The other two claims can have weights that are not tables, and `batchAgrees` says
  how their evaluations relate. -/
def tablesAgree (c : Capture) : Bool :=
  let point := f128s (unhex c.tablePoint)
  isPieces 16 c.tablePoint && c.key.logRows ≤ c.key.logBits
    && (c.sumClaims.isEmpty || point.length == c.key.logBits)
    && c.tables.all (·.agrees point)
    && c.sumClaims.all (fun claim => claim.terms.all fun term =>
      term.rows.length == 2 ^ c.key.logRows
        && term.columns.length == 2 ^ (c.key.logBits - c.key.logRows))
    && c.claims.arithmetic.all (fun claim =>
      !claim.terms.isEmpty
        && claim.termsEvaluation? point c.key.logRows == some (f128 (unhex claim.evaluation)))

/-- **The batched claim is the arithmetic claim with the binary one added** (`writeups/PIOP.md`,
"Binary hash checks"; `batch` in `halo2_proofs/src/plonk/hinoki/pcs/mod.rs`). Without a binary
claim the batched claim is the arithmetic one. With one, the ring switch absorbs the two targets
and samples a challenge `β`, and the batched claim is the arithmetic claim plus `β` times the
binary one:

* in its target and in its evaluation;
* in each mask weight, where the shorter of the two lists counts as zero past its end;
* in its terms, which are the arithmetic claim's and then one for each term of the binary claim.

A run that did not get to the batched claim has nothing to check. -/
def batchAgrees (c : Capture) : Bool :=
  match c.claims.arithmetic, c.claims.binary, c.claims.batched with
  | _, _, none => true
  | none, _, some _ => false
  | some arithmetic, none, some batched => batched == arithmetic
  | some arithmetic, some binary, some batched =>
    let targets := [unhex arithmetic.target, unhex binary.target]
    match (c.transcript? .ringSwitch).bind (·.sampledAfter? targets 16) with
    | none => false
    | some sampled =>
      let β := f128 sampled
      let field (s : String) : F128 := f128 (unhex s)
      let masks (claim : SumClaim) : List F128 := f128s (unhex claim.maskWeights)
      let length := max (masks arithmetic).length (masks binary).length
      field batched.target == field arithmetic.target + β * field binary.target
        && field batched.evaluation == field arithmetic.evaluation + β * field binary.evaluation
        && masks batched == (List.range length).map (fun i =>
          (masks arithmetic).getD i 0 + β * (masks binary).getD i 0)
        && batched.terms.take arithmetic.terms.length == arithmetic.terms
        && batched.terms.length == arithmetic.terms.length + binary.terms.length

end Capture

end PQZcash.Hinoki

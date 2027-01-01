module

public import PQZcash.Hinoki.BitSumcheck
public import PQZcash.Hinoki.Bitz.Claim
public import PQZcash.Hinoki.BitWeights
public import PQZcash.Hinoki.Capture.Verifier
public import PQZcash.Hinoki.Key
public import PQZcash.Hinoki.Pallas
public import PQZcash.Hinoki.Relation.Bytes

@[expose] public section

/-!
# The key file

A Hinoki key holds the compiled circuit, which is far too large for a fixture: 292 MB for the
Recovery circuit. A fixture carries the key's two digests, and the key file, which halo2's
`HinokiKey::export_key` writes and nothing commits, carries what they hash:

```text
"hinoki key v1\n"
the length of the key digest's input, in 8 bytes, least significant first, then that input
the length of the circuit digest's input, in 8 bytes, least significant first, then that input
```

The key digest's input is the length of the transcript domain in 8 bytes, the domain, the circuit
digest, the base-two logarithms of the numbers of rows and of bits of the witness grid in one byte
each, and the 6-byte frame of the opening parameters. The circuit digest's input is the compiled
circuit, which `Relation.parse` reads whole (`PQZcash/Hinoki/Relation/Bytes.lean`).

This file reads a key file into a `Key` (`PQZcash/Hinoki/Key.lean`), and compares the key with a
capture: what the capture's key records, and what its run did with a proof.
`Capture.keyStartAgreesWith` runs the verifier for the key, to its first proof of work, on the
capture's public inputs and proof, and compares it with the run. `keyStartAgreesWith_of_agrees`
derives that comparison from what a fixture has, for any key with the fixture's header and with
the declaration and the shape that the fixture's theorems are about.
`Capture.pallasAgreesWith` goes on to the masked Pallas reduction (`Key.pallasOfBytes`), and
compares its claim and its transcript with the run's, and the weights that it leaves the slots
with the claim that the run's bit sumcheck ended with (`Capture.slotWeightsAgree`).
`Capture.bitSumcheckAgreesWith` goes on to the fp64 bit sumcheck (`Key.bitSumcheckOfBytes`), and
compares its transcript and the five parts of its claim with the run's.
`Capture.bitzAgreesWith` goes on to the BitZ reduction (`Key.bitzOfBytes`), and compares its two
transcripts and its claim with the run's.

This file does not hash. `Key.bindsCircuit` (`PQZcash/Hinoki/Key.lean`) says that a key's circuit
digest is the hash of its compiled circuit, and the key check computes it for the Recovery key.
`KeyCapture.digestIsBlake3` (`PQZcash/Hinoki/Capture/Blake3.lean`) says that a capture's key
digest is the hash of the key that the capture records, which is the key digest's input, and each
fixture proves it.

The specification, `writeups/PIOP.md` of halo2, gives neither this layout nor what the two digests
hash. So this file follows the Rust alone: `export_key` in
`halo2_proofs/src/plonk/hinoki/fingerprint/key.rs`, `key_digest` in
`halo2_proofs/src/plonk/hinoki/proof/mod.rs`, and `relation_digest` in
`halo2_proofs/src/plonk/hinoki/proof/keygen.rs`.
-/

namespace PQZcash.Hinoki.Capture

open CompPoly CompPoly.DelimitedCodec PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- The first bytes of a key file. -/
def keyFileMagic : ByteArray := "hinoki key v1\n".toUTF8

/-- The number that 8 bytes spell from `start`, least significant first, if there are 8. -/
def readU64 (bytes : ByteArray) (start : ℕ) : Option ℕ :=
  if start + 8 ≤ bytes.size then
    some <| (List.range 8).foldr (fun i acc => bytes[start + i]!.toNat + 256 * acc) 0
  else none

/-- Bytes in lowercase hexadecimal, as a capture spells them. -/
def hexOf (bytes : ByteArray) : String :=
  let digit (n : ℕ) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList <| bytes.toList.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- A key file: what the key digest hashes, and what the circuit digest hashes. -/
structure KeyFile where
  /-- What the key digest hashes. -/
  keyInput : ByteArray
  /-- What the circuit digest hashes: the compiled circuit. -/
  circuitInput : ByteArray

/-- Read a key file: the magic, then the two inputs behind their lengths, and nothing after. -/
def KeyFile.parse (bytes : ByteArray) : Option KeyFile := do
  let magic := keyFileMagic.size
  guard (bytes.extract 0 magic == keyFileMagic)
  let keyLength ← readU64 bytes magic
  let keyStart := magic + 8
  let circuitLength ← readU64 bytes (keyStart + keyLength)
  let circuitStart := keyStart + keyLength + 8
  guard (circuitStart + circuitLength == bytes.size)
  return ⟨bytes.extract keyStart (keyStart + keyLength),
    bytes.extract circuitStart (circuitStart + circuitLength)⟩

/-- What the key digest hashes, read. -/
structure KeyInput where
  /-- The transcript domain. -/
  domain : ByteArray
  /-- The circuit digest, 32 bytes. -/
  circuitDigest : ByteArray
  /-- The base-two logarithm of the number of rows of the witness grid. -/
  logRows : ℕ
  /-- The base-two logarithm of the number of bits of the witness grid. -/
  logBits : ℕ
  /-- The frame of the opening parameters, 6 bytes. -/
  frame : ByteArray

/-- Read the key digest's input: the domain behind its length, the circuit digest, the two
logarithms of the grid, and the frame, with nothing after. -/
def KeyInput.parse (bytes : ByteArray) : Option KeyInput := do
  let domainLength ← readU64 bytes 0
  let digestStart := 8 + domainLength
  guard (digestStart + 32 + 2 + 6 == bytes.size)
  return {
    domain := bytes.extract 8 digestStart
    circuitDigest := bytes.extract digestStart (digestStart + 32)
    logRows := bytes[digestStart + 32]!.toNat
    logBits := bytes[digestStart + 33]!.toNat
    frame := bytes.extract (digestStart + 34) bytes.size }

/-- **The key file's key is a capture's key**: the domain, the circuit digest, the grid and the
frame are the ones that the capture records. -/
def KeyInput.agrees (k : KeyInput) (key : KeyCapture) : Bool :=
  hexOf k.domain == key.domain && hexOf k.circuitDigest == key.circuitDigest
    && k.logRows == key.logRows && k.logBits == key.logBits && hexOf k.frame == key.beepFrame

/-- The key of a key file, from the key digest's input and the compiled circuit, both read. It is
`none` if the circuit digest is not 32 bytes or the frame is not 6, which `KeyInput.parse` does
not give. -/
def KeyInput.key? (k : KeyInput) (relation : Relation) : Option Key :=
  (vectorOfList? 32 k.circuitDigest.toList).bind fun circuitDigest =>
    (vectorOfList? 6 k.frame.toList).map fun frame =>
      { domain := k.domain.toList
        circuitDigest := circuitDigest
        logRows := k.logRows
        logBits := k.logBits
        frame := frame
        relation := relation }

/-- **Read the key of a key file**, or say what does not parse. A key that this returns has a
domain shorter than `2 ^ 64` bytes, and its compiled circuit is one that `Relation.parse`
returned (`PQZcash/Hinoki/Soundness/KeyConditions/Read.lean`). -/
def KeyFile.key (file : KeyFile) : Except String Key := do
  let some input := KeyInput.parse file.keyInput
    | throw "the key digest's input does not parse"
  let relation ← Relation.parse file.circuitInput
  let some key := input.key? relation
    | throw "the circuit digest or the frame does not have its length"
  return key

/-- **The compiled circuit fits the capture**: it has one instance column for each column of the
capture's public inputs, its witness bits fit in the capture's grid, and it has a point selection
exactly if the capture's proofs of work are compact. -/
def circuitAgrees (r : Relation) (c : Capture) : Bool :=
  r.instanceColumns == c.publicInputs.length && r.bits ≤ 2 ^ c.key.logBits
    && r.compactWork == c.key.compactWork

/-- **The key derives the words that the capture's key records**: the number of words that hold
the witness and its masks, which is the layouts', and the number of words of the committed
message, which is the policy's. The Rust exporter writes both from halo2's key. -/
def wordsAgree (key : Key) (c : Capture) : Bool :=
  key.dataWords? == some c.key.dataWords
    && key.policy?.map (2 ^ ·.packedLog) == some c.key.packedWords

/-- **The Merkle checks of the run are over the policy's codewords**: the run has at most two, of
the first level and of the second, and each has the positions of its level's codeword for
leaves, the lanes of its level for the width of a row, and as many opened rows as its level has
queries. -/
def openingsAgree (policy : Beep.Policy) (c : Capture) : Bool :=
  let levels := [(policy.firstSecurity, policy.first.lanesLog),
    (policy.secondSecurity, policy.second.lanesLog)]
  c.openings.length ≤ 2
    && (c.openings.zip levels).all fun (opening, security, lanesLog) =>
      opening.leaves == security.positions && opening.width == 2 ^ lanesLog
        && opening.positions.length == security.queries

/-- **The opening stream of the run is as long as its Merkle checks make it**, for a run whose
proof decodes at `shape` and that made both checks: the bytes that every opening stream of the
key has, and then a salt for each opened row and the siblings of each check, 32 bytes each. So
the bytes before the hashes are exactly the shape's, and not only within its bounds. A run
without both checks has nothing to compare, and does not agree. -/
def openingLengthAgrees (shape : ProofShape) (c : Capture) : Bool :=
  match c.decodedProof? shape, c.openings with
  | some proof, [first, second] =>
    proof.opening.length == shape.opening.fixed + 32 * (first.positions.length
      + first.siblings.length / 64 + second.positions.length + second.siblings.length / 64)
  | _, _ => false

/-- **The verifier for a key, to its first proof of work, agrees with the run**, for the oracles
`O`: `Key.startOfBytes` on the capture's public inputs and on the bytes of its proof, part by
part (`Key.runTables_startOfBytes`). The proof decodes for the key. If the key refuses the public
inputs, the run stopped at its first stage. If the key takes them, the run got past that stage,
and the start of the verifier on the key's header does what the run did (`startMatches`). -/
def keyStartAgreesWith (c : Capture) (O : blake3.Tables) (key : Key) : Bool :=
  match c.publicInputs?, key.decodeProof? (unhex c.proof) with
  | some publicInputs, some proof =>
    if key.relation.acceptsInstance publicInputs then
      c.rejectedIn != some .publicInputs && c.startMatches O key.header publicInputs proof
    else c.rejectedIn == some .publicInputs
  | _, _ => false

/-- **The verifier for a key agrees with a run that a fixture's facts are about.** Take a key
that has the header that the capture records, that fixes the shape `shape` for a proof, and whose
compiled circuit declares of its public inputs what the capture's check of them is against. If
the capture's proof decodes at `shape`, its check of the public inputs agrees with the run, and
the start of the verifier agrees with the run unless the run stopped at the public inputs, then
the verifier for the key agrees with the run.

A fixture proves the three for the values of `Recovery/PinnedKey.lean`, and the key check
compares those values with the key. So this is why the key check finds that the verifier for the
Recovery key agrees with every run. -/
theorem keyStartAgreesWith_of_agrees {c : Capture} {O : blake3.Tables} {key : Key}
    {shape : ProofShape} (hheader : c.keyHeader? = some key.header)
    (hshape : key.proofShape? = some shape) (hdecodes : c.proofDecodes shape = true)
    (hinstance :
      c.instanceAgrees key.relation.instanceColumns key.relation.instanceRule = true)
    (hstart : c.rejectedIn ≠ some .publicInputs → c.startAgreesWith O shape = true) :
    c.keyStartAgreesWith O key = true := by
  obtain ⟨proof, hproof⟩ := Option.isSome_iff_exists.mp hdecodes
  have hdecoded : key.decodeProof? (unhex c.proof) = some proof := by
    unfold decodedProof? at hproof
    rw [Option.ite_none_right_eq_some] at hproof
    rw [Key.decodeProof?, hshape, Option.bind_some, hproof.2]
  unfold instanceAgrees at hinstance
  cases hinputs : c.publicInputs? with
  | none =>
    rw [hinputs] at hinstance
    exact absurd hinstance (by simp)
  | some publicInputs =>
    rw [hinputs] at hinstance
    dsimp only at hinstance
    unfold keyStartAgreesWith
    simp only [hinputs, hdecoded]
    have haccepts : key.relation.acceptsInstance publicInputs
        = key.relation.instanceRule.accepts key.relation.instanceColumns publicInputs := rfl
    cases htakes : key.relation.acceptsInstance publicInputs with
    | false =>
      rw [← haccepts, htakes] at hinstance
      simpa using hinstance
    | true =>
      rw [← haccepts, htakes] at hinstance
      have hpast : c.rejectedIn ≠ some .publicInputs := by simpa using hinstance
      have hagrees := hstart hpast
      unfold startAgreesWith at hagrees
      simp only [hheader, hinputs, hproof] at hagrees
      simp [hpast, hagrees]

/-- The elements of the fp64 extension that a string of a capture spells, in coordinates: 16 bytes
each, which are two coordinates of 8 bytes, least significant byte first, the coefficient of `u`
second. -/
def extensionElements (hex : String) : List BitWeights.Coordinates :=
  (chunks 16 (unhex hex)).map fun bytes =>
    { constant := ((Bytes.ofListLE (bytes.take 8) : ℕ) : Fields.Fp64.Fq)
      root := ((Bytes.ofListLE (bytes.drop 8) : ℕ) : Fields.Fp64.Fq) }

/-- **The weights of the slots are the ones that the run's bit sumcheck ended with.** The masked
Pallas reduction leaves a weight for each slot, and no run records them. The bit sumcheck reads
them, and a run that got through it records its claim: a point, the value there of the weights
that the slots' weights and the sampled mixes give the witness bits, and the weights of the
bridge columns, which are the mixes times the negated product of the point's coordinates. This
asks that the recorded value is the one that `words` gives (`BitWeights.claimAgrees`). A run
that records no such claim has nothing to compare, and agrees. -/
def slotWeightsAgree (c : Capture) (r : Relation)
    (words : Array CompElliptic.Fields.Pasta.PallasBaseField) : Bool :=
  match c.claims.bits with
  | some bits =>
    match extensionElements bits.weight with
    | [weight] =>
      BitWeights.claimAgrees r words (extensionElements bits.point)
        (extensionElements bits.bridgeWeights) weight
    | _ => false
  | none => true

/-- **What the verifier for a key leaves at the end of its third stage, on a run**, for the
oracles `O`: `Key.pallasOfBytes` on the capture's public inputs and on the bytes of its proof.
It is `none` if a stage before the reduction refuses, or if the capture's public inputs do not
decode. If not, it is what the reduction leaves, or the state of the exchange where the
reduction was refused. -/
def pallasRun (c : Capture) (O : blake3.Tables) (key : Key) :
    Option (Except Pallas.Exchange Pallas.Output) :=
  c.publicInputs?.bind fun publicInputs =>
    ((key.pallasOfBytes publicInputs (unhex c.proof)).runTables O).map fun result =>
      result.map fun (_, output) => output

/-- **Whether what the third stage leaves is what the run did**, for the compiled circuit `r`
whose slots the weights are of.

If the reduction accepted, the run got past that stage. The transcript that the reduction leaves
has the first bytes of the stream of the run's circuit transcript, so every message that it
absorbed and every challenge that it sampled are the run's. Its claim is the one that the run
records: the constant, and the weight of each pad. And the weights that it leaves the slots are
the ones that the claim of the run's bit sumcheck is about, if the run records one
(`slotWeightsAgree`).

If the reduction refused, the run was refused in that stage, and the transcript where the
reduction stopped has all the bytes of the run's stream, which ends there.

If the verifier was refused before the reduction, the run did not get to that stage:
`keyStartAgreesWith` compares what came before. -/
def pallasMatches (c : Capture) (r : Relation)
    (run : Option (Except Pallas.Exchange Pallas.Output)) : Bool :=
  match run, c.transcript? .circuitProof with
  | some (.ok output), some t =>
    c.entered .bitSumcheck
      && (Transcript.encode output.transcript.history).isPrefixOf (unhex t.stream)
      && c.claims.pallas.any fun recorded =>
        unhex? recorded.announced == some (Verifier.cellBytes output.claim.announced)
          && unhex? recorded.weights
            == some (output.claim.weights.toList.flatMap Verifier.cellBytes)
      && c.slotWeightsAgree r output.batch.words
  | some (.error exchange), some t =>
    c.rejectedIn == some .pallasReduction
      && Transcript.encode exchange.transcript.history == unhex t.stream
  | _, _ => !c.entered .pallasReduction

/-- **The masked Pallas reduction for a key agrees with the run**, for the oracles `O`: the
verifier for the key is run on the capture's public inputs and proof, through its third stage
(`pallasRun`), and what it leaves is what the run did (`pallasMatches`).

This names the comparison. The key check evaluates its two parts itself, since it compares the
one run with several changed captures too. -/
def pallasAgreesWith (c : Capture) (O : blake3.Tables) (key : Key) : Bool :=
  c.pallasMatches key.relation (c.pallasRun O key)

/-- **What the verifier for a key leaves at the end of its fourth stage, on a run**, for the
oracles `O`: `Key.bitSumcheckOfBytes` on the capture's public inputs and on the bytes of its
proof. It is `none` if a stage before the masked Pallas reduction refuses, or if the capture's
public inputs do not decode, and the state of the exchange where that reduction was refused if
it was. If not, it is what the reduction and the bit sumcheck leave. -/
def bitSumcheckRun (c : Capture) (O : blake3.Tables) (key : Key) :
    Option (Except Pallas.Exchange BitSumcheck.Run) :=
  c.publicInputs?.bind fun publicInputs =>
    (key.bitSumcheckOfBytes publicInputs (unhex c.proof)).runTables O

/-- The third stage's part of a run through the fourth is the run through the third. So a
program that has the one need not run the other. -/
theorem pallasRun_eq_map_bitSumcheckRun (c : Capture) (O : blake3.Tables) (key : Key) :
    c.pallasRun O key = (c.bitSumcheckRun O key).map fun result => result.map (·.pallas) := by
  unfold pallasRun bitSumcheckRun
  cases c.publicInputs? with
  | none => rfl
  | some publicInputs =>
    rw [Option.bind_some, Option.bind_some, Key.runTables_bitSumcheckOfBytes, Option.map_map]
    cases (key.pallasOfBytes publicInputs (unhex c.proof)).runTables O with
    | none => rfl
    | some result =>
      cases result with
      | error exchange => rfl
      | ok left => rfl

/-- **Whether what the fourth stage leaves is what the run did.**

If the bit sumcheck accepted, the run got past that stage. The transcript that the stage leaves
has the first bytes of the stream of the run's circuit transcript, and the stream goes on with 41
bytes only: the sample of 32 bytes that the next stage starts with, and its frame. So every
message that the stage absorbed and every challenge that it sampled are the run's, and the run
sampled nothing more in it. Its claim is the one that the run records, part by part: the point,
the weight, the value, and the weights of the rounds' coefficients and of the columns.

If the bit sumcheck refused, the run was refused in that stage, and the transcript where the
stage stopped has all the bytes of the run's stream, which ends there.

If the verifier was refused before the bit sumcheck, the run did not get to that stage:
`pallasMatches` compares what came before. -/
def bitSumcheckMatches (c : Capture) (run : Option (Except Pallas.Exchange BitSumcheck.Run)) :
    Bool :=
  match run, c.transcript? .circuitProof with
  | some (.ok reached), some t =>
    match reached.bits with
    | .ok output =>
      let hashed := Transcript.encode output.transcript.history
      c.entered .fp64Reduction
        && hashed.isPrefixOf (unhex t.stream)
        && (unhex t.stream).length == hashed.length + 41
        && c.claims.bits.any fun recorded =>
          unhex? recorded.point == some (output.terminal.point.flatMap encode)
            && unhex? recorded.weight == some (encode output.terminal.weight)
            && unhex? recorded.value == some (encode output.terminal.value)
            && unhex? recorded.roundWeights
              == some (output.terminal.roundWeights.flatMap encode)
            && unhex? recorded.bridgeWeights
              == some (output.terminal.bridgeWeights.flatMap encode)
    | .error stopped =>
      c.rejectedIn == some .bitSumcheck
        && Transcript.encode stopped.history == unhex t.stream
  | _, _ => !c.entered .bitSumcheck

/-- **The fp64 bit sumcheck for a key agrees with the run**, for the oracles `O`: the verifier
for the key is run on the capture's public inputs and proof, through its fourth stage
(`bitSumcheckRun`), and what it leaves is what the run did (`bitSumcheckMatches`).

This names the comparison. The key check evaluates its two parts itself, since it compares the
one run with several changed captures too. -/
def bitSumcheckAgreesWith (c : Capture) (O : blake3.Tables) (key : Key) : Bool :=
  c.bitSumcheckMatches (c.bitSumcheckRun O key)

/-- **What the verifier for a key leaves at the end of its fifth stage, on a run**, for the
oracles `O` and with the function `claimOf` for the claim: `Key.bitzOfBytesUsing` on the
capture's public inputs and on the bytes of its proof. It is `none` if a stage before the masked
Pallas reduction refuses, or if the capture's public inputs do not decode, and the state of the
exchange where that reduction was refused if it was. If not, it is what the stages leave. -/
def bitzRunUsing (c : Capture)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim) (O : blake3.Tables)
    (key : Key) : Option (Except Pallas.Exchange Bitz.Run) :=
  c.publicInputs?.bind fun publicInputs =>
    (key.bitzOfBytesUsing claimOf publicInputs (unhex c.proof)).runTables O

/-- **What the verifier for a key leaves at the end of its fifth stage, on a run**, for the
oracles `O`: with the verifier's claim, `Bitz.claimOf`, which makes it `Key.bitzOfBytes` on the
capture's public inputs and on the bytes of its proof. -/
def bitzRun (c : Capture) (O : blake3.Tables) (key : Key) :
    Option (Except Pallas.Exchange Bitz.Run) :=
  c.bitzRunUsing Bitz.claimOf O key

/-- **A run with a claim that was computed before is the run.** If the known claim is the
verifier's claim of what it is known for, the run that takes it where the layout, the inputs and
the messages are the same is the verifier's run. -/
theorem bitzRunUsing_claimOfWith (c : Capture) (O : blake3.Tables) (key : Key)
    {known : Option Bitz.Known}
    (h : ∀ k, known = some k → k.claim = Bitz.claimOf k.layout k.inputs k.messages) :
    c.bitzRunUsing (Bitz.claimOfWith known) O key = c.bitzRun O key := by
  rw [bitzRun, Bitz.claimOfWith_eq h]

/-- The claim of a run through the fifth stage, with the layout, the inputs and the messages that
it was computed from, to keep for a later run. It is `none` if the stage left no claim. -/
def knownOf (key : Key) (run : Option (Except Pallas.Exchange Bitz.Run)) : Option Bitz.Known :=
  match run, key.bitz? with
  | some (.ok reached), some layout =>
    match reached.reduction, reached.through.bits with
    | some (.ok reduction), .ok bits =>
      some
        { layout := layout
          inputs := Bitz.Inputs.of layout.grid reached.through.pallas.claim bits.terminal
            reached.through.proof.bits
          messages := reduction.exchange.messages
          claim := reduction.claim }
    | _, _ => none
  | _, _ => none

/-- **The claim that is kept of the verifier's run is the verifier's claim of what it is kept
with.** So a later run may take it (`bitzRunUsing_claimOfWith`). -/
theorem knownOf_bitzRun (c : Capture) (O : blake3.Tables) (key : Key) {k : Bitz.Known}
    (h : knownOf key (c.bitzRun O key) = some k) :
    k.claim = Bitz.claimOf k.layout k.inputs k.messages := by
  unfold bitzRun bitzRunUsing at h
  cases hinputs : c.publicInputs? with
  | none =>
    rw [hinputs] at h
    exact absurd h (by simp [knownOf])
  | some publicInputs =>
    rw [hinputs, Option.bind_some] at h
    have hrun : (key.bitzOfBytesUsing Bitz.claimOf publicInputs (unhex c.proof)).runTables O
        = (key.bitzOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    rw [hrun, Key.runTables_bitzOfBytes] at h
    cases hthrough : (key.bitSumcheckOfBytes publicInputs (unhex c.proof)).runTables O with
    | none =>
      rw [hthrough] at h
      exact absurd h (by simp [knownOf])
    | some result =>
      cases result with
      | error exchange =>
        rw [hthrough] at h
        exact absurd h (by simp [knownOf, Except.map])
      | ok through =>
        rw [hthrough] at h
        cases hlayout : key.bitz? with
        | none =>
          simp only [knownOf, Option.map_some, Except.map, hlayout] at h
          exact absurd h (by simp)
        | some layout =>
          cases hbits : through.bits with
          | error stopped =>
            simp only [knownOf, Option.map_some, Except.map, hlayout, hbits] at h
            exact absurd h (by simp)
          | ok bits =>
            simp only [knownOf, Option.map_some, Except.map, hlayout, hbits] at h
            have hreduction : (key.bitzReduction through.pallas.claim bits.terminal through.proof
                bits.transcript).runTables O
                = (key.bitzReductionWithin Bitz.primeAttempts through.pallas.claim bits.terminal
                  through.proof bits.transcript).runTables O := rfl
            rw [hreduction, Key.runTables_bitzReductionWithin O hlayout] at h
            cases hexchange : (Bitz.runExchange Bitz.primeAttempts layout
                (Bitz.fits layout
                  (Bitz.Inputs.of layout.grid through.pallas.claim bits.terminal
                    through.proof.bits))
                key.frame key.relation.compactWork through.proof bits.transcript).runTables O with
            | error refusal =>
              rw [hexchange] at h
              exact absurd h (by simp [Except.map])
            | ok output =>
              rw [hexchange] at h
              simp only [Except.map, Option.some.injEq] at h
              rw [← h]

/-- The fourth stage's part of a run through the fifth is the run through the fourth. So a
program that has the one need not run the other. -/
theorem bitSumcheckRun_eq_map_bitzRun (c : Capture) (O : blake3.Tables) (key : Key) :
    c.bitSumcheckRun O key = (c.bitzRun O key).map fun result => result.map (·.through) := by
  unfold bitSumcheckRun bitzRun bitzRunUsing
  cases c.publicInputs? with
  | none => rfl
  | some publicInputs =>
    have hrun : (key.bitzOfBytesUsing Bitz.claimOf publicInputs (unhex c.proof)).runTables O
        = (key.bitzOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    rw [Option.bind_some, Option.bind_some, hrun, Key.runTables_bitzOfBytes, Option.map_map]
    cases (key.bitSumcheckOfBytes publicInputs (unhex c.proof)).runTables O with
    | none => rfl
    | some result =>
      cases result with
      | error exchange => rfl
      | ok through => rfl

/-- **Whether a sum claim is the one that a run records**, at the capture's table point. The
target and the weight of each mask are the recorded ones, and so is the number of terms. A term
has the recorded numbers of rows and of columns, and the recorded weight of each column. A run
does not record the weight of each row: it records six of them, and the value of all of them at
the first coordinates of the table point, with the weight of each row's place there. Those are
the recorded ones too. A table whose columns the run does not record in full is not the recorded
one. -/
def sumClaimMatches (recorded : SumClaim) (point : List Fields.F128) (logRows : ℕ)
    (claim : Bitz.SumClaim) : Bool :=
  unhex? recorded.target == some (Bitz.fieldBytes claim.target)
    && unhex? recorded.maskWeights == some (claim.maskWeights.toList.flatMap Bitz.fieldBytes)
    && recorded.terms.length == claim.terms.size
    && ((recorded.terms.zip claim.terms.toList).all fun (term, mine) =>
      term.rows.length == mine.rows.size && term.columns.length == mine.columns.size
      && term.columns.entries.any (fun entries =>
        unhex? entries == some (mine.columns.toList.flatMap Bitz.fieldBytes))
      && term.rows.samples.all fun (index, value) =>
        unhex? value == some (Bitz.fieldBytes (mine.rows.getD index 0)))
    && (let weights := Bitz.eqTable Fields.F128.mulFast (point.take logRows)
      (recorded.terms.zip claim.terms.toList).all fun (term, mine) =>
        let value := (mine.rows.zip weights).foldl
          (fun sum (entry, weight) =>
            if entry = 0 then sum else sum + Fields.F128.mulFast entry weight) 0
        unhex? term.rows.evaluation == some (Bitz.fieldBytes value))

/-- **Whether what the fifth stage leaves is what the run did.**

If the reduction accepted, the run got past that stage. The circuit transcript, with the context
that it sampled, has the bytes of the stream of the run's circuit transcript, all of them. The
reduction's transcript has the bytes of the stream of the run's, all of them. And the claim is
the one that the run records (`sumClaimMatches`).

If the reduction refused, the run was refused in that stage, and the two transcripts, the
reduction's where it stopped, have all the bytes of the run's streams.

If the verifier was refused before the reduction, the run did not get to that stage:
`bitSumcheckMatches` compares what came before. -/
def bitzMatches (c : Capture) (run : Option (Except Pallas.Exchange Bitz.Run)) : Bool :=
  match run with
  | some (.ok reached) =>
    match reached.reduction, c.transcript? .circuitProof, c.transcript? .fp64Reduction with
    | some (.ok reduction), some circuit, some transcript =>
      c.entered .ringSwitch
        && Transcript.encode reduction.exchange.circuit.history == unhex circuit.stream
        && Transcript.encode reduction.exchange.transcript.history == unhex transcript.stream
        && c.claims.arithmetic.any fun recorded =>
          sumClaimMatches recorded (f128s (unhex c.tablePoint)) c.key.logRows reduction.claim
    | some (.error refusal), some circuit, some transcript =>
      c.rejectedIn == some .fp64Reduction
        && Transcript.encode refusal.circuit.history == unhex circuit.stream
        && Transcript.encode refusal.exchange.transcript.history == unhex transcript.stream
    | _, _, _ => !c.entered .fp64Reduction
  | _ => !c.entered .fp64Reduction

/-- **The BitZ reduction for a key agrees with the run**, for the oracles `O`: the verifier for
the key is run on the capture's public inputs and proof, through its fifth stage (`bitzRun`), and
what it leaves is what the run did (`bitzMatches`).

This names the comparison. The key check evaluates its two parts itself, since it compares the
one run with several changed captures too. -/
def bitzAgreesWith (c : Capture) (O : blake3.Tables) (key : Key) : Bool :=
  c.bitzMatches (c.bitzRun O key)

end PQZcash.Hinoki.Capture

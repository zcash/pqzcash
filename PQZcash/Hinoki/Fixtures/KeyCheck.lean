import PQZcash.Hinoki.Capture.Key
import PQZcash.Hinoki.Capture.RingSwitch
import PQZcash.Hinoki.Capture.Verifier
import PQZcash.Hinoki.Relation.Bytes
import PQZcash.Hinoki.Fixtures.Recovery.PinnedKey
import PQZcash.Hinoki.Fixtures.Recovery.Honest.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedBitSumcheck.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedEquation.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedFp64Reduction.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedOpening.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedPallasReduction.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedTrace.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.Fixture

/-!
# Loading the Recovery key

The Recovery key is too large to commit, so the fixtures carry its digests and the key is
generated: `scripts/regenerate-fingerprint-fixtures.sh --key PATH` writes it. This program loads
it:

```text
lake env lean --run PQZcash/Hinoki/Fixtures/KeyCheck.lean PATH
```

It reads the whole file, and it exits with 1 if a check fails. The checks are:

* The file is a key file, and its key is the key of every Recovery fixture.
* Its compiled circuit is read whole by `Relation.parse`, which refuses what `Relation.encode`
  does not give back (`PQZcash/Hinoki/Relation/Bytes.lean`).
* The compiled circuit hashes to the circuit digest that the key and every fixture carry
  (`Key.bindsCircuit`): the Lean BLAKE3 hashes all of it, which takes some minutes.
* The key has the layouts of a key that key generation builds: its grid and its frame are what
  `Key.proofShape?` derives them to be (`PQZcash/Hinoki/Key.lean`).
* The key has the values that `Recovery/PinnedKey.lean` gives for the fixtures' theorems: the
  shape of a proof, the number of instance columns, and what is declared of the public inputs.
* The compiled circuit fits every fixture, and the key derives the numbers of words that the
  fixture's key records.
* The proof of every fixture decodes for the key, as halo2's `from_bytes` decoded it.
* The Merkle checks that a fixture's run made are over the codewords of the key's policy, with
  its numbers of queries. In a run that made both, the opening stream is as long as the key's
  layouts and the two checks make it, to the byte.
* The compiled circuit takes the public inputs of a fixture exactly if the run of the fixture got
  past the first stage of the verifier.
* The Lean verifier for the key, to its first proof of work, does what the run of each fixture
  did: `Key.startOfBytes` on the fixture's public inputs and proof, with BLAKE3 for the oracles
  (`Capture.keyStartAgreesWith`).
* The masked Pallas reduction for the key does what each run did (`Capture.pallasAgreesWith`):
  its transcript has the bytes that the run hashed, and its claim is the one that the run
  records. The weights that it leaves the witness slots are the ones that the claim of the run's
  bit sumcheck is about. It refuses the runs that the Rust refused in that stage, at the same
  byte.
* That comparison fails on a capture that is changed in something that it reads
  (`changedCaptures`): the constant of the recorded claim, the weight of a pad, a byte of the
  transcript's stream, the value of the bit sumcheck's weights, and, for a run that was refused,
  the place where the stream ends.
* The fp64 bit sumcheck for the key does what each run did (`Capture.bitSumcheckAgreesWith`): its
  transcript has the bytes that the run hashed and ends where the run's stage ends, and its
  claim is the one that the run records, in each of its five parts. It refuses the runs that the
  Rust refused in that stage, at the same byte.
* That comparison fails too on a capture that is changed in something that it reads
  (`changedBitsCaptures`): each of the five parts of the recorded claim, the last byte that the
  stage hashed, and the place where the stream ends.
* The BitZ reduction for the key does what each run did (`Capture.bitzAgreesWith`): the circuit
  transcript with the sampled context and the reduction's own transcript have the bytes that the
  run hashed, all of them, and its claim is the one that the run records: the target, the weight
  of each mask and of each column, and the weights of the rows at the recorded samples and by
  their recorded value at a point. It refuses the run that the Rust refused in that stage, with
  transcripts that have all the bytes that the run hashed.
* That comparison fails on a capture that is changed in something that it reads
  (`changedBitzCaptures`): the target, the weight of a mask, of a column and of a row, the
  number of the rows' weights, their value in the first term and in the last, and the last byte
  and the length of the reduction's stream.
* The binary circuit and the ring switch for the key do what each run did
  (`Capture.ringSwitchMatches`): the stage's transcript has the bytes that the run hashed, all
  of them. Its two claims are the ones that the run records, each with its target, the weight
  of each mask, its terms, and the value of all its weights at the capture's point, which is a
  pass over the binary circuit. The weights of the bound bits start as the recorded stream
  does. The packed claim is the recorded one, in its root, its context and its target, and in
  each of its weights, which the run's BEEP transcript absorbed. And the stage leaves the bytes
  of the opening stream after the ones that the key's layouts say it reads. It refuses the two
  runs that the Rust refused in that stage, with transcripts that have all the bytes that the
  runs hashed, one of them with the two claims that it had by then.
* That comparison fails on a capture that is changed in something that it reads
  (`changedRingSwitchCaptures`, `changedReducedCaptures`).

It does not hash the key digest: each fixture's `capture_keyDigest` checks its key digest against
its key, in the kernel, and the first check here compares that key with the file's. CI runs this
program after regenerating the fixtures (`.github/workflows/fixtures.yml`).
-/

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The Recovery fixtures, by name. -/
def recoveryFixtures : List (String × Capture) :=
  [("Honest", Fixtures.Recovery.Honest.capture),
    ("RejectedInstance", Fixtures.Recovery.RejectedInstance.capture),
    ("RejectedWork", Fixtures.Recovery.RejectedWork.capture),
    ("RejectedPallasReduction", Fixtures.Recovery.RejectedPallasReduction.capture),
    ("RejectedBitSumcheck", Fixtures.Recovery.RejectedBitSumcheck.capture),
    ("RejectedFp64Reduction", Fixtures.Recovery.RejectedFp64Reduction.capture),
    ("RejectedRingSwitch", Fixtures.Recovery.RejectedRingSwitch.capture),
    ("RejectedEncoding", Fixtures.Recovery.RejectedEncoding.capture),
    ("RejectedRange", Fixtures.Recovery.RejectedRange.capture),
    ("RejectedTrace", Fixtures.Recovery.RejectedTrace.capture),
    ("RejectedEquation", Fixtures.Recovery.RejectedEquation.capture),
    ("RejectedOpening", Fixtures.Recovery.RejectedOpening.capture)]

/-- Captures that the comparison of the masked Pallas reduction has to refuse, each by what is
changed in it: one hexadecimal digit of something that the comparison reads. A run that records a
claim of the bit sumcheck has that claim's value changed too. -/
def changedCaptures (c : Capture) : List (String × Capture) :=
  let withClaim (change : PallasClaim → PallasClaim) : Capture :=
    { c with claims := { c.claims with pallas := c.claims.pallas.map change } }
  [("the constant of the recorded claim",
      withClaim fun claim => { claim with announced := flipDigit claim.announced 0 }),
    ("the weight of the last pad",
      withClaim fun claim =>
        { claim with weights := flipDigit claim.weights (claim.weights.length - 1) }),
    ("the first byte of the transcript's stream",
      { c with transcripts := c.transcripts.map fun t =>
        { t with stream := flipDigit t.stream 0 } })]
    ++ (c.claims.bits.map fun bits =>
      ("the value of the bit sumcheck's weights",
        { c with claims :=
          { c.claims with bits := some { bits with weight := flipDigit bits.weight 0 } } })).toList

/-- Captures that the comparison of the fp64 bit sumcheck has to refuse, for a run that the stage
accepted, each by what is changed in it: one hexadecimal digit of a part of the recorded claim,
the last byte that the stage hashed, which is the 42nd from the end of the circuit transcript's
stream, and a stream with a byte more. -/
def changedBitsCaptures (c : Capture) : List (String × Capture) :=
  let withClaim (change : BitsClaim → BitsClaim) : Capture :=
    { c with claims := { c.claims with bits := c.claims.bits.map change } }
  [("the point of the recorded claim",
      withClaim fun claim => { claim with point := flipDigit claim.point 0 }),
    ("the weight of the recorded claim",
      withClaim fun claim => { claim with weight := flipDigit claim.weight 0 }),
    ("the value of the recorded claim",
      withClaim fun claim => { claim with value := flipDigit claim.value 0 }),
    ("the weight of the first round's constant",
      withClaim fun claim => { claim with roundWeights := flipDigit claim.roundWeights 0 }),
    ("the weight of the last column",
      withClaim fun claim =>
        { claim with
          bridgeWeights := flipDigit claim.bridgeWeights (claim.bridgeWeights.length - 1) }),
    ("the last byte that the stage hashed",
      { c with transcripts := c.transcripts.map fun t =>
        { t with stream := flipDigit t.stream (t.stream.length - 84) } }),
    ("the length of the transcript's stream, by a byte more,",
      { c with transcripts := c.transcripts.map fun t => { t with stream := t.stream ++ "00" } })]

/-- Captures that the comparison of the BitZ reduction has to refuse, for a run that the stage
accepted, each by what is changed in it: one hexadecimal digit of a part of the recorded claim or
of the stream of the reduction's transcript, the number of the rows' weights, and a stream with
a byte more. The weights of the columns and the number, the sample and the value of the rows'
weights are those of the first term. The value of the rows' weights is changed in the last term
too, which is a term of the pads. -/
def changedBitzCaptures (c : Capture) : List (String × Capture) :=
  let withClaim (change : SumClaim → SumClaim) : Capture :=
    { c with claims := { c.claims with arithmetic := c.claims.arithmetic.map change } }
  let withTerm (change : Term → Term) : Capture :=
    withClaim fun claim =>
      { claim with terms := (claim.terms.head?.map change).toList ++ claim.terms.drop 1 }
  let withLastTerm (change : Term → Term) : Capture :=
    withClaim fun claim =>
      { claim with terms := claim.terms.dropLast ++ (claim.terms.getLast?.map change).toList }
  let withStream (change : String → String) : Capture :=
    { c with transcripts := c.transcripts.map fun t =>
      if t.domain = Context.fp64Reduction.string then { t with stream := change t.stream } else t }
  [("the target of the recorded claim",
      withClaim fun claim => { claim with target := flipDigit claim.target 0 }),
    ("the weight of the last mask",
      withClaim fun claim =>
        { claim with maskWeights := flipDigit claim.maskWeights (claim.maskWeights.length - 1) }),
    ("the weight of the first column",
      withTerm fun term =>
        { term with columns :=
          { term.columns with entries := term.columns.entries.map (flipDigit · 0) } }),
    ("the number of the rows' weights",
      withTerm fun term =>
        { term with rows := { term.rows with length := term.rows.length + 1 } }),
    ("the last sample of the rows' weights",
      withTerm fun term =>
        { term with rows :=
          { term.rows with samples :=
            term.rows.samples.dropLast
              ++ (term.rows.samples.getLast?.map fun (index, value) =>
                (index, flipDigit value 0)).toList } }),
    ("the value of the rows' weights",
      withTerm fun term =>
        { term with rows := { term.rows with evaluation := flipDigit term.rows.evaluation 0 } }),
    ("the value of the rows' weights of the last term",
      withLastTerm fun term =>
        { term with rows := { term.rows with evaluation := flipDigit term.rows.evaluation 0 } }),
    ("the last byte of the reduction's stream",
      withStream fun stream => flipDigit stream (stream.length - 1)),
    ("the length of the reduction's stream, by a byte more,", withStream (· ++ "00"))]

/-- A capture with one hexadecimal digit changed in the stream of the transcript `context`. -/
def withStreamDigit (c : Capture) (context : Context) (index : String → ℕ) : Capture :=
  { c with transcripts := c.transcripts.map fun t =>
    if t.domain = context.string then { t with stream := flipDigit t.stream (index t.stream) }
    else t }

/-- Captures that the comparison of the ring switch has to refuse, for a run that had the claim
of the binary circuit and the batched claim, each by what is changed in it: one hexadecimal digit
of a part of a recorded claim, of the stream of the binding weights or of the point that the
recorded values are at, a number of weights, and the number of the terms of the claim of the
binary circuit, which has none. The terms are those of the batched claim: the first, and for the
value of the rows' weights the last too, which is a term of the pads. -/
def changedReducedCaptures (c : Capture) : List (String × Capture) :=
  let withBinary (change : SumClaim → SumClaim) : Capture :=
    { c with claims := { c.claims with binary := c.claims.binary.map change } }
  let withBatched (change : SumClaim → SumClaim) : Capture :=
    { c with claims := { c.claims with batched := c.claims.batched.map change } }
  let withTerm (change : Term → Term) : Capture :=
    withBatched fun claim =>
      { claim with terms := (claim.terms.head?.map change).toList ++ claim.terms.drop 1 }
  let withLastTerm (change : Term → Term) : Capture :=
    withBatched fun claim =>
      { claim with terms := claim.terms.dropLast ++ (claim.terms.getLast?.map change).toList }
  let withWeights (change : ExpansionCapture → ExpansionCapture) : Capture :=
    { c with bindingWeights := c.bindingWeights.map change }
  [("the target of the recorded claim of the binary circuit",
      withBinary fun claim => { claim with target := flipDigit claim.target 0 }),
    ("the value of the weights of the binary circuit",
      withBinary fun claim => { claim with evaluation := flipDigit claim.evaluation 0 }),
    ("the weight of the last mask of the binary circuit's claim",
      withBinary fun claim =>
        { claim with maskWeights := flipDigit claim.maskWeights (claim.maskWeights.length - 1) }),
    ("the number of the terms of the binary circuit's claim",
      { c with claims := { c.claims with
        binary := c.claims.binary.map fun claim =>
          { claim with terms := (c.claims.batched.bind (·.terms.head?)).toList } } }),
    ("the target of the recorded batched claim",
      withBatched fun claim => { claim with target := flipDigit claim.target 0 }),
    ("the value of the weights of the batched claim",
      withBatched fun claim => { claim with evaluation := flipDigit claim.evaluation 0 }),
    ("the weight of the last mask of the batched claim",
      withBatched fun claim =>
        { claim with maskWeights := flipDigit claim.maskWeights (claim.maskWeights.length - 1) }),
    ("the weight of the first column of the batched claim",
      withTerm fun term =>
        { term with columns :=
          { term.columns with entries := term.columns.entries.map (flipDigit · 0) } }),
    ("the number of the columns' weights of the batched claim",
      withTerm fun term =>
        { term with columns := { term.columns with length := term.columns.length + 1 } }),
    ("the number of the rows' weights of the batched claim",
      withTerm fun term =>
        { term with rows := { term.rows with length := term.rows.length + 1 } }),
    ("the last sample of the rows' weights of the batched claim",
      withTerm fun term =>
        { term with rows :=
          { term.rows with samples :=
            term.rows.samples.dropLast
              ++ (term.rows.samples.getLast?.map fun (index, value) =>
                (index, flipDigit value 0)).toList } }),
    ("the value of the rows' weights of the batched claim",
      withTerm fun term =>
        { term with rows := { term.rows with evaluation := flipDigit term.rows.evaluation 0 } }),
    ("the value of the rows' weights of the batched claim's last term",
      withLastTerm fun term =>
        { term with rows := { term.rows with evaluation := flipDigit term.rows.evaluation 0 } }),
    ("the first weight of a bound bit",
      withWeights fun weights => { weights with start := flipDigit weights.start 0 }),
    ("the number of the weights of the bound bits",
      withWeights fun weights => { weights with length := weights.length + 16 }),
    ("the point of the recorded values", { c with tablePoint := flipDigit c.tablePoint 0 })]

/-- Captures that the comparison of the ring switch has to refuse, for a run that the stage
accepted, each by what is changed in it: what `changedReducedCaptures` changes, one hexadecimal
digit of a part of the recorded packed claim, of the first and of the last of its weights in the
stream of BEEP's transcript, of the last byte of the ring switch's stream, and of the proof in
its mixer seed, in its binding values and in its last byte, the number of the weights, a stream
with a byte more, and the stages of a run that did not get to the opening. A weight of the
packed claim is 16 bytes of BEEP's stream, behind a frame of 9, after the header and the weights
of the pads. -/
def changedRingSwitchCaptures (c : Capture) : List (String × Capture) :=
  let withPacked (change : PackedClaim → PackedClaim) : Capture :=
    { c with claims := { c.claims with packed := c.claims.packed.map change } }
  let weightDigit (index : ℕ) : ℕ :=
    2 * (absorbedLength (c.beepHeader ((c.sampledLast? .ringSwitch).getD []))
      + 25 * (c.key.packedWords - c.key.dataWords + index) + 9)
  changedReducedCaptures c
    ++ [("the root of the recorded packed claim",
        withPacked fun claim => { claim with root := flipDigit claim.root 0 }),
      ("the context of the recorded packed claim",
        withPacked fun claim => { claim with context := flipDigit claim.context 0 }),
      ("the number of the weights of the recorded packed claim",
        withPacked fun claim => { claim with weights := claim.weights + 1 }),
      ("the target of the recorded packed claim",
        withPacked fun claim => { claim with target := flipDigit claim.target 0 }),
      ("the first weight of the packed claim, in BEEP's stream",
        withStreamDigit c .opening fun _ => weightDigit 0),
      ("the last weight of the packed claim, in BEEP's stream",
        withStreamDigit c .opening fun _ => weightDigit (c.key.dataWords - 1)),
      ("the last byte of the ring switch's stream",
        withStreamDigit c .ringSwitch fun stream => stream.length - 1),
      ("the length of the ring switch's stream, by a byte more,",
        { c with transcripts := c.transcripts.map fun t =>
          if t.domain = Context.ringSwitch.string then { t with stream := t.stream ++ "00" }
          else t }),
      ("the stages of the run, to one that did not get to the opening,",
        { c with stages := c.stages.dropLast }),
      ("the seed of the mixer, in the proof,", { c with proof := flipDigit c.proof 64 }),
      ("the binding values, in the proof,", { c with proof := flipDigit c.proof 128 }),
      ("the last byte of the proof", { c with proof := flipDigit c.proof (c.proof.length - 1) })]

/-- The answers of the binary circuit that are kept, with those of `asked` whose questions are
not among them. -/
def keepAnswers (kept asked : List RingSwitch.Answer) : List RingSwitch.Answer :=
  asked.foldl (fun kept answer =>
    if kept.any (·.query = answer.query) then kept else kept ++ [answer]) kept

/-- A capture whose transcripts each hashed one byte more. -/
def longerStream (c : Capture) : Capture :=
  { c with transcripts := c.transcripts.map fun t => { t with stream := t.stream ++ "00" } }

/-- Print whether a check holds, and return whether it failed. -/
def report (holds : Bool) (what : String) : IO Bool := do
  IO.println s!"{if holds then "ok" else "FAILED"}: {what}"
  return !holds

/-- Load the key file named on the command line and check it against the Recovery fixtures. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: lake env lean --run PQZcash/Hinoki/Fixtures/KeyCheck.lean PATH"
      return 2
  let bytes ← IO.FS.readBinFile path
  let some file := KeyFile.parse bytes
    | IO.eprintln s!"{path} is not a key file"
      return 1
  let some input := KeyInput.parse file.keyInput
    | IO.eprintln "the key digest's input does not parse"
      return 1
  let key ← match file.key with
    | .ok key => pure key
    | .error message =>
      IO.eprintln s!"the key does not parse: {message}"
      return 1
  let relation := key.relation
  IO.println s!"{path}: {bytes.size} bytes, of which the compiled circuit is \
    {file.circuitInput.size}"
  IO.println s!"domain {String.fromUTF8! input.domain}, grid of 2^{key.logRows} rows and \
    2^{key.logBits} bits, frame {hexOf input.frame}"
  IO.println s!"compiled circuit: {relation.bits} witness bits, {relation.slots.size} slots, \
    {relation.equations.size} equations, {relation.products.size} products, \
    {relation.publicCells.size} public cells, {relation.instanceColumns} instance columns, \
    {relation.bitProducts.size} bit products, {relation.selections.size} point selections"
  if let some binary := relation.binary then
    IO.println s!"binary circuit: {binary.bits} bits, {binary.gates} gates of which \
      {binary.products} have a product, {binary.derived} derived wires, {binary.additions} word \
      additions, {binary.bindings} bindings, in {binary.bytes.size} bytes"
  if let some layout := key.bitz? then
    IO.println s!"layouts: {relation.limbs} limbs in columns of {layout.columnBits} bits, \
      {relation.pallasLayout.words} Pallas masks, integer folds over {layout.activeColumns} \
      columns, {layout.endWord} words of witness and pads"
  if let some policy := key.policy? then
    IO.println s!"opening: {policy.dataWords} words of witness and masks in a message of \
      2^{policy.packedLog}, {policy.firstSecurity.queries} and \
      {policy.secondSecurity.queries} queries, {policy.viewCount} field elements disclosed"
  let mut failed := false
  failed := (← report (relation.encode == file.circuitInput)
    "the compiled circuit, written again, is the same bytes") || failed
  failed := (← report key.bindsCircuit
    s!"the compiled circuit hashes to the circuit digest {hexOf input.circuitDigest}") || failed
  let shape := Fixtures.Recovery.proofShape
  failed := (← report (key.proofShape? == some shape)
    s!"a proof has {shape.rounds} rounds, a Pallas stream of {shape.pallas} bytes, a BitZ \
      reduction stream of {shape.reduction}, and an opening stream of {shape.opening.fixed} \
      bytes and from {shape.opening.minHashes} to {shape.opening.maxHashes} hashes, as \
      PinnedKey.lean has it") || failed
  failed := (← report (relation.instanceColumns == Fixtures.Recovery.instanceColumns
      && relation.instanceRule == Fixtures.Recovery.instanceRule)
    "the public inputs are declared as PinnedKey.lean has them") || failed
  let mut known : Option Bitz.Known := none
  -- What the sixth stage takes from the key, the bytes of the opening stream that it reads, and
  -- what the runs so far asked of the binary circuit, with the answers.
  let some setup := key.ringSwitchSetup?
    | IO.eprintln "the key has no setup for the ring switch"
      return 1
  let some openingPrefix := key.openingPrefix?
    | IO.eprintln "the key has no layout"
      return 1
  let mut answers : List RingSwitch.Answer := []
  for (name, capture) in recoveryFixtures do
    failed := (← report (input.agrees capture.key && circuitAgrees relation capture
        && wordsAgree key capture)
      s!"{name}: the key, the compiled circuit and the words of this run") || failed
    failed := (← report (key.decodeProof? (unhex capture.proof)).isSome
      s!"{name}: its proof decodes for the key") || failed
    let checks := capture.openings.length
    failed := (← report ((key.policy?.map (openingsAgree · capture)) == some true)
      s!"{name}: its Merkle checks, {checks} of them, are over the policy's codewords") || failed
    if checks == 2 then
      failed := (← report (openingLengthAgrees shape capture)
        s!"{name}: its opening stream is as long as the two checks make it") || failed
    let takes := capture.publicInputs?.map relation.acceptsInstance
    let passed := !(capture.rejectedIn == some .publicInputs)
    failed := (← report (takes == some passed)
      s!"{name}: the compiled circuit {if passed then "takes" else "refuses"} its public \
        inputs") || failed
    failed := (← report (keyStartAgreesWith capture blake3Tables key)
      s!"{name}: the Lean verifier for the key, to its first proof of work, does what the run \
        did") || failed
    let pallas :=
      if capture.rejectedIn == some .pallasReduction then "refuses the run where the Rust did"
      else if capture.claims.bits.isSome then
        "has the run's transcript and claim, and the slots' weights of its bit sumcheck"
      else if capture.entered .pallasReduction then "has the run's transcript and claim"
      else "is not reached, as in the run"
    -- The verifier through its sixth stage, once: `Capture.ringSwitchRun`. Its fifth stage's
    -- part is `Capture.bitzRun` (`Capture.bitzRun_eq_map_ringSwitchRun`), its fourth stage's is
    -- `Capture.bitSumcheckRun` (`Capture.bitSumcheckRun_eq_map_bitzRun`), and the third's is
    -- `Capture.pallasRun` (`Capture.pallasRun_eq_map_bitSumcheckRun`). Runs that read the same
    -- reduction have the same claim, so the claim of an earlier run is taken where the layout,
    -- the inputs and the messages are the same, and so is what an earlier run asked of the
    -- binary circuit. That is still the verifier's run (`Capture.bitzRunUsing_claimOfWith`
    -- and `Capture.ringSwitchRunUsing_answerWith`, with `Capture.knownOf_bitzRun` and
    -- `Capture.askedOf_ringSwitchRun` for what is kept).
    let switched := capture.ringSwitchRunUsing (Bitz.claimOfWith known)
      (RingSwitch.Circuit.answerWith answers) blake3Tables key
    let reduced := switched.map fun result => result.map (·.through)
    if let some kept := Capture.knownOf key reduced then known := some kept
    let through := reduced.map fun result => result.map (·.through)
    -- `Capture.pallasAgreesWith`, in its two parts: the run is compared again below, with
    -- captures that are changed.
    let run := through.map fun result => result.map (·.pallas)
    failed := (← report (capture.pallasMatches relation run)
      s!"{name}: the masked Pallas reduction for the key {pallas}") || failed
    match run with
    | some (.ok _) =>
      for (what, changed) in changedCaptures capture do
        failed := (← report (!changed.pallasMatches relation run)
          s!"{name}: with {what} changed, the comparison fails") || failed
    | some (.error _) =>
      failed := (← report (!(longerStream capture).pallasMatches relation run)
        s!"{name}: with a byte more in the transcript's stream, the comparison fails") || failed
    | none => pure ()
    -- `Capture.bitSumcheckAgreesWith`, in its two parts, as above.
    let bits :=
      if capture.rejectedIn == some .bitSumcheck then "refuses the run where the Rust did"
      else if capture.entered .fp64Reduction then "has the run's transcript and claim"
      else "is not reached, as in the run"
    failed := (← report (capture.bitSumcheckMatches through)
      s!"{name}: the fp64 bit sumcheck for the key {bits}") || failed
    match through.bind (·.toOption) with
    | some reached =>
      match reached.bits with
      | .ok _ =>
        for (what, changed) in changedBitsCaptures capture do
          failed := (← report (!changed.bitSumcheckMatches through)
            s!"{name}: with {what} changed, the bit sumcheck's comparison fails") || failed
      | .error _ =>
        failed := (← report (!(longerStream capture).bitSumcheckMatches through)
          s!"{name}: with a byte more in the transcript's stream, the bit sumcheck's \
            comparison fails") || failed
    | none => pure ()
    -- `Capture.bitzAgreesWith`, in its two parts, as above.
    let bitz :=
      if capture.rejectedIn == some .fp64Reduction then "refuses the run where the Rust did"
      else if capture.entered .ringSwitch then "has the run's transcripts and claim"
      else "is not reached, as in the run"
    failed := (← report (capture.bitzMatches reduced)
      s!"{name}: the BitZ reduction for the key {bitz}") || failed
    match (reduced.bind (·.toOption)).bind (·.reduction) with
    | some (.ok _) =>
      for (what, changed) in changedBitzCaptures capture do
        failed := (← report (!changed.bitzMatches reduced)
          s!"{name}: with {what} changed, the BitZ reduction's comparison fails") || failed
    | some (.error _) =>
      failed := (← report (!(longerStream capture).bitzMatches reduced)
        s!"{name}: with a byte more in the transcripts' streams, the BitZ reduction's \
          comparison fails") || failed
    | none => pure ()
    -- `Capture.ringSwitchMatches`, with the values of the run's claims at the capture's point,
    -- which are computed once (`Capture.evaluated`) and compared with the changed captures too.
    let switch := switchOf switched
    answers := keepAnswers answers (askedOf switch)
    let values := capture.evaluated (RingSwitch.Circuit.answerWith answers) setup switch
    answers := keepAnswers answers values.asked
    let stage :=
      if capture.rejectedIn == some .ringSwitch then "refuse the run where the Rust did"
      else if capture.entered .opening then
        "have the run's transcript, its two claims and its packed claim"
      else "are not reached, as in the run"
    failed := (← report (capture.ringSwitchMatches shape openingPrefix switch values)
      s!"{name}: the binary circuit and the ring switch for the key {stage}") || failed
    match switch with
    | some (.ok _) =>
      for (what, changed) in changedRingSwitchCaptures capture do
        failed := (← report (!changed.ringSwitchMatches shape openingPrefix switch values)
          s!"{name}: with {what} changed, the ring switch's comparison fails") || failed
    | some (.error refusal) =>
      failed := (← report (!(longerStream capture).ringSwitchMatches shape openingPrefix switch
          values)
        s!"{name}: with a byte more in the transcripts' streams, the ring switch's comparison \
          fails") || failed
      failed := (← report (!{ capture with accepted := true }.ringSwitchMatches shape
          openingPrefix switch values)
        s!"{name}: recorded as a run that was accepted, the ring switch's comparison fails")
        || failed
      if refusal.reduced.isSome then
        for (what, changed) in changedReducedCaptures capture do
          failed := (← report (!changed.ringSwitchMatches shape openingPrefix switch values)
            s!"{name}: with {what} changed, the ring switch's comparison fails") || failed
      else
        failed := (← report (!{ capture with claims := { capture.claims with
            batched := capture.claims.arithmetic } }.ringSwitchMatches shape openingPrefix switch
              values)
          s!"{name}: with a batched claim that the run did not get to, the ring switch's \
            comparison fails") || failed
    | none => pure ()
  return if failed then 1 else 0

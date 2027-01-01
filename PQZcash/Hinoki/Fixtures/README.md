# Verifier-fingerprint fixtures

These are captures of Hinoki's Rust verifier, with the checks of the Lean model against them. A
capture is one run of `HinokiKey::verify` in Halo 2, recorded by its `unstable-hinoki-fingerprint`
tooling and exported as a Lean term of type `PQZcash.Hinoki.Capture`.
[`../Capture.lean`](../Capture.lean) says what a capture holds,
[`../Capture/Replay.lean`](../Capture/Replay.lean) defines the checks,
[`../Capture/Blake3.lean`](../Capture/Blake3.lean) the ones that compute BLAKE3,
[`../Capture/Proof.lean`](../Capture/Proof.lean) the one that decodes the proof, and
[`../Capture/Verifier.lean`](../Capture/Verifier.lean) the one that runs the Lean verifier.

## What a capture is

Ironwood's fixtures compare the multi-scalar multiplication that the Halo 2 verifier assembles.
Hinoki's verifier has no group elements, so it has none. It hashes, and the rest of what it does
is field arithmetic on what it hashed. Its fingerprint is therefore in two parts.

- **The hash log.** Every byte that each transcript fed to BLAKE3 and read back, the input, hash
  and decision of each proof of work, the rows, salts, siblings and node hashes of each Merkle
  check, and the seeds of the streams that BLAKE3 expanded.
- **The claims** that each stage handed to the next: the claim of the Pallas reduction, the
  terminal claim of the bit sumcheck, the sum claims of the opening, the packed claim that BEEP
  opens, and what BEEP derived at each level. The packed claim is the counterpart of the
  multi-scalar multiplication: one linear claim about the commitment, which the whole proof
  reduces to. The tables of the sum claims are too large to carry, about a megabyte each, so each
  is carried by its fingerprint: the evaluation of its multilinear extension at a fixed point,
  with a few of its entries, and all of them for a table of at most 256. Not every weight of a
  sum claim is in a table: the verifier evaluates the weights of the binary circuit only where the
  opening's sumcheck ends. So each sum claim also carries the evaluation of all its weights at
  the fixed point, over the whole witness grid.
- **The stages** that the run entered, in order. A rejected run ends in the stage that rejected
  it. A failed proof of work or Merkle check is in the hash log, but a failed equation leaves no
  record of its own, so the stage is where such a run stopped.

A capture also carries the proof bytes, the public inputs and what verification takes from the
key, so that the Lean side can derive from them instead of reading the log.

## Layout

| Path | Contents |
| --- | --- |
| `Recovery/PinnedKey.lean` | The digest of the Recovery key, which orchard pins, and the lengths that the key fixes for two streams of a proof. |
| `Recovery/Honest/` | The verifier's run on orchard's stored Recovery proof, which it accepts. |
| `Recovery/RejectedInstance/` | That proof on public inputs that the key does not take: the first limb of the anchor is `2^128`, above its declared 128 bits. The verifier rejects before it hashes anything. |
| `Recovery/RejectedWork/` | That proof with one bit of the nonce changed. The run ends at the first proof of work. |
| `Recovery/RejectedPallasReduction/` | That proof with one bit of the Pallas reduction's first message changed. The run ends at a proof of work of that reduction. |
| `Recovery/RejectedBitSumcheck/` | That proof with one bit of the bit sumcheck's first message changed. The run ends at a proof of work of that sumcheck. |
| `Recovery/RejectedFp64Reduction/` | That proof with one bit of the BitZ reduction's first message changed. The run ends at a proof of work of that reduction. |
| `Recovery/RejectedRingSwitch/` | That proof with one bit changed at the start of what the ring switch reads. The run ends at the ring switch's first proof of work. |
| `Recovery/RejectedEncoding/` | That proof with the top bit of the Pallas reduction's first field element set, so that the element is not canonical. The reduction refuses it as it decodes it, with no hash check failed. |
| `Recovery/RejectedRange/` | That proof with the top bit of the bit sumcheck's first column set, so that the column is out of range. The sumcheck refuses it before it absorbs anything, with no hash check failed. |
| `Recovery/RejectedTrace/` | That proof with the top bit changed in the first value of the ring switch's trace packing, so that its trace is one. The ring switch absorbs it and refuses it, with no hash check failed. |
| `Recovery/RejectedEquation/` | That proof with one bit of BEEP's final message changed. Every hash check passes, and the run ends at BEEP's check of the final message against its running claim, an equation. |
| `Recovery/RejectedOpening/` | That proof with one bit of its last salt changed. The run ends at the second Merkle check. |
| `MANIFEST.tsv` | The digest, generator, source and invocation of each generated file. |
| `PROVENANCE.md` | The pinned commits, and how to regenerate. |

Each directory of a capture has the generated `Fixture.lean`, a hand-written `Replay.lean` with
the checks, and a `TrustBoundary.lean` that accounts for the `native_decide` in them. Hinoki's
verifier stops at the first check that fails, so a rejected capture is a prefix of a run, and it
ends with the check that failed. Between them the rejected captures stop in every stage, so
each rule that ties a transcript or a claim to a stage is checked on a run that stops on either
side of it. Six of them stop at a proof of work or a Merkle check. The other five stop at a check
that hashes nothing: public inputs that the key does not take, a field element that is not
canonical, a column out of range, a trace that is not zero, and BEEP's equation on its final
message.

## What the checks show

For each capture:

- `capture_replays`. The model of `PQZcash/Hinoki/` follows the run. Each transcript of the model
  hashes exactly the bytes that the Rust hashed, in order. Each proof of work and each Merkle
  check hashes the same inputs, in the same order, and is decided the same way. This is where the
  framing of messages and samples, the order of the calls, the encoding of rows and the order of
  the nodes are compared with the Rust. Every string of the capture is hexadecimal, of the length
  that its field says.
- `capture_replaysBlake3`. The model follows the run with BLAKE3 itself. `capture_replays` reads
  the answer to each hash from the capture. Here [`../../Hash/Blake3.lean`](../../Hash/Blake3.lean)
  computes each answer, in the mode and under the context string that the model gives that hash.
  So the model has to arrive at every byte that a transcript sampled, at the digest and the
  decision of every proof of work, at the decision of every Merkle check, and at the binding
  weights. This is where the context strings and the modes of BLAKE3 are compared with the Rust.
  `capture_replays` stays beside it. It needs no BLAKE3, so it tells a failure of the framing or
  of the order of the calls from a failure of a hash, and the tests of `Negative.lean` that
  change the framing run against it.
- `capture_hashesAreBlake3`. The hashes that the capture records and that a replay does not read
  back are BLAKE3's as well: the hash of each proof of work, and of each leaf and each recorded
  node of a Merkle check, with a hash for every opened row. So are two uses of BLAKE3 that the
  model has no oracle for: the start of the mixer's stream, and the point of the table
  fingerprints.
- `capture_keyDigest`. The key digest is BLAKE3's hash of the key that the capture records: the
  domain, the circuit digest, the grid and the frame. The kernel checks it.
- `capture_proofDecodes`. The proof decodes by the layout of a proof in
  [`../Proof.lean`](../Proof.lean): the root, the mixer seed, the binding values, the nonce, the
  three streams behind their lengths, and the bit sumcheck with a round for each bit of an address
  in the grid. The proof has the shape that the Recovery key fixes, which `Recovery/PinnedKey.lean`
  gives: the Pallas stream and the BitZ reduction stream have the key's lengths, and the opening
  stream has one of the lengths that the key takes, which are its fixed bytes and a number of Merkle
  hashes within the key's bounds. So Lean decodes each proof as halo2's `from_bytes` did. Two
  theorems then say more of it, as of every proof that decodes. Its bytes are the encoding of the
  proof that they decode to (`Proof.decode?_eq_some_iff`). And what the other checks read at fixed
  offsets are that proof's parts (`Capture.readers_of_decodedProof?`).
- `capture_start`, for a run that got to its first proof of work. The start of the Lean verifier
  in [`../Verifier.lean`](../Verifier.lean) agrees with the run. It takes the run's key, public
  inputs and decoded proof, absorbs the header of the circuit transcript, and checks the proof of
  work on the proof's nonce, with BLAKE3 for the oracles. It decides as the Rust did. The
  transcript that it leaves has the bytes that the Rust had hashed, which for a refused proof of
  work is the transcript with the sampled seed. And its work hash takes the input that the run
  records. Here Lean computes what the transcript absorbs, where `capture_replays` follows the
  calls that the capture records. This fact is not run. It follows from `capture_replaysBlake3`,
  `capture_bindsStatement` and `capture_proofDecodes`
  (`Capture.startAgreesWith_of_replaysWith`), and from `capture_startReady`, which the kernel
  checks: the key's digest and frame have their lengths, the public inputs are canonical, and the
  header is shorter than `2^64` bytes.
- `capture_instance`. The verifier's check of the public inputs, which is its first stage, agrees
  with the run (`Relation.acceptsInstance` in [`../Relation.lean`](../Relation.lean)). What the
  Recovery key declares of its public inputs takes those of every run that got past that stage,
  and refuses those of the run that stopped there, whose first public input is `2^128` where an
  integer of 128 bits is declared. The kernel checks it, against the declaration that
  `Recovery/PinnedKey.lean` gives. The key check compares that declaration with the key.
- `capture_bindsStatement`. The circuit transcript starts with the header that Lean derives from
  the key, the public inputs and the proof: the domain, the circuit's digest, the row count, each
  column of public inputs behind its length, the root, and the parameters of the opening. That
  header is all that the transcript absorbs before its first challenge. Each transcript of the
  opening starts with the context that the one before it sampled last, and the two reductions
  with the proof's commitment, the key's grid and parameters, and their tags. After that header
  the BitZ reduction absorbs the first message of its part of the proof, and the ring switch that
  whole part. The mixer and the binding weights expand the seeds that the proof and the ring
  switch give. The Merkle checks are against the roots and at the positions of the levels' claims.
- `capture_stagesAgree`. The transcripts are the verifier's, each once and in its order. They and
  the claims are those of the stages that the run entered, and a failed proof of work or Merkle
  check is in the stage that the run stopped in. A run with the claim of a level has the mixer's
  stream and the transcript of the witness binding, and an accepted run has a level and the Merkle
  check of every level. So an accepted capture cannot pass the other checks by lacking a part
  that they would check.
- `capture_tablesAgree`. Every table of a sum claim has a weight for each row or each column of
  the key's grid, and a table carried in full evaluates to its fingerprint. The arithmetic claim
  holds all its weights in tables, and its evaluation is that of its terms: for each term, the
  fingerprint of the row table times the evaluation of the column table at the rest of the point.
  That product is the evaluation of the term's weights over the grid
  (`Polynomial.multilinear_grid`), and the evaluation is additive over the terms
  (`Polynomial.multilinear_zipWith_add`). This checks the conventions of the fingerprint and of
  the evaluation against the Rust now, before a Lean verifier relies on them.
- `capture_batchAgrees`, for a run that got to the batched claim. The batched claim is the
  arithmetic claim plus the binary one, scaled by the challenge that the ring switch sampled after
  it absorbed their two targets: in the target, the evaluation and the mask weights. The binary
  claim has no table, so the batched claim has the terms of the arithmetic one.
- `capture_refused`, for a run that stops at a value which the verifier refuses without a hash.
  Lean reads the value from the capture and shows that it breaks the verifier's rule: the public
  input is `2^128`, the element is not below the modulus of the Pallas base field, the column is
  not below `2^63`, or the trace is one.
  `capture_canonical`, `capture_inRange` and `capture_traceZero` show the opposite of the
  accepted run: there the same element is canonical, the same column is in range, and all
  128 values of the trace packing have trace zero.
- `capture_key`. The run is of the key whose digest orchard pins.
- `Negative.lean`. A capture changed in one place fails the check that covers that place, so the
  checks do not hold of every capture. A changed absorbed byte replays against the capture's own
  answers and not against BLAKE3, and the replay against BLAKE3 fails under another context
  string. What decoding refuses is not tested here, since every captured proof decodes:
  [`../Proof.lean`](../Proof.lean) tests it on a small proof, in the kernel.

## What they do not show

- **Nothing is proved about BLAKE3.** The Lean BLAKE3 is tested: against known answers, and
  against the hashes of these runs. It is not proved to agree with the `blake3` crate on any other
  input, and the statements about the model are about random oracles and not about it. The
  `blake3` crate has an implementation for each of several processors, and the captures exercise
  the ones that the machine that made them and CI's runner select. On the Rust side, the exporter
  refuses a capture unless the `blake3` crate reproduces every recorded hash from the recorded
  inputs.
- **The circuit digest is recomputed outside the build.** It is the hash of the compiled circuit,
  292 MB, which a capture does not hold. The key check hashes the compiled circuit of the
  generated key with the Lean BLAKE3, and compares the result with the digest: see "The key"
  below.
- **There is no Lean verifier yet.** The claims are carried for it, and nothing rederives them.
  The same holds for the query positions and for the mixer of the opening's mask. A Lean verifier
  that derives a table of a sum claim compares the fingerprint of its own at the fixture's point,
  and one that derives the weights of the binary circuit compares their evaluation with the binary
  claim's. Until then that evaluation is tied only to the batched claim's, and the fingerprint of
  a row table only to the evaluation of its claim: the fixture has no entries to check either
  against. The key check has the Lean verifier for the Recovery key derive both: see "The key"
  below.
  Two different tables of `2^n` entries have the same fingerprint at no more than an `n / 2^128`
  fraction of the points (`Capture.fingerprint_agreement_prob_le`, which rests on
  `Polynomial.multilinear_eq_eval`: a fingerprint is the evaluation of the table's multilinear
  extension). The fixture's point is not random: it is the expansion of a constant, the same for
  every fixture. So the comparison guards against a mistake in a derived table, and is no bound
  against tables chosen to agree at that point.
- **What comes from the key is checked outside the build.** The key is too large to commit, so
  no theorem here is about it. The key check reads it when CI has generated it, derives its
  layouts, and compares them with the fixtures and with the values that
  `Recovery/PinnedKey.lean` gives the theorems: see "The key" below. The layouts are an
  implementation's numbers, and nothing is proved of them. They are compared with the
  implementation: halo2's own functions recompute them on a grid of parameters, and they are
  tested against the Rust's unit tests of the opening's parameters and against what the recorded
  runs have.
- **The proof is decoded only to its frame.** The three streams stay bytes. Of the Pallas stream
  the checks read the first field element, the BitZ reduction stream they take whole, and of the
  opening stream only the length is read. The bit sumcheck is decoded, and no theorem of a
  fixture reads its rounds or its columns after the first: the key check does, when it runs the
  bit sumcheck.
- **The Lean verifier is run by the key check, and by no theorem of a fixture.** The masked
  Pallas reduction, the bit sumcheck, the BitZ reduction, the ring switch and the BEEP opening
  need the key, so no theorem of a fixture is about them. The key check runs them as one run of
  the verifier on the bytes of each proof (`Key.beepOfBytes`), and each stage takes what the
  stage before it left: nothing that a stage needs is read from the run. The binary circuit of
  a key is kept as its bytes, which are hashed. Its wires are read and checked to name a bit or
  a derived wire of the circuit, and they are not kept: the sixth stage reads them from the
  bytes again.
- A capture is one run. The checks are about that run, and are not a proof about the verifier.

## What the proofs trust

The facts about the stages of a run and about its key digest are proved by `decide`, which the
kernel evaluates: `capture_stagesAgree`, `capture_stages`, `capture_finalMessage`,
`capture_keyDigest`, `capture_startReady`, `capture_instance`, and the tests of `stagesAgree` in
`Negative.lean`.
`capture_start` is derived from other facts of its fixture, and runs nothing. The other tests of
`Negative.lean` are `#guard`s: Lean evaluates each when it builds the file, and no theorem comes of
it. Every other check of a capture is proved by `native_decide`. Lean compiles the check and runs
it, so such a proof trusts the compiler and the compiled code as well as the kernel. Each
`TrustBoundary.lean` names the theorems of its directory, with `+native` on the ones that rest on
such a proof, and its build fails if a theorem that it names does so without that. For each
`native_decide`:

- **`decide` does not close it.** These checks decode the strings of a capture, megabytes of
  hexadecimal for a full run, and replay the transcripts over the bytes. The kernel evaluates
  that by unfolding definitions, and it has no arrays, so it reads each digit of a string by
  walking a list. On the smallest capture, whose run hashes nothing, `decide` fails on
  `WellFormed` alone, and so on the replays and on `hashesAreBlake3`, which ask for it first, and
  it fails on `bindsStatement` and on `proofDecodes`. The kernel stops with `deep recursion`
  within about a minute, at several gigabytes: the longest string of that capture is the 61,806
  bytes of the proof in hexadecimal. It stops in the same way when it is asked for the first
  bytes of that string alone. With the limit on recursion raised, it had no result on `WellFormed`
  after five minutes. A full run also takes more than 15,000 compressions of BLAKE3,
  and the kernel takes a noticeable fraction of a second for one. What reads only short strings,
  the kernel does check: the key digest, and the known answers of `PQZcash/Hash/Blake3.lean`.
- **It does not follow from other lemmas.** Each is a fact about the bytes of one capture. A part of
  `capture_replaysBlake3` does follow. A transcript hashes all that it has absorbed for each
  challenge, so the replay against BLAKE3 hashes every prefix of each stream, hundreds of
  megabytes for the accepted run. `Capture.replaysBlake3_eq` turns it into the same replay with
  the work of each stream shared between its prefixes (`Hash.Blake3.Prefixes.root_eq`), and
  `native_decide` evaluates only that. So does all of `capture_proofDecodes` but that the proof
  decodes. That its bytes are the encoding of what they decode to, and that the other checks read
  its parts, are theorems about every proof, and `native_decide` evaluates only the decoding.
  And all of `capture_start` follows: the replay has a transcript at the first proof of work
  whose bytes are the first bytes of the stream, the stream starts with the header that the
  verifier absorbs, and a valid transcript is determined by its bytes. So what the replay checks
  of that proof of work holds of the verifier's start, and `native_decide` runs nothing for it.
- **It is one fact.** A theorem proved by `native_decide` states one equation, and no conjunction.
- **It is a closed fact about fixed data.** The capture is a file in this directory, and the fact
  is one that any implementation of BLAKE3, of the transcript's framing and of the checks can
  test again.

## The key

A Lean verifier needs the key, and the Recovery key is the compiled circuit, 292 MB. The fixtures
carry its digests, and the key is generated, not committed:
`scripts/regenerate-fingerprint-fixtures.sh --key PATH` writes it, and
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` loads it in Lean. That program reads the whole compiled
circuit ([`../Relation/Bytes.lean`](../Relation/Bytes.lean)) into a key
([`../Key.lean`](../Key.lean)), derives the layouts that key generation derives
([`../Layout.lean`](../Layout.lean), [`../Beep/Policy.lean`](../Beep/Policy.lean)), and checks:

- that the file is the key of every fixture, and that the compiled circuit, written again, is the
  same bytes;
- that the key's grid and frame are the ones that the layouts give for its compiled circuit, as
  for a key that key generation builds;
- the values that `Recovery/PinnedKey.lean` gives the theorems: the shape of a proof, and what
  the key declares of its public inputs;
- that the key meets the conditions that the soundness lemmas take of a key
  (`Key.soundnessConditions`,
  [`../Soundness/KeyConditions/Checks.lean`](../Soundness/KeyConditions/Checks.lean)): every
  product has a form, the first equation of each query of a point selection is even, and every
  bit of every slot is one that the bit sumcheck counts. The reader of a compiled circuit
  checks none of the three;
- that the key has the numbers that the bound on the verifier's soundness error is evaluated at
  (`Composition.Recovery.hasCounts`,
  [`../Soundness/Bound/KeyNumbers.lean`](../Soundness/Bound/KeyNumbers.lean)): its equations,
  the rounds and the degree of its gate sumcheck, the products that are left and the sum of the
  gate degrees, its grid, the gates and the products of its binary circuit, which is placed
  apart, and the policy of its opening. A key with these numbers has the counts of the bound
  ([`../Soundness/Bound/Recovery.lean`](../Soundness/Bound/Recovery.lean));
- that the compiled circuit fits every fixture, in its instance columns, its witness bits and its
  flag for compact proofs of work, and that the key derives the two numbers of words that the
  Rust exporter writes in each fixture's key;
- that the proof of every fixture decodes for the key;
- that the Merkle checks of each run are over the codewords of the key's policy, with its numbers
  of queries, and that the opening stream of a run that made both checks is as long as the
  layouts and the two checks make it, to the byte;
- that the compiled circuit takes the public inputs of each run that got past the first stage of
  the verifier, and refuses those of the run that stopped there;
- that the compiled circuit hashes to the circuit digest that the key and every fixture carry
  (`Key.bindsCircuit`), with the Lean BLAKE3 over all 292 MB;
- that the Lean verifier for the key, to its first proof of work, does what each run did:
  `Key.startOfBytes` decodes the proof for the key, checks the public inputs, and starts the
  circuit transcript, with BLAKE3 for the oracles (`Capture.keyStartAgreesWith`);
- that the masked Pallas reduction for the key does what each run did
  ([`../Pallas.lean`](../Pallas.lean), `Capture.pallasAgreesWith`): `Key.pallasOfBytes` runs the
  verifier on the bytes of the proof, through that stage. On the eight runs that got past it, its
  transcript has the bytes that the run hashed, and its claim is the recorded one: the constant,
  and each of the 143 weights of the pads. It refuses the two runs that the Rust refused in that
  stage, one for a proof of work and one for a message that is not canonical, each with a
  transcript that has all the bytes of that run's. The reduction also leaves a weight for each
  witness slot, which no run records. The six runs that got through the bit sumcheck record the
  claim that it ended with, and the weights are the ones that this claim is about
  ([`../BitWeights.lean`](../BitWeights.lean), `Capture.slotWeightsAgree`);
- that this comparison fails on a capture with one digit changed in something that it reads: the
  constant of the recorded claim, the weight of a pad, the transcript's stream, and the value of
  the bit sumcheck's weights. For the two runs that were refused, it fails on a stream that goes
  on after the refusal;
- that the fp64 bit sumcheck for the key does what each run did
  ([`../BitSumcheck.lean`](../BitSumcheck.lean), `Capture.bitSumcheckAgreesWith`):
  `Key.bitSumcheckOfBytes` runs the verifier on the bytes of the proof, through that stage. On
  the six runs that got past it, its transcript has the bytes that the run hashed, up to the
  sample that the next stage starts with, and its claim is the recorded one in each of its five
  parts: the point of 22 coordinates, the value, the weight, and the weights of the 44
  coefficients and of the 25 columns. It refuses the two runs that the Rust refused in that
  stage, one for a column that is out of range and one for a proof of work, each with a
  transcript that has all the bytes of that run's;
- that this comparison fails as well on a capture with one digit changed in each part of the
  recorded claim, in the last byte that the stage hashed, or with a byte more in the stream;
- that the BitZ reduction for the key does what each run did
  ([`../Bitz.lean`](../Bitz.lean), [`../Bitz/Claim.lean`](../Bitz/Claim.lean),
  `Capture.bitzAgreesWith`): `Key.bitzOfBytes` runs the verifier on the bytes of the proof,
  through that stage. On the five runs that got past it, the circuit transcript with the sampled
  context and the reduction's own transcript have the bytes that the run hashed, all of them,
  and the claim is the recorded one: the target, the weight of each of the 646 mask words, the
  weight of each column of its three terms, and the weights of the rows at the recorded samples
  and by their recorded value at a point. It refuses the run that the Rust refused in that
  stage, for a proof of work, with transcripts that have all the bytes of that run's. The five
  runs read the same reduction, so the key check computes the claim once and takes it for the
  others, which is still the verifier's run (`Capture.bitzRunUsing_claimOfWith`). The pads of
  the Recovery key lie in columns that no integer fold is over, so the runs do not test the
  weights that the claim takes away from the pads: a small case in
  [`../Bitz/Claim.lean`](../Bitz/Claim.lean) does;
- that this comparison fails on a capture with one digit changed in the target, in the weight of
  a mask, of a column or of a row, in the value of the rows' weights of the first term or of the
  last, or in the last byte of the reduction's stream, with one more in the number of the rows'
  weights, or with a byte more in that stream;
- that the binary circuit and the ring switch for the key do what each run did
  ([`../RingSwitch.lean`](../RingSwitch.lean),
  [`../RingSwitch/Claim.lean`](../RingSwitch/Claim.lean), `Capture.ringSwitchMatches`):
  `Key.ringSwitchOfBytes` runs the verifier on the bytes of the proof, through that stage. On
  the three runs that got past it, the stage's transcript has the bytes that the run hashed, all
  of them. The claim of the binary circuit and the batched claim are the recorded ones: the
  target, the weight of each of the 693 masks, the terms as for the BitZ reduction, and the
  value of all the claim's weights at the fixture's point, which is a pass over the
  1,049,872 gates of the binary circuit
  ([`../RingSwitch/Circuit.lean`](../RingSwitch/Circuit.lean)). The weights of the 16,732 bound
  bits start as the recorded stream does. The packed claim is the recorded one: the root, the
  context and the target, and each of its 30,231 weights, which the run's BEEP transcript
  absorbed. And the stage leaves the bytes of the opening stream after the 3,584 that the
  layouts say it reads. It refuses the two runs that the Rust refused in that stage: one for a
  proof of work, and one for a value whose trace is not zero, with the two claims that the stage
  had by then. Four runs ask the same of the binary circuit, so the key check passes over it
  three times in all: for the constant of its claim, and for the value of its weights at the
  point where the opening's sumcheck ends and at the fixture's point. That is still the
  verifier's run (`Capture.ringSwitchRunUsing_answerWith`). A key without a binary circuit, a
  circuit that is not placed apart from the arithmetic witness, and a circuit whose bits are not
  all in the witness grid are tested on small cases only, in
  [`../RingSwitch/Claim.lean`](../RingSwitch/Claim.lean);
- that this comparison fails on a capture with one digit changed in the target, in the value of
  the weights or in the weight of the last mask of either claim, in the weight of a column, in a
  sample or in the value of the rows' weights of the batched claim, in the first weight of a
  bound bit, in the fixture's point, in the root, the context or the target of the packed claim,
  in the first or the last of its weights in BEEP's stream, in the last byte of the ring
  switch's stream, or in the mixer seed, the binding values or the last byte of the proof. It
  fails too with a term more in the claim of the binary circuit, with one more in a number of
  weights that it compares, with a byte more in the ring switch's stream, and on a capture
  whose stages say that the run did not get past the stage, or that it was accepted where the
  stage refused. It fails as well on a capture that leaves out a part that the stage has: the
  weights of a term's columns, the stream of the binding weights, either claim, or the packed
  claim. So it does with a start of that stream that is no hexadecimal, with a claim or binding
  weights recorded that a refused stage did not get to, with stages that say that the run got
  to the stage where the verifier did not, and with a value less of the rows' weights than the
  batched claim has terms;
- that the BEEP opening for the key does what each run did
  ([`../Beep/Opening.lean`](../Beep/Opening.lean), `Capture.beepMatches` in
  [`../Capture/Beep.lean`](../Capture/Beep.lean)): `Key.beepOfBytes` runs the verifier on the bytes
  of the proof, through its last stage. So the opening is of the packed claim that the ring switch
  computed, on the bytes of the proof's opening stream after the 3,584 that the stages before it
  read, and nothing of the claim is read from the run. On the accepted run it accepts. Its
  transcript and the transcript of the witness binding have the bytes that the run hashed, all
  883,411 and all 164 of them. The first 2,048 weights that the opening's transcript absorbs are the
  weights of the mask's pads, which the Lean mixer derives from the proof's seed, and the last
  30,231 are the weights of the data words, which the ring switch computed. The claims of the two
  levels are the recorded ones: the root, the challenges of the folds, the running claim, and the 37
  and the 28 positions of the queries. The two Merkle checks are the recorded ones: every field
  element of the opened rows, with the lane of each of the second level's rows that the verifier
  reconstructs, the salts, the siblings, and the decision. It refuses the two runs that the Rust
  refused in that stage, with transcripts that have all the bytes of that run's and with the levels
  and the Merkle checks that the run got to: one at its test of the final message, after one level,
  and one at the second Merkle check. On the nine runs that stopped before the opening, the verifier
  does not get to it either. The run is the one whose sixth stage is compared above
  (`Capture.ringSwitchRun_eq_map_beepRun`), and it is still the verifier's run
  (`Capture.beepRunUsing_answerWith`). The oracles are BLAKE3, computed with the work of each
  recorded stream shared between its prefixes (`Capture.sharingTables_eq`);
- that this comparison fails on a capture with one digit changed in the weight of the first pad,
  in the last byte of the opening's stream or of the stream of the witness binding, in the root,
  the last fold challenge or the claim of the last level, or in the root, the rows, the salts or
  the siblings of the last Merkle check. It fails as well with a byte more in the opening's
  stream, with another position in the last level or in the last Merkle check, with another
  number of leaves or another width of a row, with a level or a Merkle check less, with the
  decision of the last Merkle check or of the run changed, and without the opening's
  transcript. For a run that was refused, it fails as well with a refused proof of work
  recorded where the run has none, so the kind of the refusal is compared. For a run that
  stopped before the opening, it fails on a capture that says that the run got to it;
- that the opening depends on what the ring switch leaves it: with one bit changed in the root,
  the seed of the mixer, the binding evaluations or the context of the packed claim of the
  accepted run, with one more in its target or in the weight of its last data word, or without
  the first of the bytes that the ring switch left, the opening for the key is refused at a
  proof of work. Its transcript has absorbed the claim by then, and the nonce of the proof is
  for another transcript;
- that the verifier for the key accepts the proof of the accepted run, and refuses the proofs
  of the eleven others (`Key.verify`, by `Capture.accepted_beepRun`).

So `capture_proofDecodes`, which decodes each proof at the pinned shape, is about the shape that
the key fixes, and `capture_instance`, which the kernel checks for each fixture against the
pinned declaration, is about the key's own declaration. And the last check has a reason in the
build: `Capture.keyStartAgreesWith_of_agrees` derives it from a fixture's facts, for any key with
the fixture's header and with the pinned shape and declaration.

`capture_keyDigest` checks the key digest of each fixture against the key that the fixture
records, in the kernel, and the key check compares that key with the file's. So the file is tied
to both digests of a fixture. See [`PROVENANCE.md`](PROVENANCE.md).

For what `Relation.encode` writes, the reader of the compiled circuit is not trusted to be
right: `Relation.parse` writes what it has read again and refuses another string of bytes, so
what it returns encodes to the bytes that were hashed (`Relation.encode_of_parse`). The eight
counts of the binary circuit are not written. The reader counts them a second time, in the bytes
of the binary circuit read alone, and refuses a circuit whose counts differ
(`Relation.binary_of_parse`), so the bytes fix the counts. That is not a test that the reader
counts what halo2 counts.

### The layouts against halo2

The layouts and the parameters of the opening follow halo2's key generation by reading it, and
the specification has no formula for them. `scripts/check-layouts-against-halo2.py` compares
them with halo2 itself. It cuts halo2's functions by name from the source at the pinned commit,
unchanged but for their visibility, compiles them, and has them recompute every case that
`PQZcash/Hinoki/Fixtures/LayoutCases.lean` prints: 144,000 of the layouts and 112,896 of the
opening's policy, on grids that go past the ranges that key generation takes. CI runs it after
the key check.

## Regenerating

`scripts/regenerate-fingerprint-fixtures.sh` regenerates every capture from the pinned orchard
and Halo 2 commits and compares them with the committed files byte for byte. CI runs it
(`.github/workflows/fixtures.yml`). See [`PROVENANCE.md`](PROVENANCE.md).

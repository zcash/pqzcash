# The transcript of the byte prover: what the games must hash

A byte prover is to be written in this library and `Matches` proved for it at the key switch
authorization ([the plan](relation-ast.md), §9). `Matches` asks for equal bytes on every
oracle table on which the model attempt succeeds. On a table that is not BLAKE2s, two
programs that hash different strings get different challenges. So `Matches` can hold only if
the games of the model and the byte prover ask the transcript oracle at the same points.
This note says what that equality is, as a statement, and what each half of the work owes
it. `Matches` is proved for no byte prover, and no byte prover is written. What exists is
the script and its run ([TranscriptScript](../TranscriptScript.lean)) and the first cases
of the statement (G) below, for two kinds of step on a segment of one chain
([TranscriptScriptChain](../TranscriptScriptChain.lean)). The names of declarations that do
not exist yet are proposals, and are marked so.

## The rule

The byte prover absorbs and samples what the Rust prover does, in its order. The games of
the model must hash exactly these strings, at every place, for every table. "Exactly" is
byte equality of every absorbed string and the same kind and length of every sample; the
measurement of kinds and lengths on captures is evidence for the list and is not the
contract.

## The byte prover has a transcript of its own

The byte prover does not take its transcript from the layout of the model. It is a program
in the order of the Rust that holds transcript states and calls the operations of the Rust
on them. It does not mention a layout, a schedule, a step or a chain of the model. So that
the games hash what it hashes is a theorem with content, and it is half of `Matches`.

The transcript states and the operations are those of
[Blake2sTranscript](../Blake2sTranscript.lean), which were written from
`transcript/mod.rs` of the Rust and ask the oracle where the Rust calls BLAKE2s:

| The Rust | Here | State |
| --- | --- | --- |
| `with_domain` | `Transcript.new` | exists |
| `absorb_slice`; `absorb_field_vector` is one frame of the concatenation | `Transcript.absorb` | exists |
| `fill_sampling_bytes` | `Transcript.sample` | exists |
| `digest` | `Transcript.digest`, a query at `Transcript.digestQuery` | exists |
| `grind`, the search of the reduction, the ring switch and the opening | `Transcript.grind`: the first nonce below a cap that passes the test of `Transcript.checkWork` | exists |
| `grind` of `proof/reductions/sumcheck.rs`, the search of the circuit proof | `Transcript.circuitGrind`: one sample of 32 bytes, then the first nonce below a cap that passes the test of `Transcript.checkCircuitWork` | exists |
| `Fq2::sample`, `prime_fingerprints::sample` | loops over `Transcript.sample`, with a cap | to write |

The cap of a search or of a loop is an argument, and the Rust has none; see
[the caps](#the-caps-a-difference-of-their-own) below.

The transcript of the specification cannot be used for this
(`Spec.TranscriptReplay.State`, READ): its `update` and `digest` call the BLAKE2s
compression function directly, the hash is not a parameter and does not factor through one
function of the message, and the state is driven by the frames of a recorded run
(`replay`, `OpeningWork.checkSites`). What is taken from it is constants: the tags and the
sizes of a frame, the domain labels, the label of the work hash, the test of a prime
(`OpeningWork.prime64`).

That the operations here, at the table of the concrete BLAKE2s, are the transcript of the
Rust is tested, not proved. The table is `blake2sTable` ([Blake2sTable](../Blake2sTable.lean)):
each query is answered by the call that `blake2sCall` says it stands for, computed by the
BLAKE2s of the specification. The test is `hinoki-transcript --key KEY --run RUN`
([Check/Transcript](../../TraceRefinement/Check/Transcript.lean)), an executable of its own
that CI does not build (`lake build hinoki-transcript`). It replays the five
transcripts of the prover of a capture through `Script.runAt blake2sTable`: the recorded
absorbs, every sample at its recorded length with its bytes compared, and every search
(`Script.circuitWork` in the circuit transcript, `Script.work` at the sites and bits that
`Spec.checkWork` locates elsewhere) with the cap one past the recorded nonce and the nonce
that it finds compared. It also takes the digest of the reduction transcript
(`Script.digest`) and looks for it among the strings that the ring switch absorbs. On the
captures of both keys at common `2e9acf38a` it found no difference:

| Key | Events | Samples | Searches | Differences |
| --- | --- | --- | --- | --- |
| KS | 1,923 | 842 | 338 | 0 |
| JS2 | 2,201 | 852 | 399 | 0 |

This is a test on two runs: it says nothing about another run, and it does not replay the
leaves, the nodes or the salts of the table. A proof that `Spec.TranscriptReplay` and these
operations agree at the table is not planned unless the test is judged not enough.

## The equality, as a statement

A **script** is the neutral object at which the two halves meet
([TranscriptScript](../TranscriptScript.lean), which imports `Blake2sTranscript` and
nothing of the games or of the specification). `Script α` is a program over one transcript
state: it returns a value, or does one operation and goes on as a function of its answer.
The operations are an absorbed string, a sample of `n` bytes, a digest, and a search of one
of the two formats with its cap. So a loop whose length depends on the samples is a script
like any other. `Script.runAt O` runs a script on a transcript state at a table `O` with
the operations above and returns the value and the state, or nothing if a search found no
nonce below its cap. `Script.runAt_bind` is the run of two scripts in sequence.

The equality of the queries is three statements. `rustScript k` is a proposal: the script
of chain `k` of the byte prover, one for each of the five chains, at a statement, a witness
and coins.

* **(P), of the byte prover.** On every table `O`, the transcript of chain `k` of the byte
  prover is the state of `Script.runAt O (rustScript k)`. To be proved by unfolding the
  program, stage by stage. Not started.
* **(G), of the games.** On every table `O`, each step of the schedule of a chain of the
  model is one operation of the transcript: the blocks that the step reads are the answers
  that the operation gets at `O`, and the entries that the step adds to the chain are
  those that the operation adds to the transcript. The state of the chain before the step
  is the state of the transcript before the operation, after the messages of the framer at
  the first round of the step, which are absorbed strings. Along a schedule these compose
  by `Script.runAt_bind` into: the chain after the blocks of a stage is the transcript
  after the script made of the operations of its steps, with the framer's messages
  between them. This is a statement about the chain machine alone. The cases that exist
  are below; the composition along a schedule, the headers and the gates of the chains are
  not started.
* **(E), of the values.** At the concrete framers, headers and serializers, the script of
  the steps of the model and `rustScript k` are the same script: the strings of the framer
  are the strings that the Rust absorbs, and the values of the model are the casts of the
  values of the specification (`clearOf_readGates_of_plain` is the first), so the
  serializer of the model at such a value gives the bytes of the Rust. Not started.

An earlier form of this note stated (G) through one script `L.script k` read off the whole
layout. The form above is the one that the first cases have: one lemma for each kind of
step, at a state of the chain, with the framer as a function of the round.

**The cases of (G) that are proved** (`TranscriptScriptChain.lean`), for a list of blocks
in which each block of a round of ONE chain is the answer of the table to the query of that
chain (`WStage.Answered`, a hypothesis), and a chain that is at the start of a step of its
own after `r` blocks, inside its gate. A stage has several chains one after the other, each
with its context, its gate and its header, so the hypothesis names the rounds of the chain
(a predicate `inC` on the number of steps left) and says nothing of the other blocks:

| Step of the model | Operation | Theorem |
| --- | --- | --- |
| `coin 2`, a sample of at most 32 bytes | `Transcript.sample n` | `WStage.sample_of_coin` |
| `coin 2` and then `coin 0` with block 1 of the same stream, 33 to 64 bytes | `Transcript.sample n` | `WStage.sample_of_coin_two` |
| `work 2 ok cap` of the circuit format, `ok` the test of the circuit proof | `Transcript.circuitGrind` with the cap `cap` | `WStage.circuitGrind_of_work` |
| a search of the circuit format and then a sample of at most 32 bytes | the script `absorbAll; circuitWork cap; absorbAll; sample n` | `WStage.round_of_work_coin` |

The last row is the shape of one round of the Pallas gate sumcheck. It is not a round of
the bit sumcheck of the circuit proof over the extension of Fp64: there the Rust takes the
challenge with `Fq2::sample`, a rejection loop, which is not an operation of the script.
The hypotheses that the blocks of a step were read, and that an answer of a search passed
below the cap, follow when the schedule after all the blocks is not dead and has fewer
steps left (`wrun_coin_blocks`, `wrun_work_blocks`). That file does not derive
`WStage.Answered` from a run of the model. No case exists for a search of the format of
`grind`, a sample of more than 64 bytes, or a step outside its gate, and no lemma covers a
search that reached its cap: the schedule of the model is then dead and
`Transcript.circuitGrind` returns `none`, and nothing relates the two.

**(G) derived from a run of the model, for the circuit chain at the key switch**
([TranscriptScriptSegment](../TranscriptScriptSegment.lean),
[ComposedFirstUpperScript](../../TraceRefinement/Internal/ComposedFirstUpperScript.lean)).
The hypotheses of the cases are derived from a successful run of the model attempt of the
games in the order of the Rust, on one table, and the cases are composed:

* `WorkChainLayout.answered_q₁`: the prover of the games asks, at each round of the first
  stage, the query `q₁` of the layout at its messages so far. From this, the blocks of the
  stage are `Answered` in every chain, with the context, the gate and the header of that
  chain. The layout must be valid.
* `wrun_reach`, `crunH_snd_of_gate_false`: a run that is not dead and got past a step was
  at its start, and a chain has no steps before its gate opens.
* `coins_of_stage_end`, `wrun_past_of_coins`: a first stage that its stop rule let run and
  that ended in order read all its coins, so it is past every step before a `coin` step.
* `Recovery.Seg`, `Recovery.segScript`, `Recovery.Seg.run`: a segment is a list of sites
  of the three covered kinds; its script absorbs what the framer gives and does the
  operation of each site; and the run of the script on the table is the segment of the
  chain, by the cases above and `Script.runAt_bind`.
* `keySwitchKeyFirstUpperEncAttempt_circuit_script`: on every table on which the attempt
  runs its three stages (`Fixed.Steps`), for every first part of the sites of the circuit
  chain that is a segment, the script of the part, run on that table from the transcript of
  the circuit chain with its header, does not fail, and its transcript is the header with
  the steps that the blocks of the first stage give the chain over the part. The test of
  a search is `circuitWorkOk` and its cap the cap `2 ^ 10 * 128` of the model. All 119
  sites of the circuit chain at the key switch are a segment
  (`keySwitchKeyUpperSites_circuit_seg`); the first 53 are the Pallas stage
  (`keySwitchPallasSites`).

What this does not say. The script absorbs what the framer of the layout gives at each
round, at the messages of the model prover, from the header that the layout gives the
chain: that these are the strings of the Rust is (E), not started. The model samples a
challenge of the bit sumcheck over the extension of Fp64 as 16 bytes where the Rust has a
rejection loop, so for the last 66 sites the statement is about the model only. Nothing is
said on a table on which the attempt does not run its three stages. The other four chains
of the first stage need one more case, a search of the format of `grind`: at the key
switch their sites are samples of at most 32 bytes and such searches, and no longer
sample. The second and the third stage are not covered, and they differ in kind: a stage
there ends at its stop rule before its schedule does (the loop of the positions), so the
statement cannot be "the run got past the segment".

From the three, both programs ask the oracle at the same points on every table, so they
get the same answers, and the bytes agree. (G) is where the two halves of the work meet.

## What the games must deliver

The key switch publication in the order of the Rust and at the entries of the Rust for the
first opening (`keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies`)
has the message before a search, a round challenge of the Pallas gate from 16 bytes, and the
first opening as the rows and the siblings, the framing of the Rust before upstream #1511.
Five differences stay ([message before search](message-before-search.md)). At `2e9acf38a`
the Rust absorbs the rows alone at the first opening (`pcs/beep/mod.rs:1143`, `:1849`), which
is `rustRowsOpeningEntries`, and the context sample is in the games at the record
`Recovery.keySwitchContext`; at that record and these entries four differences of the table
stay, prime sampling, Fp64 sampling, the digest handed to the ring switch and the absorbs that
are not messages, and the caps. At the flag
(`keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security` and the other
statements at the flag) the two evaluations of the product trees are no longer a difference:
the rounds of the step list send the weight `l_M(ρ)` times their record, the Rust's `(u, v)`
by reading, where the model published and hashed `(u, v) / l_M(ρ)` (section "The two
evaluations at the point: built, at the flag" below). Without the flag
(`keySwitchKey_rustRowsContext_publication_…`) the games check the
products as before #1474 (3,692 words where the key has 3,665), so they are the protocol
before #1474 with the first opening after #1511, a combination that no pin of the Rust has.
One statement at the flag has a round for the digest handed to the ring switch,
`keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security`
([PointKeysRomDigest](../PointKeysRomDigest.lean), section "The digest handed to the ring
switch" below). At that statement the digest is no longer a difference of the queries, and
what stays is prime sampling, Fp64 sampling, the absorbs that are not messages, and the caps.
For (G) to be true of the script of
the Rust, each must be a thing the layout can express. The signatures below are what the
byte prover needs; the lines of the Rust are those of the revision of the recorder,
`2aba31a01`.

| Difference | What the Rust does (READ) | What the byte prover needs of the games |
| --- | --- | --- |
| prime sampling | `prime_fingerprints::sample` (`pcs/bitz/prime_fingerprints.rs:14-28`): for each of three primes, sample 8 bytes, set the top and the low bit, and if the number is not one of the primes so far and passes the test, absorb it in 8 bytes and go on to the next prime; otherwise sample again | three steps in a row of a kind to come, `draw (lead : ℕ) (acc : List Block → Block → Bool) (cap : ℕ)`: each round of it is a whole sample and adds the sampled bytes to the chain; the step ends at the first sample that `acc` accepts, and the stage is dead after `cap` refused ones. The test of a later step reads the blocks before it, for "not one of the primes so far". The absorb of the accepted prime is the framer's: the framer at the first round of the next step gives the prime in 8 bytes |
| Fp64 sampling | `Fq2::sample` (`fp64_field.rs:136-143`): sample 16 bytes; if either half is not below the modulus, sample 16 bytes again | one `draw` step, whose test is "both halves below the modulus" (`fq2Ok`, to come). The games keep the total decoder `fq2 : Block → Fp64.Fq2`; the byte prover has the partial decoder of the Rust on the 16 bytes, and one lemma of (E) says that it is `fq2` where the test holds. A statement restricted to tables with no rejection is not the end state: it would say nothing on a set of tables of positive measure on which the Rust prover runs. If a checkpoint uses the restriction, every document says so |
| the digest handed to the ring switch | `pcs/mod.rs:406`, `:422`: the digest of the reduction transcript, after every message and nonce of that chain, absorbed by the ring-switch transcript as one string of 32 bytes after its header strings | a step `coin 0` with a tag (built: `Recovery.Site.digest`, the field `WStage.dig`): one round whose query is `Transcript.digestQuery` of its chain after the framer's messages of the round. An earlier version of this row asked that the round add no entry of its own; as built, the chain of the model has after the round one entry `.sampled` of the 32 bytes of the block, which the transcript of the Rust lacks and which no later query reads (section "The digest handed to the ring switch" below). Its block is a block of the game that no coin reads, and the header `hdr .ringSwitch` reads it as the last block before its chain; `hdr : Context → List (List UInt8) → List Block → List (List UInt8)` keeps its type |
| the context sample | `pcs/mod.rs:719`: a sample of 32 bytes as the last operation on the ring-switch transcript, absorbed by the opening transcript in its header | a `coin 2` step of 32 bytes as the last step of the ring-switch chain, whose block no coin reads; `linkContext` reads the last block before the opening chain, which is then this sample. No new kind of step, and `WStage.sample_of_coin` is its case of (G) |
| absorbs that are not messages | labels, lengths, and values that the verifier computes | framers as they are for the Pallas stage, where every absorbed string is a message or a nonce. For a later stage in which an absorbed value depends on a message of an earlier round, a framer that reads the messages so far: `ℕ → List (List UInt8) → List Block → List (List UInt8)`. Whether one is needed is not known before the stage is read |

The forms of the first four rows are those that the games side proposed in answer to an
earlier version of this table, which had `draw` with a count `need` of accepted samples and
with the strings to absorb as the value of `acc`. They are adopted here, because the script
of the Rust does not change with them:

* The Rust absorbs an accepted prime inside its loop, and the games absorb it as the first
  string of the framer at the next step. An absorb asks the oracle nothing: the next query
  hashes the whole history. So the entries of the chain are in the same order, sample after
  sample and then the prime, and the queries are the same. This needs a next step in the
  same chain after each of the three; in the Rust the transcript of the opening goes on
  after the primes (`pcs/bitz/mod.rs:415`, the masked quotients).
* Three steps or one step with a count give the same script: a loop of samples for each
  prime. Each loop has its own cap, so the byte prover takes a cap for each.
* Two things the games must keep for the cases of (G) of these steps to have the form of
  the cases above, and which their design does not state. A `draw` step absorbs the
  messages of the framer at its first sample only, not at each sample. A digest round
  absorbs the messages of the framer at its round, if there are any, before the digest,
  as every first round does, and adds them to the chain.

With each kind of step, the games owe its case of (G): the entries that the step adds and
the blocks of its rounds at a table are those of the operation of the Rust it stands for (a
`draw` step and the loop of samples; the digest round and `Transcript.digest`). The cases
of the steps that exist today and are not in the table above (a search of the format of
`grind`, a `coin` step with another number of lead blocks, a sample of more than 64 bytes)
are not assigned.

## The caps: a difference of their own

The caps are a difference of their own, next to those of the transcript in the table above.
They are not a difference of the transcript: on a run that reaches no cap the strings are the
same.

* **The production prover has no cap** where the byte prover has one (READ, at `2aba31a01`).
  The search of the circuit proof runs over all nonces (`proof/reductions/sumcheck.rs:91`,
  `(0..).find`). The search of the transcript, for the reduction, the ring switch and the
  opening, runs over the `2 ^ 64` nonces of a `u64` and panics after them
  (`transcript/mod.rs:167`, `:198`). The loop of an Fp64 sample (`fp64_field.rs:137`) and
  the loop of a prime (`pcs/bitz/prime_fingerprints.rs:17`) are bare loops. The searches
  of the challenges of an `Exchange` have a cap in the Rust only at a key with compact
  opening work, which is a key with selections (`Relation::compact_opening_work`,
  `circuit/relation/mod.rs:1566` at `2e9acf38a`): the search itself is the one of the
  transcript, but the nonce is written in 2 bytes and the prover returns nothing if it does
  not fit (`pcs/mod.rs:680-689` at `2e9acf38a`, `:671-674` at `2aba31a01`). JS2 is such a
  key. **The key switch authorization is not**: it has no selections, its nonces are 8
  bytes on the wire, and it absorbs no label `compact opening work v1`. So at the key
  switch every search cap is the model's alone, a difference, including the cap `2 ^ 16`
  of the model on the searches that it calls those of the compact proof (300 at the profile
  without the flag, 286 with it). The model's criterion for these searches is a profile's
  sites, not the Rust's test of selections; #140's specification sets its flag `compact`
  by `rowLog == 16`, which agrees with the Rust at the two captured keys.
* **The byte prover takes its caps as arguments**, one for each search and each loop, and
  returns nothing when one is reached (`Transcript.grind`, `Transcript.circuitGrind`,
  `Transcript.firstNonce`; the loops are to write). Every theorem about it is for every
  cap. `Matches` asks nothing on a table on which the model attempt fails, so the caps of
  the byte prover in that theorem are the caps of the model.
* **The byte prover with caps is the production prover on every run in which no search and
  no loop needs more tries than its cap.** This is by reading; no theorem is about the
  Rust. On the other runs the production prover goes on and publishes, and the byte prover
  publishes nothing: on these runs no statement here is about what is published.
* **What is proved of the probability of a cap.** None of it is a statement about a run
  of a byte prover on a random table; the games use it inside their bounds.
  - a search: `weave_dead_prob_le` is about ONE stage. For any blocks of its `coin` rounds,
    over a uniform tape for its searches, the stage ends with a search at its cap with
    probability at most `overflowBound` of its schedule: the sum over its searches of the
    probability that `cap` uniform answers are all refused. It holds for any caps.
  - `search_overflow_prob_le` bounds the sum of the `overflowBound`s of the three stages
    of a proof by `cb.length / 2 ^ 184 + (nb + nc) / 2 ^ m`. The first term is for the
    `cb.length` searches of a compact proof at their cap `2 ^ 16`, with tests of at most 9
    bits. The second is for the `nb` searches of the opening and the `nc` of the circuit
    proof at the caps of the model, `D * m` at a test that a uniform answer passes with
    probability `1 / D`, where each term is at most `2 ^ (-m)` (`workReject_pow_mul_le`;
    `circuit_work_modelCap_prob_le` and `blake2s_work_modelCap_prob_le` are the two
    formats).
  - the loop of an Fp64 sample and the loop of a prime: not bounded by a theorem. The
    games have no such step yet. This changes when the `draw` step of the games side
    exists (the adopted form in the table above): its refusal becomes a term of the
    bounds, below `2 ^ (-57)` for each Fp64 draw, and from a density of at least `1 / 49`
    for the primes. Neither number is proved here today.

The measure of the list today is the instance `rust` of the layout measurement
([layout replay](layout-replay.md)): at the key switch 24 events of the run have no token
of the model, 23 samples of prime sampling and the context sample, and 761 events of the
prover fall in places that the model leaves free and are not compared. The 761 are the
absorbs that are not messages; each has to become a string of `rustScript`, and of a
framer or a header of the games at its concrete value.

## What the byte prover delivers

* The program, its scripts `rustScript k` (a proposal), and (P).
* The concrete values of the parameters of the games, as Lean definitions, stage by stage:
  the serializers of the messages (32 bytes for a Pallas word, 8 and 8 for a pair of Fp64,
  16 for a binary word), the labels and the headers, the framers, the entries of the first
  opening (`rustRowsOpeningEntries` at `2e9acf38a`; `rustOpeningEntries` was the Rust before
  #1511), the siblings of the two multiproofs in the order of the wire, and the grouping of
  the wire; and (E) at these values.
* The test at BLAKE2s: an executable that runs the program at the table of the
  concrete BLAKE2s on the coins of a capture and compares with the events and the proof
  bytes of the capture. The table and the replay of the recorded transcripts through
  `Transcript` at it exist (`hinoki-transcript`, above); the run of the program does
  not.

## Order

The Pallas stage first, as the test of this form. At the key switch, by the loop of
`PallasRun.rounds` (`PallasSumcheck.lean:102-168`), its messages are the linear message,
eleven rounds of two coefficients, the two factors and the two operands of the one product,
and the two messages of the sacrifice. Its samples and searches are:

* in each of the eleven rounds a search (a sample of 32 bytes, then the nonce absorbed in 8
  bytes) and then the round challenge, a sample of 16 bytes;
* the challenge `tau` of the sacrifice, a sample of 64 bytes with no search before it
  (`:96`);
* `eta`, a search and then a sample of 64 bytes (`:143`);
* the challenge at the end, a search and then a sample of 64 bytes (`:165`).

It needs none of the five differences: (G) for it is about `coin` steps, of 16 and of 64
bytes, and searches of the circuit format, which exist.

## From the side of the games: the forms of the new steps

This section is written by the side of the games. It says what the games have today for the
five differences of the table above, what form they will give the others, and where that
form is not the signature of the table. Where the two differ, the text that is written later
reconciles them.

### The context sample: in the games

No new kind of step. At the key switch authorization the sites of the step list get one more
site, a sample of 32 bytes at the end of the ring-switch chain
(`Recovery.keySwitchKeyContextSites`, [KeySwitchContext](../KeySwitchContext.lean)), which is
a step `coin 2` of the chain machine. `linkContext` is not replaced: it reads the first 32
bytes of the last block before the opening chain, and that block is now the block of this
sample. In the game the block is a *spare block*: round 602 of the step list, the round of
the scalar of trace packing, squeezes two blocks, the decoder reads the first, and no coin of
the designed prover reads the second (`RustDecoder.singles`, `spareAt [602]`). The statements
are those with `Spare` in the name, at the record `Recovery.keySwitchContext`, up to
`Fixed.keySwitchKey_rustContext_publication_finite_security_of_satisfies`; the bounds are
those without the sample. The framer is consulted at this step as at every step after a
block of the game, with an empty message; the table of `ksContextCuts₁` has no string there.

Its case of (G) is the case of a `coin` step at 32 bytes. That the spare block of the game
is the block of this step is by the order of the sites and of the widths; no lemma says it
today, and (G) for the ring-switch chain is where it has to be said.

### The digest handed to the ring switch: built, at the flag

A site `Recovery.Site.digest` at the end of the reduction sites
(`Recovery.keySwitchKeyPointDigestSites`, [PointKeysRomDigest](../PointKeysRomDigest.lean)).
It is a `coin 0` step: one round, the first of its step, so, as every first round, it first
adds the strings that the framer gives for that round. The strings that the Rust absorbs
after the last sample of the reduction chain are the framer's at this round. The round then
asks `Transcript.digestQuery` of the chain after those strings, where every other main round
asks a sample query (`WStage.queryC_digest`; by state, `WStage.queryS_digest`). Its block is
a second spare block of the game, after round `354` of the step list, the last of the
reduction (`spareAt [354, 546]`, `549` blocks of streams), and the header `hdr .ringSwitch`
reads it as the last block before its chain, so `hdr` keeps its type. The statement is
`Recovery.keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security`: the flag, the
rows of the first opening as one string, one attempt, within `1 / 2 ^ 152`.

**After the round the chain of the model has one entry that the transcript of the Rust
lacks.** For the chain the round is a `coin` step as any other: it adds `.sampled` of the 32
bytes of its block (`chainAdd` is unchanged). The Rust adds nothing at a digest
(`transcript/mod.rs:88`) and drops the reduction transcript after it (`pcs/mod.rs:406-407`
at `2e9acf38a`). A round that adds nothing would make pinned statements of the chain layer
false as they are worded (`chainAdd_main`, `length_chashed_lt`, `chashed_take_lt`,
`chashed_take_lt_run`, `mainQuery_take_ne`, `openShape`), so the entry was kept and shown to
be read by nothing:

* `WStage.digest_of_coin` is the case of (G) for the round: the block is
  `Transcript.digest` of the transcript after the framer's messages, and the chain after the
  round is that transcript with one more entry, `.sampled` of the block.
* `Recovery.keySwitchKeyPointDigest_last` (with `Recovery.keySwitchKeyPointDigest_digAt` and
  `rustWorkChains_chainOf_ne_reduction`): in the layout of the games at these sites the digest
  round is a step of the reduction chain and no later step of the first stage is in that
  chain. The rounds of the later stages are in the opening chain. So no later query hashes
  the entry.

**So (E) for the reduction chain has to relate the chains up to that trailing entry**: the
queries of the model on the chain are those of the script of the Rust, the last being the
digest, and the history of the model after the last round is the history of the Rust at the
digest followed by one `.sampled` entry. A statement of (E) that asks for equal final
histories of the reduction chain would be false, and none is needed: nothing reads the
history after the digest, in the Rust or in the model.

What changed in pinned definitions: `WStage` (the new field), `WStage.digC`, `WStage.queryS`,
`Recovery.Site` and its functions, `Recovery.stageOf`, `Recovery.keyWorkChains`,
`Recovery.recoveryWorkChains`; `WStep`, `WState.step`, `chainAdd` and `WStage.queryC` did
not. For each there is a lemma that it is the old function on sites without a digest round
(`WStage.digC_of_dig`, `WStage.queryS_of_dig`, `Recovery.stageOf_of_dig`,
`Recovery.keyWorkChains_of_dig`,
`Recovery.recoveryWorkChains_eq_rust`). Not shown: that a header of the Rust is `hdr` at the
digest block, which is (E); that the spare block is the block of the new site, which is by
the order of the two lists, as for the context sample. No capture shows the round: the
recorder writes no event for a digest ([layout replay](layout-replay.md)).

### The two evaluations at the point: built, at the flag

With the flag the record of the step `gkrEvals` is the pair of evaluations `(u, v)` of the
Rust divided by the weight `l_M(ρ)` of the last node at the point `ρ`, so that the record is
a clear value plus a pad; the Rust sends and absorbs `(u, v)`
(`pcs/gkr/transcript_masks.rs`, `finish`). The rounds of the step list
(`Recovery.Decoder.rounds`, [RecoveryRom](../RecoveryRom.lean)) now send the message of the
round after the point under a public map, `Recovery.Decoder.sendMap`: its first two values
times the weight at the point of the verifier's coins. The simulated transcript
(`Recovery.simMsg`) applies the same map at the coins of its log. The generic layer is
`Interactive.PrefixRounds.mapMsg` ([RoundsMap](../RoundsMap.lean)): a map on the messages
that reads of the coins only what the challenges before the round decide.

What the byte prover can rely on: the published messages are `ser` of the round messages and
the transcript absorbs what the framers read of them, so at that round both see the weight
times the record, which for a run of the prover of the model is the pair `(u, v)`
(`Interpolated.weight_mul_normal_add`, past the point rule, where the weight is not zero:
`weight_last_ne_zero_of_pointRule`; the Rust rejects the same points).
`Recovery.Decoder.shown_evals`
([PointEvalsRounds](../PointEvalsRounds.lean)) says which values the map changes: for a log
with the labels of the step list, the two values of the record of `gkrEvals`, each times the
weight at the point that the replay of the log uses. It asks that the decoder reads the point
from at least one challenge (`0 < E.cnt (.f128 1)`), as `upperCnt` does. So `ser` and the
framer of that round can be the Rust's encoding of two field elements, with no knowledge of
`ρ`.

What changed in pinned definitions: the bodies of `Recovery.Decoder.rounds` and
`Recovery.simMsg`. No statement text changed and no bound moved: the map is public and is
applied in the real and in the simulated game alike, so nothing asks that the weight is not
zero. Without the flag both are the functions that they were
(`Recovery.Decoder.rounds_msg_of_not_pointTrees`, `…_shown_of_not_pointTrees`,
`Recovery.simMsg_of_not_pointTrees`). The statements whose meaning changed are those in the
random-oracle model at a profile with the flag: the six at the key switch authorization
(`keySwitchKey_atPoint_firstUpper…`, `…firstUpperSpare…`, `…firstUpperContext…`,
`…rustRowsContext…`, `…rustRowsContext_retries…`, `…rustRowsDigest…`). The interactive
capstones of [PointKeys](../PointKeys.lean) do not go through these rounds and still publish
the divided record.

Not shown: that the weight times the record is the pair of the Rust as a theorem about bytes
(it is by reading `finish`); no capture with the flag has these values compared, the layout
replay compares kinds and lengths, which the map does not change.

### The draws: planned

One kind of step for prime sampling and for Fp64 sampling:
`draw (lead n : ℕ) (acc : List Block → Block → Bool) (cap : ℕ)`. Every candidate is a whole
sample of `n` bytes and a block of the game. The step ends at the first candidate that `acc`
accepts, and the stage is dead after `cap` candidates that it refuses. The framer's strings
are absorbed at the first candidate of the step alone. Three points differ from the
signature of the table:

* `acc` returns a `Bool`, and the absorb of an accepted prime is the framer's at the next
  step. A framer reads the blocks of the game so far, every candidate is one, and `acc` is
  public, so the framer of the next step can give the accepted candidate with its two bits
  set, in 8 bytes. This keeps byte strings out of the type of a step.
* There is no `need`. Prime sampling is three `draw` steps in a row, and the test of a later
  one reads the blocks of the earlier ones, as the Rust's `!primes[..i].contains` does.
* For Fp64 the games keep the total `fq2 : Block → Fp64.Fq2` and take the test
  `fq2Ok : Block → Bool`, both halves below the modulus, as `acc`. The partial function
  `fq2 : List UInt8 → Option Fp64.Fq2` of the table and the lemma that links the two are the
  byte prover's.

The cap is an argument of every statement and of the byte prover, and it is the model's
alone: the loops of the Rust have none (`prime_fingerprints.rs:17`, `fp64_field.rs:137` at
common `2aba31a01`). It is a named difference, with the caps of the searches. The bound on an
attempt that publishes nothing gets a term for a draw that reaches its cap, from the
probability that a candidate is refused: below `2 ^ -57` for Fp64, and for a prime from a
proved lower bound on the density of primes among the candidates. No statement will be
restricted to tables without a rejection.

### What a framer must become

The framers of the statements at the strings of the Rust are `Framer.cuts`: a table of
lengths for each step, by which the message of the step is cut. That is a statement about
lengths. For (E) a framer has to give the strings of the Rust, and the form for that is a
table of *pieces* for each step, where a piece is a constant string (a label, a value fixed
at key generation) or the next `n` bytes of the message; a piece may also be a function of
the blocks of the game so far, which a framer reads (an accepted prime is one). Shortness
asks that the constants are short. Three things no framer can give, whatever its form:

1. A string that is a function of an earlier message and is not sent again. The message of
   the step has to hold it: the serialisation `ser` of the games has to be chosen so that
   the message of a step is the concatenation of the strings of the Rust there that are not
   constants, and the encoding of the observation under the grouping has to drop what the
   proof does not carry. This is a condition on `ser` and the grouping, to be stated with
   the list of the byte prover.
2. The strings before the first sample of a chain. They are the headers `stmt`, `head`,
   `hdr`, `hdrO₁`, `hdrO₂` of the statements, which read the earlier messages and blocks;
   concrete values with the bytes of the Rust are needed for them.
3. The digest of the reduction transcript at the head of the ring switch, which is a value
   of the hash: the `digest` step above.

The counts and the lengths of the tables depend on the key: `208`, `12016`, `320`, `848` and
the strings of the statement at the key switch authorization, and others at
IronwoodJoinSplit with two inputs. No formula in the geometry is given for them.

# The transcript of the byte prover: what the games must hash

A byte prover is to be written in this library and `Matches` proved for it at the key switch
authorization ([the plan](relation-ast.md), §9). `Matches` asks for equal bytes on every
oracle table on which the model attempt succeeds. On a table that is not BLAKE2s, two
programs that hash different strings get different challenges. So `Matches` can hold only if
the games of the model and the byte prover ask the transcript oracle at the same points.
This note says what that equality is, as a statement, and what each half of the work owes
it. Nothing in it is proved, nothing in it is built, and `Matches` is proved for no byte
prover. The names of declarations that do not exist yet are proposals.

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
| `digest` | a query at `Transcript.digestQuery` | the query exists; the operation is to write |
| `grind`, the search of the reduction, the ring switch and the opening | the first nonce below a cap that passes the test of `Transcript.checkWork` | the test exists; the search is to write |
| `grind` of `proof/reductions/sumcheck.rs`, the search of the circuit proof | one sample of 32 bytes, then the first nonce below a cap that passes the test of `Transcript.checkCircuitWork` | the test exists; the search is to write |
| `Fq2::sample`, `prime_fingerprints::sample` | loops over `Transcript.sample` | to write |

The transcript of the specification cannot be used for this
(`Spec.TranscriptReplay.State`, READ): its `update` and `digest` call the BLAKE2s
compression function directly, the hash is not a parameter and does not factor through one
function of the message, and the state is driven by the frames of a recorded run
(`replay`, `OpeningWork.checkSites`). What is taken from it is constants: the tags and the
sizes of a frame, the domain labels, the label of the work hash, the test of a prime
(`OpeningWork.prime64`).

That the operations here, at the table of the concrete BLAKE2s, are the transcript of the
specification is stated and tested nowhere today. The plan has it as a test on the pinned
captures (every sample and every nonce of the five chains), and as a proof if the test is
not judged enough; see the plan.

## The equality, as a statement

A **script** is the neutral object at which the two halves meet (proposal:
`ZK/TranscriptScript.lean`, which imports `Blake2sTranscript` and nothing of the games or
of the specification). An item is an absorbed string, a sample of `n` bytes, a digest, or a
search of one of the two formats with its cap. A script gives the next item from the
answers so far (the sampled bytes, the digests, the nonces), or ends. So a loop whose
length depends on the samples is a script like any other. `Script.run O` runs a script on
a transcript state at a table `O` with the operations above and returns the answers and
the state.

The equality of the queries is three statements about one family of scripts
`rustScript k`, one for each of the five chains `k`, at a statement, a witness and coins:

* **(P), of the byte prover.** On every table `O`, the transcript of chain `k` of the byte
  prover is `Script.run O (rustScript k)`. Proved by unfolding the program, stage by stage.
* **(G), of the games.** On every table `O` and every successful script of the model
  (`Fixed.Steps`), the strings that chain `k` of the layout hashes are the history of
  `Script.run O (L.script k)`, and the blocks of the game are its answers, where
  `L.script k` is read off the schedule, the sites, the headers, the framers and the
  messages of the model prover. This is a statement about the chain machine alone.
* **(E), of the values.** At the concrete framers, headers and serializers,
  `L.script k` and `rustScript k` give the same item after the same answers: the values of
  the model are the casts of the values of the specification
  (`clearOf_readGates_of_plain` is the first), and the serializer of the model at such a
  value gives the bytes of the Rust.

From the three, both programs ask the oracle at the same points on every table, so they
get the same answers, and the bytes agree. (G) is where the two halves of the work meet.

## What the games must deliver

The key switch publication in the order of the Rust and at the entries of the Rust for the
first opening (`keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies`)
has the message before a search, a round challenge of the Pallas gate from 16 bytes, and the
first opening as the rows and the siblings. Five differences stay
([message before search](message-before-search.md)). For (G) to be true of the script of
the Rust, each must be a thing the layout can express. The signatures below are what the
byte prover needs; the lines of the Rust are those of the revision of the recorder,
`2aba31a01`.

| Difference | What the Rust does (READ) | What the byte prover needs of the games |
| --- | --- | --- |
| prime sampling | `prime_fingerprints::sample`: for each of three primes, sample 8 bytes, set the top and the low bit, and if the number is not one of the primes so far and passes the test, absorb it in 8 bytes and go on to the next prime; otherwise sample again | a step that repeats a sample of `n` bytes: `draw (lead n : ℕ) (acc : List Block → Block → Option (List (List UInt8))) (need cap : ℕ)`. Each round of it is a whole sample and adds the sampled bytes to the chain. `acc` reads the accepted blocks so far and the new block; at `some xs` the block is accepted and the chain absorbs `xs`. The step ends after `need` accepted blocks, and the stage is dead after `cap` samples. Here `n = 8`, `need = 3`, `xs` the prime in 8 bytes |
| Fp64 sampling | `Fq2::sample`: sample 16 bytes; if either half is not below the modulus, sample 16 bytes again | the same step with `need = 1` and `xs = []`, and the decoder as a partial function of the sampled bytes, `fq2 : List UInt8 → Option Fp64.Fq2`, in place of `fq2 : Block → Fp64.Fq2`. A statement restricted to tables with no rejection is not the end state: it would say nothing on a set of tables of positive measure on which the Rust prover runs. If a checkpoint uses the restriction, every document says so |
| the digest handed to the ring switch | `pcs/mod.rs:406`, `:422`: the digest of the reduction transcript, after every message and nonce of that chain, absorbed by the ring-switch transcript as one string of 32 bytes after its header strings | a step `digest`: one round whose query is `Transcript.digestQuery` of its chain after every entry so far, which adds no entry. Its block must be among the blocks that the header of a later chain reads; then `hdr : Context → List (List UInt8) → List Block → List (List UInt8)` keeps its type |
| the context sample | `pcs/mod.rs:719`: a sample of 32 bytes as the last operation on the ring-switch transcript, absorbed by the opening transcript in its header | a sample of 32 bytes as the last step of the ring-switch chain, read by the header of the opening chain, in place of the last block of an earlier step (`linkContext`) |
| absorbs that are not messages | labels, lengths, and values that the verifier computes | framers as they are for the Pallas stage, where every absorbed string is a message or a nonce. For a later stage in which an absorbed value depends on a message of an earlier round, a framer that reads the messages so far: `ℕ → List (List UInt8) → List Block → List (List UInt8)`. Whether one is needed is not known before the stage is read |

With each kind of step, the games owe its case of (G): the entries that the step adds and
the blocks of its rounds at a table are those of the operation of the Rust it stands for (a
`coin` step and `Transcript.sample`; a search of either format and the search above; a
`draw` step and the loop; a `digest` step and the digest). (G) for a chain is then a
composition of these cases along the schedule, with the headers and the gates of the
chains. Who proves the cases for the steps that exist today is not decided; the plan has
the Pallas stage as the test of the form.

The caps stay a difference: a search and a `draw` step of the model stop at a cap, and the
loops of the Rust do not. The byte prover stops at the cap of the model and publishes
nothing there. On such a table the model attempt fails too, so `Matches` asks nothing; that
the Rust goes on is outside the theorem and belongs to the execution item of the boundary.

The measure of the list today is the instance `rust` of the layout measurement
([layout replay](layout-replay.md)): at the key switch 24 events of the run have no token
of the model, 23 samples of prime sampling and the context sample, and 761 events of the
prover fall in places that the model leaves free and are not compared. The 761 are the
absorbs that are not messages; each has to become a string of `rustScript`, and of a
framer or a header of the games at its concrete value.

## What the byte prover delivers

* The program, its scripts `rustScript k`, and (P).
* The concrete values of the parameters of the games, as Lean definitions, stage by stage:
  the serializers of the messages (32 bytes for a Pallas word, 8 and 8 for a pair of Fp64,
  16 for a binary word), the labels and the headers, the framers, the entries of the first
  opening (`rustOpeningEntries`), the siblings of the two multiproofs in the order of the
  wire, and the grouping of the wire; and (E) at these values.
* The test at BLAKE2s: a mode of `hinoki-check` that runs the program at the table of the
  concrete BLAKE2s on the coins of a capture and compares with the events and the proof
  bytes of the capture.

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

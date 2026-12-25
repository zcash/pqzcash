# Formalizing the Hinoki Verifier, Recovery Circuits, and Ledger Security

This chapter sketches a rough plan for a Lean 4 formalization of the Hinoki verifier; the recovery
circuits from each shielded pool; and the high-level ledger security properties: Multi-pool
Balance Integrity, Spend Authority, and Spendability. It follows the approach taken for
[Ironwood](https://github.com/zcash/ironwood), and gives the targets and a checklist.
It is a rough plan to agree on before work starts, not a schedule.

## Sources

The plan is drawn from the three pull requests below, from the formal-verification conventions of
[zcash/ironwood](https://github.com/zcash/ironwood), and from the Lean scaffold already in this
repository.

| Component        | Pull request                                                    | Branch                   |
| ---------------- | --------------------------------------------------------------- | ------------------------ |
| Hinoki backend   | [zcash/halo2#1021](https://github.com/zcash/halo2/pull/1021)    | `bitz-backend`           |
| Recovery gadgets | [zcash/halo2#1019](https://github.com/zcash/halo2/pull/1019)    | `complete-addition-chip` |
| Recovery circuit | [zcash/orchard#605](https://github.com/zcash/orchard/pull/605)  | `ironwood-recovery`      |

## Targets

We intend to follow as closely as possible the [breaks as computed
data](https://zcash.github.io/ironwood/formal-verification.html#breaks-as-computed-data) approach
that worked well for the Ironwood formalization, adapted to the setting as necessary. We will
prioritize the IronwoodJoinSplit statement but take into account potential cross-pool attacks.

The targets for knowledge-soundness verification are capstone theorems, one for
[each statement](../interim-pq-protocol/shielded.md#statements), in the style of Ironwood's
knowledge-soundness reductions. That is, if `HinokiKey::verify` accepts under the key whose
`key_digest` is pinned, then an extractor of the prover either returns a witness that satisfies the
corresponding statement at the public inputs that the adversary chose, or exhibits an explicit
collision, or a preimage hit for an image set of size that can be explicitly calculated, in the
prover's queries. The latter can be bounded to occur with low probability in the ROM or QROM.
Unlike Ironwood's result for Halo 2, it needs no algebraic-group-model restriction, because a
Hinoki proof contains no group elements.

The targets for high-level ledger security are capstones that reduce a break of Multi-pool
Balance Integrity, Spend Authority, or Spendability to a break of knowledge soundness or a
similar collision or preimage hit. These targets are dependent only on ROM/QROM assumptions
in the case of attacks after the Sprout, Sapling, and Orchard pools were closed to note creation.
Security against attacks prior to that point will also be dependent on Ironwood's proofs of
Orchard and Ironwood ledger security in the AGM+ROM, with acknowledged gaps corresponding
to gaps in that model, and the possibility of unmodelled prior attacks against Sprout and Sapling.
The applicability of the AGM+ROM model in that case depends on no quantum computer or other
discrete-logarithm-breaking attack having been available before the relevant pools' closures
to new note creation. The extent of potential balance integrity violation is turnstile-bounded.

## Checklist

The dependencies run mostly in the order given, but there is plenty of work that can be done out
of that order, or concurrently, where it makes sense.

### Scope and pins

- [ ] Pin a revision of each pull request in [Sources](#sources), and with them revisions of
  [ZIP 2005](https://zips.z.cash/zip-2005) and of the
  [IronwoodJoinSplit statement page](../interim-pq-protocol/shielded/ironwood-joinsplit.md).
- [ ] Fix one configuration: the recovery `PROFILE` only (the compact masked BEEP commitment, the
  fp64 bit sumcheck, and split lookups).
- [ ] Write the knowledge contract in prose first: what a run is, when the verifier accepts, what
  extraction returns, and what a returned witness certifies.
- [ ] Declare the non-goals of a first version: the quantum random-oracle model, the prover,
  byte-level decoding, and consensus rules.

### Foundations

- [ ] Draft pen-and-paper security arguments relating the statements to ledger security properties.
  These can have documented gaps that we know we need to fill in. This will inform any design
  changes that are needed to the statements in order to make their knowledge soundness
  sufficient for their intended roles in the protocol.
- [x] Decide which Lean and Mathlib toolchain version to pin.
- [x] Add the dependencies on that toolchain: Mathlib, CompElliptic, and Clean for the Halo 2
  gadgets.
- [ ] Add Ironwood's `Zcash` package for the specifications that the Circuit track reuses, or a
  copy of them.
- [x] Port the trust discipline: `assert_axioms` and `assert_computable`, a `TrustBoundary`
  census, the census scripts, and CI.
- [x] A fixtures workflow, as in Ironwood: CI regenerates every Rust-to-Lean fixture from the
  pinned revisions and fails on any difference.
- [x] Fields and polynomials: $\mathbb{F}_{2^{128}}$, $\mathbb{F}_{q^2}$ with $q = 2^{64} - 59$,
  and the Pallas base field; multilinear extensions and the Schwartz–Zippel lemma.
- [x] BLAKE3 modelled as independent random oracles, one for the transcript and grinding and one
  for each Merkle domain (leaf, node, and salted leaf); a Fiat–Shamir transcript with grinding;
  Merkle trees, with a collision returned as computed break data. The verifier never uses the
  oracle for unsalted leaves, which only Hinoki's tests hash.
- [x] A fifth oracle, for the random weights that tie the Pallas circuit to the binary circuit.
  The verifier samples a 32-byte seed from the transcript and expands it with BLAKE3's keyed mode,
  into 16 bytes for each bound bit (`binary_sumcheck.rs`). It then checks all the bound bits with
  one weighted sum, which is sound only if the weights are random.
- [ ] Supporting lemmas for the pen-and-paper proofs: any standalone arguments that it is easier
  just to formalize immediately without blocking on the rest of the framework.

### Verifier track (Hinoki)

- [ ] An executable Lean verifier that mirrors the five stages of `verify`.
  `Proof.decode?` decodes the frame of a proof: its header, its three streams, and the bit
  sumcheck. At the shape that a key fixes it accepts the encodings and nothing else, and the
  fixtures decode every captured proof with it. The shape is the rounds of the bit sumcheck, the
  lengths of the Pallas and reduction streams, and the bounds on the length of the opening
  stream. `Key.proofShape?` derives it from a key, by the layouts that key generation derives,
  and `Key.decodeProof?` decodes a proof for a key.
  `Relation.acceptsInstance` is the verifier's first stage, its check of the public inputs
  against the key, and `Verifier.start` is its second: the header of the circuit transcript and
  its first proof of work. `Key.startOfBytes` is the three together, for a key, and the key
  check runs it on every recorded proof. `Key.pallasReduction` is the third stage, the masked
  Pallas reduction, and `Key.pallasOfBytes` is the verifier through it: on the Recovery key it
  has the transcript and the claim of every recorded run that got past it, and it refuses the
  two runs that the Rust refused there. The weights that it gives the slots are the ones that
  the recorded claim of the bit sumcheck is about. Its masking is proved to mean what it says: a
  product through a triple, a sacrifice and the one challenge that a wrong triple passes for,
  and the batch of the checks, so that an accepted end of the exchange leaves the value of the
  form that the reduction ended with if the forms that it collected are zero. That its claim
  holds only if the equations do is not proved.
  `Key.bitSumcheck` is the fourth stage, the fp64 bit sumcheck, and `Key.bitSumcheckOfBytes` is
  the verifier through it: on the Recovery key it has the transcript and the whole claim of
  every recorded run that got past it, and it refuses the two runs that the Rust refused there.
  The value that its rounds end with is proved to be linear in what the prover announced, with
  the weights that its claim carries. It samples a challenge at most three times, where the
  Rust samples until the bytes are an element. That bound only refuses: with a larger one the
  stage accepts whatever it accepted, and leaves the same. That its claim says anything of the
  witness is not proved.
  `Key.bitzReduction` is the fifth stage, the BitZ reduction, and `Key.bitzOfBytes` is the
  verifier through it: on the Recovery key its two transcripts have the bytes of every recorded
  run that got to it, its claim is the recorded one, and it refuses the run that the Rust
  refused there. It computes with a faster product of the 128-bit binary field, which is proved
  to be the field's product. It samples at most 2,048 candidates for a prime, where the Rust
  samples until one is prime, and that bound only refuses. An accepted stage read masked folds
  and quotients in their ranges, three primes, no two of them the same, each of which passes the
  Rust's test of primality, and congruences that fit its product tree. The test is proved to
  take every prime below `2^64`. That it takes only primes is not proved: it is a named
  hypothesis of what rests on it.
  What the stage's leaves mean is proved. `X` generates the multiplicative group of the field,
  the image of an integer is the power of `X`, the leaves of a congruence multiply to 1 exactly
  if its integer equation holds with the quotient that its mask hides, and the lane of an
  integer fold multiplies to the image of the masked fold exactly if the witness's fold is what
  the mask hides. A round of the product tree is proved to leave the value of the round's
  polynomial at the challenge, and the end of a layer to check that the claim is the product of
  the two children, if the triple that it sacrifices is a product. These are not put together:
  that the claim says of the witness what the reduction is for is not proved, and no chance is
  bounded.
  The pads of the Recovery key lie in columns that no integer fold is over, so the recorded runs
  do not test the weights that the claim takes away from the pads: a small case does, on a
  layout whose pads begin in a column that the folds are over.
  `Key.ringSwitch` is the sixth stage, the binary circuit and the ring switch, and
  `Key.ringSwitchOfBytes` is the verifier through it: on the Recovery key its transcript has the
  bytes of every recorded run that got to it, its two claims and its packed claim are the
  recorded ones, down to each of the 30,231 weights that the transcript of the BEEP opening
  absorbed, and it refuses the two runs that the Rust refused there. It reads the binary circuit
  from the key's bytes, in passes over the gates: one for the constant of the circuit's claim,
  and one for the value of the claim's weights at a point. An accepted stage read blocks and
  rounds of the lengths that they have to have, a sacrifice challenge that is not zero, and
  128 values that pass the Rust's test of the trace, which is proved to be that the trace is
  zero. Its packed claim has a weight for each word of the witness and its masks. A round of
  either of its sumchecks is proved to leave the value of the round's polynomial at the
  challenge, and the claim after the rounds of the opening's sumcheck to be linear in what the
  prover sent, with the weights that the packed claim gives the masks. These are not put
  together. That the claim of the binary circuit holds only if the gates do is not proved, nor
  that a pass gives the weights that the gates give the bits, nor that the packed claim holds
  only if the batched one does, and no chance is bounded. The dual basis of the trace is checked
  when its file is built, and not proved to be one. A key without a binary circuit, and a
  circuit that is not placed apart from the arithmetic witness, are tested on small cases only.
  `Key.beepOpening` is the seventh and last stage, the BEEP opening, and `Key.beepAccepts` is the
  verifier's decision, which is the opening's. The ring switch is not joined to it: the stage takes
  the packed claim and the bytes of the opening stream that the ring switch leaves, and the key
  check gives it the packed claim that a run records. On the Recovery key it accepts the accepted
  run, where its two transcripts have every byte that the run hashed, and the claims of its two
  levels and its two Merkle checks are the recorded ones. It refuses the two runs that the Rust
  refused there, one at the test of the final message and one at the second Merkle check. The
  weights of the packed claim are read from the recorded stream. The sixth stage derives those
  weights itself, and the key check compares them with the same recorded bytes. The stage computes
  with the faster product of the binary field, as the BitZ reduction does. The Rust samples the
  positions of a level's queries until it has enough distinct ones, and reads the stream of the
  mask's mixer until a scale is not zero: here both have a bound, and the bounds only refuse. The
  mixer's stream is BLAKE3's, which the oracles of the model do not have, so the stage takes it as a
  function.
  What an accepted stage read is proved: the folds of its two levels with a first challenge that
  is not zero, as many rows as each level has queries with their Merkle checks accepted, a final
  message that opens the claim, and rows of the second level that fold to the final message's
  values. The weights that the stage extends to the compact mask are proved to open the data
  words that the mask hides, for every message and every mixer. A batch, a fold and the batch
  between the levels are each proved to keep the claim the sum of the prover's message with the
  verifier's weights, if the prover's messages are an honest prover's. These are not put
  together, so no theorem says that an honest prover is accepted. That a prover who is accepted
  holds a message with the claimed sum is the analysis of BEEP, which is not formalized, and no
  chance is bounded.
- [x] Statement binding: before the first challenge, the Lean transcript absorbs the domain, the
  circuit digest, the row count, each instance column with its length, the Merkle root, and the
  BEEP frame, as `verify` does.
  `Verifier.start` absorbs this header and then checks the first proof of work. The transcript
  that it leaves determines the statement, the commitment and the nonce. On every captured run
  that gets there it decides as the Rust did, and its transcript has the bytes that the Rust had
  hashed, which follows from the replay of the run.
- [ ] A soundness lemma for each reduction, bottom-up:
  - [ ] sumcheck (the Pallas gate, fp64 bit, and binary instances);
  - [ ] split lookups;
  - [ ] the [BitZ](https://opencryptology.org/2026/2141) bridge (20-bit digits, integer folds, and
    three-prime fingerprints);
  - [ ] the GKR product tree;
  - [ ] ring switching and trace packing;
  - [ ] the [BEEP](https://opencryptology.org/2026/2930) opening.

    **The formalization of BEEP's analysis is nontrivial.** Its pen-and-paper analysis dates
    from November 2026 and rests on list decoding of the relevant code; for Reed–Solomon
    codes this is formalized in Lean at [kz99/rs-ld-mca](https://github.com/kz99/rs-ld-mca).
    A first version could take the round errors of the paper's Theorem 4.6 as a named
    hypothesis, and prove only the Merkle part.
- [ ] Composition: round-by-round errors, then Fiat–Shamir, then one formula for $\varepsilon$.
- [ ] The Johnson analysis: at each BEEP level, the agreement threshold, the positions outside it,
  and the list bound of the interleaved Reed–Solomon code, derived from the Johnson bound at an
  explicit slack, as `johnson` computes them. They set the fold, batching, and binding challenge
  sizes and enter the BEEP round errors, so the security level rests on them.
- [ ] A concrete bound, as Ironwood's budgets are: $\varepsilon$ evaluated at the recovery
  `PROFILE`'s parameters (the BEEP rate and query count, the Johnson list bounds, the grinding
  bits, and the field sizes) and proved to meet a stated security level.
- [ ] Rust-to-Lean fingerprint fixtures on captured proofs, both honest and negative. These also
  have to cover what no proof can check in the transcripts and Merkle trees: the context strings
  and the order of the bytes.
  - [x] Captures of the Rust verifier on the recovery proof, one accepted and eleven rejected,
    regenerated in CI. The model replays each: the bytes that every transcript hashes, in order,
    and the inputs and the decision of every proof of work and Merkle check. Each capture records
    the stage at which its run stopped. Between them the rejected runs stop in every stage, and
    five are rejected with every hash check passed: at public inputs that the key does not take,
    a field element that is not canonical, a column out of range, a trace that is not zero, and
    an equation.
  - [x] The context strings. BLAKE3 is computed in Lean, with known answers that the kernel
    checks. Each capture replays through the model with every hash computed, in the mode and
    under the context string that the model gives it, and the hashes that a capture records for
    its proofs of work, its Merkle checks, its key digest and its mixer are BLAKE3's.
  - [x] The compiled circuit checked against the circuit digest that the captures carry. The
    key check hashes the 292 MB of the generated key's compiled circuit with the Lean BLAKE3, and
    the result is the circuit digest of the key and of every capture (`Key.bindsCircuit`). Each
    capture's key digest is checked against the key that it records, in the kernel. What the
    loader returns encodes to the bytes that were hashed (`Relation.encode_of_parse`). That two
    compiled circuits have different bytes is not proved.
  - [x] The key loader reading the whole compiled circuit. `Relation.parse` reads all of a key's
    compiled circuit, and writing it again gives the same bytes. The key check, which CI runs on
    the generated key, derives the key's layouts and the shape of a proof from it. It compares
    them with the captures: the flag for compact proofs of work, the numbers of committed words
    and of words that hold the witness and its masks, the codewords and the query counts of the
    Merkle checks, and the length of the opening stream. It decodes every recorded proof for the
    key, and checks that the key takes the public inputs of each run as the run did. The layouts
    follow halo2's key generation by reading it, so CI also has halo2's own functions, cut from
    the pinned source, recompute them on a grid of parameters.
  - [ ] The binary circuit as a structure. The key loader keeps it as the bytes that are hashed.
    It reads every wire and refuses one that names no bit and no derived wire of the circuit, and
    it does not keep the wires. The stage that checks the binary circuit reads them from the
    bytes again, in each of its passes (`RingSwitch.Circuit.pass`), and finds the parts of the
    circuit there (`RingSwitch.Circuit.read?`).
  - [ ] The claims of each stage, compared with the Lean verifier. The captures carry them, down to
    the packed claim that BEEP opens, with each table of a sum claim by its multilinear fingerprint
    and the weights of each sum claim by their evaluation at the same point. The key check compares
    them through the packed claim: the claim of the binary circuit and the batched claim by the
    evaluation of all their weights, which is a pass over the binary circuit, and the packed claim
    by each of its weights. What BEEP derived at each level is compared too: the root, the
    challenges of the folds, the running claim and the positions of the queries. The opening is run
    on the packed claim that the run records, not yet on the one that the sixth stage leaves.

### Circuit track

- [ ] A Lean specification of the [statements](../interim-pq-protocol/shielded.md#statements) and
  their [vocabulary](https://zcash.github.io/ironwood/formal-verification/security-models.html):
  key derivation, note commitments, nullifiers, membership, and what constitutes a break of an
  intermediate security property (e.g. ZIP 2005 key binding).
- [ ] Specifications of the primitives: BLAKE2b, BLAKE3, and $\mathsf{PRF^{expand}}$, reusing
  Ironwood's specifications of Sinsemilla and Pallas.
- [ ] Gadget soundness: complete addition, scalar multiplication, Sinsemilla over complete
  addition, the 512-bit limb reduction, and the binary hash circuits.
- [ ] Binding between the Pallas circuit and the binary circuit: each bound field cell equals the
  value of its binary slots, read least-significant bit first and below the modulus at full
  width, and every cell of a column marked with `require_binary_binding`, such as a delegated
  hash digest, is bound.
- [ ] The top-level theorem for each circuit: satisfied constraints imply its statement at the
  public inputs.
- [ ] A layout fixture: the layout and the key digest, with the BEEP parameters that the digest
  covers, derived in Lean and checked against the Rust dump.

### Compiler track (Hinoki)

- [ ] The compiler bridge: if Hinoki's compiled bit and limb relation is satisfied, then so are
  the Halo 2 constraint system and the binary circuit.
  - **The binary relation and the compiler bridge have no analogue in Ironwood.** Clean models
    PLONKish Halo 2 circuits, not Hinoki's binary gates or `require_binary_binding`, so these need
    a model of their own.

### Ledger track

- [ ] Model Multi-pool Balance Integrity across Ironwood, Orchard, Sapling, Sprout
  (non-blocking), and transparent. This needs to take into account cross-protocol attacks,
  and the differing adversary model before and after each pool is closed to note creation.
- [ ] Prove the [reduction
  layer](https://zcash.github.io/ironwood/formal-verification/security-models.html) for Multi-pool
  Balance Integrity: the high-level security property reduces to intermediate ones. This can be done
  in parallel with work at other layers, and may inform changes to the intermediate properties.
- [ ] Complete the modelling of Spend Authority and Spendability.
- [ ] Prove the reduction layer for Spend Authority and Spendability.

### Join

- [ ] Join the Verifier, Compiler, and Circuit tracks:
  - [ ] an accepting proof yields, through the extractor of the Verifier track, a witness
    for Hinoki's compiled relation;
  - [ ] the bridge from the Compiler track makes it a satisfying assignment of the Halo 2
    constraint system and the binary circuit;
  - [ ] for each circuit, the top-level theorems of the Circuit track reduce a break of
    constraint satisfaction for a valid proof to a break of the proof system's cryptographic
    assumptions.
- [ ] An equivalent of Ironwood's `hencodes`: the condition that a satisfying assignment, read at
  the public inputs, encodes the relevant statement, so that the chain ends at the statement
  and not at satisfied constraints. This corresponds to Ironwood's semantic bridge.
- [ ] The capstone theorem for each statement, and its `KnowledgeContract` instance.
- [ ] Prove the [probability
  layer](https://zcash.github.io/ironwood/formal-verification/security-models.html) of the ledger
  goals in terms of Hinoki's cryptographic assumptions, and (for amounts not exceeding the Orchard
  turnstile bound at closure of its note creation) those of Halo 2 where applicable. Potential
  inflation in Sprout and Sapling before their closures, and in the transparent pool because it is
  idealized, remain gaps.

### Compact zero knowledge

Compact zero knowledge is open. The protocol writeup,
[`writeups/PIOP.md`](https://github.com/zcash/halo2/blob/bitz-backend/writeups/PIOP.md),
says that joint hiding of the full transcript under the compact BEEP mask remains to be proved.

### Book chapters

The book is to be kept up-to-date in parallel with other changes.

- [ ] Reorganize the book sections to put the descriptions of the interim PQ transparent
  and shielded protocols first. These descriptions do not replace ZIPs in specifying the
  protocols, but will play a similar role to the `orchard` and `halo2` books in providing
  detailed design motivation and rationale. This is followed by the formalization section,
  then comparisons to other proving systems, future work proposed for deployment after
  the interim protocols, and background material.
- [ ] Chapters in this section of the book, after Ironwood's:
  - [ ] a guide to reading the proofs;
  - [ ] the knowledge contract, and what it does and does not claim;
  - [ ] the security models: the random oracles, the query bound, and the trust list;
  - [ ] the advantage function: $\varepsilon$ at the pinned parameters, term by term;
  - [ ] a proof map from the capstone down to each reduction lemma;
  - [ ] a source map from each Lean definition to the Rust that it mirrors;
  - [ ] the binary-relation boundary: what Clean models, and what needs a model of its own;
  - [ ] the CI checks.

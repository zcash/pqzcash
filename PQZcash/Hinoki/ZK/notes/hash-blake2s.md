# The hash layer of the ZK model on the BLAKE2s suite

Written 2026-12-25, before any Lean change (Phase A of the hash switch). Rust: repository
`zakura-core/common`, revision `8fd5d966`; the lines below are those of that
revision (`git show HEAD:`; the working tree of the branch `hinoki-zk-placement-s` adds
`abort`/`failure` to `transcript/mod.rs`, which moves its lines and changes no hash call).
`rust-drift.md` §1 has the old/new line table. Paths are under `crates/hinoki/src`.

## 1. What the Rust calls

| use | call | input | output |
|---|---|---|---|
| labelled digest, `suite::domain(label)` (`suite.rs:10-16`) | BLAKE2s-256, personalization `HinokiS1` | `len(label)` as `u64` LE, the label, then what the caller absorbs | 32 bytes (`finalize`) |
| squeeze, `suite::expand(state)` (`suite.rs:19-21`, `:47-87`) | `root = BLAKE2s(node_offset = 0xFFFF·2^32; state.finalize())`, block `i` = `BLAKE2s(fanout 0, depth 0, leaf length 32, node_offset = 0xFFFF·2^32 | i, inner length 32; root)` | the 32-byte digest of the state | 32 bytes for each block |
| keyed streams `salts`, `masks`, `weights` (`suite.rs:25-33`) | `root = BLAKE2s(key = seed, node_offset = 0xFFFF·2^32; label)`, blocks as above | labels `Hinoki/S1/row-salts`, `…/field-masks`, `…/binary-weights` | 32 bytes for each block |
| Merkle node, test leaf, salted leaf (`pcs/commitment.rs:340-348`, `:370-390`) | BLAKE2s-256, personalization `HinokiN1`, `HinokiL1`, `HinokiA1`, no label | `left ‖ right` (64 bytes, one block); the column; the salt then the column | 32 bytes |

Transcript (`transcript/mod.rs`): `with_domain` = `suite::domain` (`:35-37`); `absorb_slice` =
marker `0`, length `u64` LE, message (`:39-41`); `fill_sampling_bytes(n)` = marker `1`, `n` as
`u64` LE, then `suite::expand(&state).fill(bytes)`, then the output absorbed (`:67-73`). A sample
starts a new stream at block 0: 8, 16 and 32 bytes are a prefix of block 0; 64 bytes (a Pallas
challenge, `proof/reductions/sumcheck.rs:20-24`) are blocks 0 and 1.
Proof of work of the reduction, the ring switch and the opening: `work_seed` =
`suite::domain("Halo2 BitZ opening proof of work v1")` ‖ the 32-byte `state.finalize()` ‖ `bits`
as `u32` LE (`:85-89`); `valid_work` = the first 8 bytes LE of the digest of `seed ‖ nonce u64 LE`
have at least `bits` leading zeros (`:91-94`); `first_nonce` searches `0..=u64::MAX` and `grind`
panics with `"exhausted proof of work nonce space"` on `None` (`:96-120`).
Proof of work of the circuit transcript (`proof/reductions/sumcheck.rs:46-64`): a 32-byte sample,
`suite::domain("zcash/halo2-blake2s-bitz/work/v1")` ‖ sample ‖ nonce; the first 4 bytes LE have at
least 10 leading zeros; `(0..).find(..).unwrap()`.
Salts (`pcs/commitment.rs:105-107`, `:443-445`, `:544-549`): the salt of column `j` is the 32 bytes
at byte position `32·j` of `suite::salts(seed)`, that is, block `j` of the stream.

## 2. The model: where each use is stated, and what changes

The ROM layer has one oracle specification with five oracles (today `blake3` of the tracked
`PQZcash/Hinoki/Blake3.lean`): `transcript : Context × List UInt8 → Block` (64 bytes),
`merkleLeaf`, `merkleSaltedLeaf`, `merkleNode : List UInt8 → Digest` (32 bytes),
`bindingWeights : Digest × ℕ → Block` (the keyed stream, used by the ZK layer as the stream of the
salts). Every chain round of an attempt (a sample, a digest before a search, a work hash) is one
query to `transcript`.

### 2.1 Contexts and domains

* Today: `Context` (7 values) with `Context.string`, and `blake3Input` maps a query to a BLAKE3
  mode (derive-key context string or key), an input and a block; `blake3Input_injective`.
* Now: seven labels, with `circuitWork` = `"zcash/halo2-blake2s-bitz/work/v1"`. When this was
  written they were the labels of the BLAKE3 table; since then four of the labels of the
  chains are the `v2` strings of common `2b8f971e4` (`Context.label`), and the BLAKE3 table
  keeps the earlier ones. A query
  `(context, x)` of `transcript` stands for BLAKE2s with personalization `HinokiS1` on
  `u64le(len label) ‖ label ‖ x`. The Merkle oracles stand for BLAKE2s with personalization
  `HinokiL1`, `HinokiA1`, `HinokiN1` on their input. Distinct queries stand for distinct calls:
  the personalization separates the four functions (`HinokiS1` is none of the tree
  personalizations); under `HinokiS1` the length prefix makes `(label, x) ↦ message` injective
  for labels shorter than `2^64` bytes, and the seven labels differ. New file
  `ZK/Blake2s.lean`: `blake2sInput`, `domainMessage_inj`, `blake2sInput_injective`.

### 2.2 The squeeze

* Today: an answer of `transcript` is the first 64-byte XOF block of the hash of the state; a
  sample reads a prefix of it (`Transcript.sample`, `n ≤ 64`); a digest is its first 32 bytes.
  (BLAKE3's 32-byte hash is the first half of its first XOF block, so one oracle was both.)
* Rust now: a sample is `B_i(H0(D(state ‖ 1 ‖ n)))` for the blocks `i` it reads: `D` the
  labelled digest, `H0` the stream root, `B_i` the block hash. Three nested calls, every one with
  a 32-byte output; all blocks of one sample depend on the state through 32 bytes.
* The faithful ROM model would have `D`, `H0` and `B_i` as random functions: a sample is a digest
  round, a root round whose input is the answer of the digest round, and one block round for each
  block, whose input is the answer of the root round and the index. In the abstract layer these
  are rounds of the shape of a search of `OpenShape` (`OpenWork.lean`): input `winp (dg x) k`
  with `x` an earlier block of the stage, injective in the seed and in `k`. So
  `openClean_of_shape` and `fiatShamir_open_forget_error_bound` would apply unchanged, and the
  cost would be the existing seed term `N * (q + N) / 2 ^ 256` with `N` counting two more rounds
  for each squeeze: a guess of the digest or of the root by a query of the cache (`q / 2 ^ 256`
  for each), or two equal digests or roots in an attempt. What would have to change is the
  concrete layer between: `WStep` has two kinds of step (`coin`, `work`), and a squeeze whose
  rounds are derived queries read by the prover is a third kind, through `WorkSchedule`,
  `SearchTape*`, `OpenWorkRounds` (`weave`), `OpenWorkLayout`, `WorkChains`, `WorkChainsShape`
  and the 937-squeeze layout of `RecoverySites`. That is not a re-instantiation.
* The model chosen: **`expand` is taken to be its input digest for block 0.** An answer of
  `transcript` is 32 bytes, the digest `D` of the query. A sample of `n ≤ 32` bytes is the first
  `n` bytes of the answer at `state ‖ 1 ‖ n` (`Transcript.sampleQuery`), where the Rust hashes
  that digest twice more (`H0`, `B_0`). A digest before a search and a work hash are the answer
  itself, exactly as in the Rust. **A sample of 64 bytes is two samples of 32 bytes of the
  model**, one round each, where the Rust reads blocks 0 and 1 of one stream. This is the old
  idealization in new clothes: the old model took the 64 bytes of a BLAKE3 block as independent
  of every other answer although they depend on the state through a 32-byte chaining value
  (`Blake3.lean`, module docstring).
  (Superseded: §7 has the faithful model, and this idealization is gone.)
* Why this and not the faithful one: it needs no change of the abstract ROM theorems and none
  of the schedule machinery, and what it omits has the size of terms the bound already has.
  With `S` squeezes in an attempt (`n₀ + 978`), the faithful model adds at most
  `2 * c * S * (X + S) / 2 ^ 256` (digest and root of each squeeze against `X` entries and
  against each other), against the present `8 * c * X * T / 2 ^ 256` with `T ≥ 1.9 · 10^8`.

Lean files: the tracked `Transcript.lean` (`sample`, `sampleQuery`, `digestQuery`,
`leadingZeros`, binding lemmas) is replaced for the ZK layer by a new `ZK/Blake2sTranscript.lean`
with 32-byte answers; `Blake3Format.lean`, `Blake3Trees.lean`, `Blake3Open.lean`,
`Blake3Bridge.lean` (`sampleQuery 64` → `sampleQuery 32`, `card_block = 2 ^ 512` → `2 ^ 256`).

### 2.3 Sample sizes in blocks

| Rust sample | where | today | now |
|---|---|---|---|
| 16 bytes, `F128` | `BlockField.f128OfBlock`, `posOfBlock` | first 16 of 64 | first 16 of 32 (half a block) |
| 8 bytes, a prime candidate | `RustDecoder.rustDec`, `.primes` | first 8 of 64 | first 8 of 32 |
| 32 bytes, a context or seed | `rustDec`, `.bytes`; `linkContext`; the seed of a circuit search | first 32 of 64 | the block |
| 64 bytes, a Pallas challenge | `BlockField.pallasOfBlock`, `rustDec`, `.pallas`; `Site.sample 64` in `RecoverySites.labelSites` | one block, one round | **two blocks, two rounds**: `rustCnt (.pallas n) = 2 * n`, `pallasOfBlocks b₀ b₁` = the LE integer of `b₀ ‖ b₁`; the law is still `Sampling.castLaw (2 ^ 512)` |
| `Fq2` challenge (16 bytes, rejection loop) | `fq2 : Block → Fq2`, a parameter | one block | one block (32 bytes) |
| header coins | `HeaderReading.decH`, a parameter | one block for each sample | one block for each sample; a header coin of 64 bytes is two samples of the reading |

So the step list of Recovery has `674 + 41 = 715` samples (41 Pallas challenges), the first
stage `n₀ + 772` squeezes (was `n₀ + 731`), the stages `66` and `140` as before, an attempt
`n₀ + 978` squeezes (was `n₀ + 937`). `Site.good` asks `n ≤ 32`. The 414 searches, their bits and
caps do not change. Files: `BlockField.lean`, `RustDecoder.lean`, `RustDecoderBias.lean`,
`RustDecoderLaw.lean`, `RecoverySites.lean`, `RecoveryAtWork.lean` and the numerals after them.
`Sampling.lean` states the samplers of the prover's pads (64 bytes from a stream for a Pallas
pad); the pads are uniform randomness of the model, and only its prose names the hash.

### 2.4 Tree hashes

32 bytes before and after. Node input `left ‖ right`, salted leaf `salt ‖ row` (16 bytes for
each field element): unchanged (`Trees.lean`: `saltedLeafBytes`, `merkleLevels`; `RootGuess.lean`:
`nodeBytes`, `rootGuess`, `treeRoot`). The model keeps `Merkle.OpenedRow` and `Merkle.Opening` as
data of a proof; they move to a new `ZK/Blake2sMerkle.lean`. The denominators `2 ^ 512` of
`rootGuess` and `nodeGuess` count pairs of 32-byte digests (a node input), not 64-byte answers.

### 2.5 Salts and pads

* Today: the stream oracle `bindingWeights : Digest × ℕ → Block`; block `i` of the stream of a
  seed holds the salts of columns `2 i` and `2 i + 1` (`SaltSeedBlake3.streamSalt`,
  `saltBlocks h = (2 ^ h + 1) / 2`). The keyed BLAKE3 had no label, so the salt stream was the
  weights' function under another key.
* Now: the salt stream has its own label, so it is its own oracle `rowSalts : Digest × ℕ →
  Block`, which stands for block `i` of the stream keyed by the seed with the label
  `Hinoki/S1/row-salts`. A block is one salt: `saltBlocks h = 2 ^ h`, `streamSalt B j = B j`,
  and `blake2sSaltExpand_uniform` is the uniformity of distinct places. Idealization (as
  before, one call fewer): block `i` is a random function of the seed and `i`, where the Rust
  hashes the stream root, a keyed hash of the label. The seed terms keep their form;
  `nb = saltBlocks 17 + saltBlocks 16` is `196608` (was `98304`).
* The pads (`suite::masks`), the weights (`suite::weights`) and the witness masking are not oracles
  of the model: pads are exactly uniform prover randomness, as before. Label separation of the three
  streams removes a caveat (one seed used for two streams gives independent streams) that the model
  never needed. Files: `SaltSeed.lean` (generic, prose only), `SaltSeedBlake3.lean` →
  `SaltSeedBlake2s.lean`, `SaltSeedOpen.lean` (prose only).

### 2.6 Proof of work

* `grind`: the digest round asks `Transcript.digestQuery`, and its 32-byte answer is the seed
  (today: the first 32 bytes of a 64-byte answer, `blockSeed`). The work hash is
  `(.openingWork, seed ‖ bits u32 LE ‖ nonce u64 LE)` (`blake3WorkQuery` → `blake2sWorkQuery`),
  tested on its first 8 bytes (`blake3WorkOk` → `blake2sWorkOk`, `Transcript.leadingZeros 8`).
  Same framing as the Rust; the probability `2 ^ (-bits)` and the seed guess `2 ^ (-256)` are
  unchanged (`blockSeed_prob_le` is now the probability of one block).
* Circuit transcript: a 32-byte sample is the seed, the work hash is `(.circuitWork, seed ‖
  nonce)` tested on 4 bytes with 10 bits (`SearchTapeOverflow.circuitWorkOk`,
  `OpenWorkChains.workQuery₂`). The context string changes.
* Search space: the model's nonce is below `2 ^ 64` (`Blake2sKVal`, tapes of at most `2 ^ 64`
  blocks) and its caps (`2 ^ 16` compact, `2 ^ bits * 128` opening, `2 ^ 10 * 128` circuit) are
  far below; an attempt of the model fails at a cap. The Rust's panic at the end of
  `0..=u64::MAX` is an event beyond every cap of the model; the prose that says "no cap" of the
  18 opening searches becomes "no cap below `2 ^ 64`". Files: `Blake3Work.lean`,
  `Blake3WorkRetry.lean`, `Blake3OpenWork.lean`, `OpenWorkChains.lean`, `OpenWorkLayout.lean`,
  `WorkChains.lean`, `WorkChainsShape.lean`, `SearchTapeOverflow.lean`, `RecoverySites.lean`.

## 3. The effect on ε

The distance of the final corollary is
`blake3SaltSeedBound 17 16 c q₁ q₃ + blake3OpenWorkBound 17 16 N₁ N₂ N₃ c q₁ q₃ 0`
(`RecoveryAtWorkBound.lean`), bounded by `c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`,
`X = Q₁ + Q₃ + c * (T + 2 ^ 19)`, `T = N₁ + N₂ + N₃`.

| term | denominator and why | change |
|---|---|---|
| hiding of the leaves, `(c m (q₁ℓ + q₃ℓ) + C(c m, 2) + C(c, 2) m²) / 2^256` | 32-byte salts | none |
| `prog`: `qτ * rootGuess 17 n` | `rootGuess = 1/2^256 + … / 2^512`: a 32-byte root; pairs of 32-byte digests | none |
| `prog`, `junk`: `(m ql + C(m, 2)) / 2^256` | 32-byte salts | none |
| `junk`: `qn * nodeGuess h n` | `… / 2^512`: pairs of 32-byte digests | none |
| seed term `N (q + N) / 2^256` (`blake3SeedBound`) | the 32-byte seed of a search: the first half of a 64-byte answer today, the answer now | value unchanged; `N` grows by 41 |
| salts `2 c ((q₁κ + (c - 1) nb) * 2 / 2^256 + 1 / 2^256) + c (q₁κ + q₃κ) * 2 / 2^256` | 32-byte seeds | `nb` 98304 → 196608; still below the `8 c X / 2^256` it is rounded to (`nb < 2^19`) |
| `εint` | `0` | none |

No term of the chain of the final corollary had a `2^512` from a 64-byte answer. The only such
terms are outside that chain: the one-commitment format (`Blake3Format.lean`,
`Blake3Forget.lean`, `Blake3Bridge.lean`, `RoundsToy.lean`), whose prior-hit term
`(n - 1) / |Block|` becomes `(n - 1) / 2^256` (was `/ 2^512`), through `card_block`.

Closed form: unchanged, `c * X * (2 ^ 21 + 8 * T) / 2 ^ 256` (`9 * 196608 + 18 ≤ 2 ^ 21` as
before), with `T = n₀ + 978 + recoverySearchBlocks 128 recoveryBits = n₀ + 193463664` (was
`n₀ + 193463623`): `41` more blocks.
Number: for `n₀ ≤ 2^16`, `T ≤ 193529200`, `2^21 + 8 T = 1550330752 < 2^30.6`,
`X ≤ 2^65 + 2^10 * (193529200 + 2^19) < 2^65.0001`, so `c * X * (2^21 + 8 T) < 2^105.6 ≤ 2^106`
and the bound stays **at most `1 / 2 ^ 150`** at `c ≤ 2^10`, budgets `≤ 2^64`, `R₀.nh ≤ 2^16`.
Before: `1 / 2 ^ 150` with `T ≤ 193529159`.

Completeness: the probabilities of a search reaching its cap, of a zero coin and of the public
check do not depend on the size of an answer (a work hash passes with `2 ^ (-bits)`; a Pallas
coin has the law `castLaw (2 ^ 512)` from two blocks; an `F128` coin is uniform). Their numerals
are to be re-proved, not expected to move.

## 4. Stop conditions

(i) The numeric bound is not worse than `1 / 2 ^ 128`: it stays `1 / 2 ^ 150`.
(ii) The change is a re-instantiation with 32-byte blocks: a new oracle specification and
transcript encoding, `sampleQuery 32`, one more round for each Pallas challenge. No abstract ROM
theorem changes. The faithful three-call squeeze is not done; §2.2 says what it needs (a third
kind of schedule step, not a new abstract theorem) and what it would cost. (It was done
afterwards: §7.)

Phase B proceeds.

## 5. Idealizations of the hash layer that remain (for the docstring of the final corollary)

The list after §7. Items 1 and 2 of the list of Phase B (the squeeze as the identity on the
digest, and a 64-byte sample as two samples) are gone.

1. BLAKE2s under distinct personalizations, under distinct keys and under distinct tree
   parameters (the stream root, the stream blocks) is modelled as independent random
   functions; the compression function is not modelled.
2. The salt stream is a random function of (seed, block index); the stream root is not a call
   (§2.5, §7.3). Both seeds are drawn at the start of an attempt.
3. Pads, masks, the witness masking and the key digests are not hash calls of the model.
4. Caps on the 58 searches whose Rust search space is `0..=u64::MAX` (the 18 of the opening) or
   unbounded in the source (the 40 of the circuit transcript).
5. Not of the hash but of the transcript, unchanged: a message is absorbed after the nonce of
   the search before it; the context of the ring-switch chain is read from the block of the
   squeeze before it. New with §7: the round of the second block of a Pallas challenge is a
   round of the model with a message of the prover, and that message is not hashed.
6. The formats without searches (`Blake2sFormat.lean`, `Blake2sOpen.lean`, the layouts by rules
   of `Blake2sChains.lean`) still ask one labelled digest for a sample. The final corollary
   and the endpoints with searches are not stated over them.

## 6. Phase B: what was done

This section is the state after Phase B. §7 supersedes it where it says that a sample is one
query, that a Pallas challenge is two samples of 32 bytes, that `Site.good` asks `n ≤ 32`, and
in the value of `T`.

New files (namespace `PQZcash.Hinoki.ZK`): `Blake2s.lean` (the five oracles, `Context`, `Digest`,
`Block`, `blake2sCall` and `blake2sCall_injective`), `Blake2sTranscript.lean` (the transcript
with 32-byte answers), `Blake2sMerkle.lean` (the hashes and the check of an opening). The
tracked `PQZcash/Hinoki/{Blake3,Transcript,Merkle}.lean` are no longer imported under `ZK/`.

Files renamed: `Blake3X.lean` to `Blake2sX.lean` for `X` in `Bridge`, `ChainsBridge`, `Chains`,
`Forget`, `Format`, `OpenBridge`, `OpenLayout`, `Open`, `OpenWork`, `TreesBridge`, `Trees`,
`Work`, `WorkRetry`; `SaltSeedBlake3.lean` to `SaltSeedBlake2s.lean`.

Names renamed: every `blake3…` to `blake2s…` and `Blake3…` to `Blake2s…` (55 declarations of
`ZK/`), the oracle `bindingWeights` to `rowSalts`, `pallasOfBlock` to `pallasOfBlocks`,
`map_pallasOfBlock` to `map_pallasOfBlocks`, `map_pallasOfBlock_blk` to
`map_pallasOfBlocks_blk`, `pallasOfBlock_unitBlock` to `pallasOfBlocks_unitBlock`. Removed with
the halves of a 64-byte block: `rest_append`, `blockHalves`, `halvesEquiv`, `saltPlace`,
`saltPlace_injective`. New: `BlockField.pairEquiv`, `pairEquiv_val`, `RustDecoder.pallasLo`,
`pallasHi`, `rustDecoder_laws_pallas_one`, `NovelCheckMini.nullBlock`, `leNat_nullBlock`.

No abstract theorem changed. What changed in statements beyond the name of the oracle:

* `card_block` is `2 ^ 256`; the term `(n - 1) / 2 ^ 512` of `blake2sForgetBound` is
  `(n - 1) / 2 ^ 256` (one-commitment format only).
* A round samples 32 bytes: `sampleQuery 32` in `blake2sNext`, `blake2sInput`, `histNext`.
* `blockSeed b = b.toList`; `saltBlocks h = 2 ^ h` and `streamSalt B j = B j`.
* `BlockField`: `firstBytes n` for `n ≤ 32`; the Pallas coin `pallasOfBlocks b₀ b₁` reads two
  blocks and `map_pallasOfBlocks` gives `castLaw (2 ^ 512)`.
* `rustCnt (.pallas n) = 2 * n`; `labelSites` has two samples of 32 bytes for a Pallas
  challenge; `Site.good` asks `n ≤ 32`; the header samples are 32 bytes.
* Numbers: `715` samples of the step list (was `674`), `R₀.nh + 772` squeezes of the first
  stage (was `731`), `R₀.nh + 978` of an attempt (was `937`), `T = R₀.nh + 193463664`,
  `196608` salt blocks (was `98304`). The closed form and `1 / 2 ^ 150` are as before.

Citations: the lines of `suite.rs`, `transcript/mod.rs`, the hash parts of
`pcs/commitment.rs` and the work and sample functions of `proof/reductions/sumcheck.rs` are
now those of `8fd5d966`. The other citations of the Rust under `ZK/` were not moved
(`notes/rust-drift.md` has the map). The other notes and drafts still name the old files.

## 7. The three-call squeeze

Done after Phase B, on request: the observer of the model can now ask the three functions of
`suite::expand` that the observer of the Rust can ask.

### 7.1 The oracle model

No new oracle. The transcript oracle has two more contexts (`Blake2s.lean`):

```
inductive Context | … | streamRoot | streamBlock
def Context.label : Context → Option String        -- `none` for the two stream contexts
def Context.isChain (c : Context) : Bool           -- a transcript chain, not work or stream
def transcriptCall (context : Context) (input : List UInt8) : Blake2sCall
theorem blake2sCall_injective : Function.Injective blake2sCall
```

and the squeeze is three kinds of query (`Blake2sTranscript.lean`):

```
def streamRootQuery (digest : Digest) : Context × List UInt8 := (.streamRoot, digest.toList)
def streamBlockQuery (root : Digest) (i : ℕ) : Context × List UInt8 :=
  (.streamBlock, root.toList ++ toListLE 4 i)
def streamBlocks (root : Digest) (k : ℕ) : Blake2sComp (List Block)
def squeeze (q : Context × List UInt8) (n : ℕ) : Blake2sComp (List UInt8)
def sample (t : Transcript) (n : ℕ) : Blake2sComp (List UInt8 × Transcript)
theorem queries_squeeze, length_squeeze, streamRootQuery_inj, streamBlockQuery_inj
```

`sample t n` asks `t.sampleQuery n` (the state after the marker and the length), the root on
the answer, and the blocks `0, …, ⌈n / 32⌉ - 1` on the root; it absorbs the `n` bytes once. A
sample of 64 bytes is one digest, one root and two blocks.

### 7.2 The abstract layer and the machine

`OpenShape` and every abstract ROM theorem (`OpenWork.lean`) are unchanged: the root and the
blocks of a stream are seeded rounds, of the shape that a search already had (`winp (dg x) k`
on an earlier block `x` of the stage). What changed is the concrete layer:

* `WStep` (`WorkSchedule.lean`): `coin (lead : ℕ)` and `work (lead : ℕ) (ok : B → Bool)
  (cap : ℕ)`. A step first reads `lead` blocks that are not blocks of the game. The squeeze
  of the Rust is `coin 2`, a search on a digest `work 0`, a search of the circuit transcript
  (which samples its seed) `work 2`, and block `j ≥ 1` of a stream `coin 0` with the stage
  datum `blk = j` (`WStage.blk`).
* The stop rule of the game and the message of the prover are read at the first round of a
  `coin` step (`gateDue`, `SearchTape.lean`, `workMsg`). `stageOk steps n K bs` and
  `workGood n₁ n₂ n₃ K₁ K₂ K₃ g` take the lengths of the tapes: a stage that ran out of
  blocks at the gate of a step with lead blocks has not ended in order.
* The input of a seeded round is `seedQuery d k` for `k : SeedKind`
  (`work k | root | block i`, `OpenWorkChains.lean`), with the laws `seedQuery_seed` and
  `seedQuery_index`. `WStage.seedAt` says which earlier block seeds a round, and `roundOf`
  that position and kind determine the round. A later block of a stream extends the last
  sample of its chain (`extendLast`).
* `RecoverySites.lean`: a site `more i n`; a sample is `coin 2`; a Pallas challenge is
  `[sample 64, more 1 64]` (`pallas`); `closedSites_streams` proves the order of the blocks of
  every stream of the schedule; `Site.good` asks `n ≤ 64`.

### 7.3 The keyed streams

Not done the same way, and not cheap. The block function of a stream is shared by the squeezes
of the transcripts and the stream of the salts, so the salts would be queries of the
transcript oracle, while `seed_salts_error_bound` (`SaltSeed.lean`) needs an oracle that the
attempt does not ask otherwise (`hκ : qA κ = 0`). The salts stay a random function of
(seed, index). What an observer of the Rust can do that an observer of the model cannot is
written, with its probability, in the module docstring of `Blake2s.lean`: ask the block
function on the root of the salts (a keyed hash that is in no proof), ask the keyed hash under
the seed (uniform, not published), or see the root of the salts equal the root of a squeeze.
Each needs a guess of 32 bytes: terms of the form `(queries + squeezes) / 2 ^ 256`, not in
the bounds. Pads are not on the chain of the final corollary.

**Correction after review 7 (S3), 2026-12-26.** The cell-binding weights are on it in the Rust
and not in the model. The Rust derives them as `suite::weights(seed)` from a public transcript
sample (`proof/reductions/binary_sumcheck.rs`): a keyed root, then the block function that
every squeeze shares. In the model they are the free argument `bindWeight`, which asks no
oracle. So an observer of the Rust can recompute the weights from the stream functions and the
model's observer cannot. No term of ε charges this and no theorem shows that it costs nothing;
it is a fourth idealization of the hash item of the final corollary.

### 7.4 The effect on ε

The expectation was a small constant factor in the programming terms and no `Q²` term. It
holds, and for this reason: a seeded round costs through `blake2sSeedBound N q = N (q + N) /
2 ^ 256` only, which already counts every block of a stage as a possible seed, against every
query and against every other block. The digest and the root of a squeeze are two more blocks
of the stage. So no term is added, and `T` grows:

* lead blocks: `2 * n₀ + 1954`, two for each of the `n₀ + 937` squeezes and for the seed of
  each of the 40 searches of the circuit transcript (`recoveryWorkChains_leadBlocks`). The 41
  Pallas challenges are one squeeze each (they were two), so the coin rounds stay `n₀ + 978`.
* `T = 3 * n₀ + 193465618` (was `n₀ + 193463664`).

Closed form: unchanged, `c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`, `X = Q₁ + Q₃ + c * (T + 2 ^ 19)`.
Number: for `n₀ ≤ 2^16`, `T ≤ 193662226` (was `193529200`), `2^21 + 8 T = 1551394960`,
`c * X * (2^21 + 8 T) < 2^105.54 ≤ 2^106`: the bound stays **at most `1 / 2 ^ 150`** at
`c ≤ 2^10`, budgets `≤ 2^64`, `R₀.nh ≤ 2^16`. The value moves from about `2^-150.470` to
about `2^-150.469`.

### 7.5 Statements whose text changed

`WStep`, `WState.step`, `stageOk`, `stopWith`, `workGood`, `weaveView`, `WStage` (field
`blk`), `WorkChainLayout.Valid` (`chain_ne`, `last_ne` say `isChain`),
`WorkChainLayout.openShape` and `openShape_weave` (`seedQuery`, `SeedKVal`), `rustWorkChains`
(argument `blk₁`), `Transcript.sample`, `Site`, `Site.step`, `Site.good`, `labelSites`,
`searchBlocks`, `searchBlocks_eq_sum`, `recoveryWorkChains_searchBlocks`,
`recoverySearchBlocks cap bb n₀`, `recoverySearchBlocks_le`, `recoverySearchBlocks_final`,
`recoveryBlocks_final`, `recovery_sites_error_bound_le`, and the numeral `T` in
`recovery_final_rom_successOnly_finite_security`, `recovery_final_error_bound_le`, the
completeness theorems of `RecoveryFinalComplete{,Tier2}.lean` and
`RecoveryAtInstancePublish.lean`. The numeric corollary
`recovery_final_rom_numeric_successOnly_finite_security` has the same text. The miniatures:
`miniWorkChains` has `coin 2` and a circuit search `work 2`, and `miniWorkChains_searchBlocks`
has hypotheses on the numbers of squeezes (`n₁ ≤ 4041`, `n₂ ≤ 15`, `n₃ ≤ 15`).

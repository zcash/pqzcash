# Rust drift: `aebabca8` → `8fd5d966` (branch point of `hinoki-zk-placement-s`)

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Written 2026-12-25. Repository `zakura-core/common`, crates `crates/hinoki` and
`crates/orchard`. Old revision: `aebabca8` (2026-12-22), the one the Lean model and
`placement-s-impact.md` were written against. New revision: `8fd5d966` (`main`, 225 commits later;
36 touch `crates/hinoki`, 94 touch `crates/orchard`).
`git diff --stat aebabca8 HEAD`: hinoki 64 files, +7461/−1369; orchard 59 files, +8417/−2108.

Status words used below: **unchanged**, **moved only** (same text, new line), **renamed only**
(same text after `Blake3Transcript`→`Blake2sTranscript`, `blake3::Hasher`→`blake2s_simd::State`,
`std::`→`core::`), **behaviour changed**.

## 0. Headline: two changes the Lean model must absorb, one of which blocks the Rust change

**H1. No production Recovery key has the geometry the model proves zero knowledge for.** The model
fixes `packed_log 15` (32,768 words, 256 final words), 30,231 data words, trees of height 17 and 16,
37 and 28 queries, DEEP `[6,6,5,5]`/`[5,5,5]`, 1,136 disclosed values. At HEAD every Recovery
relation commits more than `2^15 − 2048 = 30,720` words, so `Policy::new` (`pcs/beep/mod.rs:89-90`,
`packed_log.max(ceil_log2(data_words + PAD_WORDS))`) moves it to `2^16` or `2^17`. Measured at HEAD
(probe in `HinokiKey::from_relation`, see §8):

| key (transcript domain) | ladder | `packed_log` | `data_words` | frame | disclosed values | queries | DEEP samples | tree heights | lists | fold work | batch work |
|---|---|---|---|---|---|---|---|---|---|---|---|
| IronwoodJoinSplit N=2 (`zcash/ironwood-bitz-signed-recovery/native-pallas/v1`), pinned key | `6-8~14-10` | **16** | **32,460** | `d0 12 04 76 03 38` | 1,410 | 38 / 28 | `[6,6,6,5]` / `[5,5,5]` | 18 / 17 | 5736 / 456 | 18 / 17 | 13 / 9 |
| IronwoodJoinSplit N=5 (same domain), pinned key | `6-8~14-10` | **17** | **73,449** | `d1 12 04 76 03 38` | 1,926 | 38 / 28 | `[6,6,6,6]` / `[6,5,5]` | 19 / 18 | 6373 / 469 | 19 / 18 | 13 / 9 |
| OrchardRecovery (`zcash/orchard-recovery/native-pallas/v1`) | `6-8~14-10` | **16** | **36,581** | `d0 12 04 76 03 38` | 1,410 | 38 / 28 | `[6,6,6,5]` / `[5,5,5]` | 18 / 17 | 5736 / 456 | 18 / 17 | 13 / 9 |
| SaplingRecovery (`zcash/sapling-recovery/native-pallas/v1`) | `6-8~14-10` | **16** | **51,931** | `d0 12 04 76 03 38` | 1,410 | 38 / 28 | `[6,6,6,5]` / `[5,5,5]` | 18 / 17 | 5736 / 456 | 18 / 17 | 13 / 9 |
| key switch authorization (`zcash/ironwood-key-binding/native-pallas/v1`), device prover | `4-7~12-11`, `query_grinding 13` | 13 | 3,692 | `cd 0d 04 54 03 47` | 1,311 | 58 / 33 | `[5,5,5,5]` / `[5,5,5]` | 13 / 13 | 769 / 355 | 13 / 13 | 10 / 9 |
| for reference: the model's geometry (old N=2 key) | `6-8~14-10` | 15 | 30,231 | `cf 12 04 76 03 38` | 1,136 | 37 / 28 | `[6,6,5,5]` / `[5,5,5]` | 17 / 16 | 4780 / 430 | 17 / 16 | 13 / 9 |

"Tree height" is `log2(positions)`: positions are 262,144 / 131,072 at `2^16` and 524,288 / 262,144
at `2^17`. The policy function itself did not change (§3): a test key of HEAD that happens to have
`packed_log 15` (`data_words 24,376`, built by one of the `rejects_a_key_that_omits_…` tests) prints
exactly the model's row (frame `cf 12 04 76 03 38`, 1,136 disclosed values, 37/28,
`[6,6,5,5]`/`[5,5,5]`, lists 4780/430, work 17/16 and 13/9). What changed is the input: the
relations grew.

Consequences:

* Placement S (`RecoveryS.recoveryS`, `LayoutS*.lean`, `coverage.md` §4.3) is defined on 32,768
  words in 256 blocks and needs `start = 2^15 − data_words ≥ 2048`. The Lean bound
  `dataWords ≤ 30720` (`RecoveryCompact.lean:231-243`) is false for all four Recovery relations at
  HEAD, and with it the purpose of `hwords : words ≤ 29853` (`RecoveryFinal.lean:194,221,412,519`;
  `RecoveryAt.lean:86-87` derives the bound from it with 867 other committed words). How the
  committed words of HEAD split into witness words and the rest was not measured.
* `Geometry.recovery` (`Disclosures.lean`: 256 final words, queries 37/28, DEEP `[6,6,5,5]`,
  `viewCount 1136`), `recoveryBitsList` (`RecoveryPolicyBits.lean:53-54`) and the counts of
  `RecoverySites.lean` describe a proof that HEAD no longer produces for any pinned key.
* Gate 1 (`RESULTS-S.md`: rejection 2 in 10^6, 2.74 ms) was measured at `small@30231^S` only.
* For N=5 the opening discloses 1,926 values, more than the 1,776 pads of S. The Rust's own
  criterion is `view_count ≤` number of pads (`Policy::new`, `pcs/beep/mod.rs:131-132`, against
  the 2,048 pads of the seeded mask), so S as designed cannot cover that key whatever the block
  count.
* A `Policy::new` validation that "rejects profiles S does not cover" would reject every
  production Recovery key; "the Recovery profile switched to S" (Phase 3) cannot be done with the
  designed S.

This is the STOP condition of the task ("upstream changed something that makes a decision above
impossible"): the decision "placement S replaces the seeded mixer for the Recovery profile" has no
production key to apply to. **No Rust was changed** (§9). Options for the owner are in §7.

When did it happen: not established by building intermediate revisions. Evidence: the stored
fixture `crates/orchard/src/circuit_data/circuit_proof_test_case_ironwood_recovery.bin` grows from
66,386 to 74,236 bytes at `c0cf82a7` (2026-12-21, "use BLAKE2b-288 for the Ironwood recovery
tree"), which fits a move to `2^16` there; later commits changed the tree hash again
(`44664a2e` BLAKE2s-256, `6df666b7` shared parent rounds, `55cb323d` position-bound hashes) and the
proof stayed near 70 KB (69,696 bytes at HEAD; 63,726 at `aebabca8`). `c0cf82a7`, `a96b3166`
(BLAKE2s transcript) and `81ff229e` (2 or 5 notes) are not ancestors of `aebabca8`, although their
author dates are earlier: they were merged into `main` after it. `aebabca8` itself is an ancestor
of HEAD. Upstream also dropped the sentence "Johnson slacks that sample 37 and 28 codeword rows" from the
doc comment of `PROFILE`.

**H2. The hash is BLAKE2s, not BLAKE3** (commit `a96b3166`, PR #981, then #982, #1022). Every
transcript, the squeeze, the proof of work, the Merkle tree, the salt/pad/weight streams and the
key digests changed function; the structure (domains by name, absorb framing, sample framing,
order of absorbs and samples, search predicate) did not. Details in §1. The Lean files named
`Blake3*.lean`, `SaltSeedBlake3.lean` and the oracle interface "answers are 64-byte blocks"
(`RecoveryFinal.lean` docstring) model a function the Rust no longer calls.

Everything else the model reads is unchanged or moved (§2–§6): the BEEP opening
(`prove_or_verify`), the compact mask, the policy and its security computation, the proof
encoding and header, the five transcript domains, the Pallas side, the GKR and ring-switch
reductions. The mask and the opening were not redesigned.

## 1. Hash and transcript

New file `crates/hinoki/src/suite.rs` (145 lines), "Hinoki BLAKE2s suite":

* `suite::domain(label)` (`suite.rs:10-16`): BLAKE2s-256 state with personalization
  `PERSONAL = b"HinokiS1"` (`:6`), then `len(label)` as `u64` LE, then the label. Replaces
  `blake3::Hasher::new_derive_key(label)`.
* `suite::expand(state)` (`:19-21`): the squeeze. `root = BLAKE2s(key = "", node_offset =
  0xFFFF·2^32, message = state.finalize())`; output block `i` (32 bytes) is
  `BLAKE2s(fanout 0, depth 0, leaf length 32, node_offset = 0xFFFF·2^32 | i, inner length 32;
  message = root)` (`:47-87`), i.e. BLAKE2Xs with unknown output length. Replaces
  `finalize_xof()` of BLAKE3, whose blocks are 64 bytes. A sample of 64 bytes is now two blocks,
  of 16 bytes half a block, of 8 bytes a quarter; each call of `fill_sampling_bytes` starts a new
  stream at block 0.
* Keyed streams (`:25-33`): `salts(seed)`, `masks(seed)`, `weights(seed)` =
  `Reader::new(key = seed, message = label)` with labels `"Hinoki/S1/row-salts"`,
  `"Hinoki/S1/field-masks"`, `"Hinoki/S1/binary-weights"`. Replace
  `blake3::Hasher::new_keyed(seed).finalize_xof()`, which had no label: before, a salt stream and
  a pad stream differed only by their seeds; now the label separates them as well.

`crates/hinoki/src/transcript/mod.rs` (`Blake3Transcript` → `Blake2sTranscript`;
`transcript/blake3_neon.rs` deleted, `transcript/blake2s_neon.rs` new, aarch64 only):

| item | old line | new line | status |
|---|---|---|---|
| domain of the circuit transcript `"Halo2 BitZ circuit proof v1"` | 29 | 32 | string unchanged; `with_domain` (`:35-37`) is now `suite::domain` — behaviour changed (H2) |
| `absorb_slice`: marker `0`, length `u64` LE, message | 36-38 | 39-41 | unchanged |
| `absorb_fields` (batched, same bytes) | 41-62 | 44-65 | unchanged |
| `fill_sampling_bytes`: absorb marker `1` and length `u64` LE, squeeze, absorb the output | 64-70 | 67-73 | framing unchanged; the squeeze is `suite::expand(&self.0).fill` — behaviour changed (H2) |
| `field` (16 bytes), `fields` | 72-80 | 75-83 | unchanged |
| `work_seed`: domain `"Halo2 BitZ opening proof of work v1"` ‖ 32-byte state digest ‖ `bits` `u32` LE | 82-86 | 18, 85-89 | string unchanged; BLAKE2s (H2) |
| `valid_work`: first 8 bytes LE of `H(seed ‖ nonce u64 LE)` have `≥ bits` leading zeros | 88-91 | 91-94 | unchanged predicate; BLAKE2s |
| `grind` | 93-118 | 96-120 | **behaviour changed**, small: the search is `first_nonce` (`:96-107`) over `0..=u64::MAX` and `grind` panics with `"exhausted proof of work nonce space"` when it returns `None`; before it was `(0..).find(..).unwrap()`. Still the least valid nonce, still absorbed as 8 bytes LE (`:118`). No cap below 2^64. |
| `check_work` | 120-125 | 122-127 | unchanged |

Circuit-side proof of work, `crates/hinoki/src/proof/reductions/sumcheck.rs`: `WORK_BITS = 10`
(13 → 14, unchanged); `work` (45-51 → 46-52): a 32-byte sample, then
`suite::domain("zcash/halo2-blake2s-bitz/work/v1")` ‖ sample — **the domain string changed**
(was `"zcash/halo2-blake3-bitz/work/v1"`); `valid_work` (first 4 bytes LE, 10 leading zeros),
`grind` (`(0..).find`, uncapped) and `check_work` at 54-72 are unchanged.

Merkle tree and salts, `crates/hinoki/src/pcs/commitment.rs` (the file was reworked: −161/+93
substantive lines; the NEON batch hasher is gone):

* `Hash = [u8; 32]` (`:17`), new alias `Seed = [u8; 32]` (`:19`) for salts and seeds. In between
  (#982) the hash was 36 bytes (BLAKE2b-288); at HEAD it is 32 again (#1022).
* Node, test leaf, salted leaf: BLAKE2s with personalization `"HinokiN1"`, `"HinokiL1"`,
  `"HinokiA1"` (`:340-348`), replacing BLAKE3 `derive_key` of `"Halo2 BitZ codeword Merkle node
  v1"`, `"… leaf v1"`, `"Halo2 BitZ salted codeword Merkle leaf v1"`. A node hashes
  `left ‖ right` in one block (`hash_node`, 435 → 370); a salted leaf hashes the salt, then the
  column (`hash_salted_leaf`, 447 → 386). Order unchanged.
* Row salts: `suite::salts(seed)` at byte position `row·32` (80-81 → 105-106; 504-505 → 443-444;
  605-610 → 544-549). Same positions, new stream (labelled, H2).

Other digests: key digest `suite::domain("zcash/halo2-hinoki/key/v2")` (`proof/mod.rs:157`),
relation digest `suite::domain("zcash/halo2-bitz/native-pallas-key/v1")` (`proof/keygen.rs:151`),
witness masking `suite::domain("Halo2 BEEP compact mixer v1")` ‖ seed, then `suite::expand`
(`pcs/beep/compact_mask.rs:53-57`, `:136`). Strings unchanged, function changed.

Lean files that read this: `Blake3Chains`, `Blake3Open`, `Blake3OpenWork`, `SaltSeedBlake3`,
`SaltSeedOpen`, `BlockField`, `Sampling`, `WorkChains`, `WorkChainsShape`, `OpenWorkChains`,
`OpenWorkLayout`, `RecoveryRom*`, `SearchTapeOverflow`, and the docstring of
`recovery_final_rom_successOnly_finite_security` (64-byte answers).

## 2. The five transcript chains and the searches of a proof

The five domains are unchanged: `"Halo2 BitZ circuit proof v1"` (`transcript/mod.rs:32`),
`"Halo2 BEEP witness binding v1"` (`pcs/beep/mod.rs:260`, run twice per proof, two 16-byte samples
each), `"Halo2 BitZ Akita reduction v1"` (`pcs/mod.rs:36`), `"Halo2 BitZ ring switch v1"`
(`pcs/mod.rs:370`, `:417`), `"Halo2 BEEP opening v1"` (`pcs/beep/mod.rs:595`).

Measured at HEAD, one honest proof per key (probe on `with_domain`, `fill_sampling_bytes`, both
`grind`s; §8). "Compact" = searches of `Exchange::challenge` in the Akita and ring-switch chains.

| key | circuit searches (10 bits) | Akita chain: searches by width | ring-switch chain: searches by width | compact total | opening | all |
|---|---|---|---|---|---|---|
| model (old N=2, `RecoverySites.lean`) | 40 | — | — | 356 = 351×2 bits + `[4,5,6,8,9]` | 18 | **414** |
| IronwoodJoinSplit N=2 | 40 | 306×2, 1×5, 1×8 | 46×2, 1×4, 1×6, 1×9 | 357 = 352×2 + `[4,5,6,8,9]` | 18 | **415** |
| IronwoodJoinSplit N=5 | 44 | 340×2, 1×5, 1×8 | 49×2, 1×4, 1×7, 1×9 | 394 | 18 | **456** |
| OrchardRecovery | 41 | 323×2, 1×5, 1×8 | 41×2, 1×4, 1×6, 1×9 | 369 | 18 | **428** |
| SaplingRecovery | 43 | 323×2, 1×5, 1×8 | 42×2, 1×4, 1×6, 1×9 | 370 | 18 | **431** |
| key switch authorization | 34 | 255×2, 1×5, 1×8 | 40×2, 1×4, 1×6, 1×9 | 300 | 18 | **352** |

So `hinokiCompactBits = replicate 351 2 ++ [4,5,6,8,9]` (`Blake3OpenWork.lean:166`) is
`replicate 352 2 ++ [4,5,6,8,9]` for the N=2 key at HEAD; `356 + 18 + 40 = 414`
(`RecoverySites.lean`, `recovery_site_counts`) is `357 + 18 + 40 = 415`. Which call gained the one
2-bit search was not traced (the candidates are the rounds that depend on `packed_log`).

Widths of the 18 searches of the opening (`recoveryBitsList`, `RecoveryPolicyBits.lean:53-54`):

| key | widths |
|---|---|
| model | `[13,17,13,17,13,17,13,17,13,18, 9,16,9,16,9,16,9,18]` |
| N=2, OrchardRecovery, SaplingRecovery (`2^16`) | `[13,18,13,18,13,18,13,18,13,18, 9,17,9,17,9,17,9,18]` |
| N=5 (`2^17`) | `[13,19,13,19,13,19,13,19,13,18, 9,18,9,18,9,18,9,18]` |
| key switch | `[10,13,10,13,10,13,10,13,10,13, 9,13,9,13,9,13,9,13]` |

`recoveryBits_le : recoveryBits i ≤ 18` is false for N=5 (19 bits). Samples of 16 bytes of the
opening chain between consecutive searches, N=2 at HEAD:
`[0, 9, 1, 13, 1, 13, 1, 12, 1, 8, 38, 46, 1, 11, 1, 11, 1, 6, 28]` (202 in all; 206 for N=5).

Other samples, N=2 at HEAD: circuit chain 41 of 32 bytes (40 work seeds and the context of
`prover.rs:115-116`), 41 of 64 bytes, 47 of 16 bytes; Akita chain 382 of 16 bytes and a variable
number of 8-byte samples (77 in the measured proof, 7 for N=5: the prime rejection loop); ring-switch
chain 200 of 16 bytes and 2 of 32 bytes (the cell-binding seed, `binary_sumcheck.rs:949-950`, and the
context, `pcs/mod.rs:596-600`).

The table `labelSites` of `RecoverySites.lean:277-337`, entry by entry (paths under
`crates/hinoki/src`):

| label | old location | new location | status |
|---|---|---|---|
| `headerWork` | `proof/prover.rs:66` (search), `:67` (batch), `proof/reductions/sumcheck.rs:39-43` | `prover.rs:82`, `:83`, `sumcheck.rs:40-44` | moved only (the function around it is new: `prove_with_advice`, `prover.rs:58-143`; `prove_circuit_with_binary` at `:37-54` calls it) |
| `pallasRound` | `proof/reductions/pallas_gate_sumcheck/mod.rs:204`, `masked_pallas.rs:219-230` | `:205`, `masked_pallas.rs:223-234` | moved only |
| `productOperands` | `masked_pallas.rs:274` | `:278` | moved only |
| `projection` | `masked_pallas.rs:406` | `:410` | moved only |
| `batchMix` | `masked_pallas.rs:302` | `:306` | moved only |
| `batchRound` | `masked_pallas.rs:331` | `:335` | moved only |
| `batchTerminal` | `masked_pallas.rs:357`, `:274` | `:361`, `:278` | moved only |
| `pallasFinal` | `masked_pallas.rs:371` | `:375` | moved only |
| `columns` | `proof/reductions/fp64_bit_sumcheck.rs:164` | `:168` | moved only |
| `fp64Round` | `proof/reductions/sumcheck.rs:142`, `:148` | `:143`, `:149` | moved only |
| `context` | `proof/prover.rs:99-100` | `:115-116` | moved only |
| `pallasQuotient` | `pcs/bitz/prime_fingerprints.rs:14-30` | `:14-30` | renamed only |
| `coordinateQuotients` | `pcs/bitz/mod.rs:587` | `:600` | moved only |
| `gkrRound` | `pcs/gkr/mod.rs:1138` | `:1140` | moved only |
| `gkrChildren`, `gateChildren` | `pcs/gkr/transcript_masks.rs:174` | `:194` | moved only |
| `gkrJoin` | `pcs/gkr/mod.rs:1038` | `:1040` | moved only |
| `gkrFinish`, `gateFinish` | `pcs/gkr/transcript_masks.rs:208` | `:226` | moved only; the test before it now reads `layout.checks()` (`:223`), new method `MaskLayout::checks = PRODUCT_CHECKS * layers` (`:48-50`), same number |
| `gateBatch` | `proof/reductions/binary_sumcheck.rs:41` | `:45` | moved only |
| `gateRound` | `binary_sumcheck.rs:91` | `:107` | moved only; a second `exchange.scalar()` of the same shape exists at `:352` in the new `reduce_layer`, reached only with temporary products (§5) |
| `gateEta` | `binary_sumcheck.rs:116` | `:132` | moved only |
| `bindingSeed` | `binary_sumcheck.rs:652-653` | `:949-950` | moved only |
| `batchBeta` | `pcs/mod.rs:449` | `:447` | moved only |
| `openingRound` | `pcs/ring_switch/mod.rs:423` | `:458` | moved only |
| `trace` | `pcs/ring_switch/trace_packing.rs:124`, `:130` | `:125`, `:131` | moved only |
| `Exchange::challenge` (all compact searches) | `pcs/mod.rs:536-569`, bits at `:543`, cap at `:550` | `:545-576`; bits `work_bits(coordinates)` at `:550`, defined `:479-481` with the same formula `(3k−1).ilog2()+1`; `u16` cap at `:557` | moved; the formula is now a named function |
| `Exchange::scalar`, `context` | `pcs/mod.rs:572-574`, `:589-593` | `:578-580`, `:596-600` | moved only |

The order "message absorbed, then search, then challenge" at these sites is unchanged. Every other
Rust citation in the Lean tree is re-located in the appendix.

## 3. BEEP policy and opening (`crates/hinoki/src/pcs/beep/mod.rs`, 1,249 lines)

Normalized diff against `aebabca8`: types (`Hash`→`Seed` for the masking seed and salts), serde
attributes (`device-key` or `device-prover`), `accepts_proof_len` rearranged to count the salts as
`Seed`s (same lengths while both are 32 bytes), `Transcript::hashes` renamed `framed_bytes`,
`random_seed` and `random_stream` (below). Nothing else.

| item | old | new | status |
|---|---|---|---|
| `COMPACT_MASK_FLAGS = 0b1100_0000` | 25 | 27 | unchanged |
| `Binding { mixer_seed, values }`, `absorb` (seed, then values) | 28 | 30-45 | `mixer_seed: Seed`; otherwise unchanged |
| `Policy` struct | 49 | 57-63 | unchanged fields |
| `Policy::new`, `packed_log` rule, count checks | 73 | 81-137 (`:89-90`, `:128-135`) | unchanged |
| `frame` (byte 0 = `packed_log as u8 | COMPACT_MASK_FLAGS`) | 215 | 224-241 (`:234`) | unchanged |
| `update_key_digest` | 234 | 243-250 | renamed only |
| `bind_policy` (root, frame, `data_words` `u64` LE, seed) | 243 | 252-257 | renamed only |
| `binding_points` (`"Halo2 BEEP witness binding v1"`, `points(BINDING_SAMPLES)`) | 250-254 | 259-263 | renamed only |
| `bind` | 267 | 276-283 | type only |
| `security` (queries, lists, fold work, batch work, DEEP samples), `johnson` | 284, 387 | 293-331, 396-409 | unchanged |
| `commit` | 423 | 432 | unchanged |
| `random_seed` | 444 | 453-476 | **behaviour changed for the device prover only**: with feature `device-prover` and an active device the 32 bytes come from the device's callback and pass through `lowmem::device_seed`; the host path (`SysRng`) is unchanged. Without `std` and without a device it returns `None`. |
| `random_stream`, `random_fields` | 458, 468 | 478, 488 | the pad stream is `suite::masks(seed)` (H2) |
| `Transcript` (domain `"Halo2 BEEP opening v1"`) | 574 | 595 | renamed only |
| `work` (`u64` nonce, `challenger.grind(bits)`) | 663 | 689-709 | unchanged |
| `positions` (loop until enough distinct positions, no cap) | 687 | 715-721 | unchanged |
| `prove_or_verify` | 741-976 | 769-1005 | unchanged apart from `framed_bytes` and one line wrap: `extend_weights` 782-784, `bind_policy` 792, values 793, context 794, weights 795, target 796, pins 797, batch work 800, gamma 801, fold points 818, DEEP evaluations 837, polynomial 851, fold work 860, `x` 861, the zero test `initial_fold && x == F::ZERO` 867, `bind_low` 874, batch work 879, gamma 880, final message 900-905, second commitment 910, new root 913, switch pins 915-920, query work 937, positions 938, opened columns 942-948, siblings 950, salts 953, Merkle check 961, switch batch work 982, gamma 983 |
| `prove` (returns `Option<Vec<u8>>`), `verify` | 978, 1010 | 1007-1042, 1044 | unchanged |
| unit tests pinning frames `cf 12 04 06 03 08` / `cf 12 04 76 03 38`, disclosed values 1182/1136, queries (37,28), lists (4780,430), work (17,16)/(13,9), DEEP `[6,6,5,5]`/`[5,5,5]` | in `mod tests` (from 1017) | in `mod tests` (from 1051): frames `:1165-1166`, disclosed values `:1169-1170`, queries `:1174`, lists `:1190` | unchanged: these tests build a synthetic `2^15` policy, not the orchard key |

H0 is as before: only a zero first fold challenge is rejected; zero batching scalars and zero
later fold challenges are accepted.

Compact mask, `pcs/beep/compact_mask.rs` (now 237 lines): `PAD_WORDS = 2048` (16 → 18), `Layout`
(18 → 38), `visit` (27-61 → 47-81), `mask` (63-77 → 83-97), `extend_weights` (79-93 → 99-113) — the algorithm is
unchanged; the seed type is `Seed`, the stream is `suite::domain(..)`+`suite::expand` (H2), and a
`no_std` `BufReader` shim was added.

## 4. Profile, key generation, proof encoding

* `OpeningProfile` of Recovery: was `crates/orchard/src/circuit/halo2/recovery/proof/mod.rs:36-42`
  (file gone), now `crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs:40-46`,
  `pub(crate) const PROFILE`: `ladder "beep-mask-pallas-compact:6-8~14-10"`, `recursive_k 3`,
  `query_grinding 18`, `row_log Some(16)`, `final_log 0` — **values unchanged**. It is shared by
  IronwoodJoinSplit N=2 and N=5, `orchard_recovery/proof.rs:77`, `sapling_recovery/proof.rs:86`.
  The key switch authorization has its own (`key_switch/authorization.rs:54-60`).
* The relations are new or regrouped: `recovery/{ironwood_join_split, key_switch, orchard_recovery,
  sapling_recovery, gadget}`. The model's `Profile.recovery [2,3,4,5,3]` and `columnBits = 58` were
  read off the old single relation; they were **not re-derived** here. The witness shapes at HEAD are
  `(log_rows, log_bits)` = (16,22) for N=2, (16,24) for N=5, (16,23) for OrchardRecovery and
  SaplingRecovery, (14,20) for the key switch.
* `HinokiKey::from_relation` (`proof/keygen.rs:49-80` → `49-91`): **behaviour changed**: for each
  level of `relation.binary.levels` after the first it extends the circuit mask layout
  (`BinaryMasks::extend_circuit`, `pcs/mod.rs:173-175`), and it refuses a key whose compact opening
  work would exceed `COMPACT_WORK_BITS = 11` (`pcs/mod.rs:180-183`, `:475`; new). The Recovery
  relations use no temporary products ("The recovery circuits themselves use the ordinary layout",
  `crates/orchard/Cargo.toml:110-114`), so for them the path is the old one. `opening_policy`
  (`keygen.rs:104-143`, prefix `"beep-mask-pallas-compact:"` at `:111`, `Policy::new` at `:134`)
  is unchanged.
* Proof encoding `proof/proof_encoding.rs` and the verifier `proof/verifier.rs`: **no substantive
  change** (normalized diff empty). Header: root 32, masking seed 32 (`:18`, parsed at `:33`), two
  binding values 2×16, nonce 8 (`:20`, `:36`), then the Pallas stream, bits, reduction, opening.
* `proof/mod.rs`: circuit transcript header (`transcript`, 196-211 → 202-217): domain, key digest,
  `log_rows`, instance columns, root, frame, `"masked binary reduction v1"`, binding — unchanged;
  `TRANSCRIPT_TAG = "Halo2 BitZ masked Akita bridge v1"` (`:38`) unchanged.
* `Opening::exchange` (`pcs/mod.rs:333-345` → `330-347`), `Opening::prove` (`:349-399`, error
  strings at `:368`, `:374`, `:386`, `:394-395`), `verify_reduction` (`:401`), `verify_opening`
  (`:412`, `beep::verify` at `:430`), `batch` (`:437`, `beta` at `:447`): unchanged.
* `CommittedWitness` (`pcs/mod.rs:242-283`): unchanged but for `mixer_seed: Seed`; one seed is
  drawn at the first commitment (`prepare_message`, `:266`), as before.
* Prover entry: `prove_circuit_with_binary` (`proof/prover.rs:28` → `:37`) is now a thin wrapper
  (`std` only) over the new `prove_with_advice` (`:58-143`), which the device prover also calls
  (`lowmem/mod.rs:570`). The order of steps inside is the old one.

## 5. Sumcheck, GKR, ring switch, Pallas side

Method: per file, the sequence of transcript interactions (`exchange.challenge/scalar/…`,
`transcript.fill_sampling_bytes/absorb_slice/…`, `masks.product/finish/round_field`, `grind`) was
extracted at both revisions and compared, and the normalized diff was read.

| file | substantive lines changed | sequence of transcript calls | what changed |
|---|---|---|---|
| `proof/reductions/masked_pallas.rs` | 5 | same (9 sites) | serde attribute only |
| `proof/reductions/pallas_gate_sumcheck/mod.rs`, `lookup_selection.rs` | 0 | same | — |
| `proof/reductions/sumcheck.rs` | 1 | same | the work domain string (§1) |
| `proof/reductions/fp64_bit_sumcheck.rs`, `bit_sumcheck.rs` | 5, 10 | same | serde attributes only |
| `fp64_field.rs`, `pcs/bitz/prime_fingerprints.rs` | 0 | same | rejection loops unchanged |
| `pcs/gkr/mod.rs`, `auxiliary.rs`, `leaf_cross.rs` | 0 | same (7 sites) | — |
| `pcs/gkr/transcript_masks.rs` | 22 | same (5 sites) | new `extend_circuit`, `checks`, `circuit_proof_len`; `finish` uses `layout.checks()` |
| `pcs/ring_switch/trace_packing.rs` | 1 | same (4 sites) | import only |
| `pcs/ring_switch/mod.rs` | 176 | same (3 sites) | **prover computation restructured** (`reduce_terminal`, `bit_sumcheck_dense` split out; the `row_term` closure is gone; folded tables are kept as vectors). Same messages in the same order; the equality of the computed values with the old ones was not checked line by line — the stored-proof and round-trip tests pass (§8). |
| `pcs/bitz/mod.rs` | 131 | same (4 sites) | `factored_row_claim` removed, `ImageCache` for the device prover, tests moved; `row_claim` is the single path |
| `pcs/bitz/integer_folds.rs` | 92 | none in either | image cache |
| `binary_field.rs` | 37 | none | additions |
| `proof/reductions/binary_sumcheck.rs` | −84/+507 (1,624 → 2,047 lines) | **differs: 10 → 18 sites** | new temporary-product layers: `LayerReduction`, `project_layers` (`:179`), `reduce_layer` (`:315`, rounds with `round_field` ×2 and `scalar`, then `product` and a `scalar`), `grouped_claim` (`:371`). `masked_circuit` (`:29-169`) takes the old path unless `relation.temporary_count() != 0` (`:135`), which is the case of the Recovery relations; on that path the sites are the old ones in the old order (`:45`, `:98`, `:105-107`, `:131-132`, `:152`). Lean files citing the reworked ranges: `ClaimTables`, `GateTable`, `Replay` (appendix). |

## 6. What was not compared

* The circuits themselves (`crates/orchard/src/circuit/halo2/recovery/**`, `crates/halo2_gadgets`,
  `crates/halo2_proofs`): only their effect on `data_words`, shape and search counts was measured.
  The statements changed (BLAKE2s-256 position-bound tree, 2 or 5 notes, OrchardRecovery,
  SaplingRecovery, key switch); the compiled-circuit hypotheses of the final corollary (`hread`,
  `hcirc`, `hrel`, the profile split) need a fresh derivation per relation.
* `crates/hinoki/src/circuit/relation/**` (−30/+156 in `mod.rs`), `lowmem/**` (334 → 560 lines, the
  device prover), `multicore`, benches, `docs/`: not read beyond the cited ranges.
* The old revision was not rebuilt: the old numbers (30,231 words, 414 searches, the 18 widths) are
  those recorded in the Lean tree and the notes.
* The aarch64 NEON search (`transcript/blake2s_neon.rs`) was not read beyond its interface; this
  machine is x86-64.
* The proof was not measured at `2^15` on a pinned key (none exists); the `2^15` row of §0 comes from
  a test key of another relation and from the unit tests of `pcs/beep/mod.rs`.
* Whether any value of the restructured ring-switch prover differs from the old one (§5).

## 7. Options for the owner (not a design; facts only)

1. **Shrink the relations under 30,720 committed words.** N=2 is 1,740 words over; OrchardRecovery
   5,861; SaplingRecovery 21,211; N=5 42,729. Only N=2 is near.
2. **Re-design S for `2^16` (and `2^17`)** and redo the Lean geometry, the coverage argument and
   Gate 1 there. Numbers that change at `2^16`: 512 final words, 38/28 queries, DEEP `[6,6,6,5]`,
   1,410 disclosed values, heights 18/17, widths as in §2. At `2^17`: 1,024 final words, 1,926
   disclosed values (more than the 1,776 pads of S; the pad budget is 2,048), DEEP
   `[6,6,6,6]`/`[6,5,5]`, a 19-bit search. Whether the structure of S extends was not examined. A
   caution from Gate 1 (`RESULTS-S.md` of the Gate 0 harness, not in this PR, finding 9): on the
   harness's `2^16` test profile (another geometry: 16 × 16 lanes, 39/34 queries, unslacked) the
   note's inequalities for `(m_0, m_1)` were not sufficient, so a larger geometry is not a change of
   constants only. The harness's `Structured` layout is parametric in the lane counts and block
   ranges and could serve for such measurements.
3. **Implement S in `crates/hinoki` at the model's `2^15` geometry only**, selectable, with the
   Recovery keys left on the seeded mask. The Lean result then covers no shipped key.
4. Independent of 1–3 and of the geometry: H0 in the shared path, the `ProveError` split, the frame
   flag, and the BLAKE2s update of the Lean oracle. These were not started, because the task says to
   stop here.

## 8. How the measurements were taken; baseline

`cargo --offline --locked` fails in the repository at dependency resolution: `main` pins the
dev-dependency `zpq-blake2-160 = "=0.5.0-alpha.1"` of `zakura-orchard` (`crates/orchard/Cargo.toml:59`)
and the local cache has 0.4.0. Nothing was fetched. Builds went through a mirror workspace in the
scratch directory (copies of the root `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`; `crates`
symlinked to the repository; a `[patch.crates-io]` of that one crate to the local checkout
`zakura-core/bonsai`, which has the same name and version; its identity with the
published crate was not verified), `--offline`, target directory
`zakura-core/common/target/zk-mirror`. The recipe is in
`rust-change.draft`, a working draft not in this PR.

Two temporary probes were added to the working tree and removed again (the tree equals HEAD,
`git status` is empty): an `eprintln!` of the `Policy`, its frame, count of disclosed values and
per-level security in `HinokiKey::from_relation`; and a log of every `with_domain`,
`fill_sampling_bytes` (with its length) and both `grind`s, per transcript, dumped at the end of
`prove_with_advice`. One proving test per key,
`--release --features recovery-circuit,test-rigidity --test-threads 1`:
`ironwood_join_split::tests::zero_value_input_can_omit_membership` (N=2),
`…::five_note_joinsplit_checks_every_input` (N=5),
`orchard_recovery::tests::spends_orchard_notes_of_both_scopes`,
`sapling_recovery::tests::recovers_sapling_notes_under_a_zip_32_child`,
`key_switch::authorization::tests::proves_each_vector`.

Baseline at HEAD (mirror, with the first probe only):
`cargo test --offline --release -p zakura-orchard --features recovery-circuit,test-rigidity --lib recovery:: -- --test-threads 4`
→ 90 passed, 0 failed (243 s).
`cargo test --offline --release -p zakura-hinoki` (clean HEAD, after the probes were removed)
→ 188 passed, 0 failed. `cargo fmt` and `clippy` were not run: nothing was changed.

## 9. State of the Rust branch

`hinoki-zk-placement-s` at `8fd5d966`, working tree clean, nothing committed, nothing fetched or
pushed. No design note (`rust-change.md`) was written and no code was changed: Phase 0 ends in the
STOP condition (H1).

## Appendix: every Rust citation of the Lean tree, re-located

Generated mechanically: each `file.rs:a-b` in `PQZcash/Hinoki/ZK/*.lean` (366 distinct ranges) was
resolved to a file of `aebabca8` and mapped through `diff --minimal` of the two revisions.
`same -> n-m`: every cited line is byte-identical and now at `n-m`. `rename-only`: identical after
the renames listed at the top. `CHANGED (k of n lines) -> ~n-m`: `k` cited lines differ even after
the renames; `~n-m` is where the range now lies. In brackets: the Lean files that cite it.
Bare `:n` continuations in the Lean comments (as in "`mod.rs:773`, `:852`") are not in this list;
the one bare `mod.rs:773` (`GoodProbCoins.lean:23`) is `pcs/beep/mod.rs:773` → `801`
(with `:852` → `880`, `:954` → `983`, `:796` → `818`, `:833` → `861`).
`orchard/src/circuit/halo2/recovery/proof/mod.rs:36-42` (`RecoveryPolicyBits`) is the `PROFILE` of §4.

`crates/hinoki/src/binary_field.rs`

- 13 : same -> 14  [GoodProbCoins]
- 17-19 : same -> 18-20  [BlockField]
- 25-27 : same -> 26-28  [BlockField, Sampling]
- 330 : same -> 376  [ProductTree]
- 334 : same -> 380  [Fold]
- 334-345 : same -> 380-391  [Checks, OpeningSum]

`crates/hinoki/src/circuit/relation/mod.rs`

- 284-290 : same -> 303-309  [PallasBridge]
- 427-450 : CHANGED (2 of 24 lines) -> ~467-493  [PallasRecovery]

`crates/hinoki/src/circuit/relation/separated_binary.rs`

- 290-296 : same -> 314-320  [BridgeRunLayout, BridgeRunRecovery, Fp64Rows]

`crates/hinoki/src/fp64_field.rs`

- 91-97 : same -> 91-97  [Fp64Sum, RecoveryBridge]
- 116-122 : same -> 116-122  [Sampling]
- 124-131 : rename-only -> 124-131  [RecoverySites]
- 124-132 : rename-only -> 124-132  [PositionsLoop, RecoveryRomRust, RustDecoder]
- 124-133 : rename-only -> 124-133  [Sampling]

`crates/hinoki/src/pcs/beep/compact_mask.rs`

- 26-93 : CHANGED (5 of 68 lines) -> ~46-113  [RecoveryRom]
- 63-77 : CHANGED (1 of 15 lines) -> ~83-97  [RecoveryCompact]
- 79-86 : CHANGED (1 of 8 lines) -> ~99-106  [RecoveryCompact]
- 79-93 : CHANGED (1 of 15 lines) -> ~99-113  [RecoveryCompact]
- 81-95 : same -> 101-115  [LayoutS]

`crates/hinoki/src/pcs/beep/mod.rs`

- 26 : same -> 28  [HeaderSampled]
- 243-254 : CHANGED (2 of 12 lines) -> ~252-263  [RecoveryFinal]
- 250-254 : CHANGED (1 of 5 lines) -> ~259-263  [HeaderSampled, RecoveryAtWork, RecoverySites, RustDecoder]
- 251 : rename-only -> 260  [Blake3Chains, RecoveryRom]
- 267-268 : CHANGED (1 of 2 lines) -> ~276-277  [Blake3Chains]
- 284-322 : same -> 293-331  [RecoveryPolicyBits]
- 306-319 : same -> 315-328  [SearchTapeOverflow]
- 423-425 : same -> 432-434  [SaltSeedBlake3]
- 444-471 : CHANGED (7 of 28 lines) -> ~453-491  [Sampling]
- 458-470 : CHANGED (3 of 13 lines) -> ~478-490  [SaltSeedBlake3]
- 497-508 : same -> 517-528  [NovelRows]
- 574 : rename-only -> 595  [Blake3Chains]
- 602-606 : same -> 624-628  [Blake3Open]
- 612-651 : same -> 634-673  [PlacementSColumns, ColumnSlices]
- 621 : same -> 643  [Disclosures]
- 655-661 : CHANGED (1 of 7 lines) -> ~677-687  [Blake3Open]
- 663-681 : same -> 689-709  [Blake3OpenWork, RecoverySites, SearchTapeOverflow]
- 687-693 : same -> 715-721  [LoopCap, PositionsLoop, PositionsLoopLaw, RecoveryRomFull, RecoveryRomFullWork, RecoveryRomOpen, RecoveryRomRust, RecoveryRomSqueeze, RoundsDecode, RustDecoder, SqueezeRounds]
- 690 : same -> 718  [BlockField, RoundsDecode]
- 714 : same -> 742  [Fold]
- 740-976 : CHANGED (3 of 237 lines) -> ~768-1005  [CompactS]
- 740-995 : CHANGED (4 of 256 lines) -> ~768-1029  [Disclosures, GoodProbCoins, NovelCoins]
- 741-976 : CHANGED (3 of 236 lines) -> ~769-1005  [RecoverySites, RustDecoder]
- 766 : same -> 794  [WorkChainsShape]
- 768-782 : same -> 796-810  [Disclosures]
- 769 : same -> 797  [Blake3Chains, HeaderSampled, NovelCoins, RecoveryRomFullWork, WorkChainsShape]
- 772 : same -> 800  [RecoveryRomOpen, RecoverySites]
- 773-782 : same -> 801-810  [Disclosures, GoodS]
- 790 : same -> 818  [LevelRounds]
- 790-968 : CHANGED (3 of 179 lines) -> ~818-997  [CompactSBridge]
- 796-857 : same -> 824-885  [Level]
- 811-824 : same -> 839-852  [Level]
- 829 : same -> 857  [Level]
- 830 : same -> 858  [Level]
- 839-841 : same -> 867-869  [PlacementSRounds, RecoveryRom]
- 845 : same -> 873  [Fold]
- 846 : same -> 874  [Level]
- 852-856 : same -> 880-884  [Level]
- 880-893 : CHANGED (1 of 14 lines) -> ~908-922  [Disclosures]
- 882 : same -> 910  [PlacementSRounds, RecoveryRomFull, RecoveryRomFullWork, SaltSeedBlake3]
- 886-887 : same -> 915-916  [RecoverySites]
- 909-924 : CHANGED (2 of 16 lines) -> ~938-953  [Blake3Open]
- 909-932 : CHANGED (2 of 24 lines) -> ~938-961  [RecoveryRomOpen]
- 913-932 : CHANGED (2 of 20 lines) -> ~942-961  [PlacementSColumns, RecoveryRom, ColumnSlices]
- 924 : CHANGED (1 of 1 lines) -> ~953-953  [SaltSeedOpen]
- 924-926 : CHANGED (1 of 3 lines) -> ~953-955  [SaltSeedBlake3]
- 937 : same -> 966  [Blake3Open]
- 937-949 : same -> 966-978  [RecoveryRomOpen]
- 950-965 : same -> 979-994  [Disclosures]
- 953 : same -> 982  [RecoverySites]
- 1131-1141 : same -> 1165-1175  [Disclosures]
- 1152-1153 : same -> 1191-1192  [RecoveryPolicyBits]

`crates/hinoki/src/pcs/bitz/integer_folds.rs`

- 96-123 : same -> 140-167  [ClaimLocal, ClaimTables]
- 102 : same -> 146  [ProductTree]
- 122 : same -> 166  [ClaimTables, ProductTree]
- 127-182 : rename-only -> 171-226  [RecoveryBase]
- 127-182 : rename-only -> 171-226  [Fp64Rows]
- 203-240 : rename-only -> 247-284  [MaskedLanes]
- 203-240 : rename-only -> 247-284  [LaneForest, RootRows]

`crates/hinoki/src/pcs/bitz/mod.rs`

- 29 : same -> 35  [PallasBridge, PallasRecovery]
- 29-31 : same -> 35-37  [BridgeRunRecovery]
- 30 : same -> 36  [PallasBridge]
- 53-89 : same -> 62-98  [Fp64Rows, RecoveryBridge]
- 53-140 : same -> 62-149  [BridgeRunLayout]
- 64-65 : same -> 73-74  [BridgeRunRecovery]
- 68 : same -> 77  [BridgeRunLayout, BridgeRunRecovery, Fp64Rows]
- 78-88 : same -> 87-97  [BridgeRunLayout, RecoveryBase, RootRows]
- 86 : same -> 95  [Fp64Rows]
- 91-93 : same -> 100-102  [BridgeRunRecovery]
- 95-99 : same -> 104-108  [BridgeRunLayout]
- 112-114 : same -> 121-123  [RecoveryBase]
- 138-140 : same -> 147-149  [BridgeRunLayout]
- 142-145 : same -> 151-154  [Replay]
- 147-204 : rename-only -> 156-213  [BridgeRunLayout]
- 157-162 : same -> 166-171  [Sampling]
- 163-178 : rename-only -> 172-187  [BridgeRunLayout, Sampling]
- 179-189 : same -> 188-198  [Sampling]
- 179-198 : same -> 188-207  [PallasBridge, PallasLayout]
- 256-266 : same -> 265-275  [FingerprintRows]
- 271-314 : same -> 280-323  [MaskedLanes, RecoveryBase]
- 280-284 : same -> 289-293  [MaskedLanes, RecoveryBase]
- 280-289 : same -> 289-298  [RecoverySource]
- 285-289 : same -> 294-298  [MaskedLanes]
- 286-289 : same -> 295-298  [Prefix]
- 293-311 : same -> 302-320  [MaskedLanes]
- 293-312 : same -> 302-321  [ClaimTables, RootRows]
- 296-311 : same -> 305-320  [ClaimTables]
- 303-311 : same -> 312-320  [MaskedLanes]
- 316-349 : same -> 325-358  [BridgeRunLayout, PallasBridge, PallasRows]
- 317 : same -> 326  [BridgeRunRecovery]
- 338-340 : same -> 347-349  [PallasSum]
- 351-406 : same -> 360-415  [FingerprintRows]
- 370-373 : same -> 379-382  [RecoveryBridge]
- 379-394 : same -> 388-403  [FingerprintRows]
- 386-394 : same -> 395-403  [FingerprintRows]
- 414-428 : same -> 423-437  [Fp64Sum]
- 421-425 : same -> 430-434  [Fp64Sum]
- 431-468 : same -> 440-477  [Fp64Rows]
- 434-442 : same -> 443-451  [Fp64Rows]
- 438-440 : same -> 447-449  [Fp64Rows]
- 438-448 : same -> 447-457  [Fp64Rows, RecoveryBridge]
- 449-453 : same -> 458-462  [Fp64Rows, RecoveryBridge]
- 454-466 : same -> 463-475  [Fp64Rows, RecoveryBridge]
- 508-534 : same -> 520-546  [MaskedLanes, RootRows]
- 519-530 : same -> 531-542  [ProductTree]
- 537-596 : CHANGED (3 of 60 lines) -> ~550-609  [RootRows]
- 538-553 : same -> 551-566  [Fp64Sum]
- 545-547 : same -> 558-560  [MaskedLanes]
- 548-553 : same -> 561-566  [MaskedLanes]
- 587 : same -> 600  [RecoverySites]
- 587-596 : same -> 600-609  [ClaimTables, Replay, RootRows]
- 641-679 : CHANGED (1 of 39 lines) -> ~654-694  [Replay]
- 643-716 : CHANGED (24 of 74 lines) -> ~656-711  [ClaimLocal, ProductTree]
- 660-679 : CHANGED (1 of 20 lines) -> ~673-694  [ClaimTables, ProductTree]
- 660-715 : CHANGED (24 of 56 lines) -> ~673-710  [Replay]
- 698-704 : CHANGED (3 of 7 lines) -> ~698-702  [BridgeRunRecovery]
- 770-801 : same -> 725-756  [ProductTree]
- 785-791 : same -> 740-746  [LaneForest]
- 789 : same -> 744  [LaneForest]

`crates/hinoki/src/pcs/bitz/prime_fingerprints.rs`

- 14-29 : rename-only -> 14-29  [Sampling]
- 14-30 : rename-only -> 14-30  [RecoveryRomRust, RecoverySites, RustDecoder]
- 20 : same -> 20  [FingerprintRows]
- 21 : same -> 21  [FingerprintRows]
- 206-223 : same -> 206-223  [Prefix, RecoverySource]

`crates/hinoki/src/pcs/commitment.rs`

- 58 : CHANGED (1 of 1 lines) -> ~78-78  [PlacementSColumns]
- 80-82 : CHANGED (2 of 3 lines) -> ~105-107  [SaltSeedBlake3]
- 204-217 : same -> 229-242  [Novel]
- 205-212 : same -> 230-237  [Novel]
- 207 : same -> 232  [Novel]
- 207 : same -> 232  [GoodProbCoins]
- 227-234 : same -> 252-259  [Novel]
- 238-243 : same -> 263-268  [Novel]
- 238-243 : same -> 263-268  [NovelCoins]
- 599-613 : CHANGED (4 of 15 lines) -> ~538-552  [SaltSeedOpen]
- 599-615 : CHANGED (4 of 17 lines) -> ~538-554  [SaltSeedBlake3]
- 605-611 : CHANGED (3 of 7 lines) -> ~544-550  [SaltSeedBlake3]

`crates/hinoki/src/pcs/gkr/auxiliary.rs`

- 1-3 : same -> 1-3  [LaneForest]
- 21-35 : same -> 22-36  [LaneForest]

`crates/hinoki/src/pcs/gkr/mod.rs`

- 823-838 : same -> 825-840  [LaneForest]
- 869-1014 : same -> 871-1016  [ProductTree]
- 880-893 : same -> 882-895  [Replay]
- 1000-1003 : same -> 1002-1005  [ProductTree]
- 1029-1036 : same -> 1031-1038  [Replay]
- 1029-1037 : same -> 1031-1039  [ClaimLocal]
- 1037-1041 : same -> 1039-1043  [Checks, ProductTree, Replay]
- 1038 : same -> 1040  [RecoverySites]
- 1116-1124 : same -> 1118-1126  [ClaimTables, ProductTree]
- 1126-1127 : same -> 1128-1129  [ProductTree]
- 1126-1128 : same -> 1128-1130  [ProductTree]
- 1126-1136 : same -> 1128-1138  [ProductTree]
- 1126-1149 : same -> 1128-1151  [ClaimTables, ProductTree]
- 1129-1149 : same -> 1131-1151  [Checks, ClaimChain]
- 1136-1138 : same -> 1138-1140  [RecoverySites]
- 1138 : same -> 1140  [RecoverySites]

`crates/hinoki/src/pcs/gkr/transcript_masks.rs`

- 18-24 : same -> 22-28  [ClaimChain]
- 18-32 : same -> 22-36  [Replay]
- 18-61 : same -> 22-81  [Claim, ClaimChain]
- 34-36 : same -> 38-40  [Replay]
- 48-53 : same -> 68-73  [Replay]
- 55-61 : same -> 75-81  [Claim]
- 68-103 : same -> 88-123  [Checks]
- 123-131 : same -> 143-151  [Checks]
- 133-141 : same -> 153-161  [Replay]
- 143-195 : rename-only -> 163-215  [Replay]
- 155-166 : rename-only -> 175-186  [ClaimLocal]
- 155-195 : rename-only -> 175-215  [Checks]
- 174 : same -> 194  [RecoverySites]
- 174-177 : same -> 194-197  [RecoveryStops]
- 197-217 : CHANGED (3 of 21 lines) -> ~217-235  [Replay]
- 203-207 : CHANGED (3 of 5 lines) -> ~223-225  [Replay]
- 208 : same -> 226  [RecoverySites]
- 208-211 : same -> 226-229  [Checks]
- 212-216 : same -> 230-234  [Checks]

`crates/hinoki/src/pcs/mod.rs`

- 33 : same -> 36  [Blake3Chains, RecoveryRom]
- 198-200 : same -> 194-196  [RecoveryCompact, Replay]
- 198-232 : CHANGED (1 of 35 lines) -> ~194-228  [Claim, ClaimChain]
- 230-232 : same -> 226-228  [Replay]
- 234-243 : same -> 230-239  [Claim, RecoveryCompact, Sampling]
- 256-270 : same -> 252-266  [ClaimLocal]
- 271 : same -> 267  [Blake3Chains, SaltSeedBlake3]
- 285 : same -> 281  [Blake3Chains]
- 327-329 : same -> 324-326  [Replay]
- 333-345 : rename-only -> 330-342  [Blake3Chains]
- 335 : same -> 332  [WorkChainsShape]
- 373 : same -> 370  [Blake3Chains]
- 393 : same -> 390  [RecoverySites, WorkChainsShape]
- 439-457 : same -> 437-455  [Replay]
- 439-472 : same -> 437-470  [ClaimLocal]
- 449 : same -> 447  [RecoverySites]
- 451-454 : same -> 449-452  [Replay]
- 515-523 : same -> 524-532  [RecoveryBase]
- 521-523 : same -> 530-532  [Prefix, RecoverySource]
- 536-569 : CHANGED (3 of 34 lines) -> ~545-576  [Blake3OpenWork, RecoverySites, SearchTapeOverflow, WorkChains]
- 543 : CHANGED (1 of 1 lines) -> ~550-550  [RecoverySites]
- 546 : same -> 553  [WorkChainsShape]
- 550 : same -> 557  [Blake3OpenWork, RecoveryRomFullWork, RecoverySites]
- 572-574 : same -> 579-581  [RecoverySites]

`crates/hinoki/src/pcs/ring_switch/mod.rs`

- 31-33 : same -> 33-35  [Replay]
- 41 : same -> 56  [ClaimLocal]
- 41-45 : same -> 56-60  [ClaimLocal]
- 41-63 : same -> 56-78  [Replay]
- 51-54 : same -> 66-69  [Checks]
- 72-80 : same -> 87-95  [Checks]
- 396-410 : same -> 431-445  [ClaimLocal, Replay]
- 412-424 : same -> 447-459  [Checks, ClaimChain, Replay]
- 412-446 : same -> 447-481  [ClaimLocal]
- 423 : same -> 458  [RecoverySites]
- 428-446 : same -> 463-481  [OpeningSum]
- 452-457 : same -> 487-492  [ClaimLocal, OpeningSum]
- 594-619 : same -> 629-654  [Claim]

`crates/hinoki/src/pcs/ring_switch/trace_packing.rs`

- 16-69 : rename-only -> 17-70  [TraceBasis]
- 16-69 : rename-only -> 17-70  [Checks, Replay]
- 38-63 : rename-only -> 39-64  [Checks]
- 71-78 : same -> 72-79  [Claim]
- 73-78 : same -> 74-79  [Replay]
- 87-115 : rename-only -> 88-116  [Checks, Claim]
- 124 : same -> 125  [RecoverySites]
- 137-158 : same -> 138-159  [Replay]
- 158 : same -> 159  [Claim]

`crates/hinoki/src/proof/keygen.rs`

- 123-130 : same -> 134-141  [RecoveryPolicyBits]

`crates/hinoki/src/proof/mod.rs`

- 196-211 : rename-only -> 202-217  [Blake3Chains]
- 214-235 : rename-only -> 220-241  [PallasRecovery, PallasRows]
- 262-282 : same -> 268-288  [Fp64Rows]
- 271-274 : same -> 277-280  [Fp64Rows]

`crates/hinoki/src/proof/prover.rs`

- 59 : same -> 75  [Blake3Chains]
- 62 : same -> 78  [Blake3Chains]
- 63 : same -> 79  [RecoveryRomOpen]
- 66 : same -> 82  [Blake3OpenWork, RecoverySites, WorkChainsShape]
- 68-76 : same -> 84-92  [RecoveryRom, RecoveryRomRetry, RecoveryStops]
- 79-97 : same -> 95-113  [Fp64Rows]
- 86-95 : same -> 102-111  [PallasBridge, PallasRows]
- 99-100 : same -> 115-116  [Blake3Chains, RecoverySites, WorkChainsShape]

`crates/hinoki/src/proof/reductions/binary_sumcheck.rs`

- 31 : same -> 35  [GateData]
- 41 : same -> 45  [RecoverySites]
- 48-77 : CHANGED (4 of 30 lines) -> ~54-93  [ClaimTables, GateTable]
- 81-82 : same -> 97-98  [ClaimTables]
- 82-83 : same -> 98-99  [Replay]
- 88-95 : same -> 104-111  [Checks, ClaimChain, Replay]
- 88-101 : same -> 104-117  [ClaimTables, GateTable]
- 91 : same -> 107  [RecoverySites]
- 103-115 : same -> 119-131  [ClaimLocal, ClaimTables]
- 103-118 : same -> 119-134  [GateTable]
- 116 : same -> 132  [RecoverySites]
- 116-118 : same -> 132-134  [ClaimTables, Replay]
- 116-133 : same -> 132-166  [ClaimLocal]
- 119 : same -> 152  [Replay]
- 119-133 : same -> 152-166  [ClaimLocal]
- 147-162 : same -> 419-434  [ClaimTables, TablesMini]
- 172-182 : same -> 444-454  [GateTable]
- 177-179 : same -> 449-451  [GateTable]
- 184-198 : rename-only -> 456-470  [GateTable]
- 201-304 : same -> 473-576  [GateTable]
- 643-680 : CHANGED (1 of 38 lines) -> ~940-977  [ClaimTables, GateTable]
- 652-653 : same -> 949-950  [RecoverySites]
- 812-866 : CHANGED (47 of 55 lines) -> ~1110-1124  [Replay]
- 812-943 : CHANGED (69 of 132 lines) -> ~1110-1201  [GateTable]
- 848-865 : CHANGED (18 of 18 lines) -> ~1123-1124  [ClaimTables]
- 882-890 : same -> 1140-1148  [GateTable]
- 891-909 : same -> 1149-1167  [GateTable]

`crates/hinoki/src/proof/reductions/fp64_bit_sumcheck.rs`

- 89-129 : same -> 93-133  [PallasSum]
- 93-109 : same -> 97-113  [PallasRecovery]
- 110-112 : same -> 114-116  [PallasRecovery, PallasShape]
- 138-148 : same -> 142-152  [Fp64Rows, MaskedLanes, PallasBridge, PallasSum, RecoveryBase]
- 155-160 : same -> 159-164  [RecoverySource]
- 164 : same -> 168  [RecoverySites]
- 181-185 : same -> 185-189  [Fp64Rows]
- 192-195 : same -> 196-199  [Fp64Rows]
- 274-281 : same -> 278-285  [Fp64Sum]
- 274-281 : same -> 278-285  [Fp64Sum]
- 282 : same -> 286  [Fp64Rows]
- 292-299 : same -> 296-303  [Fp64Rows]
- 323-335 : rename-only -> 327-339  [PallasSum]

`crates/hinoki/src/proof/reductions/masked_pallas.rs`

- 40-44 : same -> 44-48  [PallasFinal]
- 72-79 : same -> 76-83  [PallasBridge, PallasFinal]
- 72-79 : same -> 76-83  [BridgeRunRecovery]
- 72-95 : same -> 76-99  [PallasLayout]
- 81-95 : same -> 85-99  [PallasRows, Sampling]
- 112-117 : same -> 116-121  [PallasSum]
- 176-197 : same -> 180-201  [PallasRows]
- 219-230 : same -> 223-234  [RecoverySites]
- 249-268 : rename-only -> 253-272  [PallasRows, PallasSum]
- 249-295 : rename-only -> 253-299  [PallasFinal]
- 261-267 : same -> 265-271  [PallasSum]
- 274 : same -> 278  [RecoverySites]
- 274-277 : same -> 278-281  [RecoveryStops]
- 300-303 : same -> 304-307  [PallasFinal]
- 300-313 : same -> 304-317  [PallasRows]
- 302 : same -> 306  [RecoverySites]
- 304-313 : same -> 308-317  [PallasRows]
- 315-318 : same -> 319-322  [PallasRows]
- 319-323 : same -> 323-327  [PallasRows]
- 327-337 : same -> 331-341  [PallasRows]
- 331 : same -> 335  [RecoverySites]
- 331-335 : same -> 335-339  [PallasSum]
- 338-345 : same -> 342-349  [PallasRows]
- 338-360 : same -> 342-364  [PallasRows]
- 346-353 : same -> 350-357  [PallasRows]
- 357 : same -> 361  [RecoverySites]
- 364-385 : same -> 368-389  [PallasRows]
- 371 : same -> 375  [RecoverySites]
- 371-377 : same -> 375-381  [PallasRows]
- 394-401 : same -> 398-405  [PallasRows]
- 399-401 : same -> 403-405  [PallasBridge]
- 403-411 : same -> 407-415  [PallasRows]
- 406 : same -> 410  [RecoverySites]

`crates/hinoki/src/proof/reductions/pallas_gate_sumcheck/mod.rs`

- 92-144 : same -> 93-145  [PallasBridge]
- 150-185 : same -> 151-186  [PallasRows]
- 197-211 : same -> 198-212  [PallasCompute, PallasSum]
- 197-216 : same -> 198-217  [PallasRows, PallasSum]
- 204 : same -> 205  [RecoverySites]
- 218-233 : same -> 219-234  [PallasRows]
- 234-235 : same -> 235-236  [PallasRows]
- 239-292 : rename-only -> 240-293  [PallasRows]
- 304-330 : same -> 305-331  [PallasCompute, PallasSum]
- 319-322 : same -> 320-323  [PallasCompute]

`crates/hinoki/src/proof/reductions/sumcheck.rs`

- 13 : same -> 14  [SearchTapeOverflow]
- 19-23 : rename-only -> 20-24  [BlockField]
- 25-37 : same -> 26-38  [Fp64Sum]
- 39-43 : rename-only -> 40-44  [RecoverySites]
- 45-56 : CHANGED (1 of 12 lines) -> ~46-57  [RecoveryRomFullWork]
- 45-63 : CHANGED (1 of 19 lines) -> ~46-64  [OpenWorkChains, RecoveryRomFullWorkPallas, RecoveryRomWork, RecoverySites, SearchTapeOverflow, WorkChains, WorkChainsShape]
- 46-47 : same -> 47-48  [WorkChains]
- 58-63 : rename-only -> 59-64  [RecoveryRomFullWork]
- 133-135 : same -> 134-136  [Fp64Sum]
- 142 : same -> 143  [RecoverySites]
- 152-160 : same -> 153-161  [Fp64Sum]
- 152-160 : same -> 153-161  [Fp64Sum]
- 164-176 : same -> 165-177  [Fp64Sum]
- 231-254 : rename-only -> 232-255  [Fp64Rows]
- 257-259 : same -> 258-260  [Prefix, RecoverySource]

`crates/hinoki/src/proof/tests/known_answers.rs`

- 17-23 : same -> 17-23  [RecoveryPolicyBits]

`crates/hinoki/src/transcript/mod.rs`

- 28-34 : CHANGED (1 of 7 lines) -> ~31-37  [Blake3Chains]
- 29 : same -> 32  [Blake3Chains, RecoveryRom]
- 41-62 : same -> 44-65  [Blake3Open]
- 64-70 : CHANGED (1 of 7 lines) -> ~67-73  [BlockField, WorkChains]
- 64-80 : CHANGED (1 of 17 lines) -> ~67-83  [Blake3Open, RecoveryRomOpen]
- 72-76 : same -> 75-79  [BlockField, HeaderSampled, PrefixRoundsS, RecoveryRom, RoundsDecode]
- 72-80 : same -> 75-83  [GoodProbCoins, RecoveryRomSqueeze, RecoverySites, SqueezeRounds]
- 78-80 : same -> 81-83  [RecoveryRomFullLoop]
- 82-91 : CHANGED (1 of 10 lines) -> ~85-94  [OpenWorkChains]
- 82-120 : CHANGED (21 of 39 lines) -> ~85-120  [RecoveryRomFull, RecoveryRomFullWorkPallas, RecoveryRomWork]
- 93-120 : CHANGED (20 of 28 lines) -> ~96-120  [Blake3OpenWork, OpenWorkLayout, WorkChains, WorkChainsShape]
- 94 : CHANGED (1 of 1 lines) -> ~96-96  [RecoveryRomFullWork]
- 96-100 : CHANGED (5 of 5 lines) -> ~96-96  [RecoveryRomFullWork, RecoveryRomFullWorkPallas, RecoveryRomWork, SearchTapeOverflow]

`crates/orchard/src/circuit/halo2/recovery/proof/mod.rs`

- 36-42 : FILE GONE at HEAD  [RecoveryPolicyBits]

`crates/pasta_curves/src/fields/fp.rs`

- 1308-1320 : same -> 1308-1320  [Sampling]

`mod.rs`

- 773 : AMBIGUOUS bellman/src/gadgets/test/mod.rs | bellman/src/groth16/mod.rs | bellman/src/groth16/tests/mod.rs | bellman/tests/common/mod.rs | bento-core/src/const_arithmetic/m255/mod.rs | bento-core/src/const_arithmetic/mod.rs  [GoodProbCoins]

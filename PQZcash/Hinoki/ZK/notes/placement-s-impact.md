# Impact of placement S, H0 and `good_S` on code, transcript, keys and fixtures

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Status: impact analysis for the decisions of 2026-12-23 (the working plan, "Decisions on package 4").
No code was changed. The design is `notes/coverage.md` §4.3–§5.2.
The Gate 1 results (`RESULTS-S.md` of the Gate 0 harness, not in this PR) did not exist when this note was written, so no Gate 1 number is
cited here.

Tags: **READ** means seen in the code at the cited lines. **INFERRED** means derived from read code
by an argument given here. **OPEN** means not settled by the code.

Paths:

- `H:` is `zakura-core/common/crates/hinoki/` at `aebabca8` (`main`).
- `OR:` is `zakura-core/common/crates/orchard/` at the same commit.
- `FX:` is the pqzcash branch `origin/fv-fixtures` at `54182a0`, read with `git show`. The
  fixtures and `Capture*.lean` are **not** on `fv-zk`, `main` or `origin/main` (READ:
  `git ls-tree` gives 0 files under `Hinoki/Fixtures/` on each).
- `ZK:` is `PQZcash/Hinoki/ZK/` of this repository.

## 0. Headline findings

1. The seed appears in **five** places: the proof header (bytes 32..64), the circuit transcript,
   both reduction transcripts (`Opening::exchange`), the witness-binding transcript that derives
   the pins, and the BEEP opening transcript. It is also the key of the masking XOF. Removing it
   changes the header, four transcript headers and the pin derivation, not just the mask.
2. Neither the key digest nor any transcript commits to *which* placement is used. The only mask
   marker is `COMPACT_MASK_FLAGS = 0b1100_0000` in frame byte 0. Without a new version marker an S
   key and a seeded key with the same profile would have the **same pinned key digest**. Bit 5 of
   frame byte 0 is unused (`packed_log ≤ 18`). Setting it versions every transcript and the key
   digest at once.
3. The actual Recovery geometry is `packed_log 15`, frame `cf1204760338`, **30,231** data words
   (upstream fixture). That is Gate 0's `small@30231`. Gate 0's profile named `recovery`
   (`2^16`, `k = 4`) is a unit-test geometry, not the Recovery key. S as specified fits the real
   Recovery profile. It does **not** fit the `2^16` profile or the smaller test profiles that the
   crate's own pinned tests use.
4. H0 today: only `x_1` is checked. Nothing resamples a challenge. All BEEP checks live in the
   shared `prove_or_verify`, so the same edit enforces H0 in prover and verifier. The Recovery
   count is 7 fold challenges plus 87 batching scalars, 94 coins.
5. Retryable errors are **not** distinguishable today. A zero sacrifice challenge, a compact
   nonce overflow and `x_1 = 0` all become the same `String` errors as an unsatisfied witness.
6. If equal upper functionals are not grouped, `good_S` (H4 as stated) fails on about 0.5% of
   honest attempts at Recovery. That is not negligible.

## 1. Where the masking seed lives today

### 1.1 Generation

- READ: `Policy::prepare_message` draws `seed = random_seed()?` and masks with it
  (`H:src/pcs/beep/mod.rs:210-213`). `random_seed` reads 32 bytes from `SysRng`. Under the
  test-only `with_fixed_randomness` it reads a keyed BLAKE3 of a counter instead
  (`H:src/pcs/beep/mod.rs:444-456`, `427-442`).
- READ: `CommittedWitness::new` calls `prepare_message`, commits the masked message, and stores
  `mixer_seed`, the masking seed (`H:src/pcs/mod.rs:254-278`, field at `249`).
- READ: the seed is drawn **before** the pads. `prepare_message` calls `random_seed` (line 211)
  before `mask` calls `random_fields(PAD_WORDS)` (`H:src/pcs/beep/compact_mask.rs:68`). Under
  fixed randomness, removing the draw shifts every later seed's counter by one (INFERRED from
  `H:src/pcs/beep/mod.rs:446-447`).

### 1.2 Uses

| Use | Where | What is hashed, in order |
| --- | --- | --- |
| Masking walk (prover mask, verifier weights) | `Layout::visit`, `H:src/pcs/beep/compact_mask.rs:27-61`. Called by `mask` (63-77) and `extend_weights` (79-93) | `blake3::Hasher::new_derive_key("Halo2 BEEP compact mixer v1")`, `update(seed)`, then XOF. Per lane: 8 bytes for the pad index, then 16-byte scales until one is nonzero (READ 33-56). The nonzero-scale loop resamples from the XOF (READ 49-56) |
| Binding points (pins `z_1, z_2`) | `binding_points`, `H:src/pcs/beep/mod.rs:250-254` via `bind_policy` (243-248) | Transcript `"Halo2 BEEP witness binding v1"`. Absorbs root (32), `frame()` (6), `data_words` as u64 LE (8), **seed** (32), each with the 9-byte frame of `absorb_slice` (`H:src/transcript/mod.rs:36-38`). Then it samples `BINDING_SAMPLES = 2` fields (READ) |
| Binding evaluations | `Policy::bind`, `H:src/pcs/beep/mod.rs:267-274` | `dot(message, interleaved_evaluation_weights(z))` for both pins. Stored as `Binding { mixer_seed, values }` |
| Circuit transcript | `HinokiKey::transcript`, `H:src/proof/mod.rs:196-212` | After the instance: root (207), frame (208), `"masked binary reduction v1"` (209), then `Binding::absorb` = seed, then the 32-byte values as **one** message (`H:src/pcs/beep/mod.rs:34-37`). Then `TRANSCRIPT_TAG` (`H:src/proof/prover.rs:65`, `H:src/proof/verifier.rs:73`) and the header proof of work (`prover.rs:66`, `verifier.rs:74`) |
| Both reduction transcripts | `Opening::exchange`, `H:src/pcs/mod.rs:333-350` | context, root, **seed, values** (`binding.absorb`, 337), shape frame (2 bytes), policy frame, optional `"compact opening work v1"`, two tags. Used for `"Halo2 BitZ Akita reduction v1"` (360, 410) and `"Halo2 BitZ ring switch v1"` (373, 420) |
| BEEP opening transcript | `prove_or_verify`, `H:src/pcs/beep/mod.rs:754-769` | `extend_weights(weights, seed)` (754-756). Then `bind_policy` (root, frame, `data_words`, **seed**) into `"Halo2 BEEP opening v1"` (764, domain at 574), values (765), context (766), the **extended** physical weights, `2^packed_log` fields (767), target (768). The pins are re-derived from root and seed (769) |

Downstream of the seed (INFERRED, from the table above):

- every challenge of the circuit transcript, of both reductions and of the BEEP opening;
- both pins;
- every work nonce, since each nonce is the least valid one for a transcript digest that
  includes the seed (`H:src/transcript/mod.rs:93-120`, `H:src/proof/reductions/sumcheck.rs:45-63`);
- the physical weights `ℓ'` that BEEP absorbs.

The Merkle trees and salts do not use the seed (READ: `commit` uses its own `random_seed`,
`H:src/pcs/beep/mod.rs:423-425`). The binary cell-binding weights also do not: they expand a
seed sampled by the ring switch, not the masking seed (READ: `FX:PQZcash/Hinoki/Capture/Replay.lean`
`bindingsTag`, 698-701; the "binding seed" of `ZK:notes/schedule.md:130`).

### 1.3 Proof bytes

- READ: `HinokiProof::to_bytes` writes root (32), `mixer_seed` (32), `values` (32), nonce (8),
  then the Pallas, bit-sumcheck, reduction and opening streams
  (`H:src/proof/proof_encoding.rs:15-25`). So the seed is **bytes 32..64** of every proof. The
  nonce is at 96..104 and the Pallas length at 104..108.
- READ: `from_bytes` parses the seed as a fixed 32-byte `take` (`proof_encoding.rs:31-34`). No
  length formula counts the header. `accepts_proof_len` covers only the BEEP part of the opening
  stream (`H:src/pcs/beep/mod.rs:157-187`), and the seed is not in that stream. So
  `accepts_proof_len`, `view_count` and `BinaryMasks::proof_lengths`
  (`H:src/pcs/mod.rs:203-224`) are unaffected (INFERRED).
- READ (Lean model of the encoding, `FX:PQZcash/Hinoki/Capture/Replay.lean`): `mixerSeed` =
  `drop 32 · take 32` (547), `bindingValues` = `drop 64` (550), `nonce` = `drop 96` (554). It
  also has `104 ≤ length` (641), `pallasLength? = proofNumber? 104 4` (660),
  `firstPallasElement? … 108` (666), `firstColumn? … 108 + length` (674) and
  `reductionStream?` starting at `108 + …` (682). `FX:PQZcash/Hinoki/Fixtures/README.md:139`
  says "its first 108 bytes, which are the root, the mixer seed, …".

## 2. What changes with S

### (a) Proof encoding

- Remove `Binding::mixer_seed` (`H:src/pcs/beep/mod.rs:28-31`) and the seed write and parse
  (`H:src/proof/proof_encoding.rs:17`, `32`). The header becomes root (32), values (32), nonce
  (8): **72 bytes in place of 104**. Every later offset moves by −32: nonce 64..72, Pallas length
  72..76, first Pallas element at 76 (INFERRED).
- The BEEP length formula is unchanged (§1.3). Proof size is −32 bytes. The Recovery size table
  in `H:docs/protocol.md:296-297` (62,894 and 63,054 bytes) goes down by 32 (INFERRED).
- Lean parsers to change (`FX:` only): `mixerSeed` is deleted. `bindingValues` becomes
  `drop 32`. `nonce` becomes `drop 64`. `104 ≤` becomes `72 ≤`. The constants `104` and `108`
  in `pallasLength?`, `firstPallasElement?`, `firstColumn?` and `reductionStream?` become `72`
  and `76` (READ lines in §1.3).

### (b) Transcript

- The absorb of the seed disappears from four transcripts (READ, §1.2): the circuit transcript
  (via `Binding::absorb`), both reductions (via `Binding::absorb`), the witness-binding
  transcript and the BEEP opening transcript (via `bind_policy`). `Binding::absorb` then absorbs
  only the values. `bind_policy` absorbs root, frame and `data_words`.
- **Cross-version confusion.** Every message is framed with a marker and a length
  (`H:src/transcript/mod.rs:19-25`, `36-38`). So an old message sequence
  `[…, tag, seed(32), values(32), TAG]` and a new one `[…, tag, values(32), TAG]` hash different
  byte strings. A seeded proof given to an S verifier is also mis-parsed: values are read from
  the seed bytes, the nonce from the values bytes, and the stream lengths from the wrong place.
  Rejection then follows from the transcript and work checks. It is not guaranteed by
  construction (INFERRED). A key-level version marker is needed anyway, see (c). A domain-string
  bump is not needed if the frame changes. The frame is absorbed in all five places: circuit
  `mod.rs:208`, exchange `pcs/mod.rs:339`, witness binding and BEEP via `bind_policy:245`, and
  the key digest `beep/mod.rs:235`.
- **What the pins are derived from after S:** root, frame and `data_words`
  (`bind_policy` minus line 247).
- **What the seed was for.**
  1. Privacy: it randomized the witness masking (`compact_mask.rs` module doc 1-11).
  2. It tied the binding points and the transcript to the layout that defines the claim
     weights. `extend_weights` depends on the seed, so `ℓ'` and the extracted data
     `D̃[i] = M[start+i] + s·M[π(i)]` were functions of `(M, seed)`.

  Under S the layout is a fixed function of `(packed_log, final_lanes, data_words)` and the
  version marker. All of these are already bound by the frame and by `data_words` in
  `bind_policy`. So the binding points need nothing beyond the root and the public parameters
  (INFERRED).
- **Is the root alone enough for soundness?** INFERRED: yes. The binding points must be
  unpredictable *before* the commitment and fixed *by* it, so that the circuit runs against one
  list candidate (comment at `H:src/pcs/beep/mod.rs:265-266`). The seed is prover-chosen, so it
  added no unpredictability against a cheating prover. It added freedom instead: for a fixed
  root a cheating prover could grind seeds, one hash each, to move the pins and `ℓ'`, where
  moving the root costs a recommitment. Removing the seed removes that freedom. This complements
  the remark in `notes/coverage.md:766` that "the binding and list-decoding arguments do not see
  the mask". The pins *did* see the seed. The soundness budget for the pins is
  `binding_samples` (`beep/mod.rs:549-551`). Its derivation is not in the code. OPEN whether the
  written soundness analysis (`H:docs/protocol.md` §§ on binding) counts seed grinding. After S
  the point is moot.
- For privacy the honest pins stay fresh per attempt, because the root depends on fresh pads and
  salts (§4).

### (c) Key, profile and policy binding

- READ: `key_digest` (`H:src/proof/mod.rs:150-159`) hashes, under
  `"zcash/halo2-hinoki/key/v2"`: the domain, the relation digest, row and bit logs,
  `Policy::update_key_digest`, and `WORK_BITS`. `update_key_digest`
  (`H:src/pcs/beep/mod.rs:234-241`) hashes the 6-byte frame, `TARGET`, `FIELD_BITS`,
  `JOHNSON_SLACK_LOG`, `BINDING_SAMPLES` and the slacks.
- READ: it does **not** hash `PAD_WORDS`, the placement, `view_count` or `data_words`. The
  relation digest does not hash the policy either (`H:src/proof/keygen.rs:139-221`).
  `data_words` is `binary_masks.committed_words()` (`keygen.rs:61`), a function of the relation
  and shape, so it is bound only indirectly (INFERRED). The single mask marker is
  `COMPACT_MASK_FLAGS = 0b1100_0000` ORed into frame byte 0 (`beep/mod.rs:24-25`, `225`). The
  tests pin the resulting frames, e.g. `[0xcf, 18, 4, 0x76, 3, 0x38]` (`beep/mod.rs:1131-1132`).
- **Consequence.** If S changes only the mask code, the Recovery key digest stays the same, and
  so does the pinned `OR:src/circuit_data/circuit_description_ironwood_recovery`
  (`OR:src/circuit/halo2/recovery/proof/mod.rs:24-25`, `66-68`). A seeded verifier and an S
  verifier would then claim to be the same key (INFERRED).
- **What to version.** INFERRED: `packed_log ∈ 10..=18` (`beep/mod.rs:84`) uses bits 0–4 of
  frame byte 0, so **bit 5 (`0x20`) is free**. A placement flag there changes the frame, and
  with it all five transcript absorbs and the key digest. The Recovery frame would become
  `ef1204760338`. The alternative is a new key-digest tag (`key/v3`) plus new domain strings.
  That needs Lean changes in `PQZcash/Hinoki/Blake3.lean:184-185`, where the frame flag needs
  none. Recommendation in §6, Q1.
- READ: `Policy` is serialized into device keys (`beep/mod.rs:47-48` derive serde, through
  `KeyFields`, `H:src/proof/mod.rs:70-88`). The format version is `DEVICE_KEY_VERSION = 1`
  (`H:src/lowmem/mod.rs:229`, checked at 349-352). If a `placement` field is added to `Policy`
  (to keep seeded selectable), the postcard layout changes and the version should be bumped
  (INFERRED).

### (d) `Policy::new` validation

- READ (`H:src/pcs/beep/mod.rs:73-129`):
  - `packed_log` is raised to `ceil_log2(data_words + PAD_WORDS)` (81-82).
  - Ranges are checked (84-95).
  - Queries, binding samples and positions are checked (112-119).
  - The seeded **count checks** (120-127) are `data_words.div_ceil(final_lanes) ≤ 2048 −
    ceil(2048 / final_lanes)` (one distinct pad per lane and block) and
    `view_count() ≤ PAD_WORDS`.
- **`start ≥ 2,048` is already implied.** Line 82 forces `2^packed_log ≥ data_words + 2048`, so
  `start = 2^packed_log − data_words ≥ 2048` for every accepted policy (INFERRED). `visit`
  re-checks `first_block ≥ PAD_WORDS` and returns `None` otherwise (`compact_mask.rs:28-32`).
  This is the same condition, since 2048 is a multiple of 128. At `packed_log 15` this is
  `active ≤ 30,720`. **No accepted profile violates it.**
- **What S needs and the code does not check.** Theorem S is stated for `N = 2^15`, 16 and 8
  lanes, `final_lanes = 128`, 256 final words, 37 and 28 queries, and DEEP counts
  `6,6,5,5,5,5,5`. Its numeric hypotheses are `61 ≤ m_0`, `163 ≤ 4·m_1`, `68 ≤ 2·m_1` and
  `40 ≤ m_1` (`notes/coverage.md:625-628`). The block table of S (`coverage.md:510-516`) assumes
  256 blocks of 128 words.
- Profiles in the code base, against S:

  | Profile | Where | S applies? |
  | --- | --- | --- |
  | Recovery: `ladder "…compact:6-8~14-10"`, `row_log 16`, `k = 3`, `query_grinding 18` | `OR:src/circuit/halo2/recovery/proof/mod.rs:36-42`. Same in `H:src/proof/tests/known_answers.rs:17-23` | Yes. `packed_log 15` (2^22-bit domain, `recovery/proof/mod.rs:29-32`). Upstream fixture: frame `cf1204760338`, `packedWords 32768`, `dataWords 30231` (READ in `FX:…/Recovery/Honest/Fixture.lean`). Zakura's own Recovery `data_words` is OPEN: its key digest `cce9e93a…` differs from the fixture's `9abdc15c…` |
  | `Policy::new(15, [6,8], 18, 3, 30_100, Some([14,10]))` | `beep/mod.rs:1130` | Yes (Gate 0 `small`). Same security parameters, since `security()` does not read `data_words`, `beep/mod.rs:284-322` |
  | `Policy::new(15, [6,8], 18, 3, 30_000, None)` | `beep/mod.rs:1129` | Same block shape, but no slacks: `view_count 1182` (1135), so different query and DEEP counts. The numeric hypotheses must be rechecked (OPEN) |
  | `Policy::new(16, [6,7], 18, 4, 33_427, None)` (Gate 0 `recovery`) | `beep/mod.rs:1094`, `1117` | No. `N = 2^16`, 16 × 16 lanes, `final_lanes 256`. `coverage.md:741-743` leaves it unworked |
  | Test keys with `"…compact:6-8"` or the Recovery ladder and small circuits | `H:src/proof/tests/{aligned.rs:189-192, indexed_lookup.rs:181-184, binary_circuit.rs:73-76, 241-242}`, `known_answers.rs` (k = 4 and 11 circuits), `halo2_gadgets/src/utilities/hinoki/blake2b_binary.rs:290-293`, `OR:…/recovery/testing.rs:247-249` (Recovery size) | Mostly no (INFERRED). `witness_shape` gives `log_bits ≥ 20` (`keygen.rs:82-91`), so `packed_log ≥ 13`. A small circuit lands at 13, where there are 64 blocks of 128 words. The stored proofs of 51–57 KB against Recovery's ~63 KB are consistent with that. Exact `packed_log` OPEN |

- Proposed checks for an S policy (INFERRED from coverage §4.3):
  - require the S geometry, or compute `m_0, m_1` and the block plan from the profile;
  - check the four numeric inequalities from `fold_samples` and the query counts;
  - check `1,776 ≤ PAD_WORDS` home slots;
  - drop the per-lane distinctness check (123), which is specific to the seeded walk.

  Whether `view_count() ≤ 2048` should stay as a cheap necessary condition is §6, Q4.

### (e) H0 in prover and verifier

READ: every BEEP coin is sampled inside `prove_or_verify`. `beep::prove` (978-1008) and
`beep::verify` (1010-1014) both call it, so a `return None` there is enforced on both sides.

| Coin | Sampled | Count per opening | Checked today |
| --- | --- | --- | --- |
| Fold challenge `x` | `transcript.challenger.field()`, `beep/mod.rs:833` | `Σ lanes_log` = 7 at Recovery, 8 at the 2^16 profile | Only `initial_fold && x == 0` (834-841) |
| Initial batch `γ` (claim and two pins) | `transcript.points(pins.len() + 1)`, 773 | `1 + BINDING_SAMPLES` = 3 | None |
| Per-fold batch `γ` (claim and DEEP points) | `transcript.points(points.len() + 1)`, 852 | `fold_samples + 1` per fold | None |
| Level-switch batch `γ` (claim, next pins, queried columns) | `transcript.points(1 + pin_claims.len() + indices.len())`, 954 | `1 + b_1 + q_0` | None |

Exact checks to add (INFERRED; all in `prove_or_verify`):

1. At 839, drop `initial_fold &&`: `if x == F::ZERO { return None; }` for every fold. Update the
   comment at 834-838.
2. After 773, after 852 and after 954: `if gamma.contains(&F::ZERO) { return None; }`.

Counts at Recovery:

- READ: `fold_samples` = `[6,6,5,5]` and `[5,5,5]` (`beep/mod.rs:1155-1158`); queries `(37, 28)`
  (1140).
- INFERRED from `view_count = 1136` (1136) and the formula 135-155: the level-1 binding samples
  `b_1 = 2`.
- So γ = 3 + Σ(n_k + 1) + (1 + 2 + 37) = 3 + 44 + 40 = **87** scalars, plus 7 fold challenges:
  **94 coins**. This agrees with "about 100" in `coverage.md:700`.

The 2^16 profile:

- READ: queries `(39, 34)` and `view_count 1496` (1122-1124).
- INFERRED: `Σ n_k = 43` over 8 folds, assuming `b_1 = 2`.
- So γ = 3 + 51 + 42 = 96, plus 8 fold challenges: **104 coins**.

Resampling today (READ, by grep for zero tests and loops across `H:src`): **no code path
resamples a fold challenge or batching scalar**. The loops that do resample are:

- `positions` redraws until it has `count` *distinct* positions. Both sides do this, and it is
  deterministic (`beep/mod.rs:687-693`).
- The seeded `visit` redraws a zero scale from the public XOF (`compact_mask.rs:49-56`). This
  goes away with S.
- `bitz::Layout::pad` redraws private Fq2 pads until they are canonical
  (`H:src/pcs/bitz/mod.rs:164-177`). These are private coins.

Other rejections of zero coins already exist outside BEEP:

- the GF(2^128) sacrifice `τ` (`H:src/pcs/gkr/transcript_masks.rs:174-177`);
- the Pallas sacrifice `τ` (`H:src/proof/reductions/masked_pallas.rs:274-277`).

Not covered by H0 as stated (OPEN, §6, Q2):

- the joining scalar `β = exchange.transcript.field()` (`H:src/pcs/mod.rs:449`, no nonce);
- the GKR finish weights (`transcript_masks.rs:208`);
- the trace weights `δ` and `η` (`H:src/pcs/ring_switch/trace_packing.rs:124-130`);
- the binary-sumcheck `η` (`H:src/proof/reductions/binary_sumcheck.rs:116`).

They are batching scalars, but not of the BEEP opening, and Theorem S does not use them.

### (f) The `good_S` check

What it reads (coverage §4.3, (H0)–(H4)), and when each value exists in `prove_or_verify`
(READ line numbers):

| Value | Exists after |
| --- | --- |
| `ℓ` (the packed-claim weights, public) | Entry. `claim.weights` built at `pcs/mod.rs:390-396` |
| pins `z_1, z_2` | The commitment. They are derived from the root (today also the seed) at `pcs/mod.rs:284-286` before the circuit transcript, and again at `beep/mod.rs:769` |
| `γ` (initial) | 773 |
| DEEP points `ζ`, `x_k`, `γ` per fold | 790, 833, 852 |
| Level-1 commitment and root | 882, 885 |
| Level-1 pins `z'_i` | 886-890 |
| Level-0 query positions `r_a` | 909, level 0, **after** the level-1 commitment |
| Level-switch `γ` | 954 |
| Level-1 folds | 790-852, level 1 |
| Level-1 query positions `r'_a` | 909, final level. Last coin |
| `w^(t)` for `t = 4, 5, 6` | Mutated in place by `bind_low` (846) and `batch_weights` (867, 959-968). Must be **snapshotted** during the run |

Consequences (INFERRED):

- `good_S` reads every coin, so it can complete only after the last `positions` call at the final
  level. That is after both commitments and every challenge, and before the opened columns of level
  1, siblings and salts (913-926), which draw no further coins.
- It is a late check, as `coverage.md:690-691` says. It reads no secret: `ℓ`, the coins and
  `w^(t)` are all public.
- H0 can abort at each coin. (H1)–(H3) need the level-0 positions, so the earliest point for
  them is after 909 at level 0. That saves only the level-1 folds and final message, not the
  level-1 commitment.
- Implementation: a prover-only recorder in the `witness.is_some()` branch, or a coin tape like
  the Gate 0 harness has (its `RESULTS.md`, lines 38-44; not in this PR). `beep::prove` then evaluates
  `good_S` before returning.

Error type. Today:

- READ: `beep::prove` returns `Option<Vec<u8>>` (978-1008).
- READ: `Opening::prove` maps its `None` to `"BEEP opening failed"` (`pcs/mod.rs:397-398`).
- READ: `HinokiKey::prove_circuit_with_binary` returns `Result<HinokiProof, String>`
  (`H:src/proof/prover.rs:28-33`).
- READ: the public-coin aborts that exist today come back as generic stage strings:
  - zero GKR `τ` inside `bitz::reduce` → `"masked fp64 bridge failed"` (`pcs/mod.rs:371`);
  - zero binary-circuit `τ` → `"masked binary gate sumcheck failed"` (377);
  - zero Pallas `τ` → `"masked Pallas gate and lookup checks failed"` (`prover.rs:76`);
  - compact nonce overflow (`pcs/mod.rs:550`) → the string of whichever stage it occurs in;
  - `x_1 = 0` → `"BEEP opening failed"`.
- An unsatisfied witness returns the same strings (e.g. `pcs/mod.rs:389`, `prover.rs:76`).
  **So today a caller cannot distinguish a retryable abort.** This contradicts the phrase "as it
  does today for a zero sacrifice challenge" in `coverage.md:763`, if that phrase is read as
  "distinguishably".
- The callers: `OR:…/recovery/proof/mod.rs:105-128` (passes `String` through),
  `OR:…/recovery/testing.rs:207-213`, `230`, `258-259` (`unwrap`),
  `OR:benches/circuit.rs:150-151` (`expect`), the device-key path (`H:src/lowmem/mod.rs`,
  `prove_circuit_with_binary`), and the crate tests. None retries.
- Proposed: a `ProveError` enum with `Retryable(PublicAbort)` (good_S, H0, zero `τ`, nonce
  overflow) and `Failed(String)` (witness, shape, RNG). It is threaded through
  `beep::prove → Opening::prove → prove_circuit_with_binary`. This is a public API change.

### (g) Words `2048 .. start − 1` are no longer zero

READ: the physical message is read by exactly two functions:

- `Policy::bind`, through `CommittedWitness::binding` (`pcs/mod.rs:284-286`);
- `beep::prove`, through `Opening::prove` (`pcs/mod.rs:397`).

Both are generic: encode, inner products, folds. `CommittedWitness::new` requires zeros beyond
`witness_words` of the *logical* vector before masking (`pcs/mod.rs:260-266`), and `mask`
requires zeros beyond `active` of its *input* (`compact_mask.rs:64-67`). Neither reads physical
words.

The only code that asserts physical zeros there is the seeded test
`mixes_every_word_of_the_first_occupied_block` (`compact_mask.rs:210-214`). Other code and
documents that rely on those zeros:

- `H:docs/piop.md:52-56` already calls these words free.
- Gate 0's forced relation 3, "final words that vanish on W" (`coverage.md:216-217`), does not
  hold under S.
- The Lean capture says that the opened weights before the data "weigh the pads of the
  opening's mask, and the mixer derives them from the others" (`FX:…/Capture/Replay.lean:626-628`).
  That stays true in shape, with S's home-slot sums in place of the witness masking.

This confirms the open item at `coverage.md:521-523` (INFERRED: no reader relies on the zeros).

### (h) Callers, benches, tests and fixtures to regenerate

Rust, zakura-core/common:

- `H:src/pcs/beep/compact_mask.rs`: a new S `Layout` (`mask`, `extend_weights`) beside the
  seeded one. The seeded tests (101-216) stay for the reference path.
- `H:src/pcs/beep/mod.rs`: `Binding` (28-38), `prepare_message` (210-213), `bind_policy`
  (243-248), `binding_points` and `binding_weights` (250-263), `bind` (267-274), the H0 checks
  (§2e), the `good_S` recorder, and the test that builds `Binding { mixer_seed, … }`
  (1095-1098).
- `H:src/pcs/mod.rs`: `CommittedWitness` (246-287) and the error type (352-402).
- `H:src/proof/proof_encoding.rs:15-35`, `H:src/proof/mod.rs:114-121`, `prover.rs:59-64`,
  `verifier.rs:72`.
- Pinned digests and stored proofs (READ):
  - `H:src/proof/tests/known_answers.rs:71-72, 84-85, 100-101`, with the stored files
    `indexed_lookup_proof.bin` and `binary_circuit_proof.bin` (regenerated with
    `HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS`, 56-58);
  - `aligned.rs:396-398` with `aligned.proof` (403);
  - `binary_circuit.rs:315, 321` with `words.proof` (324, 744).

  Circuit digests do not change. Key digests change only if the frame or digest tag changes.
  Stored proofs change whenever the header or transcript changes, i.e. if their profile moves
  to S. If these test profiles are not S-compatible (§2d) they can stay seeded.
- Fixed-randomness comparisons (`binary_circuit.rs:380-397`) stay self-consistent. Device-key
  bytes change if `Policy` gains a field (§2c).
- `OR:`:
  - `src/circuit_data/circuit_description_ironwood_recovery` (the key digest, if versioned);
  - `src/circuit_data/circuit_proof_test_case_ironwood_recovery.bin`, regenerated with
    `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` (`recovery/tests/fixtures.rs:27-47`);
  - `recovery/testing.rs:223-266` (`prove().unwrap()` needs a retry, or it will flake at the
    ungrouped good_S rate);
  - `benches/circuit.rs:135-160` (`expect`).
- `halo2_gadgets/src/utilities/hinoki/blake2b_binary.rs:290` (test profile).

Lean and pqzcash. All fixture files are on `origin/fv-fixtures`. They are pinned to
**`zcash/orchard f2df96c` and `zcash/halo2 2c08393`**, not to zakura-core
(`FX:PQZcash/Hinoki/Fixtures/PROVENANCE.md` "Pins"; `scripts/regenerate-fingerprint-fixtures.sh:40-45`).
They change only when S lands in the pinned upstream tree (§6, Q8).

- `FX:PQZcash/Hinoki/Capture.lean:273-276`: the `mixer : Option ExpansionCapture` field goes,
  or becomes `none`.
- `FX:PQZcash/Hinoki/Capture/Replay.lean`:
  - `WellFormed` mixer clause (494);
  - header offsets (541-554, 641, 660-682);
  - `circuitHeader` (561-567: drop `c.mixerSeed`);
  - `policyHeader` (616-617: drop `c.mixerSeed`);
  - `beepHeader` (622-623, via `policyHeader`);
  - `reductionHeader` (692-697: drop `c.mixerSeed`);
  - `bindsOpening` (753-781: drop line 765);
  - `stagesAgree` (856-872: the `c.mixer.isNone` and `c.mixer.isSome` clauses at 871-872 and the
    doc at 845-850).
- `FX:…/Fixtures/Recovery/Honest/Negative.lean:63-68` (`changed_mixer_seed_not_bound`) and
  `93-99` (`missingMixer`, `missing_mixer_not_agrees`): delete them, or turn them into "a
  capture with a masking stream does not agree".
- All 12 generated `Fixture.lean` files, `MANIFEST.tsv` digests, `Recovery/PinnedKey.lean`
  (the new key digest) and `KeyCheck` (the frame, if flagged). The `RejectedWork` driver flips
  "byte 96, the first byte of the nonce" (`PROVENANCE.md:34`). That becomes byte 64 in the
  upstream driver.
- `PQZcash/Hinoki/Blake3.lean:41-42` (doc: "expand a seed into the mixer"). The context strings
  (184-185) change only if the domains are renamed.
- ZK side:
  - `ZK:notes/schedule.md:69` (row 0: "root, mixer seed, two binding evaluations … 32 + 32 +
    2·16 bytes" becomes root and two evaluations, 32 + 2·16) and `:167`.
  - `Schedule.lean`, `Prefix.lean` and `Ideal.lean` are generic in `HC`/`Hd`
    (`Schedule.lean:627-652`, `Ideal.lean:264-280`), so no statement changes.
  - The intended instance shrinks: `Hd` = root and the two binding values; the pins become a
    function of the root.
  - For `Interactive.OpeningLayout` (`Interactive.lean:170-185`), `E` and `P` become
    **independent of `hd`** under S. Only `J hd` (pins from the root) and `C hd` depend on it
    (INFERRED).
  - Doc text that says the Hinoki layout is seeded: `Prefix.lean:58-59`,
    `Interactive.lean:57-65`, `Retry.lean:692`.

### (i) Documentation to update

- `H:docs/protocol.md`:
  - 17 ("mixer seed");
  - 73-77 ("including the compact mixer seed … The prover sends the seed");
  - 296-297 (proof bytes −32);
  - 312-330 (ZK section: "2,048 random pad words"; "bad mixer seeds");
  - the size tables, if they count the header.
- `H:docs/piop.md`:
  - 22 and 47-49 (sequence diagram and commitment row);
  - 52-56 (free words);
  - 83 (the "Mixer seed | 32" row of the proof table);
  - 121 (circuit transcript item 8);
  - 132-135 (witness-binding transcript);
  - 425-428 (BEEP header: "the mixer seed", "extends the weights for the compact mask");
  - 439 ("rejects a first fold challenge of zero" becomes every fold challenge and every
    batching scalar).
- `H:src/pcs/beep/compact_mask.rs:1-11` (module doc) and `beep/mod.rs:24` (flags comment).
  `H:CHANGELOG.md`.
- Book on `fv-zk`:
  - `book/src/proof-systems/hinoki/protocol/packing.md:21` ("including the compact mixer seed
    when present");
  - `…/protocol/zero-knowledge.md:14-16` ("mixes 2,048 random pad words").
- Book on `fv-fixtures`: the same pages, plus
  `book/src/formal-verification/verification-plan.md` if it lists the header.
- `FX:PQZcash/Hinoki/Fixtures/README.md:82, 86, 121, 139` and `PROVENANCE.md:34`.

## 3. Completeness accounting

All coins below are uniform in `F_{2^128}` (or `F_p`) in the ROM: transcript samples are XOF
output (`H:src/transcript/mod.rs:64-80`). An attempt fails if any of these events happens.

| Event | Formula | Recovery value | Seen by |
| --- | --- | --- | --- |
| H0: a BEEP fold challenge or batching scalar is 0 | `≤ (n_x + n_γ)·2^-128`, with `n_x = Σ lanes_log` and `n_γ = (1 + BINDING_SAMPLES) + Σ_folds (fold_samples + 1) + Σ_{non-final levels} (1 + binding_samples_{ℓ+1} + queries_ℓ)` (§2e) | `94·2^-128` (the 2^16 profile: `104·2^-128`). Of this, `2^-128` (`x_1`) exists today | **Public.** Prover and verifier evaluate the same check in shared code |
| Zero GF(2^128) sacrifice `τ` | `(L_gkr + L_bin)·2^-128`, with `L_gkr = rows_log + 1` (`transcript_masks.rs:18-31`, `bitz/mod.rs:142-145`) and `L_bin = 1` when a binary circuit exists (`transcript_masks.rs:48-53`, `binary_sumcheck.rs:44, 115`). One product per layer, INFERRED from `finish` requiring `checks.len() == 4·layers` (`transcript_masks.rs:202-204`) | `rows_log = 16`: **`18·2^-128`** | Public. Shared `Exchange` code |
| Zero Pallas sacrifice `τ` | `n_P / p`, with `n_P = 1` if `products ≥ 4` (batched), else `products` (`masked_pallas.rs:40-44, 243-245, 358`) | `≤ n_P·2^-254`. `n_P` for Recovery is OPEN, probably 1 | Public (verifier path shared, INFERRED) |
| Compact nonce overflow (`compact_work` keys only, `pcs/mod.rs:546-551`) | per challenge of `k` coordinates, `b = ⌈log2 3k⌉` (543): `(1 − 2^-b)^(2^16) ≤ exp(−2^(16−b))` | Largest identified `k = 128` (trace `δ`, `trace_packing.rs:124`, `LANES = 2^7`), so `b = 9` and `≤ e^-128 ≈ 2^-184.7` each. GKR finish `k = 68`, `b = 8`. The total count of such challenges is OPEN (tens) | Prover only. It is a public function of the transcript, but the verifier never receives such a proof |
| `good_S` fails (given H0) | OPEN. Conjectured negligible in the polynomial basis (`coverage.md:703`, `817-820`). **Known non-negligible part if equal uppers are not grouped:** two level-0 positions `r, r⊕1` give the same depth-4 upper functional (`coverage.md:668-673`), with probability `≈ C(q_0,2)/2^17` | `C(37,2)/(2^17 − 1) = 666/131071 ≈ 0.51%` without grouping. No measured value: RESULTS-S.md not yet available | Prover only. A public predicate (coins, `ℓ`, `w^(t)`) that the verifier does not evaluate (`coverage.md:764`) |
| RNG failure (`SysRng`, `beep/mod.rs:454`) | Environment | — | Prover only. Not a public abort, not counted |

Per attempt:

- With grouping: `p ≤ (94 + 18)·2^-128 + n_P·2^-254 + n_N·2^-184.7 + p_S ≈ 2^-121.2 + p_S`.
- Without grouping: `p ≈ 0.0051`.

All `c` attempts fail with probability `P_exh = p^c`, assuming independence across attempts.
That assumption is INFERRED from §4: fresh pads and salts give a fresh root, and every oracle
input after the root contains it. It holds up to a root-collision term of about `c²·2^-256`.

- With `p_S` negligible, `P_exh ≲ 2^(-121.2·c)`.
- Without grouping, `P_exh ≈ 2^(-7.6·c)`: `c = 8` gives `2^-61`, and `c = 17` gives
  `≈ 2^-129.5`.
- The expected number of attempts is `1/(1 − p)`: about 1.005 without grouping, or about
  1.7 ms extra on a 330 ms prove (`H:docs/protocol.md:296`).

Only the H0 and sacrifice rows are aborts that the *verifier* also enforces. Those, the nonce
overflow and `good_S` are all functions of public data. RNG failures are not.

## 4. Retry and Fiat–Shamir: what a discarded attempt leaves behind

State as it would be after the change (S, H0, single-attempt `prove`, caller retry), from the
current code minus the masking seed.

Private randomness drawn per attempt, all fresh: each draw is a new `random_seed()` from
`SysRng`, expanded by keyed BLAKE3 (`beep/mod.rs:458-471`).

1. The bitz pad tail (`H:src/pcs/bitz/mod.rs:157`), and one fresh seed per Fq2 redraw (173).
2. The Pallas pads (`bitz/mod.rs:179`).
3. The binary masks (`pcs/mod.rs:235`).
4. The BEEP pads: `random_fields(PAD_WORDS)`, `compact_mask.rs:68`, or 1,776 under S.
5. The level-0 salt seed (`commit`, `beep/mod.rs:424`, called at `pcs/mod.rs:271`).
6. The level-1 salt seed (`beep/mod.rs:882`).

The masking seed draw (`beep/mod.rs:211`) disappears.

Oracle queries an attempt makes before it can fail (READ code paths; counts INFERRED):

- Keyed BLAKE3 on the secret seeds above: pad and salt expansion. These are unpublished keys.
  The Lean oracle model omits them (`PQZcash/Hinoki/Blake3.lean:44-49`).
- The level-0 salted Merkle tree: `2^17` salted leaves and the inner nodes
  (`H:src/pcs/commitment.rs:58-80, 447-450`; positions `2^(15−4+6)`, `commitment.rs:21-23`).
- The witness-binding transcript on (root, frame, `data_words`). The prover queries it twice
  with identical input (`pcs/mod.rs:285` and `beep/mod.rs:769`).
- The circuit transcript, including the header proof of work. It samples a 32-byte seed and
  tries about `2^10` nonces under `"zcash/halo2-blake3-bitz/work/v1"`
  (`H:src/proof/reductions/sumcheck.rs:13, 45-63`).
- The fp64-reduction and ring-switch transcripts and their work checks under
  `"Halo2 BitZ opening proof of work v1"` (`transcript/mod.rs:82-120`).
- The keyed expansion of the ring switch's public binding seed.
- The BEEP opening transcript with all its grinds. The fold work is 17 and 16 bits, the batch
  work 13 and 9 bits, and the query work 18 bits per level (READ for Recovery,
  `beep/mod.rs:1151-1153`; `PROFILE.query_grinding = 18`). That is about
  `2·2^18 + 4·2^17 + 3·2^16 ≈ 2^20.3` work-oracle queries if the attempt runs to the end.
- The level-1 Merkle tree (`2^16` leaves).

**What is published:** nothing. `prove` returns `Err` and the bytes are dropped (INFERRED: no
code writes partial proofs). Local side channels exist: timing, and the `stage` and
`beep_opening` traces to stderr under the environment variables `HALO2_FULL_BITZ_TRACE` and
`HALO2_BITZ_OPENING_TIMINGS` (`H:src/proof/prover.rs:147-155`, `beep/mod.rs:984-1003`).

**When it fails:**

- a zero `τ` in the reductions fails early;
- H0 fails at the offending BEEP coin;
- `good_S` fails after the last BEEP coin, so after almost every query above.

**What a retry reuses:** the key, the statement and the witness. `prove_circuit_with_binary`
re-synthesizes the advice on each call (`prover.rs:39`). **Fresh per attempt:** every pad and
both salt seeds, hence the root (w.h.p.), the pins, every transcript and coin, and every work
nonce.

No oracle query of an attempt depends on the witness alone (INFERRED): every transcript input
after the header contains the root, and every leaf hash contains a fresh salt. The queries of a
discarded attempt sit at inputs that contain an unpublished root. A party can hit one only by
guessing that root. This is the event that `RootGuess.lean` addresses.

The formal FS retry argument must therefore account for:

1. the cache entries of discarded attempts, which cannot be reached except by guessing their
   roots;
2. the conditioning of the published attempt on `H0 ∧ good_S ∧ (no τ = 0) ∧ (no nonce
   overflow)`, all functions of public data;
3. the fact that `Retry.lean`'s assumption "each draws fresh private coins and fresh verifier
   coins" (`ZK:Retry.lean:58-60`) holds in the ROM only up to root and transcript collisions.

## 5. Migration plan

1. **Rust, layout behind a selector.**
   - Add the S `Layout` and keep the seeded one.
   - Select by the ladder prefix parsed in `opening_policy` (`H:src/proof/keygen.rs:98-101`),
     e.g. `beep-mask-pallas-compact-s:` for S. Carry the choice as a `Policy` field.
   - The seeded path keeps `Binding.mixer_seed`. S has no seed: make the header field
     conditional on the placement, or keep separate `Binding` variants.
2. **Versioning.**
   - Set frame byte 0 bit 5 for S (`beep/mod.rs:225`). This changes every transcript and the key
     digest.
   - Bump `DEVICE_KEY_VERSION` if the `Policy` serde shape changes.
   - Add a test that each verifier rejects the other's proofs, as
     `recovery_binds_the_opening_profile` does (`OR:…/recovery/testing.rs:242-266`).
3. **`Policy::new` for S:** the geometry and numeric hypotheses of §2d. Reject S on profiles it
   does not cover.
4. **H0:** the four edits of §2e, in `prove_or_verify`, which serves both sides. Update
   `piop.md:439`.
5. **Errors:** a `ProveError` with a retryable variant. Reclassify the zero-`τ`, nonce-overflow
   and H0 aborts as retryable.
6. **`good_S`:**
   - a prover-side recorder and evaluator, with grouping of equal upper functionals;
   - timing at Recovery against the 16.5 ms budget (`coverage.md:686-691`);
   - a counter of failures by hypothesis (H0–H4).
7. **Caller retry with cap `c`:** in orchard (`RecoveryKey::prove` or a helper), in the bench
   and in the fixture builders.
8. **Gate 1:** run the Gate 0 harness with the S `Layout` at the actual Recovery geometry
   (`small@30231`; also `small` and the zakura `data_words`), plus the forced kinds.
9. **Validation decision** (definition below). Until then the orchard `PROFILE` stays seeded and
   the pinned digests and proofs do not change.
10. **After validation:**
    - switch `PROFILE` to S;
    - regenerate the orchard pins (§2h) and the hinoki known answers;
    - update the docs (§2i).
11. **Lean:**
    - capture model and fixtures (§2h), after the pinned upstream commits carry S;
    - `notes/schedule.md` row 0;
    - the `OpeningLayout` instance for S, with `E` and `P` independent of the header;
    - theorem C with `good := good_S`;
    - `Retry.lean` and the ROM retry theorem.
12. **Retire the seeded path,** or keep it as a test-only reference, once 10 and 11 are done.

**"Validated"** should mean all of the following.

- (i) Gate 1 at the actual Recovery geometry (`packed_log 15`, frame `cf1204760338` or its S
  variant, 30,231 data words, and the zakura value once known), on honest draws:
  - every draw with `good_S` true is covered: `rank(A·P_S) + 1 = rank(A|W)`, leak 0;
  - every forced kind of Gate 0 is covered or rejected by `good_S`;
  - the `good_S` failure frequency is measured with and without grouping, with a stated
    confidence bound;
  - the `good_S` runtime is inside budget.
- (ii) Theorem S proved in Lean for that geometry with no `sorry`, and theorem C instantiated
  with `good := good_S`. The three statements stay separate (exact algebraic hiding given
  `good_S`; completeness of the retry policy; end-to-end ROM ZK).
- (iii) The Rust S path passes the cross-version rejection tests.

## 6. Open questions for the designers

1. **How to version S against seeded proofs and keys.**
   - Options:
     - (a) the frame flag bit 5 of byte 0;
     - (b) a new key-digest tag (`key/v3`) and new domain strings (`… v2`);
     - (c) both.
   - **Recommend (a).** One byte reaches all five transcript absorbs and the key digest. The
     Lean side carries the frame as data, so no Lean definitions change. (b) touches
     `Blake3.lean:184-185` and every capture.
2. **Scope of H0.**
   - Options:
     - (a) BEEP fold challenges and the three γ blocks only (94 coins at Recovery);
     - (b) also `β` (`pcs/mod.rs:449`), the GKR finish weights, and the trace `δ, η`.
   - **Recommend (a)**, which is what Theorem S uses. Raise (b) separately if the ZK schedule of
     the reductions needs it. `β` is listed as `batchBeta` coins in `ZK:Prefix.lean:277-278`.
3. **How to keep the seeded path selectable.**
   - Options:
     - (a) a ladder prefix and `Policy` field;
     - (b) a cargo feature;
     - (c) a test-only module.
   - **Recommend (a).** Both paths run in the same binary for cross-rejection tests and Gate 1,
     and the frame flag already distinguishes them.
4. **Profiles outside S's geometry** (the 2^16 profile and the crate's small test keys).
   - Options:
     - (a) generalize S with per-profile `m_0`, `m_1` and a block plan, with `Policy::new`
       checking the hypotheses;
     - (b) S only at the Recovery geometry, seeded elsewhere;
     - (c) move the tests to the Recovery geometry.
   - **Recommend (b) now, (a) later.** Keep `view_count ≤ 2048` as a cheap necessary check for
     both placements.
5. **Error type and which aborts are retryable.**
   - **Recommend** `ProveError::{Retryable(PublicAbort), Failed(String)}`, with H0, `good_S`,
     zero `τ` and nonce overflow all `Retryable`. RNG failure is `Failed`: it is not a public
     abort.
   - Put a `prove_with_retries(c)` helper in orchard, not in hinoki, so that `prove` stays
     single-attempt as decided.
6. **Grouping equal upper functionals.**
   - Without it, about 0.5% of honest attempts fail at Recovery (§3). That is harmless for
     completeness at `c ≥ 17`, but it is a visible retry rate and a timing signal.
   - **Recommend grouping in the implementation.** In Lean, use Theorem P with grouped
     functionals (`coverage.md:672-673`). Then (H4) is stated on distinct uppers.
7. **Where `good_S` runs.**
   - Options:
     - (a) after `prove_or_verify` returns, from a recorded tape;
     - (b) interleaved, aborting early.
   - **Recommend (a)** for simplicity and for the ROM argument. All coins are needed anyway, and
     an early abort saves little (§2f).
8. **Which tree carries S first.** The Lean fixtures pin `zcash/orchard f2df96c` and
   `zcash/halo2 2c08393`. Zakura's Recovery key digest (`cce9e93a…`) differs from the
   fixtures' (`9abdc15c…`).
   - Options:
     - (a) implement S in both trees;
     - (b) re-pin the fixtures to zakura-core;
     - (c) keep the fixtures seeded until S is validated, then move them in one step.
   - **Recommend (c)**, with the decision between (a) and (b) taken before step 11 of §5.
9. **Which `data_words` Gate 1 must use.** The upstream fixture gives 30,231. Zakura's Recovery
   relation may differ.
   - **Recommend** printing `key.beep.data_words` for zakura's `RecoveryKey` and running Gate 1
     at both values if they differ.

Items marked OPEN in this note:

- zakura's Recovery `data_words`;
- the Pallas sacrifice count `n_P`;
- the number of compact-nonce challenges;
- the `good_S` failure rate (no RESULTS-S.md yet);
- whether the written binding-point analysis counts seed grinding;
- the exact `packed_log` of the test keys;
- the numeric hypotheses of S at the no-slack `2^15` profile.

# rust-placement-s.md — the structured placement S in the Rust, as a selectable path

> Archived. The local Rust branch described here is not maintained. Upstream keeps one attempt
> with no rank or coverage check and no retry (#1489, a check with retries, was closed
> unmerged), so nothing here describes a planned behaviour of the Rust.

State: 2026-12-25. Repository `zakura-core/common`, local branch
`hinoki-zk-placement-s` at `8fd5d966`. **Nothing is committed.** The working tree holds two
uncommitted changes, one on top of the other:

1. the zero-coin reject and the split of proving errors (`rust-change.md`, patch
   `0001-zero-coin-reject-and-error-split.patch`, not in this PR), by an earlier agent;
2. this change, alone in the patch `0002-placement-s-selectable.patch` (§14; not in this PR).

No commit, push, fetch, branch switch, stash, reset, checkout or restore was made. No Lean file,
the working plan or the progress log was edited. `rust-change.md` was not edited: its table of differences is
updated here, in §9.

## 0. Summary

* The structured placement S is implemented beside the seeded witness masking and is **selected by
  the ladder's prefix**: `beep-mask-pallas-compact-s:` (pad region 2,048 words) or
  `beep-mask-pallas-compact-s/2560:` (region 2,560). Every existing ladder keeps the seeded witness
  masking. **No production profile, pinned key, digest, known answer or fixture changed**: no file
  other than `.rs` sources is modified, and the pinned-byte tests pass on the stored files (§12).
* An S key and a seeded key have different frames (bit 5 of byte 0), so different key digests
  and different transcripts everywhere the frame is absorbed. An S proof has no masking seed. Each
  verifier rejects the other's proofs (tested at the BEEP level, at the key level and on the real
  Recovery relation).
* Key generation checks the layout hypotheses of `coverage-general.md` §2.1 with integers and
  refuses a key the family does not cover, naming the hypothesis.
* The prover runs the pruned public check (`Prune.goodCheckPruned`) on every opening of an S
  key and returns `ProveError::Retryable(PublicAbort::PublicCheck)` when it fails. The verifier
  does not run it.
* The rank test of Gate 1 is ported as an ignored test. **No refutation**: every honest opening
  that passed the check is covered, `rank(A·P) + 1 = rank(A|W)`, at all four sizes (§7).
* The check costs **7.0 ms** at `2^16` in a build with `pclmulqdq` (`-C target-cpu=native`), 43% of
  the 16.5 ms budget, and **45 ms** in a stock x86-64 build, which has no carry-less multiply
  instruction: 2.7 times the budget. At the key switch size it costs 10 ms (65 ms stock), as
  much as the opening itself (§7). The harness's 2.96 ms used an AVX-512 kernel that the crate
  does not have.
* **No honest opening failed the check**: 0 of 1,398 real openings and 0 of 600,000 random tapes
  over the four sizes (§7).

## 1. What is implemented, by file

All paths are under `crates/hinoki/src/` unless said otherwise. The Lean names are those of
`PQZcash/Hinoki/ZK/`.

| File | What | Lean definition it matches |
|---|---|---|
| `pcs/beep/placement_s.rs` (new) | `Blocks { cube, home, lane_end }`: the block counts of one key, in blocks of 128 words. `Blocks::for_key`: the rule of the family and the integer checks (§3). `Layout`: `mask` (fresh pads), `mask_with` (given pads), `extend_weights`. No seed anywhere. | `LayoutS.Placement` with `cubeBlocks = cube`, `homeBlocks = home`, `laneBlocks = lane_end − cube − home`, `blockBlocks = F − lane_end`, `blk` the four kinds in this order, and `home` the slot map that sends copied pad `σ` to lane `σ mod 15` of group `σ div 15` of the home blocks (`Layout::home_word`; a group is one lane of level 1 of one block, 16 words). It never has the top lane (`home_ne`) and is injective (`home_injective`, tested pad by pad). `mask_with` is `LayoutS.P` plus the data (`DataLayout`); `extend_weights` is the extended weights `ℓ'`. |
| `pcs/beep/public_check.rs` (new) | `Tape` (the public data of one opening), `Shape`, `passes(shape, pins, tape) -> Option<bool>`: the pruned check (§4). | `Prune.goodCheckPruned`: `GoodCheck.nonzeroCheck`, `deltaCheck`, `indepLevelCheck`, `rigidCheck` (`linkDetCheck`), `Prune.level₁CheckPruned` (`GoodCheck.goodLevelCheck` on `Prune.pruneList` of `GoodCheck.singlesList`, with `carries` and `nextList`). The weights are `Disclosures.weight₁` and `stepWeight`. |
| `pcs/commitment.rs` | `NovelBasis::factors(log, point)`: the factors whose products are `NovelBasis::at`. HEAD had no such method (the harness added one); this is the smallest equivalent, with a test against `at`. | The tensor points of `NovelCoins` / `NovelRows`. |
| `pcs/beep/mod.rs` | `enum Placement { Seeded (default), Structured(Blocks) }` as a field of `Policy`; `Policy::new` unchanged in signature and result; `Policy::new_structured(.., region) -> Result<Policy, &'static str>`; `counts()`; the frame flag and region bits; `Binding::mixer_seed: Option<Seed>`; `prepare_message`, `physical_weights`, `bind_policy`, `binding_points`, `bind` take the seed as an option; `Transcript::tape` recorded by `points`, `coins`, `positions` and one `record_weights` per fold of the second level; the check in `beep::prove`. | The frame is data on the Lean side. The zero-coin reject is `CompactS.zeroBad` (patch 0001). |
| `pcs/mod.rs` | `CommittedWitness::mixer_seed` is an option; re-export of the default region. | |
| `proof/proof_encoding.rs` | The seed is written if the binding has one, and read if the key has the seeded witness masking. An S proof header is 72 bytes (root, two pins, nonce) where a seeded one is 104. | |
| `proof/keygen.rs` | The ladder prefix (§2). | |
| `proof/mod.rs` | Doc of `OpeningProfile::ladder`. | |
| `lowmem/mod.rs` | `HinokiKey::into_device` panics on an S key (§10, D5). | |
| `error.rs` | Doc and message of `PublicAbort::PublicCheck`, which patch 0001 had reserved. | The stop of an attempt of the model on `Decoder.good = false`. |
| `pcs/beep/structured_tests.rs` (new, tests only) | §6. | Gate 1's rank test. |
| `proof/tests/mod.rs`, `proof/tests/binary_circuit.rs` | One new key-level test; one line follows the type of `mixer_seed`. | |
| `crates/orchard/.../ironwood_join_split/testing.rs` | One test: the real Recovery relation (N = 2) under S. | |

`git diff --stat` of this change alone (working tree against the tree with patch 0001), before
the follow-up to the review (§16 has the numbers after it):

```
 crates/hinoki/src/error.rs                         |  11 +-
 crates/hinoki/src/lowmem/mod.rs                    |   7 +
 crates/hinoki/src/pcs/beep/mod.rs                  | 343 +++++++--
 crates/hinoki/src/pcs/beep/placement_s.rs          | 500 +++++++++++++   (new)
 crates/hinoki/src/pcs/beep/public_check.rs         | 631 +++++++++++++++++ (new)
 crates/hinoki/src/pcs/beep/structured_tests.rs     | 770 +++++++++++++++++++++ (new, tests)
 crates/hinoki/src/pcs/commitment.rs                |  36 +
 crates/hinoki/src/pcs/mod.rs                       |   4 +-
 crates/hinoki/src/proof/keygen.rs                  |  47 +-
 crates/hinoki/src/proof/mod.rs                     |  10 +
 crates/hinoki/src/proof/proof_encoding.rs          |  15 +-
 crates/hinoki/src/proof/tests/binary_circuit.rs    |   2 +-
 crates/hinoki/src/proof/tests/mod.rs               |  70 ++
 crates/orchard/.../ironwood_join_split/testing.rs  |  26 +
 14 files changed, 2395 insertions(+), 77 deletions(-)
```

About 1,450 of the inserted lines are tests.

**A unit to watch.** In the Rust, `cube` and `home` count **blocks** (`C = 8`, `H = 8` at
Recovery). The notes write the family as `S(m_0, m_1, H)` with `m_0 = 8·C` **coefficients**
(`S(64, 80, 8)`). The check's `Shape::cube_coefficients` is `m_0`.

## 2. The selector and the versioning

**Selector.** `OpeningProfile::ladder` begins with

* `beep-mask-pallas-compact:` — the seeded witness masking, as before;
* `beep-mask-pallas-compact-s:` — placement S with a pad region of 2,048 words;
* `beep-mask-pallas-compact-s/<words>:` — placement S with a pad region of `<words>` words.

The rest of the ladder (`6-8~14-10`) is parsed as before. `keygen.rs` turns the prefix into
`Policy::new` or `Policy::new_structured`, and the choice lives in `Policy::placement`. Both
placements are in one binary, which the cross-rejection tests need.

**Versioning.** `Policy::frame()` sets bit 5 of byte 0 (`STRUCTURED_FLAG = 0x20`) for S, and puts
`region / 128 − 16` in bits 3 to 7 of byte 2, above the first lane count, which is 4. For the seeded
witness masking both are zero, so its frame is byte for byte what it was (tested:
`[0xd0, 18, 4, 0x76, 3, 0x38]` at `2^16`; the pinned keys confirm it). The frame is absorbed by the
circuit transcript (`proof/mod.rs:224`), the transcript of the exchanges (`pcs/mod.rs:339`), the
witness-binding transcript and the opening transcript (both through `bind_policy`,
`pcs/beep/mod.rs:433`), and it is hashed into the key digest (`pcs/beep/mod.rs:420`). So the flag
and the region reach every transcript and the digest with no new domain string and no new digest
tag.

The region is in the frame because two S keys of one circuit with different regions have
different layouts. With the rest of the frame and the number of data words (absorbed by
`bind_policy`) it determines the layout: `cube` and `lane_end` are functions of the counts that
the frame fixes.

**No seed.** For S the binding has `mixer_seed: None`. Nothing absorbs a seed, the header has none,
and `Policy::physical_weights` refuses a binding whose seed does not fit the key's placement (a seed
under S, none under the seeded witness masking), so a verifier cannot be handed the other kind.

**Pin derivation.** Unchanged in form: the two binding points are the samples of the transcript
`"Halo2 BEEP witness binding v1"` after the root, the frame and the number of data words. Under S
no seed follows. So the points are a function of the root and the key (`placement-s-impact.md`
§2c: the seed-grinding surface of the seeded path does not exist under S).

## 3. The validation at key generation

`Policy::new_structured(packed_log, inverse_rate_logs, query_work, second_fold_log, data_words,
slack_logs, region)`:

1. The size is `max(packed_log, ceil_log2(data_words + region))`, the rule of the seeded path with
   `region` for `PAD_WORDS`. The range checks of `Policy::new` follow, with the same error
   (`"invalid BEEP parameters"`). The two counts of the seeded witness masking
   (`hidden_pads_per_lane`, `view_count ≤ PAD_WORDS`) are not applied to S.
2. `Blocks::for_key` takes the counts of the opening from `Policy::counts()` (opened columns `q_0`,
   `q_1`; DEEP points per fold `d_k`; 2 binding points; the binding points of the switch), which
   are computed as `prove_or_verify` computes them, and applies the rule of the family:
   `cube = ⌈(q_0 + pins + Σ_{k ≤ l_0} d_k) / 8⌉`, `home = region / 128 − cube`,
   `lane_end = min(F, 80)`, with `F` the number of final words.
3. Integer checks, each with its own error text:

| Check | Hypothesis of `coverage-general.md` §2.1 | Error contains |
|---|---|---|
| 16 and 8 lanes (`second_fold_log = 3`) | (G1): the family is stated and measured for blocks of 128 words | `16 and 8 lanes` |
| 2 binding points | (G1) `pins ≥ 2` | `two binding points` |
| `region` is 16 to 47 whole blocks | the frame has five bits for it | `pad region` |
| `home ≥ 1` | (G2) | `no home block` |
| `cube + home ≤ lane_end` | (G2) `C + H ≤ m_1 ≤ F` | `passes the lane-pad blocks` |
| `8 (lane_end − cube − home) + F − lane_end ≤ 120 · home` | (G2) `replicated ≤ slots` | `more copied pads than home slots` |
| for each fold `t` of level 0: `2^(l_0−1−t) q_0 + pins + d_1 + … + d_(t+1) ≤ 2^(l_0−1−t) · 8 · cube` | (R0), Lean `GoodProb.Room` | `(R0)` |
| for each fold `i` of level 1: `2^(l_1−1−i) q_1 + d + s_i + 2 ≤ 2^(l_1−1−i) · lane_end` | (R1), Lean `GoodProb.RoomL` | `(R1)` |
| the same plus `⌊q_0 / 2^i⌋` for `i ≥ 1` | (R1c) | `(R1c)` |

The last part of (G2), `start ≥ region`, holds by the size rule, and `Layout::valid` tests it again
when a message is masked.

(R1c) is a margin and not a hypothesis of the theorem (`coverage-general.md` §2.1): without it a
key is still sound, and openings whose positions group are retried. It is enforced here because
the note lists it among the hypotheses of the family. It is what refuses the key switch profile
without query grinding. **Open choice D6.**

What the rule gives (tested from real `Policy` values in `structured_tests.rs` and from the
counts in `placement_s.rs`):

| Key | ladder, grinding | size | `(cube, home, lane_end)` in blocks | pads | disclosed values |
|---|---|---|---|---|---|
| Recovery, 30,231 words | `6-8~14-10`, 18 | `2^15` | (8, 8, 80) | 1,776 | 1,136 |
| Recovery N = 2, 32,460 words | same | `2^16` | (8, 8, 80) | 2,032 | 1,410 |
| Recovery N = 5, 73,449 words, region 2,048 | same | `2^17` | **refused**: more copied pads than home slots (G2) | | |
| Recovery N = 5, region 2,560 | same | `2^17` | (8, 12, 80) | 2,544 | 1,926 |
| key switch, 3,692 words | `4-7~12-11`, 13 | `2^13` | (10, 6, 64) | 1,712 | 1,311 |
| key switch without grinding | `4-7~12-11`, 0 | `2^13` | **refused**: (R1c) | | |
| any key below `2^13` words | | `≤ 2^12` | **refused**: (R1) | | |
| `recursive_k = 4` | | | **refused**: 16 and 8 lanes | | |

A region of 2,560 words is also accepted at `2^16` ((8, 12, 80)) and gives a key different from
the one with 2,048. That member was not measured by the harness. **Open choice D2.**

## 4. The public check

**Where.** In `beep::prove`, after `prove_or_verify` returns success, and only for an S key.
`prove_or_verify`, which the verifier shares, got one statement: it hands the weights before
each fold of the second level to the tape, if there is one. `Transcript::points`, `coins` and
`positions` copy what they sample to the tape, if there is one. Only `beep::prove` creates a
tape. So the verifier's code path has no tape and no check (`placement-s-impact.md` §6 Q7,
option (a)).

**What it reads.** The two binding points (recomputed from the root), every block of evaluation
points, every block of coins, both sorted position sets, and the first `lane_end · 2^(l_1 − i)`
weights before fold `i` of the second level (640, 320 and 160 fields at Recovery). All public.
It never sees the message, a pad or an opened value.

**What it tests**, in the order of the code (`public_check::check`):

1. The binding points differ (not a test of `goodCheckPruned`: the failure of the model's pin
   solve, §5). No fold challenge of level 0, first scalar of a fold of level
   0, or first scalar of the switch is zero (`nonzeroCheck (level₀ κ)`, `κ.switchScale ≠ 0`).
2. `δ = x + a + x a ≠ 0` for every batched vector at every fold of level 0 (`deltaCheck`).
3. At each fold of level 0, independence on the cube coefficients of: the opened columns on every
   remaining lane, the upper functionals of the fold's DEEP points (equal ones, and ones equal to an
   opened column's, counted once), and those of all vectors batched before (`indepLevelCheck`). In
   block form: the opened columns are eliminated once, every other functional is reduced lane by
   lane.
4. From the second fold on, rank 2 of the rows `(link · δ, wt · δ)` over the vectors batched
   before the fold before, and rank 3 with the third column `wt (1 + a)` at the last fold
   (`rigidCheck` = `linkDetCheck` from the second round). It fails for fewer than two folds.
5. At each fold of level 1: its challenge and first scalar are nonzero; independence on the
   first `lane_end` blocks of the opened columns on every remaining lane, the distinct upper
   functionals of the fold's DEEP points and of the singles, and the even and odd halves of
   the weights; then the singles of the next fold are the DEEP points and the carried singles
   (`goodLevelCheck`, `carries`, `nextList`). The first singles are the binding points of the
   switch, the positions of level 0 and the last DEEP points of level 0 (`singlesList`), less
   those whose factors over the final message are those of an opened column of level 1
   (`pruneList`).

Apart from the first test it is a transcription of the harness's `good_pruned()` (`lean_h0 &&
h1_level0 && lean_h2 && lean_linkdet && prune_level1`), which was compared with the Lean model on 1,615 forced draws
(`coverage-general.md` §4). Functionals are compared on the whole table by their tensor factors.

**The verifier does not run it.** What I found in the Lean: the docstring of
`Recovery.recovery_final_rom_successOnly_finite_security` (`RecoveryFinal.lean:380-394`) and
`RecoveryRom.lean:49` say that the public check and the pivots are of the model's prover only and
that "the development has no statement about the decision of a verifier". No Lean statement asks a
verifier to run `goodCheckPruned`. A proof that would fail it is sound. So the check is
prover-side only, and the comments of `public_check.rs`, of `beep::prove` and of
`PublicAbort::PublicCheck` say so. One test shows it: with the zero-coin rule switched off by the
existing test hook, a zero fold challenge makes the prover report `PublicCheck`, and the verifier
(rule off) accepts the same transcript.

**After a failed check.** `beep::prove` returns the error and drops the proof bytes. `hinoki`'s
`prove` stays one attempt; `orchard`'s `prove_with_retries` (patch 0001) already retries on any
`Retryable`.

## 5. The pin solve

**What the model does** (`RecoveryPins.lean`, `CompactS.pivotSolve`, `cubePiv`): an attempt draws
the two pin values and solves two cube pads (cube block at final index 0, lane 0 of level 1,
lanes 0 and 1 of level 0) so that the values at the binding points are the pins. The matrix of
the pin map on these pivots is the Vandermonde matrix of the binding points. The solve fails
exactly when `z_1 = z_2`.

**What the Rust does**, at HEAD and now: it draws every pad and computes the two pin values
(`Policy::bind`).

**What differs, exactly.** (i) The order: the model fixes the values and solves two pads; the Rust
fixes all pads and computes the values. When `z_1 ≠ z_2` the map from the two pivot pads to the
two values is a bijection for any fixed choice of the other pads, so the joint law of (pads,
values) is the same. (ii) The failure event: the model's attempt fails when `z_1 = z_2`; the Rust
would go on.

**What I implemented.** No solve. The Rust's public check has one test that `goodCheckPruned`
does not have as a separate test: it fails when the binding points are equal (step 1 of §4). So
an S prover stops on the model's failure event and reports it as `PublicAbort::PublicCheck`:
the model's attempt fails when the solve fails or its check fails, the Rust's when its check
fails, and the two events are the same. I did not determine whether the other steps would fail
on equal binding points without this test; the review did (§16: step 3 fails on them, so the
test changes no outcome). Probability `2^-128` per attempt. **Open choice
D7**: whether the model changes to "draw and compute" or the Rust gets a real solve.

## 6. Tests

New tests, all passing. `(r)` = release only (ignored in debug builds), `(i)` = `#[ignore]`.

| Test | What it shows |
|---|---|
| `placement_s::tests::the_family_has_the_members_of_the_design` | the four members and their pad counts; `2^17` refused at 2,048 and accepted at 2,560 |
| `…::a_key_outside_the_family_is_refused_by_name` | the error of each hypothesis |
| `…::every_pad_has_its_own_home_and_cancels_from_the_opening` | for every unit pad: its home is below the data and is the home of no other pad; the extended weights vanish on it (`ℓ'·P = 0`); `on_pads` is `row · P` |
| `…::the_masked_message_opens_to_the_data` | `⟨ℓ', M⟩ = ⟨ℓ, data⟩`; every word from the region on is masked; bad inputs are refused |
| `commitment::tests::basis_vectors_are_the_products_of_their_factors` | `NovelBasis::factors` |
| `public_check::tests::a_generic_opening_passes_and_a_short_tape_is_no_opening` | (c), hand-built tape at the `2^16` shape |
| `…::a_low_pair_of_positions_passes_only_the_pruned_check` | (c): positions 2, 3 at level 0 with position 0 at level 1. The unpruned check rejects, the pruned check passes. Without position 0 at level 1 the adjacent pair passes both |
| `…::positions_that_carry_too_many_singles_fail` | (c): nine cosets of four positions give 49 functionals at the last fold; on 48 blocks they are dependent and the check fails; on the family's 80 it passes |
| `…::dependent_points_and_zero_directions_fail` | (c): equal binding points; a binding point whose lane point is an opened position; equal DEEP points; `δ = 0`; a zero scalar |
| `structured_tests::the_circuits_openings_are_the_members_of_the_family` | the table of §3 from real policies, the frame bits, the refusals |
| `…::a_seeded_policy_is_what_it_was_and_differs_from_a_structured_one` | (b): the seeded frame is unchanged; digests differ; two regions give two digests |
| `…::a_structured_opening_verifies_without_a_seed` | (a): `2^13`, the key switch profile, the smallest member |
| `…::openings_of_the_two_placements_reject_each_other` | (b): each BEEP verifier with the other's proof, also with the binding fitted to its own placement |
| `…::a_failed_public_check_is_a_retryable_error_of_the_prover_alone` | the error; the verifier accepts the same transcript; the next attempt succeeds |
| `…::structured_openings_verify_at_the_sizes_of_the_recovery_circuit` (r) | (a): synthetic relations of 30,231, 32,460 and 73,449 words at `2^15`, `2^16`, `2^17` (region 2,560), production ladder and grinding |
| `…::the_pads_cover_an_opening_of_the_key_switch_size` (r) | the rank test at `2^13`: 1,311 fields, `rank(A·P) = 1,305`, `rank(A\|W) = 1,306` |
| `…::the_pads_cover_every_honest_opening_that_passes_the_check` (i) | (d): the rank test at `2^16` (or `HINOKI_S_SIZE`), `HINOKI_S_DRAWS` openings |
| `…::measure_the_public_check` (i) | the runtime and the rejection count |
| `proof::tests::the_structured_placement_has_its_own_keys_and_proofs` | (b) through `keygen` and the whole prover: three keys (seeded, S, S/2560), nine key and proof pairs, only the three matching ones verify; the errors of key generation |
| `orchard … testing::recovery_proves_with_the_structured_mask_placement` | (a), (b): the real Recovery relation N = 2 at `2^16` under `beep-mask-pallas-compact-s:6-8~14-10`; it and the pinned profile reject each other |

**How the rank test works** (`structured_tests::covered`). For one real opening, taken with its
tape: (1) the weights before every fold are replayed from the coins by the same functions as
`prove_or_verify`, and compared with the slices the prover recorded; (2) each field of the view (the
two pin values, then every field the prover sends, without the omitted lane of the opened columns of
level 1, `final_rows`) is written as an explicit functional of the committed message; (3) every
functional is applied to the real message and **compared with the field the real prover sent** (a
test-only tap, `Tape::views`), so the explicit matrix `A` is the real view; (4) `A·P` comes from
`Layout::on_pads`, and `A·E` on four random data vectors; (5) one elimination gives `rank(A·P)` and
the rank on the pads and the probes. Covered means the second is the first plus one: the only
combination of the view that is free of the pads is the claim. With four probes a leak of any
dimension shows.

Existing tests touched: `tests::Opened` in `pcs/beep/mod.rs` became `pub(super)` with a
constructor `with(policy)`, and one line of `binary_circuit.rs` unwraps the option. No assertion
of an existing test changed.

## 7. Measurements

Machine: AMD Ryzen 7 PRO 8840HS, 16 threads. The timings below were taken while no other
build or test ran; the counts were partly taken under load. Logs, scratch files not in this PR:
`measure.log`, `measure2.log`, `measure3.log`.

### The runtime of the check

`measure_the_public_check`: median over real openings (least, most), in ms. The time of the check
includes the two binding points and `NovelBasis::new`. "Opening" is the BEEP opening before it,
with its grinding and without the commitment or the rest of the proof. The check runs on one
thread.

Build with `RUSTFLAGS="-C target-cpu=native"` (the field multiplication uses `pclmulqdq`), 31
openings per size:

| Size | check | opening | check / opening |
|---|---|---|---|
| `2^16` (Recovery N = 2) | **7.03** (7.00, 7.29) | 199 (109, 372) | 3.5% |
| `2^15` | 6.85 (6.80, 14.5) | 130 (46, 247) | 5.3% |
| `2^17`, region 2,560 (N = 5) | 7.70 (7.63, 7.98) | 332 (206, 621) | 2.3% |
| `2^13` (key switch profile) | **10.06** (9.91, 11.8) | 10.8 (7.7, 16.8) | 93% |

Stock x86-64 release build, as `cargo test --release` gives it (no `pclmulqdq`: the crate uses its
portable carry-less multiplication), 15 openings per size:

| Size | check | opening | check / opening |
|---|---|---|---|
| `2^16` | **45.3** (45.2, 45.4) | 303 (206, 395) | 15% |
| `2^15` | 43.8 (43.8, 43.9) | 189 (146, 224) | 23% |
| `2^17`, region 2,560 | 46.9 (46.9, 47.2) | 598 (436, 992) | 8% |
| `2^13` | **64.6** (64.0, 64.9) | 26.7 (24.5, 31.3) | 2.4 times |

Earlier runs at `2^16` agree: 7.34 ms (9 openings, native), 7.43 ms (200 openings, native, machine
under load), 45.2 ms (9 openings, stock).

Against the budget of 16.5 ms at `2^16` (5% of a 330 ms prove, `RESULTS-S.md` of the Gate 0 harness, not in this PR):

* with the instruction, 7.0 ms: 43% of the budget;
* without it, 45 ms: 2.7 times the budget.

Two things to note.

1. **The cost depends on the build.** It is set by the field multiplication: about 1.8 million of
   them, one at a time (an estimate from the two timings: about 4 ns each with the instruction,
   about 25 ns without). The harness's 2.96 ms came from an AVX-512 `VPCLMULQDQ` kernel
   (`gate0.rs`, `axpy`, four products per instruction) that the crate does not have. I added none.
2. **At the key switch size the check costs as much as the opening** (native), or more than twice
   as much (stock). The check does not shrink with the message: its size is set by the counts of
   the opening (58 and 33 opened columns there, against 38 and 28), not by the number of words. The
   budget of 16.5 ms was stated for Recovery. Nobody has stated one for the key switch.

Ways to make it cheaper, none taken and none measured (**open choice D8**): keep the rows of the
opened positions in reduced form and reduce only the free columns (my estimate: about 1.7 times
fewer multiplications); reduce each upper functional once as a column vector and scale it into
the lanes, since all but the two weight halves are products of a lane vector and a column vector
(my estimate: about 2.7 times fewer in total); a vector kernel like the harness's; a compile-time
or run-time choice of `pclmulqdq`, which would also speed up the rest of the prover.

### The rejection count

Zero rejections, at every size.

| Size | real openings checked | failed | random tapes checked | failed | 95% bound on the rate, from the tapes |
|---|---|---|---|---|---|
| `2^16` | 686 | 0 | 300,000 | 0 | `1.0 · 10^-5` |
| `2^15` | 218 | 0 | 100,000 | 0 | `3.0 · 10^-5` |
| `2^17`, region 2,560 | 168 | 0 | 100,000 | 0 | `3.0 · 10^-5` |
| `2^13` | 326 | 0 | 100,000 | 0 | `3.0 · 10^-5` |

A real opening is a whole run of the prover's `prove_or_verify` with a tape, on a fresh
commitment with fresh pads. A random tape has uniform binding points, evaluation points, coins
and distinct positions, and the weights that follow from them for one fixed claim: the law of
the tape of an honest opening when the hash is a random oracle, without the grinding. The bound
is the one-sided 95% bound `3/n` for a count of zero.

This agrees with the harness, which found 0 pruned rejections in 1,150,000 draws at `2^16`
(bound `2.6 · 10^-6`), 0 in 425,000 at `2^17` and 0 in 60,000 at `2^13`
(`RESULTS-GENERAL.md` §5, §8). There the unpruned check of the Lean (`GoodS'`) rejected 1 draw in
1,150,000 at `2^16` and 27 in 60,000 at `2^13`, and the literal predicate, which does not group
equal functionals, `2.7 · 10^-3` and 18%. So the rate that matters for the retry cap is below
what these runs can see. The zero-coin reject is separate (94 coins of 128 bits at Recovery,
`2^-121.4`) and was not seen either.

### The rank test

`the_pads_cover_every_honest_opening_that_passes_the_check`, native build, real openings:

| Size | openings | passed the check | covered | fields of the view | `rank(A·P)` | `rank(A\|W)` |
|---|---|---|---|---|---|---|
| `2^16` | 440 | 440 | **440** | 1,410 | 1,404 | 1,405 |
| `2^15` | 112 | 112 | **112** | 1,136 | 1,130 | 1,131 |
| `2^17`, region 2,560 | 62 | 62 | **62** | 1,926 | 1,920 | 1,921 |
| `2^13` | 220 | 220 | **220** | 1,311 | 1,305 | 1,306 |

**No refutation.** In all 834 openings the check passed and `rank(A·P) + 1 = rank(A|W)`. The
ranks are the same in every opening of a size, and they are the ranks the harness reports
for honest draws (1405/1404, 1921/1920, 1306/1305; `RESULTS-GENERAL.md` §6, §8). The view has
five fields more than its rank at every size: relations among the sent fields that hold for
every message.

What this does not show: no honest opening failed the check, so the direction "check fails" was
not sampled on real openings (the hand-built cases of `public_check.rs` cover it at the level of
the check). And the test is on honest openings only: the harness's 95 forced kinds were not
ported.

To repeat (through the mirror workspace of §12):

```
RUSTFLAGS="-C target-cpu=native" cargo test --offline --release -p zakura-hinoki --lib -- \
  --ignored --nocapture --exact pcs::beep::structured_tests::the_pads_cover_every_honest_opening_that_passes_the_check
# HINOKI_S_SIZE=13|15|16|17 (default 16), HINOKI_S_DRAWS=<openings> (default 2)
… --exact pcs::beep::structured_tests::measure_the_public_check
# HINOKI_S_SIZE, HINOKI_S_PROOFS=<real openings> (default 4), HINOKI_S_TAPES=<random tapes> (default 2,000)
```

About 1.4 s per opening at `2^16` for the rank test with the native build.

## 8. The choices of `placement-s-impact.md` §6

| Q | Choice taken | Why |
|---|---|---|
| 1, versioning | (a) the frame flag, bit 5 of byte 0; plus the region in the free bits of byte 2 | The frame already reaches the five transcript absorbs and the key digest. No domain string or digest tag changes, so nothing of the seeded path moves. The region must be bound too, since it is now a parameter. |
| 2, scope of H0 | (a), by patch 0001 | Unchanged here. The check tests the coins of `nonzeroCheck` again; the transcript has already rejected all of them. |
| 3, selector | (a) a ladder prefix and a `Policy` field | As recommended. Both paths are in one binary. Adapted to HEAD: the region is part of the prefix because the owner made it a parameter. |
| 4, profiles outside S | (a) the general family with `Policy` checking the hypotheses, for keys that select S; every other key stays seeded | `coverage-general.md` gives the family and the rule. The recommendation's "keep `view_count ≤ 2048` for both placements" is not followed: under S the pads are 1,712 to 2,544 by the layout and (R0), (R1) are the conditions. |
| 5, error type | by patch 0001; this change makes `PublicCheck` real | |
| 6, grouping | the Lean's: `Level.Good` on distinct upper functionals with carried singles, and pruning | The owner decided on the pruned check. |
| 7, where the check runs | (a) after `prove_or_verify`, from a tape | As recommended. |
| 8, which tree | zakura-core only, selectable; the Lean fixtures stay seeded | (c). |
| 9, which `data_words` | zakura's own: 32,460 (N = 2), 73,449 (N = 5), 3,692 (key switch), and 30,231 for the `2^15` member | The tests use these. The real N = 2 relation runs under S in `orchard`. |

## 9. The differences between the model and the Rust, updated

The rows of `rust-change.md` §5, with what this change does to them. Classes as there: **(a)**
the Rust now matches the model; **(b)** stays an idealization; **(c)** needs the owner's
decision. Rows not listed (A1 to A3, B1 to B7, B9 to B15, C9 to C11) are unchanged; C8 was
resolved on the Lean side (addendum of `rust-change.md`).

### (a) Changed by this change — for keys that select S only

| # | Was | Now |
|---|---|---|
| C1 → A4 | No placement S in the Rust. | `placement_s.rs`, an instance of `LayoutS.Placement`, for the keys whose ladder selects it. Production keys still mask from a seed: C1 stays open for them (D1). |
| C2 → A5 | No public check, no recorder, nothing measured. | `public_check.rs`, the tape, `PublicAbort::PublicCheck`; the runtime, the rejection count and the rank test of §7. |
| C5 → A6 | No versioning. | The frame flag and the region bits; digests and transcripts differ; cross-rejection tested at three levels. `DEVICE_KEY_VERSION` is untouched: a device key cannot be an S key (D5). |
| C6 → A7 | `Policy::new` accepted every compact profile. | `Policy::new` is unchanged for the seeded witness masking. `Policy::new_structured` refuses what the family does not cover (§3). |
| C4 → A8 (partly) | The model's attempt fails when `z_1 = z_2`; the Rust went on. | The S prover stops on that event. The solve itself is not implemented: B16. |

### (b) Stays an idealization of the model

| # | Difference | Why harmless, or what it costs |
|---|---|---|
| B8 | (unchanged in substance) The binding points are the samples of a separate transcript, which the Rust runs again inside the opening. | Under S that transcript absorbs no seed, so the points are a function of the root and the key. `beep::prove` computes them a third time for the check. |
| B16 (new) | The pin solve. The model draws the pin values and solves two cube pads; the Rust draws all pads and computes the values. | The same joint law when `z_1 ≠ z_2` (§5). On `z_1 = z_2` both stop. |
| B17 (new) | The pads. The model's pads are uniform field elements. The Rust expands them from one fresh 32-byte seed with the crate's XOF (`random_fields`), as it does the pads of the seeded witness masking and the salts. | A pseudorandom generator in place of uniform pads. Not specific to S. |
| B18 (new) | The check's inputs. The model's check is a function of the coins of the frame and `ℓ'`. The Rust's reads a tape of what the transcript sampled, and the weights the prover folded. | The tape is copied at the three sampling functions and nowhere else. The rank test compares the recorded weights with a replay from the coins on every opening it analyses. No theorem compares the tape with the model's coins. |
| B19 (new) | The check's form. The Rust eliminates in block form and compares functionals by their tensor factors; the Lean compares them by values on unit vectors (`rowOn`, `keyed`) and tests determinants for `linkDetCheck`. | The same predicate: equal factors and equal values on all unit vectors are the same for tensors, and "some minor is nonzero" is "the rank is full". A reading, supported by the hand-built cases and by the harness's comparison with the Lean. |
| B20 (new) | The geometry. The Lean's `Geometry.recovery` is the `2^15` key. | The Rust takes the general family of `coverage-general.md`, whose members at `2^13`, `2^16`, `2^17` are measured, not proved (that note, §5). C3 stays. |

### (c) Needs the owner's decision

| # | Difference | What is open |
|---|---|---|
| C1 | Production keys use the seeded witness masking. | D1: switch the profiles or not. |
| C3 | The numbers of the model are those of `2^15`; no production key is at `2^15`. | Unchanged. The Rust side now supports all four sizes under S. |
| C7 | Fixtures and the profile switch in `orchard`. | Nothing regenerated. §11 says how. |
| C10 | The cap of the attempts. | D4. With the check, an attempt of an S prover fails with the measured rate of §7. |
| C12 (new) | The pad region at `2^17`. | D2. |
| C13 (new) | Device keys. | D5. |
| C14 (new) | (R1c) as a condition of key generation. | D6. |
| C15 (new) | The check's cost without `pclmulqdq`. | D8. |

## 10. Open choices for the owner

* **D1. Switching the production profiles.** Not done, by instruction. To switch a key, change
  its ladder prefix (`orchard`: `ironwood_join_split/proof/mod.rs:42`,
  `key_switch/authorization.rs:56`; `hinoki`: `proof/tests/known_answers.rs:18`). Every digest and stored
  proof of that key then changes (§11).
* **D2. The pad region at `2^17`.** N = 5 has 73,449 data words and needs 12 home blocks: a
  region of 2,560 words (`…-s/2560:`). With 2,048 key generation refuses it. Not decided here.
  The alternatives the notes give are a different rule at `2^17` or keeping N = 5 seeded. Also
  open: whether one region should serve all Recovery keys. 2,560 is valid at `2^16` too
  ((8, 12, 80); a member the harness did not measure), and it moves the size boundary: with 2,560 a key
  stays at `2^16` only up to 62,976 data words, where 2,048 allows 63,488.
* **D3. Fixtures.** None regenerated. The S tests make their proofs on the fly.
* **D4. The retry cap.** No constant chosen. `prove_with_retries(max_attempts)` exists in
  `orchard` (patch 0001) and no production code calls it. §7 gives the measured rate.
* **D5. Device keys.** `Policy::placement` is skipped by serde, so the bytes of a seeded device
  key are unchanged and `DEVICE_KEY_VERSION` stays 1; `HinokiKey::into_device` panics on an S
  key. To let a device prove under S: store the placement (`Blocks` or the region), which changes
  the bytes of every device key, raise `DEVICE_KEY_VERSION`, and regenerate
  `circuit_proof_test_case_ironwood_key_switch_authorization_device.bin`. The memory and the
  time of the check were not sized for a device; the device proves the key switch, the size
  at which the check is most expensive relative to the opening (§7).
* **D6. (R1c).** Enforce at key generation (now) or leave it as a margin.
* **D7. The pin solve.** Change the model to "draw and compute", or implement the solve.
* **D8. The cost of the check** in builds without a carry-less multiply (§7).
* **D9. Whether the verifier should reject equal binding points or a failed check.** Not done:
  the model has no statement about the verifier. It would be a consensus rule.
* **D10. Documentation.** The book and the proof-format documents (`placement-s-impact.md` §2i)
  were not touched: S is experimental.

## 11. If production is switched later

Per key, after changing its ladder prefix:

1. **Key digests.** `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test --release -p
   zakura-orchard --features recovery-circuit --lib recovery::` rewrites
   `crates/orchard/src/circuit_data/circuit_description_ironwood_recovery`, `…_recovery_5`,
   `…_key_switch_authorization` and the stored proof
   `circuit_proof_test_case_ironwood_recovery.bin` (`ironwood_join_split/tests/fixtures.rs`,
   `key_switch/authorization/tests.rs`). The device proof
   `circuit_proof_test_case_ironwood_key_switch_authorization_device.bin` needs D5 first.
2. **Hinoki's known answers.** `known_answers.rs` pins hex digests and four stored proofs under
   the Recovery ladder. Update `PROFILE` there, set
   `HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS=1` to replace the proofs, and update the digests the
   failing assertions print.
3. **N = 5.** Its ladder must carry the region (D2), or key generation refuses it.
4. **Retries.** A prover of an S key can return `PublicCheck`. Production callers need
   `prove_with_retries` with a cap (D4).
5. **Sizes.** A proof shrinks by the 32 bytes of the seed. The message size does not change at
   2,048 (the region equals `PAD_WORDS`).
6. **The Lean side.** The fixtures of the Lean development pin other trees
   (`placement-s-impact.md` §6 Q8).

To regenerate the measurements: §7 and the header of `structured_tests.rs`.

## 12. Build and test results

These are the results before the follow-up to the review. §16 has the counts after it.

Commands were run offline through the mirror workspace of `rust-change.md` §6
(a scratch directory, `--offline`, not `--locked`;
`CARGO_TARGET_DIR=…/common/target/zk-mirror`). The repository's `Cargo.toml` and `Cargo.lock` are
untouched and no dependency was added.

No Rust file was edited after these ran (`find -newer` against the first log is empty).

### Builds and lints (all exit 0)

| Command | Result |
|---|---|
| `cargo +nightly fmt --all -- --check` | clean |
| `cargo +stable clippy --features <CI set of zakura-hinoki: default,device-key,device-prover,multicore,std,unstable-temporary-products> --all-targets --no-deps -p zakura-hinoki -- -D warnings` | clean |
| `cargo +stable clippy --features <CI set of zakura-orchard, less dev-graph, plotters, image, aarch64-asm> --all-targets --no-deps -p zakura-orchard -- -D warnings` | clean |
| `cargo +1.97.1 check -p zakura-hinoki` | ok |
| `cargo check --release --all-targets -p zakura-hinoki --no-default-features --features std,halo2_proofs/multicore` | ok |
| `cargo check -p zakura-hinoki --no-default-features --features std` | ok |
| `cargo check --all-targets -p zakura-hinoki -p zakura-halo2-proofs --no-default-features --features batch,multicore,unstable-hinoki,device-key` | ok |
| the same with `batch,unstable-hinoki,device-key,device-prover` | ok |
| `cargo +1.97.1 build -p zakura-hinoki -p zakura-halo2-gadgets --target thumbv7em-none-eabihf --no-default-features --features zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki` (no-std) | ok |
| `cargo +1.97.1 check -p zakura-orchard`; the same with `--no-default-features --features backend-halo2,hardware-wallet`; `cargo check -p zakura-orchard --features recovery-circuit --benches` | ok |

The four orchard features left out of the lint need crates that are not in the offline cache
(the same exclusion as for patch 0001).

### Tests

"Before" is the tree with patch 0001 (`rust-change.md` §6).

| Command | Before | Now |
|---|---|---|
| `cargo test -p zakura-hinoki` (debug, as CI) | 195 passed | **210 passed**, 0 failed, 4 ignored |
| `cargo test --release -p zakura-hinoki -p zakura-halo2-proofs --no-default-features --features batch,multicore,unstable-hinoki,device-key` | 206 | **223 passed**, 2 ignored; halo2_proofs 317 passed |
| the same with `batch,unstable-hinoki,device-key,device-prover` | 209 | **226 passed**, 2 ignored; halo2_proofs 270 passed |
| `cargo +1.97.1 test --release -p zakura-hinoki --features device-key` | 206 | **223 passed**, 2 ignored |
| `cargo test --release -p zakura-halo2-gadgets --features unstable-hinoki,hinoki/multicore --lib -- utilities::hinoki ecc::chip::simplified_swu` | 53 | 53 passed |
| the same with `--features unstable-hinoki-temporary-products` | 56 | 56 passed |
| `… --features unstable-hinoki,hinoki/multicore,test-rigidity --lib -- ecc::chip::simplified_swu utilities::hinoki::edwards utilities::hinoki::foreign_field` | 23 | 23 passed |
| `cargo test --release -p zakura-orchard --features recovery-circuit,test-rigidity --lib recovery::` | 94 | **95 passed** |

The differences are the new tests and nothing else: 15 in debug (9 unit tests, 5 of
`structured_tests`, 1 key-level test; 4 ignored: two release-only, two measurements), 17 in
release (the two release-only ones run), 1 in orchard.

### No pinned byte changed

* `git status` of the repository lists `.rs` files only: no stored proof, digest file or other
  data file is modified. `proof/tests/known_answers.rs` differs from HEAD by patch 0001 only;
  patch 0002 does not touch it.
* The tests that compare with pinned bytes pass on the stored files:
  `known_answers::{product_gate_digests_are_pinned, indexed_lookup_answers_are_pinned,
  binary_circuit_answers_are_pinned}`, `binary_circuit::{layered_products_verify_the_pinned_proof,
  separated_words_verify_the_pinned_proof}`, `transcript::tests::batched_fields_match_pinned_challenges`;
  in orchard `recovery_circuit_and_verifying_key_are_pinned`, `stored_join_split_proof_verifies`,
  `key_matches_the_pinned_digest`.
* `a_seeded_policy_is_what_it_was_and_differs_from_a_structured_one` pins the frame of the
  seeded Recovery policy.

## 13. Changelog text

No pull request, so no fragment `docs/changelog/unreleased/<PR-number>.md` was written. The text,
to follow the fragment of `rust-change.md` §7:

```markdown
## zakura-hinoki

### Added

- An experimental structured placement of the compact mask, selected by the ladder prefix
  `beep-mask-pallas-compact-s:` (pad region of 2,048 words) or
  `beep-mask-pallas-compact-s/<words>:`. It has no masking seed: its proofs are 32 bytes
  shorter, and its keys and proofs are distinct from those of the seeded witness masking. Key
  generation refuses a circuit whose opening the placement does not cover. Its prover runs
  a public check on each opening and reports a failure as `PublicAbort::PublicCheck`, a
  retryable error; verifiers do not run the check. A device key cannot use it.

### Changed

- Nothing for existing ladders: keys, digests and proofs under
  `beep-mask-pallas-compact:` are unchanged.
```

## 14. The patch

The patch `0002-placement-s-selectable.patch` (not in this PR) is this change alone: the working tree against
the tree with patch 0001. How it was made: before my first edit I copied the three crates that
patch 0001 touches, as they stood (HEAD plus patch 0001), to
`<scratch>/rust2/base/crates/{hinoki,orchard,halo2_gadgets}`, in a scratch directory not in
this PR.
At the end:

```
cd <scratch>/rust2/pd     # a -> ../base, b -> the repository
for c in halo2_gadgets hinoki orchard; do
  git diff --no-index --no-prefix --no-color a/crates/$c b/crates/$c
done > 0002.patch
sed -i 's|^diff --git b/crates/\(.*\) b/crates/|diff --git a/crates/\1 b/crates/|' 0002.patch
```

`git diff --no-index` compares two directories and reads no repository; the `sed` line gives
the three new files the same `a/` prefix as the others. Checked:

* `git archive HEAD` of the three crates plus patch 0001 (`git apply`) is equal to the snapshot
  (`diff -r`), so the snapshot is the tree of patch 0001;
* patch 0002 applies to it with `git apply -p1` and with `patch -p1`, and the result is equal
  to the working tree (`diff -r`).

So the working tree is HEAD `8fd5d966` + 0001 + 0002, in that order. The patch has 14 files and
no binary hunk. `git status` of the repository shows `.rs` files only.

## 15. Not done

* No production profile switched, no fixture or digest regenerated (D1, D3).
* The pad region at `2^17` is not decided (D2). No retry cap (D4).
* No pin solve (D7). No S for device keys (D5).
* The check is not optimized, and misses the budget in builds without `pclmulqdq` (D8).
* The rank test covers honest openings. The 95 forced kinds of the harness's suite were not
  ported; four of their classes are in the hand-built cases of `public_check.rs`.
* A full real Recovery proof under S was run for N = 2 only. The `2^15` and `2^17` sizes and the
  key switch size run on synthetic relations of the right number of data words.
* The `semver` workflow and the `wasm32-wasip1` build were not run (not installed), as for
  patch 0001. This change alters no public signature; it adds accepted values of
  `OpeningProfile::ladder`.
* The Lean was not touched.

## 16. After the review

`rust-review.md` §1 has one finding above note level, S1: five changes to the public check
(`public_check.rs`) that no test noticed. This section is the follow-up. It adds tests and
comments, and one refusal in the parser of the ladder (N9). **The check, the layout, the frame
and every key are what they were**; the pinned-byte tests pass on the unchanged files and
`git status` still lists `.rs` files only.

### The five mutants

Four are now killed by a test of `pcs/beep/public_check.rs`. The fifth is equivalent.

| Mutant (the review's name) | Test that kills it | The forced tape |
|---|---|---|
| step 2 deleted (M2) | `a_fold_that_sends_a_deep_point_to_zero_fails` | the challenge of the third fold is `a / (1 + a)` for the direction `a = z^2` of a DEEP point `z` of the first fold (the reviewer's tape) |
| step 4 deleted (M1) | `reciprocal_binding_points_fail_the_rank_of_the_links` and the next | binding points `(z, 1/z)`, on two tapes (the reviewer's tape) |
| rank 3 weakened to "at least 2" at the last fold (M8) | `two_vectors_in_the_weights_fail_the_rank_of_the_last_fold` | the scalar of every DEEP point of the first two folds is zero |
| the fold's own DEEP points left out of step 3 (M9) | `a_deep_point_of_the_last_fold_at_a_batched_vector_fails` | a DEEP point of the last fold of the first level at `z^16` for a binding point `z`, and one at `z^8` for a DEEP point `z` of the first fold |
| the scalar of the weights dropped in step 4 (M6) | none: **equivalent** | see below |

Each test also asserts that a tape next to the forced one passes (the point moved by one, one
scalar restored, the other binding points), so the rejection is of the forced value and not of
the tape.

**Each tape fails only the step it targets.** `check` is one function and has no entry point per
step, and I added none. The evidence is the run of every forced tape against every mutant on a
scratch copy (never the repository): a tape that the mutant "step k deleted" accepts passes
every other step.

| Forced tape | unchanged | M1 | M2 | M6 | M8 | M9 |
|---|---|---|---|---|---|---|
| zero direction of a DEEP point | rejects | rejects | **accepts** | rejects | rejects | rejects |
| reciprocal binding points (two tapes) | rejects | **accepts** | rejects | rejects | rejects | rejects |
| two vectors in the weights | rejects | **accepts** | rejects | rejects | **accepts** | rejects |
| DEEP point at a batched vector (two tapes) | rejects | rejects | rejects | rejects | rejects | **accepts** |

So the reciprocal binding points fail the rank of the second fold and nothing else (M8 still
rejects them), and the tape with two vectors fails the rank three of the last fold and nothing
else. I verified the reviewer's two tapes this way and did not take them on trust; the
determinant of the second fold is a nonzero multiple of `(z1 + z2)(1 + z1 z2)`, which I
derived again.

With the tests in place (`cargo test --release -p zakura-hinoki --lib pcs::beep::`, 35 tests
where the review had 31):

| Mutant | Result |
|---|---|
| none | 35 pass |
| M1 | 2 fail: `reciprocal_…`, `two_vectors_…` |
| M2 | 1 fails: `a_fold_that_sends_…` |
| M8 | 1 fails: `two_vectors_…` |
| M9 | 1 fails: `a_deep_point_of_the_last_fold_…` |
| M6 | 35 pass (equivalent) |

Scripts and logs, scratch files not in this PR: `mutate.py`, `mutants.sh`,
`mutants.txt`, `mutant-*.log`; `scratch_tests.py`, `mutants2.txt` for the table of outcomes.

### M6 is equivalent: no tape distinguishes it

The mutant replaces `*scalar *= fold.scalars[0] * theta` by `*scalar *= theta` in step 4. Write
`γ_u` for `fold.scalars[0]` of fold `u`. Step 1 has already returned `false` unless every `γ_u`
of the first level is nonzero, in the check and in the mutant alike. For a vector that entered
the batch before fold `e`, an induction over the folds gives, before fold `t`,

```
scalar = Γ · γ_(t-1) · scalar'      link = Γ · link'      Γ = γ_e · … · γ_(t-2)
```

where the primed values are the mutant's. So the row `(link δ, scalar δ, scalar (1 + a))` of the
check is the mutant's row times `Γ`, with its second and third entries times `γ_(t-1)`: a
nonzero factor on each row and one nonzero factor on two columns. The rank is the same, at
every fold, and step 4 uses nothing but the rank. The scalars of this batch are used nowhere
else.

I also ran both versions on 512 forced tapes that vary the rank (zero scalars of DEEP points
and of a binding point, reciprocal binding points, challenges with `θ = 0`): 432 rejected, 80
accepted, the same decision on every one.

What it means.

* For the Rust: the factor is inert in the check. I kept it, with a comment that says so, so
  that `scalar` is still the scalar of the vector in the weights. An optimized check (D8) may
  drop it.
* For the Lean: `Level0.Batch.next` has the same factor (`c.scale 0 * theta … * st.wt q`,
  `Level0.lean:250`) and `GoodCheck.linkDetCheck` the same rows, so by the same argument
  `Level0.LinkDet` does not change if every `c.scale k` is replaced by one, given
  `Level0.Nonzero`. Nothing is wrong: the factor is needed for `Batch.weight`
  (`stepWeight_eq`), not for the rank condition. No Lean statement says this, and I did not
  add one.

### Three things the work showed

1. **M9 matters at the last fold only.** If the DEEP points of a fold `t` before the last are
   dependent on the opened columns and the batched vectors, the same combination, read on the lanes
   whose next bit is zero, is a dependency at fold `t + 1`, where those DEEP points are
   batched. So step 3 at fold `t + 1` already rejects, and leaving the fold's own DEEP points
   out at folds 0 to 2 changes no decision. At the last fold of the first level nothing
   follows, and the test is of that fold.
2. **The tape for M8 needs zero scalars of DEEP points.** Step 1 tests the scalar of the weights
   of each fold and not those (as `GoodCheck.nonzeroCheck` tests `c.scale` and not `c.coeff`),
   so the tape is a legitimate input of the check. In a real opening
   `Transcript::coins` rejects such a tape before the check runs. I did not find a tape with
   every coin nonzero that fails the rank three of the last fold and passes the other steps,
   and I do not think one exists at these counts: the six DEEP points of the first fold would
   all have to be roots of one polynomial of low degree in the point. That is not proved.
3. **Equal binding points** (my test of step 1, §5): the review's mutant M10 shows that step 3
   rejects them without it. The test changes no outcome; it names the event.

### The two notes acted on (N9)

* `proof/keygen.rs`: a pad region that begins with `+` or `0` is refused ("expected the pad
  region without a sign or a leading zero"), where `…-s/+2560:` and `…-s/02560:` named the key of
  `…-s/2560:`. Tested in `the_structured_placement_has_its_own_keys_and_proofs`. No seeded ladder
  reaches this code. One alias is left on purpose: `…-s/2048:` is the key of `…-s:`, the explicit
  spelling of the default region. Refusing it is a one-line change if the owner wants one
  spelling per key.
* `pcs/beep/placement_s.rs`: a comment at the (R0) refusal says that the rule for the cube
  implies it and that it is kept as a guard. Nothing removed.

N1 to N8 are the owner's choices and were not acted on.

### Results after the follow-up

Offline through the mirror workspace, as in §12. No Rust file was edited after these ran.

| Command | Before the follow-up | Now |
|---|---|---|
| `cargo +nightly fmt --all -- --check` | clean | clean |
| `cargo +stable clippy --features <CI set of zakura-hinoki> --all-targets --no-deps -p zakura-hinoki -- -D warnings` | clean | clean |
| `cargo test -p zakura-hinoki` (debug) | 210 passed, 4 ignored | **214 passed**, 0 failed, 4 ignored |
| `cargo test --release -p zakura-hinoki --lib pcs::beep::` | 31 passed, 2 ignored | **35 passed**, 0 failed, 2 ignored |
| `cargo test --release -p zakura-hinoki -p zakura-halo2-proofs --no-default-features --features batch,multicore,unstable-hinoki,device-key` | 223 | **227 passed**, 2 ignored |
| the same with `batch,unstable-hinoki,device-key,device-prover` | 226 | **230 passed**, 2 ignored |
| `cargo +1.97.1 check -p zakura-hinoki`; the no-std build for `thumbv7em-none-eabihf`; `cargo check --all-targets` with the device-prover set | ok | ok |
| orchard, `--release --features recovery-circuit,test-rigidity --lib`, the filters `pinned`, `stored_join_split`, `structured_mask` | pass | 4 + 1 + 1 pass |

The four new tests are the whole difference. The full orchard `recovery::` suite and the gadget
suites were not run again: the follow-up changes no code that a seeded key reaches, and the
tests of the pinned digests and of the stored Recovery proof pass.

`git diff --stat` of patch 0002 now: 14 files, 2,501 insertions, 77 deletions
(`public_check.rs` 715 lines, `placement_s.rs` 504, `proof/keygen.rs` 54 changed,
`proof/tests/mod.rs` +81; the other files as in §1). The patch was regenerated by the
commands of §14 and verified the same way: HEAD `8fd5d966` + 0001 + 0002 equals the working
tree.

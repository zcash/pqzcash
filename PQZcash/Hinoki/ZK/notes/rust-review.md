# Independent review of the uncommitted Rust changes (zero-coin reject, placement S)

Reviewed: `zakura-core/common`, branch `hinoki-zk-placement-s`, HEAD `8fd5d966`,
working tree only (26 modified and 5 untracked `.rs` files, nothing staged,
`git diff | sha256sum` = `396e7fc8f19fc8bf…`). The repository was not modified. Paths below are
relative to that repository unless they are absolute. Line numbers are of the working tree.

Reviewer's scratch directory, not in this PR
(log in `log.md`, every run's output
in a `.log` file, mutation results in `mutants.txt`). Experiments ran on a private copy of
`crates/hinoki` in `ws2/` there, never in the repository.

**Counts: 0 blockers, 1 should fix, 9 notes.**

I found no soundness defect, no cross-verification between the two placements, no witness data
on an error path, and no disagreement between the code and the family rule or the Lean check.
The one finding above note level is about the tests of the public check, not about its code.

---

## 1. Findings

### S1 (should fix, confirmed). No test fails when step 2 or step 4 of the public check is deleted

`crates/hinoki/src/pcs/beep/public_check.rs`, the check at `:303`, its tests at `:547-630`.

```rust
// :347-353, step 2
for (t, fold) in folds[..l0].iter().enumerate() {
    if batched_before(t).any(|q| q.delta(t, fold.x) == F::ZERO) {
        return false;
    }
}
// :408-410, step 4
if rank != if last { 3 } else { 2 } {
    return false;
}
```

I applied one change at a time to a scratch copy of the file and ran
`cargo test --release -p zakura-hinoki --lib pcs::beep::` (31 tests, which includes the rank test
at the key switch size and every test of `public_check.rs`).

| Mutant | Change | Result |
| --- | --- | --- |
| M1 | step 4: the rank condition never returns `false` (`:408-410`) | **all 31 pass** |
| M2 | step 2: the `delta` test removed (`:350-352`) | **all 31 pass** |
| M6 | step 4: the scalar of the weights dropped, `*scalar *= theta` (`:419`) | **all 31 pass** |
| M8 | step 4: rank 3 at the last fold weakened to "at least 2" (`:408`) | **all 31 pass** |
| M9 | step 3: the DEEP points of the current fold left out of the rows (`:371-377`) | **all 31 pass** |
| M7 | step 5: `nonzero(fold)` of the second level removed (`:445-447`) | **all 31 pass** |
| M10 | step 1: the distinct binding points test removed (`:338-339`) | **all 31 pass** |
| M3 | step 3: the earlier batched vectors left out (`:378`) | 1 fails |
| M4 | step 5: the two halves of the weights left out (`:468`) | 1 fails |
| M1 + M2 | both | 1 fails |
| step 3 removed whole | | 1 fails |

So the only test of a zero direction (`:619-625`) is caught by step 2 and by step 4 alike, and
neither step is needed for it. Step 4 is the rank condition of the links (`linkDetCheck` /
`rigidCheck` of `GoodCheck.lean`), step 2 is `deltaCheck`.

Failure scenario. A later edit (the optimization that `rust-placement-s.md` D8 asks for is the
likely one) drops or weakens step 4. Every test stays green, `cargo test` and the release job
included. From then on the prover releases openings that the model's predicate excludes, and the
coverage theorem no longer applies to what it releases. No measurement can see this: an honest
opening fails these steps with probability about `2^-128`, which is why the author's random
tapes (100,000 to 300,000 a size) and the 26,000 of this review show zero rejections either
way. The check's agreement with the Lean `goodCheckPruned` rests on reading alone for these
steps. (I did that reading, step by step, and found them equal; see §2.)

M7 and M10 are of no consequence in production: the transcript rejects a zero coin before the
check runs (`beep/mod.rs:982-984`), and equal binding points fail step 3. M6, M8 and M9 are real
gaps of the same kind as M1 and M2.

Smallest fix. Two tapes that each fail one step only. I ran both against the unchanged check
(both give `Some(false)`) and against the mutants (the first kills M1, the second kills M2):

```rust
/// Binding points with z1 * z2 = 1: only the rank condition of step 4 fails.
#[test]
fn reciprocal_binding_points_fail_the_rank_condition() {
    let shape = shape(80);
    let tape = tape(&shape, 4, [spread(38, 100), spread(28, 50)]);
    assert_eq!(passes(&shape, &[PINS[0], PINS[0].inverse()], &tape), Some(false));
}

/// A DEEP point of the first fold that the third fold sends to zero: only step 2 fails.
#[test]
fn a_zero_direction_of_a_deep_point_fails() {
    let shape = shape(80);
    let mut tape = tape(&shape, 4, [spread(38, 100), spread(28, 50)]);
    let a = tape.points[0][0].square();
    tape.coins[5][0] = a * (F::ONE + a).inverse();
    assert_eq!(passes(&shape, &PINS, &tape), Some(false));
}
```

The first one comes from working the condition out by hand: at the second fold the two rows of
the binding points have determinant zero exactly when `z1 = z2` or `z1 z2 = 1`, whatever the
challenge. That the code agrees is some evidence that step 4 computes what it should. Tapes for
M6, M8 and M9 need more work; the harness's forced kinds (not ported, `rust-placement-s.md` §15)
are the natural source.

### Notes

**N1 (confirmed; disclosed by the author). The error type of three public functions changed.**
`proof/prover.rs:43-48` `HinokiKey::prove_circuit_with_binary`, `lowmem/mod.rs:465`
`DeviceKey::prove_circuit_with_binary`, `lowmem/mod.rs:569-575` `DeviceKey::prove_with_device`:
`Result<HinokiProof, String>` became `Result<HinokiProof, ProveError>`. `zakura-hinoki` is at
0.1.0 with a dated release in `crates/hinoki/CHANGELOG.md`. A caller that names the error type
(`let r: Result<_, String> = key.prove_circuit_with_binary(..)`) stops compiling; one that uses
`?` into `String` still compiles (`error.rs:95-100`). `.github/workflows/semver.yml` and
`changelog.yml` both trigger on any `.rs` change; there is no fragment for this change under
`docs/changelog/unreleased/` and no version change. Both are stated in `rust-change.md` §7 and
§8. Fix at the time of a pull request: the fragment, and the version that the semver job asks
for. I could not run the semver job (it needs crates.io), so "the job fails" is plausible, not
confirmed. Inside the workspace every caller compiles: `cargo check --all-targets -p
zakura-halo2-gadgets --features unstable-hinoki,…` passes, bench included.

**N2 (confirmed). The validation accepts the whole family, of which four members are measured.**
`pcs/beep/placement_s.rs:82-160` (`Blocks::for_key`), `pcs/beep/mod.rs:134` (`new_structured`).
On a grid of 47,040 parameter sets (data length, rates 4..7 and 5..8, work, slack, region)
17,023 are accepted: 92 distinct `(size, cube, home, lane_end)`, with sizes `2^13` to `2^18`,
cube 7 to 12, home 5 to 40. The notes and the Lean (`KeyOpening.lean`) instantiate four:
`2^13`, `2^15`, `2^16`, `2^17`. For every accepted set I asserted (G2), (R0), the pad count
`120 C + 7 m_1 + F`, pads inside the region, the frame bits, and on one layout per member with
random pads: the weights vanish on every pad, the opening equals the data's, every word from the
region on is masked, and exactly `pads` words of the region are used. All hold. So nothing is
accepted that the hypotheses of the family refuse. Whether a key outside the four measured
members should be selectable at all is the owner's call; if not, the smallest change is a list
of the four `(packed_log, region)` pairs in `Blocks::for_key`. I also ran the tree's rank test
(`covered`) on one honest opening at each of seven unmeasured members, and each is covered
(`rank(A [P | E]) = rank(A P) + 1`); the table is in §3.

**N3 (confirmed). The rule of the family is not bound by the frame.**
`pcs/beep/placement_s.rs:40` (`LANE_END = 80`), `:105-106` (the cube rule), `pcs/beep/mod.rs:393-412`
(`frame`). The frame binds the flag and the region; `cube`, `home` and `lane_end` follow from the
rest of the policy by code. If a later version changes `LANE_END` or the cube rule, two versions
derive different layouts for one key digest, and each rejects the other's proofs. That fails
closed (no false statement verifies), and the seeded witness masking has the same property today. It is a
thing to settle before S is a production placement: a version in the ladder prefix or one more
frame bit.

**N4 (confirmed; disclosed). `HinokiKey::into_device` panics on a key of the placement S.**
`lowmem/mod.rs:441-446`:
```rust
assert!(key.beep.has_mixer_seed(), "a device key can't use the structured mask placement");
```
Reached by a caller that builds a device key from an S ladder, not from untrusted bytes: a
device key's bytes always read back as seeded (`pcs/beep/mod.rs:89`, `serde(skip)` with the
default), and no proof byte selects a placement. Two asserts of the same kind were already in
this function. Fix if wanted: a fallible `try_into_device`.

**N5 (confirmed). At the key switch size the check costs more than the opening it follows, in a
build without `pclmulqdq`.** Measured with the tree's own `measure_the_public_check`, release,
stock target, least of the runs: `2^13` check 62 ms against 27 ms for the opening; `2^15` 48 ms
against 197 ms; `2^16` 46 ms against 303 ms; `2^17` 50 ms against 652 ms. (Medians are higher
and noisy, because the rank test ran beside the measurement.) The 46 ms at `2^16` agrees with
the author's 45.3 ms. I counted about 1.5 million field multiplications in the eliminations of
steps 3 and 5 (`public_check.rs:283-295`, full rows, schoolbook), which at 25 to 30 ns each in
the portable multiplier (`binary_field.rs:267`, compile-time gate, no runtime detection) is the
whole cost. Nothing is wrong; the cost is flat in the size, so it weighs most on the smallest
key. If it matters: runtime detection of `pclmulqdq` in `binary_field.rs`, which also speeds the
opening.

**N6 (confirmed). The orchard `prove` functions still return text.**
`crates/orchard/src/circuit/halo2/recovery/key_switch/authorization.rs:128`,
`ironwood_join_split/testing.rs:224`, `sapling_recovery/testing.rs:234`,
`orchard_recovery/testing.rs:166`. A caller of these sees a public abort only as the prefix
`"public abort, retry: "` of a `String` (`crates/hinoki/src/error.rs:73`). The typed error is at
the Hinoki functions and at `prove_with_retries`. No non-test code calls `prove_with_retries`,
and no bound on the attempts is chosen (the author's D4 / C10). With the seeded placement a
public abort is a zero coin (at most `113 / 2^128`), a zero sacrifice challenge, or a compact
nonce past 16 bits (about `e^-32` a ground challenge at 11 bits of work), so this matters only
once S is selected and an opening can fail its check.

**N7 (confirmed). A retry of a device proof replays the attempt if the device's generator is
stuck.** `lowmem/mod.rs:149-162`, `:588-602`: the seeds of a device proof are a hash of the key,
the instance, the advice, a counter and `fill_random`. With a generator that repeats, a second
attempt on the same advice has the same transcript and the same abort. Nothing leaks (the two
attempts are identical and neither emits a proof), and `retry.rs:59-75` stops at its bound. Also
`prove_with_device` consumes its `DeviceAdvice`, which is not `Clone`, so a retry synthesizes
again. The comment at `retry.rs:56-58` ("`attempt` must not replay an earlier one") is the
contract that this case does not meet.

**N8 (plausible, latent). The abort flag of a transcript is sticky.**
`transcript/mod.rs:52-65`: `abort` sets the flag, `failure` reads it, nothing clears it. Today
every `abort` is returned at once as `None` to the caller that asks `failure` on the same object
(`proof/prover.rs:100`, `:118`; `pcs/mod.rs:373`, `:382`, `:395`; `pcs/beep/mod.rs:1325`), and
`Blake2sTranscript` is not `Clone`, so the classification is right. If a later caller handled a
`None` and went on, a later false claim on that transcript would be reported as `Retryable`,
and a retry loop would spend its attempts on a witness that cannot prove. No fix needed now; a
`debug_assert!(self.1.is_none())` at the head of `abort` would catch a second one.

**N9 (confirmed). Two things in `placement_s.rs` that cannot happen.**
`:129-136`: the (R0) refusal is unreachable, because `cube` is the ceiling of
`(q_0 + pins + Σ deep_0) / 8`, which implies every (R0) inequality (0 of 30,017 refusals on the
grid). It is a harmless guard; a comment or a `debug_assert!` says the same. And
`proof/keygen.rs:122-124` parses the region with `usize::parse`, so `…-s/2048:`, `…-s/+2048:`
and `…-s/02048:` name the key of `…-s:`. The ladder is not hashed, so these are one key, not
four.

---

## 2. Checked and found sound

**A. Soundness and consensus.**

* Seeded keys verify as before, apart from the zero-coin rule. `Policy::build(None)`
  (`pcs/beep/mod.rs:156`) applies the checks of the old `Policy::new`. The frame of a seeded key
  is unchanged: bit 5 of byte 0 was always zero (`packed_log ≤ 18`), byte 2 was always 4
  (`:393-412`). `bind_policy` (`:431`) absorbs in the old order. `Transcript::coins` (`:975-986`)
  samples with the same `challenger.fields`, and `fields(1)[0]` equals the old `field()`
  (`transcript/mod.rs`). The pinned proofs and known answers still verify, and no removed line of
  the diff holds a hex literal.
* The zero-coin rule is one function in the shared `prove_or_verify`, at four sites (`:1085`,
  `:1151`, `:1162`, `:1265`); `beep::prove` (`:1298`) and `beep::verify` (`:1350`) both run it,
  and the low-memory prover uses the same `beep::prove`. Each site is pinned by a test: with the
  rule removed at one site at a time (scratch copy), 2 or 3 tests fail each time.
* No cross-verification. The flag `0x20` and the region bits are in the frame, which is in the
  key digest, the main transcript, the exchange transcripts and the opening transcript. The
  proof of an S key has no seed (32 bytes shorter, `proof/proof_encoding.rs`).
  `physical_weights` (`:383`) returns `None` for a seed with an S policy or no seed with a seeded
  one, so a proof decoded under the other key is rejected without a panic. With the flag or the
  region bits removed from the frame (scratch copy), 4 and 3 tests fail.
* The frame is unambiguous: region blocks 16..=47 give five bits 0..=31, shifted by 3, above
  `lanes_log[0] = 4` (`placement_s.rs:44-45`, `:164`).
* `Blocks::for_key` (`placement_s.rs:82-160`): lanes `[4, 3]` are tested first, so no shift
  underflows; the region is a multiple of 128 in 16..=47 blocks; `home ≥ 1`;
  `cube + home ≤ lane_end`; slots; (R1); (R1c). `Policy::build` uses `checked_add` for
  `data_words + region`. `2^17` with a region of 2,048 is refused, and tested.
* The opening of an S key is sound for the same reason as the seeded one: the verifier computes
  the physical weights from public data (`placement_s.rs:299-316`), and any committed message
  `m` defines the data `d_n = m_n + m_home(run(n))` with opened value `⟨w, d⟩`.

**B. Zero knowledge.**

* On `Retryable` the proof bytes are local and dropped in `beep::prove` (`:1324-1333`),
  `Opening::prove` (`pcs/mod.rs:352-400`), `prove_with_advice` (`proof/prover.rs`), the
  low-memory wrappers, and `retry.rs:59-75`. The timing line of `HALO2_BITZ_OPENING_TIMINGS` is
  printed on success only (`:1334-1343`).
* The error texts are constants. The abort reasons are functions of the transcript alone:
  `ZeroCoin` (`:982-984`), `ZeroSacrificeChallenge` (`pcs/gkr/transcript_masks.rs:196-199`,
  `proof/reductions/masked_pallas.rs:279-281`), `NonceOverflow` (`pcs/mod.rs:565-572`),
  `PublicCheck` (`:1327-1332`).
* The tape (`public_check.rs:74-115`) holds points, coins, positions and the weights before the
  folds of the second level, all public. Its `views` field exists under `cfg(test)` only.
* Each attempt draws fresh pads, salts and seeds from the system generator.
* `with_zero_coin` is unreachable outside tests: every use is under `#[cfg(test)]`
  (`pcs/beep/mod.rs:635-673`, `:811`, `:977-981`), and the release library
  `target/zk-mirror/release/deps/libhinoki-*.rlib` has no symbol with `zero_coin` in it
  (`nm -C`), where the test binary has them.

**C. `placement_s.rs` and `public_check.rs` against the notes and the Lean.**

* The layout (`placement_s.rs:195-316`) is that of `LayoutSFamily.lean`: word
  `n = j + 16 (j' + 8 B)`; home slot `σ` at lane `σ mod 15`, group `σ / 15` after the cube; one
  copied pad per group of 16 words up to `lane_end`, one per block of 128 after it; pads
  `120 C + 7 m_1 + F`. The four members give 1,712 / 1,776 / 2,032 / 2,544 pads and blocks
  (10, 6, 64), (8, 8, 80), (8, 8, 80), (8, 12, 80), as `coverage-general.md` §1 and
  `KeyOpening.lean:153-187`.
* `on_pads` (`:283-293`), which the rank test uses for the pads' columns, is the transpose of
  `mask_with` (`:256-278`): read, and checked on random pads for every member of the grid.
* (G1), (G2), (R0), (R1), (R1c) in `for_key` are those of `coverage-general.md` §2.1, term by
  term.
* `public_check::check` (`public_check.rs:303-`) against `Prune.goodCheckPruned`
  (`PruneCheck.lean`) and `GoodCheck.lean`: `delta = x + a + xa`, `theta = 1 + x + xa`, the link
  `wt (1 + a)² / δ` with 0 at `δ = 0`, `wt ← scale · θ · wt`, the vectors older than the fold
  (`q.tau < t`), rank 2 and rank 3 at the last fold, the singles (last DEEP points of the first
  level, the switch's points, the opened positions), the pruning by the rows of the final
  message, the carries, equal functionals counted once, the halves of the weights at
  `parity + 2 (lane + lanes · block)`, columns `8 · cube` and `lane_end`. The echelon
  (`:222-262`) is a correct test of independence. I found no index that can leave its slice.
  The check is stricter than the Lean in one place (distinct binding points, `:338-339`), which
  costs completeness only.
* The rank test is not vacuous: it asserts that every explicit row, applied to the prover's
  message, gives the field that the prover sent (`structured_tests.rs:565-570`), and that the
  replayed weights are the prover's (`:538-544`), before it compares ranks.

**D. Engineering.**

* I found no panic that untrusted bytes reach in the changed code: the verifier's paths return
  `None` / `false`, a zero coin included, and `beep::verify` accepts only a proof that it
  consumed whole (`pcs/beep/mod.rs:1350-1354`). The one new panic is N4, on a caller's key.
* `cargo +1.97.1 check` passes, and the `thumbv7em-none-eabihf` build without `std` passes.
* `ProveError`'s `Display` gives the old message for `Failed`, so text that callers logged is
  unchanged (`error.rs:70-78`).

---

## 3. Commands and results

All through the mirror workspace, offline:
`cd <scratch>/rust/ws` (a scratch directory, not in this PR), with
`CARGO_TARGET_DIR=zakura-core/common/target/zk-mirror`. Not `--locked`: in the
repository that fails offline on a crate that is not in the cache.

| Command | Result | Author's claim |
| --- | --- | --- |
| `cargo +nightly fmt --all -- --check` | exit 0, no output | clean: reproduced |
| `cargo +stable clippy --offline --features default,device-key,device-prover,multicore,std,unstable-temporary-products --all-targets --no-deps -p zakura-hinoki -- -D warnings` | exit 0 | clean: reproduced |
| `cargo test --offline -p zakura-hinoki` (debug) | 210 passed, 0 failed, 4 ignored | 210: reproduced |
| `cargo test --offline --release -p zakura-hinoki --features device-key` | 223 passed, 0 failed, 2 ignored | 223: reproduced |
| `cargo test --offline --release -p zakura-hinoki --no-default-features --features std,multicore,device-key,device-prover` | 229 passed, 0 failed, 2 ignored | (my feature set; the author's 226 is for another) |
| `cargo test --offline --release -p zakura-orchard --features recovery-circuit,test-rigidity --lib recovery::` | 95 passed, 0 failed | 95: reproduced |
| `cargo +1.97.1 check --offline -p zakura-hinoki` | exit 0 | ok: reproduced |
| `cargo +1.97.1 build --offline -p zakura-hinoki -p zakura-halo2-gadgets --target thumbv7em-none-eabihf --no-default-features --features zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki` | exit 0 | ok: reproduced |
| `cargo +stable check --offline --all-targets -p zakura-halo2-gadgets --features unstable-hinoki,hinoki/multicore,test-rigidity,std` | exit 0 | |
| the same with `clippy … -- -D warnings` | 28 errors, all on lines the diff does not touch | as `rust-change.md` §6 says; CI runs this crate without `-D warnings` |
| `git status --short` | 31 entries, all `.rs` | only `.rs` files differ: reproduced |
| removed lines of `git diff` with a hex literal | none | no pinned byte changed: reproduced |
| `git archive HEAD` of the three crates into scratch, then `patch -p1` of the patches `0001-…` and `0002-…` (not in this PR), then `diff -r` against the working tree | no difference (only the crates' dangling licence links) | HEAD + 0001 + 0002 is the working tree: reproduced |

The ignored tests of `structured_tests.rs`, release, stock target
(`HINOKI_S_SIZE=… cargo test --release -p zakura-hinoki --features device-key --lib structured_tests -- --ignored --nocapture`):

| Size | Openings with the rank test | `fields`, `rank(A P)`, `rank(A [P \| E])` | Random tapes | Failed the check |
| --- | --- | --- | --- | --- |
| `2^13` | 3 | 1311, 1305, 1306 | 20,000 | 0 |
| `2^15` | 1 | 1136, 1130, 1131 | 1,000 | 0 |
| `2^16` | 1 | 1410, 1404, 1405 | 4,000 | 0 |
| `2^17` | 1 | 1926, 1920, 1921 | 1,000 | 0 |

Experiments on the scratch copy (`ws2/`), release:

* `review_grid_of_accepted_policies`: 47,040 parameter sets, 17,023 accepted, every assertion of
  N2 holds. Refusals: 18,560 region, 6,372 slots (G2), 3,840 `invalid BEEP parameters`, 754 (R1),
  491 (R1c).
* `review_unmeasured_members_prove_and_verify`: 12 members that the tree does not prove at
  (`2^14`, `2^18`, regions 2,560 / 3,584 / 6,016, six pairs of rates). Three real openings each prove
  and verify, none aborts; 60 random tapes each, none fails the check.
* `review_rank_at_unmeasured_members`: the tree's `covered` on one honest opening at members
  that the tree does not measure. All pass the check and all are covered:

  | Size | `(cube, home, lane_end)` | `fields`, `rank(A P)`, `rank(A [P \| E])` |
  | --- | --- | --- |
  | `2^13` | (7, 9, 64) | 837, 831, 832 |
  | `2^13` | (10, 10, 64) | 1311, 1305, 1306 |
  | `2^14` | (8, 8, 80) | 1004, 998, 999 |
  | `2^14` | (11, 36, 80) | 1613, 1607, 1608 |
  | `2^14` | (8, 39, 80) | 1004, 998, 999 |
  | `2^16` | (8, 39, 80) | 1410, 1404, 1405 |
  | `2^18` | (8, 20, 80) | 2952, 2946, 2947 |

* The mutants of S1 (`cargo test --release -p zakura-hinoki --lib pcs::beep::`, 31 tests) and
  of §2 A (`cargo test --release -p zakura-hinoki --lib`, 211 tests): `mutants.txt`. The rule
  removed at one `coins` site: 2, 3, 3 and 2 tests fail. The flag out of the frame: 4 fail. The
  region bits out of the frame: 3 fail.
* `nm -C` on the release rlib and on the test binary, for the hook.

---

## 4. Not checked

* `cargo semver-checks` and the changelog job (network). `--locked` builds in the repository
  (the offline cache lacks one crate). `wasm32-wasip1`, aarch64, and CI's own feature sets.
* Clippy of `zakura-orchard`; the tests of `zakura-halo2-gadgets` and `zakura-halo2-proofs`;
  the orchard tests outside `recovery::`.
* A real Recovery proof under S at any size other than the one that the tree's test runs
  (N = 2). The rank test at more than one opening per recovery size.
* The agreement of `public_check::check` with the Lean is by reading, not by a differential
  test: there is no executable form of the Lean check here, and I ran neither `lake` nor
  `leap`. Tapes that isolate the mutants M6, M8 and M9 of S1 were not built.
* Whether the hypotheses (G1), (G2) suffice for coverage at every member is the claim of the
  Lean family theorem. I checked that the code enforces the hypotheses, and ran the rank test on
  one opening at seven unmeasured members; that is evidence, not a proof.
* An end-to-end zero sacrifice challenge and an end-to-end nonce overflow through
  `HinokiKey::prove_circuit_with_binary`: traced by reading, no test can reach them without a
  hook.
* Timing side channels of the prover beyond the public check, and everything outside the diff.

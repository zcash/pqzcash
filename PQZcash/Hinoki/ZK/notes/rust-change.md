# Rust change: the zero-coin reject and the split of proving errors

> Archived. The local Rust branch described here is not maintained. Upstream keeps one attempt
> with no rank or coverage check and no retry (#1489, a check with retries, was closed
> unmerged), so nothing here describes a planned behaviour of the Rust.

Written 2026-12-25. Repository `zakura-core/common`, local branch
`hinoki-zk-placement-s`, at `8fd5d966` (`main`). The changes are uncommitted in the working tree,
for manual review. Nothing was committed, pushed or fetched.

This note covers the part of the design that does not depend on the geometry of the opening.
`rust-drift.md` §0 found that no production Recovery key has the geometry the model proves
(`2^15` words), so the placement S, its frame flag, the `Policy::new` validation, the public check
and the fixtures are **not implemented**: they wait for the owner's decision on the geometry
(§5, class (c)). Two changes are implemented:

1. **The zero-coin reject (H0).** A fold challenge or batching scalar of the BEEP opening that is
   zero makes the prover and the verifier reject. It is never sampled again.
2. **The split of proving errors.** A prover makes one attempt and says whether its error is a
   public abort (retry) or a failure. `crates/orchard` gets a bounded retry.

No stored proof, key digest or fixture changed. The known-answer tests pass on the unchanged files
(§6).

Line numbers of the Rust are those of the working tree. Lean files are in `PQZcash/Hinoki/ZK/`.

## 1. Change 1: the zero-coin reject

### What, by file

| File | What |
|---|---|
| `crates/hinoki/src/pcs/beep/mod.rs:777` | New `Transcript::coins(count)`: samples `count` field elements as `points` does, and returns `challenger.abort(PublicAbort::ZeroCoin)` if one is zero. |
| same, `:876` | The first batching scalars (`1 + BINDING_SAMPLES = 3`: the claim and the two pins) come from `coins`. Was `points`, with no test. |
| same, `:937` | Every fold challenge `x` comes from `coins(1)`. Was `challenger.field()` with `if initial_fold && x == F::ZERO { return None; }`: the first fold only. |
| same, `:948` | The scalars of every fold (the claim and its DEEP points, `1 + fold_samples`) come from `coins`. Was `points`. |
| same, `:1051` | The scalars of the level switch (the claim, the next pins, the queried columns: `1 + b_1 + q_0`) come from `coins`. Was `points`. |

All four sites are in `prove_or_verify`, which `beep::prove` and `beep::verify` both run. So the
prover and the verifier apply the same test to the same coins. Evaluation points (the DEEP points
and the pins) still come from `Transcript::points` and may be zero. No coin outside the BEEP
opening is tested: this is §6 question 2, option (a), of `placement-s-impact.md` (§3 below).

### Why reject and not resample

The comment on `coins` says it in the code. At zero a fold keeps one half of the message and drops
the other, and a batched claim vanishes from the combination. A verifier cannot tell a transcript
whose coin was sampled again from one where the prover chose the coin, so the coin is never
sampled again: the transcript is rejected. The verifier only becomes stricter. An honest prover
meets a zero coin with probability `2^-128` per coin.

### How many coins

Measured with `coin_blocks` (a test helper that walks the policy as `prove_or_verify` does):

| Policy | `packed_log` | Fold challenges | Scalars | Coins |
|---|---|---|---|---|
| The model's (`6-8~14-10`, 30,000 words; test `the_smaller_compact_profile_has_94_nonzero_coins`) | 15 | 7 | 3 + 44 + 40 | **94** |
| IronwoodJoinSplit N=2, OrchardRecovery, SaplingRecovery at HEAD | 16 | 7 | 3 + 45 + 41 | 96 |
| IronwoodJoinSplit N=5 at HEAD | 17 | 7 | 3 + 47 + 41 | 98 |
| Key switch authorization at HEAD (`4-7~12-11`) | 13 | 7 | 3 + 42 + 61 | 113 |

The last three rows are from a temporary probe that printed `coin_blocks` for the policies of
`rust-drift.md` §0 (it reproduced their counts of disclosed values 1,410 / 1,926 / 1,311). The probe
is removed. Only the first row is a test in the tree.

### The Lean definitions it matches, and where it does not

* `CompactS.zeroBad` (`PlacementSRounds.lean:660`): the test of the note's H0 on one group of the
  opening. The attempt of the model stops in public on it (`stopOn G (zeroBad E.rd)`,
  `RecoveryRom.lean:151`) and the check at the end includes it (`Decoder.good`,
  `GoodProbRom.lean`).
* `H0'` (`GoodS.lean:136`) and its test `GoodCheck.nonzeroCheck` with `κ.switchScale ≠ 0`
  (`GoodCheck.lean:253`, `:448`), which is the first conjunct of `goodCheck` and of
  `Prune.goodCheckPruned` (`PruneCheck.lean:95`).

**The Rust rejects more coins than the model.** `H0'` and `zeroBad` test the fold challenges of
level 0, the one scalar per fold of level 0 that multiplies the weights (`scale₀ k`: the Rust's
`gamma[0]` at `:948`), and the scalar of the weights at the switch (`switchScale`: `gamma[0]` at
`:1051`). At the model's profile that is `4 + 4 + 1 = 9` coins. The Rust now tests all 94: also
the three first scalars, the fold challenges and scalars of level 1, and the scalars of the DEEP
points, the next pins and the queried columns. This is the scope the coordinator asked for
(`placement-s-impact.md` §2e). The extra 85 tests are a public function of the transcript. An
attempt of the Rust fails on them with probability at most `85 / 2^128`, where an attempt of the
model continues. The model does not have this term. It is row C8 of §5.

**The verifier's acceptance changed, with no version.** Before, a proof with a zero coin other
than the first fold challenge verified. Now it does not. Honest proofs meet this with probability
at most `113 / 2^128`. A prover who wants such a proof needs about `2^128 / 113` transcripts. No
frame byte or domain string changed, because the frame flag belongs to the placement S, which is
not implemented. Whether this rule may ship before the flag is the owner's decision (row C9).

### Tests

* `the_smaller_compact_profile_has_94_nonzero_coins` (`beep/mod.rs:1361`): the count above.
* `the_prover_reports_a_zero_coin_of_every_block_as_a_public_abort` (`:1429`): with the first coin
  of each sampling block forced to zero, and the last coin of all, `beep::prove` returns
  `Err(ProveError::Retryable(PublicAbort::ZeroCoin))`. With no coin forced the proof verifies. A
  false claim gives `ProveError::Failed`, not a public abort.
* `the_verifier_rejects_a_zero_coin_of_every_block` (`:1453`): for the same coins, a prover with the
  rule switched off completes a transcript that is consistent with the coin at zero, a verifier
  with the rule off accepts it, and the verifier with the rule rejects it. So the rule alone
  rejects it.
* `a_zero_coin_of_the_opening_is_a_retryable_error` (`proof/tests/mod.rs:660`): the same through
  `HinokiKey::prove_circuit_with_binary` and `HinokiKey::verify`, on a small compact key. The next
  attempt gives a proof that verifies.

**The test hook.** `with_zero_coin(index, enforce, run)` (`beep/mod.rs:470`, `#[cfg(test)]`) sets a
thread-local. `Transcript::coins` then replaces coin `index` of each opening on the thread by
zero, in the prover and in the verifier alike, and with `enforce = false` skips the rule. A real
transcript has a zero coin with probability `2^-128`, so the rule cannot be tested without a hook.
The hook and the counter field `Transcript::coins` exist only under `cfg(test)`. A release build
has neither.

## 2. Change 2: the split of proving errors

### What, by file

| File | What |
|---|---|
| `crates/hinoki/src/error.rs` (new) | `PublicAbort { ZeroCoin, ZeroSacrificeChallenge, NonceOverflow, PublicCheck }` (`#[non_exhaustive]`) and `ProveError { Retryable(PublicAbort), Failed(String) }`, with `is_retryable`, `Display`, `core::error::Error`, `From<String>`, `From<&str>`, and `From<ProveError> for String`. |
| `crates/hinoki/src/lib.rs` | `mod error;` and `pub use error::{ProveError, PublicAbort};`. |
| `crates/hinoki/src/transcript/mod.rs:15`, `:52`, `:60` | `Blake2sTranscript` has a second field, `Option<PublicAbort>`. `abort(reason)` records the reason and returns `None`. `failure(message)` gives `Retryable(reason)` if a reason was recorded and `Failed(message)` otherwise. Nothing absorbs the field and the verifier does not read it. |
| `crates/hinoki/src/pcs/gkr/transcript_masks.rs:199`, `crates/hinoki/src/proof/reductions/masked_pallas.rs:280` | A zero sacrifice challenge `τ` returns `transcript.abort(PublicAbort::ZeroSacrificeChallenge)`. Was `return None`. |
| `crates/hinoki/src/pcs/mod.rs:571` | A compact work nonce above 16 bits returns `transcript.abort(PublicAbort::NonceOverflow)`. Was `.ok()?`. |
| `crates/hinoki/src/pcs/mod.rs:352` | `Opening::prove` returns `Result<PairedProof, ProveError>`. Each `.ok_or("…")?` became `let Some(..) = .. else { return Err(transcript.failure("…")) }` with the same text. |
| `crates/hinoki/src/pcs/beep/mod.rs:1078` | `beep::prove` returns `Result<Vec<u8>, ProveError>`. |
| `crates/hinoki/src/proof/prover.rs:43`, `:64` | `HinokiKey::prove_circuit_with_binary` and `prove_with_advice` return `Result<HinokiProof, ProveError>`. |
| `crates/hinoki/src/lowmem/mod.rs:458`, `:562` | `DeviceKey::prove_circuit_with_binary` and `DeviceKey::prove_with_device` return `Result<HinokiProof, ProveError>`. |
| `crates/hinoki/src/proof/tests/{mod,binary_circuit,known_answers}.rs` | The tests name the new error type. No expected text changed. |
| `crates/halo2_gadgets/src/utilities/hinoki/edwards.rs:1110` | One test compared the error with a string. It now compares with `ProveError::Failed(..)`. The other callers compile unchanged through `From<ProveError> for String`. |
| `crates/orchard/src/circuit/halo2/recovery/retry.rs` (new) | `prove_with_retries(max_attempts, attempt)` and `ProveRetryError { Exhausted { attempts, last }, Failed(String) }`. |
| `crates/orchard/src/circuit/halo2/recovery/mod.rs:11`, `:24`; `crates/orchard/src/circuit.rs:44` | `mod retry;`, and `ProveRetryError` and `PublicAbort` exported from `orchard::circuit`, under `recovery-circuit`. |
| `…/ironwood_join_split/proof/mod.rs:112`, `:126`; `…/orchard_recovery/proof.rs:84`, `:96`; `…/sapling_recovery/proof.rs:96`; `…/key_switch/authorization.rs:184` | The key provers return `ProveError` and stay one attempt. |
| `…/ironwood_join_split/testing.rs:224`, `…/orchard_recovery/testing.rs:166`, `…/sapling_recovery/testing.rs:234`, `…/key_switch/authorization.rs:128` | The public `prove` keeps its signature (`Result<_, String>`, one attempt). New `prove_with_retries(.., max_attempts)` beside each, which returns `ProveRetryError`. |

### Why

The reductions are shared between the prover and the verifier and return `Option`. The verifier
only needs "reject". The prover needs to know whether a `None` was a false claim or a public
abort. Threading an error type through every shared reduction would change the verifier's code for
the prover's benefit. Instead the reason is recorded beside the hash state at the place that
aborts, and the prover asks the transcript when a reduction returns `None`. Four transcripts
of a proof run reductions that can return `None`: the circuit's, the two of the opening's
exchanges, and the BEEP opening's. Each is created in one place, none is cloned, and every `None`
of a reduction is mapped by `failure` on the transcript that the reduction ran on. The fifth, the
witness-binding transcript, has no abort.

`ProveError::Failed` keeps the old text, and `Display` prints it alone. So a caller that formats
the error sees what it saw before.

`prove` is one attempt, as decided. `hinoki` has no loop. The loop is in `orchard`.

### Which errors are which

| Event | Error | Verifier also rejects it |
|---|---|---|
| Zero fold challenge or batching scalar of the opening | `Retryable(ZeroCoin)` | yes (shared code) |
| Zero sacrifice challenge, Pallas or `GF(2^128)` | `Retryable(ZeroSacrificeChallenge)` | yes (shared code) |
| Compact work nonce above 16 bits | `Retryable(NonceOverflow)` | no such proof can be encoded |
| The public check of the placement S fails | `Retryable(PublicCheck)`: **reserved, no code returns it** | no |
| Witness does not satisfy the circuit, wrong instance shape, copy constraint | `Failed` | n/a |
| `SysRng` fails, pads or commitment cannot be allocated, a device proof is already running | `Failed` | n/a |

### The Lean definitions it matches

* **One attempt and its outcome.** `Result` (`Game.lean:48`) and `Retry.Run` (`Retry.lean:159`):
  an attempt is `done v` or `abort a`. `Ok(proof)` is `done`. `Err(Retryable(_))` is `abort`.
* **The loop.** `Retry.run n t` (`Retry.lean:177`): the first completed attempt, or `abort` with
  the `n` payloads when all fail. `prove_with_retries(max_attempts, attempt)` is that loop with
  `n = max_attempts`. `ProveRetryError::Exhausted` is the `abort` of `run`.
* **What is shown.** `Retry.successOnly` (`Retry.lean:193`): the proof, or `none`. The final
  corollary is about this view (`finalRealGame`, `RecoveryFinal.lean:194`, the argument `c` of
  `fsOpenSeededGame`).
* **The public stops of an attempt.** A zero sacrifice challenge is the abort of `Triple.stage`
  (`Triple.lean:335`, with the outcome of `Triple.View`, `:141`), counted by `Recovery.recovery_stopCounts` (`RecoveryStops.lean:377`: 1
  Pallas and 18 of `F128`). A zero coin is `zeroBad`. A nonce above the cap `2^16` is the cap of
  the 356 compact searches (`RecoveryFinal.lean:379-383`). `RecoveryRom.lean:52-53` listed as not
  covered that "the Rust returns an error when a rule of the step list stops the run", where the
  model's prover "stops the attempt in public and retries". With this change a caller can do what
  the model does.

`ProveError::Failed` has no counterpart. The theorem assumes `hw` (the pair satisfies the
relation), and the model has no failing source of randomness.

Three places where the Rust is not the model's loop:

* `prove_with_retries` gives its caller `attempts` and the last abort on exhaustion. The model's
  view on exhaustion is `none`. The caller is the prover, so this is not a leak by itself. A caller
  must not publish either. The number of attempts of a successful run is not returned.
* The cap is the caller's argument. No production code path calls a Recovery prover (the callers
  are the benchmark fixtures, tests and the key switch API), so nothing in the tree fixes `c`.
  The numeric corollary holds for `c ≤ 2^10`.
* An attempt of the Rust has no public check and no pin solve, so two of the model's reasons to
  fail an attempt do not exist in it yet (class (c)).

### Tests

* `a_public_abort_is_retryable_and_leaves_the_transcript_unchanged` (`transcript/mod.rs:291`).
* `a_compact_nonce_past_sixteen_bits_is_a_public_abort` (`pcs/mod.rs:668`): at 17 bits of work a
  transcript whose least nonce passes 16 bits gives `Retryable(NonceOverflow)`, and one whose
  nonce fits gives the same challenge as the wide encoding.
* `retry.rs`: `retries_until_an_attempt_succeeds`, `exhausting_the_bound_is_its_own_error` (the
  error is `Exhausted`, distinct from `Failed`, also for a bound of zero), `a_failure_is_not_retried`
  (one call).
* `proves_within_a_bound_on_the_attempts` (`key_switch/authorization/tests.rs:152`): the key switch
  prover through `prove_with_retries`: a bound of 1 gives a proof that verifies, a bound of 0
  gives `Exhausted` without proving.
* The zero-coin tests of §1 check the error value through `beep::prove` and through
  `HinokiKey::prove_circuit_with_binary`.

No test forces a zero sacrifice challenge end to end. Its two sites changed from `return None` to
`return transcript.abort(..)`, which returns `None`. The verifier's behaviour there is unchanged.

## 3. The choices of `placement-s-impact.md` §6 taken here

* **Question 2, the scope of H0: option (a).** The BEEP fold challenges and the three kinds of
  blocks of batching scalars. Not the joining scalar `β` (`pcs/mod.rs`), the GKR finish weights,
  the trace weights `δ, η` or the `η` of the binary sumcheck. Theorem S does not use those.
* **Question 5, the error type.** `ProveError::{Retryable(PublicAbort), Failed(String)}`. H0, a
  zero `τ` and a nonce overflow are `Retryable`. The failed public check will be
  (`PublicAbort::PublicCheck` is reserved). A failure of the randomness is `Failed`: it is not a
  public abort. `prove_with_retries` is in `orchard`, and `hinoki`'s `prove` is one attempt.

Questions 1, 3, 4, 6, 7, 8 and 9 (versioning, the selector, profiles outside S, grouping, where
the check runs, which tree, which `data_words`) are about the placement S. None was acted on.

## 4. Completeness of one attempt, for these aborts

Per attempt, at the model's profile: H0 at most `94 / 2^128`; the `GF(2^128)` sacrifices
`18 / 2^128`; the Pallas sacrifice at most `1 / 2^254`; a compact nonce overflow at most
`e^-128 ≈ 2^-184.7` per search (`placement-s-impact.md` §3). At HEAD the H0 term is `96`, `98` or
`113` over `2^128` (§1). With no public check in the Rust an attempt fails with probability below
`2^-120`, so a bound of 2 or 3 attempts already makes exhaustion negligible. That changes when the
check lands: the model's per-attempt bound is `7 / 10^4` unconditionally (the working plan, item 5).

## 5. The differences between the model and the Rust

The rows are those of the docstring of `Recovery.recovery_final_rom_successOnly_finite_security`
(`RecoveryFinal.lean:273-410`) and of the working plan, "What it still does not say", plus what this branch
adds. Classes: **(a)** the Rust changed to match the model in this branch; **(b)** stays an
idealization of the model; **(c)** needs the owner's decision.

### (a) Changed in this branch

| # | Difference before | Now |
|---|---|---|
| A1 | The Rust rejected only a zero first fold challenge (`GoodS.lean:37`, `RecoveryRom.lean:40`). | Every fold challenge and batching scalar of the opening is rejected at zero, in the prover and the verifier (§1). It covers the model's `zeroBad` and more (C8). |
| A2 | The Rust made one attempt and returned a string. The model retries up to `c` times. | One attempt, with a retryable error for public aborts. `orchard` has the loop with a cap (§2). No production caller fixes `c` (C10). |
| A3 | A stop of the step list on a zero sacrifice challenge, and a compact nonce above `2^16`, were errors of the Rust and public stops with a retry in the model. | Both are `Retryable`. |

### (b) Stays an idealization of the model

| # | Difference | Why harmless, or what it costs |
|---|---|---|
| B1 | The schedule of the searches is a table read off the Rust (`recoveryWorkChains`). No theorem compares it with the Rust. | A reading. Its numbers are stale at HEAD: see C3. |
| B2 | One 32-byte sample has no step: the context of the ring-switch chain (`prover.rs:123-124`) is read from the block of the squeeze before it. | One oracle block per attempt outside `T`. Not a different distribution of the context. |
| B3 | A message is absorbed after the nonce of the search before it. The Rust absorbs it before that search. | The order of two absorbs of public data. The hash input differs, uniformity does not. |
| B4 | A rejection loop (an `Fq2` sample, a prime) is a round of a fixed number of squeezes. | Costs the probability that the fixed number does not suffice. |
| B5 | The decoder (`recoveryRustDecoder`) is a definition of the model. | A reading. That it computes the challenges of the Rust is not a statement. |
| B6 | `Profile.recovery [2,3,4,5,3]`: the split of the 17 terminal factors is a guess, and `columnBits = 58` is inferred from a fixture. | A reading of the Pallas side of the old key. To be read again at whichever key is chosen (C3). |
| B7 | Caps. The 18 searches of the opening stop after `2^bits·128` nonces, the 40 of the circuit transcript after `2^10·128`, and each positions loop after 64 squeezes. The Rust has no cap on these. | An attempt of the model fails at a cap with probability at most `58 / 2^128`, where the Rust continues. The Rust could match with a prover-side cap that returns a `PublicAbort`, with no change of the format or the verifier. Not done: outside the scope given. |
| B8 | The binding points are two header samples of the first chain. In the Rust they are the samples of a separate transcript (`"Halo2 BEEP witness binding v1"`), which the Rust runs a second time inside the opening. | The points are uniform in both. The hash input is not the same. |
| B9 | An attempt draws both seeds of the salts at its start. The Rust draws the second at the second commitment. | Both are fresh from `SysRng`, independent of the transcript. The time of the draw does not change the law. |
| B10 | The stop of an attempt is a flag of the prover's message, not shown to be a function of the transcript. | In the Rust every abort is now returned by code that reads only the transcript (`Blake2sTranscript::abort`). The Lean statement is unchanged. |
| B11 | An answer of the transcript oracle is a block of 64 bytes, and the seed of a search is the first 32 bytes of the block of its first round. | The Rust squeezes 32-byte blocks of BLAKE2Xs (`rust-drift.md` H2: the hash is BLAKE2s, not BLAKE3). The Lean names and block size need an update. The structure and the domain strings are unchanged. |
| B12 | Chain headers, the framing and the encodings are parameters. The witness-binding chain is in the layout once. The assignment of rounds to chains is a parameter. | Readings (the working plan, item 4). |
| B13 | The view is success-only: the number of attempts and the failed attempts are not an output. | With a real loop the number of attempts shows in the running time. Each failed attempt is a public event of probability below `2^-120` today. `Retry.withCount` exists, but the final corollary is not stated for it. |
| B14 | Not adaptive, one proof, classical oracles. | Scope of the theorem. |
| B15 | `hread`, `hcirc`, `hrel`, `hshape` and the limbs are hypotheses about the compiled circuit. | By decision of 2026-12-25 (the working plan, item 2): the goal is zero knowledge of the proof system, not of the Recovery circuit. |

### (c) Needs the owner's decision

C1 to C7 are blocked on one decision: the geometry. At HEAD every Recovery relation commits more
than `2^15 − 2048 = 30,720` words (`rust-drift.md` §0, §7). The options are: **(1)** shrink a
relation below 30,720 words so that its key is at `2^15`; **(2)** redesign S, and the Lean
geometry, for `2^16` (and `2^17` for N=5); **(3)** implement S at `2^15` only and leave every
Recovery key on the seeded placement, so that the theorem is about no production key.

| # | Difference | What is blocked, and the options |
|---|---|---|
| C1 | The model's pads are placed by `recoveryS` and are exactly uniform. The Rust masks the witness with pads that a seed selects (`compact_mask.rs`). | The placement S is not implemented. Options (1) to (3). |
| C2 | The model's attempt ends with the public check (`goodCheckPruned` at the coins of the frame). The Rust has no check. | The check, its recorder (coins, positions, the level-1 weight slices) and `PublicAbort::PublicCheck` (reserved, unused). Also not measured: the runtime of the check and its rejection rate, and the Gate 1 rank test. Options (1) to (3). |
| C3 | The numbers of the model: `Geometry.recovery`, heights 17 and 16, queries 37 and 28, DEEP `[6,6,5,5]`/`[5,5,5]`, 1,136 disclosed values, `recoveryBits`, 414 searches, `hwords : words ≤ 29853`. | HEAD has 16 or 17, 38 and 28, `[6,6,6,5]`/`[5,5,5]`, 1,410 or 1,926 disclosed values, other search widths, 415 searches at N=2, and 32,460 to 73,449 words. No production key satisfies `hwords`. Options (1) to (3). |
| C4 | The pin solve. The model solves two cube pads so that the pins hold, and fails if `z₁ = z₂` (`RecoveryPins.lean`). The Rust draws the pads and computes the pins. The pivots `recoveryPiv` are a definition of the model. | Part of the placement. Whether the Rust solves, or the model changes to "draw and compute", is open. Options (1) to (3) first. |
| C5 | Versioning: an S proof and a seeded proof must not verify against each other's key. | The frame flag (bit 5 of byte 0), the key digest, `DEVICE_KEY_VERSION`. Not implemented. |
| C6 | `Policy::new` accepts every compact profile. With S it must reject the profiles S does not cover. | Under option (3) it would reject every Recovery key. Not implemented. |
| C7 | Fixtures and the profile switch in `orchard`. | No fixture was regenerated. The stored proofs and key digests are those of `main`. |
| C8 | The scope of the zero-coin reject: the Rust tests 94 coins at the model's profile, the model's `zeroBad` 9 (§1). | **(i)** Widen `zeroBad` in the Lean to every fold challenge and scalar: a public predicate, and one more term of at most `85 / 2^128` per attempt in the completeness bounds. `GoodProbRom.lean` (`zeroBad` adds no failure to `goodCheckPruned`) no longer holds as stated. **(ii)** Narrow the Rust to the 9 coins of `H0'`. **(iii)** Leave it: the two provers then differ by a public event of probability at most `85 / 2^128` per attempt. |
| C9 | The verifier now rejects a zero coin, with no change of the frame or of a domain string (§1). | Ship it with the next format change (the S flag), or alone. Honest proofs are affected with probability at most `113 / 2^128`. |
| C10 | The cap `c` of the attempts. | No production code calls a Recovery prover, so no constant was chosen. The numeric corollary needs `c ≤ 2^10`. Without the check 2 or 3 suffice (§4). With it, see the working plan, item 5. |
| C11 | The device prover (`DeviceKey::prove_with_device`) returns `ProveError` too, and has no caller in this workspace. | Firmware that calls it must retry on `Retryable` itself. `prove_with_retries` is in `orchard` and is `pub(crate)`. Move it, or export it, if the firmware should share it. |

## 6. Build and test results

### How the commands were run

`cargo … --offline --locked` does not work in the repository: the pinned dev-dependency
`zpq-blake2-160 = "=0.5.0-alpha.1"` is not in the offline cache. Every command below ran in a
mirror workspace in a scratch directory (not in this PR): copies of the root
`Cargo.toml`, `Cargo.lock` and `rust-toolchain.toml`, symbolic links to `crates/` and the other
directories of the repository, and `[patch.crates-io] zpq-blake2-160 = { path = ".../bonsai" }`
(the local checkout; not verified equal to the published crate). The mirror's lock also pins
`jobserver 0.1.35` and `zstd 0.13.3`, the cached versions, for the `device-key` feature. So the
runs are `--offline` and not `--locked` against the repository's lock. The repository's
`Cargo.toml` and `Cargo.lock` are untouched, and no dependency was added.
`CARGO_TARGET_DIR=zakura-core/common/target/zk-mirror` (ignored by git). The
toolchains are the local `stable`, `nightly` and `1.97.1` (CI names `1.97.0`).

### Formatting and lints

| Command (CI's, with `--offline` for `--locked`) | Result |
|---|---|
| `cargo +nightly fmt --all -- --check` | passes |
| `cargo +stable clippy --features "$(supported_features.py zakura-hinoki)" --all-targets --no-deps -p zakura-hinoki -- -D warnings` | passes |
| `cargo +stable clippy --features <F> --all-targets --no-deps -p zakura-orchard -- -D warnings` | passes, with `<F>` = CI's supported set less `dev-graph`, `plotters`, `image`, `aarch64-asm`: `dlib` is not in the offline cache. CI's own set was not run. |
| `cargo +stable clippy … -p zakura-halo2-gadgets` | CI runs it without `-D warnings` (`check_rust_group.sh zakura-halo2-gadgets false false`). With `-D warnings` it reports 21 + 28 errors, all on lines this branch did not touch. |

### Builds, every combination of features that CI builds for `zakura-hinoki`

All finish:

* `cargo +stable check --features "$(supported_features.py zakura-hinoki)" --all-targets -p zakura-hinoki`
  (`default,device-key,device-prover,multicore,std,unstable-temporary-products`)
* `cargo +1.97.1 check -p zakura-hinoki`
* `cargo +stable check --release --all-targets -p zakura-hinoki --no-default-features --features std,halo2_proofs/multicore`
* `cargo +stable check -p zakura-hinoki --no-default-features --features std` (the features of the
  `wasm32-wasip1` job; the target itself is not installed, so that job was not run)
* `cargo +stable check --all-targets -p zakura-hinoki -p zakura-halo2-proofs --no-default-features --features batch,multicore,unstable-hinoki,device-key`
* the same with `--features batch,unstable-hinoki,device-key,device-prover`
* `cargo +1.97.1 build -p zakura-hinoki -p zakura-halo2-gadgets --target thumbv7em-none-eabihf --no-default-features --features zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki`
  (no `std`: the device prover)

`--no-default-features` with no feature is a `compile_error!` on purpose (`lib.rs:24`), as on
`main`. Also finished: `cargo +stable check --features <F> --all-targets -p zakura-orchard`,
`cargo +1.97.1 check -p zakura-orchard`,
`cargo +1.97.1 check -p zakura-orchard --no-default-features --features backend-halo2,hardware-wallet`,
`cargo +stable check -p zakura-orchard --features recovery-circuit --benches`, and
`cargo +stable check --all-targets -p zakura-halo2-gadgets` with the features that build offline
(`default,std,proptest,test-dependencies,test-rigidity,unstable-hinoki,unstable-hinoki-temporary-products`).

### Tests

| Command | Result |
|---|---|
| `cargo +stable test -p zakura-hinoki` (debug, as `check_rust_group.sh` runs it) | 195 passed, 0 failed, 329 s |
| `cargo +stable test --release -p zakura-hinoki -p zakura-halo2-proofs --no-default-features --features batch,multicore,unstable-hinoki,device-key` | hinoki 206 passed; halo2_proofs 317 passed; the other targets pass; 0 failed |
| the same with `--features batch,unstable-hinoki,device-key,device-prover` | hinoki 209 passed; halo2_proofs 270 passed; 0 failed |
| `cargo +1.97.1 test --release -p zakura-hinoki --features device-key` | 206 passed, 0 failed |
| `cargo +stable test --release -p zakura-halo2-gadgets --features unstable-hinoki,hinoki/multicore --lib -- utilities::hinoki ecc::chip::simplified_swu` | 53 passed, 0 failed |
| the same with `--features unstable-hinoki-temporary-products` | 56 passed, 0 failed |
| `cargo +stable test --release -p zakura-halo2-gadgets --features unstable-hinoki,hinoki/multicore,test-rigidity --lib -- ecc::chip::simplified_swu utilities::hinoki::edwards utilities::hinoki::foreign_field` | 23 passed, 0 failed |
| `cargo +stable test --release -p zakura-orchard --features recovery-circuit,test-rigidity --lib recovery::` | 94 passed, 0 failed, 385 s |

Before the change, at `8fd5d966`: hinoki 188 passed (release, default features) and the orchard
recovery tests 90 passed. The new tests are 6 in hinoki, 3 in `retry.rs` and 1 for the key switch. The debug run has one
test more than the release run (`debug_checks_copy_constrained_advice`, under `debug_assertions`).

**Known answers.** In every hinoki run above these pass on the stored files, which were not
regenerated: `known_answers::{binary_circuit_answers_are_pinned, indexed_lookup_answers_are_pinned,
product_gate_digests_are_pinned}`, `binary_circuit::{layered_products_verify_the_pinned_proof,
separated_words_verify_the_pinned_proof}`, `transcript::tests::batched_fields_match_pinned_challenges`.
In orchard: `recovery_circuit_and_verifying_key_are_pinned`, `stored_join_split_proof_verifies`,
`key_matches_the_pinned_digest`. After the runs `git status` lists only the source files of §1
and §2.

The new tests add about two minutes of CPU to the debug run of hinoki. Its wall time did not
grow on this machine (the suite without them took 343 s).

`git diff --stat`: 22 files changed, 603 insertions, 79 deletions, plus two new files
(`crates/hinoki/src/error.rs`, 101 lines; `crates/orchard/src/circuit/halo2/recovery/retry.rs`,
143 lines).

## 7. Changelog text

The repository wants one fragment `docs/changelog/unreleased/<PR-number>.md`, each bullet ending
with the link of the pull request. There is no pull request, so no fragment was written. The text:

```markdown
## zakura-hinoki

### Added

- `ProveError` and `PublicAbort`. A prover makes one attempt. `ProveError::Retryable`
  names a public abort of that attempt, after which the caller may prove again;
  `ProveError::Failed` is every other error, with the text it had before.

### Changed

- `HinokiKey::prove_circuit_with_binary`, `DeviceKey::prove_circuit_with_binary` and
  `DeviceKey::prove_with_device` return `Result<HinokiProof, ProveError>` in place of
  `Result<HinokiProof, String>`. `String::from` converts the error back.
- The BEEP opening rejects a transcript in which a fold challenge or a batching scalar
  is zero. Before, only the first fold challenge was tested. Provers report it as
  `PublicAbort::ZeroCoin`. Verifiers reject such a proof. No stored proof changes.

## zakura-orchard

### Added

- `ProveRetryError`, and `prove_with_retries` on `KeySwitchAuthKey` and on the three
  recovery benchmark fixtures: up to a given number of proving attempts, where an
  attempt that ends in a public abort is followed by another. `PublicAbort` is
  re-exported from `orchard::circuit`.
```

## 8. Not done

* The placement S, the frame flag, the `Policy::new` validation, the public check with its
  recorder, the pin solve, the profile switch and the fixtures (§5, C1 to C7).
* No prover-side cap on the 58 uncapped searches and the positions loops (B7).
* No end-to-end test of a zero sacrifice challenge (§2, Tests).
* No constant for the number of attempts (C10).
* The `semver` workflow was not run: it needs `cargo-semver-checks` and crates.io. The changed
  error type of three public functions of `zakura-hinoki` is a breaking change of its API.
* The Lean was not touched. For the Lean side: C8, B11 and C3.

## Addendum, 2026-12-25 (orchestrator)

Item C8 is resolved on the Lean side: `CompactS.zeroBad` now rejects every fold challenge and
batching scalar (`LayoutS.H0`, `recovery_h0Count : h0Count Geometry.recovery = 94`), as this
branch does. The sentences above that say the model tests 9 coins describe the state before
that change.

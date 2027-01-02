# Fourth independent review of `PQZcash/Hinoki/ZK`

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Reviewed: branch `fv-zk`, working tree of 2026-12-25 (279 modules; Rust at `aebabca8`, read-only).
The reviewer wrote none of the Lean and changed no file but this one. Scratch files:
not in this PR. Marks: **[ran]** = Lean run on a scratch
file; **[read]** = concluded by reading the Lean or the Rust; **[computed]** = arithmetic outside Lean.

## Summary

**Verdict: no blocker.** The three headlines say what their docstrings say, are not vacuous at the
real geometry (an artificial model exists, scratch only), and rest on `propext`,
`Classical.choice`, `Quot.sound` alone (all 17324 constants of the ZK tree checked). Review 3's M1
is closed. Two major reservations remain, both carried over from review 3 and both disclosed.

- **MAJOR M-A** `hgates` and `hrel` (facts about the compiled relation) are still hypotheses of
  all three headlines; the reduction `gateRel_iff` is not composed into them.
- **MAJOR M-B** Completeness at Recovery is conditional on the unproved `CoinFreeIndep`. The new
  unconditional `P[coinFreeBad] ≤ 1036/65509` has the right event and law but is not composed.
- MINOR m-1 No instance of any `recovery_at_*`/`recovery_sites_*` theorem is in the tree.
- MINOR m-2 No instance with searches shows the real game publishes (four search-free ones do).
- MINOR m-3 The numeric headline admits `cap = 0`; no corollary fixes one `cap` for both numbers.
- MINOR m-4 `bb`, the bits of the 18 opening searches, is a free parameter, not the policy's.
- MINOR m-5 Review 3's m1–m4 open, disclosed: attempt count, stop flag, exact pads, cap distances.
- MINOR m-6 Stale prose in five places; `1/2^142` quoted twice without its three conditions.
- MINOR m-7 The headline's profile has a guessed gate-group split and an inferred `columnBits`,
  named neither in the headline docstring nor in item 4 of the working plan.
- NOTES n-1 … n-10. Most relevant: n-2 (the `2^16` compact cap exists in the Rust only with
  `compact_work` on), n-5 ("about `2^-161`" is unproved prose), n-10 (binding points come from
  a separate transcript in the Rust).

`cap` (question 4): the two corollaries are compatible. `cap` multiplies `2^bits`; any `cap` in
about [26, 128] gives ε ≤ `2^-142.8` and `58/2^cap ≤ 2^-20`; at `cap = 128` both hold as proved.

## 1. The headline in plain mathematics [read; satisfiability ran]

`recovery_sites_pallas_rom_full_work_plain_rust_run_numeric_successOnly_finite_security`
(`RecoveryAtWorkBound.lean:552`). Fix a statement `x`, a witness `w` with `Satisfies x w`, and an
observer `(pre, post)`: two programs with access to the BLAKE3-domain random oracles, `pre` run
before the proof and `post` run after it on `Option proof` and `pre`'s output, each asking each
oracle at most `2^64` times. Then for every event `E` of the observer's output,
`|Pr_real[E] − Pr_sim[E]| ≤ 1/2^142` (`EventClose`, two-sided, every event, `Game.lean:129`).

- **Real game** (`fsOpenSeededGame`, `SaltSeedOpen.lean`): draw `2^10` independent prover states,
  each the prover's own randomness (the model's prover tape and uniform pads; shadow components
  are `default`), run `pre`, then up to `2^10` attempts on one shared oracle cache. An attempt
  derives both salt seeds, runs `workProver₃` over the five-chain layout `recoveryWorkChains` with
  its 414 searches, and succeeds when `workGood` holds (three stages end in order, the first
  opening is nonempty). The first success is published; `post` sees `some proof` or `none`.
- **Simulated game** (`fsOpenRunGame`): draw `2^10` simulator randomness values, run `pre`, then
  the same retry loop over `workSimView₃`, which programs the oracles from `simAttempt` and three
  uniform search tapes. It takes `x`, the public key data and the schedule. It takes no `w`, no
  prover model, no source, no committed data (checked to the definitions, n-6).
- **What is not in the view:** the number of attempts, timing, anything of a discarded attempt
  except its oracle queries (these are in the shared cache and are counted, n-7).
- **Real prover from its own randomness:** yes. `SameRuns` is discharged in the proof term of the
  headline, not assumed (appendix A, W2).
- **Hypotheses:** table T1. None is false or trivial at these parameters except that `hcap`
  admits `cap = 0` (m-3). They are jointly satisfiable at `Geometry.recovery`, heights 17/16, the
  Recovery key addresses and the 414-site schedule: scratch `Model1.lean` applies the theorem with
  every hypothesis proved, for a circuit with no gate and no limb (appendix A, W4). That model is
  not in the tree (m-1) and says nothing about a circuit that constrains anything (M-A).

## 2. Findings

No BLOCKER.

### M-A (MAJOR; review 3 M2, partly closed). `hgates` and `hrel` are hypotheses of every headline [read]
Evidence: `RecoveryAtWorkBound.lean:565-566`, `RecoveryAtWork.lean:269-270`, the same pair in
`recovery_sites_…` (`RecoveryAtWorkComplete.lean`). `Bridge.Packed.gateRel_iff` and
`recovery_key_gateRel_of_data` (`GateData.lean:218`) reduce `hgates` to `hread` (the circuit reads
only bits below the first pad) and `hcirc` (it holds on the data bits), but that reduction is
composed only into the older endpoint with shadow blocks
(`recovery_key_pallas_rom_full_rust_data_run_…`). `hrel : Pallas.Relation` is reduced nowhere.
No compiled Recovery relation is in the tree, so neither is shown for any circuit of Hinoki
(`PallasRecovery.lean:44-58` says so).
Meaning: the headline is zero knowledge for whatever relation makes these two statements true.
`hread` is plausible by reading `proof/reductions/binary_sumcheck.rs:84-122, 150-200` (the forms
read `placement.address(..)` and `slot.bit + i`; masks are separate claims); it is not checkable
here.
Smallest fix: restate the headline with `hread`/`hcirc` in place of `hgates` (one application, as
`Model1.lean` does), and put "two facts about the compiled relation are hypotheses" in the first
paragraph of the headline docstring. Item 2 of the working plan is already accurate.

### M-B (MAJOR; review 3 M3, partly closed). Completeness is conditional on `CoinFreeIndep` [read; axioms ran]
Evidence: `recovery_attempt_fail_prob_le` (`RecoveryComplete.lean:233`) and
`recovery_sites_pallas_rom_exhaustion_prob_le` (`RecoveryAtWorkComplete.lean:481`) take `hindep`.
Now proved: `withPoints_hz` (no hypothesis), the pin solve (`≤ 1/2^128`), the 19 stops
(`≤ 19/2^128 + 1/2^258`). New and unconditional: `CoinFreeBound.recovery_coinFreeBad_prob_le`,
`P[coinFreeBad] ≤ 1036/65509 ≈ 1.58·10^-2` under `patternLaw (2^17) (2^16)`. Event and law are
exactly the `Struct` term of `recovery_goodCheck_fail_pins_struct_prob_le`
(`GoodProbLevelRecovery.lean:88-98`) at `Struct := coinFreeBad …` (appendix B, R1).
Meaning: with `hindep` an attempt fails with probability `≤ 17/10^7`; without it the tree has no
theorem that the headline's real game publishes at Recovery. The unconditional route would give
about `1.6·10^-2` per attempt, which is enough for exhaustion at `2^10` attempts.
Smallest fix: one theorem applying `recovery_goodCheck_fail_pins_struct_prob_le` at
`Struct := coinFreeBad` with the new bound, and the exhaustion corollary from it. Every prose
mention of `17/10^7` or `1.69·10^-6` must keep "under `CoinFreeIndep`" (it does today:
item 5 of the working plan, and `complete-recovery.draft`, a working draft not in this PR).

### m-1 (MINOR). No instance of a `recovery_at_*` or `recovery_sites_*` theorem is in the tree [ran]
The hypotheses are satisfiable (W4), with an empty circuit only. Item 6 of the working plan now says so.
Fix: pin the model of `Model1.lean` as a theorem and name it as artificial.

### m-2 (MINOR). No instance with searches shows that the real game publishes [read]
`RealPass*.lean` bound `fsOpenRealGame`/`fsOpenSeededGame` of `fullProver₃`, with shadow blocks and
no search (`nv`, `nv_full`, `pm`, `gm`): the bounds concern the games of those instances' theorems,
at `(1/2)^5` and `(1/2)^18`, one attempt, silent observer. `RecoveryRomWorkPlainMini.lean:36-38`
says the search instances are not covered. Item 7 of the working plan now says so.
Fix: a `RealPass` bound for `workProver₃` at `nvG 11`, or keep the sentence.

### m-3 (MINOR). `cap = 0` is admitted, and no corollary fixes one `cap` [read, computed]
`hcap : cap ≤ 2^7` is the only condition. At `cap = 0` every opening and circuit search is dead at
once, both games publish nothing, and the theorem holds trivially. The ε corollary wants `cap`
small; the completeness term `58/2^cap` wants it large. Table T2 gives the exact trade-off.
Fix: one corollary at `cap = 128` with both conclusions, and `0 < cap` or a note in the docstring.

### m-4 (MINOR). `bb` is free [read, computed]
The headline holds for every `bb ≤ 24`. The Rust's policy values are 17/13 and 16/9 for fold and
batch work and 18 for the query (`pcs/beep/mod.rs:306-319`); only `query_work ≤ 24` is enforced in
code (`Policy::new`), the others by evaluation. All satisfy `bb ≤ 24`.
Fix: a definition `recoveryBits` with the policy's values and the corollary at it (ε then
`≤ 2^-150.5` at `cap = 128`).

### m-5 (MINOR; review 3 m1–m4, open and disclosed) [read]
The attempt count is not an output; the stop is the prover's flag (`weaveRules` wraps
`sqRules₃ … x w`); pads are exactly uniform; the distances between capped and uncapped searches
and loops are proved (`SearchTapeOverflow.lean`, `LoopCap.lean`) but are not terms of ε.
Item 4 of the working plan lists all four.

### m-6 (MINOR). Stale or unconditioned prose [read]
- `ShadowFree.lean:17-18`: "does not prove `SameRuns` for the prover of the Recovery proof".
- `Blake3OpenWork.lean:64-66`: "No layout with search rounds is proved to have the shape `OpenShape`".
- `SqueezeRounds.lean:44-48` and `PositionsLoopSqueeze.lean` header: "This file does not prove that
  for any game" is true of the file, with no pointer to `ShadowFreeRust.lean`.
- `notes/assembly.md:1180-1256`: "Proof of work: None", "D1 for the five chains: Open", M1–M3 "open".
- `TrustBoundary.lean:4236`: "the list of the Rust's 414 sites is not a Lean term" (true of that block only).
- The working plan, lines 853-854, item 8, and `TrustBoundary.lean:4765`: `1/2^142` without `bb ≤ 24`, `cap ≤ 2^7`,
  `nh ≤ 2^16` (the progress log, line 2367, has the first two).
- `recovery_sites_…` docstring: "passes with probability near 1 under `CoinFreeIndep`" omits "and `cap` large".
Fix: edit the eight sentences.

### m-7 (MINOR). The profile of the headline rests on a guess and an inference [read]
`Profile.recovery [2, 3, 4, 5, 3] slackBits`: the split of the 17 gate factors into five groups is
"a guess of the true split" (`Prefix.lean:375`, `PallasRecovery.lean:22`) and `columnBits = 58` is
inferred from a fixture (`Prefix.lean:189-192`). The argument that every split has the same
counts "is not formalized" (`Prefix.lean:376-378`). The order of the steps depends on the split;
whether the positions of the 40 circuit searches do was not checked. `notes/assembly.md:94` lists
it; the docstring of
the headline (`RecoveryAtWork.lean`, "What still differs") and item 4 of the working plan do not.
Fix: one line in each.

### Notes
- n-1 [read]. `RecoverySites.lean:85` says `checks.len()` "was not evaluated". The Rust enforces
  `checks.len() == PRODUCT_CHECKS * layers` (`transcript_masks.rs:203-206`), so
  `challenge (4*(rowsLog+1))` and `challenge 4` agree with it (8 bits and 4 bits).
- n-2 [read]. The `2^16` cap on the 356 compact sites exists in the Rust only when `compact_work`
  is on (`circuit/relation/mod.rs:663-665`). "On for Recovery" comes from `notes/schedule.md`
  and is not listed as a reading in `RecoverySites.lean`.
- n-3 [read]. The shape numbers of the Recovery key (rows 16, columns 6, gate arity 21, 15 Pallas
  rounds, 22 rounds) are not constants of the crate; they come from the fixture.
- n-4 [read]. Unverifiable against the Rust: the one 32-byte context sample after `trace` has no
  step (disclosed); the chain headers `stmt`, `hdr`, `hdrO₁`, `hdrO₂`, `frame` are parameters, so
  what is hashed at a chain start is not compared.
- n-5 [computed]. "about `2^-161`" for a bound counting 414 seeds (the working plan, item 8) is prose,
  not Lean; my estimate is `2^-160.2`. The proved lower bound `1/2^158` is loose: the expression
  is at least `2^-153.5` already at `cap = 0`.
- n-6 [read]. The simulator is witness-free down to definitions: `workSimView₃` takes no `w`,
  `M₀`, `Src`, `Cm`; `𝒫` is built by `Forest.compiled` from `Bridge.rows₀`, whose leaves and root
  take no `w` (`BridgeRunLayout.lean:925-957`); no `Inhabited Wit`, `Nonempty Wit` or `Classical`
  object on that path (text search).
- n-7 [read]. Discarded attempts are covered: the real game is `twoPhase pre (retryLoop …) post`
  on one cache (`SaltSeed.lean:105-110`), and `blake3OpenWorkBound` charges `qB = q₁ + (c−1)·foot`
  and `qK = q₁ + foot + q₃` (`Blake3OpenWork.lean:87-104`). A search dead at its cap fails the
  attempt in both games by the same public rule (`stopWith`, `SearchTape.lean:465`); the
  simulator gets `searchBlocks`, a constant of the schedule, and no data of a real run.
- n-8 [read]. The work hash input equals the Rust's: derive-key context, `digest ‖ bits_le4 ‖
  nonce_le8`, 8-byte test (`transcript/mod.rs:82-91` against `Transcript.workQuery`).
- n-9 [read]. Review 3's n2 is open: the vacuous instance is still pinned
  (`TrustBoundary.lean:3974-3975`, comment at `:3832`).
- n-10 [read]. Question 5. Completeness and the headline use one reading `R₀.withPoints`, one
  `recoveryPiv`, one `recoveryRustDecoder`, one check and one `recoveryWorkChains` (same section
  notations in `RecoveryAtWorkComplete.lean`). `hz` holds because the two binding points are two
  16-byte samples of header blocks of the model's single transcript. The Rust draws them from a
  separate transcript over root, frame and word count. Both are exactly uniform given the header,
  so the probabilities do not change; the byte layout and domain of the hash input do, and that
  is a transcript difference (`HeaderSampled.lean:41-47`) missing from item 4 of the working plan.

## 3. Proofs read and found sound (question 2)

Every constant of these files has axioms within `[propext, Classical.choice, Quot.sound]` [ran].
Key steps read as stated; nothing circular, no `EventClose` used one-sidedly, no hypothesis
proved from an inconsistent context was found.

| File | What was read | Result |
|---|---|---|
| `ShadowFree`, `ShadowFreeWork`, `ShadowParts` | `SameRuns`, `SameParts`, `fsOpenSeededGame_shadow_free` (an equality of games), `workProver₃_sameRuns_rust` | sound; means what the docstrings say |
| `ShadowFreeRust` | `RustEq`, `rustEq_of_agree`, statement and first half of `sq_loopParts_rust` | sound; `hk`, `hq` are discharged at the headline's numbers. Lines 760-860 skimmed |
| `SearchTape`, `OpenWorkRounds` | `mergeTapes_tapeLaw`, `cutTape_merge_eq_weave`, `forget_weave_core`, `hint_weave` | sound (appendix B, R2) |
| `SearchTapeOverflow`, `SearchTapeComplete` | headers, `workReject_pow_mul_le`, lines 205-300 | sound; `2/2^184` is the 9-bit compact site (`e^-128`), `58/2^m` the 58 uncapped sites |
| `OpenWork`, `WorkChainsShape` | `OpenShape`, `WorkChainLayout.Valid`, `openShape`, `openShape_weave` | sound; lines 230-480 of `WorkChainsShape` not read |
| `PositionsLoopLaw` | whole file | sound: `P(A)·C(n,q) = 1 − P(none)` by permutation invariance |
| `PositionsLoopSqueeze`, `SqueezeRounds` | headers, `fill`, `splitView`, `stageView_splitView_unflag`, statement of the error bound | statements sound; proof bodies not read |
| `RecoveryRomFullLoop` | header, lines 330-450 | pure composition by `EventClose.trans`; bounds add |
| `BridgeRows` | whole file | three restatements through `Bridge.incoming` |
| `Fp64Rows`, `FingerprintRows` | headers, `Bridge.Incoming`, `Bridge.incoming` | statements sound; invariant proofs not read |
| `PallasBridge`, `PallasFinal` | `pallas_before`, `incoming`, `incoming_batched` | sound; see below |
| `ClaimTables` root-record patch | `tstep` at `:320-327`, `Forest.sourceLeaves` (`RootRows.lean:246-258`) | sound; see below |
| `Fp64Sum`, `PallasRows`, `PallasSum`, `PallasShape`, `PallasLayout`, `PallasRom*`, `PallasCompute`, `RecoveryBridge` | axioms only, plus the definitions cited in T1 | not read |

Two remarks. `Pallas.pallas_before` proves the congruence trivially when the replay has no final
claim (the empty congruence); `Pallas.incoming_batched` shows that under `p.Batched` it is never
the empty one, and `Batched` holds at the headline's profile (12 products). The root-record patch
makes the leaves at row 17 read the record of that row; `Source.Relation` changed meaning through
it, and the headline no longer has a root identity among its hypotheses, so the change cannot
weaken the headline.

Definitions that carry the meaning, read: `weaveRules`, `workGood`, `stageOk`, `SameRuns`,
`SameParts`, `OpenShape`, `WorkChainLayout.Valid`, `fsOpenSeededGame`, `fsOpenRunGame`,
`workSimView₃`. Each means what its docstring says.

## 4. Tables

### T1. Hypotheses of the numeric headline

| Hypothesis | Class | Remark |
|---|---|---|
| `hwords`, `hpk`, `hpacking`, `hm`, `hnh` | public numeric fact | true at the fixture's numbers [ran] |
| `hbb`, `hcap` | public numeric fact about a free parameter | m-3, m-4 |
| `D` (dual basis), `hend`, `Ft` | packing of the key | `Ft` is `recovery_fits_fixture`; `D` exists [ran] |
| `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`, `hshape` | fact about the compiled circuit | public, unverified: no compiled relation in the tree |
| `hgates`, `hrel` | fact about the compiled circuit and the witness | M-A |
| `hall₀`, `R₀`, `fq2` | reading of the Rust (header) | `pointsReading_hall` is a model |
| `stmt`, `hdr`, `hdrO₁`, `hdrO₂`, `frame` with length bounds; `hser`, `hserO` | reading of the Rust (transcript) | parameters; lengths below `2^64` |
| `hw` | the witness | |
| `hpre`, `hpost`, `hq₁`, `hq₃` | budgets | `2^64` per oracle, before and after |

### T2. Error accounting [computed from `recovery_work_error_bound_le`; the inequality itself is proved]

`ε ≤ c·X·(2^21 + 8T)/2^256`, `X = Q₁ + Q₃ + c(T + 2^19)`,
`T = n₀ + 937 + 356·(1+2^16) + Σ_{i<18}(1 + 2^{bb i}·cap) + 40·(1 + 2^10·cap)`; `c = 2^10`,
`Q₁ = Q₃ = 2^64`, `n₀ = 2^16`. The dominant term is the seed term `8T`: it counts every block of
every search as a seed. At `bb = 24`, `cap = 128`: `T ≈ 2^35.2`, `X ≈ 2^65`, so
`ε ≈ 2^10 · 2^65 · 2^38.2 / 2^256 = 2^-142.8`. The proved lower bound of the expression is `1/2^158`.

| `cap` | ε at `bb = 24` | ε at the Rust's bits | search term `58/2^cap` |
|---|---|---|---|
| 0 | `2^-153.5` | | 58 (nothing publishes) |
| 26 | `2^-145.1` | | `2^-20.1` |
| 46 | `2^-144.3` | | `2^-40.1` |
| 64 | `2^-143.8` | | `2^-58.1` |
| 128 | `2^-142.8` | `2^-150.5` | `2^-122.1` |
| `2^16` | `2^-133.8` | `2^-141.7` | negligible |

Budget conditions against the Rust: `bb ≤ 24` holds for the policy's bits (at most 18);
`cap` has no counterpart (the Rust's opening and circuit searches are uncapped); `n₀ ≤ 2^16` is
about the header reading, a parameter.

Attempt failure, `recoveryAttemptBound` (`RecoveryComplete.lean:165`), under `CoinFreeIndep`:

| Term | Value |
|---|---|
| pin solve | `1/2^128` |
| check, structural (`28/2^16 · 14 · 37/2^17`) | `1.68849·10^-6` |
| check, other | `825/10^12` + terms below `2^-110` |
| 19 stops | `19/2^128 + 1/2^258` |
| total | `1.68931·10^-6 ≤ 17/10^7` |
| with searches | `+ 2/2^184 + 58/2^cap` |
| without `CoinFreeIndep` (not a theorem yet) | about `1036/65509 ≈ 1.58·10^-2` in place of the structural term |

`doneFailProb_eq_split` (`RecoveryRomRetry.lean:165`) is an equality: pin, check and stop are the
complete list for the attempt without searches. With searches the only added failure is a
search at its cap (`stageOk_weave_of_alive`).

### T3. Axioms and overrides [ran, text search]

| Item | Result |
|---|---|
| All 17324 constants (10304 theorems) under `PQZcash.Hinoki.ZK`, incl. `CoinFree*` | union `[propext, Classical.choice, Quot.sound]`; none other |
| 50 headline, completeness and instance theorems, one by one | the same three |
| `sorry`, `native_decide`, `axiom`, `maxHeartbeats` | none |
| `maxRecDepth` | 18 (13 at 4096, 1 at 8192, 1 at 10000, 2 at 100000), all in miniature or example files |
| `exponentiation.threshold` | 1 (`RecoveryComplete.lean:176`) |
| `decide +kernel` | 59 (8 in `RecoverySites`, 6 in `SearchTapeOverflow`, 6 in `Blake3OpenWork`, 1 in `RecoveryAtWork`) |
| `Classical` object in a headline statement | none; `open Classical` at `Blake3Trees.lean:132` (`firstRoot`), `Disclosures.lean:128`, `PlacementSColumns.lean:183`, `RoundsDecode.lean:50,63`, none on the simulator's path |

### T4. Review 3's findings

| Finding | Status | Evidence |
|---|---|---|
| M1 shadow blocks | closed | `SameRuns` discharged in the headline's chain (W2) |
| M2 `hgates`/`hrel` | partly | understood (`gateRel_iff`), proved at one miniature with gates; still hypotheses (M-A) |
| M3 an attempt passes | partly | `hz`, pivots, stops proved; `CoinFreeIndep` open (M-B) |
| m1 attempt count | open, disclosed | m-5 |
| m2 stop flag | open, disclosed | m-5 |
| m3 exact pads | open, disclosed | m-5 |
| m4 cap distances not in ε | open, disclosed | m-5 |
| m5 real game publishes | closed at four search-free miniatures only | m-2 |
| m6 endpoint at `Geometry.recovery` | closed | `RecoveryAt*.lean` |
| m7 stale prose | items 1-5, 7 fixed; item 6 (`assembly.md`) stale | m-6 |
| n1 | unchanged | |
| n2 vacuous instance pinned | open | n-9 |
| n3 `hz` false for every reading | closed | `withPoints_hz` |
| n4 | unchanged | |
| n5 searches over chains | closed | five chains, both formats, `openShape_weave` |

Question 3 (the schedule): no mismatch found at 21 call sites across the five chains and both
formats; `356 + 18 + 40 = 414` confirmed from the Rust's own `proof_len` formulas (W3).

## 5. Not reached

- Proof bodies of `SqueezeRounds`, `PositionsLoopSqueeze`, `PositionsLoop`, `Fp64Rows`, `Fp64Sum`,
  `FingerprintRows`, `PallasRows`, `PallasSum`, `PallasShape`, `PallasLayout`, `PallasRom*`,
  `RecoveryBridge`, `WorkChainsShape:230-480`, `ShadowFreeRust:760-860`: axioms and statements only.
- Proof bodies of `CoinFreeBound.coinFreeBad_prob_le`, `CoinFreeNovel`, `CoinFreeTensor`.
- `full-endpoint.draft` and `nonvacuity.draft` (working drafts) were skimmed by heading and keyword, not read line
  by line; they are logs and their "remaining" sections are superseded by later entries.
- The files named `RecoveryCompleteFree*`, `RecoveryAtWorkCompleteFree*`, `RecoveryFinal*`,
  `RecoveryAtInstance*`, `RealPassWork*` (in progress, excluded by the brief). If they land,
  M-B, m-1, m-2 and m-3 should be re-read against them.
- No comparison of the model with a run of the Rust: every "equal" above is by reading.

## Appendix A. Check log, first pass

### W1. Axioms [ran]
`#print axioms` on 50 declarations (scratch `Ax1.lean`): the three headline theorems
(`recovery_at_…`, `recovery_sites_…`, `recovery_sites_…_numeric_…`), the completeness theorems
with searches, `workProver₃_sameRuns_rust`, `sameRuns_weaveProver₃`, `WorkChainLayout.openShape`,
`openShape_weave`, `hint_weave`, `recoveryWorkChains_valid`, `withPoints_hz`,
`recovery_cubePiv_pinFail_prob_le`, `recovery_stepStop_prob_le`, `Bridge.Packed.gateRel_iff`,
the `gm_`/`nv_`/`pm_` instances and publishing bounds, `RealPass.fsOpenSeededGame_publish_prob_ge`:
all `[propext, Classical.choice, Quot.sound]` (`weaveRules`: `propext` only).

### W2. `SameRuns` is discharged in the chain of the headline [read]
`recovery_sites_…` → `recovery_at_…` (`RecoveryAtWork.lean:314`) →
`recovery_key_pallas_rom_full_work_plain_rust_run_…` (`RecoveryRomWorkPlain.lean:474-482`) =
the endpoint with uniform shadows rewritten by `workProver₃_seededGame_plain` (`:85-120`) =
`fsOpenSeededGame_shadow_free` (`ShadowFree.lean:438`, an exact equality of games) applied to
`workProver₃_sameRuns_rust` (`ShadowFreeWork.lean:364`) with `hgood := workGood_stageOk₃`.
No hypothesis named `SameRuns`/`SameParts` survives to the headline. The real game's state law
is `(prodLaw tapes.prover (uniform pads)).map fun ω => ((ω, default), default, default)`.

### W3. The 414 sites against the Rust [read], counts [ran]
Every search call site of the prove path in the Rust (grep of `grind(`, `.challenge(`,
`.scalar()`, `transcript.work`) has a row of `labelSites`/`openSites`, and no row lacks one:
`proof/prover.rs:66`; `pallas_gate_sumcheck/mod.rs:204`; `masked_pallas.rs:371`, `:406`;
`sumcheck.rs:142`; `pcs/bitz/mod.rs:587`; `pcs/gkr/mod.rs:1038`, `:1138`;
`pcs/gkr/transcript_masks.rs:174`, `:208`; `binary_sumcheck.rs:41`, `:91`, `:116`;
`pcs/ring_switch/mod.rs:423`; `trace_packing.rs:124`, `:130`; `pcs/beep/mod.rs:772`, `:832`,
`:851`, `:908`, `:953`. Bits rule `ilog2(3k-1)+1`, 8-byte/4-byte tests, least nonce, u16 cap:
equal. Opening order B0 | 9 ; (B,x,B | …)×4 ; 2 pins, B9, loop ; B10 | 45 ; (B,x,B | …)×3 ;
B17, loop: equal to `prove_or_verify`. Independent count from the Rust's own `proof_len`
formulas (`transcript_masks.rs:38-46`, `ring_switch/mod.rs:16-20`, `pcs/mod.rs:203-223`):
reduction `1 + (272 + 2·17 + 1) = 308`, binary `1 + (20 + 2 + 1) = 24`, ring switch
`22 + 2 = 24`; `308 + 48 = 356`. Opening: the Rust test at `pcs/beep/mod.rs:1140` says
"18 nonces". Circuit: `1 + 15 + 1 + 1 + 22 = 40`.

### W4. The hypotheses of the numeric headline have a model at the real geometry [ran]
Scratch `Model1.lean` (`R4.model_numeric`, axioms `[propext, Classical.choice, Quot.sound]`)
applies `recovery_sites_pallas_rom_full_work_plain_rust_run_numeric_successOnly_finite_security`
with every hypothesis discharged: `Fp := PallasBaseField` with `Canon` = `ZMod.val`
(`m = PALLAS_BASE_CARD ≤ 2^256` by `decide +kernel`), `Stmt = Wit = Unit`, `Satisfies := True`,
`R₀ := pointsReading Geometry.recovery` (`hall₀ := pointsReading_hall`, `nh = 2`),
`W = 3703040`, `words = 29853`, `packingLog = 7` (`Ft := recovery_fits_fixture`, `hend` by
`recoveryAddresses_endWord`), a dual basis from `exists_dualBasis`, `slots = 0`, no limbs, the
zero gate, the circuit with no gate (`hgates` by `recovery_key_gateRel_of_data`, `hrel` by
`simp` since every group has a factor), `cap = 128`, `bb = fun _ => 18`, empty header/statement
messages, `ser = serO = fun _ => []`. So the hypotheses are jointly satisfiable at
`Geometry.recovery`, heights 17/16, the Recovery key addresses and the 414-site schedule. This
model is not in the tree: no declaration of the repository instantiates any `recovery_at_*` or
`recovery_sites_*` theorem. The model has no gate and no limb, so it says nothing about
`hgates`/`hrel` for a circuit that constrains anything, and nothing about whether the real game
publishes.

### W5. Axioms of every constant under `PQZcash.Hinoki.ZK` [ran]
(Re-run after the three `CoinFree*` files were pinned: 17324 constants, 10304 theorems, same
union, none other. The figures below are those of the first run.)
Scratch `AxAll.lean` runs `Lean.collectAxioms` on each of the 17227 constants (10231 theorems)
whose module is under `PQZcash.Hinoki.ZK` and reachable from `import PQZcash` (242 files; the
two `CoinFree*` files are not imported). The union of the axioms is
`[propext, Classical.choice, Quot.sound]`; no constant has another axiom. So no `sorryAx`, no
`Lean.ofReduceBool`/`Lean.trustCompiler`, in any file of question 2. Text search: no `sorry`,
no `native_decide`, no `axiom` declaration, no `maxHeartbeats` override; 18 `maxRecDepth`
overrides (13 at 4096, 1 at 8192, 1 at 10000, 2 at 100000; all in instance/miniature files and
`GoodCheckExample`, `GoodProbScalar`), one `exponentiation.threshold 512`
(`RecoveryComplete.lean:176`), 59 `decide +kernel` (8 in `RecoverySites.lean`, 6 in
`SearchTapeOverflow.lean`, 6 in `Blake3OpenWork.lean`, 1 in `RecoveryAtWork.lean`).

## Appendix B. Check log, second pass

### R1. `CoinFreeBound.recovery_coinFreeBad_prob_le` (new, question 4) [read]
Statement (`CoinFreeBound.lean:159-162`): `(patternLaw (G := Geometry.recovery) (2^17) (2^16) _ _).toOuterMeasure
(coinFreeBad beta128 recoveryS (2^17) (2^16)) ≤ 1036/65509`, no hypothesis. `1036/65509 = 37·28/(2^16+1-28) ≈ 1.581e-2`.
The event and the law are the ones the completeness chain needs: `recovery_goodCheck_fail_pins_struct_prob_le`
(`GoodProbLevelRecovery.lean:88-98`) takes any `Struct ⊇ coinFreeBad beta128 recoveryS (2^17) (2^16)` and has the term
`(patternLaw (2^17) (2^16) _ _).toOuterMeasure Struct`; with `Struct := coinFreeBad …` (`hcf := subset_rfl`) the term is
the left side above (same `β`, placement, sizes, law; the `by decide` proofs are irrelevant). `CoinFreeIndep` is the
special case `Struct := structLow ∪ extraWide 5`. So an unconditional attempt bound of about `1.58e-2 + (5+2^18)/2^128 + …`
follows by the same route; it is not yet a theorem of the tree (no completeness theorem without `hindep` at the time of
this review). At `c = 2^10` this would still give exhaustion `≈ (1.6e-2)^1024`. Not checked: the proof body of
`coinFreeBad_prob_le` and `CoinFreeNovel`/`CoinFreeTensor` (statement and use only).

### R2. `SearchTape.lean`, `OpenWorkRounds.lean` (`hint_weave`) [read key steps]
- `mergeTapes_tapeLaw` (`SearchTape.lean:120-155`): two independent uniform tapes merged by ANY rule of the prefix are
  one uniform tape; induction on the total length with `PMF.bind_comm` in the second case. Sound.
- `take_haltLen_merge`/`cutTape_merge_eq_weave` (`:494-594`): what `stopWith` consumes of the merged tape is `weave` of
  what `stop₀` consumes of the coin tape, and the search tape; the invariants are the two length equations. `stopWith`
  (`:465`) stops in a search when the schedule stopped or `K` search blocks were read, so a tape never runs out silently:
  the stage is then not `stageOk` and the attempt fails in both games.
- `forget_weave_core` (`OpenWorkRounds.lean:236-290`): case split on the three `stageOk`; `e₂`, `e₃` are needed only where
  the earlier stages are `stageOk`, which is where `coinsOf (weave …) = c` holds. No circularity.
- `openView_weave_forget_eq` is an equality of laws (`openTapes_merge_map`), and `hint_weave` (`:418`) is
  `Retry.eventClose_bind_kernel` on it: the error `ε` is unchanged and the direction is irrelevant (`EventClose` is
  two-sided). The simulator's extra randomness is `Tapes₃ Block K₁ K₂ K₃`, uniform. Sound.
- `blake3_work_weave_…` (`:470ff`): `hgood` for the woven prover is derived from `workGood` (first two `stageOk`) and
  `hgood₀`; the shape is `L.openShape`, proved from `hL` (no shape hypothesis left).

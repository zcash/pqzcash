# Independent review of the HVZK development (`PQZcash/Hinoki/ZK/`)

Reviewer: one read-only agent. Scope: `PQZcash/Hinoki/ZK/*.lean` as of the start of the review
(23 files; `Sampling.lean`, `Claim.lean`/`Replay.lean` and `FiatShamir.lean`, which appeared
during the review, are excluded) and the ZK sections of `PQZcash/TrustBoundary.lean`. No Lean
file was modified.

Note on timing: when the review started, `Schedule.lean` and `Prefix.lean` were imported by no
default target and their two capstones were unpinned (`scripts/check_endpoint_census.sh` and
`scripts/check_build_coverage.sh` both failed on them). Another agent integrated them at about
22:46 (`PQZcash.lean:8`, `TrustBoundary.lean:12`, `:494-523`). A rerun of both scripts now reports
only `ZK.Sampling`, which is out of scope. `TrustBoundary.olean` (22:46:32) is newer than its source
(22:46:27), so the new pins elaborate. That finding is therefore resolved and is not listed below.

## 1. Verdict

1. Proved, for perfect equality of PMFs and for every private state or every satisfying `(x, w)`:
   one-message masking lemmas (`Mask`, `Round`, `Triple`, `Xor`, `Trace`) and their stage forms
   (`StageHVZK`), closed under `comp`, `seq` and lifting.
2. Proved: any list of such steps, run as one prefix game (`Schedule`), is perfectly simulated
   with an *ideal* opening, **assuming** `Honest` (prover never fails at a reachable state, and the
   final linear claim holds). `Recovery` instantiates the step list with Hinoki's counts.
3. Proved: generic interactive bounds with a compact opening (`Interactive`, `JointView`) of the
   form "views differ by at most `pinFailure + jointFailure Bad`", under coverage outside `Bad`.
   Neither term is estimated for any Hinoki layout, and no Hinoki `OpeningLayout` exists.
4. Proved: a retry wrapper (`Retry`) preserving perfect HVZK of the unconditioned published law.
5. Proved: salted-leaf hiding as a game hop with an explicit bound
   `(m q + C(m,2)) / 2^256` in the random-oracle model of BLAKE3 (`Trees`).
6. Not proved: any `ProverModel`/`Replay` of the Rust prover; `Obligations` for Hinoki (only the
   all-zero model inhabits it); coverage for Hinoki (and `notes/coverage.md:31-33` says universal
   coverage is false); any ROM/Fiat–Shamir HVZK statement; any finite-security statement.
7. None of PLAN's three endpoint names (`ideal_hvzk_capstone`, `compact_hvzk_error_bound`,
   `recovery_rom_finite_security`, the working plan, lines 77-79) exists. The closest is
   `recovery_schedule_ideal_hvzk_capstone`, which is conditional and generic in its field types.
8. Views omit raw verifier coins for products, trace packing and every stopped step, against
   the working plan, line 43 ("Observation includes the honest verifier's coins").
9. The Recovery simulator does not compile at Hinoki's sorts (`Recovery.sorts` is
   `noncomputable`), so PLAN's "computable simulator" holds only generically.
10. No BLOCKER found (see the end of section 2 for how hard I looked).

## 2. Findings, ranked

### BLOCKER

None found.

### MAJOR

| # | Location | Declaration | Problem | Fix |
|---|---|---|---|---|
| M1 | `Prefix.lean:86`; `Schedule.lean:87-107` | `Recovery.sorts`, `Schedule.Sorts` | `sorts` is a `noncomputable abbrev` because `Sorts` bundles `Fintype` instances and `Fintype F128` is deliberately noncomputable (`Fields/Binary128.lean:36-38`). A scratch `def` of `Schedule.simulate R (schedule p)` at `Recovery.sorts (ZMod 5) (ZMod 7)` is rejected: "depends on noncomputable `sorts`". So the simulator of the headline Recovery theorem is not an algorithm, although the census pins `Schedule.simulate +choice` generically (`TrustBoundary.lean:517`) and suggests otherwise. Plumbing, not witness access. | Move the `Fintype`/`Nonempty`/cardinality fields of `Sorts` out of the structure into separate instance arguments used only by the laws (`padLaw`, `coinLaw`, `simLaw`). Then make `sorts` computable and pin a concrete `def Recovery.simulateAt := Schedule.simulate …` with `assert_computable`. |
| M2 | `Schedule.lean:168-186` | `Kind.Record`, `Kind.Stopped` | The docstring says a completed step records "the messages with the verifier's coins". For `triple` it records `(X, Y)`, the derived `τ` and `(d, e)`. For `trace` it records the transcript (rule outputs `δ`, `η`). `Stopped` drops the coins of the stopped step for every kind (admitted at `:53-56`). The working plan, line 43, requires the coins in the observation. Equality of a projection of the view is strictly weaker than equality of the view. The same holds for the stage files (`Triple.View`, `Trace` views hold challenges, not tapes), and `PrefixGame.Simulated` never requires `Pub` to contain the coins (only prose at `Ideal.lean:56-58`). | Record the raw `𝔖.Coin c` in `Record (triple …)`, `Record (trace …)` and in every `Stopped` case. The simulator draws the same coins, so the proofs should go through by the same `prodLaw` argument. Until then, correct the docstring at `:168` and add one line to the module's "What is not proved". |
| M3 | `Prefix.lean:29-31`, `:459` | `recovery_schedule_ideal_hvzk_capstone` | "**Perfect HVZK of Hinoki's schedule with an ideal opening.**" and "This is the masking argument for the shape of the schedule: each message has a fresh pad of the right kind, and no pad hides two messages." The theorem is `schedule_ideal_hvzk_capstone O.honest`. It holds for *any* label list and kind map. Freshness and non-reuse of pads are built into `Schedule` by construction, not checked against Hinoki. `Fp`/`Fq2` are arbitrary finite fields. The only proved inhabitant of `Obligations` is the zero model with claim `0 = 0` (`:477-485`). | Lead with what is proved: "**The Recovery step list with an ideal opening, conditional on `Obligations`.**" Replace `:29-31` with: "Every message of the list has its own pad by construction of `Schedule`. That this list is the Rust's order rests on `notes/schedule.md`." |
| M4 | `Interactive.lean:549`; `Retry.lean:691`; `notes/coverage.md:31-33` | `interactive_checked_hvzk_capstone`, `interactive_checked_retry_hvzk_capstone` | Both require `Covers` (or absorption) at every simulator-reachable completed prefix. `notes/coverage.md:31-33`: "Universal coverage is **false**: an explicit class … leaks, with probability below `2^-889`." So for Hinoki's seeded witness masking these exact capstones are inapplicable. Only the `Bad`-set and late-check forms can apply, and their error terms (`pinFailure`, `jointFailure`) have no estimate and no Hinoki `OpeningLayout`. The only instance is `InteractiveToy` over `ZMod 5`. | Say in both docstrings that the exact form does not apply to the seeded witness masking, and point at `notes/coverage.md`. Make `interactive_late_checked_*` (or the `Bad`-set form) the advertised endpoint. PLAN's `compact_hvzk_error_bound` needs a Hinoki `OpeningLayout` and an estimate of both terms. |
| M5 | `Prefix.lean:165-167` | `Recovery.recovery` | "The counts of the pinned Recovery key, read off the honest fixture … Two entries are not determined by a proof and are arguments". The progress log, lines 126-128 and 366-367, says `columnBits = 58` is "inferred from the fixture, not computed from the key". So three entries are undetermined. The pinned `recovery_message_counts`, `recovery_pallas_counts` and `recovery_reduction_counts` (`TrustBoundary.lean:508-510`) depend on that value. | Either make `columnBits` an argument too, or say "three entries are not determined: the group split, `slackBits`, and `columnBits = 58`, inferred from the fixture". |

### MINOR

| # | Kind | Location | Problem | Fix |
|---|---|---|---|---|
| m1 | fragility | `Schedule.lean:688-697`, `:707-714` | `Reach.start` ranges over *every* header `hd` and pins, not over the support of `ν.header`. So `Honest.ready`/`claim` must hold for impossible headers too. That is harmless for the zero model, but it could make `Obligations` false for a real replay whose `target`/`query` read the header (root, masking seed, binding evaluations). | Start `Reach` from `hd ∈ (ν.header x).support`, or state why every header is needed. |
| m2 | open obligation | the progress log, lines 130-132 | "Three prover-side failures depend on the secret but cannot fire for a valid witness, a completeness fact not yet proved. The failure conditions of `chunks.prove(..).ok()?` were not read." If one can fire, `Honest.ready` is false for Hinoki and the abort leaks. Not stated in `Prefix.lean`'s "What is not proved". | Add one bullet naming the three failures as an open part of `Obligations.defined`. |
| m3 | hidden model assumption | `Xor.lean` (stage), the progress log, lines 133-134 | "a uniform tail restricted to the disjoint bit ranges is uniform on `Xor.Words w`. `Xor.lean` assumes it." It is in no docstring of `Xor.lean`. `Schedule.lean:50-51` says it generically. | One sentence in `Xor.lean`'s "## Bounds" or a new "## Pads" section. |
| m4 | unconnected bound | `ROM.lean:154`, `:200` | `programQueries_error_bound`'s error term is the failure probability *of the programmed challenger*, i.e. of the honest prover, so it is witness-dependent and not estimated. `prior_hit_prob_le` bounds a fixed log and no theorem connects the two. There is no ROM HVZK statement. ROM.lean documents this. | Add the composed lemma, or rename the first to `programQueries_eventClose` so "error bound" is not read as a bound. |
| m5 | naming | `Trees.lean:1083` | `merkleTree_hiding_error_bound` is a game hop (honest ≈ delayed). "Hiding" (two row vectors that agree on opened positions give close views) is not stated. It rests on the typing of `opened` (`Trees.lean:30-32`), with no lemma. | Add the corollary for two `rows` that agree on every position `choose` can open, or call the theorem `…_delayed_error_bound`. |
| m6 | naming | `Trees.lean:1018`, `:1083` | "BLAKE3" names the random-oracle model of `Blake3.lean` (whose module doc is honest about it), not the hash. | Say "in the random-oracle model of BLAKE3" in both docstrings. |
| m7 | naming | `Trace.lean:977` | `reduce_packed_capstone` is a completeness identity, not an HVZK endpoint. | `reduce_packed_eq`. |
| m8 | `decide +kernel` | `Prefix.lean:358,365,372,380` | Four kernel decisions on the 440-step schedule for the guessed split `[2, 3, 4, 5, 3]`. Cheap (whole file elaborates in 7.8 s), but the counts are only for that split, and invariance under other splits is "not formalized". | State the count lemmas for every `groups` with `groups.sum = 17` and `groups.length = 5`, or keep them and say "for the split `[2,3,4,5,3]`". |
| m9 | simulator hygiene | `Ideal.lean`, `Interactive.lean`, `Retry.lean` | The generic theorems take `G.sim` and `O.C` as fields. The pins `assert_computable idealSimRun/simRun/retrySimRun` say nothing about an instance's `sim`. A choice-defined `sim` satisfies the generic theorems. | One line in TrustBoundary that computability of the simulator is per instance. Pin each instance's `sim` (demo: done, `ComposeDemo.simulator +choice`; Recovery: blocked by M1). |
| m10 | census prose | `TrustBoundary.lean:161-163` | "Abstract statements only. Nothing here is instantiated at Hinoki's layout or prover." Later subsections pin F128 instances (`f128_stage_opened_hvzk_capstone`), the BLAKE3-model tree bound and the Recovery step list. | "Generic statements, plus instances at `F128`, the BLAKE3 oracle model and the Recovery step list. No model of Hinoki's prover." |
| m11 | `+choice` | `TrustBoundary.lean:344-345, 380-384, 420-421, 446-453, 514-521` | Each `+choice` is on a def that compiles without `noncomputable`, so the choice is in erased proof positions (e.g. `Finset.sum`), and the flag is minimal (the census rejects redundant flags). Justified, but the flag cannot distinguish erased from executable choice. Not a defect. | None needed; the M1 instance pin is what would catch a real problem. |
| m12 | stale prose | `Interactive.lean:57-63` | "Both need a model of the restart." `Retry.lean` now supplies the interactive one (`interactive_checked_retry_hvzk_capstone`). | "…`Retry.lean` gives the interactive restart; the Fiat–Shamir restart is open." |
| m13 | stale prose | `Trees.lean` module doc ("What is not here") | Deriving positions from a transcript hash "is the business of `ROM.lean`", which does not do it. | "is not formalized." |
| m14 | unnamed reference | `Ideal.lean:36-37` | "what the next file needs from it". | Name the file. |
| m15 | untracked dependency | `Prefix.lean` (several), `Schedule.lean` | Fidelity rests on `notes/schedule.md`, an untracked working note. | Commit the note or move its table into the module docstring. |
| m16 | dead layer | `Compose.lean:693-935` | `Segment`/`Adapter`/`chain` are used only by `ComposeDemo`. `Schedule` composes with `CoinStage`/`StageHVZK` directly. | Either port `Schedule` to `Segment` or move the layer next to the demo and mark it as such. |
| m17 | unused endpoints | `Mask.lean:692` `gate_rounds_hvzk_capstone`, `Trace.lean:1023` `f128_stage_opened_hvzk_capstone`, `Interactive.lean:598` `interactive_statistical_hvzk_error_bound` | Zero uses in the tree. They are pinned endpoints, so this is fine if intended. | None, or note them as leaves. |

Duplicates, placement and conventions are in section 4 (12 items). Docstring violations are in
section 5 (9 items).

**How hard I looked for a BLOCKER.**
- I read every statement and the definitions it mentions for `Game`, `Round`, `Stage`, `Ideal`,
  `Interactive`, `InteractiveToy`, `Schedule`, `Prefix` and `JointView`. In `Triple`, `Xor`,
  `Trace`, `Retry`, `ROM`, `Trees` and `Compose`, I read the capstones and the definitions they
  mention.
- I checked every simulator I found for witness, prover-model or data parameters: `idealSimRun`,
  `simRun`, `simFinish`, `Schedule.simulate`/`simStep`/`Kind.sim`/`simulator`,
  `Round`/`Mask`/`Triple`/`Xor`/`Trace` `simStage`/`simLaw`, `Retry.simulator`,
  `ComposeDemo.simulator`, `twoCallSim`/`simOpening` and `RetryToy.simulateRetry`. None reads one.
- I checked that both sides of each HVZK equality are different algorithms. The toys prove that
  the real side reads the witness (`run_reads_witness`, InteractiveToy).
- I checked that error terms are measured under witness-independent laws: `pinsPrefixLaw pre`,
  the header law, the simulator's public law. The exception is ROM (m4).
- I checked that `Covers`/`hunit` are quantified over simulator-reachable states, and that the
  only `mapAbort` maps in `Schedule` are injective.
- I ran `#print axioms` on 9 endpoints (all `propext, Classical.choice, Quot.sound` or fewer),
  `assert_computable` on 9 simulator-side defs, one instantiation test (M1), the two census
  scripts, and a red-flag grep. The grep found no `sorry`, `admit`, `native_decide`,
  `maxHeartbeats`, `open Classical`, `unsafe`, `partial`, `implemented_by`, `csimp`, `axiom`,
  `#eval`/`#print`/`#check`, TODO/FIXME, commented-out code, or bare `§N`.

## 3. Per-endpoint answers

Legend for columns:
- **Instance**: a proved inhabitant of the hypotheses.
- **Hinoki**: whether a hypothesis is known or likely to fail for Hinoki.
- **Sim**: simulator hygiene.
- **View/quant.**: fidelity of quantifiers and view.
- **Name**: naming versus content.

"Generic" means the statement is over an arbitrary state, kernel or field, with nothing to
instantiate beyond types.

| Endpoint (file:line) | Instance | Hinoki | Sim | View/quant. | Name |
|---|---|---|---|---|---|
| `Toy.toy_hvzk_capstone` (Toy:81) | itself, `ZMod 5` | toy | computable, public | full toy view incl. abort | ok |
| `Round.round_hvzk_capstone` (Round:161), `round_publicCoin_…` (:240) | generic; `ComposeDemo` (F₃) | none known | `simulate`/`simStage` public, pinned | view has challenge, not coin (M2) | ok |
| `Stage.stage_comp_…` (:268), `stage_seq_…` (:279), `rounds_hvzk_capstone` (:446) | generic; demo, `Schedule` | none | n/a (composition) | `StageHVZK` per private state satisfying `Inv`; invariants not trivial (demo proves `recorded_of_done`) | ok |
| `Mask.mask_hvzk_capstone` (:163), `mask_publicCoin_…` (:245), `mask_stage_…` (:373), `mask_seq_…` (:386), `mask_tapes_…` (:405), `lin_rounds_…` (:571), `gate_rounds_…` (:692) | generic; `Schedule.Kind.real_hvzk` uses `coinStage_hvzk_capstone` | pads assumed exactly uniform (documented) | `simStage` computable (pinned) | per private state; challenge not coin (M2) | ok; `gate_rounds_…` unused (m17) |
| `Triple.triple_hvzk_capstone` (:247), `triple_publicCoin_…` (:327), `triple_stage_…` (:433), `operandsCoinStage_…` (Compose:494) | generic; demo | the only abort is `τ = 0`; the nonce-overflow abort is forced into `τ = 0` (the progress log, lines 369-370) | `simLaw` takes only `chal`, `pre` | view `(X,Y)`, `τ`, `(d,e)`; abort `Unit`; no coins (M2) | ok |
| `Xor.xor_stage_hvzk_capstone` (:391) | generic; demo | needs `Fits` (bounds), and pads uniform per width (m3) | `simStage` computable | per private state | ok |
| `Trace.trace_view_…` (:492), `trace_publicCoin_…` (:718), `stage_opened_…` (:866), `f128_stage_opened_…` (:1023) | generic; F128 instance; demo | needs trace zero `hZ` (an obligation) | `simStage` computable (`+choice`, erased) | transcript has `δ`, `η`, not coins (M2) | ok |
| `Trace.reduce_packed_capstone` (:977) | by hypotheses on an honest transcript | none | n/a | completeness identity | misnamed (m7) |
| `Compose.*.coinStage_hvzk_capstone` (:348, 400, 459, 545, 667) | generic; demo | as for each stage | `simStage` | as for each stage | ok |
| `Segment.simulated_capstone` (Compose:919) | demo | n/a | segment `sim` field, any | `hclaim` path-wise | ok |
| `demo_stage_…`, `demo_simulated_…`, `demo_ideal_…` (Compose:1398, 1450, 1457) | themselves (F₃/F128) | toy | `ComposeDemo.simulator` computable (`+choice`), `run_sim : run.sim = simulator` | real side reads witness (`run_reads_witness`) | ok |
| `ideal_opening_hvzk_capstone` (Ideal:342), `ideal_opening_tape_…` (:516) | demo, `Schedule`, InteractiveToy | `Simulated` is the whole content | wrapper computable; `G.sim` any (m9) | ∀ satisfying x,w; full ideal view (header, pins, prefix or abort, reply) | ok |
| `two_call_hvzk_error_bound(_of_reachable)` (JointView:402, 425) | InteractiveToy via `Interactive` | coverage (M4) | `twoCallSim`/`simOpening` public plus `C` | `Bad` under `pinsPrefixLaw pre`, witness-free; `hpre` averaged over hidden state (documented) | ok |
| `Interactive.two_call_map_error_bound_of_reachable` (:123) | as above | as above | as above | as above | ok |
| `interactive_pin_check_error_bound` (:476) | InteractiveToy (attained `1/5`) | `pinFailure` unestimated for Hinoki | n/a | header law, witness-free | ok |
| `interactive_checked_hvzk_error_bound(_of_reachable)` (:494, 531), `interactive_hvzk_error_bound(_of_reachable)` (:565, 586), `interactive_statistical_…` (:598), `interactive_late_checked_hvzk_error_bound` (:614) | InteractiveToy | `jointFailure Bad`, `pinFailure` unestimated; no Hinoki `OpeningLayout` | `simRun` computable (pinned); `O.C` is a field | ∀ satisfying x,w; `hunit`, `hcov` over `SimReachable` | ok |
| `interactive_checked_hvzk_capstone` (:549) | InteractiveToy | **inapplicable** to the seeded witness masking (M4) | as above | as above | ok |
| `interactive_late_checked_hvzk_capstone` (:641) | InteractiveToy | needs a public `good` implying coverage; none for Hinoki | as above | view includes prefix and late abort | ok |
| `InteractiveToy.toy_ideal_…` (:215), `toy_checked_…` (:326), `toy_baseline_error_bound` (:347), `toy_late_checked_…` (:459) | themselves, `ZMod 5` | toy | computable | real side reads witness (proved) | ok |
| `Retry.retry_hvzk_capstone` (:348), `retry_statistical_…` (:366), `retry_withCount_…_of_forget` (:417), `retry_successOnly_…_of_forget` (:427) | RetryToy | needs `PerfectHVZK` of one attempt incl. aborts | `Retry.simulator` from the attempt simulator | unconditioned published law; arbitrary `pub` policy on both sides; the conditioned law is not covered (documented, `transcript_counterexample`) | ok |
| `interactive_checked_retry_…` (:691, 707), `interactive_late_checked_retry_…` (:724, 742) | via the Interactive instances | M4 for `:691` | `retrySimRun` computable | as above | ok |
| `RetryToy.toy_retry_hvzk_capstone` (:66) | itself | toy | `simulateRetry` computable | ok | ok |
| `ROM.programQueries_error_bound` (:154) | any | error term is the challenger's (prover's) failure probability: witness-dependent (m4) | n/a | measured under the programmed real experiment | "error bound" overstates (m4) |
| `ROM.prior_hit_prob_le` (:200) | any | fixed log only | n/a | ok | ok |
| `Trees.coord_prob_le` (:613), `delayedTail_bad_prob_le` (:836), `delayedTrace_bad_prob_le` (:885) | generic | none | n/a | explicit bound, uniform in columns | ok |
| `delayedLeaves_error_bound` (:915), `…_twoPhase_…` (:946), `blake3_delayedLeaves_…` (:1018), `merkleTree_hiding_error_bound` (:1083) | generic; BLAKE3-model instance | ROM of BLAKE3 (documented in `Blake3.lean`) | n/a | game hop; "hiding" corollary absent (m5) | "BLAKE3", "hiding" (m5, m6) |
| `Schedule.schedule_ideal_hvzk_capstone` (:820) | `honest_zero` (zero messages, `0 = 0`), `Example.honest` (one step) | `Honest.ready`/`claim` open for Hinoki; `Reach.start` over all headers (m1) | `simulate` takes `Replay` only, computable generically (`+choice`) | ∀ satisfying x,w; view omits coins (M2) | ok |
| `Recovery.recovery_schedule_ideal_hvzk_capstone` (Prefix:471) | `recovery_obligations_satisfiable` (zero model only) | `Obligations` not discharged; secret-dependent prover failures unproved (m2) | **not computable at `sorts`** (M1) | as above | "Hinoki's schedule" overclaims (M3) |

## 4. Duplicates and consolidation plan

| Helper | Location(s) | Keep | Action |
|---|---|---|---|
| `map_fun_const` | `Triple.lean:73` | Mathlib `PMF.map_const` | delete, use Mathlib |
| `bind_pure_fun` | `Triple.lean:77` | Mathlib `PMF.bind_pure_comp` | delete, use Mathlib |
| `bind_map_comm` | `Triple.lean:67` | move to `Uniform.lean` | move |
| `map_fst_uniform_prod` | `Pins.lean:42` | `Uniform.lean` | move |
| `map_congr_of_support`, `mem_support_prodLaw` | `Ideal.lean:72`, `:78` | `Uniform.lean` | move |
| `piLaw_map`, `piLaw_const_map` | `Retry.lean:152`, `:298` | `Uniform.lean` (`piLaw_map` only; the second is a specialisation) | move, inline the second |
| `eventClose_bind`, `eventClose_bind_of_eq_off`, `eventClose_bind_kernel` | `Interactive.lean:85`, `JointView.lean:61`, `Retry.lean:102` | `Game.lean` (where `EventClose` lives) | move all three, state the first two as one lemma with `ε : Ω → ℝ≥0∞` |
| `bind_bind_uniform_xor` vs `bind_bind_uniform_add_left` | `Xor.lean:95`, `Uniform.lean:307` | a generic version over a group action / `Equiv` family in `Uniform.lean` | generalise, derive both |
| `publicCoin` | `Round.lean:217`, `Mask.lean:220`, `Triple.lean:303`, `Xor.lean:290` (plus `Compose.lean:818` `publicCoins`) | one in `Stage.lean`, parametric in the challenge result type | replace the four |
| `finish`/`advance`/`map_fst_finish`/`Abort`/`View` | one copy per stage file | a shared pattern in `Stage.lean` is optional | low priority |
| `Round` vs `Mask` | `round_hvzk_of_mask` shows Round is an instance | keep `Mask` as the base, make `Round` a thin specialisation | |
| Misplaced sections | `Round` stage section in `Stage.lean:341-478`; coin forms of Round/Triple/Xor/Trace in `Compose.lean` | each stage file | move |

Inconsistent conventions (choose one when consolidating):
- Abort types: `Round.Abort = (Pref×K)×(K×K)×E`, `Mask.Abort = P×G×E`,
  `Triple.Abort = Pref×(K×K)`, `Xor.Abort = P×Words×E`, `Trace.Abort` (inductive).
- `Compose.Halt` (structure, `:1084`) versus `Schedule.Halt` (abbrev); `ComposeDemo.Stop` versus
  `Schedule.Stop`.
- `Schedule` does not use the `Segment` layer (m16).

## 5. Docstring violations (proof-comment-style)

Files sampled in depth: `Schedule.lean`, `Interactive.lean`, `Trees.lean`, `Prefix.lean`.

| Location | Rule | Text | Suggested rewrite |
|---|---|---|---|
| `Schedule.lean:168-169` | 1 (claim must be true) | "What a completed step adds to the public log: the messages with the verifier's coins." | "…the messages with the verifier's coins for `coins`, `mask` and `xor`; for `triple` the challenge, and for `trace` the transcript." (or fix M2) |
| `Schedule.lean:~800` (`simulator`) and about 30 other defs (e.g. `Prefix.lean:119,168,193,262,339`, `Retry.lean:198-327`, `Interactive.lean:215-251`) | 5 (bold only on milestones) | `/-- **The simulator of the game with an ideal opening.** …` on a `def` | Drop the bold on definitions and keep it on theorems. |
| `Schedule.lean:53-56` | 3 (one caveat) | four sentences on stopped steps inside a bullet | Move to a `## Stopped steps` note and point at it in one clause. |
| `Interactive.lean:46` | formatting | the `interactive_checked_hvzk_capstone` bullet lacks its `*` and runs into the previous bullet | Add `* `. |
| `Interactive.lean:57-63` | staleness | "Both need a model of the restart." | m12 |
| `Interactive.lean:577-585` | 3, last-notch polish | the second paragraph restates the route ("The route is `…`, then `…`") after a 5-line lead | Keep the lead. Make the route a trailing clause: "Proved through `interactive_pin_check_error_bound`." |
| `Interactive.lean:633-640` | 3 | the lead restates all hypotheses already in `:614`'s docstring | "**…** As `interactive_late_checked_hvzk_error_bound` with `Bad = ∅`. One attempt; see `§ What the late check does not give`." |
| `Trees.lean` `delayedLeaves_error_bound` (~:905-914) | one home per story | the second paragraph ("reads the rows of opened positions only … A failure of its programming is the result `none`, and the bound covers it") repeats the module doc, `delayedLeaves_twoPhase_…` and `merkleTree_hiding_…` | Keep it only in the module doc. Here: "The module docstring says what the two terms count and how failure is counted." |
| `Prefix.lean:459-470` | 1, 3 | lead overclaims (M3); twelve lines | See M3. Cut the second paragraph to "Conditional on `Obligations`; see the module docstring." |

Everything else I read in these four files leads with its claim and is concise.

## 6. What I did not review

- I did not read `Program.lean` (`ProgComp`, `run`, `programAll`, `twoPhase`) beyond signatures.
  The ROM and Trees game hops rest on it.
- Proof bodies: `Trees.lean:334-900` (the bad-event probability), `Mask.lean` beyond
  `:120-175` and `:360-420`, `Trace.lean:130-300`, `Compose.lean:120-345` and `:935-1370`,
  `Retry.lean:480-580`. I relied on the build for their correctness.
- `Covers.lean` and `Pins.lean` were read only at their key definitions. `RetryToy.lean` was read
  only near its capstone.
- `notes/*.md` were consulted only for coverage and prover failures, not checked against the
  Rust. I did not compare `Recovery.schedule` with `notes/schedule.md` line by line, nor with the
  Rust.
- `PQZcash/Hinoki/Blake3.lean` and `Merkle.lean`: module docstring only.
- Files that appeared during the review: `Sampling.lean`, `Claim.lean`/`Replay.lean`,
  `FiatShamir.lean`.
- Not run: full builds, `check_csimp_census.sh`, `check_no_umbrella_imports.sh`. I did not test
  directly that every ZK pin names an existing declaration; I inferred it from olean timestamps.

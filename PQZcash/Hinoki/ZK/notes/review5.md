# Fifth independent review of `PQZcash/Hinoki/ZK`

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Reviewed: branch `fv-zk`, working tree of 2026-12-25 (Rust read-only at
`zakura-core`). The reviewer wrote none of the Lean and changed no file but this
one. Scratch files: not in this PR. Marks: **[ran]** = Lean
run on a scratch file; **[read]** = concluded by reading the Lean or the Rust; **[computed]** =
arithmetic outside Lean.

## Summary

**Verdict.** No blocker. No new major finding. The headline
`Recovery.recovery_final_rom_successOnly_finite_security` says what its docstring says, its
real game is the earlier headline's real game with the cap and the widths fixed, and
`ε ≤ 1/2^150` follows from the closed form. One major limit of the claim is carried over from
review 4 and is disclosed: three facts about the compiled circuit are hypotheses and are shown
for no Hinoki circuit (M-A).

- **Policy transcription** (`RecoveryPolicyBits.lean`): matches the Rust line by line at the
  Recovery profile; integer arithmetic only, no float, no overflow at these sizes; the order of
  the 18 widths is the order of the 18 opening sites of `RecoverySites.lean` [ran]. Two notes
  (n-A1, n-A2) on branches of the Rust that the transcription does not cover and that the
  Recovery profile does not take.
- **Unconditional completeness**: sound. `1036/65509` is derived by a counting argument, not
  asserted; linear independence of `beta128` over `ZMod 2` is proved
  (`Novel.linearIndependent_beta128`); the event and the law are those the attempt bound
  needs (`subset_rfl`). Review 4's M-B is closed.
- **Part B** (proof bodies): everything read is sound; no circularity, no reversed
  inequality, no vacuous hypothesis, no degenerate witness found. The retry theorem charges
  the entries of discarded attempts (B10).
- **Axioms** [ran]: 17787 constants, 10495 theorems under `PQZcash.Hinoki.ZK`; union
  `propext`, `Classical.choice`, `Quot.sound`.

## Findings

| Id | Rating | What | Fix |
|---|---|---|---|
| M-A (review 4) | MAJOR, carried over, disclosed | `hread`, `hcirc`, `hrel` (and the limb facts) are hypotheses of the headline; not shown for the compiled relation of Recovery, which has no Lean definition. The instance that discharges them has an empty circuit. | A Lean model of the compiled relation; outside this directory's present scope. |
| m-A1 | MINOR | `RecoveryFinal.lean:46-47` and `:399-403` still say completeness is conditional on `CoinFreeIndep` and do not name `recovery_final_rom_exhaustion_free_prob_le`. | Two sentences. |
| m-A2 | MINOR | No theorem in the tree says that the instance at `Geometry.recovery` publishes, although applying the unconditional bound to it type-checks (scratch `A2.lean`, `R5.instance_publishes` [ran]). Item 6 of the working plan and `TrustBoundary.lean:5035-5036` say "not shown to publish". | Pin that application. |
| m-5 (review 4) | MINOR, open, disclosed | attempt count not an output; stop is the prover's flag; pads exactly uniform; cap distances not terms of ε. | — |
| n-A1 | NOTE | `Policy::new`'s `max(packed_log, ceil_log2(data_words + 2048))` is not in the transcription; harmless at the Recovery sizes. | One line in the header. |
| n-A2 | NOTE | Only the branch with slacks is transcribed. | One line. |
| n-A3 | NOTE | The instance alone does not exclude that both games always return `none`. | See m-A2. |
| n-A4 | NOTE | `CoinFreeCoincide.lean` is not used by completeness; `CoinFreeIndep` is neither proved nor refuted. | — |
| n-A5 | NOTE | No ROM endpoint and no retry completeness for the pruned check (stated). | — |
| n-B1 | NOTE | `PallasRom.lean:28-31` says the final claim of the replay "is not proved"; it is (`PallasFinal.gfold_out_isSome`). | Edit. |
| n-B2 | NOTE | `RecoveryBridge.lean:36-40` says `PadAddresses` is not connected to a `Bridge`; it is since `BridgeRunLayout`/`PallasLayout`. | Edit. |
| n-C1 | NOTE | Open question 1 of the progress log names `hgates`; the headline has `hread`, `hcirc`, `hrel`. | Edit. |
| n-C2 | NOTE | Open question 2 of the progress log does not mention the unconditional bound. | Edit. |
| n-1, n-2, n-9 (review 4) | NOTE, open | `checks.len()` not evaluated; "compact work is on" depends on the relation having selections; the vacuous miniature is still pinned. | — |

## Progress

All of Part A, Part B (to the depth stated in each section and in "Not reached"), and Part C
are done.

## Part A. Files added after review 4

### A1. `RecoveryPolicyBits.lean` against the Rust [read; ran]

Compared line by line with `hinoki/src/pcs/beep/mod.rs`.

| Lean | Rust | Result |
|---|---|---|
| `ceilLog2 x = if x ≤ 1 then 0 else log2 (x-1) + 1` | `usize::BITS - (x-1).leading_zeros()` (`:66-68`) | equal for `x ≥ 1`; at `x = 0` the Rust underflows, the Lean gives 0 (not reached: `list ≥ 1`) |
| `positions = 2^posLog` | `params.positions() = 1 << (message_log - lanes_log + log_inv_rate)` (`commitment.rs:21-23`) | equal: level 0 `15-4+6 = 17`; level 1 `params(1, packed_log - FIRST_FOLD_LOG)`, `11-3+8 = 16` |
| `dimension = positions / 2^rateLog` | `positions >> log_inv_rate` | equal |
| `root = Nat.sqrt square` | `square.isqrt()` on `u128` | equal (integer floor root; no float anywhere) |
| `root + (if root*root = square then 0 else 1) + (positions + 2^s - 1)/2^s` | `root + u128::from(root*root != square) + positions.div_ceil(1 << slack_log)` | equal |
| `overlap = dimension - 1` | same | equal (`dimension ≥ 1`) |
| `positions * (agreement - overlap) / (agreement^2 - positions*overlap)` | same, `u128` | equal; both parse as `(a*b)/c`; largest product `2^17·14345 < 2^31`, no overflow |
| `foldWork = ceilLog2 (bad + 1 + 2*list)` | `:318` | equal |
| `batchWork = ceilLog2 list` | `:319` | equal |

By hand [computed]: level 0 `positions = 131072`, `dimension = 2048`, `root = 16384` exact,
`agreement = 16384 + 8 = 16392`, `list = 131072·14345 / 393280 = 4780`, `bad = 114680`;
`ceil_log2(124241) = 17`, `ceil_log2(4780) = 13`. Level 1: `agreement = 4096 + 64 = 4160`,
`list = 65536·3905 / 593920 = 430`, `bad = 61376`; `ceil_log2(62237) = 16`, `ceil_log2(430) = 9`.
These are the Rust test's `(17, 16)`, `(13, 9)`, `(4780, 430)` (`:1151-1153`). `#eval` of the Lean
definitions gives the same [ran, scratch `A1.lean`].

Order [read; ran]: `prove_or_verify` calls `work` at `:772` (batch 0), then per fold of level 0
`:832` (fold), `:851` (batch), then `:908` (query), `:953` (batch of level 1), then the folds of
level 1 (`params = new_params` at `:969`, so `security` of the second pass is level 1), then
`:908` again. That is `[13, 17,13 ×4, 18, 9, 16,9 ×3, 18]`. The `Site.beep` indices of
`openSites₁ ++ openSites₂ ++ openSites₃` at `Geometry.recovery` (lanes 4 and 3) evaluate to
`0, 1, …, 17` in this order, with `beep 9` and `beep 17` the two query searches. No mismatch.

Profile [read]: `PROFILE` (`orchard/.../recovery/proof/mod.rs:36-42`) is
`"beep-mask-pallas-compact:6-8~14-10"`, `recursive_k = 3`, `query_grinding = 18`;
`opening_policy` (`keygen.rs:93-130`) parses rates `[6, 8]`, slacks `Some([14, 10])` and calls
`Policy::new(shape.log_packed_len(), [6, 8], 18, 3, active_words, Some([14, 10]))`;
`FIRST_FOLD_LOG = 4`. Matches `policyBits 15 4 6 14 3 8 10 18`.

**n-A1 (NOTE).** `Policy::new` replaces `packed_log` by
`max(packed_log, ceil_log2(data_words + PAD_WORDS))` with `PAD_WORDS = 2048` (`:81-82`). The Lean
takes `packedLog = 15` as given. At `words ≤ 29853` (the headline's `hwords`) the sum is at most
`31901 ≤ 2^15`, so the value is 15; if a key had more than 30720 active words the Rust would use
16 and every bit count would change. The docstring cites `Geometry.recovery` for `2^15` and does
not mention the `max`. Fix: one sentence.

**n-A2 (NOTE).** The transcription covers a policy with slacks only (`slack_logs = Some`); the
`default_johnson` branch is not transcribed. That is the branch of Recovery; the docstring says
"when the policy has slacks". Nothing to fix.

Verdict: the transcription matches the Rust; `recoveryBitsList` is derived
(`policyBits_recovery`, `decide +kernel`, axioms `[propext]`), not asserted.

### A2. `RecoveryFinal.lean` [read; ran axioms]

- `finalRealGame` is, token for token, the real game in the statement of
  `recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`
  (`RecoveryAtWorkComplete.lean:427-444`) at `cap := 128`, `bb := recoveryBits`: same
  `fsOpenSeededGame`, same `workProver₃`, `weaveRules … sqRules₃`, state law
  `(prodLaw tapes.prover (uniform pads)).map fun ω => ((ω, default), default, default)`, same
  `workGood … (romGood₃ 17 16)`, same two seeds (`twoSeedInput`, `blake3SaltExpand 17 16`).
  `finalSimGame` likewise (`:445-453`). The proof is `exact (…).mono hb`, so the kernel confirms
  it. Nothing is dropped.
- `hread`/`hcirc` for `hgates`: `Bridge.Packed.gateRel_iff` (`GateData.lean:142`) is an iff under
  `Pk` (proved by `pallas_packed` from `D`, `hpk`, `hend`), `hbasis := D` and `hread`. All are
  hypotheses of the corollary. So under `hread`, `hgates` and `hcirc` are equivalent: nothing is
  strengthened silently. `hread` itself is an added requirement (review 4 M-A discusses it).
- `hrel`: `recovery_key_relation_iff_data` is an iff under `D`, `hpk`, `hend`, `Ft`, `hlimb`, all
  hypotheses of the corollary; the proof rewrites `Pallas.values` by `Pallas.values_of_packed`
  and closes by `rfl`. The new `hrel` is exactly the old one on the data bits.
- ε [computed]: `356·65537 = 23331172`; opening `128·(5·2^13 + 4·2^17 + 2·2^18 + 4·2^9 + 3·2^16)
  + 18 = 128·1288192 + 18 = 164888594`; circuit `40·131073 = 5242920`; sum `193462686`; `+937 =
  193463623`. With `c = 2^10`, `Q = 2^64`, `n₀ ≤ 2^16`: `T ≤ 193529159`, `2^21 + 8T ≤ 1550330424
  ≈ 2^30.53`, `X ≈ 2^65`, product `≈ 2^105.53 ≤ 2^106`, so `ε ≤ 2^-150` (about `2^-150.47`).
  The closed form in the statement is the one `recovery_sites_error_bound_le` gives (via
  `recovery_sites_error_bound_of_eq`, `subst`).
- Docstring against statement: scope, hypotheses and differences are stated accurately, with one
  stale paragraph (m-A1).

**m-A1 (MINOR). Stale completeness paragraph in the headline docstring** [read].
`RecoveryFinal.lean:46-47` and `:399-403` say completeness "is conditional on `CoinFreeIndep`,
which is not proved". `RecoveryFinalCompleteFree.lean` now has the unconditional bound. The
statement to read first therefore understates what the tree proves. Fix: two sentences naming
`recovery_final_free_exhaustion_prob_le` (or its actual name) with `159/10^4`.

### A3. `RecoveryAtInstance.lean` [read; ran]

`exists_recovery_final_rom_numeric_successOnly_finite_security` has no hypothesis at all (`#check`:
`∃ basis dual rho, DualBasis … ∧ ∀ {Aux γ} {c}, c ≤ 2^10 → … → FinalInstanceStatement …`), axioms
`[propext, Classical.choice, Quot.sound]`. The `variable` block holds only `basis dual rho Aux γ`.
So no contradiction can be in context: the instance is a closed term. Every hypothesis of the
numeric corollary is discharged in the proof term (`:134-151`), 30 of them, by `simp`/`decide`
at the artificial choices.

What is artificial (all disclosed in the docstring of `FinalInstanceStatement`): `Stmt = Wit =
Unit`, `Satisfies = True`, `emptyCircuit`, zero Pallas gate with `slots = 0` and no limb, `data`
all false, `pointsReading` header, empty encodings and paths, `fq2 = 0`, `g = 1`, an
uncomputed dual basis. With `Wit = Unit` the conclusion is zero knowledge for a relation with
one witness, so the instance says only that the 30 hypotheses are jointly satisfiable at
`Geometry.recovery`; the docstring says exactly this.

**n-A3 (NOTE).** The instance does not exclude that both games return `none` always (it proves
closeness, not publishing). `RealPassWork.lean` is the place to look (A4).

### A4. `RealPassWork.lean` [read]

The publishing bounds are about the real game with searches, `fsOpenSeededGame` of `workProver₃`
with `weaveRules`, the state law of the prover's own randomness and `workGood`
(`nvWorkPublishProb`, `:268-288`, the same shape as `finalRealGame`), but at the two miniatures
`nvG 11` and the Pallas miniature with six searches, not at `Geometry.recovery` and not at the
instance of `RecoveryAtInstance.lean`. The module docstring says so ("Nothing here is about the
geometry of Recovery"). Proof route read: `weaveSim_pass_prob_ge` (independence of the search
tapes from the simulator's randomness, by `prodLaw`), then `fsOpenSeededGame_publish_prob_ge`
(`RealPass.lean:340`): `Pr_real[some true] ≥ 1 − s^c − ε` from `EventClose`, from
`fsOpenSeededGame_none` (the real game never returns the outer `none`: no step programs) and
from `fsOpenRunGame_exhaust_prob_le`. Sound. The values `(1/2)^6` and `(1/2)^19` are
consistency numbers, as the docstring says.

**m-A2 (MINOR). No theorem in the tree says that the instance at `Geometry.recovery`
publishes, although it follows in one application** [ran]. Scratch `A2.lean`
(`R5.instance_publishes`, axioms `[propext, Classical.choice, Quot.sound]`) applies
`recovery_final_rom_exhaustion_free_numeral_prob_le` at exactly the artificial choices of
`RecoveryAtInstance.lean`, with `q := PALLAS_BASE_CARD` (`ZMod.card`, two `decide +kernel` for
`2^128 ≤ q ≤ 2^256`): the real game `finalRealGame` of the instance, 414 searches included,
returns `some false` with probability at most `(159/10^4)^c + c·X·(2^21+8T)/2^256`. So the two
games of `FinalInstanceStatement` are not both silent, and the hypotheses of zero knowledge and
of unconditional completeness are jointly satisfiable at the real geometry. This closes review
4's m-2 at Recovery in scratch only. Fix: pin that application next to
`exists_recovery_final_rom_numeric_…` (about 25 lines).

### A5. Completeness: `RecoveryFinalComplete`, `RecoveryFinalCompleteFree`, `RecoveryCompleteFree`, `RecoveryAtWorkCompleteFree` [read; ran axioms]

- Same event and law: `recovery_attempt_fail_free_prob_le` (`RecoveryCompleteFree.lean:267`) is
  `recovery_attempt_fail_struct_prob_le` at `Struct := coinFreeBad beta128 recoveryS (2^17) (2^16)`
  with `hcf := subset_rfl` and `hstruct := CoinFreeBound.recovery_coinFreeBad_prob_le`; the term
  it needs is `(patternLaw (2^17) (2^16) _ _).toOuterMeasure Struct`
  (`RustDecoderLaw.lean:647`, `GoodProbLevelRecovery.lean:88-98`). Same `β`, placement, sizes and
  law as the left side of the `1036/65509` theorem. The application type-checks with no cast.
- The number: `recoveryAttemptBoundOf pS` is `recoveryAttemptBound` with the structural term a
  parameter (`recoveryAttemptBound_eq` is `rfl`); at `1036/65509 ≈ 0.0158146` the sum is
  `≤ 1582/10^5` and with the search terms `≤ 159/10^4` (`norm_num` on reals) [computed: yes].
- What is bounded: `romFailProb`, the failure of one attempt of the *simulator*
  (pin solve + check + 19 stops, `doneFailProb_eq_split`), then with searches
  `+ 2/2^184 + 58/2^cap` (`recovery_work_sim_fail_prob_le`, `hinoki_overflow_prob_le`), then the
  real game through the zero-knowledge distance (`exhaust_prob_le_of_eventClose`). The event of
  the final theorems is `{some false}` of the real game with `post := pure o.isSome`; the outer
  `none` has probability 0 in the real game (`fsOpenSeededGame_none`), so `{some false}` is all
  of "no proof".
- New hypotheses relative to the zero-knowledge corollary: `[CharP Fp q]`, `Fintype.card Fp = q`,
  `2^128 ≤ q ≤ 2^256` (a prime field of that size; true of the Pallas base field, checked in
  `A2.lean`). The docstrings list them.
- `RecoveryFinalComplete.lean` is the same composition with `hindep`; its header says
  "Without it this file says nothing". Accurate.

Nothing unsound found. Review 4's M-B is closed by `recovery_final_rom_exhaustion_free_prob_le`
and its `_numeral_` form.

### A6. The proof of `1036/65509`: `CoinFreeTensor`, `CoinFreeNovel`, `CoinFreeBound` [read every step]

The argument, as the Lean has it:

1. `coinFree_of_indep` (`CoinFreeTensor.lean:243`): `CoinFree N ρ S` holds if (a) the rows `ρ`
   together with a set `T ⊇` the value functionals of the singles are linearly independent on
   `N`, and (b) `WeightsIndep S`. Induction on the rounds; one round is `round_indep`, which
   writes every opened lane and every upper functional as `tensFn u ψ` and applies
   `linearIndependent_tensorFam` (independent `v`, and for each `x` independent weights, give an
   independent family; proved by injectivity of `tensorMap` on `Finsupp.single`). The singles of
   the next round are a subset of the tails (`carryFixed_subset`), and `WeightsIndep` is monotone.
   Sound; no hypothesis is used in the wrong direction.
2. `weightsIndep_shiftPoint` (`CoinFreeNovel.lean:246`): (b) holds for the singles of the novel
   basis, for every set `Y` of level-0 points, when `s + L < n`. Key step
   (`linearIndependent_weightSet_shiftPoint`): the singles with one value functional `ψ` have
   `Ŝ^{tw}_L(σ) = ψ(e₁)` with `σ = Ŝ_{s+1}(y)`, so at most `2^L` values of `σ`; their weight
   vectors are `(X^{tw}_i(σ))_{i<2^L}`, independent by interpolation (`exists_interpolant`,
   `Novel.lean:631`). Uses `linearIndependent_twistBasis`: the twisted basis is independent
   because `Ŝ_k` is additive with kernel `span(β_0..β_{k-1})`. Sound.
3. `exists_closed_of_not_coinFree` (`:414`): by contradiction. If no opened position of level 1
   is closed over the others, the rows are independent (`q₁ ≤ d` distinct points, interpolation
   on the first `d` coordinates), the distinct value functionals are independent (`≤ q₀ ≤ d`
   evaluation functionals of the twisted basis, `d ≤ 2^(n−L)`), and the two spans are disjoint
   (otherwise `exists_mem_span_of_not_disjoint` produces a closed position). So (a) holds, and
   with (b) `CoinFree` holds. Sound.
4. `card_closed_le` (`:377`): for `|Q| + q₀ < d` at most `q₀` positions outside `Q` are closed
   over `Q`: all of `t ∪ Q` have their evaluation functional in a span of `|Q| + q₀` functionals,
   and `|Q| + q₀ + 1 ≤ d` distinct evaluation functionals are independent. Sound.
5. `posLaw_exists_closed_le` (`CoinFreeBound.lean:47`): double counting. Every bad `q`-set is
   `insert j Q` for a pair `(Q, j)` with `|Q| = q−1`, `j ∉ Q`, `Cl Q j`; there are at most
   `C(P, q−1)·r` pairs; `C(P,q−1)·(P−q+1) = C(P,q)·q`. Gives `r·q/(P+1−q)`. Sound.
6. `coinFreeBad_prob_le` conditions on the level-0 set (`prodLaw_prob_le_of_forall_fst`) and
   applies 3–5 with `r = queries₀`.
7. At Recovery: `d = 80` (`recovery_lowFinal_of_low`: the block-pad coordinates are those from
   80 on, proved from `recoveryBlk_block`), `n = 128`, `lanes₁ = 3`, `finalWords > 1`,
   `37 + 28 ≤ 80`, `N₁ = 2^16 ≤ 2^128`. Every side condition is `by decide`. The number is
   `37·28/(2^16 + 1 − 28) = 1036/65509`: derived (`e1`, `e2`, `norm_num`), not asserted.

Linear independence of the basis over `ZMod 2` is a hypothesis `hβ` of the general lemmas and is
*proved* for `beta128`: `Novel.linearIndependent_beta128` (`Novel.lean:784`) maps
`beta128 b = ofBitVec (twoPow 128 b)` to the standard basis by the bit map `bits128`, which is
shown `ZMod 2`-linear. No `Fact`, `variable` or structure field carries an unproved
independence. Axioms of `recovery_coinFreeBad_prob_le`: `[propext, Classical.choice, Quot.sound]`
[ran].

Verdict on the unconditional completeness proof: sound.

**n-A4 (NOTE).** `CoinFreeCoincide.lean` (`recovery_row_eq_value`, one `decide +kernel` on an
inequality in `F128`) is used by no completeness theorem; it is analysis towards
`CoinFreeIndep`. Its docstring says so. `CoinFreeIndep` itself is neither proved nor refuted
in the tree, so `recovery_final_rom_exhaustion_prob_le` (the `17/10^7` number) may be vacuous;
every mention seen keeps "under `CoinFreeIndep`".

### A7. `Prune*.lean` (an alternative check, not the pinned design) [read]

- `coversSPruned` (`PruneGood.lean:92`) has, token for token, the conclusion of `coversS'`
  (`GoodS.lean:277`): `Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ)))`, the disclosures
  with *all* singles. Its hypothesis `GoodSPruned` is `GoodS'` with
  `prune κ.column₁ (singles₁ κ)` for `singles₁ κ`, and `goodSPruned_of_goodS'` proves it weaker.
- `gen_prune` (`PruneGen.lean:120`): `prune` drops `p` when `p.2 ∈ Set.range ρ`, equality of
  functionals on all of `M` (not on `N`). The proof (`gen_eq_of_subset`) was read: at a round,
  the functional of a dropped single is a combination of the opened lanes of its column
  (`evalPt_mem_span_openColumn`), which are generators; at the next round a single carried only
  because of a dropped one has the same value functional (`snd_eq_of_evalPt_eq`) and is
  dropped too. Sound. `level_peel_prune` rewrites `Gen … S` to `Gen … (prune ρ S)` and applies
  `level_peel`: the direction is right (Good for fewer singles, conclusion for all).
- The check: `pruneList` compares `rowOn (finalUnits …)`, all coordinates, and
  `mem_pruneList_iff` proves it equal to `prune` under `Sep`. `goodCheckPruned` implies
  `GoodSPruned`; `goodCheck` implies `goodCheckPruned`.
- `_pruned_hvzk_` endpoints (`PruneCompact.lean`): compared with `RecoveryCompact.lean:576-626`.
  The laws (`attemptLaw`, `publishedLaw`, `sampledTapes`) and the simulators
  (`attemptSimulator`, `retrySimulator`) are the same expressions; only `GoodS'` in `hgood`
  became `GoodSPruned` and `coversS'` became `coversSPruned` in the proof term. Nothing changes
  silently. The check `good` is a parameter of both, so a prover with the pruned check has a
  different real law and a different simulator *through that parameter*; that is explicit.
- `PruneComplete.lean`: header and statements read, bodies not. Its three numbers are kept
  apart, and `CoinFreeIndepPruned` is declared unproved.

**n-A5 (NOTE).** No random-oracle endpoint is stated for the pruned check, and no completeness
theorem with a retry loop (the header says so). The pruned check is therefore not part of any
statement of Part A's headline. Fine as an alternative; it must not be cited as the design.

## Part B. Proof bodies not read before

### B1. `SqueezeRounds.lean` [read whole file]

Sound. The file proves an *equality* of laws (`Prover.squeeze_passed_of_view`): what a
success-only publication keeps of the game with one round per squeeze is `splitView` of what it
keeps of the game of the groups. Steps checked:
- `fill_uniform` / `regroup_uniform`: `swapHead w` is an involution of
  `(Fin k → B) × (Fin w → B)` (both branches, also for `w > k`), so the completed wide challenge
  is uniform; the induction over the rounds uses `PMF.bind_comm` once and the independence of
  the shadows is by construction (`uniform_fin_succ`).
- `squeezeL_rounds`: the transcript of the squeezes is `splitRounds` of the transcript of the
  groups, by induction over the rounds with `squeezeL_rounds_mid` inside a round; `hk : w ≤ k`
  is used exactly where `take_ofFn_fill` needs it.
- `interleaved_passed_of_length` and `squeeze_flagStop_eq_false`: a passing view was never
  stopped, in both games; the hypothesis `hgood` asks `halt = false` at *every* prefix
  `i ≤ length` (the full transcript included), which is what `flagStop` on the last message
  needs. Not vacuous: it is discharged later from `stageOk`.
- `squeeze_successOnly_hvzk_error_bound` is `EventClose.map` on that equality; ε unchanged.
The flag in the message is the prover's own evaluation of `halt` (review 3 m2, still disclosed
in the header, "What is not covered").

### B2. `PositionsLoopSqueeze.lean` [read whole file]

One lemma on flags (`stageView_splitView_unflag`: a reader that ignores flags reads the same
for every `halt`; proved by `splitRounds_map_unflag`) and one composition
(`blake3_squeeze_loop_fiatShamir_open_run_forget_error_bound`), which applies B1 and then
`blake3_loop_fiatShamir_open_run_forget_error_bound`. No argument of its own. The header now
points to `ShadowFreeRust.lean` (review 4 m-6, third bullet: fixed).

### B3. `PositionsLoop.lean` [read whole file]

Sound.
- The cap: a stage has a tape of fixed length `n₂` (resp. `n₃`); the loop stops the chain when
  `d₂` holds or the tape ends. When the cap is reached without `d₂`, the attempt goes on as `G`
  does on the whole tape and `good` decides (header, "The cap"). Both games do the same, so the
  cap is not an error term here; `PositionsLoopLaw.lean` bounds how often it happens.
- The shadow tapes: `completeTape s c = c ++ (ofFn s).drop c.length`; `completeTape_cutTape`
  shows it is `mixAt (cutLen d b) b s`; `cutLen_congr` proves `cutLen` is a stopping time (it
  reads only the consumed blocks), which is the hypothesis `hT` of `mixAt_uniform`.
  `mixAt_uniform` is by the involution `swapTail T` (its involutivity uses exactly `hT`), so a
  tape completed after a stopping time by an independent uniform tape is uniform.
  `loopTapes_map` does it for two stages with three `bind_comm`. No independence is assumed
  that the product law does not give.
- `forget_cut_loop` (`:242`): both directions were read. If the view on the completed tapes
  passes, `hgood` gives `halt = false` on every prefix, so the chains with both stops consume
  what the loops alone consume (`cutTape_or_of_right`), and conversely (`cutTape_or_of_left`,
  using the consumed blocks themselves). The two `forgetView` are then `some` of the same
  trimmed view, or both `none`. No circularity: `hcut` uses `hgood` at the view it has, not at
  the conclusion.
- `openView_loop_forget_eq` is an equality of laws; the final theorems apply
  `blake3_fiatShamir_open_forget_error_bound` with `hgo` derived from `hgood`/`htrim`.
- `loopRules.stop₃` reads the shadow tape of stage 2 through `completeTape ω.2.1 b₂`; that is
  the dependence that `ShadowFree*.lean` removes for the Recovery prover.

### B4. `Fp64Sum.lean`, `Fp64Rows.lean` [read: definitions, `Inv`, its steps, `reach_inv`, `coordinate_before`, `shape`, `incoming`]

Sound; nothing circular.
- `Fp64Sum` is algebra over a commutative ring. `evalRound_cubeSum` (an honest round keeps the
  sum), `evalRound_add` (the update is affine) and `defect_eq` are the three facts used. The
  structure `Quadratic K q` has a field `unique` (integers that represent an element are its
  coordinates modulo `q`); it is not a vacuous hypothesis: `fq2Quadratic`
  (`RecoveryBridge.lean:83-94`) instantiates it for `Fp64.Fq2`, with `unique` proved from
  `coeff_ofCoordinates` and `ZMod.val_natCast`.
- `Bridge.Inv` (`Fp64Rows.lean:609`) is an invariant of the log and of the draws; `inv_init`
  holds on the empty log, and `Inv.columns`, `Inv.round`, `Inv.folds` are its three steps.
  `Inv.round` is stated for the message `dotRound … + u`, which is what the model sends
  (`Bridge.roundClear` under its pad); `reach_inv` obtains exactly that shape from `step_done`
  and `hsent`, so the invariant is about the prover of the game, not about a second copy.
  `Inv.value` is guarded by `rounds.length ≤ logBits`; `coordinate_before` supplies
  `rounds.length = logBits` from the labels of the schedule (`labels_before_root`,
  `roundCount_before_root`), so the guard is met where the equation is used.
- `coordinate_before` has no hypothesis about a reachable state other than `Reach` itself;
  `Bridge.Public` and `Bridge.Layout` are public or packing facts (the latter is proved for
  the built prover in `BridgeRunLayout`/`PallasLayout`, `Pk.bridgeLayout`).
- `Bridge.Incoming` (`:1057`) keeps two fields assumed here; both are discharged later by
  `Pallas.incoming_batched` (`PallasFinal.lean:1007`), which the headline chain uses
  (`RecoveryRomFullRust.lean:227`, `RecoveryRomPlain.lean:344`).
- Disclosed and unchanged: `Bridge.columnTerms` is a parameter here (defined in `PallasRows`),
  and "no theorem compares the model with the Rust".

### B5. `FingerprintRows.lean` [read whole file]

Sound. `Cong.fingerprint_holds` is integer arithmetic in `ZMod ℓ`
(`cast_termSum_residues`, `cast_quotientWeight`, `Xor.cast_clear_eq`), for every positive `ℓ`;
primality of `ℓ` is not used and the header says so. `Rows.fingerprint_before` reads "row 15
was completed" from `reach_prev` and `quotients_eq_some`: the Pallas congruence held on the
bits before the draw of row 15, and `QuotientLayout.terms` carries it over that draw. The bound
`hfit` on the quotient is `S.pallas_lt`, from `Rows.Shape`. No degenerate witness: the modulus
`primeOf c` is `> 2^63` by construction, so `hℓ` is real.

### B6. `PallasSum.lean`, `PallasRows.lean`, `PallasShape.lean` [read: statements of `PallasSum`; `PInv` and the steps `linear`, `round`, `terminal`, `final` of `PallasRows`; `PallasShape` whole]

Sound. `PInv` quantifies over every vector `π` of pad words that agrees with the words drawn
(`Agree π l`), so a form that names a word not yet drawn cannot be given a value by accident;
`PInv.mono` extends `l`. The relation enters once, in `PInv.linear`, as
`hrel : gateSum … = -constant - linear` (the form in which `Pallas.Relation` states it).
`PInv.terminal` proves each of the six checks zero from the six facts about the draws
(`ring` after rewriting), and `PInv.final` uses "every check is zero" to drop the checks from
the final claim. `finalStep` returns a claim only when the form names words below `st.n ≤ N`;
that it does at a batched profile is `gfold_out_isSome` (`PallasFinal.lean:878`).
`PallasShape`: `colBound` bounds a column sum by limbs × largest digit; no use of an
unproved bound.

### B7. `PallasLayout.lean`, `PallasRom.lean`, `PallasRomOpen.lean`, `PallasRecovery.lean`, `RecoveryBridge.lean` [read: `Pallas.Built`, `pallas_built`, the endpoints; headers of the others; `RecoveryBridge` whole]

Sound: the endpoints are applications of the endpoint for a bridge with `Bridge.Incoming`
supplied by `Pallas.incoming` / `Pallas.incoming_batched`. `Pallas.Built` has no field about a
reachable state; `pallas_built` proves all ten fields from numbers (`leaves` and `root` are
`rfl` because the public data is defined from the trees).

**n-B1 (NOTE) — stale sentence in `PallasRom.lean:28-31`.** The header says that the replay
having a final claim "on every log of the schedule of a batched profile is not proved
(`PallasFinalClaim.draft`)", a working draft not in this PR. It is proved: `gfold_out_isSome`
(`PallasFinal.lean:878`), used by `Pallas.incoming_batched`, and `PallasRomOpen.lean:28-35`
says so. The sentence understates. [read] Fix: replace it by a pointer to `PallasFinal`.

**n-B2 (NOTE) — `RecoveryBridge.lean:36-40` is stale in the same way.** "`PadAddresses` is not
connected to a `Bridge` … `Forest.Sized` and `Forest.Layout` are not instantiated": both are
done since (`BridgeRunLayout`, `PallasLayout.pallas_built`). [read]

Disclosed and unchanged (not findings): the pad words of the Pallas reduction are placed in
the order of the draws whereas the Rust places message words before product words
(`PallasLayout.lean` "Scope"); the groups `[2,3,4,5,3]` are a guess (`PallasRecovery.lean`
header); the limbs of the relation are an argument.

### B8. `WorkChainsShape.lean`, lines 230-548 (`openShape`) [read]

Sound. `OpenShape` (`OpenWork.lean:119`) asks that along one run the queries of the main
rounds are pairwise different and never the input of a search, and that the seeds of two
searches differ. Each field is proved, none assumed:
- two main rounds of one stage (`q₁_sep`, `q₂_sep`, `q₃_sep`): different contexts, or the same
  header (`pre₁_take`, the header of a chain does not change once the chain began) and a
  strictly longer list of steps (`WStage.mainQuery_take_ne`);
- two stages (`q₁_ne_q₂`, `q₁_ne_q₃`, `q₂_ne_q₃`): different contexts or a different number of
  transcript entries, through `mainQuery_ne` (`OpenWorkLayout.lean:447`), which is injectivity
  of the encodings of `Transcript` for entries shorter than `2^64` bytes
  (`sampleQuery_inj`, `digestQuery_inj`, `digestQuery_ne_sampleQuery`). The length hypotheses
  (`Short`) are discharged from `hL.Valid` and `hmsg`, not vacuous.
- `q₂_ne_q₃` needs that the second stage did not end at a cap or inside a search (`hd`, `hn`);
  `openShape` takes that from `hstop₃`, and `openShape_weave` (`:553`) proves it for
  `weaveRules`, so the headline does not carry it as a hypothesis.
The injectivity is of byte strings; that two searches could hash the same input because two
digest blocks coincide is not excluded by `OpenShape` (it asks that the *seeds* `(position,
index)` differ) and is charged in ε, not here: the seed term of the closed form counts every block of a stage as a
possible seed (the working plan, item 8; `RecoveryAtWorkBound.lean`).

### B9. `ShadowFree.lean` (`SameRuns`), `ShadowParts.lean`, `ShadowFreeRust.lean` 750-865, `ShadowFreeWork.lean` [read]

Sound. The claim is an *equality* of games (`fsOpenSeededGame_shadow_free`,
`ShadowFree.lean:441`): if the prover has the same runs in a state and in the state with
constant shadows, the game over `loopState (prodLaw μ (uniform A))` is the game over `μ`
alone. `SameRuns` constrains only what a run reaches (`Unstopped`, `Reach₁`, `Reach₂`,
`End₃`) and asks, at the end, that the two views pass `good` together and are equal when they
pass; `SameRuns.refl` shows it is satisfiable.
- `ShadowParts`: `SameParts` (seven functions of the state agree on reachable blocks) gives
  `SameRuns` for every test (`sameRuns_blake3Prover₃`: the views are equal, `view_eq`).
- `ShadowFreeRust.lean:750-865`: all eleven obligations of `LoopParts` are discharged. The
  three cases of "the positions of the last opening" are right: (i) the stage used all its
  squeezes, nothing is completed; (ii) a flag stopped the chain: the completed blocks *are*
  read by the decoder, but nothing is opened in either state
  (`lastOpenedOf_squeeze_eq_empty_of_flag`, by contradiction with
  `squeeze_flagStop_eq_false`; this is where `hq : 0 < G.queries₁` is used); (iii) the loop
  stopped: the completed blocks are not read (`relFrom_stage₃_run`).
- `ShadowFreeWork`: with searches the statement is for a test that fails unless the third
  stage ended in order (`hgood`), and the header says it is "not proved, and not claimed, for
  every test". `workGood` is such a test (`workGood_stageOk₃`), and the headline's test is
  `workGood`. No silent narrowing.
What is not equal is said in `ShadowParts` ("What is not equal"): the responses of the prover
in rounds differ between two shadow states; only the opened positions are read.

### B10. Foundations: `EventClose`, and the retry theorem in the random-oracle model [read]

**`EventClose`** (`Game.lean:129`): `EventClose p q ε := ∀ s, p s ≤ q s + ε ∧ q s ≤ p s + ε`,
on outer measures of `PMF`s, for every set. It is two-sided, hence symmetric
(`EventClose.symm`), reflexive at `0`, monotone in `ε` (`mono`), and `trans` adds the two
bounds; `map` pushes it through a function of the outcome (a preimage is a set). These are the
only ways the proofs read use it (`.trans`, `.mono`, `.map`, `.symm`), and each matches the
definition. It is the total-variation bound in the form "every event", with no factor 2
hidden. `eventClose_zero_iff` gives equality of laws at `ε = 0`.

**The retry theorem** (`FiatShamirOpen.lean`, `JunkLoop.lean`, `FiatShamirOpenRoot.lean`).
The question was whether the programmable-oracle argument is sound and whether the entries
that a discarded attempt leaves in the cache are charged. They are.
- The step that removes the entries of discarded attempts is
  `open_forget_mixture_eventClose` (`FiatShamirOpen.lean:1115`), an application of
  `junk_loop_twoPhase_eventClose` (`JunkLoop.lean:768`): attempt `k` of the first loop runs
  `J x` (the entries `fsJunk₃` of a failed attempt: tree nodes, transcript inputs and, after
  the first opening, the salted columns of that opening) and then `R (π x)`; the second loop runs
  `R (π x)` only. The bound is the two failure probabilities plus `c * ε`.
- The hypothesis `JunkGuessMix` (`JunkLoop.lean:121`) is the right one for an
  identical-until-bad argument: the cache `K` that must not hit the junk is drawn from a law
  `B (π x)` that reads the attempt through `π x` only. `junkGuessMix_of_fibre` (`:140`) reduces
  it to a *fixed* cache `K` when the junk is left on one fibre of `π` only (the failed
  attempts, `π x = none`): on that fibre `B` does not depend on `x`, so one can average over
  `x` for each `K` (`expect_comm`). I checked that the application supplies exactly this
  (`hoff`: a passing attempt leaves no junk, `junkHit_pure_eq_zero`).
- In the induction (`expect_junkLoopEnd_le`, `:267`), `B z` is instantiated with the law of the
  *whole rest of the second game* after a first attempt with `π x = z`: the later attempts and
  the last phase `K` of the observer (`:296-299`). So every later query, by later attempts and
  by `post`, is in the cache that must not hit the junk. Its budget is
  `r.count + c * footC + footP + q₃ ≤ qK`; with `footC = 0` (a forgotten failure adds nothing)
  and `footP = fsFootprint₃` this is the `qK` of `OpenJunkGuess` at the call. The budget of
  the cache the junk is added to is `q₁ + (c - 1) * foot`: the earlier attempts of the *first*
  loop do leave their entries. Both budgets are guards that hold on every reachable cache
  (`hlb`, `hrb`), as the header says.
- `OpenPassFail` and `OpenJunkGuess` are inputs of `FiatShamirOpen.lean` but not of the
  headline: `openPassFail_of_root` and `openJunkGuess_of_root`
  (`FiatShamirOpenRoot.lean:307, 472`) derive them from the freshness of the first root
  (`hroot`), `StageGuess` of the trees and `OpenClean`, with the explicit terms
  `q τ * ρ + σ + ((m₁+m₂) q ℓ + C(m₁+m₂, 2)) / |Salt|`.
- The third term of `Λ` (`C(c,2) m² / |Salt|`, header of `FiatShamirOpen.lean`) is the charge
  for a later attempt drawing a salted leaf that a discarded attempt programmed.
Not re-derived here: the body of `expect_junkLoopEnd_le` beyond its set-up (200 lines of
`expect` algebra over the coupling of `HiddenRun.lean`), `LeavesOpen.lean`
(`honestLoop₃_twoPhase_error_bound`), and `HiddenRun.lean`. The kernel accepts them with the
three standard axioms (sweep below); what I can say from reading is that the statements are
the right ones.

### B11. Axioms of the whole directory [ran]

`AxAll.lean` (scratch, `import PQZcash`, every constant whose name starts with
`PQZcash.Hinoki.ZK`): 17787 constants, 10495 theorems, union of axioms
`[Quot.sound, Classical.choice, propext]`, none odd; 24.5 s, 2.1 GB. (Review 4: 17324 and
10304.) All 260 files of `PQZcash/Hinoki/ZK/` are reachable from `PQZcash.lean` by imports
[ran: closure of the `import` lines]. No `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `unsafe` or `extern` in the directory [ran: grep]; 64 uses of
`decide +kernel`.

## Part C. Status of review 4's findings, and the prose

### C1. Review 4's findings

| Finding | Status | Evidence |
|---|---|---|
| M-A `hgates`, `hrel` are hypotheses | **partly; still MAJOR as a limit of the claim** | The final corollary replaces them by `hread` (the circuit reads no pad bit), `hcirc` (it holds on the data bits) and `hrel` on the bits of the witness. The replacement is exact: `Bridge.Packed.gateRel_iff` and `recovery_key_relation_iff_data` are iffs under `D`, `hpk`, `hend`, `Ft`, `hlimb`, which the corollary has (A2). They are still hypotheses; none is shown for the compiled relation of Recovery, which is not defined in Lean. Disclosed in the first paragraph of the docstring, in item 2 of the working plan and in `TrustBoundary.lean:5029-5031`. |
| M-B completeness conditional on `CoinFreeIndep` | **closed** | `recovery_final_rom_exhaustion_free_prob_le` and `_numeral_` (`RecoveryFinalCompleteFree.lean`): no mathematical hypothesis, `≤ (159/10^4)^c + ε`; the proof of `1036/65509` was read step by step (A6); three standard axioms [ran]. The sharper `1.69e-6` still rests on `CoinFreeIndep` (open, neither proved nor refuted). |
| m-1 no instance in the tree | **closed** | `FinalInstance.exists_recovery_final_rom_numeric_successOnly_finite_security` has no hypothesis [ran `#check`], pinned (`TrustBoundary.lean`, last block), named artificial. |
| m-2 no instance with searches publishes | **partly** | `RealPassWork.lean`: two miniatures with six searches, `≥ (1/2)^6` and `≥ (1/2)^19`. At `Geometry.recovery` nothing is in the tree, though one application of the unconditional bound gives it (m-A2, scratch `A2.lean` [ran]). |
| m-3 `cap = 0` admitted | **closed** | cap fixed at `128` in `finalRealGame`, in the numeric form and in both completeness theorems; `hcap` is gone. |
| m-4 `bb` free | **closed** | `recoveryBits`, `policyBits_recovery` (`decide +kernel`), compared with the Rust (A1). |
| m-5 attempt count, stop flag, exact pads, cap distances | **open, disclosed** | unchanged; listed in the headline docstring ("What still differs") and item 4 of the working plan. |
| m-6 stale prose (8 items) | **closed, one residue** | `ShadowFree.lean:17-20`, `Blake3OpenWork.lean:58-64`, `SqueezeRounds.lean:44-52`, `PositionsLoopSqueeze` header: fixed. `assembly.md`: superseded by a dated update (`:1258-1262`), the old rows remain above it. `TrustBoundary.lean:4248` fixed. `1/2^142` now carries its three conditions (`TrustBoundary.lean:4776-4778`). `RecoveryAtWorkComplete.lean:398` now says "and for a large model cap". Residue: m-A1 (the headline's own docstring) and n-B1, n-B2, n-C1, n-C2 below. |
| m-7 profile rests on a guess | **closed (as disclosure)** | headline docstring `RecoveryFinal.lean:372-375`, item 4 of the working plan, `TrustBoundary.lean:5033-5035`. The guess itself stands. |
| n-1 `checks.len()` "was not evaluated" | open | `RecoverySites.lean:85-87` unchanged. |
| n-2 compact work "on for Recovery" is a reading | partly | The headline docstring says "that of the Rust with compact work" (`RecoveryFinal.lean:379-380`). It does not say that the Rust turns it on when the compiled relation has selections (`circuit/relation/mod.rs:663-665`, `proof/mod.rs:190`), which is a fact about the relation that is not in Lean. |
| n-3 shape numbers from the fixture | unchanged, disclosed | docstring "The profile". |
| n-4 unverifiable headers and one context sample | unchanged, disclosed | docstring "The schedule is a reading". |
| n-5 "about `2^-161`" | obsolete | the number of record is now `1/2^150` at fixed cap and widths; the progress log, line 2375, keeps the old estimate. |
| n-6 simulator witness-free | holds | `finalSimGame` takes no `w`; not re-derived beyond A2. |
| n-7 discarded attempts covered | holds; now read at the source | B10. |
| n-8 work hash input | unchanged | not re-read. |
| n-9 vacuous instance pinned | open | `TrustBoundary.lean:3844` still pins it with its comment. |
| n-10 binding points from another transcript | closed (as disclosure) | docstring `RecoveryFinal.lean:383-388`, item 4 of the working plan. |

### C2. The working plan, "Status after the third pass", item by item [read against the Lean]

- Opening paragraph: the statement, cap `128`, widths from the policy, `1/2^150` at `2^10`
  attempts, `2^64` queries, `2^16` header samples: as in
  `recovery_final_rom_numeric_successOnly_finite_security`. "293 modules": 292 files under
  `PQZcash/` plus `PQZcash.lean` [ran `find`]. "536 endpoints pinned": not counted by me.
- Item 1 (shadow blocks): true (B9); the state law of `finalRealGame` is the prover's own
  randomness.
- Item 2 (three facts about the circuit): true, and it says "None is shown for the compiled
  relation of Recovery".
- Item 3: true.
- Item 4: complete against the docstring of the headline, with one omission: the docstring's
  "a message is absorbed after the nonce of the search before it, where the Rust absorbs it
  before that search" and "both seeds drawn at the start" — the second is in the item, the
  first is not. NOTE only.
- Item 5: numbers agree with the Lean (`1036/65509 ≈ 1.58e-2`, attempt `≤ 159/10^4`,
  `2/2^184 + 58/2^128`). "(159/10^4)^c + ε" is the numeral form.
- Item 6: true; "not shown to publish" is true of the tree (m-A2).
- Item 7: `(1/2)^6` and `(1/2)^19` with searches are the values of `RealPassWork.lean`.
- Item 8: true; I re-derived the number by hand (A2).

### C3. `TrustBoundary.lean`, the last comment blocks [read]

The nine blocks from "Proof-of-work searches over the transcript chains" (`:4241`) to "The
statement to read first" (`:5020`) were read against the files they name. Each sentence is
true of the files of its block. The last block states the scope ("success-only view, a
non-adaptive statement, one published proof, a classical random oracle, the designed prover
with placement S and not the pinned Rust's"), the three circuit hypotheses, that the schedule,
policy and profile are readings, that the instance is artificial and "is not shown to
publish", and both completeness theorems with the right numbers. The new files of Part A are
all named in a block and their theorems carry `assert_axioms`/`assert_computable` lines.
Blocks `:4522` and `:4769` say completeness is conditional on `CoinFreeIndep`; that is true of
the theorems they pin, and block `:4874` adds the unconditional ones.

### C4. The progress log, "Open questions for the user" [read]

**n-C1 (NOTE).** Question 1 names the hypotheses `hgates` and `Pallas.Relation`; the final
corollary has `hread`, `hcirc`, `hrel` instead. The substance (a Lean model of the compiled
relation is needed) is unchanged.

**n-C2 (NOTE).** Question 2 says completeness rests on `CoinFreeIndep` and gives as default
"keep the bound in the form that takes the probability of the bad position set as a term". It
does not mention that an unconditional bound now exists
(`recovery_final_rom_exhaustion_free_prob_le`, `159/10^4` per attempt), so the question reads
as more open than it is: what remains open is the sharper rate, not completeness.

Questions 3 and 4 agree with the Lean (`Prune*.lean`: hiding proved, rate under
`CoinFreeIndepPruned` unproved, no ROM twin).

## Not reached

- `LeavesOpen.lean` (`honestLoop₃_twoPhase_error_bound`, the term `Λ`) and `HiddenRun.lean`:
  not read. `JunkLoop.expect_junkLoopEnd_le` and `expect_plainLoopEnd_le`: statement and set-up
  read, the 200 lines of expectation algebra of each not followed.
- `PallasRows.lean`: the steps `factor`, `operands`, `projection`, `mixing`, `bround` were not
  read (only `linear`, `round`, `terminal`, `final`); `gstep`/`gfold` not compared with the
  schedule. `PallasFinal.lean` and `PallasBridge.lean` (not in the brief) only by statement.
- `Fp64Rows.Inv.equation` (70 lines of rewriting): statement and hypotheses only.
- `ShadowFreeRust.lean` outside 750-865 (`relFrom_run`, `relFrom_stage₂`,
  `loopPos_fill_congr_of_stop`): statements as used, not bodies.
- `PruneComplete.lean`: header and theorem list only.
- `notes/review3.md`: read through review 4's table T4 only.
- "536 endpoints pinned" was not counted. `leap build` of the whole tree was not run (the
  scratch files and the axiom sweep import the built tree).
- No comparison of the model with a run of the Rust: every "matches the Rust" is by reading.

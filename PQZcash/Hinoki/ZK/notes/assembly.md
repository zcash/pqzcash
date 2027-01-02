# Assembly: the Recovery step list with the compact opening of placement S

> **Historical note (marked 2026-12-26).** Written before the prune of 2026-12-25
> (`prune.md`), the switch to the pruned check, the BLAKE2s hash layer (`hash-blake2s.md`) and
> the geometry-generic statements (`generic-geometry.md`). File and declaration names below may
> no longer exist, and the Rust revision is `aebabca8`, not `8fd5d966` (`rust-drift.md`). Kept
> for the reasoning; the current statements are in the working plan, "Status after the third pass".
> Files named `*.draft` below are working drafts, and `RESULTS-S.md` is a results file of the
> Gate 0 harness; none of them is in this PR.


Files of the first pass: `ZK/RecoveryCompact.lean` (the assembled theorems),
`ZK/RecoveryCompactMini.lean` (an instance with every hypothesis proved). Files of the second
pass: `ZK/RecoverySource.lean` (the endpoints for a prover given by tables, with a relation in
place of `StepFacts`), `ZK/RecoverySourceMini.lean` (an instance), `ZK/RecoveryRetry.lean`
(how often the retrying prover gives up), `ZK/RecoveryRetryMini.lean` (an instance). No existing
file of another author is edited. Rust references are to
`zakura-core/common/crates/hinoki/src` at revision `aebabca8`.

This note lists every hypothesis of the assembled endpoints, who would discharge it, and what
still separates the result from the plan's `compact_hvzk_error_bound`. It proves nothing.
Sections 1 to 7 are the first pass. Sections 8 to 12 are the second pass, and section 8 is the
ledger as it stands.

## 0. What a reviewer should read first

Four theorems, in this order.

1. `Recovery.recovery_source_compact_successOnly_hvzk_capstone` (`RecoverySource.lean`). The
   statement of endpoint 2 with the fewest hypotheses. In plain words: take any binary circuit
   and any leaf table (`Source`), and any prover whose messages from the product trees on are
   the honest round messages of those tables (`tableModel` over a `Base`). For every statement
   and witness in the relation "the committed bits satisfy the circuit and the public root is
   the table of the lane products" (`Source.Relation`), what the retrying prover publishes has
   exactly the law of a simulator that has no witness. The hypotheses are:
   - `K : PublicFacts`: six facts about public data (a trace-dual basis, one inequality of
     counts, two definitions, addresses in range, the shape of the circuit);
   - `hall`: every header value can occur;
   - `hgood`: when the Boolean check `good` passes, the predicate `GoodS'` of the placement
     holds. The frame `F`, the law `ν'` of the opening coins and the pivots are parameters.
2. `Recovery.recovery_compact_successOnly_hvzk_capstone` (`RecoveryCompact.lean`). The same
   conclusion for any prover model, from `StepFacts`. Its module docstring has
   `## What is not covered`, which applies to every theorem here: the hash layer, how often an
   attempt fails, a published view that contains a failed attempt, the Rust.
3. `Recovery.recovery_source_ideal_hvzk_capstone` (`RecoverySource.lean`). Endpoint 1 for the
   same game and the same prefix simulator: the ideal opening, from `PublicFacts` alone.
4. `Recovery.recovery_compact_exhaustion_prob_le` (`RecoveryRetry.lean`). Completeness of the
   retry, kept apart from hiding: the prover gives up with probability at most `s ^ c`, where
   `s` bounds the failure of one simulated attempt and is an input.

Then three checks of the statements:

- `RecoveryCompactMini.exists_mini_compact_successOnly_hvzk` and
  `Recovery.SourceMini.exists_source_mini_ideal_hvzk`: instances with no hypothesis left.
- `Schedule.stuck_prob_eq_zero_of_perfectHVZK`: the exact statement forces a prover that is
  never stuck, so "the clear values are defined and in range" is necessary and cannot be moved
  to completeness.
- `Recovery.attemptSimulator_eq`, `Recovery.publicGame_sim`: the simulators take no witness and
  no prover model.

What none of this says: that the Rust prover is such a prover, that `good` often passes, or
anything about hashes.

## 1. What is assembled

One prefix game and one prefix simulator serve both endpoints.

- The game is `Schedule.game M (replay P header) (schedule p)`, with the pins of a geometry
  `G` as `Pins := Fin G.pins → F128` and the committed vector `Recovery.Data p P.witnessWords`.
- The prefix simulator is `Recovery.simulatePrefix p (replay P header)`. Every simulator is
  built from `Schedule.publicGame`, the game with witness type `Empty`, so no simulator takes a
  prover model, a witness or the data (`publicGame_sim`, `attempt_sim_eq_simulatePrefix`,
  `attemptSimulator_eq`).

| Theorem | Statement | Form |
| --- | --- | --- |
| `recovery_ideal_hvzk_capstone` | endpoint 1: step list with the ideal opening | exact |
| `recovery_compact_lateChecked_hvzk_capstone` | one attempt, coins first, whole view | exact |
| `recovery_compact_successOnly_hvzk_capstone` | endpoint 2: retry, publish the first passing attempt; any geometry, placement, layout | exact |
| `recovery_placementS_successOnly_hvzk_capstone` | the same at `recoveryS` with `recoveryLayout` | exact |
| `recovery_compact_sampled_successOnly_hvzk_error_bound` | endpoint 2 with reduced-byte Pallas pads | `c * (pallasPadCount p * pallasError)` |
| `recovery_placementS_sampled_successOnly_hvzk_prob_le` | the same at the Recovery profile and geometry | `c * 2^-253` |

The real experiment of endpoint 2 is `publishedLaw`: up to `c` attempts on fresh coins, each
`attemptLaw` with `Interactive.stagedCheck good part`, split by `Interactive.lateFailed` after
`Interactive.coarsen`, published by `Retry.successOnly`. An attempt is
`Interactive.realCheckedLaw` for the game with the opening coins (`PrefixGame.withCoins`) and the
layout `opening = CompactS.layout D F piv blindSq (replay P header).query`.

## 2. Hypothesis ledger for endpoint 2

"Expected" is the author's expectation for Hinoki, not a result.

| Hypothesis | What it says | Who discharges it | Expected for Hinoki |
| --- | --- | --- | --- |
| `H : StepFacts P T C M (replay P header) ν Satisfies` | the trace-dual basis, the layout of the committed vector and of the mask words, the four clear-value facts (product-tree children, gate terminals, the two projections), the opening rounds, the weight of the opened bit, definedness and five range facts | `ClaimTables.TableFacts.stepFacts` gives it for `tableModel` (checked to compose: `recovery_compact_successOnly_hvzk_capstone D F piv ν' good H.stepFacts hall hgood part c` elaborates). `TableFacts` still assumes `RootHolds`, `GatesHold`, the public facts, the layout facts and rows 1–17 | True for the mathematics of the prover if the readings in `Replay.lean` are right. Not proved for a model of the Rust. Rows 1–17 enter only through `Compiled.root`, `leafConst`, `weightAt` and the fields `defined` and `*_fit` |
| `hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd` | every header value is the header of possible header coins | A choice of model: `HC := Hd`, `header := fun _ hc => hc`, a law with full support | True for an ideal header handle. It is there because `PrefixGame.Simulated` quantifies over all headers and `Schedule.Honest` over the possible ones. Removing it needs `Interactive` restated for possible headers |
| `F : CompactS.Frame F128 G Hd OC` (a parameter) | how `Disclosures.Coins` are read from the header and the opening coins; the binding points are a function of the header | `NovelCoins.lean` builds `Disclosures.Coins` from field elements. No `Frame` for the Recovery transcript exists | A definition to be checked against `pcs/beep/mod.rs:243-267` and `:740-995`. That the binding points are a hash of the root, the frame and the word count is not modelled |
| `ν' : PMF OC` (a parameter) | the law of the opening coins, independent of all other coins, the same in both worlds | the model of the honest verifier | True for public coins. Query grinding and work nonces are not modelled |
| `hgood` | on every completed simulated prefix and all possible opening coins, `good hd h (hd, pub, oc) = true` implies `GoodS' S (F.coins hd oc) (D.extend (query pub))` | a computable checker with a soundness proof (`GoodCheck.lean`, not on disk when this was written; `NovelGood.draft`) | Satisfiable for any `good` that is sound. `good := fun _ _ _ => false` satisfies it and makes the theorem empty, so the content is in how often `good` passes: `RESULTS-S.md`. `H0'` asks for more than the verifier checks today (`pcs/beep/mod.rs:839-841`); decision 2 on package 4 adopts it |
| `D : LayoutS.DataLayout S (DataIdx p P.witnessWords)` (a parameter) | every committed word sits in a lane-pad or block-pad block, injectively, with its copied pad | `recoveryLayout`, proved from `hwords` | see `hwords` |
| `hwords : dataWords p P.witnessWords ≤ 30720` (Recovery instance) | the committed vector starts at or after physical word `2048` | arithmetic on the key's counts | True for the upstream fixture: `30231` words, start `2537` (`recovery_dataStart`, with `29364` witness words obtained by subtracting `867`). Zakura's own count is open (`notes/placement-s-impact.md`) |
| `hp : p = Profile.recovery [2,3,4,5,3] slackBits` (sampled form) | the profile | `notes/schedule.md` | The split of the gate groups is a guess, and `columnBits = 58` is inferred from a fixture |
| `piv`, `c`, `part` (parameters) | the pivots of the pin solve, the cap, what a failed attempt has shown | free | A bad `piv` makes the pin solve fail on both sides. The theorem holds for every `part`, since a failed attempt is not published |

Discharged by proof, not a hypothesis:

- **The unit hypothesis of `CompactS`** (`hunit`). `replay_query_blindSq`: on every completed
  simulated prefix the query is `1` on the unit vector of `blindSq`, the square of the blind.
  This needed a fact that did not exist: a completed simulated schedule appended one record per
  label (`Schedule.simulate_done`, from `Kind.sim_done`). `Claim.replay_query_last` covers real
  runs from a satisfying witness only, and `hunit` speaks of simulated ones for every statement.
- **Coverage** from `GoodS'`: `LayoutS.coversS'`.
- **Soundness of the pin solve**: `CompactS.layout_sound`.

## 3. Identifications

Proved:

- `Recovery.Data p words` is `DataIdx p words → F128` by definition, with
  `DataIdx = Fin words ⊕ Fin maskWords ⊕ Fin lanes ⊕ Fin 2`.
- `flatIdx` is a bijection of `DataIdx` with `Fin (dataWords p words)` in the order witness
  words, mask words, trace seeds, blind, square of the blind (`flatIdx_witness`,
  `flatIdx_blindSq`).
- `recoveryLayout` is a `DataLayout recoveryS`: the word with flat index `i` is at the physical
  word `dataStart + i` (`recoveryLayout_pos`), and the square of the blind is at word `32767`
  (`recoveryLayout_pos_blindSq`).
- `recovery_dataWords`: the Recovery profile has `867` committed words besides the witness words.

Stated, not proved:

- That the Rust commits to the vector in the order of `flatIdx` (`pcs/mod.rs:198-200`,
  `:234-243`, `:254-270`) and at the end of the physical words (`compact_mask.rs:79-93`).
- That the flat index `j + 16 j' + 128 B` of `RecoveryS.recoveryPos` is the position of a word in
  the two levels of lanes of the Rust.
- That the placement S is the pad placement. At the pinned revision the witness masking places the
  pads by a seed (`compact_mask.rs:27-77`). Placement S is adopted for a future revision.
- That the prover of the Rust is `attemptLaw` for some `ProverModel`, with compact pads uniform
  on `recoveryS.PadIdx → F128`.
- The order of the offsets inside the mask words (`Claim.maskWordsOf`, see `Replay.lean`).

## 4. What did not compose, and how it was resolved

1. **`Simulated` versus `Honest`.** `CompactS` takes `PrefixGame.Simulated`, for all headers. The
   step-list capstones prove `PerfectHVZK` of the ideal game and never state `Simulated`.
   `Schedule.simulated` does, under `hall`. Resolved by `simulated_of_stepFacts` with `hall` as a
   named hypothesis.
2. **The unit hypothesis on simulated runs.** See section 2. New lemmas, no hypothesis.
3. **Two structures named `DataLayout`.** `Claim.DataLayout` is a proposition about `M.data` and
   sits inside `StepFacts`. `LayoutS.DataLayout` places an index type in a placement. They do
   not interact: the first says what the vector is, the second where it sits.
4. **The simulator took the prover's game.** `Interactive.simulator G …` has the whole game as an
   argument. Resolved with `Schedule.publicGame` and `attemptSimulator_eq`, which holds by
   definition.
5. **The sampling term was stated for the ideal game only.** `realCheckedLaw_error_bound` is the
   same lemma for the compact game.
6. **The miniatures.** `Level0Toy` holds `8` data words and the smallest committed vector with
   `StepFacts` has `148`. Resolved by a new placement, section 5.

Nothing needed a change to an existing file.

## 5. Non-vacuity

`RecoveryCompactMini.exists_mini_compact_successOnly_hvzk` has no hypothesis. It instantiates
`recovery_compact_successOnly_hvzk_capstone` with:

- `StepFacts` from `Mini.stepFacts` (the 23-step profile of `ClaimMini`, basis from
  `Checks.exists_dualBasis`);
- `hall` from the constant header `()`;
- `hgood` from `mini_goodS'`, which proves `GoodS'` for the coins of `Level0Toy` on a geometry
  with `27` final words (`4` cube, `4` home, `19` block-pad blocks, `152` data words);
- `miniSolve_isSome`: the pin solve succeeds, since the pin map is the identity on the pivots;
- `mini_attempt_passes`: no attempt of the simulator fails, so the published view is the first
  attempt.

Limits: those of `ClaimMiniSteps` and `Level0Toy`. The check never fails, so the retry and
`part` are not exercised. `mini_h0` to `mini_h4` repeat the proofs of `Level0Toy` with another
block map. They could be shared if `Level0Toy` took the numbers of home and block-pad blocks as
parameters.

## 6. What stands between this and `compact_hvzk_error_bound`

The plan words the endpoint as: for every event in the interactive algebraic view, an absolute
probability gap of at most `εpin + εjoint`, with opaque tree handles and ideal private coins. Its
privacy budget asks for all visible attempts and aborts.

1. **The view.** Endpoint 2 bounds the publication of the first passing attempt. For a prover
   that interleaves messages and coins, a view with a failed attempt is not covered: the rows
   sent before the failing coin are covered only if the coins so far extend to good ones
   (`StagedWholeView.draft`). The whole view is covered for the coins-first order
   (`recovery_compact_lateChecked_hvzk_capstone`), which is not the order of the Rust.
2. **`εjoint` is zero by hypothesis, not bounded.** `hgood` turns the joint term into a public
   check. The probability that `good` fails is a completeness term and is not bounded in Lean.
   `GoodS'` is not proved for any coins at `recoveryS`. Gate 1 measures the rejection rate.
3. **`εpin` is zero in the same way.** A failed pin solve is a public stop in both worlds. Its
   probability is not bounded, and no pivots `piv` are given for Recovery. Section 11 has the
   exact expression and a conditional bound.
4. **Coins first versus interleaved.** The game draws every coin before a message. For a passing
   attempt and an honest verifier the two orders give the same view; `Rounds.lean` is to prove
   that. It is not used here.
5. **Opaque tree handles.** The header is a value from public coins. The two trees, their
   openings and the proof of work are not in the view (`LeavesTrees`, `FiatShamirTrees`, `Work`).
6. **Concrete coins.** No `Frame` and no law `ν'` for the Recovery transcript. The binding points
   as a hash of the root are not modelled.
7. **The prover.** `StepFacts` is not derived for a model of the Rust prover, rows 1–17 are
   abstract, and three profile entries are not determined. Section 8 replaces `StepFacts` by a
   relation for provers given by tables; the claim that the Rust prover is one remains.
8. **The retry cap in the bound.** The sampled form costs `c * 2^-253`, one term per attempt.
   The plan's budget is per proof.
9. **Fiat–Shamir.** Nothing here is in the random-oracle model. The discarded attempts of a
   hashed prover have made oracle queries (`FiatShamirForget`, `FiatShamirBridge`).

## 7. For the census, first pass

Integrated by the orchestrator: both modules are imported and all 46 lines are pinned. The
lines are in `TrustBoundary.lean`.

## 8. The ledger after the second pass

Endpoint: `recovery_source_compact_successOnly_hvzk_capstone`, and its sampled forms.

| Before (section 2) | After |
| --- | --- |
| `H : StepFacts …`, 18 fields, of which 13 are about the reachable states of the clear prover | gone as a hypothesis. Replaced by `K : PublicFacts P Src` and by the relation `Source.Relation`, which is the relation of the theorem and not a hypothesis |
| `hall` | unchanged |
| `F`, `ν'`, `piv` (parameters) | unchanged |
| `hgood` | unchanged |
| `D` (parameter), `hwords`, `hp` at Recovery | unchanged |

`PublicFacts P Src`, field by field. None mentions a prover, a witness or a law.

| Field | Says | Kind | Status |
| --- | --- | --- | --- |
| `basis` | `P.dual` is a trace-dual basis of `P.basis` for `P.coord`, and `rho` has trace one | public parameters | exists by `Checks.exists_dualBasis`. For the basis of the Rust it is `RustBasis.dualBasis` (since 2027-01-01) |
| `packing` | `P.packingLog ≤ p.logBits` | counts | `7 ≤ 22` for Recovery, with `128` lanes |
| `agrees` | the two constants of the replay are those of the two forms | public | holds by definition for `Source.compiled` |
| `weight_at` | the weight of the opened bit is entry zero of the folded weight table | public | holds by definition for `Source.compiled` |
| `leaves_below` | every leaf reads a bit below `2 ^ logBits` | public | a property of the `Source`; decidable for a concrete one |
| `circuit_shape` | the products of the circuit fit the rounds, and each has a gate | public | as above |

The fields of `TableFacts`, and where each went.

| Field of `TableFacts` | Kind | After |
| --- | --- | --- |
| `basis`, `packing`, `agrees`, `weight_at`, `leaves_below`, `circuit_shape` | public data | `PublicFacts` |
| `data`, `masks`, `words`, `tree_words` | layout of the committed vector | proved for `Base.committed` and `Base.model` (`Base.dataLayout`, `masksLayout`, `wordsFixed`, `treeWordsFixed`). They are now part of the claim that a prover has the shape of a `Base`: its witness words read the draws of rows 1 to 17 only, its mask words are the draws by position, and its vector ends with the seeds, the blind and its square |
| `gates` | relation | proved from `Source.GateRel` (`gatesHold_of_gateRel`) |
| `root` | relation, and rows 14 to 17 | proved from `Source.RootRel` (`rootTable_of_rootRel`, `rootHolds_of_rootTable`). See below for Hinoki |
| `defined`, `columns_fit`, `folds_fit`, `pallas_quotient_fits`, `fingerprint_quotients_fit`, `coordinate_quotients_fit` | rows 1 to 17 | hold by the type of `Base.clear`: every value is defined and each integer is in `Fin (2 ^ width)`. Section 10 says what this claims of the Rust |

What is now a claim outside Lean, in place of `StepFacts`:

- **Shape.** The prover is `tableModel P B.committed Src B.model` for a `Source` and a `Base` of
  Hinoki. Neither is defined. This holds the readings of `Replay.lean`, `ClaimTables.lean`
  and section 10.
- **`RootRel` is too strong for Hinoki.** It asks the identity of the root on every log. The
  root of Hinoki reads the masked quotients of rows 14 to 17 from the log, so the identity
  holds on honest logs only. For Hinoki the endpoint to use is `PublicFacts.tableFacts_of_rootTable`
  with `RootTable` on the reachable states as a hypothesis, and `Source.GateRel` from the
  relation. `RootTable` is then the one remaining hypothesis about the prover, and proving it
  needs a model of rows 14 to 17: that the announced integers are those of the committed bits.
  `Source.RootRel` is right for a source whose root and leaves read the statement, as in
  `RecoverySourceMini`.

## 9. The table model: what composed

- `recovery_tables_compact_successOnly_hvzk_capstone` and
  `recovery_tables_compact_sampled_successOnly_hvzk_error_bound`: the endpoints for
  `tableModel P C Src M₀` from `TableFacts`, by `TableFacts.stepFacts`. No change was needed.
- `recovery_source_ideal_hvzk_capstone` is for pins of any finite type, so that
  `RecoverySourceMini` instantiates the theorem itself. `recovery_ideal_hvzk_capstone` of the
  first pass is stated for the pins of a geometry.
- Non-vacuity: `Recovery.SourceMini.exists_source_mini_ideal_hvzk`. The relation is satisfiable
  there (`relation_of_sat`, `TablesMini.sat_exists`). The compact endpoint for a source is not
  instantiated: the vector of `TablesMini.profile` has `164` words and `miniS` holds `152`.

## 10. Rows 1 to 17

The five range fields and `defined` are about the clear values of rows 1 to 17. Three things
are established.

**They are necessary.** The game stops with `Stop.stuck` when a clear value is undefined or out
of range. The simulator never stops with `Stop.stuck` (`Schedule.simulate_abort`). So perfect
HVZK with this simulator implies that the prover is stuck with probability zero
(`Schedule.stuck_prob_eq_zero_of_perfectHVZK`). The hiding theorem cannot be restated with a
public stop in their place: whether a clear value is in range is a function of the secret, and
a stop that depends on it is not simulated. What is public is the range check on the masked
integer, which the Rust performs (`fp64_bit_sumcheck.rs:155-160`, `pcs/bitz/mod.rs:265`,
`:515-517`, `pcs/mod.rs:521-523`). `Replay.rule` does not perform this check: it gives no reason
to abort at any step. The only stops of the verifier in the model are a zero challenge of a
sacrificed product and a nonzero trace in trace packing. A masked integer is in range by its
type, `BitVec (w i)` (`Xor.Words`), so the check has no counterpart in the model.
(corrected after the second review, 2026-12-24)

**For a `Base` they hold by type.** `Kind.Bounded` gives each integer the type
`Fin (2 ^ width)`, and `Base.clear` is total.

**What they claim of the Rust**, row by row, as read at the cited lines. Nothing here is proved.

| Field | Clear value | Why it is in range | Kind |
| --- | --- | --- | --- |
| `columns_fit` | a column sum of limb values times digits (`fp64_bit_sumcheck.rs:138-148`) | `column_bits` is the bit length of `words.len() * LIMB_MASK ^ 2` (`:111-112`), a bound on every sum for every witness | worst-case bound from the key. Lean's `columnBits = 58` is inferred from a fixture and not computed |
| `folds_fit` | a sum over the rows of 64-bit weights (`pcs/bitz/integer_folds.rs:127`) | `fold_bits = 64 + log_rows` (`pcs/bitz/mod.rs:112-113`) | worst-case bound from the key |
| `pallas_quotient_fits` | the quotient of the lifted Pallas equation (`pcs/bitz/mod.rs:358-367`) | `Sum::quotient` searches up to the number of terms and returns nothing unless the equation is exact (`prime_fingerprints.rs:206-223`) | the equation is the relation. The bound needs the number of terms below `2 ^ 24` |
| `fingerprint_quotients_fit`, `coordinate_quotients_fit` | `sum / modulus` of a congruence (`pcs/bitz/mod.rs:271-292`) | the prover stops unless `sum % modulus = target`, and the quotient is bounded by the terms | the congruence is the relation, for every sampled prime. The bound by the term count (`:559-561`) was not checked here |
| `defined` | every clear value exists | the checks above, and the terminal check of the 64-bit sumcheck (`sumcheck.rs:257-259`) | completeness of the relation on the witness |

So, if the readings are right, each is a consequence of the relation and of counts of the key,
and none is an abort with positive probability for a valid witness. Remaining statements:
`2 ^ columnBits` and `2 ^ foldBits` bound the sums for the counts of the key; the quotients are
below `2 ^ 24`; a valid witness satisfies the three integer equations. A model of rows 1 to 17
that proves them needs the limb and digit tables of the bridge and the terms of the
congruences, which no file has.

## 11. Completeness of the retry

Kept apart from hiding, in `RecoveryRetry.lean`.

- An attempt fails when its pin solve returns nothing or its check is false after a completed
  step list. A public stop of the step list is published and is not a failure.
- `attemptFailProb x` is the failure probability of one simulated attempt, a function of the
  statement and of public data. `attemptFailProb_eq`: it is `pinFailProb + checkFailProb`,
  exactly, since the two events are disjoint.
- `retrySimulator_exhaustion`: the retrying simulator publishes nothing with probability
  `attemptFailProb x ^ c`. `recovery_compact_exhaustion_eq`: so does the retrying prover, for a
  satisfying witness, under `H`, `hall`, `hgood`.
- `recovery_compact_exhaustion_prob_le`, `recovery_compact_exhaustion_split_prob_le`: at most
  `s ^ c`, and `(s₁ + s₂) ^ c`, with the bounds as inputs.
- `recovery_pinFailure_eq`: `pinFailProb` is the probability over the header coins that the
  determinant of the pin map on the pivots is zero.
- `recovery_pinFailure_prob_le`: at most `d / 2 ^ 128` if the determinant is a nonzero polynomial
  of total degree at most `d` in binding points that are uniform.

Open: the three hypotheses of the last theorem for Recovery (no frame, no pivots, no
polynomial; the binding points are a hash), and any bound on `checkFailProb` (measured in
`RESULTS-S.md`, not proved). `RecoveryRetryMini.mini_exhaustion_eq_zero` is an
instance with every hypothesis proved and the bound zero.

## 12. For the census, second pass

Imports:

```
public import PQZcash.Hinoki.ZK.RecoverySource
public import PQZcash.Hinoki.ZK.RecoverySourceMini
public import PQZcash.Hinoki.ZK.RecoveryRetry
public import PQZcash.Hinoki.ZK.RecoveryRetryMini
```

Endpoint-named declarations, all of which must be pinned:

```
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_tables_compact_successOnly_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_tables_compact_sampled_successOnly_hvzk_error_bound
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_source_ideal_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_source_compact_successOnly_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_source_compact_sampled_successOnly_hvzk_error_bound
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_source_placementS_sampled_successOnly_hvzk_prob_le
assert_axioms PQZcash.Hinoki.ZK.uniform_vanishing_prob_le
assert_axioms PQZcash.Hinoki.ZK.Retry.successOnly_exhaustion_prob_le
assert_axioms PQZcash.Hinoki.ZK.Recovery.retrySimulator_exhaustion_prob_le
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_pinFailure_prob_le
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_compact_exhaustion_prob_le
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_compact_exhaustion_split_prob_le
```

Supporting theorems:

```
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.Bounded.clear_lt
assert_axioms PQZcash.Hinoki.ZK.Result.mapAbort_eq_abort
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.sim_abort
assert_axioms PQZcash.Hinoki.ZK.Schedule.simulate_abort
assert_axioms PQZcash.Hinoki.ZK.Schedule.stuck_prob_eq_zero_of_perfectHVZK
assert_axioms PQZcash.Hinoki.ZK.Recovery.beforeTrees_of_treeStep
assert_axioms PQZcash.Hinoki.ZK.Recovery.beforeTrees_of_late
assert_axioms PQZcash.Hinoki.ZK.Recovery.earlyPads_concat
assert_axioms PQZcash.Hinoki.ZK.Recovery.Base.masksLayout
assert_axioms PQZcash.Hinoki.ZK.Recovery.Base.wordsFixed
assert_axioms PQZcash.Hinoki.ZK.Recovery.Base.treeWordsFixed
assert_axioms PQZcash.Hinoki.ZK.Recovery.Base.dataLayout
assert_axioms PQZcash.Hinoki.ZK.Recovery.gatesHold_of_gateRel
assert_axioms PQZcash.Hinoki.ZK.Recovery.rootTable_of_rootRel
assert_axioms PQZcash.Hinoki.ZK.Recovery.publicFacts_compiled
assert_axioms PQZcash.Hinoki.ZK.Recovery.PublicFacts.tableFacts_of_rootTable
assert_axioms PQZcash.Hinoki.ZK.Recovery.PublicFacts.tableFacts
assert_axioms PQZcash.Hinoki.ZK.Recovery.SourceMini.relation_of_sat
assert_axioms PQZcash.Hinoki.ZK.Recovery.SourceMini.publicFacts
assert_axioms PQZcash.Hinoki.ZK.Recovery.SourceMini.exists_source_mini_ideal_hvzk
assert_axioms PQZcash.Hinoki.ZK.Retry.abortProb_map_splitBy
assert_axioms PQZcash.Hinoki.ZK.Interactive.lateFailed_eq
assert_axioms PQZcash.Hinoki.ZK.Interactive.simulator_noPins
assert_axioms PQZcash.Hinoki.ZK.Interactive.attemptFail_eq
assert_axioms PQZcash.Hinoki.ZK.Recovery.retrySimulator_exhaustion
assert_axioms PQZcash.Hinoki.ZK.Recovery.attemptFailProb_eq
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_pinFailure_eq
assert_axioms PQZcash.Hinoki.ZK.Recovery.recovery_compact_exhaustion_eq
assert_axioms PQZcash.Hinoki.ZK.RecoveryCompactMini.mini_attemptFailProb
assert_axioms PQZcash.Hinoki.ZK.RecoveryCompactMini.mini_exhaustion_eq_zero
```

Computable definitions. `+choice` is required where shown and rejected elsewhere:

```
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Bounded
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Bounded.clear
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Bounded.zero
assert_computable PQZcash.Hinoki.ZK.Recovery.beforeTrees
assert_computable PQZcash.Hinoki.ZK.Interactive.checkFailed
assert_computable PQZcash.Hinoki.ZK.Recovery.earlyPads +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.Base.committed +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.Base.lastData +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.Base.model +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.SourceMini.miniBase +choice
```

`mini_attemptFailProb` and `mini_exhaustion_eq_zero` are in `RecoveryRetryMini.lean`, in the
namespace `RecoveryCompactMini`. These 52 lines were elaborated together with
`PQZcash.TrustBoundary` and `assert_endpoint_census` in a scratch file, and passed.

## 13. Rows 11 and 14 to 17 after the fifth pass

Files: `LaneForest.lean`, `MaskedLanes.lean`, `RecoveryBase.lean`, `RootRows.lean`,
`RootRowsMini.lean`. Sections 0 to 12 are unchanged, and where they say "closed by typing" or
"`RootTable` is a hypothesis", this section says what replaces it for the prover
`tableModel P H.committed Src (H.model P)`. The endpoints of section 1 for a `Base` remain.

### What moved

| Item of sections 8 to 10 | Before | Now |
| --- | --- | --- |
| `columns_fit`, `folds_fit`, three quotient fits | true by the type of `Base.clear` | theorems from `Rows.Shape`: total weights and term counts of public terms |
| "the quotient bound by term count was not checked" | open | `Cong.quotient_le`; Recovery counts `38058`, `38082`, `14122`, all `< 2^24` (`recovery_widths`) |
| `defined` for rows 11, 14 | by typing | by definition: a weighted sum of bits is total |
| `defined` for rows 15 to 17 | by typing | `quotients … = some _` iff the congruences hold; from `Rows.Incoming` |
| `RootTable` | hypothesis of `tableFacts_of_rootTable` | `Forest.rootTable`, for the fold lanes and the fingerprint lanes |
| never stuck | remark on `stuck_prob_eq_zero_of_perfectHVZK` | `Rows.ready` (rows 1 to 17, each reachable state) and `recovery_rows_never_stuck` |

### Ledger of `recovery_rows_ideal_hvzk_capstone`

| Hypothesis | About | Status |
| --- | --- | --- |
| `K : PublicFacts P Src` | public data | as section 8; `leaves_below` follows from `Forest.Sized` by `Forest.leaves_below` |
| `hleaves`, `hroot` | public data: the leaves and the root are those of `Forest` | definitions; agreement with BZ:508-596 is by reading |
| `S : H.Shape`, `Z : F.Sized H` | public bounds | proved at the miniature; for Recovery they are the numbers above, by reading of BZ:78-88 |
| `L : F.Layout P H` | the prover's packing of pad bits into witness words | model of the prover; proved at the miniature |
| `hgates` | the relation | as before |
| `hin : Rows.Incoming` | reachable states | assumed: three congruences, and rows 1 to 10, 12, 13 defined. Used for `defined` only |

So the hypotheses about the prover are not none. What is left is `Rows.Incoming` and the two
coordinate lanes.

### What is still not modelled

1. The two coordinate lanes of the leaf table, because `tstep` gives the leaves the log before
   the record of row 17. `Forest.root_after` is proved and waits for the change of
   `RootRecord.draft`. Until then the endpoints are for a leaf table without these lanes.
2. The three congruences on reachable states (`RowsIncoming.draft`): the fingerprint
   congruences from the Pallas congruence (integer arithmetic only), the coordinate congruences
   from the rounds of the 64-bit sumcheck, the Pallas congruence from rows 2 to 11.
3. Rows 1 to 10, 12, 13 as functions (`Rows.other`).
4. `columnTerms`, `foldTerms`, the congruences and the placement `Forest` for the Recovery key.
   `Forest.Layout` for the Rust packing (BZ:508-534, pad region from `first_bit`).

### Non-vacuity

`RowsMini.exists_rows_mini_ideal_hvzk`: every hypothesis of the ledger is proved for an instance
with a fold, a mask that changes the sent value, quotients that are one on some runs, and
congruences whose targets read the log. It is at the ideal opening. The gates are empty there;
`TablesMini` covers them.

### For the census

`rows-census.draft`: five imports, 89 `assert_axioms` and 57 `assert_computable` lines,
elaborated in a scratch file with `leap lean`. Endpoint names:
`recovery_rows_ideal_hvzk_capstone`, `recovery_rows_compact_successOnly_hvzk_capstone`.

## 14. ROM endpoint

Files: `PrefixRoundsS.lean`, `PlacementSColumns.lean`, `Blake3TreesBridge.lean`, `RecoveryRom.lean`.
The endpoint is `Recovery.recovery_rom_successOnly_finite_security`: for every pair of
`Source.Relation Src P B`, the designed hashed prover in a two-tree format over BLAKE3, which stops
an attempt in public and retries up to `c` times, is within
`blake3TreesBound h₁ h₂ (nh + np + (G.lanes₀ + 1)) (G.lanes₁ + 4) c q₁ q₃ 0` of
`fsTreesSimGame` on a law that does not depend on the witness (`romLayout_simLaw_model`). The
interactive error is zero by the choice of the model: the coins are decoded uniform challenges
and the pads are exactly uniform. The sampling, secret and pin terms of the plan are absent from
the model, not proved zero. The statement is for one pair fixed in advance and one published
proof, and the bound is not evaluated numerically.
(corrected after the second review, 2026-12-24)

Three statements are kept apart:

* hiding given the check: `recovery_rounds_successOnly_hvzk_error_bound`, one attempt, exact;
* ROM zero knowledge: `recovery_rom_successOnly_finite_security`;
* completeness of the retry policy: not stated. Nothing bounds the probability that an attempt
  fails.

### What was a hypothesis of `recovery_placementS_rounds_fiatShamir_trees_forget_error_bound`

| Hypothesis | Now |
| --- | --- |
| `Pr : PrefixRounds` | built: `Schedule.prefixRounds`, for every schedule. `chunk_take`, `chunk_of_run_done`, `run_done_events`, `decTape_close` |
| `εh`, `εv` | zero, for the laws `Decoder.laws` of the decoded challenges (`blockLaws`). For uniform coins the cost is `tapeErr` (`RomEndpoint.draft` item 4) |
| `H : StepFacts` | proved from `K : PublicFacts P Src` and the relation, as in section 8 |
| `hall` | stated for the decoding: every header is the header of some challenges |
| `hgood` | proved: `Decoder.goodS'_of_good`, from `goodCheck` |
| `hF`, `hstop` | proved: `groupFrame`, `stopOn`, `goodWith` with `zeroBad` |
| a stop of the step list | a public stop of the rounds: `Chunk.halted`, `flagHalt`, `DecodedLayout.withHalt`, `placementS_flagHalt` |
| `A`, `hread` | `blake3Reading₂` in `romReading`. The test is "the view opens a position" (`nonempty_openedOf_iff`, needs `0 < G.queries₀`) |
| `rows₁`, `rows₂`, `hrows` | `CompactS.rows₁`, `rows₂` for a `ColumnCode`; `placementS_rows`, `sourceLayout_rows` |
| `henc`, `hT₁`, `hT₂`, `hprogB`, `hprog₁`, `hdiscard` | proved for BLAKE3 in `Blake3Trees.lean`; the bound is `blake3TreesBound` |
| the simulator | `sourceLayout_simLaw`: `attemptSimulator`, `doneView`, `Rounds.resample`. `romLayout_simLaw_model`: the same for every prover model |

### Ledger of `recovery_rom_successOnly_finite_security`

| Hypothesis | About | Status |
| --- | --- | --- |
| `K : PublicFacts P Src` | public data | as section 8 |
| `hw : Src.Relation P B x w` | the relation, which includes `Source.RootRel`: the root identity for every log and pad list | the statement is for its pairs. Hinoki's own root as modelled so far reads the log and does not satisfy `RootRel` (by reading). The rows track (`RootRows.lean`), which removes it, is not yet wired to this endpoint (corrected after the second review, 2026-12-24) |
| `E : Decoder` | public: how coins are read from 64-byte challenges; `recH_header` is its one law | a parameter. It is not the decoding of the Rust for the groups of the opening: see item 2 below (corrected after the second review, 2026-12-24) |
| `hall` | public: `header x ∘ E.decH` is onto | assumed |
| `Kc : ColumnCode`, `Rd : ColumnReader Kc E.frame _` | public: the code of the columns, and a reader of the opened columns from the later rows | `ColumnReader.ofReads` proves that a reader exists when `Kc.Reads E.frame`, by choice. A reader by slices is not built. `Kc.Reads` for the code of the Rust is by reading |
| `hq : 0 < G.queries₀` | the geometry | assumed; it holds of `Geometry.recovery` |
| `hser` | the encoding of a message is shorter than `2 ^ 64` bytes | assumed |
| `hpre`, `hpost` | the budgets of the observer | inputs |
| the prover is `tableModel` with the placement S | the designed prover | not the pinned Rust: see "The real game and the Rust" (corrected after the second review, 2026-12-24) |

### The real game and the Rust

The model is the designed prover: the placement S, the public `goodCheck` with a reject of zero
coins, a pin solve and a capped retry loop. The Rust at `aebabca8` is the earlier prover with a
seeded witness masking (`pcs/beep/compact_mask.rs:26-93`). It has no `goodCheck` and no pin solve,
rejects only a zero first fold challenge (`pcs/beep/mod.rs:839-841`), and makes one attempt. The
theorem is not a statement about that Rust. (corrected after the second review, 2026-12-24)

1. At a stop of a rule of the step list the Rust returns an error (`proof/prover.rs:68-76`).
   The prover of the theorem stops the attempt in public and retries. A stop of trace packing at
   its first rule is seen after the second coin of that step.
2. All coins of a group of the opening are read from one challenge. The Rust draws them one
   field element at a time. The step list has `cnt c` challenges for a coin of code `c`, so
   there the order of the Rust is available. At `Geometry.recovery` the group of the level switch
   holds at least 40 elements of `F128`, or 5120 bits, and one challenge has 512. So the decoded
   coins of that group are not those of the Rust, for any `Decoder`.
   (corrected after the second review, 2026-12-24)
3. The columns of level 0 are opened in the final response. The Rust opens them inside the loop of
   level 1 (`pcs/beep/mod.rs:913-932`).
4. The level-1 positions count as opened only for the split at the second commitment. A
   response that is not a view opens the first leaf: this does not occur for the prover or the
   simulator.
5. No proof of work. Classical random oracle. Two trees with independent uniform salts.
6. One transcript chain. The Rust uses separate chains with their own domains: the circuit, the
   reduction, the ring switch, the witness binding and the opening (`transcript/mod.rs:29`,
   `pcs/mod.rs:33`, `:373`, `pcs/beep/mod.rs:251`, `:574`).
   (corrected after the second review, 2026-12-24)

### Not done

The miniature (item 6 of the task). A computable reader. The flag as a function of the
transcript. See `RomEndpoint.draft`.

### For the census

`rom-census.draft`: the scratch census, elaborated with `leap lean`. Imports
`PQZcash.Hinoki.ZK.RecoveryRom`, which imports the other three files. Endpoint names:
`blake3_rounds_fiatShamir_trees_forget_error_bound`,
`Recovery.recovery_rounds_successOnly_hvzk_error_bound`,
`Recovery.recovery_rom_successOnly_finite_security`. `RecoveryRom.lean` derives
`DecidableEq Label`.

## 15. Rows 11 to 17 after the sixth pass

Files: `FingerprintRows.lean`, `Fp64Sum.lean`, `Fp64Rows.lean`, `BridgeRows.lean`,
`RecoveryBridge.lean`, `BridgeRowsMini.lean`, `RecoveryRomRows.lean` (new), and the patch of
`RootRecord.draft` in `ClaimTables.lean`, `RecoverySource.lean`, `RootRows.lean`,
`RecoverySourceMini.lean`, `TablesMini.lean`, `RootRowsMini.lean`. Sections 13 and 14 stand,
except where this section says what replaces an item. The prover here is
`tableModel P (B.rows P).committed Src ((B.rows P).model P)` for a `Bridge B`
(`Fp64Rows.lean`): a `Rows` whose fingerprints, coordinate congruences, clear rounds of row 12
and clear folds of row 14 are definitions, not parameters.

### What moved

| Item of section 13 | Before | Now |
| --- | --- | --- |
| `Rows.Incoming.fingerprint` | assumed | `Rows.fingerprint_before`, from `Rows.FingerprintDerived` (true by `rfl` for `Bridge.rows`), `Rows.Shape`, `QuotientLayout` |
| `Rows.Incoming.coordinate` | assumed | `Bridge.coordinate_before`, from `Bridge.Public` and `Bridge.Layout`, by the invariant `Bridge.Inv` along `Reach` |
| `Rows.Incoming.other`, rows 12 and 13 | assumed | row 12 is `Bridge.roundClear` (total), rows 1, 6, 7, 10, 13 and the slack draw only (`Bridge.otherClear`) |
| `Rows.Incoming.other`, rows 2 to 5, 8, 9 | assumed | assumed: `Bridge.Incoming.other` |
| `Rows.Incoming.pallas` | assumed | assumed: `Bridge.Incoming.pallas` |
| the two coordinate lanes | no leaves in the endpoints | in the endpoints: `Forest.sourceLeaves`, `Forest.rootTable` |
| `Rows.Shape` | hypothesis | `Bridge.shape` from numbers of the key; `recovery_bridge_shape` at `Profile.recovery` |
| a ROM endpoint for the rows | none (`hw : Src.Relation P B x w` for a `Base`) | `recovery_rows_rom_successOnly_finite_security`, `recovery_bridge_rom_successOnly_finite_security`, with `hw : Satisfies x w` |

### The patch of the record of row 17: every statement changed

| Declaration | Before | After |
| --- | --- | --- |
| `tstep` (def), case `coordinateQuotients` | `leaf := S.leaves ctx seen` | `leaf := S.leaves ctx (seen ++ [⟨.coordinateQuotients, rec⟩])` |
| `RootTable` (def) | `∀ u pt`, leaves `S.leaves q.reg q.events` | `∀ v, M.clear .coordinateQuotients q t = some v → ∀ u pt`, leaves `S.leaves q.reg (q.events ++ [⟨.coordinateQuotients, (maskAll (encode v) u, pt)⟩])` |
| `Source.RootRel` (def) | `∀ ctx evs pads pt`, leaves `Src.leaves ctx evs` | `∀ ctx evs pads m pt`, leaves `Src.leaves ctx (evs ++ [⟨.coordinateQuotients, (m, pt)⟩])` |
| `Forest.rootTable`, `Forest.tableFacts`, `recovery_rows_ideal_hvzk_capstone`, `recovery_rows_never_stuck`, `recovery_rows_compact_successOnly_hvzk_capstone` | `hleaves : ∀ ctx evs, Src.leaves ctx evs = F.leaves H ctx evs none` | `hleaves : ∀ ctx evs, Src.leaves ctx evs = F.sourceLeaves H ctx evs` |

No other statement changed as text. `Source.Relation` and every theorem with a hypothesis
`Src.Relation P B x w` or `RootTable …` (among them `rootHolds_of_rootTable`,
`rootTable_of_rootRel`, `PublicFacts.tableFacts_of_rootTable`, the endpoints of
`RecoverySource`, `PrefixRoundsS`, `PlacementSColumns`, `RecoveryRom`) keep their text and change
in meaning through these three definitions. New: `reach_root_sent`, `Forest.lanes_root`,
`Forest.root_some`, `Forest.sourceLeaves` and its three lemmas. No pinned name changed.

### Ledger of `recovery_bridge_ideal_hvzk_capstone` and `recovery_bridge_rom_successOnly_finite_security`

| Hypothesis | About | Status |
| --- | --- | --- |
| `K : PublicFacts P Src`, `hleaves`, `hroot` | public data | as section 13; `hleaves` now with `Forest.sourceLeaves` |
| `KB : B.Public` | public numbers: `q ≤ 2^64`, `folds = 2·active`, `active ≤ 2^columnsLog`, `logBits = rowsLog + columnsLog`, column terms address the data columns | `recovery_bridge_public` at `Profile.recovery` with 44 data columns, conditional on the addresses of `columnTerms`; the 44 is by reading |
| `S : (B.rows P).Shape` | public bounds | `recovery_bridge_shape`, conditional on three bounds on the parameters `columnTerms` and `pallas` |
| `Z : F.Sized _`, `L : F.Layout P _` | lanes and the packing of quotient pads | hypotheses; proved only at `RootRowsMini` |
| `LB : B.Layout P`, `Q : QuotientLayout …` | the packing of the pads of rows 11, 12, 14 and of the quotients, and that the data columns hold no pad bit | hypotheses; the addresses are proved at the level of the invariant in `BridgeRowsMini`, not for a prover model |
| `hgates` | the relation | as before |
| `hin : B.Incoming …` | reachable states | assumed: the Pallas congruence before row 15, rows 2 to 5, 8, 9 defined |
| `hw : Satisfies x w` (ROM endpoint) | the witness | no root identity is asked: `RootTable` is `Forest.rootTable` |

### Review finding M1 (`notes/review2.md`)

`recovery_rom_successOnly_finite_security` takes `hw : Src.Relation P B x w`, which contains
`Source.RootRel`: the root identity for every log. After the patch it is asked for every log,
every draw, all masked quotients of row 17 and every point, with leaves that read the record of
row 17. That is still not satisfiable by a root that reads masked messages from the log, so
that endpoint stays an endpoint for sources whose root reads the statement.
`RecoveryRomRows.lean` repeats the argument of `RecoveryRom.lean` for any table model with
`TableFacts` (`recovery_model_rom_successOnly_finite_security`), and instantiates it at the
rows and at a bridge. There the root part is proved, from `hbasis`, `hleaves`, `hroot`, `Shape`,
`Sized`, `Layout`, with no hypothesis on reachable states; `Incoming` is used for
`TableFacts.defined` only. No instance has every hypothesis proved.

### Non-vacuity

* `RootRowsMini.exists_rows_mini_ideal_hvzk` is still proved with no hypothesis, now with the
  coordinate lanes reading the record of row 17.
* `BridgeRowsMini.mini_fingerprint_holds`: a fingerprint of a Pallas congruence whose quotient is
  one and is sent masked as zero.
* `BridgeRowsMini.mini_coordinates_hold`: both coordinate congruences for a bridge over
  `Fp64.Fq2` with one round, for all draws and challenges, from `Inv.columns`, `Inv.round`,
  `Inv.folds` and `Inv.equation`. `defect_single`: the pad of the round is in the public claim.
  This is not a run: `Bridge.Layout` and the endpoints are not instantiated
  (`BridgeLayoutMini.draft`).

### What is still not modelled

1. Rows 2 to 5, 8, 9 and the Pallas congruence before row 15 (`PallasRows.draft`).
2. `Bridge.columnTerms` (the digit tables) and `Bridge.pallas` are parameters.
3. `Bridge.Layout.data`: pads outside the data columns. Holds for a relation with binary-only
   bits; a relation whose pads lie in data columns is outside the model.
4. `Forest.Sized`, `Forest.Layout`, `Bridge.Layout`, `QuotientLayout` for the Recovery key.
   `RecoveryBridge.PadAddresses` states the addresses of `Layout::new` and that the regions do
   not overlap; it is not connected to a `Bridge`.
5. Primality and distinctness of the fingerprint moduli: not needed by any proof here.

### Comments that this pass made stale and could not edit

`TrustBoundary.lean` near lines 1160, 1367 and 1564 (the coordinate lanes "have no leaves"; the
rows track "is not wired to the ROM endpoint"), and the docstrings of `RecoveryRom.lean` near
lines 52, 258 and 448 that say the same.

### For the census

`bridge-census.draft`: seven imports, 122 `assert_axioms` and 85 `assert_computable`
lines (43 with `+choice`), elaborated in a scratch file with `leap lean`. Endpoint names:
`recovery_bridge_ideal_hvzk_capstone`, `recovery_bridge_compact_successOnly_hvzk_capstone`,
`recovery_model_rounds_successOnly_hvzk_error_bound`.

## 16. The ROM endpoint at a miniature (stream S40)

Files: `RankCheckComplete.lean`, `RecoveryRomMiniCheck.lean`, `RecoveryRomPass.lean`,
`RecoveryRomMini.lean`, `ColumnSlices.lean`, `ChunkHalted.lean`, `RecoveryRomRetry.lean`. None
changes a pinned file. Unproved statements: `RomMini.draft`. Census:
`rommini-census.draft`.

### The instance

`RecoveryRomMini.exists_mini_rom_successOnly_finite_security`: for every `k`, context, path
maps, cap `c` and observer with query budgets, there are a trace-dual basis and a pair `x`, `w`
such that the pair is in `Source.Relation`, the simulated law of one attempt is not the constant
`none`, and the conclusion of `recovery_rom_successOnly_finite_security` holds. No hypothesis is
left but the budgets. It is a consistency check of the hypotheses, at sizes that are not
Recovery's.

| Hypothesis of the endpoint | At the miniature |
|---|---|
| profile, `Source`, `Base` | `TablesMini.profile`, `TablesMini.source k`, `SourceMini.miniBase`; `164` committed words |
| `G`, `S`, `D` | `romG` (lanes 2 and 1, 31 final words, one query at each level, 4 pins), `romS` (6 cube, 4 home, 21 block-pad blocks), `romDataLayout` (`168` data words) |
| `piv` | `romPiv`, injective; `pivotMatrix = 1` for every header (`pivotMatrix_eq_one`) |
| `Decoder`, `hall` | `romDecoder`: one bit of a 64-byte block per coin; `romDecoder_hall` |
| `ColumnCode`, `ColumnReader` | `romCode` (two positions per level, no zero symbol), `romCode_reads`, `ColumnReader.ofSlices` |
| `ser`, `hser` | `romSer`, the empty encoding |
| `PublicFacts`, `hw` | `SourceMini.publicFacts`, `relation_of_sat` with `sat_exists` |
| `0 < queries₀` | `romG.queries₀ = 1` |

What the instance exercises:

* The check is `goodCheck` over `F128`. It is not evaluated. `rom_goodCheck` proves it `true`
  at `romCoins 1 y d r` for every `y ≠ 0` by dual vectors, through
  `RankCheck.indepCheck_keyed_of_dualFn`, a completeness lemma for the rank test
  (`RankCheckComplete.lean`: the test passes on linearly independent rows). `rom_goodCheck_x_zero`
  and `rom_goodCheck_y_zero` prove it `false`. So the check of the miniature can pass and can
  fail (`romDecoder_good_true`, `romDecoder_good_false`).
* The passing branch. `Recovery.romFailProb_lt_one` (`RecoveryRomPass.lean`): if the coins
  `coinOne` are possible, and for some header and opening challenges the pin solve succeeds and
  the check passes on every completed step list, then one simulated attempt keeps something
  with positive probability. It rests on `Schedule.simulate_isDone` and `Recovery.exists_simCoin`:
  the only rules of `Recovery.rule` that stop are the sacrifices, on a zero challenge.
  `mini_simLaw_ne_pure_none` is the instance. No value of the probability is proved.
* The pin solve never fails at the miniature (`mini_pinFailProb`).

### Findings about the endpoint

1. Nothing in the endpoint excludes parameters on which every attempt fails (review2 m2). The
   criterion above is the missing side condition. It is not a hypothesis of the endpoint.
2. `ser` is constrained by length only. The endpoint holds for the constant encoding. Hiding
   does not need an injective encoding. Binding would.
3. `ColumnCode` and `Kc.Reads` (review2 m6). A `ColumnReader` exists exactly when the queried symbols
   of the code are functions of the later rows, for every word. Its laws quantify over all
   words, so the reader cannot carry information about the witness, and the endpoint is sound
   without `Reads`. `Reads` is what ties the code to the opened positions of the frame. With it
   the reader is `ColumnReader.ofSlices`, which is computable, so the parameter `Rd` could be
   replaced by `hK : Kc.Reads E.frame`.
4. `DecidableEq S.PadIdx` is not found by instance search at a placement over a reducible
   geometry (`romG`, `miniG`): the instance of `CompactS.lean` is keyed on `G.lanes₀`. The
   miniature restates it.
5. Elaboration of the endpoint at an instance needs `(P := …)`: `P.witnessWords` does not
   unify from the type of `D`.

### The reader and the flag

* `ColumnReader.ofSlices` (`ColumnSlices.lean`): the reader of the opened columns by slices of the
  later rows, with no choice, for every code with `Reads`. `sliceColumn` and the definitions under
  it pass `assert_computable` with no flag. `ofSlices` and `romReader` need `+choice` for types
  and proof fields only. This removes `ColumnReader.ofReads` from the simulator of an instance.
* `Schedule.chunk_halted_eq` (`ChunkHalted.lean`): the flag `Chunk.halted` of the prover's
  chunk equals `haltedOf`, a function of the replay, the decoding, the public start state, the
  values of the chunks and the challenges. Conditional on `Kind.Timely` (each step that sends
  values has a challenge) and on `Ready` (the prover is not stuck). `romDecoder_timely` holds at
  the miniature. The statement for the game in rounds of the endpoint is not proved
  (`RomMini.draft` item 1).
* Not removed (review2 m1): `Rounds.resample` and `fibreLaw` are still a conditional law, and
  `romLayout` is still `noncomputable`.

### Completeness, kept apart from hiding

`RecoveryRomRetry.lean`:

* `romFailProb`: the probability that one simulated attempt keeps nothing. It has no witness.
  `doneFailProb_eq_split`: it is `pinFailProb + checkFailProb + stepStopProb`. The rate
  `attemptFailProb` of `RecoveryRetry.lean` omits `stepStopProb`, the public stop of the step
  list, so it is not the failure rate of the game in rounds.
* `recovery_rounds_attempt_fail_eq`: the real attempt fails with probability exactly
  `romFailProb`, for a pair of the relation.
* `recovery_rom_exhaustion_prob_le`, `recovery_rom_exhaustion_split_prob_le`: the hashed prover
  with `c` attempts gives no proof with probability at most
  `s ^ c + blake3TreesBound h₁ h₂ n₁ n₂ c q₁ 0 0`, with `s` a bound on `romFailProb`, or
  `s₁ + s₂ + s₃` for its three parts. The second term is there because the statement is derived
  from the endpoint.
* `recovery_rom_exhaustion_pins_prob_le`: the same with `s₁ = d / 2 ^ 128` from
  `recovery_pinFailure_prob_le`. Its hypotheses (uniform binding points, a nonzero determinant
  polynomial) are not proved for Recovery (review2 m3).
* `RecoveryRomMini.mini_rom_exhaustion_prob_le`: at the miniature, `(s₂ + s₃) ^ c + …`.

### Ledger of the ROM endpoint after this pass

| Item | State |
|---|---|
| Hypotheses jointly satisfiable | Proved at a miniature |
| Passing branch not empty | Proved at the miniature; a criterion in general; no rate |
| Check passes and fails | Proved at the miniature |
| Reader without choice | Proved (`ColumnReader.ofSlices`); the endpoint still takes `Rd` |
| Stop flag from the transcript | Proved for `chunk` under `Timely` and `Ready`; not at the endpoint |
| Completeness in the ROM | Proved with the failure rate as an input |
| Failure rate | Not bounded here; `GoodProb*.lean` bounds `checkFailProb`; `stepStopProb` is open |
| Simulated law as an algorithm | Open (`resample`, `romLayout`) |
| Uniform coins, the Rust opening order | Open (`RomEndpoint.draft` items 4, 6) |
| `Source.RootRel` for Hinoki's root | Open (review2 M1); another stream |

## 17. The simulator as an algorithm

Review finding m1 (`notes/review2.md`): the simulated game of the ROM endpoint ran on a law,
`DecodedLayout.simLaw`, defined by conditioning (`Rounds.resample` draws blocks uniformly in a
fibre of the decoding), and nothing showed that the law is that of an algorithm. Files:
`SimRun.lean`, `RecoveryRomRun.lean`, `RecoveryRomRunMini.lean`. Pinned names and statements
are unchanged. Census lines: `simrun-census.draft`. Unproved statements:
`SimRun.draft`.

### The function and its randomness

`Recovery.simAttempt E Why D piv x ρ` returns a view in rounds or `none`. Its arguments are the
decoder `E`, the data layout `D`, the pivots `piv`, the statement `x` and
`ρ : Recovery.SimRand S E`, a product of four parts:

1. `Fin (E.nh + E.np + G.groups) → C`: one challenge block for each round;
2. `Fin G.pins → F128`: the pins;
3. `Schedule.MsgTape (sorts Fp Fq2) (kind p) (schedule p)`: for each step of the step list, the
   values that the simulator sends. A mask step has `n` field elements, a xor step its words, a
   triple step two pairs of field elements, a trace step `n + 1` elements of `F128`, and a
   step that only draws coins has none (`Schedule.Kind.SimMsg`);
4. `S.PadIdx → F128`: the pads.

It decodes the blocks as the verifier does (`simCoins`: `E.decH`, `decTape`, `groupsOf`), zips
the values with the decoded verifier's tape (`Schedule.simTape`), runs `attemptSimRun`, keeps a
passing view (`doneView`) and lays it out next to the blocks (`simLift`). It takes no witness,
prover model, relation, law or `Fintype` instance.

### The law

`Recovery.romLayout_simLaw_eq_simAttempt`: for every prover model `M`, relation `Sat` and
statement `x`,

    (romLayout E D M piv Sat).simLaw x = (uniform (SimRand S E)).map (simAttempt E Why D piv x)

with no hypothesis. It covers `sourceLayout` and `modelLayout`, which are `romLayout`. The
proof has three parts.

* `DecodedLayout.simLaw_eq_blockFirst`, for any layout with decoded challenges: if the decoding
  is exact, the simulator's coins are fresh values zipped with the verifier's coins, and a kept
  simulated view records its coins, then drawing coins and resampling blocks in the fibre is
  drawing blocks and decoding (`Rounds.map_uniform_fibre`).
* `Schedule.simLaw_eq_map_simTape`: the simulator's tape of a step list is a uniform `MsgTape`
  zipped with the verifier's tape.
* `Schedule.simulate_done_recTape`: the log of a completed simulated run records the verifier's
  tape.

The decoding is exact because the laws of the coins of `romLayout` are `Decoder.laws`, the laws
of coins decoded from uniform blocks. This is the choice of model of section 14, not a new
fact.

### The game

`fsTreesRunGame F c sim pre post` draws `ρ : Fin c → R` uniformly, runs the observer's first
phase, runs the program `fsTreesSimProg F c sim ρ` and gives the observer the first kept
attempt. `fsTreesSimGame_map_uniform`: `fsTreesSimGame F c ((uniform R).map sim) = fsTreesRunGame
F c sim`, for every format with two trees. For Recovery, `sim` is `Recovery.romSimView`:
`simAttempt` read by `romReading`. `Recovery.romLayout_fsTreesSimGame_eq` is the equality of
the two simulated games of the endpoints.

The restated endpoints have the simulated game `fsTreesRunGame` on `romSimView`, the reader
`Recovery.romSlices` (`ColumnReader.ofSlices`, from `hK : Kc.Reads E.frame`, in place of the
parameter `Rd`), and the same bounds and other hypotheses:

* `recovery_rom_run_successOnly_finite_security`;
* `recovery_model_rom_run_successOnly_finite_security`;
* `recovery_bridge_rom_run_successOnly_finite_security`;
* `RecoveryRomMini.mini_rom_run_successOnly_finite_security` and
  `exists_mini_rom_run_successOnly_finite_security`, the latter with no hypothesis but the
  query budgets.

At the miniature, `mini_simAttempt_failBlocks` gives explicit blocks on which `simAttempt`
returns `none` for all pins, values and pads, and `mini_exists_simAttempt_isSome` says that it
returns a view on some randomness, which is not exhibited.

### What is pinned computable

All with `assert_computable`. `+choice` is needed wherever a type mentions `F128` or a Mathlib
`Fintype`. In each case `Classical.choice` is reached through proofs only: a walk of the value
cone of `Recovery.romSimProg` finds 315 project definitions, none `noncomputable`, none using
`Classical.choice` in data.

| Definition | Flag | Where choice enters |
|---|---|---|
| `Schedule.Kind.SimMsg`, `Kind.simZip`, `MsgTape`, `simTape` | none | |
| `Recovery.SimRand`, `simCoins`, `simMsg`, `simLift` | `+choice` | proof fields of `Field F128` and of `sorts`; `Fintype` proofs of index types |
| `Recovery.simAttempt` | `+choice` | the same, and proofs under `Matrix.det` of the pin solve |
| `Recovery.romSlices` | `+choice` | the two laws of `ColumnReader.ofSlices`; `CharP F128 2` |
| `Recovery.romSimView` | `+choice` | the law fields of `blake3Reading₂` |
| `fsTreesSimProg`, `Recovery.romSimProg` | `+choice` | proofs of the `Fintype` instances of the drawn digests and salts |
| `Kind.instFintypeSimMsg`, `MsgTape.instFintype` | `+choice` | proofs of Mathlib `Fintype` instances; used by the law only |

The census draft also pins the 200 definitions under `romSimProg` that were not pinned before.

### What remains a law

* `fsTreesRunGame` is a `PMF`. It holds the uniform draw of `Fin c → SimRand S E`, the observer
  and the semantics `ProgComp.run` of the oracle model.
* The draws inside `romSimProg` (`ProgComp.draw`) are uniform draws of leaf digests and salts.
  The program is data; its law is the semantics.
* The draw of `ρ` is not a step of a compiled program: `Fintype F128` is `noncomputable` on
  purpose, so `ProgComp.draw (Fin n → F128)` does not compile. This is not an obstacle to
  running the simulator, which would draw 128 bits for each element; the equality of that law
  with `uniform F128` is not stated (`SimRun.draft` item 3).
* Computable is not efficient. `pivotSolve` inverts by the adjugate, and no running time is
  bounded.
* The simulator is an algorithm relative to the public parameters `header`, `P`, `E`, `D`,
  `piv`, which are arbitrary functions in the general theorem.

### The stop

The stop of the real game is still the stop of `romLayout`: a failed pin solve or a rejected
opening challenge (`roundsHalt`, a function of the challenges), or the flag `Chunk.halted` that
the prover of the model sets. `recovery_rom_run_successOnly_finite_security_of_halt` gives the
endpoint for any `halt'` that agrees with it on the prover's transcripts (`hhalt`), with the
same bound. `hhalt` for the public replay `Schedule.haltedOf` is not proved: `Ready` is not
derived from the relation, `Kind.Timely` is a hypothesis on the decoder (it asks
`0 < E.cnt CoinCode.none`), and the reading of the transcript of `roundsProver` with its shift
by `E.nh` is not written (`SimRun.draft` item 1). The stop does not enter the simulated game.

### For another format

`simAttempt` returns a `Rounds.View` and reads no format. A format with a mid-protocol opening
changes `romSimView` (the reading) and the program of one attempt, not `simAttempt` or
`romLayout_simLaw_eq_simAttempt`. `fsTreesSimGame_map_uniform` is three rewrites that apply to
any game of the shape "draw `piLaw c fun _ => sim`, then run a program on each view".

### Ledger after this pass

| Item | State |
|---|---|
| Simulated law as an algorithm | Proved: `romLayout_simLaw_eq_simAttempt`, a function of explicit randomness |
| Simulator pinned computable | `simAttempt`, `romSimView`, `romSimProg` and their cone, `+choice` through proofs only |
| Reader without choice at the endpoint | Done: `romSlices` in the restated endpoints |
| Stop flag from the transcript at the endpoint | Conditional on `hhalt`; `hhalt` for `haltedOf` open |
| Draw of the randomness from bits | Open (`SimRun.draft` item 3) |
| Running time of the simulator | Not bounded |

## 18. Instances of the bridge endpoints

This is the section asked for as "16. Instances"; the numbers 16 and 17 were taken when it was
written. It is about four new files, `BridgeRunLayout.lean`, `BridgeRunMini.lean`,
`BridgeRunCompact.lean` and `BridgeRunRecovery.lean`. No existing file was changed. The files
are not imported by `PQZcash.lean` or `TrustBoundary.lean` yet; the census block is
`bridgerun-census.draft`.

Before this pass no bridge endpoint had an instance with every hypothesis proved: §15
"Non-vacuity" had the invariants at a miniature, not a run, and §15 "What is still not
modelled" item 4 said that `PadAddresses` was not connected to a `Bridge`.

### The generic step (`BridgeRunLayout.lean`)

A bridge whose committed bits follow `PadAddresses` has the four layouts. The file defines

* `PadAddresses.bridge`: the `Bridge` whose witness words pack the bits `runBits` — data bits
  below the first pad, then the pads of the folds, the column sums, the rounds, the Pallas pad
  words and the six quotients, at the addresses of `PadAddresses` — with `packWords` for a
  trace-dual basis. `PadAddresses.bridge_packed` proves `Bridge.Packed` for it.
* `PadAddresses.forest`: the placement of the seven trees, fold `i` at lane
  `(i / active) * 2 ^ columnsLog + i % active`, the congruences after `2 * 2 ^ columnsLog`.
* `Bridge.Packed.bridgeLayout`, `.quotientLayout`, `.forestLayout`, `.sized`: `Bridge.Layout`,
  `QuotientLayout`, `Forest.Layout` and `Forest.Sized` for a packed bridge that `Fits`.
* `Forest.source`, `Forest.compiled`: a source and replay data whose leaves and root are those
  of the forest by definition (`Forest.source_leaves`, `Forest.compiled_root`), with
  `Forest.compiled_publicFacts`.

`PadAddresses.Fits` is the numeric content: the counts of the profile agree with the
addresses, `foldBits ≤ 128`, `columnBits ≤ 64`, `quotientBits ≤ 64`, the data columns end
before the first pad (`data_le`), and the last quotient is a bit of the table (`end_le`).

### The run-level miniature (`BridgeRunMini.lean`)

`exists_bridge_run_mini_ideal_hvzk` has no hypothesis. It gives a basis for which the relation
has a pair, `recovery_bridge_ideal_hvzk_capstone` applies, and the real run completes with the
reply `true` with positive probability when the coins `coinOne` are possible
(`ideal_done_pos`; `exists_laws_coinOne` shows such laws exist).

| Hypothesis of the endpoint | At the instance |
|---|---|
| `K : PublicFacts` | `publicFacts`, from `Forest.compiled_publicFacts` |
| `KB : Bridge.Public` | `bridge_public`, from `recovery_bridge_public` |
| `hleaves`, `hroot` | by definition of `Forest.source`, `Forest.compiled` |
| `Sh : Rows.Shape` | `shape`, from `Bridge.shape` |
| `Z : Forest.Sized` | `sized` |
| `L : Forest.Layout` | `forestLayout` |
| `LB : Bridge.Layout` | `bridgeLayout` |
| `Q : QuotientLayout` | `quotientLayout` |
| `hgates : Source.GateRel` | `gateRel`: there is no gate |
| `hin : Bridge.Incoming` | `incoming`: see "degenerate" below |

Sizes: `2 ^ 14` committed bits in `2 ^ 3` columns of `2 ^ 11` rows, one data column, one column
sum of two bits, fourteen rounds over `Fp64.Fq2`, two folds of 75 bits, quotients of 12 bits;
addresses `⟨2048, 0, 2, 1, 14⟩`, so pads from bit 2048 to bit 6400; 50 witness words; the
committed vector has 539 words and the step list 197 steps.

What it exercises: the packing of pad bits into witness words and back; rows 11, 12, 14, 16 and
17 as functions of committed bits; the seven trees with distinct lanes (`forest_fold`,
`forest_fingerprint`, `forest_coordinate`); a mask that changes a sent value
(`masked_column_ne_clear`, `masked_quotient_ne_clear`); a nonzero quotient
(`quotient_eq_one`); a column sum that is not zero (`column_sum_eq`).

What is degenerate in it:

* The Pallas congruence is `BridgeMini.pallasCong`, `3 b₀ + 4 b₁ ≡ 2 (mod 5)`, on two data
  bits, and the relation `Sat` is that it holds. So `Bridge.Incoming.pallas` holds because the
  relation says so, and the only pair is `((), (true, true))`. Rows 2 to 5, 8 and 9 have the
  clear value zero, so their definedness is trivial. The Pallas rows are the business of
  `PallasRows.draft`.
* No binary gate. The bits between the pads are zero.
* The basis is that of `Checks.exists_dualBasis`: it exists, it is not computed.
* The opening is the ideal one.

Finding on sizes. The instance could not be made small along this route. `Bridge.Layout.round`
has 256 pad bits for each round, and the bound used for `Sized.coordinate_leaves` is
`1 + (folds * foldBits + 256 * logBits + columns * columnBits) + quotientBits ≤ 2 * 2 ^ rowsLog`.
The pads of the rounds are bits of the table, so `256 * logBits ≤ 2 ^ logBits` and
`logBits ≥ 12`; the bound then gives `rowsLog ≥ 11`. This is a property of the bound proved in
`Bridge.Packed.sized`, not a proof that no smaller instance exists. No hypothesis was found
unsatisfiable, and none is satisfiable only with an empty relation.

### The compact endpoint at the same miniature (`BridgeRunCompact.lean`)

`exists_bridge_run_mini_compact_successOnly_hvzk` has no hypothesis. It applies
`recovery_bridge_compact_successOnly_hvzk_capstone` at the instance above for every cap.

* The placement of `RecoveryCompactMini` holds 152 data words and the instance needs 539. The
  file repeats the geometry part of `RecoveryCompactMini` with a wider block map: `wideG` with
  84 final words, `wideS` with 4 cube, 12 home and 68 block-pad blocks, 544 data words. The
  proofs of the parts of `GoodS'` are the same text; they do not read the home or the
  block-pad blocks. `pinA`, `pinB`, `delta_one`, `theta_one` are reused.
* The passing branch is not empty. `wide_attempt_passes`: no attempt fails.
  `mini_bridge_compact_publishes`: for a cap of at least one attempt the prover publishes
  `none` with probability zero. `mini_bridge_compact_done_ne_zero`: when the coins `coinOne`
  are possible, a view whose step list completes is published with nonzero probability. No
  value of a probability is proved.
* Degenerate: the header is `()`, the opening has no coin, no query and no DEEP point, the
  check is `fun _ _ _ => true`. So the retry and the argument `part` have no effect in this
  instance: the theorem is exercised at "first attempt always passes".

### The ROM endpoint at the miniature: not done

`recovery_bridge_rom_successOnly_finite_security` is not instantiated. Every hypothesis about
the bridge, the forest and the relation is proved (the table above; `incoming` holds for every
header map and every law of the coins). What is missing is the opening: a geometry with a
query of level 0 and 539 data words with `GoodS'`, a `Decoder` for `BridgeRunMini.profile`, a
column code and a reader. The instances of §16 are typed at `TablesMini.profile` and at `romG`
with 168 data words, so they cannot be reused as they are, and the task forbade copying
them. `BridgeRunRom.draft` has the statement, the list, and the cheapest route: make
`romG`, `romBlk`, `romS` generic in the number of block-pad blocks and `romDecoder` generic in
the profile. No obstruction of principle was found.

### The packing facts at the Recovery key (`BridgeRunRecovery.lean`)

`recoveryAddresses W := ⟨W, 143, 88, 25, 22⟩`. For a packed bridge of `Profile.recovery` with
44 data columns:

| Fact | Lean | From |
|---|---|---|
| `PadAddresses.Fits` | `recovery_fits`, `recovery_fits_fixture` | profile; `44 * 2 ^ 16 ≤ firstBit`; `endBit ≤ 2 ^ 22` |
| `Bridge.Layout` | `recovery_packed_bridgeLayout` | `Fits` |
| `QuotientLayout` | `recovery_packed_quotientLayout` | `Fits`; Pallas terms below the quotients |
| `Forest.Layout` | `recovery_packed_forestLayout` | the same |
| `Forest.Sized` | `recovery_packed_sized` | the same; at most 38058 Pallas terms |
| lanes distinct | `recovery_forest_lanes` | 88 folds, five congruences, 128 lanes |
| a packed bridge exists | `recovery_bridge_packed`, `recoveryBridge` | a trace-dual basis; enough witness words |

`recovery_packed_bridge_ideal_hvzk_capstone` is endpoint 1 with these four and `Rows.Shape`
discharged. `recovery_built_bridge_ideal_hvzk_capstone` is the same for the prover built at the
addresses, with the root identity and `PublicFacts` discharged too. What is left in it: the
basis `D`, `hpk`, `hpacking`, `hend` (numerals of the packing), `Ft`, `hshape` (the circuit is
well formed), `haddr`, `hcol`, `hpw`, `hpc`, `hpa` (bounds on the terms of the column sums and
of the Pallas congruence), `hgates` and `hin`. These are not instances: `Bridge.pallas`,
`columnTerms`, the circuit and `Bridge.Incoming` stay parameters and hypotheses.

Numerals taken by reading (`zakura-core/common` at `aebabca8`; none is computed from the key):

| Numeral | Source |
|---|---|
| 25 column sums | `COLUMNS`, `pcs/bitz/mod.rs:29-31` |
| 143 Pallas pad words | `masked_pallas::Layout::words`, `proof/reductions/masked_pallas.rs:72-79`, at the counts of `notes/schedule.md` |
| 44 data columns | the fixture absorbs 88 folds; `folds = 2 * active_columns`, `pcs/bitz/mod.rs:91-93`; `active_columns`, `:64-65` |
| first pad at bit 3703040 | fixture: 30231 committed words, 867 mask words, so `end_word = 29364`; pads take 55552 bits; `first_bit`, `pcs/bitz/mod.rs:68` |
| 38058 Pallas terms | capacity of `pallas_bridge`, `pcs/bitz/mod.rs:317`, `25 * 58 + 143 * 256` with the inferred `columnBits = 58` |
| 38082 fingerprint terms | `pallas_terms`, `pcs/bitz/mod.rs:78`: 38058 and 24 pad bits of the quotient |
| 14122 coordinate terms | `fp64_terms`, `pcs/bitz/mod.rs:79-81`; proved from the profile, `88 * 80 + 22 * 256 + 25 * 58` |

The region offsets from the first pad (`+11264`, `+12928`, `+18560`, `+55168`, end `+55552`)
are proved from `PadAddresses` (`recoveryAddresses_columnStart` to `recoveryAddresses_endBit`),
whose formulas are those of `Layout::new` and its accessors (`pcs/bitz/mod.rs:53-140`). The
number of witness bits is known only up to the rounding to 128 (`recovery_fits_fixture` takes
`3702912 < W ≤ 3703040`).

### Scope of `Bridge.Layout.data`

`Bridge.Layout.data` asks that no pad bit is in a data column. At the addresses it is
`Fits.data_le : active * 2 ^ rowsLog ≤ firstBit`, which holds at the fixture
(`2883584 ≤ 3703040`). It excludes:

* a relation without `arithmetic_bits`: every column is then a data column
  (`pcs/bitz/mod.rs:64-65`), so all pads are in data columns;
* a separated relation without binary-only bits whose arithmetic bits are not a multiple of
  the rows (`circuit/relation/separated_binary.rs:290-296`): the pads can start in the last
  data column.

In both the Rust corrects the weights of the opening at the pad addresses
(`pcs/bitz/mod.rs:698-704`). The model has no such correction, so these cases are outside it.

### Ledger after this pass

| Item | State |
|---|---|
| Bridge ideal endpoint, every hypothesis proved at an instance | Done: `exists_bridge_run_mini_ideal_hvzk` |
| Bridge compact endpoint at the same instance, passing branch non-empty | Done: `exists_bridge_run_mini_compact_successOnly_hvzk`; the check never fails there |
| Bridge ROM endpoint at an instance | Open: `BridgeRunRom.draft` |
| §15 item 4: the four layouts at the Recovery key | Done for a packed bridge, from the numerals above |
| §15 item 4: `PadAddresses` connected to a `Bridge` | Done: `PadAddresses.bridge`, `bridge_packed` |
| The Rust prover's committed bits are those of `runBits` | Not stated |
| Pallas congruence, `columnTerms`, gates, `Bridge.Incoming` at the Recovery key | Parameters and hypotheses (§15 items 1, 2) |
| §15 item 3: pads in data columns | Outside the model |

### For the census

`bridgerun-census.draft`: 124 `assert_axioms` and 46 `assert_computable` lines (26 with
`+choice`), elaborated together with `leap lean`. Endpoint-named:
`Recovery.recovery_packed_bridge_ideal_hvzk_capstone` and
`Recovery.recovery_built_bridge_ideal_hvzk_capstone`. All use `propext`, `Classical.choice`,
`Quot.sound` only.

## 19. The assembled endpoint

One theorem has the five parts that §14 to §18 and the fidelity streams proved apart: the
five chains, salts from seeds, the first opening absorbed before the last rounds, one round
for each squeeze, and the two rejection loops, for the Pallas/bridge model with
`Bridge.Incoming` proved. It has no proof-of-work search.

| Form | Name | File |
|---|---|---|
| Generic: loops and squeezes over a valid `ChainLayout`, seed salts | `blake3_chains_squeeze_loop_seeded_open_run_forget_error_bound` | `RecoveryRomFullLoop.lean` |
| Any table model with `TableFacts` | `Recovery.recovery_model_rom_full_run_successOnly_finite_security` | `RecoveryRomFull.lean` |
| Pallas/bridge model, hypotheses in three groups | `Recovery.recovery_pallas_rom_full_run_successOnly_finite_security` | `RecoveryRomFullPallas.lean` |
| The same with `Pallas.Built` | `Recovery.recovery_pallas_built_rom_full_run_successOnly_finite_security` | `RecoveryRomFullPallas.lean` |
| At the Recovery key | `Recovery.recovery_key_pallas_rom_full_run_successOnly_finite_security` | `RecoveryRomFullPallas.lean` |

### What is proved

For a statement `x` and a witness `w` with `Satisfies x w`, and an adversary that runs `pre`
before the proof and `post` after it with the budgets `q₁` and `q₃` of oracle queries: the
real game is within the bound of the simulated game on every event.

* Real game (`fsOpenSeededGame`): up to `c` attempts of the prover of the model
  (`fullProver₃`) against the BLAKE3 oracles. An attempt draws two seeds, asks the binding
  oracle for the two salt streams, commits, and asks the transcript oracle once for each
  squeeze, in the chains of `L`. The first proof whose check passes is published.
* Simulated game (`fsOpenRunGame`): `c` runs of `sqSimView₃` on uniform randomness, which
  reads `x` and not `w`, with the oracles programmed at the queries of the published view.
  `fullSimProg₃` is the same program and is computable (`assert_computable … +choice`).
* Bound: `blake3SaltSeedBound h₁ h₂ c q₁ q₃ + blake3OpenBound h₁ h₂ ws₁.sum ws₂.sum ws₃.sum c
  q₁ q₃ 0`.

| Term | Counts |
|---|---|
| `blake3SaltSeedBound` | For each of `c` attempts, twice (two seeds): the cache holds the seed query, `(q₁ κ + (c - 1) · nb) · 2 / 2 ^ 256 + 1 / 2 ^ 256`; and the adversary's later binding queries hit a seed, `c · (q₁ κ + q₃ κ) · 2 / 2 ^ 256` |
| `blake3OpenBound`, leaf term | Salted leaves of discarded and published attempts guessed or equal |
| `blake3OpenBound`, programming terms | A transcript query of an attempt already in the cache; counted with one query for each squeeze, `ws₁.sum`, `ws₂.sum`, `ws₃.sum` |
| `blake3OpenBound`, junk terms | The adversary finds a node or a root of a discarded tree |
| Interactive error | `0` |

### Ledger of hypotheses

| Group | Hypothesis | Says | Discharged where | Status |
|---|---|---|---|---|
| Public | `hB : p.Batched` | Every group has at least two members | `recovery_batched` | Proved at the Recovery profile |
| Public | `hpad` | The pad words of the Pallas side fit | `recovery_padTotal` | Proved at the Recovery key (143 words) |
| Public | `K`, `KB`, `hleaves`, `hroot`, `Sh`, `Z` | Public facts of the tables, the bridge and the trees | `Pallas.Built`, `recovery_key_pallas_built` | Proved at the Recovery key from numerals and the hypotheses by reading of §18 |
| Public | `KA : A.Public` | Public facts of the Pallas side | `recovery_key_pallas_public` | Proved at the Recovery key |
| Public | `hL : L.Valid` | The chains absorb short headers, and the root sits at `L.off` | `rustChains_valid` | Proved for `rustChains`; the assignment of rounds to chains is a parameter |
| Public | `hK : Kc.Reads E.frame`, `hpos : Kc.EarlyPos` | The code reads the coins of the frame; the first positions do not read the last coins | `romCode_reads`, `romCode_earlyPos` at the miniature, for the code with one block for each group | Proved at the miniature at width 1 (`wide₁Code_reads`, `wide₁Code_earlyPos`); open at the sizes of Recovery, where the exact decoder is another stream (`RustDecoder*`) |
| Public | `hsq : SqueezePos E Kc ws₁ ws₂` | The positions of the first opening read the squeezed blocks only | `squeezePos_of_full` if every width of the first two stages is `k` | Proved for full widths; open for a round that squeezes fewer than `k` blocks |
| Public | `hall` | Every header is the image of some header blocks | `Decoder.wide₁_hall` at the miniature | Open at the sizes of Recovery, with the decoder |
| Public | `hq : 0 < G.queries₁` | A numeral | By `decide` at a geometry | Hypothesis here |
| Public | `hser`, `hserO` | Encoded messages are shorter than `2 ^ 64` bytes | Any encoding of bounded length | Hypothesis; the Rust's encoding is not modelled |
| Public | `hk`, `hws₁`, `hws₂`, `hws₃` | A squeeze count is at most `k`, and there is one count for each round | Numerals | Hypothesis; the counts of the Rust are not derived |
| Packing | `LF`, `LB`, `LP`, `Q` | Layouts of the forest, the bridge, the Pallas side and the quotient | `Pallas.Built`, `recovery_key_pallas_built` | Proved at the Recovery key for the prover built at `recoveryAddresses W` |
| Relation | `hgates` | A satisfying pair gives the gate relation of the source | §15 item 2 | Hypothesis; not shown for a circuit of Hinoki |
| Relation | `hrel : A.Relation P Satisfies` | A satisfying pair gives the relation of the Pallas side | §15 item 1 | Hypothesis; not shown for a circuit of Hinoki |
| Relation | `hw : Satisfies x w` | The witness is valid | Given | Honest prover |
| Budgets | `hpre`, `hpost` | Query budgets of the adversary | Given | Parameters of the bound |

`Bridge.Incoming` is not a hypothesis: `Pallas.incoming_batched` proves it from `hB`, `hpad`,
`KA`, `KB`, `hrel`, `LB` and `LP`. `TableFacts` is not a hypothesis: `Forest.tableFacts`.

### What composed and what was proved again

* One line each: the salts from seeds (`blake3_seeded_open_error_bound`, any layout, `.trans`);
  the Pallas corollary (`Forest.tableFacts`, `Bridge.incoming`, `Pallas.incoming_batched`,
  none of which reads the type of a challenge); `Pallas.Built`; the Recovery key.
* New proof, about 70 lines: the loop theorem over a layout by rules
  (`blake3_rules_loop_fiatShamir_open_forget_error_bound`). `openView` reads a prover through
  its view and the stop rules only, and the view of `rulesLoopProver₃` is that of
  `loopProver₃` by `rfl`, so the comparison lemmas of `PositionsLoop.lean` apply unchanged and
  only the last step, the retry theorem of the layout, is another one. `ViewClean₃` for chains
  needs short messages only (`rulesLoopProver₃_chains_viewClean`).
* Copied proof: the Recovery endpoint is the proof of
  `recovery_model_rom_squeeze_run_successOnly_finite_security` with the last step replaced.

### What still differs from the hashed transcript of the Rust

| Difference | Rust | Model |
|---|---|---|
| Cap on the two loops | Rejection loops without a cap | `ws₂.sum` and `ws₃.sum` rounds at most; `LoopCap.lean` (another stream) bounds the probability that a tape of `K` squeezes ends before the loop stops |
| Decoder | Field elements and positions decoded from squeezed bytes | `E`, `Kc` abstract; a challenge is `k` blocks, of which a round squeezes `w ≤ k` and the others are shadow blocks of the prover's state; `hsq` only for the positions of the first opening |
| Rounds in chains | Five transcripts linked by sampled contexts | `L` a parameter; the model has no separate rounds for the binding points, the reduction and the ring switch |
| Second seed | Drawn at the second commitment (`pcs/beep/mod.rs:882`) | Both seeds drawn at the start of an attempt |
| Proof of work | `grind` (`transcript/mod.rs:82-120`): digest, search, absorbed nonce, 414 sites | None |
| Stop of an attempt | Errors of the prover | The flag of the model's prover, not encoded in the transcript |
| Between squeezes of one round | Nothing absorbed | The empty message; nothing absorbed if `L.frame [] = []` |
| Answer of a squeeze | 16, 32 or 64 bytes used | One block of 64 bytes for each query; `L.len₁` sets the bytes asked for |

### Scope

The prover is the designed one: the placement S, the public check `goodCheck`, the reject of
a zero coin, and a retry up to `c` times. It is not the prover of the Rust at the pinned
revision, which uses the seeded witness masking. The view is of a successful proof only; the
statement and the witness are fixed before the oracle (non-adaptive); one proof is published;
the oracle is classical. Completeness of the retry policy is a separate statement
(`GoodProbFinalRom.lean`, conditional) and is not used. Hiding given the check is the
interactive statement `recovery_wide_rounds_successOnly_hvzk_error_bound`, which enters with
error `0`.

### For the census

`full-census.draft`, elaborated with `leap lean`. All use `propext`, `Classical.choice`,
`Quot.sound` only.

### Searches

`OpenWorkLayout.lean` has the first layout with the queries of `grind`
(`transcript/mod.rs:82-120`): a digest round, the rounds of the search, and the absorbed
nonce, in one transcript with the three stages of the early opening.

| Item | State |
|---|---|
| D1: a layout with search rounds has `OpenShape` | Done for one transcript: `WorkLayout.openShape`, and `WorkLayout.openShape_openRules` for the stop rules of the schedules |
| The retry theorem for it, shape proved | Done: `blake3_work_layout_fiatShamir_open_forget_error_bound`, run form `…_run_…`, bound `blake3OpenWorkBound` |
| D1 for the five chains | Open: the chain of a round has to be read off the schedule (`full-endpoint.draft` §R1) |
| D2: a prover in rounds with searches woven in, and its `hint` from the `hint` without searches | Open: `full-endpoint.draft` §R2 |
| D3: the Recovery endpoint with searches | Open: §R3; one line after D2 and the chains |
| The circuit work hash, a cap for the 58 `u64` sites, overflow in completeness | Open: `open-fidelity.draft` D1, D4, D5 |

So the assembled endpoint above has no search, and the theorem with searches has no
Recovery prover.

### Instance

`RecoveryRomFullMini.lean`: `RecoveryRomMini.mini_rom_full_run_successOnly_finite_security` is
the model endpoint at the miniature of §16, with the decoder `romDecoder` and the code
`romCode` read at wide challenges of one block (`Decoder.wide₁`, `wide₁Code`), the layout
`miniChains`, one squeeze for each round, and loops whose stop rules are constant. Every
hypothesis is proved there except the trace-dual basis, a satisfying pair and the budgets, so
the hypotheses of the assembled endpoint hold together somewhere. It is degenerate: no round
has a shadow block and no loop stops early, and it is not shown there that the simulator
returns a view on some randomness. No instance of the Pallas corollary is given:
`PallasRunMini.lean` has `Pallas.Built` and `Profile.Batched` at an instance of the ideal
endpoint, with no decoder and no column code.

### Update after integrations 45–47 (2026-12-25)

The ledger above predates three integrations. Since then:

- `hK`, `hpos`, `hsq` are proved for `rustDecoder`; the assembled
  endpoint at that decoder is
  `recovery_model_rom_full_rust_run_successOnly_finite_security`
  (`RecoveryRomFullRust.lean`), with Pallas and key corollaries.
- The theorem with searches has a Recovery prover, for one transcript:
  `recovery_model_rom_work_run_successOnly_finite_security`
  (`RecoveryRomWork.lean`). Over chains it is conditional on
  `OpenShape`.
- The Pallas corollary has an instance
  (`RecoveryRomFullPallasMini.lean`).
- Open, per `notes/review3.md`: the shadow blocks (M1), `hgates` for a
  circuit with a gate (M2), completeness at Recovery (M3).


### Update after the fourth review (2026-12-25)

The ledger and the update above predate the endpoint at the geometry of Recovery. Where they
say "Proof of work: None", "D1 for the five chains: Open", or list the shadow blocks, `hgates`
and completeness at Recovery as open, they are superseded by what follows.

The theorem to start from is
`Recovery.recovery_final_rom_successOnly_finite_security` (`RecoveryFinal.lean`), with its
number in `Recovery.recovery_final_rom_numeric_successOnly_finite_security`: at
`Geometry.recovery`, with the 414 searches of a proof at the sites of the Rust
(`recoveryWorkChains`), the cap `128` of the model on the 58 searches that have none in the
Rust, and the bits `recoveryBits` of the 18 searches of the opening computed by the formulas
of the policy (`RecoveryPolicyBits.lean`), the real game of the designed prover and the
simulated game are within `1 / 2 ^ 150` for at most `2 ^ 10` attempts and `2 ^ 64` queries.
Its docstring lists every hypothesis, the scope, and what still differs from the transcript
of the Rust.

- Closed since the ledger: the shadow blocks (`ShadowFreeRust.lean`, `ShadowFreeWork.lean`),
  the searches over the five chains and both formats of the work hash
  (`WorkChainsShape.lean`), the schedule of the Rust (`RecoverySites.lean`), and `hgates`,
  which is now `hread` and `hcirc` on the bits of the witness (`GateData.lean`); `hrel` is on
  the slot values of the witness (`recovery_key_relation_iff_data`).
- Consistency checks: `RecoveryAtInstance.lean` proves every hypothesis of the numeric
  corollary together at the geometry of Recovery for an artificial key (one witness, a
  circuit with no gate). `RealPassWork.lean` shows that the real game with searches publishes
  at the two miniatures with six searches, with probability at least `(1 / 2) ^ 6` and
  `(1 / 2) ^ 19` for one attempt.
- Completeness at the same parameters is `Recovery.recovery_final_rom_exhaustion_prob_le`
  (`RecoveryFinalComplete.lean`), conditional on `CoinFreeIndep`. A bound without that
  hypothesis is the subject of `RecoveryCompleteFree.lean` and
  `RecoveryAtWorkCompleteFree.lean`, which the final corollary does not use.

What remains.

- The three facts about the compiled circuit of Recovery: `hread`, `hcirc`, `hrel` (and
  `hshape` and the limb facts). The compiled relation is not defined in Lean; they are proved
  for the miniatures and for the artificial key only.
- The readings of the Rust that no theorem checks: the header reading, the table of the
  sites, the encodings, the split `[2, 3, 4, 5, 3]` of the terminal factors and the column
  width `58` of the profile, the separate transcript of the binding points.
- The scope: the designed prover and not the pinned one, a success-only view, one proof, a
  statement fixed before the oracles, a classical observer.

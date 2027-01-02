# Second independent review of `PQZcash/Hinoki/ZK`

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Reviewed: branch `fv-zk`, working tree of 2026-12-24, against the Rust at
`zakura-core/common/crates/hinoki/src`, revision `aebabca8`. The reviewer wrote none of the
Lean. Nothing under `PQZcash/` was changed. Scratch files that back the claims below are in a
scratch directory, not in this PR (`main/`, `rom/`, `cov/`, `tb/`). Files named `*.draft` are
working drafts and `RESULTS*.md` are results files of the Gate 0 harness; neither is in this PR.

Statements are reviewed as they stood at 2026-12-24 03:03 UTC. At that time the files cited
were last modified at: `RecoveryRom.lean` 23:32 UTC of the day before, `TrustBoundary.lean`
23:34, `notes/assembly.md` 23:33, `RecoverySource.lean` 22:27, `ClaimTables.lean` 21:48. Line
numbers refer to those versions. The two scratch proofs cited in m2 and m8 were rebuilt against
the tree at 03:03 UTC.

The subject is the endpoint `Recovery.recovery_rom_successOnly_finite_security`
(`RecoveryRom.lean:418`) and what it rests on. The first review is `notes/review.md`; its
findings are not repeated, and section 4 records that M1 to M5 stayed fixed.

## 1. Verdict

No blocker was found. The endpoint is kernel-checked on `propext`, `Classical.choice` and
`Quot.sound` only, its conclusion is two-sided closeness on every event, its simulated law does
not depend on the witness, and its bound has no hidden term.

What it proves is narrower than its name. Stated as the Lean warrants:

> Fix public data (`P`, `Src`, `E`, `D`, `piv`, `Kc`, `Rd`, `ser`, `paths`, `ctx`) and one pair
> `(x, w)` of `Source.Relation Src P B`. Consider an abstract prover given by tables
> (`tableModel`) that masks its committed word with exactly uniform pads in the seedless
> placement S, runs a public check (`goodCheck`, `zeroBad`, a pin solve) and retries up to `c`
> times, and hashes its rounds with two salted BLAKE3 trees that are opened after the last
> round. In the classical random-oracle model, the proof that this prover publishes (or the
> fact that it published none), together with oracle access before and after, is within
> `blake3TreesBound … 0` in statistical distance of the same experiment run on a law `simLaw x`
> that is built without the witness.

Three things keep this from being a statement about Hinoki's Recovery proof:

1. The relation in `hw` contains `Source.RootRel`, which by the authors' own account cannot hold
   for Hinoki's root. For Hinoki's source the theorem is therefore vacuous as stated (M1).
2. The protocol is not the one the pinned Rust runs: the pad placement, the public check and
   the retry are a planned revision (M2).
3. The hashed transcript is not the Rust's transcript: opening order, proof of work, salts,
   challenge derivation (M3).

Each of the three is written down somewhere in the repository. None of M1 and M2 is written at
the endpoint, in its census block, or in its ledger (`notes/assembly.md` section 14), and the
endpoint's docstring says the correspondence with the Rust is "by reading", which reading
refutes.

Beyond that, no instance of the endpoint exists. Its hypotheses are not shown to hold together,
and nothing shows that an attempt ever passes; the statement is also true of parameter choices
for which nothing is ever published (m2). The theorem is about a law, not about an algorithm:
that `simLaw` is efficiently samplable is argued by pins on pieces and has gaps (m1).

## 2. Findings

Severity as in the brief. BLOCKER: none. MAJOR: 3. MINOR: 11.

### MAJOR

**M1. The endpoint's relation contains `RootRel`, which cannot hold for Hinoki.**

- Where: `RecoveryRom.lean:420` (`hw : Src.Relation P B x w`), `RecoverySource.lean:427-451`.
- What the text claims: "Zero knowledge of the hashed Recovery proof … For every pair of
  `Source.Relation Src P B`" (`RecoveryRom.lean:389-390`). The ledger row says "the relation:
  the statement is for its pairs" (`notes/assembly.md:502`).
- What the Lean says: `Source.Relation` is `GateRel ∧ RootRel`. `RootRel` asks
  `P.root ctx evs pt = mle pt (… leafTable (Src.leaves ctx evs) (bitTable P (B.words x w pads)))`
  for every log `evs`, every pad list and every point, reachable or not.
- Why it matters: the authors state that this fails for Hinoki. `RecoverySource.lean:429-431`:
  "When the root reads messages of the prover from the log, as in Hinoki, use `RootTable` on the
  reachable states instead." `TrustBoundary.lean:1155`: "`Source.RootRel` is too strong for
  Hinoki's root, which reads masked quotients from the log." `notes/assembly.md` section 8 says
  the same and names `PublicFacts.tableFacts_of_rootTable` as the form to use. The track that
  removes the hypothesis (`RootRows.lean`: `Rows`, `Forest.rootTable`,
  `recovery_rows_*_capstone`) ends at the interactive ideal and compact endpoints and is not
  wired to the ROM endpoint. So for the one source the name refers to, `hw` is unsatisfiable and
  the endpoint says nothing. Neither `RecoveryRom.lean`, nor the census block at
  `TrustBoundary.lean:1555-1562`, nor `notes/assembly.md` section 14 mentions `RootRel`.
- What I verified: the logical form and the three quoted passages. I did not check in the Rust
  what the root reads; the unsatisfiability is the authors' statement, not mine.
- The relation is shown satisfiable only in `RecoverySourceMini.lean`, at the ideal opening,
  for a made-up source whose root and leaves do not read the log.
- Smallest fix: restate the endpoint over `RootTable` on reachable states
  (`tableFacts_of_rootTable`, or the Rows track). Short of that, one sentence at the endpoint,
  in the census block and in the ledger: "the relation includes `RootRel`, which does not hold
  for Hinoki's root".

**M2. The protocol of the endpoint is a planned variant, and the endpoint says the Rust matches
"by reading".**

- Where: `RecoveryRom.lean:50` and `:412-413`; `notes/assembly.md:509` ("the prover is
  `tableModel` … by reading") and its list "The real game and the Rust" (`:511-524`);
  `TrustBoundary.lean:1555-1562`.
- What the text claims: "That the Rust prover is `tableModel` with this decoding, this code and
  this encoding is by reading, and is not proved."
- What the Lean says, against the Rust:

  | Model | Rust at `aebabca8` |
  | --- | --- |
  | pads placed by the seedless placement S (`LayoutS.lean`, `CompactS.layout`) | pads added by seeded witness masking with an XOF, key `"Halo2 BEEP compact mixer v1"` (`pcs/beep/compact_mask.rs:26-93`; seed drawn per proof, `pcs/beep/mod.rs:210-213`) |
  | publishes only if `goodCheck` holds of the opening coins (`RecoveryRom.lean:121-123`) | no such check exists |
  | stops on a zero in any level-0 fold challenge, scalar or `switchScale` (`zeroBad`) | rejects only `initial_fold && x == F::ZERO` (`pcs/beep/mod.rs:839-841`) |
  | stops when the pin solve on the pivots `piv` fails (`CompactS.pivotSolve`) | no pin solve |
  | retries up to `c` times and shows only the passing attempt | one attempt; every failure returns an error (`proof/prover.rs:55-80`) |

- Why it matters: the theorem covers no proof that the pinned Rust publishes. The difference is
  not cosmetic: `notes/coverage.md:33-41` and `RESULTS.md` record that coverage
  is false for the seeded witness masking on some public states, and `RESULTS-S.md` (verdict 6, 7) records
  real leaks for placement S when the check is false. The hiding proved here exists because of
  the check and the placement that the Rust does not have.
- Where it is admitted: `RecoveryCompact.lean:72-74`, `notes/assembly.md:127-128`,
  the working plan, lines 793-810 ("adopted" for a future revision), the progress log, line 1104.
- Smallest fix: replace the "by reading" sentence, in the docstring, the census block and the
  ledger, by: "The placement S, the check `goodCheck`, the wider zero rejection, the pin solve
  and the retry are not in the Rust at the pinned revision, which uses seeded witness masking and makes
  one attempt. The theorem is about the planned revision."

**M3. The hashed transcript is not the Rust's transcript.**

- Where: `FiatShamirTrees.lean:929-949`, `Blake3Trees.lean`, `RecoveryRom.lean:298-305`,
  `PlacementSRounds.lean:286-294`.
- What the text claims: "the hashed Recovery proof … over BLAKE3 with two trees"
  (`RecoveryRom.lean:13`, `:389-390`).
- What the Lean says, against the Rust:
  1. Opening order. The model opens both trees after the last round and absorbs no salt and no
     sibling. The Rust sends and absorbs the level-0 columns, siblings and salts
     (`pcs/beep/mod.rs:913-932`) before it draws `gamma` (`:954`) and every level-1 challenge.
     `first-tree-opening.draft` states that `FSFormat₂` cannot express this.
  2. Proof of work. None in the model. The Rust grinds at `proof/prover.rs:63` and at
     `pcs/beep/mod.rs:772, 832, 851, 908, 953`; the nonces are absorbed and published.
  3. Salts. Independent and uniform in the model; derived from one seed by keyed XOF in the
     Rust (`pcs/beep/commitment.rs`).
  4. Challenge derivation. The model reads all coins of an opening group from one 64-byte
     block (`rd : Hd → Block → Coins F128 G`). The Rust draws each field element with its own
     16-byte sample (`transcript/mod.rs:64-80`) and the positions by a loop
     (`pcs/beep/mod.rs:687-693`). At `Geometry.recovery` (`Disclosures.lean:82-91`,
     `queries₀ = 37`, `switchPins = 2`) group `lanes₀ + 3` holds `switchScale`, `switchCoeff`
     and `columnCoeff`, at least 40 elements of `F128`, that is 5120 bits from 512. No `Decoder`
     over `Block` gives the Rust's coin law there, and a pass rate measured for uniform coins
     (`RESULTS-S.md`) does not transfer to these coins.
  5. Transcripts. One chain under one free `ctx` that starts at the first root. The Rust has
     three domain-separated transcripts linked by a sampled context
     (`transcript/mod.rs:29`, `pcs/beep/mod.rs:251, 574`, `proof/prover.rs:101-102`). The
     statement and key digest enter the model only if `ser` carries them.
- Why it matters: items 1 and 2 change what a simulator must program and in which order, so the
  proved statement does not transfer by a relabelling. Items 3 to 5 each need a further hop.
  `SaltSeed.lean` and `FiatShamirWork.lean` prove hops for 3 and 2 off the endpoint's path;
  neither is composed with `RecoveryRom.lean`.
- Disclosure: items 1 to 3 and "one challenge per group" are in the endpoint's "Scope" and in
  the census block. The consequence in item 4 and item 5 are not. The module's "What is not
  covered" has none of them.
- Smallest fix: list the five items in the module's "What is not covered"; state the
  consequence of one block per group, or let a group take several blocks as `Decoder.cnt` does
  for the step list; say "a two-tree format over BLAKE3" where the text says "the hashed
  Recovery proof".

### MINOR

**m1. The simulator is a law; that it is an algorithm is not shown.**

- The endpoint compares the real game with `fsTreesSimGame … (simLaw x)` where `simLaw x` is a
  `PMF`. Closeness to a law that is a function of the statement is zero knowledge only if the
  law is efficiently samplable from the statement; otherwise it is witness independence. The
  repository argues the algorithm by `assert_computable` pins. Gaps:
  - `Rounds.resample` and `fibreLaw` (`RoundsDecode.lean:52, 131`) are the uniform law on the
    fibre `{cs | dec cs = coins}`. That is a conditional distribution, defined classically, and
    for an arbitrary `Decoder` sampling it means inverting `dec`. The composite law equals
    "draw blocks, decode, run the simulator", which is an algorithm when `dec` is, but no
    theorem says so.
  - `ColumnReader.ofReads` (`PlacementSColumns.lean:188`) builds the reader by `Classical.choose`.
    The opened columns of the simulated proof go through it (`columnOfView Rd`). Documented.
  - `romLayout` is `noncomputable`, and `simLaw` reads its fields `dec`, `coinsOf`, `lift`.
  - `fsTreesSimGame`, `attemptSimulator`, `DecodedLayout.simLaw`, `resample` have
    `assert_axioms` pins only, which bound axioms and say nothing about computability. The
    two-tree pieces `fsPass₂`, `fsForgetSim₂`, `fsStopSim₂`, `treeStage`, `blake3Format₂`,
    `openedRowsAt` are not pinned at all; in scratch they pass `assert_computable +choice`.
  - `+choice` accepts `Classical.choice` in erased positions. For `romGood`, `Decoder.good`,
    `pivotSolve` the flag is needed only for Mathlib field and determinant proofs.
  - Public data (`P.root`, `header`, `E`, `Kc`, `ser`, …) are arbitrary functions of the
    statement. The theorem holds for non-computable ones; any claim of zero knowledge is for
    instantiations by efficient functions, and none is built.
- `TrustBoundary.lean:200-202` promises "a separate `assert_computable` pin for each instance"
  and names only `recoverySimulatePrefix`.
- Fix: pin the `₂` pieces; define the three fields as plain definitions with an `rfl` lemma;
  prove `simLaw` equal to the law of the block-first algorithm; build the reader by slices
  (`RomEndpoint.draft` item 1).

**m2. No instance; the passing branch is not shown non-empty.**

- No `Decoder`, `ColumnCode`, `ColumnReader`, `Base`, `Source` or pivot choice is built for the
  endpoint, at Recovery or at a miniature (`RecoveryRom.lean:61`, `TrustBoundary.lean:1562`).
  So the hypotheses are not shown consistent together with `0 < G.queries₀`.
- The statement is true of parameters for which nothing is ever published. Scratch
  `main/C.lean`, `simLaw_eq_pure_none`: if `piv` repeats one pad, then
  `(romLayout E D M piv Sat).simLaw x = PMF.pure none` for every `x`. A constant `rd` with a
  zero fold challenge does the same through `zeroBad`.
- `goodCheck = true` is proved once, over a field of 32 elements at a small geometry
  (`GoodCheckExample.ex_goodCheck`). It is not evaluated over `F128` or at `Geometry.recovery`.
  The rate "2 rejected of 10^6" is a measurement on a Rust transcription of the predicate
  (`RESULTS-S.md` section E), not a theorem, and it is for uniform coins (see M3 item 4).
- The docs say that nothing bounds the pass rate. They do not say that the success-only
  theorem carries no information until a pass rate is known.
- Fix: the miniature of `RomEndpoint.draft` item 5, with a geometry that has a query.

**m3. The pivots are free and the pin-solve stop belongs to the model only.**

- `piv : Fin G.pins → S.PadIdx` has no hypothesis. `recovery_pinFailure_prob_le`
  (`RecoveryRetry.lean`) is conditional on three facts that its own docstring says are "not
  available for Recovery". Neither the Rust nor the plan computes this solve. A prover that does
  not stop there differs from the model by up to `c · pinFailure`, which is not bounded.
- Fix: state it at the endpoint.

**m4. The interactive error is zero by modelling, and the endpoint does not say what was
dropped.**

- `Decoder.laws := blockLaws E.cnt E.dec E.decH` (`RecoveryRom.lean:108`) defines the law of
  the verifier's coins as that of the decoded blocks, so decoding "costs nothing"
  (`tapeErr_zero`). Uniform coins would cost `εh + tapeErr …`
  (`RomEndpoint.draft` item 4), not instantiated.
- The prover's pads and private tape are exactly uniform and independent of the oracle
  (`prodLaw (tapes …).prover (uniform (S.PadIdx → F128))`). The Rust expands them from a seed
  with keyed BLAKE3 (`pcs/beep/mod.rs:459, 468-471`). The sampled-Pallas-pad term of
  `recovery_compact_sampled_successOnly_hvzk_error_bound` is not threaded into the ROM
  endpoint.
- The planned bound (the working plan, lines 79 and 408-410) has `εpin + εjoint + εsecret + εsalt + εfresh +
  εsample + εfuel`. The delivered bound has the salt, fresh and junk terms. The others are
  absent by modelling, not zero by proof.
- Fix: one sentence in the "Scope".

**m5. Rows 1 to 17 and the committed word are free functions.**

- `Base.words` and `Base.clear` (`RecoverySource.lean`) are arbitrary functions of statement,
  witness and pads; "Nothing is assumed of the two fields". Range conditions hold because
  `Kind.Bounded` is a type. That is sound and general. It also means no file relates these
  rows, or `Source.leaves`, `circuit`, `gateWeight`, `bindWeight`, or `Compiled.root`,
  `leafConst`, `weightAt`, to what the Rust computes. The profile has three entries that are
  not determined (`Prefix.lean:189-192`). Documented in `ClaimTables.lean` and in the census;
  not at the endpoint beyond the "by reading" sentence of M2.

**m6. `ColumnCode` is unconstrained and the endpoint does not ask for `Kc.Reads E.frame`.**

- The endpoint takes `Rd : ColumnReader Kc E.frame _` directly. A reader exists for the zero
  code (scratch `cov/Cov2.lean`), for which the trees commit nothing about the word. The
  theorem is true there and says little. `Kc.Reads` for the Rust's code is by reading.

**m7. The stop flag is the prover's.**

- `flagHalt Chunk.halted` reads a flag that the prover computes from the public log. It is not
  shown to be a function of the transcript (`RecoveryRom.lean:56-57`,
  `RomEndpoint.draft` item 2). The census block omits this.

**m8. Wording at the endpoint.**

- "The simulated law has no witness among its arguments" (`RecoveryRom.lean:394-395`). Its
  argument is `sourceLayout E Why D piv Src B`, which contains `B` and the prover. The
  independence is `romLayout_simLaw_model`, by `rfl`. (It is real: scratch `main/D.lean` shows
  the law equal, by `rfl`, to the one built for the witness type `Empty`.) Cite the lemma in
  the sentence.
- The "Scope" omits: one statement and one witness fixed before the oracle is sampled, one
  published proof, no adaptive choice of statement. This is said only in
  `FiatShamirTrees.lean`.
- `blake3TreesBound` is not evaluated at any parameters.

**m9. Stale documentation.**

- `RecoveryRounds.lean` module docstring: says `PrefixRounds` "is not built" and that the law is
  "not shown equal to `Recovery.attemptSimulator` followed by a resampling". Both are done
  (`Schedule.prefixRounds`, `sourceLayout_simLaw`).
- `TrustBoundary.lean:197-202`: "There is no model of Hinoki's prover"; names only
  `recoverySimulatePrefix`.
- `TrustBoundary.lean:1250-1251`: "`PrefixRounds`, which no file builds for `Schedule.game`.
  The committed rows are free parameters, not tied to the codeword." Both superseded
  (`prefixRounds`, `placementS_rows`).
- `TrustBoundary.lean:1070`: "a `Frame` and a coin law that no file builds for Recovery"
  (`Decoder.frame`, `Decoder.laws` now do, from free parameters).
- `TrustBoundary.lean:1126-1127`: "no retry theorem includes" the proof of work; the block at
  `:1511` pins one.
- `TrustBoundary.lean:917-918`: "`GoodS'` is proved to hold only at a toy geometry with no
  DEEP points and no opened rows"; `:1214` already says otherwise.
- The progress log, line 1389, "the plan's third endpoint exists" against the working plan, line 661,
  "None of the three endpoints of this plan exists yet" and line 7, "the ROM lift [is] open". Given M1
  to M3 the plan's wording is the accurate one.

**m10. Pins that say nothing, and pins that are missing.**

- `assert_computable RomResponse +choice` pins a type abbreviation, `firstLeaf +choice` a
  constant. `assert_axioms` on the structures `ColumnCode`, `ColumnReader`, `Decoder`, `Chunk`, `Val`
  bounds axioms of a type.
- Unpinned on the endpoint's path: `blake3TreesBound`, `fsTreesRealGame`, `Blake3Proof₂`,
  `blake3Prover₂`, and the simulator pieces of m1. About 124 definitions and 142 helper
  theorems of the 23 modules on the path are unpinned; no theorem marked as an endpoint is.

**m11. A sentence in `notes/assembly.md` that the Lean does not support.**

- `notes/assembly.md:278-280` says the range check on the masked integer is one that "both
  worlds reproduce through the rule of the step". `Replay.rule` aborts only on a zero sacrifice
  challenge; its header says "A rule never aborts" otherwise and that work nonces and count
  checks are not replayed. The masked value is in range by its type, not by a replayed check.

## 3. What the endpoint means

`Recovery.recovery_rom_successOnly_finite_security`, `RecoveryRom.lean:418-465`.

| Part | In the Lean | Status and distance to the Rust |
| --- | --- | --- |
| Real game | `fsTreesRealGame` (`FiatShamirTrees.lean:929`). Draw `c` independent prover states (private tape and pads, exactly uniform) and `c · (2^h₁ + 2^h₂)` uniform 256-bit salts. Run `pre`, then up to `c` attempts on one lazily sampled oracle, then `post` on the published proof or `none`. An attempt hashes the salted columns of tree 1, runs `nh + np + lanes₀ + 1` rounds (one transcript query each, returning a 64-byte block), commits tree 2, runs `lanes₁ + 4` rounds, and tests `romGood`. A stop or a failed test publishes nothing and leaves its oracle entries. | The Rust makes one attempt, grinds, opens tree 1 before the level-1 challenges, derives salts and pads from seeds, and samples 16 bytes per field element (M2, M3, m4). |
| Published proof | `Blake3Proof₂`: the two roots, `ser` of every round message, and for each tree the opened positions with column, salt and `paths`. The last message `openColumns₁C` reaches it only through the opened columns. | `ser`, `paths`, `ctx` are free. `ser` need not be injective. |
| Prover | `romProver₂`: `tableModel P B.committed Src B.model` in rounds, placement S, committed columns `rows₁`, `rows₂` of the code `Kc` (tied to the word by `sourceLayout_rows`). It uses the witness through `B.words`, `B.clear`. | Rows 18 and later are the honest table messages by definition. Rows 1 to 17 are free functions (m5). Not the Rust's prover (M2). |
| Test | `romGood v := decide v.opened.Nonempty`; with `hq` it equals `z.isSome`, which holds exactly when the pin solve succeeded, the step list completed and `Decoder.good` (`goodCheck` and not `zeroBad`) is true. | Tied to the public check; proved (`hread`, `nonempty_openedOf_iff`, `doneView_realRunChecked_eq_some`). The check is not in the Rust (M2). |
| Simulator | `fsTreesSimGame` (`FiatShamirTrees.lean:945`): draw `c` samples of `simLaw x` mapped by `romReading.ofView`; on the first `some v`, draw uniform leaf digests, hash the trees, program the transcript oracle at the inputs of `v` and the leaf oracle at the opened salted columns. A `none` leaves no oracle entry. Programming a cached point aborts the run. | Witness-free: `romLayout_simLaw_model` is `rfl`; `attemptSimulator` is built over `publicGame` (witness type `Empty`). A law, not shown an algorithm (m1). |
| `simLaw x` | `(attemptSimulator … .law x).map doneView` then `Rounds.resample` (`sourceLayout_simLaw`, `rfl`). Dummy data, uniform pins and pads, opening coins uniform blocks. | Reads `P`, `header`, `E`, `D`, `piv` only. |
| Conclusion | `EventClose real sim bound`: for every event of `Option β`, each probability is within `bound` of the other. `none` in the simulated game is a programming failure. | Standard statistical closeness. `pre`, `post` are quantified after `x`, `w`. One proof, non-adaptive. |
| Bound | `blake3TreesBound h₁ h₂ n₁ n₂ c q₁ q₃ 0` (`Blake3Trees.lean:295-311`): `c·εint` with `εint = 0`, plus leaf hiding `(c·m·(q₁L+q₃L) + C(c·m,2))/2^256`, plus `2c` times the programming failure of the hybrid, plus `c` times that of the simulator, plus `c` times the chance that a later query hits an entry of a discarded attempt. Every term is over `2^256` or `2^512`. | No hidden term. `εint = 0` is by modelling (m4). Not evaluated. |
| `K : PublicFacts P Src` | basis, packing, `agrees`, `weight_at`, `leaves_below`, `circuit_shape` | Assumed. Proved for one made-up source at the ideal opening (`RecoverySourceMini`). |
| `hw : Src.Relation P B x w` | `GateRel ∧ RootRel` | Cannot hold for Hinoki's root, by the authors' account (M1). |
| `E : Decoder`, `hall` | how coins are read from blocks; every `hd : Hd` is the header of some blocks | Free parameter. One block per opening group cannot carry the coins at `Geometry.recovery` (M3 item 4). `hall` forces `Hd` to be the image of the header coins. |
| `D`, `S`, `G` | data layout, placement, geometry | Generic. `recoveryS`, `recoveryData` inhabit them for `2048 ≤ start`. Placement S is not the Rust's (M2). |
| `piv` | pivots of the pin solve | Free; may make the theorem empty (m2, m3). |
| `Kc`, `Rd` | column code and reader of opened columns | Free; the reader exists by choice when `Kc.Reads E.frame` (m1, m6). |
| `hq : 0 < G.queries₀` | a query at level 0 | Holds of `Geometry.recovery`. Used only to read the test. |
| `hser` | encoded messages shorter than `2^64` bytes | Assumed; harmless. |
| `hpre`, `hpost` | query budgets of the observer | Inputs. |
| Not in the statement | completeness, pass rate, the failed attempts' interactive view, proof of work, quantum oracle queries, multiple proofs | Stated as not covered. |

## 4. Checked and found sound

- Axioms. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the endpoint,
  `recovery_rounds_successOnly_hvzk_error_bound`, `sourceLayout_simLaw`,
  `romLayout_simLaw_model`, `blake3_rounds_fiatShamir_trees_forget_error_bound`,
  `fiatShamir_trees_forget_error_bound`, `coversS'`, `goodS'_of_goodCheck`, `layout_covers`,
  `ex_goodCheck`. No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe`,
  `implemented_by`, `extern` or `partial` in `ZK/*.lean`. The endpoint is pinned
  (`TrustBoundary.lean:1665`).
- `EventClose` is two-sided over all sets (`Game.lean:129-131`).
- The simulator does not take the witness. `simLaw` is definitionally the same for any two
  prover models and relations, and for the witness type `Empty` (scratch `main/D.lean`).
- The failure probability is proved equal, not assumed: the interactive statement is equality
  of laws on `Option view`, so the mass of `none` agrees. The stops only have to not fire on
  passing runs (`romLayout_halt_eq_false`), which is proved.
- `romGood` is the public check, as in the table.
- The bound has no hidden term; `rootGuess` and `nodeGuess` are over `2^256` and `2^512`.
- Programming is charged: transcript points contain a root over fresh digests; leaf points
  carry a fresh salt; node hashes are queried, not programmed. Entries of discarded attempts
  are charged (`JunkGuess`, the `c·m·(q₁L+q₃L)/2^256` term).
- All format hypotheses of the BLAKE3 instance (`henc`, `hT`, `hnodup`, `hdisj`, `PassFail`,
  `JunkGuess`) are proved; leaf, node and absorb framing match the Rust's byte formats.
- `Covers` is joint (pins and all later rows together), and the coverage is used with the same
  coins and the same extended query that `layout.L` uses; no mismatch of `ℓ'`.
- Every field value the Rust opening sends has a row in `J` or `Lmap`; the eleven row kinds of
  `notes/coverage.md` section 1.2 are present, `foldRows`, the weights and the staging match
  `pcs/beep/mod.rs:773-831, 954-968`, and `recovery_viewCount = 1136` matches the Rust test.
- `goodCheck` is sound for `GoodS'` (not shown complete, and says so).
- `Placement` and `DataLayout` have no unsatisfiable field at the Recovery geometry.
- The first review's M1 to M5 stayed fixed: `sorts` is computable (`Prefix.lean:103`); the view
  records raw coins (`Schedule.lean:246-262`); the capstone docstring is conditional
  (`Prefix.lean:506-513`); the exact capstones name the seeded witness masking as out of scope
  (`Interactive.lean:47, 60-63`); `columnBits` is flagged as not determined
  (`Prefix.lean:189-192`).
- The fifteen working drafts say that they prove nothing or are superseded; none
  is cited as proved.

## 5. Not reviewed

- Proof bodies in general. Statements, definitions and axiom footprints were read; the kernel
  checks the rest. In particular the hybrids of `FiatShamirTrees.lean`, `ForgetLoop.lean`,
  `HiddenRun.lean`, and `Level0.forced`, `level_peel`, `covers_prod_of_peeling`, `RankCheck`.
- `ClaimLocal.lean`, `ClaimChain.lean`, `Claim.lean`, `Checks.lean`, `RecoveryBase.lean` and the
  stage files `Mask`, `Triple`, `Xor`, `Trace`: only as far as `ClaimTables.lean`,
  `Replay.lean`, `Schedule.lean` and `RecoverySource.lean` use them. The claim that the mask
  steps of rows 1 to 17 are the Rust's messages (`notes/schedule.md`) was not checked.
- What Hinoki's root reads in the Rust (M1 rests on the authors' statements).
- `NovelRows.lean`, `Novel.lean`, `RecoveryS.lean` beyond headers; `query_blindSq_of_simReachable`.
- The one-tree files and the off-path files `FiatShamirWork`, `JunkLoop`, `SaltSeed`,
  `WorkSchedule`, `Blake3WorkRetry`: module docstrings only.
- Byte-level agreement of `Transcript.encode` and of the Merkle node order with the Rust
  beyond the header format; `pcs/beep/commitment.rs`.
- Whether the harness's Rust transcription of `GoodS'` is the Lean predicate.
- The progress log, lines 80 to 1080 (titles only), `notes/schedule.md`,
  `notes/placement-s-impact.md`, the `pivot-*.md` notes.
- Files in progress by other agents: `GoodProb*`, `RankCheckComplete`, `FingerprintRows`,
  `Fp64Sum`, `Fp64Rows`, `ColumnSlices`, `RowsCong`, `ChunkHalted`, `RecoveryRomRetry`,
  `RecoveryRomMini*`, `LeavesOpen`, `FiatShamirOpen*`. Some of these address m1, m2, m7 and
  M3 item 1; none was read, and no finding above is marked fixed on their account.
- Any patch to `ClaimTables.lean` and its dependents made after the time stated at the top
  (the root record). If it changes what `hw` asks, M1 must be re-read against it.
- `CensusCheck`, `MetaCheck` and the repository scripts were not run; a full `--wfail` build
  was not repeated.

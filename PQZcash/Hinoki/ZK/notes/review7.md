# Review 7: the statements after the prune, the pruned check, the full zero-coin reject, BLAKE2s and Phase A

Independent review, read-only. Lean was read from the snapshot
(a scratch copy of 236 files, not in this PR), not from the live tree.
Line numbers of Lean files are those of the snapshot. Rust was read on the branch
`hinoki-zk-placement-s` of `zakura-core/common` (HEAD `8fd5d966` with its
uncommitted changes). Nothing was built and no proof was checked by a tool. Statements and
definitions were read; proofs were read only where a statement's meaning depends on how a
definition computes. The findings of reviews 3 to 6 are not repeated. That `hread`, `hcirc`
and `hrel` are hypotheses is a scope decision and is not a finding.

Counts: 0 blockers, 4 should fix, 9 notes.

No statement was found to be false or vacuous. All four should-fix items are prose that says
more than the Lean now contains, or leaves out something the reader of the headline needs. Two
of them are damage of the prune.

## 1. Findings

Categories: (a) error in a statement; (b) overclaim in prose; (c) model-versus-Rust difference
not listed in the notes.

### (a) Errors

None found.

### S1 (should fix; b, prune damage). The policy formulas of the search widths were pruned; four texts still say the widths are evaluated from them

Locations and text:

- `RecoveryPolicyBits.lean:12-13`: "This file transcribes the formulas of the policy, evaluates
  them at the policy of Recovery, and names the result `recoveryBits`."
- `RecoveryPolicyBits.lean:42`: "That the formulas below are those of the Rust is by reading."
- `RecoveryFinal.lean:28-29`: "`recoveryBits` (`RecoveryPolicyBits.lean`): the bits of the 18
  searches of the opening, by the formulas of the policy of the Rust."
- `RecoveryFinal.lean:420-421` (docstring of the headline): "The bits of the 18 searches of the
  opening are `recoveryBits`, the values of the formulas of the policy. The formulas are a
  transcription."
- `TrustBoundary.lean:3614-3615`: "the bit widths of the opening searches evaluated from a
  transcription of the Rust's policy".
- The working plan, lines 851-852: "the opening searches' bit widths evaluated from the Rust's policy".

What is wrong. The file now has three declarations: the literal list
`recoveryBitsList := [13, 17, 13, 17, 13, 17, 13, 17, 13, 18, 9, 16, 9, 16, 9, 16, 9, 18]`
(`:53-54`), `recoveryBits` and `recoveryBits_le`. The pre-prune file had `ceilLog2`, `johnson`,
`foldWork`, `batchWork`, `policyBits`, `johnson_recovery` and
`policyBits_recovery : policyBits 15 4 6 14 3 8 10 18 = recoveryBitsList` (backup
`pqzcash-zk-backup-2026-12-25-pre-prune.tar.zst`, `RecoveryPolicyBits.lean:57-110`). The prune
removed them as dead: no kept proof uses them. So no formula and no evaluation is in the tree,
and the widths of the headline are a literal. Review 5 closed its item "m-4 `bb` free" by
`policyBits_recovery` (`review5.md:535`); that closure no longer has its theorem. `prune.md`
does not name these declarations. The numbers themselves have independent support: review 6
ran the Rust policy and got the same 18 widths.

Smallest fix. Either restore the seven declarations from the backup and pin
`policyBits_recovery` (it is a statement a docstring refers to, so it is live in the sense that
matters), or change the six texts to "a literal list; review 6 compared it with the compiled
Rust; no formula of the policy is in Lean".

### S2 (should fix; b, prune damage). The docstring of `EventClose` cites a lemma the prune removed

- `Game.lean:90-92`: "Two laws are `ε`-close on events: neither gives any event more than `ε`
  above the other. This is the bound "the absolute difference of the two probabilities of every
  event is at most `ε`" (`eventClose_iff_abs`), without subtraction in `ℝ≥0∞`."

What is wrong. `eventClose_iff_abs` is not in the snapshot. It was at `Game.lean:178` before the
prune (backup) and is among the 11 declarations removed from `Game`. `EventClose` is the notion
of distance of the headline theorem, and this lemma was the only proof that it is the usual
"absolute difference at most ε for every event". Stage 2b of the prune (comments that name
deleted things) missed it. The definition itself (`Game.lean:93-95`) is correct and readable:
two one-sided inequalities for every set.

Smallest fix. Restore the lemma (about ten lines, with `hε : ε ≠ ∞`) and pin it, or delete the
parenthesis.

A scan of all docstrings for names of declarations that were removed since the backup found
only these two cases and `GoodS'` at `RecoveryRom.lean:175`, which is explained there as a
historical name.

### S3 (should fix; b and c). The cell-binding weights are a hash of a public seed in the Rust and a free function in the model; the headline's list of idealizations omits this

- `RecoveryFinal.lean:443-448`: "Three things are idealized. BLAKE2s under different
  personalizations, keys or tree parameters is taken to be independent random functions, and
  its compression function is not modelled. A block of the stream of the salts is a random
  function of the seed and the index; [...] And the caps above."
- `notes/hash-blake2s.md:340`: "Pads and weights are not on the chain of the final corollary."
- `notes/hash-blake2s.md` §5 item 3: "Pads, masks, the mixer and the key digests are not hash
  calls of the model." (weights not named)

What the Rust does. `BindingWeights::new` samples a 32-byte seed from the circuit transcript
(`crates/hinoki/src/proof/reductions/binary_sumcheck.rs:946-951`), and `apply` expands it with
`crate::suite::weights(&self.seed)` (`:958`): the root is BLAKE2s of the label
`Hinoki/S1/binary-weights` under the key `seed` (`suite.rs:31-33`), and block `i` is the block
function that every squeeze of a transcript uses (`suite.rs:73-79`). The seed is public: the
verifier recomputes it. This is the only call of `suite::weights`.

What the model does. The seed is the step `bindingSeed`, a sample of 32 bytes
(`Prefix.lean:309`). The weights are the argument
`bindWeight : Ctx … → List (Event …) → ℕ → F128` (`ClaimTables.lean:28-29`, `:298-299`), a
parameter of `finalRealGame` and `finalSimGame` that asks no oracle. So the weights are on the
chain of the final corollary, as an arbitrary function that does not depend on the oracles.

Why it is an idealization and not only a parameter. If the weights were derived by a function
independent of the five oracles, fixing that function and averaging would give the theorem as
stated. They are not: the blocks of the weights are values of the function that the model
calls `(.streamBlock, root ‖ i)`, at the root `K_seed("Hinoki/S1/binary-weights")`. An observer
of the Rust can compute that root from the published proof and ask the block function there;
the answers are the weights that the proof used. In the model the same query returns a value
unrelated to `bindWeight`. The fourth sentence of `Blake2s.lean:73-76` ("What the oracles leave
out") names `suite::weights` but explains it by "The pads of the prover are uniform randomness
of the model", which covers the masks and not the weights.

Size. I expect a faithful model to cost nothing visible: the prover and the simulator would
read (not program) the oracle at points under a fresh root, which adds rounds to `T` and a
`2^-256` term per squeeze for the root coinciding with another. This expectation is not a
proof.

Smallest fix. In `RecoveryFinal.lean:443` say "Four things", and add: "The weights of the cell
bindings are an argument `bindWeight` that asks no oracle; the Rust expands them from the
sampled binding seed by `suite::weights`, a keyed root and then the block function of the
squeezes, which the observer can ask." Correct `hash-blake2s.md:340` and §5 item 3, and
`Blake2s.lean:75-76`.

Answer to the question of the brief "is anything an observer can query left unaccounted":
yes, two things, of which only the first is written down. (1) The salt stream, with its three
terms `(queries + squeezes) / 2^256` that are stated in `Blake2s.lean:48-63` and are in no
bound. (2) The weights stream above.

### S4 (should fix; b). The headline docstring does not say that its geometry, schedule and word bound are those of a key at `aebabca8`, while its hash is that of `8fd5d966`, where no production key has them

- `RecoveryFinal.lean:290-291`: "Zero knowledge of the designed Recovery prover in the
  random-oracle model, with every parameter of the opening, of the schedule of the searches and
  of the distance fixed."
- `RecoveryFinal.lean:345`: "Numbers of the Recovery key: `hwords`, at most `29853` witness
  words; …"
- `RecoveryFinal.lean:385`: "`recoveryWorkChains` places the 414 searches of a Recovery proof
  among the squeezes by a table read off the Rust".
- `RecoveryFinal.lean:433-434`: "The oracles are those of the BLAKE2s suite that the Rust calls
  at `8fd5d966`".
- `TrustBoundary.lean:3610-3636`, the comment over the pins of the headline, has the same two
  halves.

What is wrong. The docstring names two revisions (`aebabca8` at `:324` and `:407`, `8fd5d966` at
`:433`) and never says which reading is from which. From the notes: the step list and the
profile are read at `aebabca8` (`Prefix.lean:15`), as are `Geometry.recovery` (`2^15` words, 37
and 28 queries, DEEP `6,6,5,5` and `5,5,5`), the 414-site table, `recoveryBits` and `hwords`;
the hash suite is that of `8fd5d966`; the zero-coin rule is that of the uncommitted branch. At
`8fd5d966` the keys have `2^16` or `2^17` words, 38 and 28 queries, 415 searches at N=2, and
"No production key satisfies `hwords`" (`rust-change.md` C3; `rust-drift.md` §2;
the working plan, lines 860-862, says "The end-to-end statement is still at the `2^15` geometry, which no
production key has"). So the object of the headline is a composite that exists at no revision
of the Rust. The working plan and a later pin comment (`TrustBoundary.lean:3812-3813`) say so; the
docstring that the project tells a reader to start from does not, and its phrases "the Recovery
proof" and "Numbers of the Recovery key" read as if a current key were meant.

Smallest fix. One bullet under "Scope" of `RecoveryFinal.lean:319`: "Revisions. The step list,
the profile, the geometry, the 414 sites, `recoveryBits` and `hwords` are read at `aebabca8`;
the hash suite at `8fd5d966`; the zero-coin rule on the branch `hinoki-zk-placement-s`. At
`8fd5d966` no production key has this geometry or satisfies `hwords`
(`notes/rust-change.md`, C3)." The same sentence in the pin comment.

### Notes

**N1 (note; b). At `2^16`, `2^17`, the key switch and for the Cantor basis, "the check" is
`goodCheckPruned` alone, not the check of the designed prover.** Since change 3 the check of an
attempt is `Decoder.good = goodWith (zeroBad E.rd) (checkOf …)`
(`RecoveryRom.lean`, `Decoder.good_eq_checkOf` in `GoodProbRom.lean`): the pruned check and
H0. The following bound or use the pruned check only:

- `KeyOpeningComplete.lean:17`: "This is statement 2 of three that are kept apart: completeness
  of the retry policy", with the table at `:36-43` and all `recovery16_…`, `recovery17_…`
  theorems on the event `{raw | goodCheckPruned … = false}`;
- `KeyOpeningHiding.lean:317-321` and the other `_checked_` capstones: the retrying prover
  whose check is `checkOf`, with no zero-coin reject;
- `CoinFreeCantor.lean:435-449`, `CoinFreeCantorExists.lean:265-279`,
  `TrustBoundary.lean:3761-3762` ("the check is the public check of the design"),
  `notes/cantor.md:24`.

Each statement is true as named ("the pruned check"). None is the rejection of an attempt of
the designed prover: the term `h0ExtraCount G / 2^128` is missing (85, 87, 89 at the three
sizes; pinned in `KeyOpeningRoom.lean`, used nowhere at the new sizes). At `2^15` it is in the
ROM chain (`159 / 2^128` in `RecoveryComplete.lean:244`). The number is immaterial (about
`2^-121` against `2^-106`). Hiding for the designed check at the new sizes is covered by the
`_pruned_` forms, in which the check is a parameter. Smallest fix: one sentence in each
docstring and in the table, or one corollary per size from
`Prune.goodCheckPruned_h0_fail_pins_prob_le` (`GoodProbRom.lean:80`), which is already generic.

**N2 (note; b). A stale numeral from before the BLAKE2s change.**
`RecoveryAtInstancePublish.lean:111-112`: "the distance is `N / 2 ^ 256` with
`N = 193987913 * 1549806152 ≤ 2 ^ 59`". With `T = 3 · 2 + 193465618` the factors are
`193989912` and `1549822144` (recomputed; the old factors are those of
`T = 2 + 193463623`). The theorem is unaffected: its proof uses the new numbers and
`≤ 2^59` holds (`2^58.06`).

**N3 (note; b, prune damage). A paragraph whose theorem was pruned.**
`RecoveryAtWorkBound.lean:35-37`: "With the caps of the model on the searches of the opening `T`
is about `2 ^ 35.2` and the bound is at most `1 / 2 ^ 142`." These are the numbers of
`recovery_sites_numeric_error_bound_le`, which had the hypothesis `bb i ≤ 24` and was removed
by the prune. Without that hypothesis the sentence contradicts the headline (`T` about
`2^27.5`, bound `1 / 2^150`). Fix: delete the sentence or add "for widths up to 24 bits; not
stated as a theorem any more".

**N4 (note; b).** `LayoutSFamily.lean:14`: "The members for the production keys are in
`OpeningInstances.lean`." No such file; they are in `KeyOpening.lean`.

**N5 (note; b).** `KeyOpening.lean:29-31`: "The geometries of `2 ^ 16`, `2 ^ 17` and of the key
switch are those of the production keys of the Rust at the pinned revision". Everywhere else
in the Lean "the pinned revision" is `aebabca8` (18 other places, for example `RecoveryFinal.lean:324`);
here it must mean `8fd5d966` (`rust-drift.md` §2 is "Measured at HEAD"). Name the revision.
`KeyOpening.lean:34`: "The Rust reserves 2048 words for pads at every size." True of the
committed code; the uncommitted branch has the selector `…-s/2560:` and accepts the `2^17`
member only with the region 2560 (`placement_s.rs`, `rust-placement-s.md`). The Lean member
`recovery17` agrees with that branch.

**N6 (note; b, stale, understates).** `RecoveryFinal.lean:395-400`: "The public check and the
pivots are of the model only. […] The Rust at the pinned revision has no such check and no pin
solve, and makes one attempt." True of `aebabca8`. The branch now has
`pcs/beep/public_check.rs`, run by the prover only, and a test of equal binding points in place
of the pin solve; the next bullet (`:401-411`) already describes the branch for the zero-coin
reject. Add one sentence with a pointer to `rust-placement-s.md` §4 and §9.

**N7 (note; b, stale, understates).** `RecoveryRomSqueeze.lean:37-39`: "The decoder that reads
the coins as the Rust does is not built here, and no instance shows that the hypotheses hold
together for wide challenges." The decoder is `RustDecoder.rustDecoder`, and
`RecoveryAtInstance.lean` is such an instance.

**N8 (note; b, prune).** `GoodProbScalarBound.lean:9` (title) and `:14`: "At the Recovery
geometry over `F128` this is `76 / 2 ^ 128`." The theorem with that numeral
(`recovery_scalarCheck_fail_prob_le`) was pruned; the generic `scalarCheck_fail_prob_le` and
`scalarCount` remain, so the number is a computation of the reader.

**N9 (note; b).** `RecoverySites.lean:40-56` says "Paths are under
`zakura-core/common/crates/hinoki/src`" and mixes line numbers of two revisions without
marking them (`transcript/mod.rs:67-73` and `suite.rs` are of `8fd5d966`,
`pcs/beep/mod.rs:741-976` of `aebabca8`). `Blake2s.lean:65-71` states the rule; the file itself
does not.

### (c) Model-versus-Rust differences not already in the notes

- The weights stream (S3).
- `public_check::check` returns `false` when `pins.len() < 2`; the Lean has the two pins in the
  geometry. No consequence.
- No other difference was found in the predicate, in the set of coins rejected, in the
  placement, or in the bytes hashed (section 2).

## 2. Checked and found sound

**A. The headline.**

- `finalRealGame` (`RecoveryFinal.lean`) is `fsOpenSeededGame` on `workProver₃`, built on
  `wideLayout = romLayout E D (tableModel …) piv Sat` (`RecoveryRomSqueeze.lean:85`), whose
  acceptance is `Decoder.good = goodWith (zeroBad E.rd) (checkOf …)` and
  `checkOf = Prune.goodCheckPruned …` (`GoodCheckCompact.lean`). So the real prover runs the
  pruned check and the full zero-coin reject. The decoder is `recoveryRustDecoder`
  (`RustDecoderLaw.lean:600`): `beta128`, heights 17 and 16, caps 64.
- `finalSimGame` takes neither `w` nor `Satisfies`; `workSimView₃` and `sqSimView₃` are
  functions of `x` and the randomness (`RecoveryRomWork.lean`, `RecoveryRomSqueeze.lean`).
- The hypotheses are jointly satisfiable: `RecoveryAtInstance.lean`,
  `FinalInstance.recovery_final_instance_rom_numeric_successOnly_finite_security` and
  `exists_recovery_final_rom_numeric_successOnly_finite_security` discharge every one (an
  artificial key: `Unit` statement and witness, empty circuit; the docstring says so).
  `RecoveryAtInstancePublish.lean` shows the real game of that instance is not silent.
- No hypothesis was found that assumes what should be proved. `hall₀`, `Ft`, `hend`, `D` are
  properties of parameters, and the instance proves them.
- The numerals, recomputed in Python
  (a scratch script `num.py`, not in this PR): the 18 opening searches
  take `164888594` blocks at the cap 128; all searches `193462686`;
  `T = (n₀ + 978) + (2 n₀ + 1954) + 193462686 = 3 n₀ + 193465618`; at `n₀ = 2^16`
  `T = 193662226`; `c · X · (2^21 + 8 T) = 2^105.53 ≤ 2^106`, so ε is `2^-150.47 ≤ 2^-150`. The
  instance's `1 / 2^197` at `c = 1`, `Q₁ = 0` holds (`2^-197.9`).

**B. The hash model against `suite.rs`, `transcript/mod.rs`, `pcs/commitment.rs`,
`proof/reductions/sumcheck.rs`.** Compared byte by byte and found equal: the personalization
`HinokiS1`; the framing `u64le(len label) ‖ label`; the seven label strings; absorb (marker 0,
length in 8 bytes, message); sample (marker 1, length, then the output absorbed); the squeeze
as digest, then root without key, then blocks; the work query of `grind`
(`digest ‖ bits u32 ‖ nonce u64`, leading zeros of the first 8 bytes) and of the circuit
transcript (a 32-byte sample as seed, `seed ‖ nonce u64`, 10 bits of the first 4 bytes); the
64-byte Pallas sample as one stream of two blocks; the node hash under `HinokiN1` on
`left ‖ right`; the salted leaf under `HinokiA1` on `salt ‖ row`, 16 bytes per element; the
salt of column `j` as block `j` of `suite::salts(seed)`.

- The block index: the Rust puts it in the node offset, the Lean in a 4-byte suffix of the
  message. `Blake2sCall.streamBlock` says so; `streamBlockQuery_inj` needs `i < 2^32`, and the
  Rust's index is a `u32`.
- `blake2sCall_injective` is about the map from the model's queries to the calls of BLAKE2s
  as far as their parameters differ. Its docstring says the keyed block of the salts is one
  call in the table and two in the Rust. It is the right map for the claim it supports.
- The ε accounting is what the notes say: the distance is
  `blake2sSaltSeedBound 17 16 c q₁ q₃ + blake2sOpenWorkBound 17 16 N₁ N₂ N₃ c q₁ q₃ 0`
  (`RecoveryAtWorkBound.lean:190`), the digest and the root of a squeeze are two more blocks of
  a stage, and they cost through `blake2sSeedBound N q = N (q + N) / 2^256` only. The
  observer's queries of the two stream contexts are queries of the transcript oracle and are
  inside its budget. What is not charged is in S3.

**C. The check and the zero-coin reject.**

- `CompactS.zeroBad` (`PlacementSRounds.lean`) tests exactly the coins of the three kinds of
  call of `Transcript::coins` in `pcs/beep/mod.rs` (first batch `pins + 1`; per fold the
  challenge and `points + 1`; at the switch `1 + pin claims + indices`). DEEP points, binding
  points and positions are tested in neither. Counts recomputed from `h0ExtraCount`:
  94, 96, 98, 113 with 85, 87, 89, 104 extra.
- `Prune.goodCheckPruned` and `public_check::check` were compared step by step (nonzero tests,
  `δ`, `θ`, the link and weight update, the fresh filter, ranks 2 and 3 against the 2 by 2 and
  3 by 3 determinants, the keys, `carries`, the next list, the singles, the prune rule, the
  halves of the weights). No difference beyond §4 and §9 of `rust-placement-s.md`.

**D. Generic geometry.**

- `Geometry.recovery16`, `recovery17`, `keySwitch` and `Family.recovery16/17/keySwitch`
  (`KeyOpening.lean`) have the counts of the test `the_family_has_the_members_of_the_design`
  of `placement_s.rs`. `Family.homeSlot` is `home_word`; `Family.padNum` has the order of
  `copies()`; the pad counts `120 C + 7 m₁ + F` are 1776, 2032, 2544, 1712.
- `hwords`: `63488 = 2^16 − 2048`, `128512 = 2^17 − 2560`, `6144 = 2^13 − 2048`, the inequality
  `data + region ≤ words` of the Rust. The hypotheses `H : StepFacts …` and `hall` of the
  per-size capstones have the form they have at `2^15`, where `H` is discharged for the table
  model (`ClaimTables.lean:1163`); no instance at the new sizes is in the snapshot, and the
  docstrings say `H` is a hypothesis.
- `KeyOpeningComplete.lean`: the events, the law `coinLawPins`, the condition
  `¬ HeaderBad` and the tree sizes (`2^18`, `2^17` and `2^19`, `2^18`, which are the rates
  `2^-6` and `2^-8` at these word counts) are what the docstrings say. Arithmetic recomputed:
  `1064 / 131045 = 38 · 28 / (2^17 + 1 − 28)`, `1064 / 262117`; the Tier-2 bound at `2^16` is
  `1.851 · 10^-4 ≤ 186 / 10^6` and at `2^17` `4.626 · 10^-5 ≤ 47 / 10^6`, from the numerals
  `531468`, `756`, `17172923070`, `1290010624`, `68700341556` and their `2^17` counterparts.
  `recovery16_checkRoom` and `recovery17_checkRoom` are proved, so the generic theorems are
  not vacuous there; `keySwitch_not_checkRoom` says what its docstring says.
- The three `example`s (`KeyOpeningComplete.lean:428`, `:456`; `KeyOpeningHiding.lean:252`) are
  word for word the statements of `recovery_goodCheckPruned_fail_pins_struct_prob_le`,
  `recovery_coinFreeBadPruned_prob_le` and
  `recovery_placementS_successOnly_pruned_hvzk_capstone`.

**E. The prune and the pin comments.**

- Every backticked name and every `*.lean` file in the `--` comments of the ZK part of
  `TrustBoundary.lean` (341 tokens) resolves in the snapshot; the three files `Blake3.lean`,
  `Transcript.lean`, `Merkle.lean` are those of `PQZcash/Hinoki/` and are described as such.
  No stale numeral was found there: `74 / 2^128` at `:3557` is used correctly, beside
  `159 / 2^128`; `7 / 10^4 + 1 / 2^197`, `1036 / 65509`, `687 / 10^6`, `8.3e-10` agree with the
  statements.
- Endpoints sampled with their witnesses, all present and pinned: the headline and its
  numeric form with `FinalInstance.exists_recovery_final_rom_numeric_…`;
  `recovery_final_instance_exhaustion_free_prob_le` and
  `…_one_attempt_silent_prob_le`; `exists_nv_rom_full_work_plain_rust_run_publishing_…` and
  `exists_pm_rom_full_work_plain_rust_run_publishing_…`; `exists_nv_workSimView₃_isSome`,
  `exists_pm_workSimView₃_isSome`; `Checks.exists_dualBasis`;
  `exists_selfTwisted_F128` with `exists_basis_recovery_pruned_complete`;
  `recovery16_checkRoom`, `recovery17_checkRoom`, `recovery15_checkRoom`;
  `KeyOpening.recovery16_fit`, `recovery17_fit`, `keySwitch_fit`;
  `Decoder.good_eq_checkOf`; `recovery_rustDecoder_hdec`; `recoveryWorkChains_valid`;
  `TablesMini.sat_exists`.
- Removed declarations on the chain of the headline were listed per file against the backup.
  Apart from S1, S2, N3 and N8 the removed ones are old endpoints, miniatures and unused
  lemmas. `cubePiv_solve_eq_none_iff` (the pin solve fails exactly on equal binding points)
  was removed and its docstring line with it; the claim of `rust-placement-s.md` §5 still
  follows from `pivotSolve_eq_none_iff` (`CompactS.lean:222`) and `pivotMatrix_cubePiv`.
  `recovery_site_counts` (`414 = 356 + 18 + 40`) was removed; `recoveryWorkChains_sites` and
  `hinokiCompactBits_length` remain. `rust-drift.md:169` and `review6.md:594` still cite the
  removed name.

**F. Cantor.** `exists_selfTwisted_F128` is about the same field `F128`, the same kind of
basis `ℕ → F128` with the module instance `zmodModule128`, and the same condition
`SelfTwisted β 3 8` as `recovery_goodCheckPruned_fail_pins_selfTwisted_prob_le`;
`exists_basis_recovery_pruned_complete` composes the two. The corollaries with
`74 / 2^128 + …` are not stale as statements: they bound the failure of `goodCheckPruned`,
whose scalar count is still 74. They are not the failure of the designed check (N1).

## 3. Not checked, and why

- No proof was checked and nothing was built; `#print axioms` is left to the pins.
- The Rust at `aebabca8` was not opened. The claims about it (a zero first fold challenge
  only at `pcs/beep/mod.rs:839-841`; the line numbers of the 414-site table) are unverified
  here. Review 6 ran that table.
- `rustDecoder`: that the coins it decodes from blocks are the challenges the Rust computes
  (which 16 bytes of a block, the order of the slots, the positions loop). Only the laws and
  the caps were read. The docstring of the headline lists this as a reading.
- `pallasOfBlocks` against `Fp::from_uniform_bytes`: by the docstrings only.
- The derivation of the Tier-2 bound (`PruneStruct.lean`, `PruneStructAny.lean`) and of
  `scalarCount`, `h2Count`, `goodCount`: only the arithmetic from the stated numerals was
  recomputed, not the counting arguments.
- Whether the label `"Halo2 BitZ binary cell bindings v1"`, absorbed before the binding seed,
  and the other absorbed constants are among the bytes that the parameters `ser`, `hdr`,
  `frame` stand for: these are arguments of the theorem, with length hypotheses only.
- `KeyOpeningRust.lean` of the live tree: outside the snapshot.
- `rust-change.md`, `rust-drift.md` and `coverage-general.md` were read in part only, for the
  facts cited above.

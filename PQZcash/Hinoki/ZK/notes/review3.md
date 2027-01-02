# Third independent review of `PQZcash/Hinoki/ZK`

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Status: COMPLETE. Reviewed: branch `fv-zk`, working tree of 2026-12-25. The reviewer wrote
none of the Lean and changed no file but this one. Scratch files:
not in this PR.

Marks: **[ran]** = checked by running Lean on a scratch file; **[read]** = concluded by reading
the Lean or the Rust.

## Summary

**Verdict.** No blocker. The three headline theorems are true statements with the standard
axioms only, their simulated game is free of the witness, and their docstrings say what they
prove: success-only HVZK in the classical ROM for a designed prover, not the Rust. What they
mean today is bounded by three major gaps, all at least partly disclosed by the authors.

* **M1 (MAJOR)** The real game's prover holds uniform shadow blocks; `SameRuns`, which removes
  them, is unproved for the Recovery prover. The endpoint is not yet about an implementable prover.
* **M2 (MAJOR)** `hgates` and `hrel` hold for no circuit with a gate; `GateRel` quantifies over
  every context and every pad list.
* **M3 (MAJOR)** Nothing shows an attempt ever passes at Recovery: pivots free, pin failure and
  step stops unbounded, `CoinFreeIndep` and `hz` unproved; the working plan counts one open item.
* m1 The observer is not given the number of attempts (timing is outside the statement).
* m2 The stop of the real game is the prover's flag; `ChunkHalted` is not wired (review 2 m7).
* m3 `εint = 0` holds for ideal uniform pads; the sampling term is not in ε (review 2 m4).
* m4 The loop caps are in the model; `2^-280 + 2^-380` is proved but not in ε.
* m5 The "non-vacuous" instances prove `romFailProb < 1` for one simulated interactive
  attempt, not that either hashed game ever publishes.
* m6 The "Recovery key" form leaves the opening geometry free; no endpoint at `Geometry.recovery`.
* m7 Stale or loose prose in the working plan, the progress log, `assembly.md` §19, two census comments.
* n1–n5 Notes: degenerate miniatures; the vacuous instance still pinned; `hz` vs constant binding
  points; "computable" is relative to parameters; searches match the Rust, one transcript only.

ε = `blake3SaltSeedBound + blake3OpenBound … 0`, evaluated nowhere in Lean (hand estimate at
Recovery: about `2^-164` for `2^10` attempts and `2^64` queries per oracle). Fidelity: no mismatch
beyond the authors' lists in the pieces compared. Review 2: M1 closed; m3, m4, m7, m8, m9 open.

## Q1. The exact statement of the headline theorems

`Recovery.recovery_model_rom_full_rust_run_successOnly_finite_security`
(`RecoveryRomFullRust.lean:109`; the Pallas form at `:170`, the key form at `:297`), unfolded **[read]**:

```
EventClose (fsOpenSeededGame twoSeedInput … (fullProver₃ …) (sqRules₃ …) c (loopState μ …) (romGood₃ h₁ h₂) pre post)
           (fsOpenRunGame (blake3LayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c (sqSimView₃ … x) pre post)
           (blake3SaltSeedBound h₁ h₂ c q₁ q₃ + blake3OpenBound h₁ h₂ n₁ n₂ n₃ c q₁ q₃ 0)
```

* `EventClose p q ε` (`Game.lean:129`): for every set `s` of outcomes, `p s ≤ q s + ε` and
  `q s ≤ p s + ε`. Two-sided, on `PMF (Option β)`; `none` is an outcome like any other.
* Real game (`SaltSeedOpen.lean:95`, `SaltSeed.lean:105`): draw `c` independent prover states
  from `μ`; run `twoPhase pre (retryLoop Option.isSome c (seededTry …)) post` against ONE lazily
  sampled oracle. An attempt draws a pair of 32-byte seeds, expands the salts of both trees
  from them through the stream oracle, and runs `honestTry₃` (`LeavesOpen.lean:1020`). `pre`
  runs before the prover, `post` after, on the same cache; `post` is given
  `Option Blake3Proof₃`: the proof of the first passing attempt, or `none` after `c` failures.
  A failed attempt publishes nothing; its queries stay in the cache.
* Simulated game (`FiatShamirOpenRun.lean:74`): draw `ρ : Fin c → R` uniformly; attempt `k`
  evaluates the FUNCTION `sim (ρ k)`; on `some v` it programs the oracle (`fsPass₃`), on `none`
  it touches nothing. Outcome `none` of the whole game is a programming failure.
* The observer sees: the statement `x` (fixed before the oracle, non-adaptive), the oracle
  before and after, and the one published proof. It does not see: the number of attempts, the
  seeds (never published), the salts of unopened leaves.
* ε as a formula: `blake3SaltSeedBound` (`SaltSeedBlake3.lean:225`) plus `blake3OpenBound`
  (`Blake3Open.lean:403`) with interactive error `0`.
* ε as a number: **not evaluated anywhere in Lean** (review 2's m8, still open). Reviewer's
  hand estimate, not checked by Lean: at Recovery (`h₁ = 17`, `h₂ = 16`, caps `K₀ = K₁ = 64`,
  so `hk` needs wide challenges of `k ≥ 64` blocks) the dominant terms are
  `c · 2^18 · (q₁ + q₃) / 2^256`, so about `2^-164` for `c = 2^10` and `2^64` queries to each oracle
  (`c · 2^18 · 2^65 / 2^256`, the other terms are smaller).

**The simulated game is free of the witness.** `sqSimView₃` (`RecoveryRomSqueeze.lean:282`)
is `simAttempt E Why D piv x ρ` (`SimRun.lean:464`) mapped through `Rounds.splitView`,
`stageView`, `compressView`; none of `Src`, `Cm`, `M₀`, `Sat`, `w` is an argument **[read]**.
In the key form the public data `recoveryPallasCompiled … data …` syntactically takes the
witness-bit function `data`; it does not depend on it: the term with `data` replaced by a
function on `Wit := Empty` is equal by `rfl` **[ran]** (`Wit1.lean`).

**What the real prover gets that it should not:** the shadow blocks, M1.
**What the observer gets less of than a real observer:** the number of attempts, m1.

## Findings

No BLOCKER was found: no headline statement was found false or vacuous, and each says what
its docstring says, with the reservations below.

### M1 (MAJOR, disclosed, still open). The real game's prover holds uniform "shadow" blocks that no implementable prover has; removing them is unproved for Recovery

Evidence **[read]**. The state of `fullProver₃` (`RecoveryRomFull.lean:89`) is
`((ProverTape × pads) × (Fin (ws₁++ws₂++ws₃).length → Fin k → Block)) × (Fin ws₂.sum → Block) ×
(Fin ws₃.sum → Block)`; the law `loopState …` (`PositionsLoop.lean:609`) draws the last three
components uniformly. `loopProver₃` continues after an early stop of a positions loop with
`completeTape ω.2.1 b₂`, that is with the private shadow blocks in place of oracle answers, and
the prover of the wide rounds reads shadow blocks for the squeezes of a group that the
transcript never made. The module docstring of `PositionsLoop.lean` says so ("Nothing here
assumes it"). `ShadowFree.lean` removes the shadows under `SameRuns` (line 195) and its header
says "It does not prove the hypothesis `SameRuns` for the prover of the Recovery proof".
`ShadowUnread.lean` proves the decoder does not read them; nothing proves it for the messages.

Meaning. The theorem titled "Zero knowledge of the designed prover" is a statement about a
prover whose later messages may be functions of blocks that are neither in the transcript nor
derivable by a verifier. If the messages of `G` do read a shadow block, the proof published
by the model is not one the designed prover could produce, and the theorem then says nothing
about the designed prover. The error from this modelling step is unproved (class (c) in the
error table), not zero by a theorem.

Smallest fix. Prove `SameRuns` for `fullProver₃` (in progress by others in `ShadowFreeRust*`,
not reviewed here) and restate the three endpoints on the shadow-free prover; until then put
"with uniform shadow blocks in the prover's state" in the bold first sentence of the three
docstrings, not only in the list at the bottom of the module docstring.

### M2 (MAJOR, disclosed). `hgates` and `hrel` are discharged for no Hinoki circuit; the relation of the Pallas and key forms is a hypothesis

Evidence **[read]**. `recovery_pallas_rom_full_rust_run_…` and `recovery_key_pallas_…` take
`hgates : … Source.GateRel …` and `hrel : … Pallas.Relation …`. `Source.GateRel`
(`RecoverySource.lean:419`) quantifies over every context `ctx` and every list of pad events,
not only those along the schedule; it is discharged only at the miniature
(`RecoveryRomFullPallasMini.lean`), where the binary circuit has no gate and the statement is
trivially true. `Satisfies` is a free relation. Open question 1 of the progress log says the same.

Meaning. The key form is "for every relation and circuit description for which these two
facts hold"; that they hold for the Recovery circuit of the Rust is not shown, and the strong
quantification of `GateRel` (all contexts, all pad lists) is the kind that could be false for
a real circuit while true for the empty one.

Smallest fix. Prove `GateRel` for one circuit with at least one gate at the miniature (so the
quantifier shape is exercised), and say "for no circuit with a gate" next to "discharged at
the miniature" in the census comment.

### M3 (MAJOR, completeness; partly disclosed). Nothing shows that the designed prover ever publishes a proof at the Recovery parameters, and the plan counts one open item where there are four

Evidence **[read]**, with the satisfiability of the numerals **[ran]**.

* The pivots `piv`, the header reading `R`, the placement `S` and the data layout are free
  parameters of all three headline theorems; the key form's docstring says "no hypothesis asks
  that a passing attempt exists for them". For pivots on which the pin map is singular every
  attempt fails and the theorem is true and empty. This is exactly how the earlier instance
  was vacuous (`mini_rust_pivotSolve_eq_none`).
* The failure of one attempt is `pinFailProb + checkFailProb + stepStopProb`
  (`RecoveryRomRetry.lean:153-165`, `doneFailProb_eq`, `doneFailProb_eq_split`).
  - `checkFailProb`: bounded at Recovery by `recovery_rust_check_fail_indep_prob_le`
    (`RustDecoderLaw.lean:676`), about `1.6893e-6`, **conditional on `CoinFreeIndep`**
    (unproved; numerical evidence from a C program, the progress log, lines 1900-1906) **and on `hz`**
    (the binding points of the header are uniform). `hz` is discharged for no header reading:
    every `HeaderReading` in the tree (`miniReading`, `nvReading`, `pmReading`) has constant
    binding points, for which `hz` is false.
  - `pinFailProb`: `recovery_pinFailure_prob_le` (`RecoveryRetry.lean:260-275`) needs a nonzero
    determinant polynomial; its docstring: "No frame, pivots or polynomial of Recovery are
    given here, so the three hypotheses are open for Hinoki." No pivots on `recoveryS` are
    exhibited anywhere.
  - `stepStopProb`: "the rate at which the step list stops is not bounded"
    (`TrustBoundary.lean:2088-2089`).
* The working plan (lines 874-875) says completeness "rests on one unproved statement about query positions".
  The progress log (lines 2039-2042) calls the check bound "Completeness for this decoder".

Meaning. The number `1.69e-6` is the failure rate of the public check alone, after a pin
solve that succeeded and a step list that did not stop, under two unproved hypotheses. No
statement in the tree gives a positive lower bound on the probability that one attempt of the
designed prover passes at the Recovery geometry. The zero-knowledge theorems are not affected
as statements; their content at the real parameters is.

Smallest fix. In item 4 of the working plan list the four open items (`CoinFreeIndep`; `hz` for a
reading with sampled binding points; pivots on `recoveryS` with a nonzero determinant
polynomial; a bound on `stepStopProb`). Give one `HeaderReading` whose `z` reads header coins
and prove `hz` for it, so that the completeness hypotheses and the ZK hypotheses are shown to
hold for one and the same reading.

### m1 (MINOR). The observer is not given the number of attempts

Evidence **[read]**. `post : Option Blake3Proof₃ → …` (`SaltSeedOpen.lean:95`,
`FiatShamirOpenRun.lean:74`). The failed attempts' oracle queries are in the cache `post`
reads, in the real game (the simulator's failed attempts query nothing; that difference is
inside ε: the queries are at fresh seeds and digests). The count itself, which a network
observer learns from timing, is not an output of either game.

Meaning. The theorem does not rule out that the number of retries depends on the witness.
By the structure of the proof it very likely does not (the simulated loop has the same shape
and the coupling is per attempt), but the statement proved does not say it.

Smallest fix. Return `(attempt index, proof)` from both retry loops, or state in the scope
paragraph that timing is outside the statement.

### m2 (MINOR, review 2's m7, still open). The stop flag of the real game is the prover's

Evidence **[read]**. `sqRules₃ = loopRules … Rounds.flagStop d₂ d₃` (`PositionsLoop.lean:513`)
stops when the prover's message carries the halt flag, `halt (G.rounds ω.1 [] b)`, a function
of the prover state. `ChunkHalted.lean:1-80` proves the flag is a public function of the
transcript only under `Timely` and `Ready`, and that file is not connected to an endpoint.
`optSer` (`RecoveryRomSqueeze.lean`) does not encode the flag in the hashed message.

Meaning. In the model a halted attempt is one the prover declared halted. The designed
prover's check `goodCheck` is public by construction, but that the flag in the model IS that
public check, and not also a function of secret data, is what `ChunkHalted` would give and is
not threaded to the endpoint. Since the theorem is proved, a secret-dependent halt cannot
leak through the published proof; it can only leak through the attempt count (m1), which the
statement does not cover.

Smallest fix. Wire `ChunkHalted` to `fullProver₃`, or list `Timely`/`Ready` as open in the
endpoint docstring.

### m3 (MINOR, review 2's m4, still open). `εint = 0` is by modelling; the pads are exactly uniform

Evidence **[read]**. `recovery_wide_rounds_successOnly_hvzk_error_bound`
(`RecoveryRomSqueeze.lean`) has interactive error `0` because the coin laws are `ℰ.laws`, the
laws of the coins decoded from uniform blocks (`tapeErr_zero`). That part is legitimate: it is
the law the hashed protocol has. But the pads in `μ` are `uniform (S.PadIdx → F128)` and the
Pallas pads of the model are uniform field elements, while an implementation derives them
from a seed and reduces 64 bytes modulo `p` (`pallasOfBlock`, law `castLaw (2^512)`). The
term for sampled Pallas pads (`Sampling.lean`) is not in ε.

Meaning. ε is the error of a prover with ideal private randomness. Fine for a designed prover
if the design says "sample pads uniformly"; it should be said once in the endpoint docstring.

### m4 (MINOR). The cap of the positions loops is in the model; its distance from the uncapped loop is proved but not in ε

Evidence **[read]**. `loopPos` (`RustDecoder.lean`) returns `firstSet`, the first `q`
positions, when `K` blocks did not give `q` distinct positions. `LoopCap.lean` proves the
probability of reaching the cap is at most `2^-280` and `2^-380` at Recovery
(`capBound_recovery₀/₁`). ε of the headline does not contain these terms, and no theorem
states closeness of the capped game to an uncapped one. The Rust loop (`pcs/beep/mod.rs`,
`positions`: `while indices.len() < count`) has no cap.

Meaning. Error class (b): bounded by a proved term that is not composed into ε. Negligible in
size, but the statement is about the capped prover, and at the cap the capped prover publishes
a proof with the fixed positions `0 … q-1`.

### m5 (MINOR). The non-vacuity instances do not show that either hashed game publishes a proof with positive probability

Evidence **[read]**. `NvFullStatement` (`RecoveryRomFullRust.lean:427`) is the conjunction of
`romFailProb … < 1`, `∃ ρ, (sqSimView₃ … ρ).isSome`, and the endpoint's `EventClose`.
`romFailProb` (`RecoveryRomRetry.lean:190`) is
`doneFailProb (replay P header) E.laws D E.frame piv (uniform …) E.good x`: the mass of `none`
of ONE simulated INTERACTIVE attempt. It is not the probability that `fsOpenSeededGame`
returns no proof. `romFailProb_lt_one_of_ones` (`RecoveryRomRustPass.lean:210`) proves `< 1`
by exhibiting one point of the support (all challenges `1`), so the passing probability it
establishes is only `> 0`, with no value; `EventClose` with ε > 0 therefore transfers nothing
to the real hashed game. The header of `RecoveryRomRustPass.lean` says this ("nothing is
proved about the probability that the hashed prover publishes a proof"). The census comment
(`TrustBoundary.lean:3957`) says "a passing branch of nonzero probability" without saying of
which object, and the theorem titles say "a passing branch that is not empty".

Meaning. The instances show: the hypotheses hold together, and the simulator function is not
constantly `none`. They do not show that the real game of the theorem ever outputs a proof.
Since no value of the passing probability is proved, the conjunction does not exclude that
the hashed real game outputs a proof with probability below ε. This is
the same kind of gap as the one that made `RecoveryRomRustMini` vacuous, one level down.

Smallest fix. At the miniature prove that the real game `fsOpenSeededGame …` puts positive
mass on `some _` (exhibit a prover state, seeds and an oracle on which `honestTry₃` passes),
and name the object in the census sentence.

### m6 (MINOR). The "Recovery key" form is not at the Recovery opening: geometry, placement, tree heights, caps and widths are free, and no corollary instantiates them

Evidence. In `recovery_key_pallas_rom_full_rust_run_…` (`RecoveryRomFullRust.lean:297`) only
the profile `Profile.recovery [2,3,4,5,3] slackBits`, the addresses `recoveryAddresses W` and
the Pallas tables are fixed; `G`, `S`, `DL`, `piv`, `h₁`, `h₂`, `K₀`, `K₁`, `k`, `β`, `R`, `fq2`,
and also `limbs`, `gate`, `circuit`, `gateWeight`, `bindWeight` are variables **[read]**. No
ROM endpoint is stated at `Geometry.recovery` or `recoveryS`: the only mentions in the
endpoint files are the lemmas `recovery_groupWidths` and `recovery_squeezes`
(`RecoveryRomRust.lean:162-174`), used by the completeness bound alone (grep) **[ran]**. The
numerals do fit: those lemmas prove the group widths `[9,14,13,12,7,2,64,45,12,12,7,64]` at
caps 64, the stage sums `n + 55`, `66`, `140`, and `hk` with `k = 64` (confirmed by `#eval`);
`queries₀ = 37 ≤ 2^17`, `queries₁ = 28 ≤ 2^16`, `0 < queries₁` by `decide` **[ran]**
(`Geo.lean`).

Meaning. The hypotheses are not shown to hold together at the real sizes; the only joint
instances are miniatures with trees of two columns. Nothing found suggests they fail.

Smallest fix. A corollary at `Geometry.recovery`, `recoveryS`, `recoveryLayout`,
`Novel.beta128`, `h₁ = 17`, `h₂ = 16`, `K₀ = K₁ = k = 64` with `hk`, `hq`, `hq₀`, `hq₁`
discharged, leaving `R`, `hall`, `piv`, the circuit facts and the budgets.

### m7 (MINOR). Prose that is stale or claims more (or less) than the Lean

All **[read]**.

1. The working plan, lines 874-875, "one unproved statement": see M3.
2. The working plan, lines 847-878 (status after the third pass) names
   `recovery_pallas_rom_full_run_…`, not the `_rust_` forms, says "an abstract decoder (the
   exact one is in hand)" and "The assembled form has no non-degenerate instance yet", and its
   list "what it still does not say" omits the shadow blocks (M1), the prover's flag (m2) and
   the exactly uniform pads (m3). The progress log (line 2086) calls the instance "non-degenerate"; the
   instance has trees of two columns with both columns opened, constant binding points and the
   empty message encoding.
3. The working plan, lines 3-8: "Compact joint hiding and the ROM lift are open. No Lean endpoint for either
   is claimed here." Contradicts the status sections of the same file.
4. `TrustBoundary.lean:3957-3958`: "a passing branch of nonzero probability" does not say that
   the probability is that of one simulated interactive attempt (m5). The titles of
   `RecoveryRomFullPallasMini.lean:9` ("is not vacuous") and of the `exists_…` docstrings ("a
   passing branch that is not empty") have the same gap.
5. `TrustBoundary.lean:246-248`: "The simulated law of the random-oracle endpoint has only
   `assert_axioms` pins, which do not show an algorithm." Stale in the other direction:
   `simAttempt`, `sqSimView₃`, `fullSimProg₃`, `workSimProg₃` are now pinned
   `assert_computable … +choice`.
6. `notes/assembly.md` §19 is behind the code: its ledger has `hK`, `hpos`, `hsq` "open at the
   sizes of Recovery" (now proved for `rustDecoder`), "the theorem with searches has no
   Recovery prover" (`RecoveryRomWork.lean` has one), "No instance of the Pallas corollary is
   given" (`RecoveryRomFullPallasMini.lean`). It understates; it does not mention the `_rust_`
   endpoints at all.
7. The progress log, line 2039: "Completeness for this decoder … about 1.6893·10^-6" is the check
   alone (M3).

No sentence was found that calls the theorem a statement about "the Rust prover" or that
drops "success-only". The three headline docstrings, the module docstrings and the census
blocks at `TrustBoundary.lean:3611-3619, 3733-3744, 3795-3805, 3957-3965, 4099-4109` say
designed prover, success-only, and list the differences. The docstrings of the `_rust_` forms
delegate "non-adaptive, one proof, classical oracle" to the theorem they specialize; a reader
of the headline alone does not see those words.

### n1 (NOTE). Degeneracies of the miniatures, all disclosed

`nvSer`/`pmSer` are the empty encoding (every message is hashed as the empty string; `hser`,
`hserO` are only length bounds `< 2^64`, so this is allowed); `h₁ = h₂ = 1` with both positions
of each level opened; the binding points do not depend on the header; `Stmt = Unit` in the
Pallas miniature; the binary circuit has no gate; the dual basis comes from `exists_dualBasis`
**[read]**.

### n2 (NOTE). The vacuous instance is still pinned

`RecoveryRomMini.mini_rom_rust_run_…` and `exists_mini_rom_rust_run_…`
(`TrustBoundary.lean:3944-3945`) are kept, with a comment that says they are vacuous
(`:3798-3802`) and with `mini_rust_pivotSolve_eq_none` pinned. Honest; deleting the two
theorems or renaming them `…_vacuous` would remove the chance that someone cites them.

### n3 (NOTE). `hz` and the ZK instances are about different header readings

Covered in M3: the instances take constant binding points (so that the pin solve can be
decided by hand), completeness takes uniform ones.

### n4 (NOTE). "Computable simulator" is relative to its parameters

`assert_computable X +choice` (`PQZcash/Meta/AxiomCheck.lean:452-512`) checks: `X` is a safe,
non-`partial`, non-`noncomputable` `def` with no compiled-body override, and its axioms are
within `propext`, `Quot.sound`, `Classical.choice`. `simAttempt`, `simCoins`, `simMsg`,
`simLift`, `attemptSimRun`, `pivotSolve`, `goodCheck`, `Decoder.good`, `ColumnReader.ofSlices`,
`fsPass₃`, `fsForgetSim₃`, `fsOpenSimProg`, `blake3LayoutFormat₃`, `compressView`,
`wideSlices`, `sqSimView₃`, `fullSimProg₃`, `rustDecoder`, `rustCode`, `stop₂`, `stop₃`,
`workSimView₃`, `workSimProg₃`, `recoveryPallasCompiled` are pinned `+choice`; `zeroBad`,
`stageView`, `Rounds.splitView` without a flag **[read]**. `#print axioms` of `simAttempt`,
`sqSimView₃`, `fullSimProg₃` gives the three standard axioms **[ran]**. What this does not
show: a running time; that the parameters (the decoder, the compiled relation, the basis) are
computable at an instance (at the miniatures the basis comes from `exists_dualBasis`, a pure
existence); and `fsOpenRunGame` itself is a `noncomputable` law (a uniform draw over
`Fin c → SimRand`, with the deliberately noncomputable `Fintype F128`,
`Fields/Binary128.lean:38`). `SimRun.lean` says the first two.

### n5 (NOTE). The searches: byte-level match, one transcript only

`Transcript.workQuery` is `(openingWork, digest[0..32] ++ bits_le32 ++ nonce_le64)`, accepted
if the first 8 bytes little-endian have `bits` leading zeros, and the nonce is absorbed in 8
bytes: equal to `work_seed`/`valid_work`/`grind` (`transcript/mod.rs:82-120`), context string
"Halo2 BitZ opening proof of work v1" (`Blake3.lean:187`). `Transcript.circuitWorkQuery` is
`(circuitWork, seed32 ++ nonce_le64)` after a 32-byte sample that is absorbed, test on 4
bytes with 10 bits: equal to `work`/`valid_work`/`grind` of `proof/reductions/sumcheck.rs:45-63`,
context "zcash/halo2-blake3-bitz/work/v1" **[read]**. `recovery_model_rom_work_run_…` uses the
first only, in one transcript, with a cap for every search and failure at the cap; the
circuit search is not a round kind; the miniature's simulator is not shown to return a view
(all disclosed: `RecoveryRomWork.lean:37-57`, `TrustBoundary.lean:4099-4109`). The internals
of `SearchTape*.lean` and `OpenWork*.lean` were read at the level of statements only.

## Q5. Fidelity to the Rust's transcript (what was compared, by reading both sides)

| Piece | Rust | Lean | Result |
|---|---|---|---|
| Absorb | `absorb_slice`: `[0] ‖ len_le64 ‖ msg` (`transcript/mod.rs:36-38`) | `Entry.bytes` (`Transcript.lean:89`) | equal |
| Sample | update `[1] ‖ len_le64`, XOF, then update with the output (`:64-70`) | `sampleQuery` = history `++ 1 :: encodeU64 n`; entry `sampled` with tag 1 and length | equal; the model always asks for a 64-byte block and uses a prefix |
| Field coin | `field()`: 16 bytes, `F128::from_bytes` | `f128OfBlock`: first 16 bytes LE (`BlockField.lean`) | equal, with `len = 16` in the layout (a parameter) |
| Opening order | `prove_or_verify` (`pcs/beep/mod.rs:741-976`) | `cellOf`, `groupWidth`, `stage₁..₃` (`RustDecoder.lean:197-443`) | equal group by group; at Recovery the widths are `[9,14,13,12,7 | 2,64 | 45,12,12,7,64]` **[ran]** |
| `gamma` | `points(n)`: `n` separate samples | `n` slots of the group | equal |
| Switch | new root, `points(binding_samples)`, pin claims, `positions`, columns, siblings, salts, `gamma(1+pins+queries)` (`:870-954`) | stage 2 = `[switchPins, K₀]`, second root before it; `openingEntries` then stage 3 | equal |
| First opening | each field by `absorb_fields` (one frame each), each sibling, each salt (`:602-607`, `:655-661`, `:918-926`) | `openingEntries` (`Blake3Open.lean:63-65`): columns field by field, siblings, salts | equal |
| Positions | `while len < count { insert(field().bits() as usize & (positions-1)) }`, sorted set (`:687-693`) | `posOfBlock h`, `stageStop`, sorted | equal up to the cap (m4) |
| Salts | keyed BLAKE3 XOF under a fresh 32-byte seed, 32 bytes at `32·j` (`pcs/commitment.rs:599-613`, `pcs/beep/mod.rs:423-425`) | stream oracle keyed by (seed, block index), two salts per block | equal as an idealization (disclosed, `SaltSeedBlake3.lean:60-67`) |
| Chain boundary | `exchange` (`pcs/mod.rs:333-345`): context, root, binding, frames, tags; ring switch absorbs the reduction bytes (`:374`); opening absorbs a second sampled context | `rustChains` (`Blake3Chains.lean:714-748`): `pre = [linkContext]`, root at offset 41, `post` | equal in shape; the header bytes `stmt`, `post`, `postO₁`, `postO₂`, `frame`, `len` are parameters |
| Compact search, circuit search | see n5 | see n5 | equal; not in the headline |

No mismatch was found that is not in the authors' lists (`RecoveryRomFull.lean:37-55`,
`RecoveryRomFullRust.lean:41-50`, `Blake3Chains.lean:75-86`, `SaltSeedBlake3.lean:58-67`,
`PlacementSRounds.lean:722-725` for the zero coins). Two remarks that are consequences of
listed items rather than new mismatches: the headline is stated for every valid `ChainLayout`
and every `ser`, and `rustChains` with the Rust's header bytes is never instantiated; and the
published `Blake3Proof₃` holds the prover's messages only as `ser m`, so at the miniatures
(empty encoding) the published proof holds roots and openings and no message.

Not compared byte for byte: the salted-leaf and node formats (`Blake3Format.lean`, covered by
review 2), `final_rows` (the last opening omits one lane on the wire; nothing is sampled
after it, so no query differs), the fp64/ring-switch/circuit transcripts beyond the chain
headers.

## Q6. Trust base

* `#print axioms` **[ran]** (`Ax1.lean`, `Ax2.lean`): see the axioms table. Every headline
  theorem and instance: `propext`, `Classical.choice`, `Quot.sound` only.
* `grep` over `ZK/*.lean` **[ran]**: no `sorry`, `native_decide`, `axiom`, `unsafe`,
  `implemented_by`, `@[csimp]`, `opaque`, `partial`, `extern`.
* `set_option` overrides: `maxRecDepth 100000` twice in `GoodCheckExample.lean`, `10000` once
  in `GoodProbScalar.lean`, `4096` once in `RecoveryRomFullPallasMini.lean`. No
  `maxHeartbeats`.
* `decide +kernel`: Blake3OpenWork 6, GoodCheckExample 10, LoopCap 2, NovelCheckMini 3, Novel 2,
  Prefix 4, RecoveryCompact 1, RecoveryRomFullRust 2, RecoveryRomRustPass 2, RustDecoderBias 1,
  Sampling 4, SearchTapeOverflow 6. Kernel-checked; no `Lean.ofReduceBool` in any footprint.
* `Classical.choose` occurs at `Trace.lean:441-442` only, inside a proof (`have hf`), not in
  data.
* Simulator pins: n4.

## Q8. The designed prover as a design

* A public halt that depends on secret data: the model's halt is the prover's flag (m2). The
  check `Decoder.good` itself reads the header, the pins, the public state and the opening
  coins only **[read]** (`E.good D hd h (hd, pub, oc)`), and `zeroBad` reads coins only.
* A check that reads the witness: none found. `goodCheck` reads `D.extend (replay.query pub)`,
  a public query.
* Retry behaviour that leaks: the per-attempt failure probability equals the simulator's in
  the interactive model (`recovery_sim_fail_prob_eq`, `RecoveryRomWorkComplete.lean:147`), so
  it is witness-independent there; the hashed games do not output the count (m1).
* The simulator needing the number of attempts: it does not. `fsOpenSimProg` runs its own
  retry loop with the same cap `c` on its own randomness.
* What an implementation could not do: hold shadow blocks (M1); cap the positions loop by
  opening positions `0 … q-1` (m4; an implementation would fail the attempt instead); draw
  exactly uniform Pallas pads (m3). What it would do differently: draw the second seed at the
  second commitment (not at the start), which the model does not prove equivalent
  (`SaltSeedBlake3.lean:58-61`).
* What the design has not been shown to do: pass (M3).

## Status of review 2's findings

| Review 2 | Now |
|---|---|
| M1 `RootRel` unsatisfiable for Hinoki | Closed in the headline: no root identity in the relation; `hroot` identifies the public root with the forest's and is `rfl` at the key. What replaced it (`hgates`, `hrel`) is M2 here. |
| M2 the prover is the designed one, not the Rust | Still true; now stated in every headline docstring and census block. Open as a fact, closed as an overclaim. |
| M3 five transcript differences | Early opening, seed salts, one round per squeeze with the positions loop, chains: in the model. Proof of work: only in the one-transcript theorem. Open: PoW over chains, caps, header bytes. |
| m1 simulator a law | Closed up to n4. |
| m2 no instance | Instances exist; see m5 for what they show. |
| m3 pivots free, pin solve | **Open** (M3 here). |
| m4 `εint = 0`, uniform pads | **Open** (m3 here). |
| m5 rows 1–17 free, m6 `ColumnCode` unconstrained | Closed for the Pallas model and `rustCode` (`rustCode_reads`, `rustCode_earlyPos` proved). |
| m7 the stop flag is the prover's | **Open** (m2 here). |
| m8 bound not evaluated | **Open**: no numeral for ε at Recovery in Lean. |
| m9 stale docs | **Open** in new places (m7 here). |
| m10 pins, m11 assembly sentence | Not rechecked. |

## Tables

### Hypotheses of the three headline theorems

"Real" = satisfiable at the Recovery parameters; "Public" = about public data only.

| Hypothesis | Form | Says | Real? | Could be false there? | Public? | Discharged where |
|---|---|---|---|---|---|---|
| `hq₀`, `hq₁` | all | `queries ≤ 2^h` | yes, 37 ≤ 2^17, 28 ≤ 2^16 **[ran]** | no | yes | miniatures; `decide` |
| `hL : L.Valid` | all | chain headers short, root at `L.off` | yes | no | yes | `rustChains_valid` (generic), `miniChains` |
| `TF : TableFacts …` | model | the table model's structural facts, several over reachable states | via the Pallas form | n/a | no: it is about the model prover | `TablesMini`; `Forest.tableFacts` |
| `hall` | all | every `hd : Hd` is `header x (R.decH f)` for some blocks | yes if `Hd` is the image | false for a too-large `Hd`; then the theorem does not apply | yes | `nvReading_hall`, `pmReading_hall` only |
| `hq : 0 < queries₁` | all | numeral | yes **[ran]** | no | yes | `decide` |
| `hser`, `hserO` | all | encodings shorter than 2^64 bytes (not injectivity) | yes | no | yes | the empty encoding only |
| `hk` | all | no group wider than `k` | yes with `k = 64` (`recovery_squeezes`) **[ran]** | no | yes | miniature (`k = 8`); the Recovery lemma is not applied to an endpoint |
| `hw` | all | the pair satisfies the relation | — | — | — | given |
| `hpre`, `hpost` | all | observer's query budgets | — | — | — | parameters of ε |
| `hB`, `hpad` | Pallas | profile batched; pad words fit | yes | no | yes | `recovery_batched`, `recovery_padTotal` |
| `K`, `KB`, `KA` | Pallas | public facts of tables, bridge, Pallas side | yes | no | yes | key form (`recovery_key_pallas_built`, `…_public`) |
| `hleaves`, `hroot` | Pallas | the source's leaves and the public root are the forest's | yes | no (definitional at the key) | yes | `rfl` at the key |
| `Sh`, `Z` | Pallas | shape and sizes of the rows | yes | no | yes | key form from `Ft` |
| `LF`, `LB`, `LP`, `Q` | Pallas | where the built prover packs pads and quotients, for all `x w pads` | yes | no | no: facts about the prover's packing, universally quantified | key form for the prover built at `recoveryAddresses W` |
| `hgates` | Pallas, key | `Satisfies x w →` the circuit holds on the committed bits, for **every** context and **every** pad list | unknown | yes: not shown for any circuit with a gate | relation | miniature with an empty circuit only (M2) |
| `hrel` | Pallas, key | the gate-sum identity at every equation point | unknown | yes, same | relation | miniature only (M2) |
| `D : DualBasis` | key | a trace-dual basis | yes (`exists_dualBasis`) | no | yes | existence only; the Rust's basis is not checked |
| `hpk`, `hpacking`, `hend`, `Ft` | key | packing numerals; addresses fit | yes for `3702912 < W ≤ 3703040` (`recovery_fits_fixture`) | numerals are "by reading" (`assembly.md` §18), not computed from a key | yes | `recovery_fits_fixture` |
| `hm`, `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`, `hshape` | key | bounds on the free `limbs`, `gate`, `circuit` | not checked by this review | possibly: they constrain parameters that are not tied to the Rust's circuit | yes | miniature |

None was found trivially true by its quantifiers or impossible. `hgates` is the one whose
quantifier shape (all contexts, all pad lists) is stronger than what a run needs.

### Error accounting

| Modelling step | Difference from an implementable designed prover | Class | In ε? |
|---|---|---|---|
| Coins of the interactive statement are the decoded laws `ℰ.laws` | none: that is the law of decoded oracle blocks (`tapeErr_zero`) | (a) proved zero | n/a |
| Pallas coins from 64 bytes mod `p` | none inside the theorem (decoded law); distance to uniform coins `≤ 41·2^-260` proved separately (`recovery_prefixTape_close`, `RustDecoderBias.lean:332`; the number is quoted from the progress log) | (a) | n/a |
| Pads exactly uniform | an implementation samples; the term of `Sampling.lean` is not threaded | (b) proved elsewhere | no |
| Cap `K₀`, `K₁` of the positions loops | `≤ 2^-280`, `≤ 2^-380` per loop at Recovery (`LoopCap.lean`); no theorem relates the capped and the uncapped game | (b) | no |
| At the cap: positions `firstSet` | inside the event above | (b) | no |
| Shadow blocks in the prover's state | `SameRuns` for `fullProver₃` unproved (M1) | (c) unproved | no |
| Both seeds drawn and both streams asked at the start | not proved equal to drawing the second seed at the second commitment | (c) unproved, plausibly zero | no |
| Salts from a seed through the stream oracle | `blake3SaltSeedBound` | proved | yes |
| Leaves, programming, discarded attempts | `blake3OpenBound` | proved | yes |
| Prover's flag as the stop | public only under `Timely`, `Ready` (`ChunkHalted`), not wired (m2) | (c) unproved | no |
| Rejection loops of the step list (Fq2, fingerprint primes) as fixed rounds | not modelled | (c) | no |
| Search caps (work theorem) | per-site overflow bounded (`recovery_hinoki_work_attempt_fail_prob_le`, `2/2^184 + 58/2^m`) as completeness; capped vs uncapped games not proved close | (b) | no |
| Searches in the headline | absent | not modelled | no |
| Interactive error | `0` | (a), given the first row | `c · 0` |

No error is "0 by modelling" in the sense of an unjustified zero inside the theorem: the
zero interactive error is proved for the model's coin laws. The zeros by modelling are
outside it: uniform pads, shadows, the flag.

### Axioms **[ran]**

| Declaration | Axioms |
|---|---|
| `Recovery.recovery_model_rom_full_rust_run_successOnly_finite_security` | `propext`, `Classical.choice`, `Quot.sound` |
| `Recovery.recovery_pallas_rom_full_rust_run_successOnly_finite_security` | same |
| `Recovery.recovery_key_pallas_rom_full_rust_run_successOnly_finite_security` | same |
| `Recovery.recovery_model_rom_work_run_successOnly_finite_security` | same |
| `NovelCheckMini.nv_rom_full_rust_run_…`, `exists_nv_rom_full_rust_run_…` | same |
| `NovelCheckMini.exists_nv_rom_rust_run_…`, `nv_romFailProb_lt_one` | same |
| `PallasNvMini.pm_rom_full_rust_run_…`, `exists_pm_rom_full_rust_run_…` | same |
| `RecoveryRomMini.mini_rom_work_run_…` | same |
| `NovelCheckMini.mini_rust_pivotSolve_eq_none` | same |
| `RustDecoder.recovery_rust_check_fail_indep_prob_le`, `…_struct_…` | same |
| `fsOpenRealGame_shadow_free`, `fsOpenSeededGame_shadow_free` | same |
| `Recovery.simAttempt`, `Recovery.sqSimView₃`, `Recovery.fullSimProg₃` | same |

## What was checked and found sound

* `EventClose` is two-sided on every event, and `none` is an outcome (`Game.lean:129`).
* The simulated game has no witness argument down to `simAttempt`; at the key the public data
  does not depend on the witness-bit function (`rfl`, **[ran]**).
* The observer shares one oracle with the prover, before and after; failed real attempts
  leave their queries in the cache and the simulator's leave none, and the bound has terms
  for it.
* The transcript format, the opening order, the positions, the salts, a chain boundary and
  both searches agree with the Rust where compared (Q5).
* No axiom beyond the three standard ones; no `sorry`/`native_decide`; simulator definitions
  are plain `def`s.
* `SameRuns` (`ShadowFree.lean:185-215`) asks agreement on reachable runs only and is a
  reasonable target; `fsOpenRealGame_shadow_free` is an exact equality under it.
* The census comments for the new sections state the limits (shadows, caps, one transcript,
  miniatures) accurately, with the exceptions in m7.

## What this review did not reach

* The proofs (as opposed to the statements) of `RecoveryRomFullLoop.lean`,
  `PositionsLoopLaw/Squeeze.lean`, `SqueezeRounds.lean`, `SearchTape*.lean`, `OpenWork*.lean`,
  `Blake3OpenWork.lean`: trusted to the kernel; only statements and docstrings were read.
* `Fp64*.lean`, `FingerprintRows.lean`, `BridgeRows.lean`, `RecoveryBridge.lean`,
  `Pallas*.lean` internals and the `ClaimTables.lean` root-record patch: only the hypotheses
  that reach the headline were read; the key-form bounds on `limbs` and `circuit` were not
  compared with the Rust's circuit.
* `GoodProb*.lean` beyond the statements of the Recovery bounds and `CoinFreeIndep`.
* `notes/schedule.md` beyond the header and Pallas tables; `notes/assembly.md` §14–§17 in
  detail (§18–§19 were read); `squeeze.draft`, `nonvacuity.draft`, `open-fidelity.draft` (working drafts, not in this PR)
  beyond what the Lean docstrings quote.
* A Lean-checked numeral for ε at Recovery, and a scratch corollary at `Geometry.recovery`
  (m6) to confirm joint satisfiability by elaboration.
* The files named `ShadowFreeRust*`, `RecoveryRomPlain*`, `WorkChains*`,
  `RecoveryRomFullWork*` (excluded by the brief).

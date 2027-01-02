# Placement S at the production geometries — a feasibility study

Working note, 2026-12-25. Companion of [`coverage.md`](coverage.md) §4.3 (the
design of S and Theorem S), [`rust-drift.md`](rust-drift.md) §0 (no production key has the `2^15`
geometry any more) and `RESULTS-S.md` of the Gate 0 harness (Gate 1 at `2^15`). Raw counts
and exact commands for everything measured here are in its `RESULTS-GENERAL.md`. The harness
and its results files are not in this PR.

Question: can S be generalized from the one geometry it was designed and proved for to the
geometries the production keys have now, and what would it take?

> **Revision.** This study is at the full-message geometries and the data words of `8fd5d966`
> (one opening per size, every word of the `2^n` message in the model). The Lean now states the
> Recovery keys with S′ on the occupied prefix of the zero-suffix layout of `9e958c4c`, one
> opening per key ([`s-trailing-zero.md`](s-trailing-zero.md), `KeyOpening.lean`); only the key
> switch keeps the full-message opening of `8fd5d966` (`KeyOpeningFull.lean`). The per-size
> limits below ("largest `data_words`") are not statements of the Lean any more.

Every statement carries one of four marks.

- **PROVED** — an argument is given here, or it is a direct reading of the code or of a Lean
  statement. "Proved on paper" never means "checked by Lean".
- **MEASURED** — a count from the harness; the count is given. A measurement bounds no
  probability except where a confidence bound for a measured frequency is stated.
- **CONJECTURE** — believed, with the reason.
- **ESTIMATE** — a cost or a number extrapolated from a formula proved at `2^15` only.

Nothing in this study changed production Rust or Lean. Lean was read, not built.

## 0. Answer

1. **Yes at `2^16`, with no new idea and no new pad budget.** The same placement with the same
   parameters `(m_0, m_1) = (64, 80)` and the same 2,048-word pad region has 2,032 pads at `2^16`
   (16 slots to spare) and covers the three production relations there (32,460 / 36,581 / 51,931
   words). Section 1 (family), 2 (hypotheses), 4 (measurements).
2. **Yes at `2^17`, but not inside `PAD_WORDS = 2,048`.** S needs 2,544 pads in a 2,560-word
   region there. No member of the S family fits 2,048 pads at `2^17` (PROVED by counting: at least
   2,278). With the larger region the N=5 relation (73,449 words) is covered on every tested draw.
   The cost is a size-dependent pad region in `Policy::new`; the largest relation that fits `2^17`
   drops from 129,024 to 128,512 words. Section 3.
3. **The coverage theorem is already geometry-generic**, on paper and in the Lean statement
   (`coversSPruned` is stated for every `Geometry` and every `Placement`). What is tied to
   `2^15` is the instance (`recoveryS`, `recoveryData`), every completeness number, and the
   random-oracle assembly. Section 6.
4. **Not refuted at any tested geometry.** Full rank test on 5,796 draws at `2^16` and 2,212 at
   `2^17` (honest, forced, and reruns of rejected honest draws): wherever a predicate holds the
   draw is covered (5,536 and 2,030 draws). The pruned check rejected 0 of 1,150,000 honest
   attempts at `2^16` and 0 of 425,000 at `2^17`. It takes 3.0 ms at both sizes against the
   16.5 ms budget. Section 4.
5. The family also has a member for the key switch authorization key (`2^13`, 58/33 queries), with
   other constants, `(m_0, m_1) = (80, 64)`. Section 4.6. It was not asked for; it is here because
   the same rule produced it.

## 1. The family

### 1.1 Geometry (PROVED by reading `Policy::new`, `Policy::security`; MEASURED by `gate0 shape`)

A geometry is `(n, l_0, l_1, q_0, q_1, d_1..d_(l_0+l_1), pins, switch pins)`: `2^n` physical words,
`2^(l_0)` and `2^(l_1)` lanes, `q_0` and `q_1` opened columns, `d_k` DEEP points in fold `k`.
Every production key has `l_0 = 4`, `l_1 = 3`, 2 pins and 2 switch pins. Then

```text
block      = 2^(l_0 + l_1) = 128 words          word n = j + 16 j' + 128 B
F          = 2^(n − 7) final words               N_0, N_1 = numbers of positions of the two trees
views V    = pins + Σ_k (2 d_k + 2) + switch pins + 16 q_0 + F + 7 q_1
rank(A|W)  = V − d_last        (the d_last identities of the last fold; the q_1 reconstructed lanes
                                are not views)                       Covers ⟺ rank(A·P) = V − d_last − 1
```

| | model | N=2, Orchard, Sapling | N=5 | key switch |
| --- | --- | --- | --- | --- |
| `n`, frame | 15, `cf 12 04 76 03 38` | 16, `d0 12 04 76 03 38` | 17, `d1 12 04 76 03 38` | 13, `cd 0d 04 54 03 47` |
| ladder | `6-8~14-10` | same | same | `4-7~12-11` |
| `F` | 256 | 512 | 1,024 | 64 |
| `q_0 / q_1` | 37 / 28 | 38 / 28 | 38 / 28 | 58 / 33 |
| `N_0 / N_1` | `2^17 / 2^16` | `2^18 / 2^17` | `2^19 / 2^18` | `2^13 / 2^13` |
| `d_k` | 6,6,5,5 / 5,5,5 | 6,6,6,5 / 5,5,5 | 6,6,6,6 / 6,5,5 | 5,5,5,5 / 5,5,5 |
| disclosed values `V` | 1,136 | 1,410 | 1,926 | 1,311 |
| `rank(A\|W)` under S | 1,131 | 1,405 | 1,921 | 1,306 |
| data words | 30,231 | 32,460 / 36,581 / 51,931 | 73,449 | 3,692 |

The frames, query counts, DEEP counts and counts of disclosed values printed by the harness for
`small@32460`, `small@36581`, `small@51931`, `small@73449` (and `keyswitch`, added in scratch) equal
the table of `rust-drift.md` §0 (`RESULTS-GENERAL.md` §1). The harness is at the old Rust revision
`aebabca8`; the policy function is unchanged between revisions (`rust-drift.md` §3), so the same
`data_words` give the same policy. The ranks are MEASURED on every honest draw (Section 4).

### 1.2 The placement, as a function of the geometry

Parameters: `C` cube blocks, `H` home blocks, `m_1` (the first block-pad block). `m_0 = 2^(l_1) C`
is the number of level-0 coefficients per lane that the cube covers.

| Blocks | Word `(j, j', B)` holds | Pads |
| --- | --- | ---: |
| `0 ≤ B < C` (cube) | a fresh pad | `128 C = 16 m_0` |
| `C ≤ B < C + H` (home), `j = 15` | a fresh pad `r_(j',B)` | `8 H` |
| `C ≤ B < C + H`, `j < 15` | home slot `σ = j + 15 (j' + 8 (B − C))`: the pad `h_σ` if `σ <` (number of replicated pads), else 0 | — |
| `C + H ≤ B < m_1` (lane-pad) | `data + h_σ`, `σ = j' + 8 (B − C − H)`, one pad for the 16 words of `(j', B)` | `8 (m_1 − C − H)` |
| `m_1 ≤ B < F` (block-pad) | `data + h_σ`, `σ = 8 (m_1 − C − H) + (B − m_1)`, one pad for the 128 words of `B` | `F − m_1` |

This is the table of `coverage.md` §4.3 with `(8, 8, 80, 256)` replaced by `(C, H, m_1, F)`, and it
is exactly the harness's `Structured { cube, home, lane_end }` (`harness.patch`,
`compact_mask.rs`), which was already parametric.

**Constants (PROVED by counting).**

```text
pads      = 16 m_0 + 8 H + 8 (m_1 − C − H) + (F − m_1)  =  15 m_0 + 7 m_1 + F        (H cancels)
slots     = 15 · 8 · H                    replicated pads = 8 (m_1 − C − H) + F − m_1
H_min     = ⌈(7 m_1 − m_0 + F) / 128⌉     (least H with replicated ≤ slots)
region    = 128 (C + H) ≥ pads            (the pads' home words; data must start at or after it)
```

**The rule of the family** (a proposal; any choice that satisfies Section 2 would do):

```text
C    = ⌈(q_0 + pins + d_1 + … + d_(l_0)) / 8⌉         m_0 = 8 C       (least cube with (R0))
m_1  = min(F, 80)
H    = max(16 − C, H_min)                              (so that the region is at least 2,048 words
                                                        and the n = 15 member is the designed S)
```

| | `2^15` | `2^16` | `2^17` | key switch `2^13` |
| --- | ---: | ---: | ---: | ---: |
| `C`, `m_0` | 8, 64 | 8, 64 | 8, 64 | 10, 80 |
| `m_1` | 80 | 80 | 80 | 64 |
| `H_min`, `H` | 6, 8 | 8, 8 | 12, 12 | 4, 6 |
| blocks: cube / home / lane-pad / block-pad | 8 / 8 / 64 / 176 | 8 / 8 / 64 / 432 | 8 / 12 / 60 / 944 | 10 / 6 / 48 / 0 |
| **pads** | **1,776** | **2,032** | **2,544** | **1,712** |
| slots, replicated pads | 960, 688 | 960, 944 | 1,440, 1,424 | 720, 384 |
| region (words) | 2,048 | 2,048 | **2,560** | 2,048 |
| largest `data_words` (per size, at `8fd5d966`) | 30,720 | 63,488 | 128,512 | 6,144 |
| harness profile | `small@30231^S` | `small@N^S` | `small@N^S:64:80:12` | `keyswitch^S:80:64:6` |

The `2^15` column is the designed S, unchanged. At `2^16` the harness default `(64, 80, 8)` is
already this member.

## 2. Hypotheses, in general form

### 2.1 On the geometry and the layout

Only (G1) and (G2) are used by the proof of coverage. (R0) and (R1) are **not** hypotheses of the
theorem: they are necessary for the public predicate to be satisfiable at all (a list of more
functionals than the slice has dimensions is dependent), so they belong to completeness and to
`Policy::new`.

- **(G1) Shape.** Two levels; the same novel basis `β_b = X^b` at every level; `n ≤ 128` basis
  elements. `pins ≥ 2` (the rank-2 condition of Lemma L at the second fold has only the pins).
- **(G2) Layout.** `1 ≤ C`, `C + H ≤ m_1 ≤ F`, `replicated ≤ slots`, and
  `start = 2^n − data_words ≥ region`. (`Structured::valid` in the harness.)
- **(R0) Room at level 0**, for `t = 0, …, l_0 − 1`:
  `2^(l_0−1−t) q_0 + pins + d_1 + … + d_(t+1) ≤ 2^(l_0−1−t) m_0`. Binding at the last fold:
  `q_0 + pins + Σ_(k ≤ l_0) d_k ≤ m_0`. (Lean: `GoodProb.Room q₀ m₀ deep₀ pins 0`.)
- **(R1) Room at level 1**, for `i = 0, …, l_1 − 1` at depth `t = l_0 + i`, with
  `s_0 = switch pins + q_0 + d_(l_0)` singles at the first depth and `s_i = d_t` after it:
  `2^(l_1−1−i) q_1 + d_(t+1) + s_i + 2 ≤ 2^(l_1−1−i) m_1`. (Lean: `GoodProb.RoomL`.)
- **(R1c) The correction of Gate 1** (`RESULTS-S.md` A.4), in general form. When level-0
  positions share upper functionals (positions in one coset `{r, r ⊕ 1}`, `{4i, …, 4i+3}`, …) the
  grouped predicate carries one functional per group to the next depth, so depth `l_0 + i` holds up
  to `⌊q_0 / 2^i⌋` more functionals: `(R1)_i + ⌊q_0 / 2^i⌋ ≤ 2^(l_1−1−i) m_1` for `i ≥ 1`.
  (Only positions are counted: pins and DEEP points are field elements and group with negligible
  probability on honest draws.) This decides whether draws with grouped positions are accepted or
  retried. It is a design margin, not a hypothesis of the theorem, and with literal H4 (retry on
  any repeat) it is void. MEASURED: 38 adjacent positions give `[146, 77, 45]` to `[148, 79, 45]`
  functionals at the three depths, inside the bound.

| Counts / dimensions | `2^15` | `2^16` | `2^17` | key switch |
| --- | --- | --- | --- | --- |
| (R0), `t = 0..3`, on `8 m_0, 4 m_0, 2 m_0, m_0` | 304, 162, 93, **61** / 64 | 312, 166, 96, **63** / 64 | 312, 166, 96, **64** / 64 | 471, 244, 133, **80** / 80 |
| margin at the last level-0 fold | 3 | 1 | **0** | **0** |
| (R1), depths 4, 5, 6, on `4 m_1, 2 m_1, m_1` | 163, 68, 40 / 320, 160, 80 | 164, 68, 40 | 166, 69, 40 | 204, 78, 45 / 256, 128, 64 |
| (R1c), depths 5, 6, worst case | 86, 49 | 87, 49 | 88, 49 | 107, 59 |
| least `m_1` for (R1) / for (R1c) | 41 / 49 | 41 / 49 | 42 / 49 | 51 / 59 |

All four geometries satisfy (G1), (G2) for their production data lengths, (R0), (R1) and (R1c).
MEASURED: the rank triples `[rank, functionals, dimension]` that the predicate reports on honest
draws are these numbers at every geometry (`RESULTS-GENERAL.md` §2).

Two remarks on margins.

- **Zero margin at `2^17`.** (R0) at the last fold is `64 ≤ 64`: a `64 × 64` matrix must be
  nonsingular. It was on every honest draw (426,350 draws, Section 4). One more query or DEEP
  point at level 0 forces `m_0 = 72`, 120 more pads. At `2^16` that would be 2,152 pads, over
  2,048, unless `m_1` drops to 62 or the region grows. `E.5 (d)` of `RESULTS-S.md` made the same
  observation for the `2^16` test profile.
- **(R1c) at the production lane counts.** MEASURED: with `m_1 = 48` (one below the (R1c) bound),
  38 and 28 adjacent positions are covered and every grouped predicate is true (8 draws at each of
  `2^16`, `2^17`); the last depth has 45 functionals on 48 dimensions. Adjacent positions fill
  whole octets, so their carried functionals group once more before the last depth. The worst
  case is nine separate quads `{4i, …, 4i+3}`: 49 functionals on 48 dimensions, the shape of the
  leak of the 16 × 16 test profile (`RESULTS-S.md` A.4); it was not run. With `m_1 = 80` the
  question does not arise.

### 2.2 On the coins and on `ℓ`: the public predicate

Unchanged in form. With `L = l_0 + l_1`:

- (H0) `x_1, …, x_L ≠ 0` and the batching scalars nonzero. Lean's `H0'` and `Level.Good` constrain
  `2 L + 1` of them (the fold challenges, the first scalar of each fold, the first scalar at the
  switch); the note's H0 has `94 / 96 / 98 / 113` coins at the four geometries.
- (H1) `δ_(q,t) ≠ 0` for every batched `q` and `τ_q ≤ t < l_0`.
- (H2) `(V_t)` for `t < l_0` on `B^(2^(l_0−1−t) m_0)`.
- (H3) the rank conditions of Lemma L: rank 2 in `(e_t, s_t)` for `1 ≤ t ≤ l_0 − 2`, rank 3 at
  `t = l_0 − 1` (Lean: `Level0.LinkDet`, or `Level0.Rigid`: rank `2 l_0 − 1`).
- (H4) at depths `l_0 ≤ t < L` on `B^(2^(L−1−t) m_1)`: Lean's `Level.Good`, on the singles that
  are left after dropping those whose value functional is the column of an opened level-1 position
  (`Prune.prune`, `PruneCheck.goodCheckPruned`; the check the designers chose).

### 2.3 Theorem S for the family, and which steps are generic

**Statement.** For a geometry and a layout with (G1), (G2), and coins and `ℓ` with the predicate
of 2.2: `Covers ℓ E_S P_S A_κ`.

**Status: PROVED on paper, by going through the proof of `coverage.md` §4.3 step by step.** No
step uses a number of the `2^15` geometry except through the hypotheses (H2) and (H4), which are
assumed, not derived. The Lean statement agrees: `coversSPruned` (`PruneGood.lean`) and
`goodSPruned_of_goodCheckPruned` (`PruneCheck.lean`) take `{G : Geometry}`, `{S : Placement G}`
and `D : DataLayout S ι` as parameters, and neither file mentions `Geometry.recovery`.

| Step of the paper proof | Status | What changes |
| --- | --- | --- |
| Lemma N, Z, T (the novel basis) | generic as written | — (`NovelBasis::new(n)`, any `n ≤ 128`) |
| Disclosure map, §1.2 | generic after a stated change | the bit ranges `0..14` become `0..n−1`; the tally `1,136` and the depth table `304, 162, 93, 61 / 161, 66, 38` are `2^15` numbers, replaced by the formulas of 1.1 and 2.1 |
| Forced relations, §2 | generic after a stated change | `28` and `5` are `q_1` and `d_last`; the "empty block" relations do not exist under S; `rank(A\|W) = V − d_last` (MEASURED at each geometry) |
| Lemma F, Lemma T (peeling), Lemma V, Theorem P | generic as written | — |
| The placement, word by word | **specific to `2^15`** as written | the block ranges `8, 16, 80, 256`, `σ < 688`, "272 slots stay empty"; replaced by Section 1.2 |
| `ℓ' P = 0`, `ℓ' E = ℓ` | generic as written | scale 1, characteristic 2 (MEASURED per pad by `gate0 validate` at each geometry) |
| (F0), (F1), (F2) | generic after a stated change | `[0, 1024)`, `[0, 640)`, `B^256` become `[0, 128 C)`, `[0, 8 m_1)`, `B^F`; `15` is `2^(l_0) − 1`. If `m_1 = F` (key switch) there are no block pads and (F2) follows from (F1) alone |
| Slices `U_t` | generic after a stated change | dimensions `2^(l_0−1−t) m_0` and `2^(L−1−t) m_1` |
| Batched vectors, `θ`, `δ`, `Θ` | generic as written | written for `l_0 = 4` (`b < 4`, `ζ^8`, `z^16`); every production key has `l_0 = 4` |
| Lemma L | generic as written | "14 vectors available" is `2 + d_1 + d_2`, 14 at `2^15`, `2^16`, `2^17`, 12 at the key switch |
| Theorem S, hypotheses on the profile | **specific to `2^15`** as written | "`N = 2^15`, 37 and 28, `6,6,5,5,5,5,5`, `(64, 80)`, `61 ≤ m_0`, `163 ≤ 4 m_1` …" become (G1), (G2); the inequalities become (R0), (R1) and move to completeness |
| Theorem S, proof | generic as written | depths `4, 5, 6` are `l_0, …, L − 1` |
| Remark: `(I_t)` fails for at most two `γ_0` | generic as written | — |
| Remark: "the level-1 slices blind to `ℓ` have dimension 80, 40, 20, because only 20 blocks precede the data" | **specific to `2^15` and to 30,100 words** | at the production keys at least 106 blocks precede the data, so no lane pad touches a data word (Section 2.4) |
| Grouping of equal uppers (refined H4, Lean `Level.uppers`, `Carries`) | generic as written | (R1c) above replaces "`68 + 18 ≤ 160`, `40 + 9 ≤ 80`" |
| Pruning (`PruneGen.gen_prune`) | generic as written | any level, any columns |
| "Slice grouping = whole-table grouping" (`RESULTS-S.md` D.1) | generic after a stated change | needs the constants `n_0, …, n_(n−2)` pairwise distinct: MEASURED by `gate0 validate` (`n_0..n_14` at `2^16`, `n_0..n_15` at `2^17`, `n_0..n_11` at `2^13`). Not needed by the Lean predicate, which compares on all coordinates |
| The structural rejection family (`RESULTS-S.md` B.2) | generic after a stated change | depends on `l_1` and the basis: level-1 position 0 with level-0 positions `2..7`, position 1 with `8..15`, at every `n` (MEASURED at `2^15`, `2^16`, `2^17`); rate `(q_1/N_1) · q_0 · 14 / N_0` |
| Cost of the predicate | **specific to `2^15`** | the matrices have the same sizes at `2^16` and `2^17` (same `m_0`, `m_1`, nearly the same counts), so the cost does not grow with `n`; Section 4.5 |

### 2.4 A fact about the production data lengths (PROVED by arithmetic)

Data start at block `⌊(2^n − data_words)/128⌋`: 258, 226, 106 at `2^16` and 450 at `2^17`, all
at or above `m_1 = 80`. So at every production Recovery key the 480 or 512 lane pads are added to
zero words only, and every data word is masked by the one pad of its 128-word block. This is
inside the theorem (the lane pads are what makes (F1) true; they do not need data under them),
and the measurements below are at exactly these lengths. It is stated here because it is not what
the `2^15` picture suggests, and because outside the predicate the behaviour does depend on
where the data start (Section 4.4).

## 3. The pad budget, and the hard constraint at `2^17`

**No member of the S family has at most 2,048 pads at `2^17` (PROVED).** `pads = 15 m_0 + 7 m_1 +
1,024`. (R0) gives `m_0 ≥ 64` and (R1) gives `m_1 ≥ 42`, so `pads ≥ 960 + 294 + 1,024 = 2,278`.
With the (R1c) margin `m_1 ≥ 49` and `pads ≥ 2,327`; with `m_1 = 80`, 2,544.

A lower bound that no design can beat: the pads must have at least `rank(A·P) = 1,920`
dimensions. So a design inside 2,048 would have to use 94% of its pads; S uses 75% (1,920 of
2,544), and its cube alone holds 1,024 pads against the `312 + 166 + 96 + 64 = 638` functionals of
the four level-0 depths. That would be a different placement with a different theorem, not a
member of this family.

**The slack of `data_words + pads ≤ 2^n` (PROVED by arithmetic).**

| | `2^15` | `2^16` | `2^17` |
| --- | ---: | ---: | ---: |
| region S needs | 2,048 | 2,048 | 2,560 |
| largest relation that fits with S (per size, at `8fd5d966`) | 30,720 | 63,488 | **128,512** |
| largest relation `Policy::new` puts at this size today (`data_words + 2,048 ≤ 2^n`) | 30,720 | 63,488 | 129,024 |
| largest production relation at `8fd5d966`, words to spare | (none) | 51,931: 11,557 | 73,449: 55,063 |

MEASURED (`gate0 shape`): `small@129024` is accepted at `2^17` by the unchanged `Policy::new`,
`small@129025` is rejected (it would need `2^18`, where the view has 2,048 final words and
more, so `view_count ≤ PAD_WORDS` fails); `small@128512^S:64:80:12` is valid and `small@128513^S:64:80:12` is not.

So the worst case under a boundary is a band of 512 words, `128,512 < data_words ≤ 129,024`:
today's rule picks `2^17`, S does not fit there, and `2^18` is not available. No production
relation is near it. Options, in the order I would take them:

1. **A size-dependent region** `R(n) = 128 (C + H)`: 2,048 up to `2^16`, 2,560 at `2^17`.
   `Policy::new` picks the least `n` with `data_words + R(n) ≤ 2^n` and validates (G2), (R0), (R1).
   The proof size and the wire format do not depend on the number of pads. Cost: the prover draws
   496 more random words at `2^17`; relations in the 512-word band are rejected. This is what was
   measured. (By the same formula `2^18` would need 3,568 pads in a 3,584-word region; no such
   key can be built today and nothing was tested there.)
2. **One larger constant**, `PAD_WORDS = 2,560` at every size. Simpler, but it moves the
   boundaries of the smaller sizes down by 512 words (30,208 and 62,976) for nothing: S does not
   use the extra words there.
3. **A smaller `m_1` at `2^17`**: `m_1 = 49` gives 2,327 pads in a 2,432-word region (`H = 11`).
   It does not reach 2,048 and it gives up the margin of `m_1 = 80`. Not worth a second parameter
   set.
4. **Keep N=5 on the seeded mask.** Then the largest key has no coverage theorem.
5. **Shrink N=5 under 63,488 words**: 9,961 words over. Not near.

## 4. Measurements that try to refute it

Harness: `git archive aebabca8` of `zakura-core/common` into scratch, `harness.patch` applied,
built offline with the README command (no mirror workspace was needed at that revision; nothing
was fetched). Scratch additions, not in `harness.patch` (listed in `RESULTS-GENERAL.md` §0): the
pruned check as a predicate of the coin tape and `ℓ` beside the others, a `frame =` line in
`gate0 shape`, and the profile name `keyswitch`. The production geometries needed no change:
`small@N` passes `N` to the unchanged `Policy::new`, which chooses the size.

"Covered" means: no leak, the claim relation present, `rank(A·P) + 1 = rank(A|W)`. The four
predicates: `good_S` as the note states it (literal H4); the refined predicate (grouped H4);
Lean's `GoodS'` with `LinkDet`; and the **pruned** check (`GoodS'` with the level-1 singles whose
value functional is an opened level-1 column dropped; my transcription of `PruneCheck.lean`, by
comparison of the coefficient factors on all coordinates).

### 4.1 Validation

`gate0 validate`, 3 rounds each, passes at `small@30231^S`, `small@32460^S`, `small@36581^S`,
`small@51931^S`, `small@73449^S:64:80:12` and `keyswitch^S:80:64:6`: a real Fiat–Shamir proof with
the S mask is accepted by the unmodified verifier, its wire bytes equal the tapped view, the
explicit rows equal the real view, `ℓ' P = 0` on each pad, `ℓ' E = ℓ`.

### 4.2 Honest draws with the full rank test

Honest draws, real prover up to the mask, then the rank computation on the whole view. The
rank test ran on every draw; the predicates were evaluated on the same draw.

| Geometry, data words, `ℓ` | draws | covered | leak | ranks `(A\|W) / (A·P)` | literal true | refined, `GoodS'`, pruned true | a predicate true and not covered |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| `2^16`, 32,460 (N=2), random | 3,000 | 3,000 | 0 | 1,405 / 1,404 | 2,987 | 3,000 | **0** |
| `2^16`, 32,460, ring switch | 200 | 200 | 0 | same | 200 | 200 | **0** |
| `2^16`, 36,581 (Orchard) | 500 | 500 | 0 | same | 499 | 500 | **0** |
| `2^16`, 51,931 (Sapling) | 500 | 500 | 0 | same | 498 | 500 | **0** |
| `2^16`, 30,721 and 63,488 (ends of the range) | 400 | 400 | 0 | same | 398 | 400 | **0** |
| **`2^16`, all** | **4,600** | **4,600** | **0** | | 4,582 | 4,600 | **0** |
| `2^17`, 73,449 (N=5), random | 1,000 | 1,000 | 0 | 1,921 / 1,920 | 997 | 1,000 | **0** |
| `2^17`, 73,449, ring switch | 150 | 150 | 0 | same | 150 | 150 | **0** |
| `2^17`, 63,489 and 128,512 (ends of the range) | 200 | 200 | 0 | same | 200 | 200 | **0** |
| **`2^17`, all** | **1,350** | **1,350** | **0** | | 1,347 | 1,350 | **0** |
| `2^15`, 30,231 (control) | 100 | 100 | 0 | 1,131 / 1,130 | 100 | 100 | 0 |

No H0 reject and no cross-check failure in any of them. The ranks are the predicted
`V − d_last` and `V − d_last − 1` on every draw. The 21 draws that the literal predicate rejects
are covered (a pair `{r, r ⊕ 1}` of level-0 positions; the grouped predicates accept them).

What this does and does not show. On 5,950 honest draws at the production geometries the
theorem's conclusion holds whenever its hypothesis does. That is a test of the claim
"predicate ⟹ covered", which is the claim PROVED in 2.3; it is not a bound on anything. With 0
failures in `n` draws the 95% bound on a failure frequency would be `3/n`: `6.5 · 10^-4` at
`2^16` and `2.2 · 10^-3` at `2^17`. The reason to believe more than that is the proof, not the
count.

### 4.3 Rejection rates (predicates only, honest draws)

Predicates only (`gate0 goods`), honest draws; an H0 reject would be counted separately (there
was none).

| Geometry, data words, `ℓ` | draws | literal rejects | refined rejects | `GoodS'` rejects | **pruned rejects** |
| --- | ---: | ---: | ---: | ---: | ---: |
| `2^16`, 32,460, random | 1,000,000 | 2,660 | 1 | 1 | **0** |
| `2^16`, 32,460, ring switch | 50,000 | 127 | 0 | 0 | **0** |
| `2^16`, 36,581 | 50,000 | 148 | 0 | 0 | **0** |
| `2^16`, 51,931 | 50,000 | 116 | 0 | 0 | **0** |
| **`2^16`, all** | **1,150,000** | 3,051 = 0.265% | 1 | 1 | **0** |
| 95% interval | | [0.256%, 0.275%] | [`2.2 · 10^-8`, `4.8 · 10^-6`] | same | [0, `2.6 · 10^-6`] |
| `2^17`, 73,449, random | 400,000 | 527 | 0 | 0 | **0** |
| `2^17`, 73,449, ring switch | 25,000 | 39 | 0 | 0 | **0** |
| **`2^17`, all** | **425,000** | 566 = 0.133% | 0 | 0 | **0** |
| 95% interval | | [0.122%, 0.145%] | [0, `7.0 · 10^-6`] | same | [0, `7.0 · 10^-6`] |

(Clopper–Pearson; one-sided where the count is 0. The intervals are for the frequency in this
harness, which samples positions as the real prover does and models no hashing.)

- **Literal.** 0.265% and 0.133% against the predicted `C(q_0, 2)/N_0 = 0.268%` and `0.134%`:
  the pair `{r, r ⊕ 1}` and nothing else. 350 of these draws were rerun with the full rank
  test: all covered.
- **Refined and `GoodS'`.** One rejection in 1,150,000 at `2^16`, none at `2^17`; the predicted
  rate of the structural family is `4.3 · 10^-7` and `1.1 · 10^-7` (0.5 and 0.05 expected). The
  one draw (id 1568102) fails `Level.Good` at depth 4, is accepted by the pruned check with one
  single dropped, and is covered (ranks 1,404 / 1,403).
- **Pruned.** No rejection. The 95% bounds `2.6 · 10^-6` and `7.0 · 10^-6` are what the counts
  give. The rate itself is CONJECTURED to be far smaller: the only family seen to fail `GoodS'`
  is the one the pruning removes, and what remains needs two coincidences among positions
  (`pairBad`, `crowded` in the Lean files) or a coincidence in the field.
- **Per kind.** The 95 kinds, 200 draws each, predicates only: at `2^16` the pruned check and
  `GoodS'` agree on all 19,000 draws; at `2^17` they differ on 2 (a level-1 position 0 forced
  into the opened set met a level-0 position in `2..7`): `GoodS'` false, pruned true, and both
  draws are covered under the full rank test.

So the retry cost of the pruned check at the production geometries is below what this experiment
can see. The expected number of attempts is `1 + ε` with `ε` under `10^-5` at 95% confidence on
this evidence, to be multiplied by the H0 term (`2^-121`) and the retries of the hash layer,
which the harness does not model.

### 4.4 Forced kinds

The 95 kinds of the Gate 1 suite (`special_kinds_s()`: 94 forced and `honest`; 13 are H0
rejects), with the full rank test: 3 draws per kind at 32,460, 51,931 and 73,449 words, 2 per kind
at the shortest and longest data of each size (30,721 and 63,488; 63,489 and 128,512).

| | draws | H0 rejects | analysed | covered | leak | a predicate true and not covered |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^16`, four data lengths | 950 | 130 | 820 | 812 | 8 | **0** |
| `2^17`, three data lengths | 665 | 91 | 574 | 574 | 0 | **0** |

No cross-check failed on any draw. The pruned check equals `GoodS'` on every draw of the suite,
and the classes of kinds are those of the `2^15` table (`RESULTS-S.md` A.2) with the ranks
shifted: for example `rows-pair`, `rows-quad`, `rows-adjacent`, `rows-top` are rejected by the
literal predicate only and are covered; `bind-equal`, `deep-zero`, `deep-duplicate`, `delta-pin`,
`rows-low` are rejected by every predicate and are covered anyway.

**The structural family** (`RESULTS-S.md` B.2), 15 kinds of position pairs, 3 draws each at
`2^15`, `2^16`, `2^17`: level-1 position 0 with a level-0 position in `2..7`, and level-1
position 1 with one in `8..15`, are rejected by the refined predicate and by `GoodS'`, **accepted
by the pruned check** (one single dropped) and covered, with ranks one lower (1,404/1,403 and
1,920/1,919). The same six kinds at all three sizes. The three natural rejections of Gate 1 at
`2^15` are accepted by the pruned check and covered.

**Leaks outside the predicate.** One kind leaks, `rows-low+deep-zero+bind-zero` (all opened columns
low, a DEEP point 0, a pin 0): 8 of 10 draws at `2^16` (3 of 3 at 32,460 and at 51,931 words, 2
of 2 at 30,721, 0 of 2 at 63,488) and 0 of 7 at `2^17`. Every predicate is false on these draws
(H2 fails at all four depths and `Level.Good` at all three), so they refute nothing. Gate 1 saw
the same kind leak at its `2^16` test profile (`RESULTS-S.md` A.4: 6 of 6 at 33,427 words, 0 of 2
at 63,488) and not at `2^15`. So outside the predicate S can leak at a production geometry, and
the check is not optional there; whether it leaks depends on the size and on the data length, in
a way that was not analysed, then or now.

### 4.5 Runtime of the check

`gate0 time`, 5 samples, medians, one thread, on the 16-core machine when it was nearly idle
(load 4). The line "pruned check" is the cost of the check in the position the prover would run
it: after the last positions, with the weights the prover already has.

| | `2^15` | `2^16` (32,460) | `2^16` (51,931) | `2^17` | key switch |
| --- | ---: | ---: | ---: | ---: | ---: |
| **pruned check** | **2.88 ms** | **2.96 ms** | **2.95 ms** | **3.04 ms** | 4.65 ms |
| `GoodS'` | 2.89 | 2.96 | 2.96 | 3.04 | 4.66 |
| `good_S` as stated (literal) | 2.62 | 2.70 | 2.68 | 2.77 | 3.99 |
| field multiplications of the eliminations | 1.78 M | 1.84 M | 1.84 M | 1.90 M | 2.86 M |
| S mask / seeded mask | 0.13 / 0.80 | 0.18 / 0.82 | 0.20 / 1.10 | 0.24 / 1.35 | 0.08 / 0.46 |
| S verifier weights / seeded | 0.03 / 0.77 | 0.05 / 0.81 | 0.07 / 1.01 | 0.10 / 1.27 | 0.005 / 0.48 |
| algebraic opening, no hashing (reference) | 8.1 | 15.8 | 16.3 | 31.1 | 2.2 |

The check costs 3.0 ms at both production sizes, 18% of the 16.5 ms budget (5% of the 330 ms
proof of the `2^15` model; the proofs at `2^16` and `2^17` are longer, so the share is smaller).
It does not grow with the size because its matrices do not (Section 6.3). S is cheaper than the
seeded mask at every size: the mask and the verifier's weights together save 1.4 ms at `2^16`
and 2.3 ms at `2^17`, against 3.0 ms for the check. Under load (the first, discarded sample at
`2^17`, with 33 other threads running) the same line read 17.2 ms: the number is sensitive to
the machine, not to the geometry. The key switch check is dearer (more queries, larger level-0
matrices); its budget is that of a device prover and I do not know it.

### 4.6 The key switch geometry (extra)

The key switch authorization key has another ladder (`4-7~12-11`), more queries (58 / 33) on
far fewer positions (`2^13` in each tree), and 3,692 data words at `2^13`. The rule of Section
1.2 gives S(80, 64, 6): 1,712 pads in the 2,048-word region, no block-pad blocks (`m_1 = F`), and
no margin at the last level-0 fold (80 functionals on 80 dimensions). The harness needed one
line (a profile with this ladder); the frame it produces is the production frame.

| Run | Result |
| --- | --- |
| `validate`, 3 rounds | passed |
| honest, full rank test | 400 draws, 400 covered, ranks 1,306 / 1,305 (one draw 1,305 / 1,304) |
| forced suite, 2 draws per kind, and the 15 position kinds | 235 draws, 26 H0 rejects, 209 analysed, 209 covered, no leak; same classes as at the Recovery sizes |
| predicates only | 60,000 draws: literal rejects 11,059 (18.4%), refined and `GoodS'` reject 27 (`4.5 · 10^-4`), **pruned rejects 0** (95% bound `5.0 · 10^-5`) |
| the 29 draws where the pruned check dropped a single (27 of them rejected by `GoodS'`), full rank test | 29 covered, ranks one or two lower |
| 150 of the literal rejections, full rank test | 150 covered |

So the family is not tied to the Recovery ladder (MEASURED, on some 790 draws with the full rank
test). Two things are different in kind here. The literal predicate is unusable (one attempt in
five retried). And the structural family is frequent enough to see: 27 in 60,000, against the
predicted `(q_1/N_1) · q_0 · 14/N_0 = 4.0 · 10^-4`; the pruned check accepts all of them and
they are covered. This is the geometry where the choice of the pruned check matters most.

## 5. Verdict per geometry

| Geometry (keys) | (G1), (G2), (R0), (R1), (R1c) | draws with the full rank test | a predicate true | of those covered | verdict | pruned rejections (honest) | check |
| --- | --- | ---: | ---: | ---: | --- | --- | ---: |
| `2^16`, S(64, 80, 8), region 2,048 (N=2, OrchardRecovery, SaplingRecovery) | hold; margin 1 at the last level-0 fold | 5,796 | 5,536 | 5,536 | **covered on every tested draw**; not refuted | 0 of 1,150,000; 95% bound `2.6 · 10^-6` | 2.96 ms |
| `2^17`, S(64, 80, 12), region 2,560 (N=5) | hold; margin 0 at the last level-0 fold; needs the larger region | 2,212 | 2,030 | 2,030 | **covered on every tested draw**; not refuted | 0 of 425,000; 95% bound `7.0 · 10^-6` | 3.04 ms |
| `2^17` inside `PAD_WORDS = 2,048` | (G2) cannot hold: at least 2,278 pads | — | — | — | **not feasible** (PROVED, Section 3) | — | — |
| `2^13`, S(80, 64, 6) (key switch; extra) | hold; margin 0 at the last level-0 fold | 814 | 762 | 762 | covered on every tested draw | 0 of 60,000; 95% bound `5.0 · 10^-5` | 4.65 ms |
| `2^15`, S(64, 80, 8) (the model; control) | hold | 148 | 148 | 148 | as in Gate 1 | not rerun (Gate 1: `GoodS'` rejected 3 of 2,505,600; the pruned check accepts those 3) | 2.88 ms |
| `2^18` and above | `Policy::new` builds no such key | — | — | — | not testable | — | — |

"Covered on every tested draw" is the MEASURED part. The claim that it is covered on every draw
where the predicate holds is the PROVED part (Section 2.3, on paper; the Lean theorem
`coversSPruned` has the same generality but has not been instantiated at these geometries). The
8 leaks found are all on draws where every predicate is false (Section 4.4).

What is CONJECTURED: that the pruned check's true rejection rate at `2^16` and `2^17` is as
small as at `2^15` or smaller. The proved bounds at `2^15` do not transfer by themselves
(Section 6.2).

## 6. What it would cost downstream

### 6.1 Lean (ESTIMATE; by reading and `grep`, nothing was built)

Snapshot of the directory at 18:45 on 2026-12-25: 225 `.lean` files, 81.5k lines. Another task
was pruning the tree while this study ran (228 files an hour earlier), so the counts and some
names below will have moved. By content:

| Group | Files | Lines | What |
| --- | ---: | ---: | --- |
| no `Geometry` at all | 138 | 53.5k | oracles, Fiat–Shamir, trees, salts, Pallas, and the algebra that is generic in the number of rounds and the DEEP counts: `Fold`, `Peel`, `Level0`, `Level`, `RankCheck`, `PruneGen`, `GoodProbH2`, `GoodProbLevelBound` |
| parametric in `G : Geometry`, no Recovery constant | 47 | 16.3k | `LayoutS`, `CoversS`, `GoodS`, `GoodCheck`, `PruneGood`, `PruneCheck`, `RustDecoder`, `CompactS`, most of `RecoveryRom*` |
| a Recovery constant (`Geometry.recovery`, `recoveryS`, `2 ^ 17`, `2 ^ 16`, `2 ^ 15`, `32768`, `30720`, `29853`) | 40 | 11.8k | the instance, the numbers, the statement layer |

**Generic already (PROVED by reading the statements).** The coverage theorem and the check:
`coversSPruned` (`PruneGood.lean`), `goodCheckPruned` and `goodSPruned_of_goodCheckPruned`
(`PruneCheck.lean`) take `G`, `S : Placement G` and `D : DataLayout S ι` as parameters; neither
file mentions `Geometry.recovery`.
`Placement` is four block counts, an equivalence onto `Fin G.finalWords` and an injection of the
copied pads into home slots; the three production layouts of Section 1.2 are values of it. The
room conditions exist in general form (`GoodProb.Room`, `GoodProb.RoomL`), and so do the bounds
that use them (`h2_fail_pins_prob_le` with `h2Count · 2^lanes₀ · 2^lanes₁ · finalWords / |B|`,
`level₁Check_fail_prob_le` with `goodCount`, `coinFreeBad_prob_le` with `q₀ q₁ / (N₁ + 1 − q₁)`).

**Tied to `2^15` by numeric facts.**

- The instance: `RecoveryS.lean` (163 lines: `Fin 8 ⊕ Fin 8 ⊕ Fin 64 ⊕ Fin 176 ≃ Fin 256`,
  `padNum < 688`, `recoveryData` with `2048 ≤ start ≤ 32768`; all by `omega`),
  `recovery_room_pins`, `recovery_h2Count_zero` (the count 57) and `recoveryS_cube_first`
  (used in `GoodProbFinal`, `PruneComplete`, `CoinFreeCantor`).
- `dataWords ≤ 30720` (`RecoveryCompact`, `RecoveryAt`, `PruneCompact`) and `words ≤ 29853`
  (9 files of the statement layer): false for every production relation (`rust-drift.md` §0).
- The searches: `recoveryBitsList` (18 widths, `recoveryBits_le : ≤ 18`), the 414-search schedule
  of `RecoverySites.lean`, `recovery_at_stage_sums` (`n + 55`, `66`, `140` squeezes),
  `RecoveryAtWorkBound.lean` (345 lines of arithmetic with `2 ^ 17`, `2 ^ 16`), the leaf index
  `Fin (2 ^ 17 + 2 ^ 16)`, the block totals `193462686` and `193463623` of `RecoveryFinal.lean`.
  At `2^16` the widths are `[13,18,…,9,17,…]` and at `2^17` one search has 19 bits
  (`rust-drift.md` §2), so `≤ 18` is false there. The search count is 415 / 428 / 431 / 456 for
  the four Recovery keys: it changes with the relation whatever the mask.
- `Profile.recovery [2, 3, 4, 5, 3]` in 22 files: the circuit, not the opening. It was read off
  the old single relation and differs per relation at HEAD, again whatever the mask.
- Every completeness number (6.2).

**A statement generic in the geometry with per-key instances** would look like this:

```lean
structure Opening where              -- one per (ladder, size): 2^16, 2^17, (2^13)
  G : Geometry
  S : Placement G
  N₀ N₁ : ℕ                          -- positions of the two trees
  bits : Fin 18 → ℕ                  -- widths of the searches of the opening
  room₀ : Room G.queries₀ S.m₀ G.deep₀ G.pins 0
  room₁ : RoomL G.queries₁ S.m₁ …
  cube_first : …

structure Key (O : Opening) where    -- one per relation
  dataWords : ℕ
  fits : dataWords + O.S.region ≤ O.words
  …                                  -- the circuit: gate groups, sites, slots

theorem hinoki_rom_zk (O : Opening) (K : Key O) … :
    EventClose (realGame O K …) (simGame O K …) (err O K c Q₁ Q₃)
```

with `err` a closed form in the block counts, and one corollary per key that evaluates it.

**Re-instantiate (no new argument).** The HVZK capstones of `PruneCompact.lean`
(`recovery_placementS_successOnly_pruned_hvzk_capstone` and four more; 22 occurrences of
`Geometry.recovery`, no `decide`), which are where the coverage theorem meets the instance;
`RecoveryCompact` (the data index), `RecoveryPins` (`recoveryPiv`), the instance facts of
`GoodProbFinal`, `GoodProbHeader`, `RustDecoderLaw`, `LoopCap`; and the statement layer
`RecoveryAt*`, `RecoveryComplete*`, `RecoveryFinal*` (12 files, 3.5k lines), where
`Geometry.recovery` is a fixed argument up to 35 times per file. Work: replace the constant by a
parameter, state the numerals as fields, discharge them per instance.

**Redo (the arithmetic is different).** `RecoveryS` as a family or as two more literal instances
(`Fin 8 ⊕ Fin 8 ⊕ Fin 64 ⊕ Fin 432 ≃ Fin 512`, `Fin 8 ⊕ Fin 12 ⊕ Fin 60 ⊕ Fin 944 ≃ Fin 1024`);
`RecoveryPolicyBits`; the stage sums; `RecoveryAtWorkBound`; the closed-form error bound of
`RecoveryFinal` (a 19-bit search about doubles the block count of an attempt at `2^17`); the
schedule of `RecoverySites` per relation.

**Redo (mathematics of the basis at another number of final bits).** `recovery_row_eq_value`
(`CoinFreeCoincide.lean`), `linearIndependent_twist3_beta128`, `recovery_value_eq_row_of_low`
(`CoinFreeTier2Bound.lean`), `recovery_mem_prune_iff`, `recovery_value_eq_row_full`
(`PruneStruct.lean`), `recovery_value_eq_row_iff` (`PruneComplete.lean`). They compare a level-1 column with a level-0 value on the reached final
coordinates `i < 80` of 256. At 512 and 1,024 coordinates the reached set is the same `i < 80`
and `l_1 = 3` is the same, so I expect the same proofs with `finalWords` a parameter
(CONJECTURE: from the statements, not from the proof bodies; the measurement agrees, the
structural family is the same at the three sizes). These matter for completeness only.

**Not obtainable by instantiation.** `CoinFreeIndep` and `CoinFreeIndepPruned` are unproved
hypotheses about the novel basis at the Recovery numbers; their evidence is a C model of the
`2^15` geometry. A sharp completeness number at another size needs that evidence again. The
bounds that do not use them (`recovery_coinFreeBadPruned_prob_le` and the tier-2 bound) do not
have this problem.

**Size.** About 1.5k lines of new arithmetic and instance definitions, and signature changes in
the 40 files of the third group; the 185 other files should not change. The risk I see is not
the mathematics but elaboration: `decide` and `interval_cases` on the larger index types, and the
length of the statement layer. The cheapest useful step is smaller than the generic statement:
one more instance at `2^16` (three of the four Recovery keys) through the same route as
`recoveryS`, since everything under it is already parametric.

### 6.2 The completeness bounds (ESTIMATE)

All counting in `CoinFree*`, `GoodProb*`, `Prune{Struct,Complete}` is at 37/28 queries and
`2^17`/`2^16` positions. The table evaluates the formulas of those files at the other
geometries. It is an extrapolation: valid only if the lemmas behind them generalize as expected
in 6.1.

| Term (per attempt) | `2^15`, proved | `2^16` | `2^17` | key switch |
| --- | ---: | ---: | ---: | ---: |
| field-coin term, dominated by `h2Count · 2^n / 2^128` | `57 · 2^15 / 2^128 ≈ 2^-107` | `59 · 2^16 / 2^128 ≈ 2^-106` | `60 · 2^17 / 2^128 ≈ 2^-105` | below `2^-108` |
| no hypothesis: `q_0 q_1 / (N_1 + 1 − q_1)` | `1.58 · 10^-2` | `8.1 · 10^-3` | `4.1 · 10^-3` | `0.23` |
| tier 2: `rowValue + pairBad + crowded` | `6.89 · 10^-4` | `1.9 · 10^-4` | `4.6 · 10^-5` | `0.36` (void) |
| the structural family alone (`GoodS'`; pruned drops it) | `1.69 · 10^-6` | `4.3 · 10^-7` | `1.1 · 10^-7` | `4.0 · 10^-4` |
| literal H4: a pair `{r, r ⊕ 1}` | 0.508% | 0.268% | 0.134% | 18.3% |

The Recovery sizes get better with `n`: the positions double and the queries do not. So the
bounds proved for the retry loop at `2^15` would carry over with smaller numbers, once their
lemmas are restated for the other sizes. The key switch is the
opposite case: 58 of `2^13` positions. Its proved bounds would be useless and only the measured
rate (Section 4.6) speaks for it.

### 6.3 Rust (ESTIMATE)

**One parametric layout plus `Policy::new` validation covers every size**, with two changes to
what `Policy::new` does today.

- The layout is `Structured { cube, home, lane_end }` of `harness.patch` (about 150 lines with
  `mask`, `extend_weights`, `valid`), with `(C, H, m_1)` computed from the policy by the rule of
  Section 1.2. The quantities it needs (`q_0`, the DEEP counts, `F`) are what
  `Policy::security` already computes.
- **Size rule.** `packed_log.max(ceil_log2(data_words + PAD_WORDS))` becomes: the least `n` with
  `data_words + region(n) ≤ 2^n`. With `region = 2,048` up to `2^16` nothing moves; at `2^17` the
  limit is 128,512.
- **Validation.** The two tests of the seeded witness masking (`hidden_pads_per_lane`,
  `view_count ≤ PAD_WORDS`) become (G2), (R0), (R1) and, if grouped rows are to be accepted,
  (R1c): integer inequalities, checked once at key generation. With them `Policy::new` accepts all
  five production keys and rejects a geometry the family does not cover (for example one more
  level-0 query at `2^17` without a larger cube).
- Unchanged from the `2^15` plan (`placement-s-impact.md`, `RESULTS-S.md`): H0 in the shared
  path of prover and verifier; the check in the prover after the last positions, with a retryable
  error; the layout bound into the frame or the key digest (the rule is a function of the policy,
  so one flag for "placement S, rule v1" is enough); the seed leaves the wire format or stays as
  zeros.
- The check itself does not grow with the size: its matrices are `312 × 512`, `166 × 256`,
  `96 × 128`, `64 × 64` and `166 × 320`, `69 × 160`, `40 × 80` at `2^17`, against `304 × 512`, …,
  `40 × 80` at `2^15`. Section 4.5 has the times. It remains a different program from Lean's
  `indepCheck` (`RESULTS-S.md` E.7): that caveat is not new.
- Every pinned key and fixture changes once the layout is bound into the key digest.

### 6.4 Dropping the Merkle leaf salts (a colleague's proposal; recorded, not designed)

The proposal: drop the Merkle leaf salts and rely on the entropy that the pads give each
unopened leaf. What the harness gives for free is the number of pad dimensions that are left
after the whole algebraic view, `pads − rank(A·P)`, MEASURED on every honest draw:

| | `2^15` | `2^16` | `2^17` | key switch |
| --- | ---: | ---: | ---: | ---: |
| pads | 1,776 | 2,032 | 2,544 | 1,712 |
| `rank(A·P)` | 1,130 | 1,404 | 1,920 | 1,305 |
| left over (words of 128 bits) | **646** | **628** | **624** | **407** |

An unopened leaf is one column, 16 words at level 0 and 8 at level 1, so by dimension the family
leaves room for any single leaf to stay uniform given the view. That is necessary, not
sufficient. The argument would need, for each unopened position separately, that the leaf's column
functionals are independent of the view on the pad space: a statement about every position of
both trees (`2^18 + 2^17` at `2^16`) that neither Theorem S nor the public check makes. Two
things to know before designing it. The left-over is not a designed quantity: 217 of it comes
from `m_1 = 80` where 49 would do (with `m_1 = 49` it would be 411 at `2^16` and 407 at `2^17`),
and the rest from the cube, which holds 1,024 pads against 638 functionals; a later pad-saving
change would eat into it. And the Lean model has the salts as an object (`SaltSeed*.lean`,
`Leaves*.lean`), so the leaf layer of the proof would be restated, not deleted. I did not test
any leaf and did not design anything.

## 7. Alternatives

1. **Shrink relations under a boundary.** Only N=2 is near `2^15`: 1,740 words over 30,720.
   With the least home region (`H = 6`, 1,792 words) the limit is 30,976 and it is 1,484 over; with
   `m_1 = 49` as well (1,559 pads, 1,664 words) 1,356 over. A floor for any mask (PROVED): the
   pads need `rank(A·P) = 1,130` dimensions, so N=2 must lose at least 822 words to fit `2^15`.
   The other relations are 5,861, 21,211 and 42,729 over. Shrinking N=2 would give one key the
   existing model; the other three need the family anyway. It is an optimisation of one proof
   size, not an alternative.
2. **A different pad budget.** Needed at `2^17` only, 2,560 words (Section 3). Not needed at
   `2^16`.
3. **Literal H4 in place of the grouped or pruned level-1 test.** The simplest predicate: no
   grouping, no carried functionals, (R1c) void. Its retry rate halves with each size: 0.51% at
   `2^15`, 0.27% at `2^16`, 0.13% at `2^17` (MEASURED, Section 4.3). At the key switch it is
   18%, so it is not a rule for every key. The designers chose the pruned check; this is the
   fallback if its level-1 bookkeeping turns out costly in Rust or Lean.
4. **One instance, not a family.** Prove `2^16` only (three keys) and leave N=5 on the seeded
   mask. Cheapest in Lean (6.1), and it leaves the largest key without a theorem.
5. **Simpler layouts.** I looked for one and did not find one with a proof. The observation of
   2.4 (no lane pad under data at the production lengths) suggests "plain pads below block `m_1`,
   one pad per block above", but the 16-fold copies of the lane pads are what (F1) uses, and
   replacing them by fresh pads costs 16 times the words. A Cantor basis (`coverage.md` §4.3)
   would still turn the rank conditions into distinctness tests at every size; it was not
   examined here.

## 8. What was not done

- Lean was not built or edited. Section 6.1 is from reading statements and from `grep`.
- The harness is the old Rust (`aebabca8`, BLAKE3). The algebra and the policy function are
  unchanged at HEAD by `rust-drift.md` §3; I verified the frames, not the whole diff.
- The hash and oracle layer (retries, Merkle openings, salts, proofs of work) is not modelled,
  as in Gate 1.
- Forced kinds were not run at 36,581 words (honest draws only there).
- The leak outside the predicate (Section 4.4) was not explained: it depends on the data length
  in a way I did not analyse.
- One zero coin at a time with H0 off (`RESULTS-S.md` D.3) was not repeated at the new sizes.
- `2^18` cannot be built by `Policy::new` and was not examined.
- The pruned check in the harness is my transcription of `PruneCheck.lean`; agreement on the
  tested draws does not prove the transcription. It reproduces the three natural rejections of
  Gate 1 at `2^15` as accepted and covered.
- No Cantor basis run. No test of any leaf for the salt question.
- The worst case of (R1c), nine separate quads of level-0 positions at `m_1 = 48`, was not run.
- The key switch runs are an extra, with fewer draws than the Recovery sizes.
- Timings are from a shared machine.

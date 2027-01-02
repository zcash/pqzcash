# Completeness of the public check where the Lean has no proof: the positions

Stream S88, 2026-12-26. Measurements and paper arguments; nothing in Lean, nothing in the Rust
sources. The question is `generic-geometry.md` §9.4 (d): a bound `pS` on the probability, over the
opened positions only, of `coinFreeBadPruned beta128 keySwitchS (2^13) (2^13)`, and evidence for or
against `CoinFreeIndepPruned` at `2^16` and `2^17`. The harness is the scratch tree of
the salt-dropping study with one more module (`coinfree.patch`). Log:
`keyswitch-completeness.draft`. Records: `results/coinfree/` of the Gate 0 harness. The study's
note, the harness, the patch, the log and the records are not in this PR.

**Status, 2026-12-26 (S94, S97).** The title and the paragraph above are those of S88. Since
then §9 is in Lean, with a better constant than this note computes: `pS ≤ 7/25` at the key
switch, `(2801/10^4)^c + 1/2^152` for `c` attempts, `2^-128` from `c = 70`
(`KeyOpeningSwitchDegree.lean`, `KeyProfilesSwitchDegree.lean`; `generic-geometry.md` §9.5). The
places below that said otherwise carry a dated correction; the measurements are unchanged.

Tags: **READ** (seen in the Lean or the code), **MEASURED** (counts and command), **PAPER** (argument
given here, not in Lean), **OPEN**.

## 0. Result

**1. The positions fail rarely, and in one known way (MEASURED, §3).** Under the law of the opened
positions (`patternLaw`: two independent uniform sets of distinct positions):

| | key switch `2^13` | `2^16` | `2^17` |
| --- | --- | --- | --- |
| trees `N_0`, `N_1`; opened `q_0`, `q_1`; words `m_1` | `2^13`, `2^13`; 58, 33; 64 | `2^18`, `2^17`; 38, 28; 80 | `2^19`, `2^18`; 38, 28; 80 |
| uniform patterns evaluated | 60,000,000 (and 2,500,000 more, §3) | 30,000,000 | 30,000,000 |
| patterns in `coinFreeBadPruned` | **116** (and 3) | **0** | **0** |
| estimate of `pS` | `1.93 · 10^-6` | | |
| one-sided 95% upper bound | **`2.26 · 10^-6`** | **`1.00 · 10^-7`** | **`1.00 · 10^-7`** |
| failing patterns outside the law of §5 | 0 of 116 | | |
| probability of the law, by counting (§6) | `1.693 · 10^-6` | `1.020 · 10^-10` | `1.275 · 10^-11` |
| Lean bound `Σ wideBound` on `extraWide 5` (§6) | `6.69 · 10^-5` | `1.058 · 10^-10` | `1.32 · 10^-11` |

**2. Every failing pattern has the same description (§5).** In each of the 116: the level-1
positions 2 and 3 are both opened and at least one level-0 position lies in `[16, 32)`; the failure is
at round 0 with rank deficit 1 (110 patterns, one class of `[16, 32)`) or 2 (6 patterns, two
classes); the positions 2, 3 and one position of `[16, 32)` are a minimal failing core. It is the
leading case of a law by blocks: for a block `k ≥ 1` with `j ≥ 1` opened level-1 positions in
`[2^k, 2^(k+1))` and `m = 2^k − j`, the opened level-0 positions of `[2^(k+3), 2^(k+4))` have more
than `4m` classes `y >> 1`, or more than `2m` quads holding a complete pair, or more than `m` octets
holding a complete quad. The law is inside Lean `extraWide 5`. "Law ⇒ failure" is a dimension count
(PAPER). "Failure ⇒ law" is MEASURED: the two agree on every one of 32.0 million patterns built to
stress it at the four sizes (§7, §8: 27.4 million stress patterns, 4.2 million minors, 0.4 million at
saturation), which include every pattern of block 1 and every minor of the blocks up to the sizes of
§7, and on every failing uniform pattern.

**3. The full check on honest attempts at the key switch (§4).** `10^6` honest attempts, 1 rejected:
95% upper bound `4.7 · 10^-6` per attempt (the law predicts 1.7 rejections). The rejected attempt is
in the law: level-1 positions 2 and 3, level-0 position 31, first round of level 1. No attempt was
rejected for any other reason, and the positions-only predicate agreed with level 1 of the full
check on every one of the 940,000 new attempts.

**4. An unconditional bound by a degree count: `pS ≤ 0.553` (PAPER, §9).** Candidate 5 of
`generic-geometry.md` §9.4 (d) lacked one step, that a certain minor is not the zero polynomial. The
step is supplied here by sending the rows to infinity one at a time; the statement that is left has
no row in it and is a Vandermonde determinant in `Ŝ_1(y)`. The bound uses no property of the basis
and none of the modulus, so it cannot be sharp, but it is below 1, which is what
`Recovery.keySwitch_rom_exhaustion_prob_le_of` needs: `(0.553 + 2/10^30)^c + 1/2^152`, below `2^-128`
from `c = 150` attempts. Its two ingredients are checked numerically (§9.3). It is not in Lean.

*Correction, 2026-12-26 (S94, S97).* It is in Lean now, and `0.553` and `c = 150` are not the
Lean's numbers. The count of §9 holds for every `d` with `d + q_1 ≤ m_1` and `q_0 ≤ 4d` (in general
`q_0 · 2 ≤ d · 2^lanes₁`), not only for `d = m_1 − q_1 = 31`, and its bound grows with `d`. The
Lean takes the least, `d = 15`, and proves `pS ≤ 7/25` (`0.2796`), so
`(2801/10^4)^c + 1/2^152`, below `2^-128` from `c = 70` attempts
(`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`,
`Recovery.keySwitch_rom_exhaustion_degree_cap_prob_le`). The paper's `0.5521` at `d = 31` is
superseded. The basis must be linearly independent over `ZMod 2`; nothing else of it is used.

**5. "33 + 58 > 64" is not an obstruction of the predicate (§8).** With the 33 rows of the key
switch, level-0 positions stay independent up to 124 classes, the dimension `4 · (64 − 33)` of what
the rows leave, and fail as soon as they exceed it (MEASURED; with the rows at infinity PAPER, §9.1).
An opening has 58.

**For the Lean, two routes.**

* *Proved bound, weak constant*: formalize §9 and instantiate the conditional theorems with
  `pS = 0.553`. Completeness at the key switch is then unconditional.
  *Done, 2026-12-26 (S94, S97)*, with `pS = 7/25`, not `0.553`. "Unconditional" means: no
  hypothesis on the positions. The endpoints keep their other hypotheses (the facts on the
  compiled circuit, the caps of the model).
* *Sharp bound, hypothesis*: state at the key switch what the other sizes have,
  `CoinFreeIndepPruned beta128 keySwitchS (2^13) (2^13) 5`; with `extraWide_prob_le` it gives
  `pS ≤ 67/10^6` (arithmetic here, not built). The evidence for it is this note. A set shaped like
  the law in place of `extraWide` would give `1.7/10^6`.

**OPEN.** A proof that nothing outside the law (or outside `extraWide 5`) fails, at any size.
`cantor.md` §2 shows that such a proof must use the modulus of `F128`. The measurements here cannot
confirm a rate of `10^-10` at `2^16`; they bound the rate on uniform patterns by `1.00 · 10^-7` and find
no counterexample among the patterns where the structure lives (§10).

## 1. What is evaluated, and how it is the Lean set

READ (`PruneComplete.lean:506`, `GoodProbLevelStep.lean:42-70`, `GoodProbLevelNovel.lean:136-142`,
`NovelCoins.lean:94-106`, `PruneGen.lean:51`, `LayoutS.lean:352`, `GoodProbCoins.lean:140-170`):

```text
coinFreeBadPruned β S N₀ N₁ = { s | ¬ CoinFree (lowFinal S) (rows₁ β G (posOf β s.2))
                                      (prune (rows₁ β G (posOf β s.2)) (fixedSingles β G (posOf β s.1))) }
```

* `posOf β s`: the field elements of the positions; with `β_b = F::from_bits(1 << b)` the element of
  index `i` is `F::from_bits(i)`.
* `rows₁`: for a level-1 position `x` the functional `a(x) : u ↦ Σ_i u_i X_i(x)` of the final words.
* `fixedSingles`: for a level-0 position `y` the tensor point with directions `Ŝ_b(y)`, `b < 3`, and
  value functional `c(y) : u ↦ Σ_i u_i X_(8i)(y)`.
* `prune`: a single whose value functional is one of the rows is dropped.
* `CoinFree`, rounds `r = 0, 1, 2`: the lanes of the rows (`2^(2−r)` of each) and the distinct upper
  functionals of the singles of the round are linearly independent on the tables with entries in
  `lowFinal` (the final words before the block-pad blocks: the first `m_1`). The singles of the next
  round are those with another single of the same upper functional and another direction on the
  folded bit (`carryFixed`).
* `patternLaw`: two independent uniform sets of `q_0` and of `q_1` distinct positions.

The harness had the full pruned check only (`good_s.rs`, `prune_level1`: the same rank test together
with the DEEP points, the weight halves and the carry rule `delta = 0`, all of which read coins). So
a positions-only function was written, twice (`pcs/beep/coin_free.rs`, new):

* `Geo::reference`: the functionals are built by the functions of the full check
  (`good_s::batched`, `upper`, `rank_blocks`, `NovelBasis::at`, `factors`), restricted to the rows
  and the level-0 positions, with the carry rule of `carryFixed`. Distinctness of upper functionals
  is equality of the factors on the whole table; independence is on the first `m_1` words; as in
  the Lean.
* `Geo::fast`, used for all the counts: `Ŝ_b` is additive, so the factors of a position are the XOR
  of rows of a table `Ŝ_b(β_i)`; the value functionals are reduced modulo the rows once and the rank
  is taken on the free columns.

`Geo::wide`, `struct_low` are Lean `wide`, `structLow`, `lowPairs` (`GoodProbExtra.lean:242-250`,
`GoodProbCoins.lean:222`, `CoinFreeTier2Bound.lean:157`). Sampling: xoshiro256++ seeded per chunk
from the experiment's BLAKE3 stream; distinct positions by redrawing, which is the uniform law on
sets.

## 2. Checks of the function (MEASURED)

`gate0 coinfree-check` (`results/coinfree/*-check.txt`):

| Check | key switch | `2^16` | `2^17` |
| --- | --- | --- | --- |
| table of `Ŝ_b(β_i)` against `NovelBasis::factors`, 4,000 positions | equal | equal | equal |
| `fast` against `reference` (verdict, ranks, counts by round), 6 modes | 1,800 of 1,800 (580 failing) | 360 of 360 (124 failing) | 360 of 360 (108 failing) |
| against `good_s::evaluate` on drawn coins: the positions-only part fails exactly when level 1 of the pruned check fails | 3,000 of 3,000 (600 failing), 10 kinds | 360 of 360 (120 failing), 6 kinds | 360 of 360 (120 failing) |
| the same on honest draws (§4) | 940,000 of 940,000 (1 failing) | | |

"The positions-only part fails ⇒ the full check fails" is also PAPER: the family of the full check
contains that of `CoinFree` at every round. The converse on drawn coins is what `GoodProb` proves up
to the coin terms (`generic-geometry.md` §9.4 (c)).

Two more checks of the sampler, at the key switch, against exact counts: Lean `wide` held on 612 of
the 60,000,000 uniform patterns (expected `1.0063 · 10^-5 · 6 · 10^7 = 603.8`), and a single was
pruned on 26,806 patterns, the same patterns on which `lowPairs` holds.

## 3. Uniform patterns (MEASURED)

`gate0 coinfree --profile P --mode uniform --samples N --chunk 100000 --first 0 --master 1`
(`scripts/run_coinfree.sh`; `results/coinfree/{ks,16,17}-uniform.txt`). Each failing pattern is
written with its positions, ranks and a minimal failing core (positions removed one at a time while
the pattern still fails).

| | patterns | fail | at round | one-sided 95% bound | two-sided 95% interval | the law predicts |
| --- | --- | --- | --- | --- | --- | --- |
| key switch | 60,000,000 | 116 | 0 (all) | `135.3 / 6·10^7 = 2.26 · 10^-6` | `[1.60, 2.32] · 10^-6` | 101.6 failures (`Pr[≥ 116] = 0.086`) |
| `2^16` | 30,000,000 | 0 | | `1.00 · 10^-7` | | 0.003 failures |
| `2^17` | 30,000,000 | 0 | | `1.00 · 10^-7` | | 0.0004 failures |

The bounds are exact Poisson limits (`3.00 / N` when nothing fails). Rounds 1 and 2 were populated
(a complete pair of level-0 positions) in 11,032,237 and 242 of the key-switch patterns and never
failed.

The three runs above used the first build of the module, which evaluates the predicate and `wide`
but not the law; the law was computed afterwards on the 116 records. A further 2,500,000 uniform
patterns at the key switch (chunks 600 to 624, `ks-uniform-b.txt`) were run with the final build,
which evaluates the law on every pattern: 3 fail, the law holds on those 3 and on no other pattern
(again positions 2, 3 and one position of `[16, 32)`). With them: 62,500,000 patterns, 119
failures, estimate `1.90 · 10^-6`, one-sided 95% bound `2.22 · 10^-6`; the law predicts 105.8.

At `2^16` and `2^17` the count says only that the rate is below `10^-7`. The conditional theorems
claim `106/10^12` and `14/10^12`; the law of §5 gives `102/10^12` and `12.8/10^12`. What bears on
`CoinFreeIndepPruned` at those sizes is §7: no pattern outside `extraWide 5` fails among the
patterns built to fail.

## 4. The full check on honest attempts at the key switch (MEASURED)

`gate0 coinfree-full`: the coins of `configure` (kind `honest`, random `ℓ`; the draws of the
command `goods` of `RESULTS-GENERAL.md`), the full pruned check `good_pruned()`, and the
positions-only predicate on the same positions. Ids 1,060,000 to 1,999,999; with the 60,000 draws
of `coverage-general.md` §4.6 (ids 1,000,000 to 1,059,999) that is `10^6` honest attempts.

| | draws | rejected by the pruned check | kinds | positions-only predicate fails | the two differ |
| --- | --- | --- | --- | --- | --- |
| ids 1,000,000 to 1,059,999 (`coverage-general.md`) | 60,000 | 0 | | not evaluated | |
| ids 1,060,000 to 1,679,999 | 620,000 | 1 | `Good.4`: independence at the first round of level 1 | 1 (the same draw) | 0 |
| ids 1,680,000 to 1,999,999 | 320,000 | 0 | | 0 | 0 |
| all | 1,000,000 | **1** | | | |

One-sided 95% bound: `4.74 / 10^6`. The kinds that the harness distinguishes are `H0'`, `H1`,
`H2.t`, and `Good.i` for each round of each level; the only one that occurred is `Good.4`, once.
The coin terms of the Lean, `(69 + 50·2^13 + 39076)/2^128`, are far below anything a count can see,
and nothing contradicts them: every rejection is positional. (The first process was stopped after
658,000 draws, once a second process had taken the upper ids; `results/coinfree/ks-full.txt`.)

## 5. The failing patterns, and the law

### 5.1 Block spaces (PAPER)

For a level-1 position `x ∈ [2^k, 2^(k+1))`: `Ŝ_k(x) = 1` and `Ŝ_b(x) = 0` for `b > k`, because
`x ∈ β_k + V_k`. So `a(x) = (u, u, 0, …)` with `u = (X_B(x))_(B < 2^k)`. For a level-0 position
`y ∈ [2^(k+3), 2^(k+4))`: `Ŝ_(k+3)(y) = 1` and the higher ones vanish, so `c(y) = (v, v, 0, …)`,
`v = (X_(8B)(y))_(B < 2^k)`. Let `D_k = {(u, u, 0, …)}`, of dimension `2^k`; `D_0 = F·(1, 1, 0, …)`
(position 1 and level-0 `[8, 16)`); `D_(−1) = F·e_0` (position 0 and level-0 `[0, 8)`). For
`K ≤ 5`, `D_(−1) ⊕ D_0 ⊕ … ⊕ D_K` is the space of the first `2^(K+1)` final words. The rows of block
`k` and the values of block `k` lie in `D_k`. The `2^k` rows of a block are a basis of `D_k`
(evaluations of the polynomials of degree `< 2^k` at `2^k` points); so are its `2^k` values, one per
octet. In blocks 0 and −1 the value is the row, and is pruned when the row is opened: a single was
pruned exactly on the patterns of `lowPairs` in every run (MEASURED, e.g. 451,471 = 451,471 in the
stress runs at the key switch).

In words: `D_k` is the space of functionals of `p = Σ u_B X_B` that read only the restriction of
`p` to the coset `β_k + V_k`; the values read the restriction of the twisted polynomial to the
corresponding coset of the twisted basis; the two restrictions have the same coefficient map
`u ↦ (u_B + u_(B + 2^k))_B`.

### 5.2 The law

For a block `k ≥ 1` let `j` be the number of opened level-1 positions in it and `m = 2^k − j`. Among
the opened level-0 positions of the block count the classes `y >> 1`, the quads `y >> 2` that hold a
complete pair `{2a, 2a + 1}`, and the octets `y >> 3` that hold a complete quad. A pattern is in the
law if for some `k` one of the three counts exceeds `4m`, `2m`, `m` (rounds 0, 1, 2). With `j = 0`
the counts cannot exceed them. `Geo::law` in the harness; `scripts/coinfree_failures.py` recomputes
it from the records.

**Law ⇒ failure (PAPER).** The upper functionals of round `r` of the singles of block `k` are
tensors of a lane vector in `F^(2^(2−r))` with a value in `D_k`. Modulo the lanes of all the rows
they lie in `F^(2^(2−r)) ⊗ (D_k / (D_k ∩ span a(R)))`, of dimension at most `2^(2−r) · m` because
the `j` rows of the block are independent elements of `D_k`. The distinct upper functionals of the
round are counted by the classes, the quads with a pair and the octets with a quad. More functionals
than dimensions are dependent.

**Law ⊂ `extraWide 5` (PAPER).** `wide k` is
`(2^k ≤ c_1 ∧ 1 ≤ c_0) ∨ (2^k − 1 ≤ c_1 ∧ 5 ≤ c_0) ∨ (1 ≤ c_1 ∧ 9 ≤ c_0)` with `c_1 = j` and `c_0`
the opened level-0 positions of the block. If `m = 0` one level-0 position is enough for the law
and the first clause holds. If `m = 1` more than 4 classes are at least 5 positions (rounds 1 and 2
need 6 and 8): second clause. If `m ≥ 2`, at least 9: third clause. A block `k ≥ 6` needs more than
`4 (64 − q_1)` classes, 124 or 144, more than `q_0`. In the runs the law never held outside
`extraWide 5` at the production numbers of positions (column `law-not-wide`).

**Failure ⇒ law: MEASURED, OPEN as a statement** (§3, §7, §8; §10 for what it is).

### 5.3 The failing patterns

Uniform, key switch, all 116 (`results/coinfree/ks-uniform.jsonl`, one record each;
`scripts/coinfree_failures.py`):

| | |
| --- | --- |
| level-1 positions 2 and 3 both opened | 116 of 116 |
| level-0 positions in `[16, 32)` | one in 110 patterns, two (in two classes) in 6 |
| failing round | 0 in all; rounds 1 and 2 pass |
| rank at round 0 | one less than the number of functionals (110), two less (6): the number of classes in `[16, 32)` |
| minimal failing core | `{2, 3}` and one position of `[16, 32)`: 116 of 116 |
| in the law / in Lean `wide 1` | 116 / 116 |
| other opened positions below 64 (level 1) or 512 (level 0) | present in 25 and 112 patterns; not in any core |

The positions of `[16, 32)` that occur: every one of the 16, between 3 and 13 times each. The list
(`chunk.index` of the run and the level-0 positions in `[16, 32)`) is in the appendix.

This is block 1 of the law with `j = 2`, `m = 0`: the two rows `a(2)`, `a(3)` span `D_1`, and any
value of block 1 lies in `D_1`, so its four lanes are in the span of the lanes of the two rows.

Honest attempts, full check: one rejection in `10^6`, id 1,236,772: level-1 positions 2 and 3 (and
37) opened, level-0 position 31; the pruned check fails at `Good.4` only; the positions-only
predicate fails at round 0 with rank 189 of 190; minimal core `{2, 3}` and `{31}`. The same family.

Uniform, `2^16` and `2^17`: none, 0 of 30,000,000 at each size. Lean `wide` held on no pattern
(expected 0.003 and 0.0004); a single was pruned on 22 and on 5 patterns (`lowPairs`: 22 and 5);
round 1 was populated in 80,767 and 40,303 patterns and passed.

### 5.4 The block boundary (MEASURED)

`gate0 coinfree-scan`, 200 patterns per cell, the other positions far (level 1 above `2^7`). Key
switch, block 2: level-1 `[4, 8)`, level-0 `[32, 64)`; rows `j`, columns the number of level-0
positions in the block; `w` marks Lean `wide`:

```text
 j \ i     0     1     2     3     4     5     6     7     8     9    10    11    12    13    14
     0     0     0     0     0     0     0     0     0     0     0     0     0     0     0     0
     1     0     0     0     0     0     0     0     0     0     0w    0w    0w    0w    1w   14w
     2     0     0     0     0     0     0     0     0     0    39w  116w  168w  190w  197w  200w
     3     0     0     0     0     0   149w  189w  200w  200w  200w  200w  200w  200w  200w  200w
     4     0   200w  200w  200w  200w  200w  200w  200w  200w  200w  200w  200w  200w  200w  200w
```

Failures begin at `4m + 1` positions (13, 9, 5, 1) and are partial there because two positions can
share a class. `wide` begins at 9 for `j = 1`: it is a superset, as its docstring says. Blocks 1, 3
and 4, and the other sizes (the same picture): `results/coinfree/*-scan.txt`, 102,000 patterns per
size, the law and the predicate agree on all.

## 6. The probability of the law, and of `extraWide`, by counting

`scripts/law_probability.py` (exact rational arithmetic; block 1 by enumeration of its `2^16`
level-0 subsets; for `k ≥ 2` the event needs `4m + 1` positions in the block, which is used as an
upper bound). `results/coinfree/law-probability.txt`.

| | key switch | `2^15` | `2^16` | `2^17` |
| --- | --- | --- | --- | --- |
| leading term: 2 and 3 opened, a level-0 position in `[16, 32)` | `1.5738·10^-5 × 0.10755 = 1.6926·10^-6` | `7.934·10^-10` | `1.0196·10^-10` | `1.2751·10^-11` |
| the law, blocks 1 to 5 | `1.6929·10^-6` to `1.6932·10^-6` | `7.934·10^-10` | `1.0196·10^-10` | `1.2751·10^-11` |
| exact `Σ_k Pr[wide k]`, `k = 1..5` | `1.006·10^-5` | `7.934·10^-10` | `1.0196·10^-10` | `1.2751·10^-11` |
| Lean `Σ_k wideBound`, `k = 1..5` (`extraWide_prob_le`) | `6.69·10^-5` | `8.24·10^-10` | `1.058·10^-10` | `1.32·10^-11` |

The last row reproduces the Lean's 825, 106 and 14 per `10^12`. At the three Recovery sizes the law,
`wide` and `wideBound` agree to 4%: almost all of each is block 1. At the key switch `extraWide 5`
is loose by a factor 6 and its bound by a factor 40: its third clause in block 5 (one level-1
position in `[32, 64)` and nine level-0 positions in `[256, 512)`) has probability `8.4·10^-6`
(`wideBound`: `6.5·10^-5`), and no such pattern failed unless the law held: of the stress patterns of
§7 at the key switch 2,886,821 were in `extraWide 5` (the 1,900,000 `tight` ones by construction, and
2,480 of the mode `crowded:0:0:6`); 193,471 of them failed, all in the law.

## 7. Stress patterns: the law against the predicate (MEASURED)

Every pattern is evaluated by `fast` and by `Geo::law`; the summary counts the patterns on which
they differ (`FAILED-NOT-LAW`, `LAW-NOT-FAILED`) and the failing patterns outside `extraWide 5`
(`FAILED-NOT-WIDE`). Modes (`gate0 coinfree --mode …`):

* `dense:A:J:I`: up to `J` level-1 positions below `2^A` and up to `I` level-0 positions below
  `2^(A+3)`, the others uniform. Eight values of `(A, J, I)` from `3:6:16` to `12:28:38`.
* `aligned:J`: up to `J` level-0 positions inside the octets `8x .. 8x + 7` of opened level-1
  positions `x`.
* `crowded:P:Q:O`: `P` complete pairs, `Q` complete quads, `O` complete octets of level-0 positions
  at uniform places (rounds 1 and 2 are then populated in every pattern).
* `tight:K:M:C`: a pattern at the capacity of block `K`: all its level-1 positions but `M`, and
  `4M/C` octets of its level-0 block with `C` classes in each, so `4M` classes against `4m = 4M`.
* `coinfree-exhaust --k 1`: every subset of the 16 level-0 positions of block 1 with every subset
  of `{2, 3}`.
* `coinfree-minors --k K --m M`: every pattern "all rows of block `K` but `M`, and `M` octets with
  their four classes". Round 0 passes on such a pattern exactly when the `M × M` minor (those
  octets against the missing rows) of the matrix `Θ_K` of the values of the block in the basis of
  its rows is not zero (PAPER: the four classes of an octet have independent lane vectors, so the
  family is `F^4 ⊗` the `M` values in the quotient of dimension `M`). These are the minors of
  `cantor.md` §2.4, of which one vanishes for another modulus. The blocks lie below position 512,
  so the minors are the same field elements at every size.
* `coinfree-scan`: the cells of §5.4.

| | key switch | `2^16` | `2^17` | `2^15` |
| --- | --- | --- | --- | --- |
| `dense`: patterns / failing | 3,500,000 / 193,402 | 4,000,000 / 181,553 | 4,000,000 / 181,702 | 2,400,000 / 109,051 |
| `aligned`, `crowded`: patterns / failing | 1,800,000 / 69 | 1,800,000 / 0 | 1,800,000 / 0 | 600,000 / 0 |
| `tight`: patterns / failing | 1,900,000 / 0 (19 modes) | 1,500,000 / 0 (15 modes) | 1,500,000 / 0 (15 modes) | 1,500,000 / 0 (15 modes) |
| block 1 exhaustive: patterns / failing | 262,144 / 182,529 | 262,144 / 182,529 | 262,144 / 182,529 | |
| scan of blocks 1 to 4 | 102,000 | 102,000 | 102,000 | |
| all of the above | 7,564,144 | 7,664,144 | 7,664,144 | 4,500,000 |
| predicate ≠ law | **0** | **0** | **0** | **0** |
| failing outside `extraWide 5` | **0** | **0** | **0** | **0** |
| rounds 1, 2 populated (patterns of the first two rows) | 3,128,992; 1,299,401 | 2,486,386; 1,030,678 | 2,482,159; 1,030,442 | |
| in `dense:3:6:16`: failing at round 1 only / at round 2 | 70 / 359 | 52 / 309 | 72 / 283 | 42 / 175 |

Minors (`results/coinfree/ks-minors.txt`), key switch geometry, all nonzero:

| block | sizes `M` tested exhaustively | minors |
| --- | --- | --- |
| 1, 2, 3 | every size | 4; 16, 36, 16; 64, 784, 3,136, 4,900, 3,136, 784, 64 |
| 4 | 1, 2, 3, 4 | 256; 14,400; 313,600; 3,312,400 |
| 5 | 1, 2 | 1,024; 246,016 |

Cross-checks at the other sizes: block 4, `M = 2` at `2^16` and `M = 3` at `2^17`: 14,400 and
313,600 patterns, none failing, as at the key switch.
Larger minors are sampled by `tight:K:M:4` (row `tight` above; `M` up to 14 at the key switch and 9
elsewhere), the same count with the classes spread over more octets by `C = 2` and `C = 1`.

So the finite part of what `cantor.md` §2 calls "a statement about the modulus" holds wherever it was
tested: all minors of size up to 4 in block 4 and up to 2 in block 5 exhaustively, and a sample of
the larger ones.

## 8. Saturation: how far the values are from dependent (MEASURED)

The same predicate with other numbers of opened positions than the geometry has (`--q0`, `--q1`),
uniform patterns (`scripts/run_saturation.sh`). The whole space is a block for the dimension
count: with `q_1` rows the classes cannot exceed `4 (m_1 − q_1)`. If the positions were special in
any other way the predicate would fail below that count.

| key switch, `m_1 = 64` | capacity `4 (64 − q_1)` | at capacity: failing of 20,000 | one above: failing of 20,000 |
| --- | --- | --- | --- |
| `q_1 = 16` | 192 | 0 | 1,985 |
| `q_1 = 33` (the geometry's) | 124 | 0 (and 0 at `q_0 = 110`) | 7,706 |
| `q_1 = 48` | 64 | 0 | 15,523 |
| `q_1 = 60` | 16 | 0 | 19,705 |
| `q_1 = 63` | 4 | 0 | 19,978 |

| `m_1 = 80` | capacity | at capacity, `2^16` / `2^17`, of 10,000 | one above, `2^16` / `2^17` |
| --- | --- | --- | --- |
| `q_1 = 28` (the geometry's) | 208 | 0 / 0 | 9,203 / 9,579 |
| `q_1 = 60` | 80 | 0 / 0 | 9,896 / 9,929 |
| `q_1 = 76` | 16 | 0 / 0 | 9,997 / 9,997 |
| `q_1 = 79` | 4 | 0 / 0 | 10,000 / 9,999 |

The failures one above are exactly the patterns whose positions are in more classes than the
capacity (two positions can share a class): the law with the whole-space count agrees with the
predicate on all 380,000 patterns. Rounds 1 and 2 at the key switch (`q_0 = 132`, 3,000 patterns
each): 62 complete pairs pass (4 patterns have a 63rd quad with a pair, and fail), 63 fail in 1,863;
31 complete quads pass, 32 fail in 2,373. A first run at `q_1 = 33`, `q_0 = 124` (50,000 patterns)
had one failure, a pattern of the block law.

So at every codimension tried the predicate passes up to the dimension and fails right above it.
This answers candidates 3 and 4 of `generic-geometry.md` §9.4 (d) from the other side: independence
"on the final words" and "no closed row" fail on almost every draw because they are stronger than
the predicate; the predicate itself has room to spare (58 of 124).

## 9. A degree count: `pS ≤ 0.553` at the key switch (PAPER)

**Lean status, 2026-12-26 (S94, revised S97).** Formalized, for every geometry and every basis
linearly independent over `ZMod 2`, as `DegreeCount.coinFreeBadPruned_degree_prob_le`
(`CoinFreeDegree.lean`); no step was found false. **The paper's `0.5521` with `d = 31` is
superseded by the Lean's `7/25` at `d = 15`**: in the Lean `d` is a free parameter (any `d` with
`d + q_1 ≤ m_1` and `q_0 · 2 ≤ d · 2^L`; the rows at infinity are the coordinates `d, …,
d + q_1 − 1`), the bound grows with `d`, and 15 is the least at the key switch (cap `c = 70`,
not 150). **The note's sharper mix with `P_4` is not formalized**: the Lean charges rounds 2 and
3 to the pair event alone, `q_1 d (4 + 3 P_2)/(N_1 + 1 − q_1)` with `P_2 ≤ 1653/8135`; with the
note's mix the value at `d = 15` would be `0.267` instead of `0.2796`. The other differences
(positions counted as sets by a double count, no law of sequences; the earlier rows `x_j`
removed by root multiplicities `2^L`, not by dividing by `Z`; one room condition implies the
three; "for every basis" needs independence over `ZMod 2`) are listed in `generic-geometry.md`
§9.5. The text of §9 below is the paper proof as written in S88, with `d = 31`.

Notation: `d = m_1 − q_1` (31 at the key switch), `u_y = Ŝ_1(y)`, `v_y = Ŝ_2(y)`, `t_y = Ŝ_3(y)`. For
every basis, `S_(b+1) = S_b · (S_b + S_b(β_b))`, so `v` is a polynomial of degree 2 in `u` and `t`
one of degree 2 in `v`: `t = T(u)`, `deg T = 4`. `u` takes one value on each class `y >> 1`, `v` on
each quad, `t` on each octet, and distinct values on distinct ones. The value functional is
`c(y) = (X'_B(t_y))_B`, with `X'_B` of degree `B` in `t`: the novel polynomials of the twisted basis.
The lane vectors are `(1, u, v, uv)` at round 0, `(1, v)` at round 1, `(1)` at round 2.

A *row at infinity* is a coordinate functional `e_B : w ↦ w_B` of the final words. Since `X_B` has
degree `B`, `e_B` is, on the polynomials `Σ_(i ≤ B) w_i X_i` of degree at most `B`, the leading
coefficient up to a constant: the limit of `a(x) / X_B(x)` as `x → ∞`.

For `0 ≤ s ≤ q_1` let `G_s(x_1, …, x_s; Y)` say: the rounds are independent (as in `CoinFree`, no
pruning) for the rows `a(x_1), …, a(x_s)`, the rows at infinity `e_(m_1 − 1), …, e_(d + s)`
(`q_1 − s` of them), and the singles of `Y`. `G_(q_1)` is the predicate without pruning; it implies
the predicate with pruning, whose family is a subfamily.

### 9.1 All the rows at infinity: a Vandermonde determinant

`G_0` has the rows `e_d, …, e_(m_1 − 1)`. Modulo them the value functional is
`(X'_B(t_y))_(B < d)`, and the round-0 functional of the class of `y` has the `4d` coordinates
`g(u_y) · X'_B(T(u_y))`, `g ∈ {1, u, Q(u), u·Q(u)}`, `B < d`, where `v = Q(u)`. As polynomials in
`u` they have the degrees `4B + {0, 1, 2, 3}`: every degree from 0 to `4d − 1` once. So the vector
of a class is an invertible linear image of `(1, u_y, …, u_y^(4d − 1))`, and the vectors of any
`n ≤ 4d` distinct classes are independent (Vandermonde). In the same way round 1 holds for any
`n ≤ 2d` quads (degrees `2B + {0, 1}` in `v`) and round 2 for any `n ≤ d` octets.

**`G_0` holds for every `Y` with at most `4d` classes, `2d` quads holding a pair and `d` octets
holding a quad, for every basis** (2026-12-26: in the Lean, for every basis whose elements
`β_0, …, β_(n−1)` are linearly independent over `ZMod 2`; so in §9.3 too)**.** At the key switch: 124, 62, 31, against at most 58, 29, 14.

### 9.2 One row back from infinity: at most `4d` bad positions

Fix `x_1, …, x_(s−1)` distinct and `Y`, and suppose `G_(s−1)`. Let
`U_0 = span(a(x_1), …, a(x_(s−1)), e_(m_1 − 1), …, e_(d + s))`. The vectors `w` that `U_0` kills are
the polynomials of degree `< d + s` that vanish at `x_1, …, x_(s−1)`: `Z · q` with
`Z = Π (X − x_j)` and `deg q ≤ d`, a space `K` of dimension `d + 1`. On `K`, in the coordinates
`q_0, …, q_d`:

```text
a(x)        =  Z(x) · (1, x, …, x^d)
e_(d + s − 1)  =  κ · (0, …, 0, 1)            (κ ≠ 0)
```

`G_(s−1)` adds `e_(d+s−1)` to `U_0`, `G_s` adds `a(x_s)` instead. Round 0: let `V` be the span, in
`F^4 ⊗ K*`, of the functionals of the classes of `Y`, and `φ` the quotient by `V`. For `μ ∈ F^4`
put `L_x(μ) = φ(μ ⊗ (1, x, …, x^d)) = Σ_i x^i L^(i)(μ)`. `G_(s−1)` says that the functionals of
the classes are independent on `K` and that `L^(d)` is injective. Take a projection `π` with
`π ∘ L^(d)` invertible on `F^4`. Then `det(π ∘ L_x)` is a polynomial in `x` of degree at most `4d`
whose coefficient of `x^(4d)` is `det(π ∘ L^(d)) ≠ 0`. At every `x` that is not one of its at most
`4d` roots and not an `x_j`, `L_x` is injective, which is `G_s` at round 0. Rounds 1 and 2: the
same with `F^2` and `F^1`: at most `2d` and `d` roots.

### 9.3 The bound

The rows are a uniform sequence of distinct positions. If the predicate fails at round `r` there is
a first `s` with `G_(s−1)` and not `G_s` at that round, and then `x_s` is one of at most
`2^(2−r) d` positions among the `N_1 − s + 1` it is uniform on. Round 1 has singles only if `Y`
holds a complete pair, round 2 only if it holds a complete quad. So, for every basis,

```text
Pr[coinFreeBadPruned] ≤ q_1 · d · (4 + 2·P_2 + P_4) / (N_1 − q_1 + 1)
P_2 = Pr[Y holds a complete pair] ≤ (N_0/2) · q_0 (q_0 − 1) / (N_0 (N_0 − 1))
P_4 = Pr[Y holds a complete quad] ≤ (N_0/4) · q_0 ⋯ (q_0 − 3) / (N_0 ⋯ (N_0 − 3))
```

| | `d` | `q_1 · 4d / (N_1 − q_1 + 1)` | `P_2` | bound |
| --- | --- | --- | --- | --- |
| key switch | 31 | `33 · 124 / 8160 = 0.5015` | 0.2018 | **0.5521** |
| `2^16`, full-message geometry of `8fd5d966` | 52 | `28 · 208 / 131045 = 0.0444` | 0.0027 | 0.0445 (the Lean had `187/10^6` at that geometry) |
| `2^17`, full-message geometry of `8fd5d966` | 52 | 0.0222 | 0.0013 | 0.0222 (the Lean had `48/10^6` at that geometry) |

At the key switch this is the `0.50` of candidate 5, with its missing step ("some minor is not the
zero polynomial") supplied by the leading coefficient, plus the two later rounds. As that candidate
notes, no count that ignores the basis can go below `q_0 q_1 / N_1 = 0.23`. With the conditional
theorem: `(0.5521 + 2/10^30)^c + 1/2^152`; `0.5521^c ≤ 2^-128` from `c = 150`, `≤ 2^-152` from
`c = 178`. (2026-12-26: superseded. The Lean has `7/25` at `d = 15` and `2^-128` from `c = 70`;
see the dated line at the top of §9.)

Numerical checks of the two ingredients (MEASURED; harness options `--inf N` for `N` rows at
infinity and `--noprune`, command `coinfree-roots`; `scripts/run_infinity.sh`):

* *§9.1 at the key switch* (33 rows at infinity, no real row; 20,000 patterns per case). 124
  level-0 positions among the lowest 256, among the lowest 512, or uniform: 0 fail. The 124 classes
  `0, …, 123` exactly: pass; 125 classes: fail. Uniform 125 positions: 7,662 fail; 132 positions
  among the lowest 256: 9,099 fail; in both, exactly the patterns with more than 124 classes.
  62 complete pairs: pass (45 patterns have a 63rd quad with a pair and fail at round 1);
  63: 12,301 fail at round 1. 31 complete quads: 0 fail; 32: 15,620 fail at round 2. The count
  "more than `4d`, `2d`, `d`" agrees with the predicate on all 180,000 patterns.
* *§9.1 at `2^16`* (`d = 52`; 28 rows at infinity; 5,000 patterns per case). 208 positions among the
  lowest 512, or uniform: 0 fail; 209 uniform: 4,597 fail. 104 complete pairs: 0; 105: 4,769.
  52 complete quads: 0; 53: 4,907.
* *The statements `G_s` in between* (`s` uniform rows and `q_1 − s` at infinity; 10,000 uniform
  patterns per case). Key switch, `s = 1, 8, 16, 24, 32`: 124 positions: 0 fail at every `s`;
  125 positions: 3,840, 3,796, 3,846, 3,897, 3,889 fail (the patterns with 125 classes). `2^16`,
  `s = 14`, 5,000 patterns: 208: 0; 209: 4,600.
* *§9.2 at the key switch* (`coinfree-roots`: a pattern with one row fewer, then each of the 8,192
  positions as the last row; 16 patterns per case; in all 144 patterns the family with the row at
  infinity in place of the last row passes):

  | rows | level-0 positions | pruning | most bad positions of the last row, by round | bounds |
  | --- | --- | --- | --- | --- |
  | 32 real | uniform | yes | 0, 0, 0 | 124, 62, 31 |
  | 32 real | up to 58 below 128 | yes | 6, 0, 0 | |
  | 32 real | up to 58 below 128 | no | 8, 2, 1 | |
  | 32 real | up to 58 below 256 | no | 2, 1, 0 | |
  | 32 real | up to 58 below 64 | no | 8, 8, 4 | |
  | 32 real | 20 pairs, 4 quads, 1 octet at uniform places | no | 0, 0, 0 | |
  | 16 real, 16 at infinity | up to 58 below 256 | no | 2, 1, 0 | |
  | 32 at infinity | up to 58 below 128 | no | 8, 2, 1 | |
  | 32 at infinity | up to 58 below 512 | no | 2, 0, 0 | |

  The bounds are never approached: the bad positions found are the low rows of the law (and, without
  pruning, the rows 0 and 1 under a value of their octet). The count of §9.2 is a degree, not an
  estimate of how many positions are bad.

What a formalization needs: `CoinFree` for rows that are arbitrary functionals (the Lean's `rows` is
already a family of functionals); the degree of `X_B`; the recursion `S_(b+1) = S_b (S_b + S_b β_b)`
for the degrees in `u`; one determinant with a leading coefficient (`Polynomial.card_roots'`); a
union bound along a uniform sequence of distinct positions, as `coinFreeBad_prob_le` has for its
count. Not attempted here. (2026-12-26: done in S94, with a double count over sets in place of
the uniform sequence, and without the recursion for the degrees in `u`; `generic-geometry.md`
§9.5.)

## 10. The sharp statement: what a proof would target (PAPER, OPEN)

The statement (GP): outside the law, at each round, the upper functionals of the singles are
independent modulo the lanes of the rows. By §5.1 it has three layers.

1. *Inside the blocks* (level-1 positions below 64, level-0 below 512). The problem splits by block
   and, in block `k` with `m` rows missing, asks that the values of any octets be in general
   position in the `m` dimensions left, with their lane vectors. For `m` octets with four classes
   each this is an `m × m` minor of `Θ_k` (§7). A finite statement: block 1 completely (262,144
   patterns), and the minors of §7. All of it could be decided by computation in `F128`, but not by
   `decide` at the sizes that matter (block 5 has `C(32, m)^2` minors of size `m`).
2. *High positions among themselves.* Nothing was found (§3, §8): 0 failures outside the blocks in
   every run, and saturation exact. No finite description.
3. *High rows against low blocks.* High rows have components in every `D_k`; the same.

`cantor.md` §2: for another irreducible modulus a `2 × 2` minor of `Θ_4` vanishes, so layer 1 is
arithmetic in `F128` and a proof of GP must use the modulus. That is why §9, which does not use it,
stops at 0.55, and why the sharp statement stays a hypothesis:

* at the key switch, `CoinFreeIndepPruned beta128 keySwitchS (2^13) (2^13) 5`, as at the other
  sizes, giving `67/10^6` through `extraWide_prob_le`;
* or, sharper, the same with the law in place of `extraWide 5`: `1.7/10^6`. For a loop of `c`
  attempts the difference is immaterial.

## 11. OPEN

* GP (§10) at every size: the hypothesis of the sharp forms at `2^16`, `2^17` and of any sharp form
  at the key switch.
* §9 is on paper. Until it is in Lean the key switch has no proved `pS`. *Closed, 2026-12-26
  (S94, S97)*: §9 is in Lean and the key switch has the proved `pS = 7/25` (at `d = 15`). Open
  in its place: the note's sharper mix with `P_4`, and any bound below the floor `0.23` of a
  count that ignores the basis.
* Rates below about `10^-7` cannot be seen on uniform patterns, and the stress modes are not the law
  of an opening. A failure mode that needs several high positions in a special relation (layer 2)
  would be visible here only above that rate.
* The basis `beta128` and the placements of the four profiles only.
* `67/10^6` (the value of `Σ wideBound` at the key switch) is arithmetic here, not a Lean theorem.
  *Closed, 2026-12-26 (S94)*: it is `Prune.keySwitch_extraWide_prob_le`, and the conditional
  sharp form is `Recovery.keySwitch_rom_exhaustion_indep_prob_le`.

## Appendix A: commands and files

Scratch root: a scratch directory, not in this PR; the binary is the `gate0` example
built offline as in the salt-dropping study, with `coinfree.patch` applied on top of
`leaves.patch`. The build directories were deleted at the end.

```text
gate0 coinfree         --profile P --mode M[,M…] --samples N --chunk C --first 0 --master 1 --threads T
                       [--q0 Q] [--q1 Q] [--inf N] [--noprune] [--far 7] [--nb 5] [--max-out K] --out F.jsonl
gate0 coinfree-check   --profile P --samples N --mode … --kinds …
gate0 coinfree-full    --profile P --first ID --samples N --threads T --out F.jsonl
gate0 coinfree-exhaust --profile P --k 1 --threads T
gate0 coinfree-minors  --profile P --k K --m M --threads T
gate0 coinfree-scan    --profile P --samples N --kmax 4 --imax 14 --threads T
gate0 coinfree-roots   --profile P --mode M [--q1 Q --inf N] [--noprune] --samples N --threads T --out F.jsonl
scripts/run_coinfree.sh, run_dense.sh, run_modes.sh, run_minors.sh, run_saturation.sh, run_infinity.sh
scripts/coinfree_failures.py F.jsonl …     classes of failing patterns (§5.3)
scripts/coinfree_summary.py DIR            the tables of §3, §7, §8 from the summary lines
scripts/law_probability.py                 §6
```

Profiles: `keyswitch^S:80:64:6`, `small@32460^S` (`2^16`), `small@73449^S:64:80:12` (`2^17`),
`small@30231^S` (`2^15`). Summary lines: `results/coinfree/*.txt`; records of failing patterns:
`*.jsonl` (all of them for the uniform runs, the first 20 or 50 per mode for the stress runs, and
every pattern on which the law and the predicate differ: there is none).

## Appendix B: the failing uniform patterns at the key switch

`chunk.index` (chunk of 100,000 patterns, master 1) and the opened level-0 positions in `[16, 32)`.
In every one the level-1 positions 2 and 3 are opened. Full positions:
`results/coinfree/ks-uniform.jsonl`.

```text
 11.16056  31         137.5278   19         218.73562  31         318.34934  28         439.24127  18         527.87649  18
 15.67651  27         142.52588  29         218.79794  17         319.43535  26         445.97752  24         534.38053  21,28
 39.88282  17         152.45771  22         218.89914  29         324.78029  27         459.34689  22         536.37875  31
 41.70009  18         168.3513   22         220.80726  26         326.8210   23         461.75129  20         539.29732  27
 53.62843  22         169.66605  31         222.408    21         327.19225  27         472.84541  29         543.38077  25
 62.11728  26         170.46345  21         231.70993  29         333.44630  28         475.40780  20,26      543.95763  30
 69.18190  30         171.26959  28         232.35576  23         334.74667  23         478.67851  21         545.52082  24
 80.87466  26,29      171.55777  18         235.49702  21         353.6187   27         481.21271  17         548.37374  25
 85.28551  17         171.92698  27         244.19032  24         359.52240  19         481.68784  19,20      554.86872  21
 89.65069  29         176.10328  29         244.69161  30         374.20650  17         484.92866  28         555.69210  30
 93.89416  27         178.99946  22         252.35689  24         376.47763  22         498.73082  26         557.32291  20
103.18898  25         187.32431  31         257.69093  23         377.47774  20         499.46872  20         565.65610  18
110.78342  16,18      198.97520  30         258.17582  23         381.24955  31         503.71626  26         566.63399  25
110.92525  24         200.36705  18         259.94898  26         382.85161  30         508.58804  24,30      567.53406  24
112.98498  27         201.95596  21         281.84706  22         390.23413  21         510.30071  26         581.11933  29
115.5172   16         207.96131  26         284.80218  18         394.75841  25         513.14142  21         592.19778  31
118.25450  22         208.89902  31         307.60100  28         404.75964  22         520.49210  18
126.22473  22         215.18472  26         317.64717  24         408.24660  19         525.8982   23
129.70548  21         216.48659  26         317.78005  29         416.20372  24         525.63019  30
132.57100  18         218.45543  30         318.13407  26         433.98845  24         525.71600  16
```

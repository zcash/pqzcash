# Exact pad coverage of the check-free prover at `a71b2fe4`

**Status (2027-01-01): a measurement and a paper analysis, not a Lean result; §6 records the
later Lean proof of the KS case. All tables are
computed from recorded runs; §5 says which job lists completed and which were cut short. The
harness is a local research branch on common `a71b2fe4` and is not published (§9). Not reviewed.**

The production prover at `zakura-core/common` `a71b2fe4` (fixed pad placement) makes one attempt
and runs no rank check. This note measures, on the real opening code, how often the exact
coverage condition (Lean `Covers`, `Covers.lean:54`) fails for the two profiles the trace checker
pins, and states the exact criterion on the opened positions.

Status words: **MEASURED** (counts, commands in §9), **PAPER** (argument written here, not in
Lean), **COMPUTED** (a finite computation that settles the statement), **CONJECTURE**.

| | JS2 (IronwoodJoinSplit 2×2) | KS (key switch authorization) |
| --- | --- | --- |
| active words, occupied words `E`, blocks `F′` | 30,916; 34,048; 266 | 3,692; 6,784; 53 |
| opened positions, level 0 / level 1; trees | 32 / 25; `2^18`, `2^17` | 54 / 32; `2^13`, `2^13` |
| DEEP points by fold | 3 3 3 3 / 3 2 2 | 3 3 3 3 / 2 2 2 |
| sent field elements; pads | 1,009; 2,082 | 1,195; 1,624 |
| blocks with a pad for each cell `m₁` | 88 of 266 | 53 of 53 |

(`exact_cover_profiles_have_the_pinned_numbers` asserts these against the real `Policy`.)

## 0. Answers

**1. How often does exact coverage fail?** It was never observed, and at the key switch no
pattern of positions makes it fail: it fails only on an event of the field coins of probability
at most `η` (Lean, §6).

* MEASURED on the real prover (§2, §5.1): honest Fiat-Shamir openings (200 + 200), uniform
  patterns (300 + 300), patterns of the law of `keyswitch-completeness.md` §5 (260 + 260) and
  structured patterns of 41 further kinds at each profile (1,221 + 1,300): 4,041 runs, the leak dimension is 0 in
  every one. For honest and uniform openings that is 0 of 500 at each profile, a one-sided 95%
  bound of `6.0·10^-3`. On the law patterns (level-1 positions 2 and 3 opened and a
  level-0 position in `[16, 32)`) exact coverage **holds**. What the conservative predicate sees
  there is a redundancy among sent values: the folded row of the level-0 position is a
  combination of the two opened level-1 rows. The sent values have 4 linear relations instead of
  3, and the fourth vanishes on the data as on the pads.
* KS (PAPER, §3.4; since proved in Lean, §6): every cell of the folded message has a pad of
  its own. The pads cancel the
  whole change of the folded message, the second level sees nothing, and the reserve absorbs the
  first level. Exact coverage holds for **every** position pattern, for field challenges outside
  a proper algebraic set (its probability is not computed here; the Lean bounds the failure of
  its sufficient test by `η = 57 / 2^128 + 30 · 6784 / 2^128`). The `2601 / 10^4` of the Lean
  bounds the failure of the conservative check, not a leak.
* JS2 (§4, §5.2): under the criterion of §3.3, which agreed with the black box in every run of
  §5.1: 0 failing patterns among 3,300,000 uniform patterns (one-sided 95% bound `9.1·10^-7`),
  and 0 among 560,000 patterns of 56 structured kinds. I conjecture that no pattern fails (§4.3).

**2. Is there a failing pattern with non-exceptional challenges?** None was found; for KS there
is none (PAPER). For JS2 a failing pattern needs a linear dependency among the level-1 row
vectors `a(x)` and the folded level-0 row vectors `c(y)` that holds on the first 88 final words
and not on all 266 (§3.5). Such a dependency does not come from the block structure behind the
law (those dependencies are between whole vectors, §3.6), nor from a coincidence of coset
constants (COMPUTED, §4.2), and by dimension it would need 32 simultaneous coincidences in
`GF(2^128)`: the first 88 final words leave room for 88 vectors and an opening has at most 57. In
the saturation runs (§5.3) the rank on the first 88 final words was `min(88, full rank)` in every
pattern of every family, with up to 225 opened positions. Because a failure would be a concrete
leak (§3.7), the harness shows one on the real prover for a layout modified to fail (§2.3): the
leaked combination is constant over pad draws and separates two witnesses with the same claim.

**3. The criterion (§3.3).** With `Q = F^8 / F·s` (`s` the weights of the last fold):

> the family `{ e ⊗ a(x) : e ∈ Q, x opened at level 1 } ∪ { [τ(y)] ⊗ c(y) : y opened at level 0 }`
> in `Q ⊗ F^{F′}` (`[τ]` the class of `τ` in `Q`) has the same rank on the first `m₁` block
> coordinates as on all `F′`.

The rank difference is the dimension of the leak. PAPER for all position sets: the reduction to
this statement (given challenges in general position; the room that general position needs is
there for every pattern at JS2, §3.3); KS, where `m₁ = F′` makes it empty; that
the dependencies of the law never break it; that a failure implies a dependency of
`{a(x)} ∪ {c(o)}` on the first 88 coordinates that does not extend. CONJECTURE: at JS2 no
position set has such a dependency. `cantor.md` §2 shows that a statement of this kind depends on
the modulus of the field, so it has no structural proof; for a basis equal to its own twist it is
a Vandermonde argument and holds for all positions.

## 1. The exact condition

For fixed draws of the verifier every sent field element is a linear function of the committed
message. `A` is that map, `P` places the pads, `E` the data, `ℓ` is the public claim.
`Covers ℓ E P A`: for every data change `d` with `ℓ d = 0` there is a pad change `b` with
`A (P b) = A (E d)`. Equivalently, every combination of sent values that vanishes on all pads
vanishes on all data changes that keep the claim. If it holds the opening is perfectly
simulatable on those draws; if not, the combinations that fail it are linear functions of the
witness that the proof discloses.

Message words `m[16 i + l]`: cell `i`, lane `l < 16`; `E / 16` cells; blocks of 8 cells (128
words).

* Level 0 commits the 16 lanes. An opened row at position `y` is the 16 values
  `Σ_i X_i(y) m[16 i + l]` (`X_i` the novel basis, `y` the point of the position).
* The four folds of level 0 give `f[i] = Σ_l t_l m[16 i + l]`, with `t` the equality table of the
  challenges `x_0..x_3`; `Σ_l t_l = 1`, `t_15 = x_0 x_1 x_2 x_3`.
* Level 1 commits the 8 lanes `f[8 j + l′]`. An opened row at `x` is the 8 values
  `Σ_j X_j(x) f[8 j + l′]`; 7 are sent, the eighth follows from the final words.
* The three folds of level 1 give the final words `g[j] = Σ_l′ s_l′ f[8 j + l′]`, all sent.
* Also sent: 2 binding values; at each fold `2 d` DEEP values (`d` points) and 2 sumcheck
  coefficients; 2 values at the pins of level 1. That is 34 values at level 0 and 22 (JS2) or 20
  (KS) at level 1.

The pads (`fixed_mask.rs`): words `[0, 1280)` are 80 cells of fresh pads (the reserve). Cells 80
to 191 are home groups: slot 15 a fresh pad, slots below 15 the homes of the copied pads. Copied
pad `k` is added to the 16 words of cell `192 + k` up to block `m₁ = min(F′, 88)` (a lane pad) and
to the 128 words of one block from there on (a block pad). The weight of a home is the sum of the
weights of the copies, so the claim does not read the pads. JS2: 512 lane pads, 178 block pads.
KS: 232 lane pads and no block pad.

## 2. The harness

`crates/hinoki/src/pcs/beep/exact_cover.rs` in the worktree, test-only. Nothing is re-derived
without a check against the real code:

1. **Hooks in the real prover** (`#[cfg(test)]`, `beep/mod.rs`): the binding points, every field
   draw, the opened positions and the fold challenges can come from a tape; grinding is skipped
   on a tape; every sent field element is recorded. `run_real` calls the real
   `prepare_message`, `commit`, `bind`, `prove`. Honest runs use the real Fiat-Shamir transcript,
   record the tape passively, and are checked by the real `verify`.
2. **Placement from the real mask**: `Placement::extract` masks zero data, and finds for each
   masked word the home that holds the same random value. `explains` then checks, on every run,
   that the real message is "data plus pads at these places".
3. **The map `A`**: `views` rebuilds each of the 1,009 or 1,195 sent values as an explicit
   functional of the message words. On every run each functional is compared with what the real
   prover sent for a real masked message on the same tape (`mismatches`, 0 in all runs).
4. **The test**: Gaussian elimination of the sent values on all pad columns gives the
   combinations that vanish on every pad (`kernel`); `leak` is their rank on 16 random data
   changes with claim zero. A data change that moves the claim is adjoined as a control and must
   raise the rank by one (asserted: the verifier's last check is such a combination).

### 2.1 What an honest run looks like

Rank of the sent values on the pads: 1,006 of 1,009 (JS2) and 1,192 of 1,195 (KS). The 3
relations are the verifier's final check and the two relations between the DEEP values of the
last fold and the final words; they vanish on the data. On a law pattern there is one more for
each folded row that lies in the span of opened level-1 rows.

### 2.2 Validation: the harness reports failures when pads are removed (MEASURED)

| profile | change of the pads | runs | leak dimension |
| --- | --- | ---: | --- |
| KS | slot-15 pads of the home groups zeroed | 5 | ≥ 16 in all |
| JS2 | the same | 5 | 1 in all |
| KS | copied pads of blocks 50 to 52 zeroed | 5 | 3 in all (the final words of the three blocks) |
| JS2 | copied pads of the blocks from 80, or from 200, zeroed | 5 + 5 | ≥ 16 in all |
| KS | reserve cut to 50 cells | 5 | ≥ 16 in all |
| KS | reserve cut to 53 … 60 cells | 30 | 0 |
| JS2 | reserve cut to 28 … 36 cells | 30 | 0 |
| KS | lane pads of blocks `m..52` tied to one pad a block, `m = 33, 36, 40, 42` | 80 | ≥ 16, ≥ 16, ≥ 16, 5 |
| KS | the same, `m = 43, 44, 45, 48` | 80 (+ 120 structured) | 0 |
| JS2 | lane pads of blocks `m..87` tied, `m = 26, 28, 30, 31, 32` | 91 | ≥ 16, ≥ 16, ≥ 16, 13, 6 |
| JS2 | the same, `m = 33, 34, 36, 40, 48` | 47 | 0 |

(16 is the number of probes.) The last four lines give the room that the values of level 1 other
than rows need: with uniform positions the leak is `max(0, 7 q₁ + q₀ + r − 7 m)` with `r = 23`
at JS2 and 21 at KS, the number of such values (22 or 20, the three values of the folded message
at the DEEP points of the fourth fold, and the reduced claim) less the 3 relations. The reserve
can be cut far below the Lean's `q₀ + 14 ≤ 80` before anything leaks, because the other pads
help at level 0: that condition is sufficient, not necessary.

That formula is for uniform positions. With complete pairs, quads or octets of level-0 positions
the tied layouts leak earlier, because the room is counted in three layers (§3.3, (G1)). I found
this late, from 17 runs of `tie:34:88` with four complete octets where the exact test reported a
leak of 1 and the count above none. JS2, uniform level-1 positions, 3 patterns for each cell
(`exact_cover_ablation`), with the shortfall of the layers after two folds, after one, and in
all (counted by hand from §3.3):

| level-0 positions | `m` | leak, exact test | shortfall by layer |
| --- | ---: | ---: | --- |
| 4 complete octets | 31, 32, 33, 34, 35 | 9, 4, 2, 1, 0 | (4, 7, 9), (3, 4, 2), (2, 1, 0), (1, 0, 0), (0, 0, 0) |
| 3 complete octets, 8 uniform | 33, 34 | 1, 0 | (1, 0, 0), (0, 0, 0) |
| 1 or 2 complete octets, others uniform | 33, 34 | 0 | (0, 0, 0) |
| 8 complete quads | 33, 34 | 6, 5 | (6, 5, 0), (5, 2, 0) |
| 16 complete pairs | 33, 34 | 5, 2 | (0, 5, 0), (0, 2, 0) |
| uniform | 33, 34 | 0 | (0, 0, 0) |

The leak is the largest shortfall in every cell. `exact_cover_room` computes the three rooms by
linear algebra from the positions and compares with all 1,060 records of tied layouts
(`results/bb-2.jsonl`): in the 980 records where the criterion of §3.3 and the shortfall are not
both positive, the leak of the exact test is the larger of the two in every record (0
disagreements; 708 of them have leak 0, 272 a positive leak, 117 of those from a shortfall of
room alone); in the other 80 both are positive
and the exact test reports 16 or more. The ablation also shows which sent values a leak of this
kind needs: it disappears when the sumcheck values of the last fold, or the DEEP values of either
of the last two folds, or the rows of either level are left out.

### 2.3 Validation: a leak on the real prover, and the criterion against it (MEASURED)

`tie:25:64` at JS2 turns the lane pads of blocks 25 to 63 into one pad a block, so the free
blocks are `[0, 25) ∪ [64, 88)`. With 25 level-1 positions below 64 the rows fill the free low
blocks, and each level-0 position below 512 adds a dependency that does not reach blocks 25 to
63. The criterion of §3.3 predicts the leak dimension, and the exact test agrees in every run:

| level-1 positions below 64 | level-0 positions below 512 | runs | leak, exact test | criterion |
| ---: | ---: | ---: | --- | --- |
| 25 | 0 | 20 | 0 | 0 |
| 25 | 1, 2, 3, 8 | 80 | 1, 2, 3, 8 | the same in every run |
| 25 | 5 | 20 | 5 (19 runs), 4 (1 run) | the same in every run |
| 24 | 1, 2, 3 | 60 | 0 | 0 |
| 24 | 8 | 20 | 1 (15 runs), 0 (5 runs) | the same in every run |
| 23 or 20 | 2 … 16 | 140 | 0 | 0 |
| 25 and 32, all below 64 and 512 | | 20 | ≥ 16 | ≥ 16 |
| 25 below 32 | 8 below 256 | 20 | 3 to 8 | the same in every run |
| uniform | uniform | 20 | 0 | 0 |

`exact_cover_leak_on_the_real_prover` then takes such a layout (25 and 2), extracts the
combinations of sent values that vanish on the pads, and evaluates them on real openings: for
two witnesses with the same claim and three independent pad draws each, the value is the same
for the three draws, differs between the two witnesses, and equals the predicted functional of
the data (it reads 312 cells of blocks 25 to 63). At the production pads the same test finds no
combination beyond the 3 (uniform) or 4 (law) relations, at both profiles.

## 3. The reduction (PAPER)

### 3.1 What the pads do to the folded message

Suppose `t_15 ≠ 0`. (Rust rejects a zero fold challenge at level 0, `beep/mod.rs:1478`, for this
reason.) Then the changes of `f` that pads can make are exactly

`P_f = { δ : δ_j ∈ F^8 for j < m₁,  δ_j ∈ F·(1, …, 1) for j ≥ m₁ }`  (`δ_j` the 8 cells of block `j`),

and the pad changes that leave `f` fixed are `N = t^⊥ ⊗ (reserve)`: in each of the 80 reserve
cells, the 15 dimensions of lane vectors orthogonal to `t`.

*Proof.* A reserve cell contributes `Σ_l t_l m[16 i + l]`: any value, with kernel `t^⊥`. A lane
pad `p` is added to 16 words of one cell, so it adds `p Σ_l t_l = p` to that cell, and `t_slot p`
to the home cell that holds it. A home cell is `t_15 r + Σ_slot t_slot p_slot` with its own fresh
pad `r`, so any change of it can be reached, whatever the copied pads are, when `t_15 ≠ 0`. A
block pad adds the same `p` to the 8 cells of its block. Dimensions: 2,082 = 882 + 1,200 at JS2
and 1,624 = 424 + 1,200 at KS. ∎

### 3.2 Level 0 is absorbed by the reserve

Let `μ` be a message change with `fold(μ) = 0` and extended claim zero. Its level-0 values are
constrained by `q₀ + 4` identities (the `t`-combination of each opened row is the folded row,
which is 0; the fourth fold's DEEP values combine to the folded message at the three DEEP points;
the sumcheck values give the reduced claim). So they lie in a space of dimension `15 q₀ + 30`.

**(G0)** The level-0 values (34 and the `16 q₀` of the rows) have rank `15 q₀ + 30` on `N`.

Under (G0) every such `μ` has an `n ∈ N` with the same level-0 values. (G0) is a condition on
the field draws and on the level-0 positions only through their points. For the rows alone it
is a Vandermonde statement (`q₀ ≤ 80` distinct points on 80 coefficients). For the other 34
values it is the non-vanishing of a determinant in the draws; `exact_cover_lane_genericity`
checks on random tapes that the 34 values on the reserve, modulo `t ⊗ F^80`, have exactly those
4 relations (rank 110 of 114 at both profiles). The claim's weights do not enter: they vanish on
the reserve. Room: `15 (80 − q₀) ≥ 30`.

### 3.3 The criterion on the folded message

The values that depend on the message only through `f`: the level-1 rows, the final words, the
folded level-0 rows, and `r` further values (§2.2). As functionals on `f ∈ F^{F′} ⊗ F^8`:

* row `x`, lane `l′`: `a(x) ⊗ e_l′`, with `a(x) = (X_j(x))_{j < F′}`;
* folded row `y`: `c(y) ⊗ τ(y)`, with `τ(y) = (X_l(y))_{l < 8}` and `c(y) = (X_{8 j}(y))_{j < F′}`,
  because `X_{8 j + l}(y) = X_l(y) X_{8 j}(y)`; `c(y)` depends only on the octet `y >> 3`;
* final word `j`: `e_j ⊗ s`.

A combination `w` of these has a block column `w_j ∈ F^8` for each block. It vanishes on `P_f`
iff `w_j = 0` for `j < m₁` and `w_j · (1, …, 1) = 0` for `j ≥ m₁`. The blocks from `m₁` on hold
data only, so `w` vanishes on the data iff also `w_j = 0` for `j ≥ m₁`. The final words of the
blocks from `m₁` on are spent on the second condition (`s · (1, …, 1) = 1`). What is left:

**Criterion (C).** For all `ν_x ∈ F^8` (one for each opened `x`) and `c_y ∈ F` (one for each
opened `y`): if

`B_j = Σ_x a(x)_j ν_x + Σ_y c_y c(y)_j τ(y)`

is a multiple of `s` for every `j < m₁`, then it is a multiple of `s` for every `j < F′`.

Equivalently: with `Q = F^8 / F·s` and `[τ]` the class of `τ` in `Q`, the family
`{ e ⊗ a(x) : e ∈ Q } ∪ { [τ(y)] ⊗ c(y) }` in `Q ⊗ F^{F′}` has the same rank on the first `m₁`
coordinates of `F^{F′}` as on all of them. It is a statement about the positions and `s`; the
rank difference is the same for all `s` outside a proper algebraic set.
`Positions::kernel` computes the difference of the two ranks.

**(G1)** The `r` further values are independent of the rows, folded rows and final words on
`P_f`.

This needs room and field draws in general position. The room is counted in three layers,
because the further values are not general elements of `Q ⊗ F^{m₁}`: a value computed after `k`
folds of level 1 reads `f` through lane vectors in `F^(8 >> k) ⊗ eq(x_4, …)`, and modulo `s`
these are nested spaces `Q₂ ⊂ Q₁ ⊂ Q₀ = Q` of dimensions 1, 3 and 7. The numbers of values in
the layers, less the 3 relations:

* `n₂ = 6`: the DEEP values of the last fold (two for each of 2 points, one relation each with
  the final words), the folded DEEP values of the fold before (2 points), and the two sumcheck
  values of the last fold;
* `n₁ = n₂ + 2 + 2 + d₄` = 13 (JS2), 12 (KS): the other DEEP value of the middle fold's 2 points,
  its two sumcheck values, the folded DEEP values of the first fold (`d₄` = 3 or 2 points);
* `n₀ = n₁ + d₄ + 2 + 2 + 3 = r` = 23 (JS2), 21 (KS): the rest.

Room: for `k = 0, 1, 2`,
`n_k ≤ dim(Q_k) · m₁ − dim( span(family on the first m₁ coordinates) ∩ Q_k ⊗ F^{m₁} )`.
With uniform positions only `k = 0` binds (the formula of §2.2). A complete quad or octet of
level-0 positions puts one dimension into `Q₂` (the twice-folded codeword at its point), a
complete pair one into `Q₁` (a quad two, an octet three), and an opened level-1 row takes
`dim(Q_k)` dimensions of each layer; §2.2 has the measurements.

**Lemma (PAPER): at JS2 the room is there for every pattern.** Every vector of the family lies in
`Q ⊗ (R + C)`, with `R + C` the span of the `a(x)` and `c(o)` on the first 88 coordinates, of
dimension at most `25 + 32 = 57`. So the intersection above lies in `Q_k ⊗ (R + C)`, and the room
is at least `31 · dim(Q_k)` = 31, 93, 217, against 6, 13, 23. ∎ MEASURED (`exact_cover_room` on
413 recorded JS2 patterns of every family of §5.1): the room was never below 57, 174, 409.

With the room, (G1) is a statement of general position of the field draws: the further values
are built from evaluation vectors at the DEEP points and pins and from the running weights. I do
not have a proof of it for all patterns at once; every run of §5.1 is an instance (a pattern
where it failed would show as a disagreement between the criterion and the exact test).

**Theorem (PAPER).** Under `t_15 ≠ 0`, (G0) and (G1): `Covers` holds iff (C) holds, and if (C)
fails the leak dimension is the rank difference (one less if the claim happens to be one of the
leaked functionals).

*Proof.* Given `d` with `ℓ d = 0`: by (C) and (G1) every combination of the values of this
section that vanishes on `P_f` vanishes on `fold(E d)`, so some `δ ∈ P_f` gives the same values;
take pads `b_0` with `fold(P b_0) = δ`. Then `μ = E d − P b_0` has all these values zero, in
particular the `q₀ + 4` identities of §3.2 hold for it, and (G0) gives `n ∈ N` with the level-0
values of `μ`; `n` does not move `f`. Conversely a combination that breaks (C) is a combination
of sent values that vanishes on every pad and not on the data of blocks `≥ m₁`. ∎

MEASURED (§2.2, §2.3, §5.1): the rank difference equals the leak dimension of the exact test in
every run where there is room in the three layers (4,041 runs at the production pads, 980 at
modified pads), including the runs where both are positive.

### 3.4 Key switch: (C) is empty

`m₁ = F′ = 53`. There is no block from `m₁` on, so (C) holds for every pattern, and (G1) is not
needed: `P_f` is everything, so `δ = fold(E d)`.

**Proposition (PAPER).** At the key switch, for every set of opened positions and every claim,
`Covers` holds whenever `x_0 x_1 x_2 x_3 ≠ 0` and (G0) holds.

The proof is three lines: choose the lane pads equal to the change of the folded data cells, the
slot-15 pads to cancel the copies in the home cells; the folded message is then unchanged, so
no value of level 1 and no final word moves; (G0) cancels level 0 inside the reserve. No
statement about two curves is used, and nothing about level-1 positions. The same proof applies
to any key with `F′ ≤ 88`.

### 3.5 JS2: a statement about two curves

Take one `c(o)` for each opened octet `o`. Apply a linear form `φ` on `F^8` with `φ(s) = 0` to
`B_j`: `Σ_x φ(ν_x) a(x)_j + Σ_o (Σ_{y ∈ o} c_y φ(τ(y))) c(o)_j`. So:

* **(S) sufficient.** If the rank of `{a(x)} ∪ {c(o)}` on the first 88 coordinates equals its
  rank on all 266 (every dependency on the first 88 final words extends), then (C) holds.
* **necessary for a failure.** A failing pattern has a dependency of `{a(x)} ∪ {c(o)}` on the
  first 88 coordinates that does not extend.
* (S) is not necessary: the lane vectors matter. A dependency that does not extend and involves
  folded rows of two octets leaks only if one lane vector serves both octets modulo `s`; with one
  opened position in each octet that fails for general `s`. In the layout `tie:40:88` uniform
  patterns have such dependencies (rank 40 on the prefix, 57 in all) and leak nothing (9 runs).

`a` is the curve `x ↦ (X_j(x))_j` of the basis `β_b = X^b`, and `c` is the same curve for the
twisted basis `β′_b = Ŝ_3(β_{b+3})`. They are different curves (`cantor.md` §2).

### 3.6 The law is harmless

The dependencies of the law live in the block spaces `D_k`, `k ≤ 5` at these numbers of positions
(a block `k ≥ 6` needs more than `4 (64 − q₁)` opened level-0 positions in it): the rows of
`[2^k, 2^(k+1))` and the folded rows of `[2^(k+3), 2^(k+4))` are vectors `(u, u, 0, …)` supported
on the first `2^(k+1) ≤ 64` final words. A dependency among vectors that vanish beyond the first
64 final words is a dependency of the whole vectors. So it extends: it is a relation among sent
values (the folded row is computable from opened rows), not a leak. More generally any dependency
among the vectors of positions `x < 64` and `y < 512` extends.

MEASURED: 260 + 260 law patterns on the real prover, leak 0, and one more relation among the
sent values for each (4 in place of 3; 6 with three positions in `[16, 32)`).

### 3.7 What a failure would disclose

If (C) failed for `(ν, c)`: the verifier computes, from the opened rows, the folded level-0 rows
and the final words, the number `Σ_{j ≥ 88} (B_j − (B_j · 1) s) · f_j`, where `f_j` are the 8
folded cells of block `j`. It is a linear function of the data words from 11,264 on with
coefficients known to the verifier, independent of the pads, and not determined by the claim.
One such number for each dimension of the rank difference.

## 4. Is there a failing pattern at JS2?

### 4.1 Count

25 rows and at most 32 octets: 57 vectors, in a space of 88 coordinates. A dependency that is
not forced needs the `57 × 88` matrix to lose rank, 32 conditions in the field. There are at most
`2^905` patterns. So unless structure forces a dependency that does not extend, none should
exist at all, for this modulus or another. This is a count, not a proof.

### 4.2 Structure that could force one (PAPER, COMPUTED)

For every `k`, `a(x) = u(x) ⊗ G(x >> k)`, with `u(x) = (X_j(x))_{j < 2^k}` and `G` the products of
the constants `Ŝ_b(x)`, `b ≥ k`, which depend only on the coset `x >> k`. The same holds for
`c(o)` with the constants `Ŝ_{b+3}(y)`. The rows of one coset span a space of dimension at most
`2^k`. The structured ways to get a dependency on the first 88 coordinates:

* **More vectors than the block has dimensions** (the law): only in cosets below 64, where the
  vectors are whole (§3.6).
* **A row coset and an octet coset with the same constants on the first 88 coordinates but not
  beyond.** They would share a space of dimension `2^k` on the prefix, and 25 + 32 vectors can
  exceed `2^k` for `k ≤ 5`. COMPUTED (`exact_cover_coset_constants`): the equations
  `Ŝ_b(x) = Ŝ_{b+3}(y)`, `b = k..6`, are linear over `GF(2)` in the bits of `x` and `y`; for every
  `k ≤ 6` their only solutions over the trees of JS2 are `x >> k = o >> k ∈ {0, 1}`. Those are
  the blocks of the law, where the two cosets have the same constants on all 266 coordinates, so
  that a dependency is one of whole vectors.
* **Rows alone, or folded rows alone**: independent on the first 88 coordinates (at most 88
  distinct points of one curve).
* **Vectors below 128.** Rows in `[64, 128)` are `(v, v)` on the first 128 coordinates and 0
  beyond, rows below 64 are `(v, 0)`. A dependency on 88 coordinates that does not extend is a
  nonzero `w` in the span of the first kind and in the span of the second that vanishes on its
  first 24 coordinates; by dimension that needs more than 88 vectors (a count, with the two
  curves inside `F^64`; the saturation family `dense:7` of §5.3 has all positions below 128).

### 4.3 Conjecture

> **Conjecture (two curves, prefix 88).** For `β_b = X^b` in `GF(2^128)` with the modulus of the
> code, every set of at most 25 points `x < 2^17` and at most 32 octets `o < 2^15`: the rank of
> `{a(x)} ∪ {c(o)}` on the first 88 coordinates equals its rank on all 266.

It gives (C) for every pattern at JS2, hence `Covers` for all positions and general draws. A
stronger form, which is what the runs test: **the rank on the first 88 coordinates is
`min(88, full rank)` for every number of points.** It is of the kind of `CoinFreeIndepPruned`
(`cantor.md` §2): such statements fail for some other irreducible modulus, so a proof must use
the modulus. It asks less than that statement: dependencies between whole vectors are allowed,
and there is room, 57 vectors in 88 coordinates.

For a basis equal to its own twist (`cantor.md` §3) `c(o)` is a point of the curve of `a`, the
family is at most 57 points of one curve, equal points give equal vectors, and the conjecture is
a Vandermonde statement: PAPER for all positions.

## 5. Counts (MEASURED)

All counts are computed from the records in `results/` by `tables.py` (§9); `results/tables.md`
has every table with one line for each cell. Seed 1 throughout. Which job lists ran:

| job list | what | state |
| --- | --- | --- |
| `jobs-bb-1.txt` | black box: honest, uniform, law | complete, 1,520 runs |
| `jobs-bb-2.txt` | black box at modified pads (§2.2, §2.3) | complete, 1,150 runs |
| `jobs-bb-3.txt` (order of `jobs-bb-3b.txt`) | black box, 74 structured kinds | **cut short**: 2,361 of 3,882 runs; the first 20 patterns of every kind are complete |
| `jobs-bb-4.txt` | black box, coset families | complete, 160 runs |
| `jobs-pos-1.txt` | positions only, uniform | **cut short**: chunks 0 to 9 of 100,000 (it was replaced by the next list) |
| `jobs-pos-2.txt` (order of `jobs-pos-2b.txt`) | positions only, 44 structured kinds and uniform chunks 10 to 99 | structured kinds complete; uniform **cut short** at chunk 32 (23 of 90 chunks) |
| `jobs-pos-3.txt` | positions only, 12 coset kinds | complete |
| `jobs-sat-1.txt`, `jobs-sat-2.txt` | saturation, 150 + 48 cells of 1,000 patterns | complete |
| `jobs-zero-1.txt` | black box with one draw set to zero | complete, 126 runs |

### 5.1 Black box, production pads

Each run: a tape (positions of the family, random field draws, or the honest transcript), the
real prover on it, every sent value compared with its functional, and the exact test.
"Relations" is the number of combinations of sent values that vanish on all pads; 3 is the
least, more means sent values that follow from others. "In the law": the pattern satisfies the
failing law of the conservative predicate (blocks 1 to 6). The dependency column is the
sufficient condition (S) on the first 88 final words (at KS the 53 final words all have lane
pads and there are 86 vectors, so they are always dependent and it does not matter).

| profile | family | runs | exact failures | relations among the sent values (runs) | in the law | curves dependent on the prefix | criterion ≠ exact test | views ≠ real prover |
| --- | --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| KS | `honest` | 200 | 0 | 3 | 0 | all | 0 | 0 |
| KS | `uniform` | 300 | 0 | 3 | 0 | all | 0 | 0 |
| KS | `aligned` | 40 | 0 | 3 (38), 5 (1), 6 (1) | 0 | all | 0 | 0 |
| KS | `alignedlow:64:6` | 40 | 0 | 3 (11), 4 (7), 5 (8), 6 (5), 7 (4), 8 (1), 9 (3), 11 (1) | 21 | all | 0 | 0 |
| KS | `alignedlow:64:8` | 40 | 0 | 3 (31), 4 (3), 5 (4), 6 (2) | 1 | all | 0 | 0 |
| KS | `bits` | 20 | 0 | 3 (11), 4 (4), 5 (1), 6 (1), 7 (1), 8 (2) | 0 | all | 0 | 0 |
| KS | `blocks:4:16:8:54` | 20 | 0 | 3 | 0 | all | 0 | 0 |
| KS | `blocks:5:32:7:54` | 20 | 0 | 3 (19), 4 (1) | 0 | all | 0 | 0 |
| KS | `blocks:5:32:8:54` | 20 | 0 | 57 | 20 | all | 0 | 0 |
| KS | `blocks:6:32:9:54` | 20 | 0 | 3 | 0 | all | 0 | 0 |
| KS | `clusters` | 20 | 0 | 5 (1), 6 (10), 7 (9) | 0 | all | 0 | 0 |
| KS | `clusters:2` | 20 | 0 | 7 (4), 8 (11), 9 (5) | 0 | all | 0 | 0 |
| KS | `cosets:4:2:2:1` | 20 | 0 | 3 (16), 29 (1), 31 (1), 35 (2) | 4 | all | 0 | 0 |
| KS | `cosets:5:1:1:1` | 20 | 0 | 3 (17), 57 (3) | 3 | all | 0 | 0 |
| KS | `cosets:5:2:2` | 20 | 0 | 3 | 0 | all | 0 | 0 |
| KS | `cosets:6:1:1:1` | 20 | 0 | 3 (19), 5 (1) | 0 | all | 0 | 0 |
| KS | `crowded:6:3:2` | 20 | 0 | 5 | 0 | all | 0 | 0 |
| KS | `dense:3` | 40 | 0 | 57 | 40 | all | 0 | 0 |
| KS | `dense:4` | 40 | 0 | 57 | 40 | all | 0 | 0 |
| KS | `dense:5` | 40 | 0 | 57 | 40 | all | 0 | 0 |
| KS | `dense:6` | 40 | 0 | 3 (12), 4 (6), 5 (9), 6 (1), 7 (7), 8 (2), 9 (2), 13 (1) | 19 | all | 0 | 0 |
| KS | `dense:7` | 40 | 0 | 3 (33), 4 (4), 5 (3) | 1 | all | 0 | 0 |
| KS | `dense:8` | 40 | 0 | 3 (38), 4 (2) | 0 | all | 0 | 0 |
| KS | `dense:9` | 40 | 0 | 3 | 0 | all | 0 | 0 |
| KS | `law` | 200 | 0 | 4 | 200 | all | 0 | 0 |
| KS | `law:3` | 60 | 0 | 6 | 60 | all | 0 | 0 |
| KS | `lawk:2:0` | 40 | 0 | 4 | 40 | all | 0 | 0 |
| KS | `lawk:2:1` | 40 | 0 | 3 | 40 | all | 0 | 0 |
| KS | `lawk:3:0` | 40 | 0 | 4 | 40 | all | 0 | 0 |
| KS | `lawk:3:2` | 40 | 0 | 3 | 40 | all | 0 | 0 |
| KS | `lawk:4:0` | 40 | 0 | 4 | 40 | all | 0 | 0 |
| KS | `lawk:4:4` | 40 | 0 | 3 | 40 | all | 0 | 0 |
| KS | `lawk:5:0` | 40 | 0 | 4 | 40 | all | 0 | 0 |
| KS | `lawk:5:13` | 40 | 0 | 3 | 40 | all | 0 | 0 |
| KS | `lawk:5:8` | 40 | 0 | 3 | 40 | all | 0 | 0 |
| KS | `low:32:5:54:8:9` | 20 | 0 | 57 | 20 | all | 0 | 0 |
| KS | `low:32:6:54:9:10` | 20 | 0 | 3 (7), 4 (5), 5 (4), 6 (3), 7 (1) | 7 | all | 0 | 0 |
| KS | `lowest` | 1 | 0 | 57 | 1 | all | 0 | 0 |
| KS | `octets` | 40 | 0 | 9 | 0 | all | 0 | 0 |
| KS | `octets:8:6:6` | 40 | 0 | 9 (35), 16 (5) | 2 | all | 0 | 0 |
| KS | `octets:8:9:7` | 20 | 0 | 9 | 0 | all | 0 | 0 |
| KS | `runs:0` | 20 | 0 | 8 (5), 9 (15) | 0 | all | 0 | 0 |
| KS | `runs:1` | 20 | 0 | 9 (18), 15 (1), 36 (1) | 2 | all | 0 | 0 |
| KS | `subspace` | 20 | 0 | 3 (2), 4 (17), 5 (1) | 0 | all | 0 | 0 |
| KS | `subspace:5:6` | 20 | 0 | 3 (2), 4 (17), 5 (1) | 0 | all | 0 | 0 |
| JS2 | `honest` | 200 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `uniform` | 300 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `aligned` | 40 | 0 | 3 (39), 4 (1) | 0 | 1 | 0 | 0 |
| JS2 | `alignedlow:64:6` | 40 | 0 | 3 (15), 4 (6), 5 (10), 6 (3), 7 (5), 9 (1) | 6 | 29 | 0 | 0 |
| JS2 | `alignedlow:64:8` | 40 | 0 | 3 (31), 4 (4), 5 (5) | 0 | 9 | 0 | 0 |
| JS2 | `bits` | 20 | 0 | 3 (11), 4 (7), 5 (2) | 0 | 9 | 0 | 0 |
| JS2 | `blocks:5:25:9:32` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `blocks:6:25:8:32` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `blocks:6:25:9:32` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `blocks:7:25:10:32` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `blocks:8:25:11:32` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `clusters` | 20 | 0 | 3 (7), 4 (12), 5 (1) | 0 | 0 | 0 | 0 |
| JS2 | `clusters:2` | 20 | 0 | 5 (17), 6 (3) | 0 | 0 | 0 | 0 |
| JS2 | `cosets:4:2:2:1` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `cosets:5:1:1:1` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `cosets:5:2:2` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `cosets:6:1:1:1` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `crowded:6:3:2` | 20 | 0 | 4 (9), 5 (11) | 0 | 0 | 0 | 0 |
| JS2 | `dense:3` | 40 | 0 | 35 | 40 | 40 | 0 | 0 |
| JS2 | `dense:4` | 40 | 0 | 35 | 40 | 40 | 0 | 0 |
| JS2 | `dense:5` | 40 | 0 | 4 (3), 5 (2), 6 (6), 7 (4), 8 (9), 9 (3), 10 (6), 12 (4), 15 (1), 18 (2) | 40 | 40 | 0 | 0 |
| JS2 | `dense:6` | 40 | 0 | 3 (29), 4 (6), 5 (3), 6 (2) | 3 | 21 | 0 | 0 |
| JS2 | `dense:7` | 40 | 0 | 3 (35), 4 (4), 5 (1) | 1 | 5 | 0 | 0 |
| JS2 | `dense:8` | 40 | 0 | 3 (38), 4 (2) | 0 | 2 | 0 | 0 |
| JS2 | `dense:9` | 40 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `law` | 200 | 0 | 4 | 200 | 200 | 0 | 0 |
| JS2 | `law:3` | 60 | 0 | 6 | 60 | 60 | 0 | 0 |
| JS2 | `lawk:2:0` | 60 | 0 | 4 | 60 | 60 | 0 | 0 |
| JS2 | `lawk:2:1` | 60 | 0 | 3 | 60 | 60 | 0 | 0 |
| JS2 | `lawk:3:0` | 60 | 0 | 4 | 60 | 60 | 0 | 0 |
| JS2 | `lawk:3:2` | 60 | 0 | 3 | 60 | 60 | 0 | 0 |
| JS2 | `lawk:4:0` | 59 | 0 | 4 | 59 | 59 | 0 | 0 |
| JS2 | `lawk:4:3` | 40 | 0 | 3 | 40 | 40 | 0 | 0 |
| JS2 | `lawk:5:7` | 40 | 0 | 3 | 40 | 40 | 0 | 0 |
| JS2 | `low:25:6:8:9` | 20 | 0 | 3 (18), 4 (2) | 0 | 3 | 0 | 0 |
| JS2 | `low:25:7:32:10:11` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `low:25:8:32:11:12` | 20 | 0 | 3 | 0 | 0 | 0 | 0 |
| JS2 | `lowest` | 1 | 0 | 35 | 1 | 1 | 0 | 0 |
| JS2 | `octets` | 40 | 0 | 7 | 0 | 0 | 0 | 0 |
| JS2 | `octets:8:6:6` | 40 | 0 | 7 (38), 14 (2) | 1 | 2 | 0 | 0 |
| JS2 | `octets:8:9:7` | 40 | 0 | 7 | 0 | 0 | 0 | 0 |
| JS2 | `runs:0` | 20 | 0 | 6 (19), 7 (1) | 0 | 0 | 0 | 0 |
| JS2 | `runs:1` | 20 | 0 | 7 | 0 | 0 | 0 | 0 |
| JS2 | `subspace` | 20 | 0 | 3 (4), 4 (16) | 0 | 16 | 0 | 0 |
| JS2 | `subspace:5:6` | 20 | 0 | 3 (17), 4 (3) | 0 | 3 | 0 | 0 |

KS: 1981 runs in 45 families (1481 structured), 0 exact failures, 0 disagreements of the criterion, 0 views differing from the real prover, 0 with a dependency that does not extend.
JS2: 2060 runs in 45 families (1560 structured), 0 exact failures, 0 disagreements of the criterion, 0 views differing from the real prover, 0 with a dependency that does not extend.

One-sided 95% bound for the honest law of positions (honest and uniform, 0 failures in 500 at
each profile): `3.0 / 500 = 6.0·10^-3`. Patterns in the law: 841 runs at KS and 771 at JS2, exact
coverage holds in all.

### 5.2 Positions only, JS2, prefix 88, the profile's numbers of opened positions

Each pattern: the rank of the two curves on the first 88 final words and on all 266 (condition
(S)); when (S) fails, criterion (C). "Dependent": the vectors are dependent on the first 88 final
words. "Not extending": a dependency there that is not one of the whole vectors (what a failure
needs, §3.5).

| family | patterns | in the law | dependent on the first 88 | of them not extending | failing (C) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `uniform` | 3,300,000 | 0 | 1 | 0 | 0 |
| `lawk:3:1` | 10,000 | 10000 | 10000 | 0 | 0 |
| `law` | 10,000 | 10000 | 10000 | 0 | 0 |
| `lawk:2:0` | 10,000 | 10000 | 10000 | 0 | 0 |
| `dense:4` | 10,000 | 10000 | 10000 | 0 | 0 |
| `lawk:5:7` | 10,000 | 10000 | 10000 | 0 | 0 |
| `lawk:4:2` | 10,000 | 10000 | 10000 | 0 | 0 |
| `dense:5` | 10,000 | 9984 | 10000 | 0 | 0 |
| `dense:7` | 10,000 | 163 | 1294 | 0 | 0 |
| `dense:8` | 10,000 | 29 | 304 | 0 | 0 |
| `dense:6` | 10,000 | 1185 | 6256 | 0 | 0 |
| `dense:9` | 10,000 | 5 | 62 | 0 | 0 |
| `blocks:6:25:9:32` | 10,000 | 0 | 0 | 0 | 0 |
| `dense:10` | 10,000 | 1 | 22 | 0 | 0 |
| `blocks:6:25:8:32` | 10,000 | 0 | 0 | 0 | 0 |
| `blocks:5:25:9:32` | 10,000 | 0 | 0 | 0 | 0 |
| `blocks:7:25:10:32` | 10,000 | 0 | 0 | 0 | 0 |
| `blocks:7:25:9:32` | 10,000 | 0 | 0 | 0 | 0 |
| `blocks:6:25:10:32` | 10,000 | 0 | 0 | 0 | 0 |
| `low:25:7:32:10` | 10,000 | 178 | 1235 | 0 | 0 |
| `low:25:7:32:9` | 10,000 | 250 | 2685 | 0 | 0 |
| `low:25:6:32:9` | 10,000 | 1144 | 6246 | 0 | 0 |
| `low:25:6:32:10` | 10,000 | 715 | 3074 | 0 | 0 |
| `low:12:6:16:9` | 10,000 | 142 | 1138 | 0 | 0 |
| `low:20:6:24:9` | 10,000 | 563 | 3506 | 0 | 0 |
| `low:25:8:32:11` | 10,000 | 19 | 293 | 0 | 0 |
| `aligned` | 10,000 | 0 | 12 | 0 | 0 |
| `alignedlow:64:8` | 10,000 | 82 | 1443 | 0 | 0 |
| `alignedlow:64:7` | 10,000 | 402 | 3113 | 0 | 0 |
| `octets` | 10,000 | 0 | 0 | 0 | 0 |
| `alignedlow:64:6` | 10,000 | 1870 | 6889 | 0 | 0 |
| `octets:8:6:6` | 10,000 | 278 | 729 | 0 | 0 |
| `alignedlow:64:9` | 10,000 | 27 | 701 | 0 | 0 |
| `octets:8:7:7` | 10,000 | 25 | 168 | 0 | 0 |
| `octets:8:9:7` | 10,000 | 1 | 32 | 0 | 0 |
| `crowded:6:3:2` | 10,000 | 0 | 0 | 0 | 0 |
| `subspace:5:6` | 10,000 | 0 | 3929 | 0 | 0 |
| `subspace` | 10,000 | 0 | 7816 | 0 | 0 |
| `subspace:5:5` | 10,000 | 0 | 7750 | 0 | 0 |
| `runs:0` | 10,000 | 0 | 0 | 0 | 0 |
| `bits` | 10,000 | 53 | 3162 | 0 | 0 |
| `runs:1` | 10,000 | 8 | 8 | 0 | 0 |
| `clusters` | 10,000 | 0 | 0 | 0 | 0 |
| `clusters:2` | 10,000 | 0 | 0 | 0 | 0 |
| `bits:5:6` | 10,000 | 126 | 6026 | 0 | 0 |
| `cosets:6:1:1` | 10,000 | 0 | 0 | 0 | 0 |
| `cosets:6:1:1:1` | 10,000 | 3 | 11 | 0 | 0 |
| `cosets:7:1:1:1` | 10,000 | 1 | 5 | 0 | 0 |
| `cosets:5:1:1:1` | 10,000 | 13 | 14 | 0 | 0 |
| `cosets:5:2:2` | 10,000 | 0 | 0 | 0 | 0 |
| `cosets:5:2:2:1` | 10,000 | 3 | 12 | 0 | 0 |
| `cosets:6:2:2:1` | 10,000 | 1 | 4 | 0 | 0 |
| `cosets:4:2:2:1` | 10,000 | 10 | 15 | 0 | 0 |
| `cosets:4:3:4:1` | 10,000 | 1 | 13 | 0 | 0 |
| `cosets:3:4:8:1` | 10,000 | 6 | 17 | 0 | 0 |
| `cosets:5:1:4` | 10,000 | 0 | 0 | 0 | 0 |
| `cosets:6:1:2` | 10,000 | 0 | 0 | 0 | 0 |

Totals: 3,300,000 uniform patterns, 1 dependent on the prefix (it extends), 0 failing: one-sided
95% bound `3.0 / 3,300,000 = 9.1·10^-7` for the failure rate of (C) under the honest law of
positions. 560,000 patterns of 56 structured kinds: 137,984 dependent on the prefix, 77,288 in
the law, 0 with a dependency that does not extend, 0 failing. With `EC_FULL=1` (criterion (C)
computed on every pattern, not only when (S) fails; `results/full-1.jsonl`, 60 patterns each of
`uniform`, `dense:7`, `law`, `blocks:6:25:9:32`): 0 failing.

### 5.3 Saturation, JS2, prefix 88, more opened positions than the profile has

The strong form of the conjecture (§4.3): the rank on the first 88 final words is
`min(88, full rank)`. Cells of 1,000 patterns with `q₀ + q₁` from 80 to 225.

| families | opened positions | cells | patterns | dependent on the first 88 | of them not extending | rank below `min(88, full)` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `uniform` | at most 88 | 7 | 7,000 | 0 | 0 | 0 |
| `dense:6..10` | at most 88 | 11 | 11,000 | 908 | 0 | 0 |
| `blocks:*` (7 kinds) | at most 88 | 21 | 21,000 | 2,839 | 0 | 0 |
| `low:*` (5 kinds) | at most 88 | 15 | 15,000 | 10,687 | 0 | 0 |
| `aligned`, `alignedlow:64:7..9` | at most 88 | 12 | 12,000 | 2,383 | 0 | 0 |
| `octets`, `octets:8:7:7`, `crowded:6:3:2` | at most 88 | 7 | 7,000 | 76 | 0 | 0 |
| `subspace*`, `bits*` | at most 88 | 15 | 15,000 | 5,316 | 0 | 0 |
| `runs:0`, `runs:1`, `clusters*` | at most 88 | 12 | 12,000 | 3 | 0 | 0 |
| `cosets:*` (12 kinds) | at most 88 | 36 | 36,000 | 55 | 0 | 0 |
| `uniform` | 89 to 89 | 3 | 3,000 | 2,889 | 2,889 | 0 |
| `dense:6..10` | 89 to 225 | 19 | 19,000 | 11,561 | 9,034 | 0 |
| `blocks:*` (7 kinds) | 89 to 160 | 7 | 7,000 | 7,000 | 6,000 | 0 |
| `low:*` (5 kinds) | 89 to 110 | 5 | 5,000 | 5,000 | 4,000 | 0 |
| `aligned`, `alignedlow:64:7..9` | 89 to 132 | 4 | 4,000 | 908 | 902 | 0 |
| `octets`, `octets:8:7:7`, `crowded:6:3:2` | 89 to 89 | 3 | 3,000 | 26 | 0 | 0 |
| `subspace*`, `bits*` | 89 to 120 | 5 | 5,000 | 4,884 | 4,703 | 0 |
| `runs:0`, `runs:1`, `clusters*` | 89 to 120 | 4 | 4,000 | 1 | 0 | 0 |
| `cosets:*` (12 kinds) | 89 to 160 | 12 | 12,000 | 11,998 | 11,986 | 0 |
| **all, at most 88** | | 136 | 136,000 | 22,267 | 0 | 0 |
| **all, more than 88** | | 62 | 62,000 | 44,267 | 39,514 | 0 |

With at most 88 opened positions no dependency fails to extend (136,000 patterns, 22,267 of them
dependent). With more than 88 vectors a dependency that does not extend is forced by the count,
and the rank on the prefix was `min(88, full rank)` in all 62,000 patterns: there is never a
loss of rank on the prefix that the whole vectors do not have.

### 5.4 One draw set to zero

One uniform pattern for each profile; each draw of the tape in turn set to zero (all but the
batching coefficients of the opened rows after the first two), 126 runs.

| draw set to zero | runs (KS + JS2) | KS | JS2 |
| --- | ---: | --- | --- |
| a fold challenge of level 0 (`x_0 … x_3`) | 4 + 4 | 43 relations, leak ≥ 16 | 12 relations, leak 1 |
| a fold challenge of level 1 (`x_4 … x_6`) | 3 + 3 | no leak; the sent values no longer determine the claim | the same |
| a batching coefficient of the running weights | 9 + 9 | no leak; in 8 of 9 the sent values no longer determine the claim | the same |
| another batching coefficient | 24 + 25 | no leak | no leak |
| an evaluation point (binding, DEEP, pin) | 22 + 23 | no leak | no leak |

A zero fold challenge of level 0 leaks at both profiles (`t_15 = 0`, §3.1); Rust rejects it
(`beep/mod.rs:1478`), and those runs were made without the real prover. No other single zero
draw leaks. "No longer determine the claim" is a degenerate proof (a matter for soundness), not a
disclosure: the control of the exact test (a data change that moves the claim must be seen)
fails there, which is why those runs are listed in `results/zero-1.err`.

## 6. For the Lean

`ExactCoverageRare D β N₀ N₁ i₀ i₁ Struct η` (`Check/GoodProbAssembled.lean`) is the right shape
for both results.

* **KS: now proved in Lean.** `Release.keySwitch_exactCoverageRare` (`Check/KeySwitchFree.lean`)
  is `ExactCoverageRare` at KS with `Struct = ∅` and `η = 57 / 2^128 + 30 · 6784 / 2^128`. The
  proof is §3.4 in the form of `covers_prod_of_peeling` with two stages: the stage of level 0,
  then one stage with `Y = range P` (`LanePads.coversS_lanePads_of_forced`,
  `LanePadsCover.lean`). No `CoinFree` statement and no room condition of level 1 is used. It is
  stated for every placement with no block-pad block. Two differences from §3.4: the Lean
  condition of level 0 is the one the earlier proof already used (the dual form of (G0); no
  equivalence with the rank form above is proved), and the sufficient test also asks that the
  weight scalars of level 0 and the scalar at the switch are nonzero, charged inside `η`. The
  release bound at the exact check becomes `2 / 10^30 + 2 / 2^152` in place of
  `2601 / 10^4 + 2 / 2^152` (`keySwitchKey_release_exact_lanePads_finite_security`).
* **JS2**: it holds with `Struct = { patterns with a dependency of the two curves on the first 88
  final words that does not extend }` and `η` for (G0), (G1) and `t_15 ≠ 0`. The conjecture is
  `Struct = ∅`. What is proved about the probability of a failure is still the `100 / 10^6` of
  the pruned test (`CheckFailsRare.exact_of_pruned`); this note does not improve a proved bound
  at JS2.
* OrchardRecovery, SaplingRecovery and JoinSplit 5×5 are in the situation of JS2
  (`m₁ = 88 < F′`); they were not run.

## 7. Design remarks

* **A pad for every cell makes coverage independent of the opened positions.** If every occupied block had lane pads
  (`m₁ = F′`), §3.4 would apply to every key: no position pattern could leak, with a proof that
  uses no property of the basis. Cost: `8 (F′ − 24)` copied pads in place of
  `8 · 64 + (F′ − 88)`: 1,936 at JS2, where the 3,072 pad words have 1,680 homes. With 15 homes
  for each 16 words that is about `1,280 + 16 ⌈8 (F′ − 24) / 15⌉` pad words: 3,360 at JS2 and
  5,920 at `F′ = 566`, growing with the key, where the present layout has 3,072 at every key.
* **A basis equal to its own twist** gives the same at JS2 with the present pads (§4.3).
* **The reserve** has more room than the Lean's condition asks (§2.2).
* The slot-15 pad of the home groups and the rejection of a zero fold challenge at level 0 are
  both necessary: with those pads zeroed, or with one such challenge zero, both profiles leak
  (§2.2, §5.4). No other single draw set to zero leaks (§5.4), so the four guards of Rust are the
  ones exact coverage needs among single zeros.

## 8. Caveats

* The equivalence "`Covers` iff (C)" is a paper proof checked against the exact test on the
  patterns of §2.2, §2.3 and §5.1, not a Lean theorem. The large counts of §5.2 and §5.3 use the
  criterion (more precisely the sufficient condition (S) first, and (C) when (S) fails).
* The room condition (G1) was first written as one count, which is wrong for structured
  positions on tight layouts; the layered form of §3.3 was found from a disagreement and then
  checked against every record of modified pads. At the production pads it changes no result
  (the room is there for every pattern, by the lemma), but it shows the paper argument had a gap
  that only the black box caught, and a further gap of that kind cannot be excluded by 4,041
  runs.
* "General draws": the exceptional set of field challenges is algebraic and proper for every
  pattern that was run (one tape with the expected rank proves it for that pattern). Its
  probability is not computed here, and for all patterns at once (G0) and (G1) are argued, not
  proved. The claims' weights in the runs are those of `PackedWeights::for_test` (the production
  shape, random point).
* JS2: "no failing pattern" is a conjecture. Uniform sampling bounds the failure rate only by
  `3 / N`. The patterns are drawn as Rust draws them (two independent uniform sets of distinct
  positions, `Transcript::positions`).
* The exact test detects a leak through 16 random probes of the data: a leaked functional is
  missed with probability `2^-128`; leak dimensions above 16 are reported as 16.
* Only JS2 and KS were run. The other three keys have the layout of JS2.

## 9. Reproduce

A local branch `research/exact-cover` of `zakura-core/common` (five commits on `a71b2fe4`, not
published). Files:

* `crates/hinoki/src/pcs/beep/exact_cover.rs`: the harness (test-only module).
* `crates/hinoki/src/pcs/beep/mod.rs`: the hooks (`#[cfg(test)]`, 7 places), and `model.rs`
  (`stepped` made visible to the module).
* `crates/hinoki/docs/research/exact-cover/`: `run.sh`, the job lists `jobs-*.txt`,
  `summarize.py`, `tables.py`, `fill_note.py`, and the records `results/*.jsonl` (one JSON line
  for each run, with the opened positions), `results/tables.md`, `results/abl/` (§2.2),
  `results/room-*.out` (§2.2, §3.3).

Build (the default field code path, with the machine's carry-less multiply):

```sh
RUSTFLAGS="-C target-cpu=native" cargo test -p zakura-hinoki --lib --release --no-run
BIN=target/release/deps/hinoki-<hash>
```

Tests (all in `pcs::beep::exact_cover`; all but the first are `#[ignore]`):

```sh
$BIN exact_cover_profiles_have_the_pinned_numbers
# black box: one record for each pattern; asserts 0 mismatches with the real prover
EC_PROFILE=js2|ks EC_FAMILY=<family> EC_PADS=full|tie:a:b|zerocube:n|zerolast|zerocopies:n \
  EC_SEED=1 EC_FIRST=0 EC_COUNT=20 [EC_HONEST=1] EC_OUT=out.jsonl $BIN --ignored exact_cover_run
# positions only: EC_COUNT chunks of EC_CHUNK patterns; EC_Q0, EC_Q1 for a saturation run
EC_PROFILE=js2 EC_FAMILY=<family> EC_SEED=1 EC_FIRST=0 EC_COUNT=1 EC_CHUNK=100000 \
  [EC_PREFIX=88] [EC_Q0=44 EC_Q1=44] [EC_FULL=1] EC_OUT=out.jsonl $BIN --ignored exact_cover_positions
$BIN --ignored --nocapture exact_cover_coset_constants      # §4.2
$BIN --ignored --nocapture exact_cover_lane_genericity      # §3.2
EC_PROFILE=js2 EC_FAMILY=low:25:6:2:9 EC_PADS=tie:25:64 EC_SEED=7 \
  $BIN --ignored --nocapture exact_cover_leak_on_the_real_prover   # §2.3
# §2.2: the exact test with groups of sent values left out (EC_ONLY=all: no group left out)
EC_PROFILE=js2 EC_FAMILY=octets:4 EC_PADS=tie:34:88 EC_COUNT=3 [EC_ONLY=all] \
  $BIN --ignored --nocapture exact_cover_ablation
# §2.2, §3.3: the layered room against records; lines "profile a b leak ; level-0 ; level-1"
# (tie:a:b, or 0 0 for the production pads), as in results/room-in.txt, results/room-full-in.txt
EC_IN=results/room-in.txt $BIN --ignored --nocapture exact_cover_room
# one draw set to zero (§5.4): EC_ZERO=<stream entry>|p0|p1, with EC_REAL=0 for a fold challenge
EC_PROFILE=ks EC_FAMILY=uniform EC_ZERO=6 EC_REAL=0 $BIN --ignored exact_cover_run
```

All runs of this note: `RAYON_NUM_THREADS=1`, `EC_SEED=1`, the job lists through `xargs` as in
`run.sh` (`jobs-bb-1.txt`: honest, uniform and law; `jobs-bb-2.txt`: modified pads;
`jobs-bb-3.txt` in the order of `jobs-bb-3b.txt`, and `jobs-bb-4.txt`: structured families;
`jobs-pos-1.txt` chunks 0 to 9, `jobs-pos-2.txt`, `jobs-pos-3.txt`: positions only;
`jobs-sat-1.txt`, `jobs-sat-2.txt`: saturation). The stream of a pattern is seeded by the seed,
the index of the run (or chunk) and a hash of profile, family and pads, so any single record can
be recomputed. Tables, run in `crates/hinoki/docs/research/exact-cover/`: `python3 tables.py bb`,
`pos`, `sat`, `zero`, `zeroshort`; `python3 fill_note.py` (the table of §5.3) and
`python3 fill_note.py full` (`results/tables.md`); `python3 summarize.py results/bb-2.jsonl` for
the modified pads.

Families (`pattern` in the harness; "others" are uniform):

| family | opened positions |
| --- | --- |
| `uniform` | two independent uniform sets of distinct positions: the law of an honest opening |
| `law[:n]` | level-1 positions 2 and 3, `n` (default 1) level-0 positions in `[16, 32)` |
| `lawk:k:m[:e]` | all level-1 positions of block `k` but `m`; `4 m + 1 + e` classes `y >> 1` of its level-0 block |
| `dense:a[:j:i]` | level-1 positions below `2^a` and level-0 positions below `2^(a+3)` (as many as fit, or `j` and `i`) |
| `blocks:a:j:b:i` | `j` level-1 positions in `[2^a, 2^(a+1))`, `i` level-0 positions in `[2^b, 2^(b+1))` |
| `low:j:a:i:b[:far]` | `j` level-1 positions below `2^a`, `i` level-0 positions below `2^b`, others above `2^far` and `2^(far+3)` |
| `aligned[:n]`, `alignedlow:n:a` | level-0 positions inside the octets `8 x .. 8 x + 7` of opened level-1 positions `x` (below `2^a`) |
| `octets[:c:o:r]`, `crowded:p:q:o` | complete octets (pairs, quads, octets) of level-0 positions |
| `subspace[:d1:d0]`, `bits[:d1:d0]` | both sets inside random `GF(2)`-subspaces, or with bits in few places only |
| `runs:0`, `runs:1`, `clusters[:c]` | consecutive positions; with `runs:1` the level-0 run starts at 8 times the level-1 run |
| `cosets:k:r:c[:1]` | level-1 positions in `r` cosets `ξ·2^k + [0, 2^k)`, level-0 positions in `c` cosets of octets; with `:1` the same `ξ` |
| `lowest` | the lowest positions of both trees |

# Dropping the leaf salts of the second tree at `a71b2fe4`

**Status (2027-01-01): a measurement and a paper analysis, with one part now in Lean. For a key
with a pad for every cell of the folded message (KS), the linear algebra of §3.5 and its
consequences in the interactive model are theorems of this directory (LIBRARY, §8.1): coverage
and hiding with the whole folded message in the view, and so with every leaf input of an
unsalted second tree. No random-oracle game without salts on the second tree exists: every game
of this directory still hashes the second tree with salts, and so does the Rust at `a71b2fe4`.
Nothing about the block-pad keys (JS2 and the others) is machine-checked. The harness is a local
research branch on common `a71b2fe4` and is not published (§10); the full tables are kept with
it. Not reviewed.**

Sections 0 to 7, 9 and 10 are the study as it was written before the Lean work. They are
unchanged except where a sentence read as "the salt can be removed at KS": those sentences now
carry the caveat of the hashed protocol, and each addition is marked *(Added with §8.1.)*. Where
these sections mark §3.5 as PAPER, or say that no Lean was written, read them with §8.1.

**What is and is not justified at KS.** The linear algebra is a theorem: in the interactive
model, where the coins are drawn, a view with every leaf input of an unsalted second tree has
the law of a simulator. That does not yet justify removing the salt. In the hashed protocol the
coins after the second commitment are hashes of a transcript that holds the second root, and
without salts that root is a function of the folded message. The simulator must program those
hashes, so the second root must be hard to find before it is sent (§8.1, "The missing step").
That statement is open, and no random-oracle game without these salts exists.

At `zakura-core/common` `a71b2fe4` (fixed pad placement) the first Merkle tree (16 lanes) has
no leaf salts and the second (8 lanes) has 32-byte salts (`salted(level) = level > 0`,
`pcs/beep/mod.rs:106`). Upstream considers removing the second salt (issue #1461, "Remove the
round 2 MT salt"). This note measures and argues what then hides a closed leaf of the second
tree, for the two profiles the harness can run: IronwoodJoinSplit 2×2 (**JS2**) and key switch
authorization (**KS**).

Status words: **MEASURED** (counts; commands in §10), **PAPER** (argument written here, not in
Lean), **COMPUTED** (a finite computation that settles the statement), **CONJECTURE**,
**LIBRARY** (a theorem of this Lean development, pinned in `PQZcash/TrustBoundary.lean`; used in
§8.1 only).

`drop-salts.md`, cited below by section, is the earlier phase-1 study of dropping the salts of
both trees on the old layout. It is a local note and is not tracked; its summary is
[`ideas.md`](ideas.md) §A.

| | JS2 | KS |
| --- | --- | --- |
| trees (leaves), opened positions `q₀`, `q₁` | `2^18`, `2^17`; 32, 25 | `2^13`, `2^13`; 54, 32 |
| blocks `F′`, blocks with a pad for each cell `m₁` | 266, 88 | 53, 53 |
| sent field elements; pads; rank of the sent values on the pads | 1,009; 2,082; 1,006 | 1,195; 1,624; 1,192 |
| pad changes that keep every sent value (dimension) | 1,076 | 432 |
| their image in the folded message, `K_f` (MEASURED = `7 m₁ − 7 q₁ − q₀ − r`) | 386 | 72 |
| salt bytes in a proof today (`32 q₁`) | 800 | 1,024 |

## 0. Answers

**Verdict.**

* **KS: on paper the salt of the second tree can go, with no entropy argument on the closed
  leaves; the random-oracle game that would justify it is not written.** PAPER
  (§3.5), for every pattern of opened positions: the sent values *together with the whole
  folded message* (hence every leaf and every node of the second tree) have a law that does not
  depend on the witness. MEASURED: the exact coverage test with every cell of the folded message
  added to the sent values finds no leak in 214 of 214 openings, and none of 5,409 sets of 2 to
  64 closed leaves moves with the witness. A simulator that draws the folded message and builds
  the second tree from it is exact, for field draws in general position ((G0), §3). The first
  tree is then hidden as today, by the entropy of its leaves given the view *and* the folded
  message, which is the form the Lean lemma already has (MEASURED: `t₀ = 15` there). What this
  does *not* give is the proof shape used for the first tree (closed leaves replaced by random
  digests): for the second tree that shape needs `t₁ ≥ 2` on every closed leaf, which fails on a
  structural family of positions with probability `2^-37.0` (below).
  *(Added with §8.1.)* The linear algebra of this bullet is now a theorem, but only in the
  interactive model, where the coins are drawn. In the hashed protocol the coins after the
  second commitment are hashes of a root that, without salts, is a function of the folded
  message. Programming them needs that root to be unguessable (§8.1, step 2). No random-oracle
  game without these salts exists, so nothing here yet justifies removing the salt.
* **JS2: on the evidence yes, but there is no proof, and the argument is of a weaker kind.** The
  folded message is *not* hidden as a whole (blocks from 88 on have one pad a block). Each
  closed leaf is hidden by pad entropy: MEASURED `t₁ = 7` (896 bits) on every closed leaf of
  every honest and uniform opening (16,774,016 closed leaves in 128 openings), no leaf whose
  value moves with the witness (among the leaves ranked exactly; for the others this rests on
  the criterion, §9), and the same structural family as at KS with probability `2^-72.8`. That
  no other position pattern lowers a rank, and that a low leaf never carries witness data, is
  the two-curve CONJECTURE of [`exact-coverage.md`](exact-coverage.md) §4.3 with one more point
  (§3.4). A layout with a pad for every cell at every block (`m₁ = F′`, 288 more pad words at
  JS2) would put JS2 in the situation of KS.
* **Nothing wrong was found with the present design.** The first tree agrees with the Lean
  lemma (`t₀ ≥ 8 − hits`; MEASURED `t₀ ∈ {15, 16}` without a coin on the leaf, 14 or 15 with
  one, on 210,981 closed leaves; 12 to 15 given also the folded message), and exact coverage
  held in every run at the production pads (638).
* **In one line:** drop it at KS once step (iii) of §8.1, the random-oracle game without salts
  on the second tree, is done in Lean; coverage and hiding in the interactive model are done
  (no rule; whether a new assumption is needed is part of that open step); at JS2
  and the three keys like it keep it, unless the layout gets a pad for every cell (remedy (c))
  or the conjecture is proved. Dropping it at JS2 today with a position rule is supported by
  every measurement here and by no theorem.

**1. The closed-leaf quantity (§1, §2, §4).** For a closed position `x` of the second tree,
`t₁(x)` is the rank of its 8 lane values on the pad changes that keep every sent value, and
`w(x)` the further rank that witness changes (with their compensating pads) add: the dimensions
in which the leaf, modulo the pads' freedom, is a function of the witness. MEASURED on the real
prover's functionals, production pads (§4.1):

| | JS2 | KS |
| --- | --- | --- |
| runs (with the real prover beside the functionals) | 267 (259) | 371 (357) |
| closed leaves of the second tree, each bounded from below | 34,989,549 | 3,027,360 |
| of them below 7 | 53 | 77 |
| honest and uniform openings: runs; closed leaves; below 7 | 128; 16,774,016; 0 | 206; 1,680,960; 14 (`t₁ = 6`, leaf 0 or 1) |
| leaves ranked exactly, by `t₁` | 44,582: 7: 44,529; 6: 7; 5: 15; 4: 4; 3: 1; 2: 8; 1: 5; 0: 13 | 70,322: 7: 70,245; 6: 25; 5: 11; 4: 1; 3: 4; 2: 9; 1: 6; 0: 21 |
| leaves with `w > 0` | 0 | 0 |
| sets of closed leaves with `w > 0` | 0 of 3,854 sets of 2 to 16; all 265 sets of 64 | 0 of 5,409 sets of 2 to 64 (runs without a coin on a leaf) |
| first tree: closed leaves ranked, by `t₀` | 69,122: 16: 67,917; 15: 1,200; 14: 5 | 141,859: 16: 139,776; 15: 2,074; 14: 9 |
| sent values or leaves that differ from the real code; kernel vectors the real prover shows | 0; 0 | 0; 0 |

Every leaf below 7 is one that the law of §3.4 names, at the law's rank.

If `t₁(x) = 0` the leaf is a deterministic function of the sent values and (if `w(x) > 0`) of
the witness. What an observer can test: the unsalted digest of leaf `x` is published whenever
the sibling `x ⊕ 1` is opened (otherwise only a digest of a subtree that contains other leaves);
with `t₁ = 0, w > 0` it confirms a guess of `w` linear functions of the witness, each guess one
hash. This was **shown on the real prover for a layout modified to fail** (§2.3: `tie:25:64` at
JS2, the digest of a closed leaf matches the prediction from the true witness and not from
another witness with the same claim). **At the production pads every leaf of rank below 7 had
`w = 0`**: it is a function of the proof alone (also shown on the real prover), which discloses
nothing about the witness.

**2. Generic value and structural family (§3, §5).** `t₁ = 7` (the eighth dimension is fixed by
the final words) for honest and uniform openings at both profiles. The exact positions-only
criterion (§3.3), for field draws in general position:

> `t₁(x) ≤ k` iff `dim( Q ⊗ a(x) ∩ S₀ ) ≥ 7 − k`, in `Q ⊗ F^{m₁}`, with `Q = F^8 / F·s` and
> `S₀ = span{ e ⊗ a(x_i) : e ∈ Q, x_i opened } + span{ [τ(y)] ⊗ c(y) : y opened at level 0 }`,
> all vectors cut to the first `m₁` blocks.

It agreed with the black box on every leaf of every run (638 runs: 114,904 leaves ranked
exactly, 130 of them below 7, and the set of leaves below 7 among all 38 million bounded; 0
differences). The patterns that lower it are the **same structural family as in the old
layout** (`drop-salts.md` §3.3): leaf 0 with level-0 positions in `[0, 8)`, leaf 1 with
`[8, 16)`, leaves `[2^k, 2^(k+1))` with `[8·2^k, 16·2^k)`; with `u` closed leaves in the block
and `m_O` opened positions in each octet `O` of its range,
`t₁ = clamp(7u − Σ_O min(7, m_O), 0, 7)` on every closed leaf of the block. It does not depend
on the pad placement at all (it is an identity of the two codes). The JS2 block pads add **no**
new family: MEASURED and PAPER, a pad change that keeps the final words is zero on every block
from 88 on, so the entropy of every closed leaf, whatever the weight of `a(x)` on the 266
blocks, comes from the first 88 blocks only, where `a(x)` restricted is still a point of a curve
and 26 + 32 vectors have room in 88 coordinates.

| Probability under the law of `Transcript::positions` (COMPUTED from the law, §5) | JS2 | KS |
| --- | --- | --- |
| some closed leaf with `t₁ ≤ 1` | `2^-72.8` | `2^-37.0` |
| some closed leaf with `t₁ = 0` | `2^-87.7` | `2^-44.6` |
| some closed leaf with `t₁ ≤ 6` (a check of the law: seen in 2 of 1,920 and 205 of 1,920 uniform patterns, §4.2) | `2^-9.0` | `2^-3.3` |
| old layout, `drop-salts.md` (`2^17` and KS members), `≤ 1` / `= 0` | `2^-77.3` / `2^-92.9` | `2^-36.4` / `2^-43.8` |

The family is the old one; the probabilities differ from the old study only through the tree
sizes and the numbers of opened positions. They are the probabilities of the law. The part of
the blocks `{0}` and `{1}` (`2^-72.9`, `2^-38.1` for `t₁ ≤ 1`) is a lower bound for the truth
(those dependencies are identities, PAPER); the whole is the truth if the law is exact
(MEASURED on 5,160 patterns with every closed leaf examined; CONJECTURE in general).

**3. What is enough entropy (§6).** The first-tree argument consumes two things: an
unconditional law (`δv`, `δp`: a leaf equals a given value, two leaves are equal) and, per
query, `Σ_x Pr[closed x ∧ guess(view) = leaf x] ≤ 2^-256`-like. At level 1 the unconditional
law is `|F|^-8` (PAPER). For the conditional part `t₁ ≥ 2` on every closed leaf reproduces the
salt term exactly (a salt is two field elements), `t₁ ≥ 3` keeps the present literal
(`2^17 · |F|^-3 ≤ 2^-256`). `t₁ = 7` is far more than needed. `t₁ = 1` is not acceptable under
that argument (`Q / 2^128` on the event), and `t₁ = 0` breaks it on the event. Jointly: sibling
pairs have rank 14, runs of 4 and 8 leaves 28 and 56 (MEASURED); only single-leaf entropy
enters the argument because a query names one leaf.

**4. Remedies (§7).** *(Added with §8.1: where (c) and (e) say that the KS argument applies,
that is the argument in the interactive model; the random-oracle game is open at every key.)*
(a) keep the salt: nothing to do, 800 / 1,024 bytes a proof and half the
hashing of the second tree's leaves. (b) a position rule: the exact rule fires with probability
`2^-72.8` / `2^-37.0`; in the Lean it can live in the model's public check at that cost, which
is invisible at JS2 and would be the largest term of the release bound at KS (`2 / 10^30`
today); in the Rust it needs the verifier to reject and the prover to continue its query-nonce
search, no retry of the proof. (c) a pad for every cell (`m₁ = F′`): makes the KS argument
apply at every key; it does not raise `t₁` on the structural family (no placement can) but makes
that irrelevant. (d) salting only the low leaves: removes the family, awkward (proof length
varies), does not touch the conjecture at JS2.

**5. Lean (§8).** Two different theorems. The first (KS-type keys) is in the library in the
interactive model (§8.1); its random-oracle game is not written. The second is not written.
KS-type keys (`m₁ = F′`): `Covers`
for the view *with the folded message*, a three-line paper proof with no positions hypothesis,
next to the existing `LanePads.coversS_lanePads_of_forced`; the first-tree lemma already holds
modulo the folded message. JS2-type keys: a level-1 analogue of `leaf_rank_novel_capstone` needs
a positions-only independence statement for `q₁ + 1` points on two curves, of the kind of
`CoinFreeIndepPruned`, which is open.

## 1. The quantity

Notation of [`exact-coverage.md`](exact-coverage.md) §1, §3. Message words `m[16 i + l]` (cell
`i`, lane `l`), folded message `f[i] = Σ_l t_l m[16 i + l]`, blocks of 8 cells `f[8 j + l′]`,
final words `g[j] = Σ_l′ s_l′ f[8 j + l′]`. A leaf of the second tree at position `x` is the 8
values

`L_x[l′] = Σ_j a(x)_j f[8 j + l′]`,  `a(x) = (X_j(x))_{j < F′}`.

For fixed verifier draws let `V` be the map to the sent values, `P` the pads, `E` the data.

* `K = ker(V ∘ P)`: the pad changes that keep every sent value. Given the proof and the witness,
  the pads are uniform on a coset of `K`.
* `t₁(x) = rank of L_x on K`. Given the proof and the witness, the leaf is uniform on
  `|F|^t₁(x)` values: `128 · t₁(x)` bits of min-entropy.
* `K⁺ = ker(V)` on pads and data changes with claim zero. `w(x) = rank of L_x on K⁺ − t₁(x)`:
  the dimensions in which the leaf's coset moves with the witness. If `w(x) = 0` the law of
  (proof, leaf `x`) does not depend on the witness. The same is defined for a set of leaves.
* The same for a closed leaf `y` of the first tree: `t₀(y)`, 16 lane values.

Always `t₁(x) + w(x) ≤ 7`: `Σ_l′ s_l′ L_x[l′] = Σ_j a(x)_j g[j]` is a function of the sent final
words.

What is published about a closed leaf: the root, and the siblings of the opened paths. The
digest of a closed leaf itself is published exactly when its sibling leaf is opened; otherwise a
published node covers a subtree of closed leaves, and testing a guess against it needs every
leaf of the subtree. The rank of a set of leaves is at least that of each member, so single
leaves are the worst case, and the random-oracle argument (a query names one leaf input) needs
only them (§6).

## 2. The harness

`crates/hinoki/src/pcs/beep/salt2.rs` on the research branch (test-only), beside
`exact_cover.rs`, whose tape, placement and view functionals it uses (each of the 1,009 or 1,195
sent values is an explicit functional of the message, compared on every run with what the real
prover sent on the same tape: 0 mismatches in all runs).

1. **The kernel.** The sent values on the pad columns and on 16 probes (random data changes with
   claim zero) are brought to reduced echelon form with the pad columns first. The columns
   without a pivot give a basis of `K` (1,076 or 432 vectors) and, for each probe, a pad change
   that cancels it on every sent value (if a probe had a pivot it would be a coverage failure;
   none had at the production pads).
2. **The image in the folded message.** Each basis vector of `K` is mapped to its change of `f`;
   an echelon basis `K_f` of these is kept (386 or 72 vectors). The probes' changes of `f` are
   reduced modulo `K_f`.
3. **Second tree.** `t₁(x)` is the rank of the `8 × dim K_f` matrix of `L_x` on `K_f`; `w(x)`
   what the probe columns add. For **every** closed leaf (131,047 at JS2, 8,160 at KS) the rank
   on 8 random combinations of `K_f` is computed first; this is a certified lower bound (7 means
   `t₁ = 7`). The exact rank is then computed where the bound is below 7, at targets (leaves
   below 64, siblings of opened leaves, leaves over opened level-0 positions, leaves the law or
   the criterion names) and on a random sample. Sets of leaves (sibling pairs, runs of 4, 8, 16,
   64) are ranked the same way.
4. **First tree.** 24 random vectors of `K` as message changes; `t₀(y)` is the rank of the
   `16 × 24` matrix at the 7 octet mates of every opened position, at positions below 32, and on
   a sample (a lower bound, equal to the rank unless the draw is unlucky). `hits` counts the
   binding points `z` with `z^16 = y` and first-fold DEEP points with `z^8 = y` (the `coinHits`
   of the Lean).
5. **Against the real code.** On every run with the real prover: the leaves at all ranked
   positions of both trees are recomputed from the real message by the prover's own `bind_low`
   and the commitment's own `Code::commit(…, None)` and `Oracle::rows`, and compared with the
   functionals (0 differences); the opened level-1 rows are compared with the sent lanes; and
   the real prover is run on a random vector of `K` as its message, on the same tape, and must
   send zeros only (it did in every run).
6. **Criterion and law.** `Criterion` (§3.3) and `law_low` (§3.4) are computed from the
   positions and compared leaf by leaf.

### 2.1 Structure of the kernel (MEASURED, `salt2_structure` and every run)

`dim K_f = 7 m₁ − 7 q₁ − q₀ − r` (`r` = 23, 21 the further level-1 values less 3 relations,
[`exact-coverage.md`](exact-coverage.md) §2.2): 386 = 616 − 230 at JS2, 72 = 371 − 299 at KS,
on uniform positions. At JS2 `K_f` is zero on every block from 88 on (the blocks where it is not
zero are exactly `0..87`). The whole kernel: `dim K = dim K_f + 1,200 − (15 q₀ + 30)`, the
second part being the pad changes that keep the folded message
([`exact-coverage.md`](exact-coverage.md) §3.2): 1,076 = 386 + 690 and 432 = 72 + 360.

### 2.2 Validation: known answers at modified pads (MEASURED, `jobs-val-1.txt`)

`tie:a:b` turns the lane pads of blocks `a..b` into one pad a block (§2.2 of
[`exact-coverage.md`](exact-coverage.md)). With `m` blocks left free and uniform positions the
kernel has `7 m − (7 q₁ + q₀ + r)` dimensions, so the answers are known in advance:

| profile, pads | free blocks `m` | predicted `dim K_f` | measured `dim K_f` | `t₁` on every closed leaf | `w` | sibling pair `(t, w)` |
| --- | ---: | ---: | ---: | --- | --- | --- |
| KS `tie:42:53` | 42 | 0 (coverage fails by 5) | 0 | 0 (8,160 of 8,160, 2 runs) | 7 | (0, 11) |
| KS `tie:43:53` | 43 | 2 | 2 | 2 (8,160 of 8,160, 2 runs) | 5 | (2, 12) |
| KS `tie:44:53` | 44 | 9 | 9 | 7 | 0 | (9, 5) |
| KS `tie:45:53` | 45 | 16 | 16 | 7 | 0 | (14, 0); four leaves (16, 12) |
| KS `tie:46:53` | 46 | 23 | 23 | 7 | 0 | (14, 0); four leaves (23, 5) |
| JS2 `tie:33:88` | 33 | 1 | 1 | 1 (131,047 of 131,047, 2 runs) | 6 | (1, 13) |
| JS2 `tie:34:88` | 34 | 8 | 8 | 7 | 0 | (8, 6) |
| JS2 `tie:35:88` | 35 | 15 | 15 | 7 | 0 | (14, 0); four leaves (15, 13) |
| JS2 `tie:36:88` | 36 | 22 | 22 | 7 | 0 | (14, 0); four leaves (22, 6) |
| JS2 `tie:25:64`, 25 level-1 positions below 64 | 49 | | 113 | 0 on the 39 closed leaves below 64, 7 elsewhere | 7 on those 39 | |

Every number is the predicted one (the criterion of §3.3 with the room counted gives the same on
every leaf). The last line is the layout of [`exact-coverage.md`](exact-coverage.md) §2.3: the
25 opened rows fill the free blocks `[0, 25)`, so a closed leaf below 64 has no pad freedom
left, and it reads the tied blocks 25 to 63, which hold data: rank 0 and `w = 7`, **with exact
coverage intact** (leak 0). That is the dangerous case, made on purpose.

### 2.3 Validation: a closed leaf confirmed on the real prover (MEASURED, `salt2_confirm`)

The test takes a pattern and a closed leaf of rank zero and writes each of its 8 lanes, from the
echelon form, as a combination of sent values plus a functional `R` of the data. It then runs the
real prover (its own pads, commitment and openings) on two data vectors A and B with the same
claim, three pad draws each. For each of the six proofs it computes the leaf from the sent
values of that proof and a data vector, hashes it as the commitment does without a salt
(`commitment::hash_leaf(row, None)`), and compares with the digest of the real leaf.

| layout, pattern | leaf | rank of `R` beyond the claim | guess with the true data | guess with the other data |
| --- | --- | --- | --- | --- |
| KS, production pads, level-0 positions `0..6` | 0 | 0 | equal, 6 of 6 | equal, 6 of 6 |
| JS2, production pads, level-0 positions `0..6` | 0 | 0 | equal, 6 of 6 | equal, 6 of 6 |
| JS2 `tie:25:64`, 25 level-1 positions below 64 (leaf 1 opened) | 0 | 7; reads 4,992 data words | equal, 6 of 6 | differs, 6 of 6 |
| KS `tie:42:53`, uniform positions (coverage already fails here) | 0 | 7; reads 3,692 data words | equal, 6 of 6 | differs, 6 of 6 |

So the harness's "rank zero" is what it says on the real code: the digest of that leaf is
computable. In the two production lines it is computable from the proof alone, whatever the
witness is (a relation among published values: it tells the observer nothing). In the third line
exact coverage holds (leak 0, §2.2), the digest of leaf 0 is in the proof (the sibling of the
opened leaf 1), and it **confirms or refutes a guess of 7 linear functions of the witness**: with
the salt this layout discloses nothing, without it it does. That is the failure the production
layouts must not have.

### 2.4 The first tree as a control (MEASURED)

`LeafRank.leaf_rank_novel_capstone`: a closed leaf `y` of the first tree has rank at least
`8 − coinHits(y)` on the pads that keep the view **and the whole folded message**. The harness
ranks closed leaves of the first tree (the octet mates of every opened position, the positions
below 32, a sample, and the leaf under a coin) in both forms, on both profiles:

| leaf | `t₀` on the pads that keep the sent values | on the pads that keep the sent values and the folded message | Lean bound |
| --- | --- | --- | --- |
| no coin over it | 16 (207,693 leaves), 15 where the view fixes the folded value at `y` (3,266) | 15 (9,994 of 9,994) | 8 |
| one binding point over it | 15 (8 of 8) | 13 (3 of 3) | 7 |
| one DEEP point of the first fold over it | 14 (8 of 8) | 13 (3 of 3) | 7 |
| both binding points and the three DEEP points over it | 14 (6 of 6) | 12 (3 of 3) | 3 |

0 leaves below the bound in 638 runs (29 of them also given the folded message). Away from coins
the rule `t₀ = 15 + [the view does not fix the folded value at y]` held on every leaf: the leaves
at 15 are the eighth position of an octet with seven opened, the positions under opened leaves
of the second tree in a block of the law (positions `[0, 16)` when leaves 0 and 1 are opened),
and every leaf in the layout `tie:42:53` where `K_f = 0`. The bound is not tight and the harness
does not claim it is; it reproduces it with margin, also given the folded message.

## 3. Structure (PAPER)

Assume `t_15 = x_0 x_1 x_2 x_3 ≠ 0` (Rust rejects a zero fold challenge at level 0) and (G0) of
[`exact-coverage.md`](exact-coverage.md) §3.2 (the level-0 values are in general position on the
reserve; for the rows alone this is a Vandermonde statement that holds for all positions).

### 3.1 The kernel in the folded message

[`exact-coverage.md`](exact-coverage.md) §3.1: the changes of `f` that pads can make are
`P_f = { δ : δ_j ∈ F^8 for j < m₁, δ_j ∈ F·(1,…,1) for j ≥ m₁ }`, and the pad changes that keep
`f` are `N = t^⊥ ⊗ (reserve)`.

**Lemma 1.** `K_f = { δ ∈ P_f : every sent value that is a functional of f vanishes on δ }`.

*Proof.* `⊂` is clear. For `⊃` take pads `b₀` with `fold(P b₀) = δ`. The message change
`μ = P b₀` has all level-1 values zero and extended claim zero (pads do not move the claim), in
particular the `q₀ + 4` identities of §3.2 there, so (G0) gives `n ∈ N` with the level-0 values
of `μ`; `b₀ − n ∈ K` and its image is `δ`. ∎

**Lemma 2.** On `K_f`: `δ_j = 0` for `j ≥ m₁` and `s · δ_j = 0` for `j < m₁`.

*Proof.* Final word `j` is sent: `s · δ_j = 0`. For `j ≥ m₁`, `δ_j = p (1,…,1)` and
`s · (1,…,1) = 1`, so `p = 0`. ∎

So `K_f ⊂ (s^⊥)^{m₁}`, a space of dimension `7 m₁` whose functionals are `Q ⊗ F^{m₁}`,
`Q = F^8 / F·s`. **This answers the question about the block pads at JS2**: a block pad is
pinned by its block's final word, so the 178 block pads contribute nothing to the entropy of any
leaf. The entropy of every closed leaf comes from the first 88 blocks, and the leaf sees them
through `a(x)` cut to its first 88 coordinates. MEASURED (§2.1).

Let `S₀` be as in §0 and `R` the span of the `r` further level-1 values (classes in
`Q ⊗ F^{m₁}`). Then `K_f` is the annihilator of `S₀ + R`, and

**Lemma 3.** `t₁(x) = dim(Q ⊗ a(x) + S₀ + R) − dim(S₀ + R) = 7 − dim( Q ⊗ a(x) ∩ (S₀ + R) )`.

### 3.2 The data: `w(x)`, and the old Lemma B

`w(x) = 0` iff exact coverage (`Covers`) holds for the opening with `x` added to the opened
level-1 rows. Then `t₁(x)` is also the rank of the leaf modulo the sent values on the *whole*
message space: the pads hide of a leaf exactly what the two codes do not force (`drop-salts.md`
§5.2, Lemma B). By [`exact-coverage.md`](exact-coverage.md) §3.3 that is criterion (C) with
`q₁ + 1` rows.

If `w(x) > 0`, some combination of the leaf's lanes and sent values vanishes on every pad and
not on the data: it is a linear function of the witness (of the data of blocks from `m₁` on,
modulo the final words), with coefficients known to the observer.

### 3.3 The criterion

**(G1⁺)** The `r` further values are independent of `S₀ + Q ⊗ a(x)` (room and general position,
as (G1) in [`exact-coverage.md`](exact-coverage.md) §3.3 with one more row).

Under (G1⁺), `t₁(x) = min(7m₁, d₀ + L + r) − min(7m₁, d₀ + r)` with `d₀ = dim S₀` and

**`L(x) = 7 − dim( Q ⊗ a(x) ∩ S₀ )`.**

At the production pads there is room (`d₀ + 7 + r ≤ 207 + 7 + 23 = 237 ≤ 616` at JS2,
`278 + 7 + 21 = 306 ≤ 371` at KS; in the three layers of
[`exact-coverage.md`](exact-coverage.md) §3.3 the tightest is the innermost at KS,
`33 + 13 + 6 = 52 ≤ 53` with 13 complete quads of level-0 positions, MEASURED in §4.4 below), so
`t₁(x) = L(x)`: a statement about the positions and `s`, the same for all `s` outside a proper
algebraic set. `Criterion` computes it for every closed leaf from a basis of the annihilator of
`S₀`.

**Necessary condition.** Applying a linear form `φ` on `Q` with `φ(e) ≠ 0` to
`e ⊗ a(x) ∈ S₀`: **`a(x)` cut to `m₁` blocks lies in the span of the opened `a(x_i)` and `c(o)`
cut to `m₁` blocks.** At JS2 that is a dependency among 26 points of the curve of `a` and at
most 32 of the curve of `c` on the first 88 coordinates. At KS the span is in general everything
(up to 87 vectors, 53 coordinates) and the condition is empty; the tensor form above is needed.

### 3.4 The structural family

For `x ∈ [2^k, 2^(k+1))`, `a(x) = (u(x), u(x), 0, …)` with `u(x) ∈ F^(2^k)`, and the `2^k` rows
of the block are a basis of `D_k = { (u, u, 0, …) }`. For `y ∈ [8·2^k, 16·2^k)`, `c(y) ∈ D_k`
too (`X_{8j+l}(y) = X_l(y) X_{8j}(y)` and `Ŝ_(k+3)(y) = 1`). For the octet `[0, 8)`,
`c = a(0) = e_0`. So `[τ(y)] ⊗ c(y) ∈ Q ⊗ D_k = ⊕_{x in the block} Q ⊗ a(x)`: an opened level-0
position of the range is one functional on the lanes of the leaves of the block, whatever the
pads are. Modulo the opened rows of the block these live in `Q ⊗ F^U` (`U` the closed leaves,
`u = |U|`), and the lane vectors `τ(y)` of distinct positions are points of a curve in `F^8`
(any 8 independent; an octet's 8 give rank 7 in `Q`).

**Upper bound (PAPER, an identity on the whole message space):** the closed leaves of a block
have joint rank at most `7u − ρ`, `ρ` the rank of those vectors in `Q ⊗ F^U`. For the blocks
`{0}` and `{1}` (`u = 1`, one octet): `t₁ ≤ 7 − min(7, m)`.

**Law (MEASURED; CONJECTURE as an equality):** in general position
`ρ = min(7u, Σ_O min(7, m_O))` and every closed leaf of the block has

`t₁ = clamp(7u − Σ_O min(7, m_O), 0, 7)`,

and every other closed leaf has `t₁ = 7`. Since the dependency is an identity on the whole
message space, a leaf lowered by the law has `w = 0`: what is fixed of it is a function of the
proof alone.

**What else could lower a rank at JS2.** By the necessary condition, only a dependency of `a(x)`
on the opened `a(x_i)`, `c(o)` on the first 88 coordinates. If it extends to all 266 coordinates
it is a dependency of whole vectors; the only ones known are those of the blocks
([`exact-coverage.md`](exact-coverage.md) §4.2: the cosets of the two curves share constants
only at `x >> k = o >> k ∈ {0, 1}`, COMPUTED there). If it does not extend, the leaf has rank
below 7 **and** `w > 0`: the bad case of §2.2. The two-curve conjecture of
[`exact-coverage.md`](exact-coverage.md) §4.3, for 26 points and 32 octets (58 ≤ 88 vectors),
says there is none. MEASURED here on every closed leaf of 2,620 JS2 patterns, 343 million
leaves: none (§4.2: column "not on all blocks").

**Coins.** A DEEP point of level 1 that falls on a position of the second tree would cost rank
as a coin does at level 0 (§2.4); each does so with probability at most `2^17 / 2^128`. Not run.

### 3.5 Key switch: the whole second tree is free

**Proposition (PAPER).** At KS (`m₁ = F′`), for every set of opened positions and every claim, if
`t_15 ≠ 0` and (G0) holds: for every data change `d` with claim zero there is a pad change `b`
with `V(P b) = V(E d)` **and** `fold(P b) = fold(E d)`. Hence the joint law of the sent values
and the folded message, and of everything computed from it (every leaf, every node and the root
of the second tree, salted or not), does not depend on the witness.

*Proof.* It is the proof of [`exact-coverage.md`](exact-coverage.md) §3.4, which already ends
with the folded message unchanged: lane pads equal to the change of the folded data cells,
slot-15 pads to cancel the copies in the home cells, then (G0) inside the reserve, which does
not move `f`. ∎

So `w(S) = 0` for every set `S` of leaves, and no bound on `t₁` is needed for hiding the witness:
a simulator that has the folded message computes the second tree as the prover does. MEASURED:
the exact coverage test with all 424 cells of the folded message added to the sent values
(`S2_FOLDED=1`): leak 0 in 214 of 214 runs (103 honest, 103 uniform, 6 of structured families, 2
forced with leaves of rank 0); and `w = 0` on every leaf and every set ranked at KS, up to 64
leaves at once (joint rank 72 = all of `K_f`). The hypothesis (G0) is used: with coins in a
doubly degenerate position the test leaks (§4.5).

*(Added with §8.1.)* "No bound on `t₁` is needed" is about the law of the view for coins that
are drawn. It is not the whole argument for the hashed protocol: there the simulator programs
the hashes that follow the second root, and that needs a statement about how hard the root is
to find (§8.1, "The missing step"), which is an entropy statement on the folded message, though
not one on single closed leaves given the view.

At JS2 the same test fails by at least 16 (the number of probes) in 13 of 13 runs, as it must:
`f` modulo `(1,…,1)` on a block from 88 on is a function of the witness. There a set of leaves
large enough to exhaust `K_f` (386 dimensions, about 56 leaves) moves with the witness
(MEASURED: 64 consecutive leaves have rank 386 and `w ≥ 16`); 16 leaves have rank 112 and
`w = 0`.

## 4. Measurements

### 4.1 Black box, production pads (MEASURED, `jobs-bb-1.txt`, `jobs-val-1.txt`, `jobs-val-2.txt`)

Each run: a tape (honest Fiat-Shamir transcript, or positions of a family with random field
draws), the real prover on it, every sent value compared with its functional, the kernel, and
the ranks of §2. "Bound" is the lower bound on all closed leaves; a bound of 7 is exact.

| profile | positions | runs (with the real prover) | closed leaves, all bounded | below 7 | ranked exactly | by rank `t₁` | with `w > 0` | criterion ≠, law ≠ | first tree: closed leaves ranked | by rank `t₀` | below `8 − hits` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| JS2 | honest transcript | 64 (64) | 8,387,008 | 0 | 11,826 | 7: 11,826 | 0 | 0, 0 | 19,436 | 16: 19,436 | 0 |
| JS2 | uniform | 64 (64) | 8,387,008 | 0 | 11,825 | 7: 11,825 | 0 | 0, 0 | 19,438 | 16: 19,438 | 0 |
| JS2 | structured families (24 for each profile) | 116 (116) | 15,201,452 | 37 | 16,833 | 0: 4, 1: 1, 2: 5, 3: 1, 4: 4, 5: 15, 6: 7, 7: 16,796 | 0 | 0, 0 | 24,402 | 15: 1,172, 16: 23,230 | 0 |
| JS2 | forced (§4.3, §4.4) | 15 (15) | 1,965,705 | 16 | 2,619 | 0: 9, 1: 4, 2: 3, 7: 2,603 | 0 | 0, 0 | 3,406 | 15: 25, 16: 3,381 | 0 |
| JS2 | coins over one closed leaf of the first tree: the two binding points (equal) and the three DEEP points of the first fold (equal) | 2 (0) | 262,094 | 0 | 370 | 7: 370 | 0 | 0, 0 | 610 | 14: 2, 16: 608 | 0 |
| JS2 | one DEEP point of the first fold over a closed leaf of the first tree | 3 (0) | 393,141 | 0 | 555 | 7: 555 | 0 | 0, 0 | 915 | 14: 3, 16: 912 | 0 |
| JS2 | one binding point over a closed leaf of the first tree | 3 (0) | 393,141 | 0 | 554 | 7: 554 | 0 | 0, 0 | 915 | 15: 3, 16: 912 | 0 |
| KS | honest transcript | 103 (103) | 840,480 | 9 | 21,302 | 6: 9, 7: 21,293 | 0 | 0, 0 | 45,632 | 15: 8, 16: 45,624 | 0 |
| KS | uniform | 103 (103) | 840,480 | 5 | 21,330 | 6: 5, 7: 21,325 | 0 | 0, 0 | 45,830 | 16: 45,830 | 0 |
| KS | structured families (24 for each profile) | 122 (122) | 995,520 | 35 | 19,100 | 0: 7, 2: 5, 3: 2, 4: 1, 5: 11, 6: 9, 7: 19,065 | 0 | 0, 0 | 34,436 | 15: 2,018, 16: 32,418 | 0 |
| KS | forced (§4.3, §4.4) | 29 (29) | 236,640 | 26 | 5,704 | 0: 14, 1: 6, 2: 4, 3: 2, 7: 5,678 | 0 | 0, 0 | 9,721 | 15: 43, 16: 9,678 | 0 |
| KS | coins over one closed leaf of the first tree: the two binding points (equal) and the three DEEP points of the first fold (equal) | 4 (0) | 32,640 | 1 | 830 | 6: 1, 7: 829 | 0 | 0, 0 | 1,792 | 14: 4, 16: 1,788 | 0 |
| KS | one DEEP point of the first fold over a closed leaf of the first tree | 5 (0) | 40,800 | 1 | 1,027 | 6: 1, 7: 1,026 | 0 | 0, 0 | 2,198 | 14: 5, 16: 2,193 | 0 |
| KS | one binding point over a closed leaf of the first tree | 5 (0) | 40,800 | 0 | 1,029 | 7: 1,029 | 0 | 0, 0 | 2,250 | 15: 5, 16: 2,245 | 0 |

In every run with the real prover: 0 sent values differ from the functionals, 0 leaves of either
tree differ from the real commitment at the ranked positions, and the real prover sends zeros on
the kernel vector it is given (616 runs). Exact coverage failures: 0. The tables per family
(`results/tables-bb-1.md`, `results/tables-val-1.md`, `results/tables-val-2.md`) are kept with
the harness.

The structured families that produce leaves below 7 are those that put positions of level 0
below 64 (`dense:5`, `dense:6`, `lawk:*`, `octets:8:6:6`, `alignedlow`, `bits`, `subspace`). The
14 honest or uniform KS openings with a leaf at 6 are exactly the 14 with a level-0 position
below 16.

**Sets of leaves.** Sibling pairs, runs of 4, 8, 16 and 64 leaves (the low ones and random
ones): rank `min(dim K_f, 7n)` less the law's deficit for the blocks inside the set (the joint
rank of the closed leaves of a block is `7u − Σ_O min(7, m_O)`, also when each leaf alone is at
7); checked on the sets `{0,1}`, `{2,3}`, `{0..3}`, `{0..7}` of 459 runs, with 3 exceptions
explained in §4.4. At JS2 16 leaves have rank 112 and `w = 0`, 64 leaves rank `dim K_f` (386 at
uniform positions) and `w ≥ 16`. At KS 16 and 64 leaves have rank `dim K_f` (72 at uniform
positions) and `w = 0`.

### 4.2 Positions only: every closed leaf, criterion against the law (MEASURED, `jobs-pos-1.txt`)

For each pattern the criterion `L(x)` of §3.3 for every closed leaf of the second tree (a random
`s`), compared with the law. "On the two curves": closed leaves whose `a(x)` lies in the span of
the opened `a(x_i)`, `c(o)` on the first `m₁` blocks (at KS that span is everything). "Not on
all blocks": of those, leaves for which this fails on all `F′` blocks, i.e. a dependency that
does not extend (the case of `w > 0`; empty by construction at KS).

| profile | layout | positions | patterns | closed leaves examined | patterns with a leaf below 7 | leaves below 7 | not on all blocks | patterns where the law differs |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| JS2 | production | uniform | 1,920 | 251,610,240 | 2 | 2 | 0 | 0 |
| JS2 | production | 35 structured families | 700 | 91,732,900 | 255 | 495 | 0 | 0 |
| KS | production | uniform | 1,920 | 15,667,200 | 205 | 215 | 0 | 0 |
| KS | production | 31 structured families | 620 | 5,059,200 | 223 | 452 | 0 | 0 |
| JS2 | a pad for every cell of every block (`S2_FREE=all`; the criterion only, not a layout of the code) | uniform | 240 | 31,451,280 | 1 | 1 | 0 | 0 |
| JS2 | the same | 12 structured families | 120 | 15,725,640 | 32 | 72 | 0 | 0 |

The table per family (`results/tables-pos-1.md`) is kept with the harness. Uniform patterns
against the law's probabilities (§5): KS `t₁ ≤ 6` somewhere in 205 of 1,920 (expected 194.9),
`t₁ ≤ 5` in 5 (expected 4.6); JS2 `t₁ ≤ 6` in 2 of 1,920 (expected 3.75).

The last two lines are remedy (c) of §7 as far as the criterion can show it: with
`m₁ = F′ = 266` the leaves below 7 are again exactly those of the law.

### 4.3 The structural family, forced (MEASURED, `jobs-val-1.txt`)

The listed positions, the others uniform and far away; real prover in every run.

| level-0 positions | level-1 leaves opened | law | measured, KS | measured, JS2 |
| --- | --- | --- | --- | --- |
| `0..4` | | leaf 0: `7 − 5 = 2` | 2 (2 runs) | 2 |
| `0..5` | | leaf 0: 1 | 1 (2 runs) | 1 |
| `0..6`, `0..7` | | leaf 0: 0 | 0 (4 runs) | 0 (2 runs) |
| `8..13` | | leaf 1: 1 | 1 (2 runs) | 1 |
| `9..15` | | leaf 1: 0 | 0 (2 runs) | 0 |
| `0..15` | | leaves 0, 1: 0 | 0, 0; the pair has rank 0 | |
| `16..27` | | leaves 2, 3: `14 − (7 + 4) = 3` | 3, 3; the pair 3 | |
| `16..28` | | leaves 2, 3: 2 | 2, 2; the pair 2 | 2, 2; the pair 2 |
| `16..30` | | leaves 2, 3: 0 | 0, 0 | 0, 0 |
| `16..28` | 2 | leaf 3: `7 − 12 → 0` | 0; its digest is in the proof | 0; its digest is in the proof |
| `32..45` | 4, 5 | leaves 6, 7: `14 − 13 = 1` | 1, 1; the pair 1 | 1, 1; the pair 1 |
| seven of an octet far from 0 | | none | none; the eighth position of the octet has `t₀ = 15` | the same |
| none below 2,048 | 0, 1 (at KS also 2, 3) | none | none; positions `[0, 16)` (`[16, 32)`) of the first tree have `t₀ = 15` | the same |

In every run: `w = 0` on every leaf and set below 64 leaves, black box = criterion = law on every
leaf, every other closed leaf at 7. So **the structural family of the old study exists unchanged
at `a71b2fe4`**, at both profiles, and the fixed placement neither adds to it nor removes from
it. §2.3 confirms two of these lines against the real leaf hash.

### 4.4 Tight room at KS (MEASURED, `jobs-val-2.txt`)

Three forced patterns that fill the room of §3.3 at KS (2 runs each, real prover): 13 complete
quads of level-0 positions (`dim K_f = 72`), 6 complete octets and a quad (78), 27 complete
pairs (72). In all six runs every closed leaf has `t₁ = 7` (48,960 of 48,960), sibling pairs
have rank 14, and criterion and law agree. With the 13 quads, sets of 4 and 8 leaves have rank
26 and 50 in place of 28 and 56: the innermost layer has 53 dimensions, and `32 + g` rows, 13
quads and `n₂ = 6` values ask for `51 + g`. The family `clusters` shows the same (8 leaves: 55
with 8 complete quads or octets). So at KS a single leaf and a sibling pair have room in every
pattern, with margins 1 and 0, and larger sets do not. Nothing rests on it at KS (§3.5). JS2 has
at least 31 dimensions of room in the innermost layer (one run with 8 quads: 7, 14, 28, 56).

### 4.5 Coins on a leaf, and the folded message (MEASURED, no real prover)

The tapes with a coin over a closed leaf `y` of the first tree are made by hand (one binding
point with `z^16 = y`; one DEEP point of the first fold with `ζ^8 = y`; or both binding points
equal and all three DEEP points equal over `y`, which is `coinHits = 5`). They test the Lean
bound of the first tree (§2.4). For the second tree: single leaves keep the law's rank and
`w = 0` in all 22 runs. In the last, doubly degenerate, kind (probability below `2^-400`) plain
coverage still holds, but at KS `dim K_f` is 69, the test with the folded message leaks 3 (2 of
2 runs), and sets of 16 leaves move with the data (`w = 3`). With one coin over a leaf the folded
test does not leak (4 of 4 runs at KS). So the hypothesis (G0) of §3.5 is needed, and a Lean
version has to charge for coins in special position, as the first-tree lemma does through
`coinHits`.

## 5. Probabilities (COMPUTED from the law, `probabilities.py`)

Two independent uniform sets of distinct positions (`Transcript::positions`). For a block of
`size` leaves: the number of closed leaves is hypergeometric, and the law of `Σ_O min(7, m_O)`
over the `8·size` positions of its range is computed exactly from the generating polynomial of an
octet. The sum over blocks is a union bound; the largest block is a lower bound. Exact rational
arithmetic.

| | JS2 | KS |
| --- | --- | --- |
| `t₁ ≤ 1` somewhere: sum (largest block) | `2^-72.8` (`2^-73.9`) | `2^-37.0` (`2^-38.0`) |
| by block: `{0}`, `{1}`, `[2,4)`, `[4,8)`, `[8,16)` | `2^-73.9`, `2^-73.9`, `2^-77.1`, `2^-94.2`, — | `2^-39.1`, `2^-39.1`, `2^-38.0`, `2^-46.4`, `2^-72.2` |
| `t₁ = 0` somewhere: sum (largest block) | `2^-87.7` (`2^-89.0`) | `2^-44.6` (`2^-44.9`) |
| by block | `2^-89.0`, `2^-89.0`, `2^-89.9`, `2^-105.6`, — | `2^-48.3`, `2^-48.3`, `2^-44.9`, `2^-51.9`, `2^-76.5` |
| `t₁ ≤ 2` somewhere | `2^-58.6` | `2^-29.3` |
| `t₁ ≤ 6` somewhere | `2^-9.0` | `2^-3.3` |

At KS the block `[2, 4)` is the largest: one of the leaves 2, 3 opened and six positions in
`[16, 32)`. The blocks `{0}`, `{1}` alone are a rigorous lower bound (§3.4): `2^-72.9` at JS2
and `2^-38.1` at KS for `t₁ ≤ 1`.

Comparison with `drop-salts.md` (old layout, 2,048 pads, placement S): `2^-77.3` / `2^-92.9` at
its `2^17` member and `2^-36.4` / `2^-43.8` at its key switch. The family and the law are the
same; the numbers move with `q₀`, `q₁` and the tree sizes only.

The other three keys have the layout of JS2 and were **not run**. By the same law with the
Lean's numbers of positions and tree heights (COMPUTED, conditional on the law holding there):
OrchardRecovery `2^-72.5` / `2^-87.3`, SaplingRecovery `2^-71.7` / `2^-86.3`, JS5
`2^-78.6` / `2^-94.5`.

## 6. What is enough entropy

**What the first-tree argument consumes (read in the Lean of this directory; line numbers at
`ec590e98`).**

* `KeyPlainLeafLaw` (`KeyPlainRom.lean:212`): with nothing conditioned on, a plain leaf equals a
  given value with probability at most `δv`, and two different leaves are equal with probability
  at most `δp`; both `|F128|^-16` by `LeafRoom.leaf_value_prob_le`, `leaf_pair_prob_le`. Used
  for the freshness of the plain leaves in the cache (`plainLeaves_fail_prob_le`).
* `KeyPlainColumnGuess` (`KeyPlainRom.lean:245`, `PlainColumnGuess` in
  `FiatShamirPlainForget.lean:436`): for every law of a cache that reads only the view, within
  the query budget, the chance that the cache holds the leaf input of a closed column, on
  average over the draw, is at most `εg`. `key_plainColumnGuess_holds` proves it with
  `εg = budget · 2^h₁ · 2^(pins + deep₀ 0) · |F128|^-(2^(lanes₀−1))`, from
  `leaf_rank_novel_capstone` (rank `≥ 8 − hits` given the view) and the average over the hit
  coins. `columnGuess_small` then asks `2^h₁ · 2^e · |F|^-l ≤ 2^-256` per query
  (`h₁ + e + 256 ≤ 128 l`; here `e = pins + deep₀ 0 = 5`, `l = 8`).

**At level 1.**

* Unconditional law (PAPER): `δv = δp = |F|^-8`. Block 0 is a reserve block and `a(x)_0 = 1`, so
  the leaf takes every value on the pads; `a(x)_1 = x`, so two leaves differ on block 1 and their
  difference takes every value. `2^17 · 2^17 · |F|^-8 ≤ 2^-256` holds.
* Conditional guess: the same argument needs, per query,
  `E[ Σ_{x closed} |F|^-t₁(x) ] ≤ 2^-256` to keep the literal, i.e. **`t₁ ≥ 3` on every closed
  leaf** (`h₂ + e₁ + 256 ≤ 128 · 3` with `h₂ = 17`, `e₁` the DEEP points of level 1 that can fall
  on a leaf); **`t₁ ≥ 2` gives `2^h₂ / 2^256` per query, the size of the salt term** it replaces
  (the `/ |Salt|` terms of the salted bound), since a salt is two field elements.
* `t₁ = 7` (896 bits): far more than enough, `2^17 · 2^-896` per query.
* `t₁ = 1` (128 bits): **not** acceptable under this argument. A query hits with `2^-128`, so
  the `2^65` queries of the endpoints' budget (`2^64` before and `2^64` after the proof) give
  `2^-63` on the event. Weighted by the event that is `2^-135.8` an attempt at JS2 and `2^-100`
  at KS, and with the endpoints' `2^10` attempts `2^-125.8` and `2^-90`, against endpoints at
  `2^-149` and `2^-152` ([`drop-salts-lean.md`](drop-salts-lean.md)).
* `t₁ = 0`: the argument fails on the event (the random-digest simulator is wrong on a leaf the
  observer can compute): `2^-87.7` at JS2, `2^-44.6` at KS, unless the simulator computes that
  leaf or the event is rejected.

**Jointly.** Published sibling digests above the leaves are digests of digests; to test one,
every leaf under it must be queried, so the union bound over single leaves covers them. A closed
leaf whose sibling is opened has its own digest published; MEASURED, those siblings have rank 7
like all others (`sibling_min` in the records; only the law lowers it, for the pairs `(0, 1)` and
`(2, 3)`). Pairs have joint rank 14 and runs of 4 and 8 leaves 28 and 56 (MEASURED, both
profiles), so there is no cheaper joint guess. At JS2 large sets carry witness data (§3.5); that
is harmless only because every leaf in them keeps its own 7 dimensions.

**The requirement, stated precisely.** For the proof shape of the first tree: for every closed
leaf `x`, `t₁(x) ≥ 2` (less the coins on it), on every draw that the model's check accepts. `t₁`
is a statement about the pads alone (Lemma 3 of §3.1): the witness does not enter it, and `w(x)`
is not used by this argument (a leaf with `t₁ = 7` whose coset moves with the witness cannot be
tested). For hiding itself a weaker thing suffices: there is a set `R` of leaves with `w(R) = 0`
(jointly covered, so a simulator can produce them with the proof) and every other closed leaf has
`t₁ ≥ 2` given the proof and `R`. At KS `R` can be everything. At JS2 `R` must hold the leaves
the law lowers; there `w = 0` is an identity (§3.4), and measured joint ranks are additive (leaf 0
at rank 2 with leaves 1 to 3: `2 + 21 = 23`).

## 7. Remedies

| | What it does | Cost | Verdict |
| --- | --- | --- | --- |
| (a) keep the salt | nothing to prove at level 1; the Lean endpoints stand | 800 (JS2) / 1,024 (KS) bytes a proof; two of the four BLAKE2s compressions of a leaf of the second tree (the derivation of the salt, and a third block for 160 bytes in place of 128): `2 · 2^17` at JS2, `2 · 2^13` at KS (`drop-salts.md` §8; arithmetic, not re-measured at `a71b2fe4`) | safe today; the only option with a theorem |
| (b) position rule | rejects the structural patterns: some block with a closed leaf and `7u − Σ_O min(7, m_O) ≤ 1` | fires with probability `2^-72.8` (JS2), `2^-37.0` (KS); `q₀ + q₁` comparisons | COMPUTED from the law; removes the family, not the conjecture at JS2 |
| (c) a pad for every cell (`m₁ = F′`) | the Proposition of §3.5 at every key: no entropy argument, no positions hypothesis | `8 (F′ − 24)` copied pads: about 3,360 pad words at JS2 against 3,072, growing with the key ([`exact-coverage.md`](exact-coverage.md) §7) | PAPER; KS is the MEASURED instance. Does not change `t₁` on the family, which then does not matter |
| (c′) other placements, more dedicated pads | cannot raise `t₁` on the family: the dependency is an identity of the two codes on the whole message (§3.4) | | PAPER |
| (d) salt only the leaves below 32 (JS2) or 64 (KS) | removes the family: `t₁ ≤ 1` needs `7u − 1 ≤ q₀`, so at most 4 (JS2) or 7 (KS) closed leaves in the block, and a block has at most `q₁` opened ones (PAPER, from the law) | a salt in the proof only when such a leaf is opened: the proof length varies; two leaf formats in one tree | argued; does not touch the conjecture at JS2 |
| (e) a simulator that computes the leaves the proof determines | no rule needed; pays `2^-63` on the `t₁ = 1` event only (`2^-135.8` an attempt at JS2) | proof effort; at KS §8.1 is this simulator for every leaf | argued (`drop-salts.md` §6) |

*(Added with §8.1.)* Rows (c) and (e) rest on §3.5 and §8.1. What is proved there is coverage
and hiding in the interactive model. For the hashed protocol each of them still needs the
random-oracle game without salts on the second tree, with its missing step on the second root
(§8.1). Until that is written, (a) remains the only option with a theorem for the protocol, as
its row says.

On (b): the rule is a public function of the two position sets.

* **In the Lean** the model has a public check and a retry loop, while the Rust at `a71b2fe4`
  makes one attempt and checks nothing; the release theorems pay the probability that the check
  fails. Adding the rule to the model's check costs `2^-72.8` there at JS2, far below the
  `101 / 10^6` that the JS2 one-attempt bound pays for the pruned check
  ([PLAN](../PLAN.md)). **At KS it would be the largest term**: the release bound against the
  exact check is `2 / 10^30 + 2 / 2^152`
  (`keySwitchKey_release_exact_lanePads_finite_security`, `Check/KeySwitchFree.lean`), and
  `2^-37.0 ≈ 7 / 10^12`. So at KS the rule is the wrong tool and §8.1 the right one, once its
  random-oracle game is written *(added with §8.1: it is not)*. No change of the Rust either
  way.
* **In the Rust**, to enforce it: the verifier rejects a proof whose positions break the rule,
  and the prover, which already searches a nonce before each level's positions
  (`transcript.work(policy.query_work, Work::Query)`), continues that search past a nonce whose
  positions break it. No new loop and no change of the proof format. The rule reads both sets,
  so it is tested when the level-1 positions are drawn; if the level-0 positions already hold the
  pattern, the level-1 search must hit one leaf (`q₁ / N₁` a try: about `2^8` tries at KS,
  `2^12.4` at JS2), which happens with probability `2^-37` or less. A level-0-only rule ("fewer
  than 6 opened positions in each of `[0, 8)`, `[8, 16)`, `[16, 32)`, `[32, 64)`") fires with
  probability `2^-24.3` at KS and `2^-58.9` at JS2 (COMPUTED, hypergeometric) and still leaves
  the blocks from `[8, 16)` on to a test on both sets.
* It is exactly as good as the law. The law's upper bounds are identities; that nothing else is
  low is measured (§4).

## 8. What a Lean proof would need

Two statements, for two kinds of key. The first is in the library up to the random-oracle game
(§8.1). The second is not written.

### 8.1 Keys with a pad for every cell (`laneEnd = finalWords`: KS, and any key under remedy (c))

Lean paths are relative to `PQZcash/Hinoki/ZK/`. Everything marked LIBRARY takes any placement
`S` with `S.blockBlocks = 0` and any geometry, so it also holds for a member with 16 lanes at
level 1 (`whatIfPayment2_foldedCoverageRare`). Except for the bound on the first tree, nothing
here applies to a block-pad key.

**The lemma (LIBRARY).** `LanePads.coversS_folded_of_forced` (`FoldedCover.lean`):

> For a placement `S` with `S.blockBlocks = 0`, coins `κ` with `∏ k, κ.x₀ k ≠ 0`, weights
> `ℓ′ = D.extend ℓ`, and the level-0 condition
> `rowSpace κ ℓ′ ⊓ (cubeWords S ⊓ ker (fold₀ κ)).dualAnnihilator`
> `≤ range (fold₀ κ).dualMap ⊔ span {ℓ′}`:
> `Covers ℓ D.E (P S) (((J κ).prod (Lmap κ ℓ′)).prod (fold₀ κ))`.

It is one proof with the earlier theorem. `LanePads.coversS_lanePads_of_forced_with`
(`LanePadsCover.lean`) peels in two stages for the view with `X ∘ fold₀ κ` added, for any
linear map `X` of the folded message; the first stage peels with `cubeWords S ⊓ ker (X ∘ fold₀ κ)`.
`coversS_lanePads_of_forced` is the case `X = 0`, with its statement unchanged, and the lemma
above is the case `X = id`. `LanePads.exists_pads_folded` is the Proposition of §3.5 word for
word: for every data change with claim zero there is a pad change with the same pins, the same
later disclosures and the same folded message.

**The general-position condition (G0) (LIBRARY).** In rank form it is the level-0 condition
above, `LayoutS.Level0ForcedRel` (`GoodS.lean`). It needs no new condition on the coins:
`LayoutS.level0ForcedRel_of_h` proves it from the four public predicates `H0'`, `H1`, `H2`,
`H3` that coverage without the folded message already used, because `Level0.forced`
(`Level0.lean`) was stated from the start for the cube tables that fold to zero. So
`LanePads.coversS_folded` has the hypothesis `LanePads.GoodS₀` and nothing else.
`Level0ForcedRel` implies the older `Level0Forced` (`Level0ForcedRel.level0Forced`), and
`level0Forced_of_h` is now proved that way, with its statement unchanged: there is one proof
of the level-0 step. The converse is still not proved and is not needed.

*Its probability.* `Recovery.foldedCoverageRare_lanePads` (`Check/FoldedCover.lean`): for every
weight functional, all binding points outside `HeaderBad`, and **every** pair of sets of opened
positions, folded coverage fails with probability at most `level₀Bound G` over the uniform
field coins. At KS, `Release.keySwitch_foldedCoverageRare`:
`57 / 2^128 + 30 · 6784 / 2^128`, the numeral of `keySwitch_exactCoverageRare`. The folded
message costs nothing. The tape of §4.5 that leaks 3 has two equal binding points, which is in
`HeaderBad`, so the statement does not speak of it. That `level₀Check` fails on it follows from
the theorem if the measurement is right; it was not run.

**Hiding with the folded message in the view (LIBRARY, interactive model).**
`FoldedHiding.lean` adds the folded message to the later disclosures of the opening layout
(`CompactS.foldedLayout`). When the check implies folded coverage, the view of an attempt that
shows the later rows and the folded message has the law of the simulator
(`placementS_folded_late_checked_hvzk_capstone`, and for any step list
`StepList.folded_successOnly_hvzk_capstone`). The simulator is the existing one: dummy data,
pads corrected to the pins, and it opens the folded message of its dummy word. For
`S.blockBlocks = 0` the coverage premise is a theorem, for two checks.

*Which check an attempt runs.* A hiding theorem with retries is about the prover that retries
on the check in its statement. There are two families, and they are about two provers:

* `CompactS.level₀CheckOf`, the test `LanePads.level₀Check` of the coins of level 0. This is
  **not** the check of the existing hiding theorems. Its failure bound is the numeral above and
  excepts no pattern of opened positions. Theorems: `StepList.lanePads_folded_successOnly_…`,
  `lanePads_bare_lateChecked_…`, `lanePads_bare_successOnly_hvzk_capstone`, and at KS
  `Recovery.keySwitch_folded_successOnly_…`, `keySwitch_bare_lateChecked_…`,
  `keySwitch_bare_successOnly_hvzk_capstone`.
* `CompactS.checkOf`, the pruned test `Prune.goodCheckPruned`: the check of
  `successOnly_checked_hvzk_capstone` and of `keySwitch_successOnly_checked_hvzk_capstone`. It
  implies the test of level 0 (`LanePads.level₀Check_of_goodCheckPruned`), so the same coverage
  applies. Theorems: the same six names with `_checked` before `_hvzk_capstone`. The numeral
  above is not a bound for this check: the bound that the library has for it at KS has the term
  `13 / 50` for the positions (`Prune.keySwitch_goodCheckPruned_fail_pins_struct_prob_le`).

**The second tree in the clear (LIBRARY, interactive model).** `CompactS.bareOut K` maps the
later rows and the folded message to the later rows and the column `K.column₁ mid j` at every
position `j` of the second tree, opened or not: the whole input of leaf `j` when the tree is
hashed without a salt. `StepList.lanePads_bare_lateChecked_hvzk_capstone` (the whole view of
one attempt) and `StepList.lanePads_bare_successOnly_hvzk_capstone` (what the retrying prover
publishes) say that this view has the law of a simulator without witness, which computes the
columns from its simulated folded message; these two retry on the test of level 0, and the
`_checked` variants on the pruned check. At KS, for the Recovery step list and
`keySwitchLayout` (`FoldedKeySwitch.lean`):
`Recovery.keySwitch_bare_successOnly_checked_hvzk_capstone` has the check, the layout and the
named assumptions (`hwords`, `H`, `hall`) of `keySwitch_successOnly_checked_hvzk_capstone`, so
it is about the prover of that theorem; `Recovery.keySwitch_bare_successOnly_hvzk_capstone`
has the same assumptions and the test of level 0 as its check, so it is about a prover that
retries on that test. No salt of the second tree occurs in these statements. At fixed coins,
`LanePads.bareColumns_law_eq` and `Release.keySwitch_bareColumns_law_ne_prob_le` say the same
of the joint law of the pins, the later disclosures and all columns, with the numeral above.

**The first tree given the folded message (LIBRARY).** `FoldedLeaf.lean`:
`LeafRank.leaf_rank_novel_capstone` was already stated for every `A` with
`ker (view κ ℓ′) ⊓ ker (fold₀ κ) ≤ ker A`, and the view with the folded message is such an `A`
(`ker_inf_ker_le_ker_foldedView`). So a closed column of the first tree keeps rank
`8 − hits` given the view and the whole folded message (`keySwitch_leaf_folded_rank_capstone`),
and a guess of it from the pins, the later rows and every column of the second tree is right
with probability at most `|F128| ^ -(8 − j)` (`LeafRoom.leaf_bare_guess_prob_le`,
`keySwitch_leaf_bare_guess_prob_le`). This part needs `LeafRoom` only and holds with block
pads too.

**Entropy of one column, with nothing conditioned on (LIBRARY).** The pads reach every folded
message (`LanePads.fold₀_comp_P_surjective`), so a column of the second tree is uniform:
it has a fixed value, and two columns are equal, with probability at most
`|B| ^ -(2 ^ lanes₁)` (`bareColumn_value_prob_le`, `bareColumn_pair_prob_le`; `|F128| ^ -8` at
KS). The two take a premise on the column code: it reads something at the position (`hj`), and
it reads different functionals at the two positions (`hjj`). Both hold for the column code of
the decoder (`RustDecoder.rustCode_ev₁_ne_zero`, with one final word;
`rustCode_ev₁_injective`, with two final words and a tree of at most `2^128` positions), so at
KS the bounds for that code have no premise on the code left
(`Release.keySwitch_rustColumn_value_prob_le`, `keySwitch_rustColumn_pair_prob_le`). This is
the bound for an attempt of which nothing is shown, for fold challenges of level 0 that are
fixed and nonzero. It is not `t₁` of §1, which is given the view.

**What is not in Lean: the game (iii).** No game hashes the second tree without salts. The
theorems above are about the interactive model, where the coins of the opening are drawn and
not hashed from the transcript, and the view holds columns, not digests. The proposed game
(`keyBareRealGame`; it does not exist) hashes the second tree as the first is hashed today
(`LeavesPlain.lean`), with a simulator that hashes the columns of its simulated folded message.
What it needs, by the files of the present proof for the first tree without salts (about
13,900 lines in all, of which the parts named would change):

1. *The attempt and the game.* `FiatShamirPlain.lean` (428 lines) runs the second and third
   stages through the salted machinery of `LeavesOpen.lean` (1,589) and `FiatShamirOpen*.lean`
   (2,397), which delay the salted leaves and program the transcript oracle. With no salted
   column these stages need a plain counterpart: the leaf queries of the second tree become
   ordinary queries, as those of the first tree are in `plainChoose₁`.
2. *The second root cannot be guessed.* Programming the coins after the second commitment needs
   that the transcript input that holds the second root is new. Today the salts give it.
   Without salts it is a statement about the entropy of the folded message. It is stated below
   ("The missing step") and it is open; `FiatShamirPlainRoot.lean` (745) does the analogue for
   the first root.
3. *Leaf inputs that a query must not hit.* The generic bound takes, for the first tree, the
   chance `δv` that a column has a fixed value and the chance `δp` that two columns are equal,
   both with nothing conditioned on; `key_plainLeafLaw` (`PlainColumnKeys.lean`, 835) gets them
   from `leaf_value_prob_le` and `leaf_pair_prob_le`, and `FiatShamirPlainForget.lean` (1,009)
   uses them. For the second tree the two bounds are `bareColumn_value_prob_le` and
   `bareColumn_pair_prob_le` (LIBRARY), with `hj`, `hjj` discharged for the code of the decoder.
   They are for fixed fold challenges, which is not yet the form that the game takes (below).
4. *The published attempt.* No guess bound: the simulator's columns have the law of the
   prover's, jointly with the view, by `lanePads_bare_lateChecked_hvzk_capstone`. The guess
   bound of the first tree must be the one given the second tree, `leaf_bare_guess_prob_le`
   (LIBRARY), in place of `key_plainColumnGuess_holds` (`PlainColumnKeys.lean`).
5. *Instances and numerals.* `Blake2sPlainBound.lean` (262), `RecoveryPlainRom.lean` (314),
   `KeyPlainRom.lean` (762) and the KS part of `KeyOpeningRomPlain.lean` (1,935), then the
   release theorems of `Check/KeySwitchFree.lean`. In `keyPlainBound` the term
   `blake2sPlainSeedBound h₂ c q₁ q₃` (the seed of the salts, `plainSeedInput`,
   `plainSaltExpand`; `FiatShamirPlainSeed.lean`, 230) goes away, and the terms of the salted
   leaves over `|Digest|` are replaced by terms of the two column bounds.

No `PlainColumnGuess` for the second tree and no position rule is needed on this route. The
route of the first tree, closed leaves replaced by random digests, is not available: it needs
`t₁ ≥ 2` given the view on every closed leaf, which fails on the structural family (§0).

**The missing step: the second root is hard to find before it is sent (OPEN).** Nothing in
this paragraph is proved, on paper or in Lean. It states what step 2 asks for, so that it can
be attempted. The terms are those of the game without salts on the first tree
(`FiatShamirPlain.lean`, `FiatShamirPlainRun.lean`, `FiatShamirPlainRoot.lean`), read from
their statements; the counterpart for the second tree does not exist.

*Where it is used.* The proof compares an attempt with one in which every query of the attempt
to the transcript oracle and to the leaf oracle is programmed (`fsPlainHybrid`). Programming
fails when the input is already a key of the cache. Every coin drawn after the second
commitment is the answer at a transcript input that holds the second root `R₁`. With an
unsalted second tree, `R₁` is the root over the leaf inputs `K.column₁ mid j`, for all
positions `j`, of the folded message `mid = fold₀ κ (D.E d + P S p)`. Only the fold challenges
`κ.x₀` of level 0 enter `fold₀ κ`.

*To whom, and given what.* The experiment of these games has two phases (`twoPhase`,
`Program.lean`): the observer queries the oracles, then the prover runs, then the observer
sees the published proof and queries again. So the cache that an attempt meets is fixed before
its pads are drawn: it holds the observer's first queries and the entries of earlier attempts
of the loop, whose states are independent. The observer does not see the first root or the
fold challenges before the second root exists. What can make programming fail is therefore a
coincidence with a fixed cache and with what the attempt itself has asked so far, which is the
first root `R₀`, the leaf inputs of the first tree, and the transcript inputs up to the one
that gives `x₀`. All of these are functions of the same pads.

*The statement (A), in the form of `PlainPassFail`.* For every cache `L` within the budget, on
average over the state of the attempt (data fixed, pads uniform), its tapes and the fresh
digests, the following has probability at most `ε₂`:

* (a) a leaf input of the second tree is a key of the cache when the attempt hashes it, where
  the cache is `L` with the entries that this attempt has added, or two positions of the second
  tree have the same leaf input;
* (b) or, when (a) does not happen, so that the leaf digests of the second tree are uniform and
  independent of the cache, the transcript input that holds `R₁` is a key of the cache.

`ε₂` should be of the size of what it replaces: with salts, the term
`(m₂ · (q ℓ + m₁) + C(m₂, 2)) / |Salt|` of `plainPass_fail_avg_le` and the seed term
`blake2sPlainSeedBound`. The same event for a failed attempt, against the cache of the
observer's second phase, is the counterpart of `PlainJunkGuess`: the entries of a failed
attempt stay in the oracle, and the observer must not find them.

*The statement (B), if the observer is adaptive inside one proof.* In an experiment where the
observer sees `R₀`, the messages between the two commitments and `x₀`, and may query before
the second root is sent, (A) is not enough. What is needed then is a bound given a view: no
function of that view and of the observer's cache names a leaf input of the second tree, or
`R₁`, except with probability `ε₂`. The games of this directory do not need (B).

*What the model provides (LIBRARY).* For a placement with `S.blockBlocks = 0`, fixed `x₀` with
`∏ x₀ ≠ 0`, fixed data and uniform pads:

* the pads reach every folded message (`LanePads.fold₀_comp_P_surjective`): all
  `2 ^ lanes₁ · F′` cells, `8 · 53 = 424` field elements at KS;
* a leaf input of the second tree is a given value with probability at most
  `|B| ^ -(2 ^ lanes₁)`, and two positions have the same input with at most that probability
  (`bareColumn_value_prob_le`, `bareColumn_pair_prob_le`). At KS, for the code of the decoder,
  `|F128| ^ -8 = 2^-1024` with no premise on the code
  (`Release.keySwitch_rustColumn_value_prob_le`, `keySwitch_rustColumn_pair_prob_le`).

These are the shapes `hv` and `hp` that `plainLeaves_fail_prob_le` (`LeavesPlain.lean`) takes
for the first tree, where they give `m · k · δv + C(m, 2) · δp` for `m` leaves and a cache with
`k` leaf entries. Nothing conditioned on is the right form for (A), because the cache is fixed
before the pads.

*What is not provided: the gap between these bounds and (A).* None of these is written.

1. *The fold challenges are not fixed.* `x₀` is the answer at a transcript input that holds
   `R₀`, a function of the pads. The column bounds need `x₀` independent of the pads. That is
   so once that input is programmed, which is the step on the first root that the library has;
   the column bounds must then be used on average over the tape, and the event `∏ x₀ = 0`, of
   probability at most `lanes₀ / |B|`, charged.
2. *The cache is not fixed.* In (a) it holds the leaf entries of the first tree of the same
   attempt, whose keys are functions of the same pads. It is needed that a leaf input of the
   second tree is not a leaf input of the first tree: by the two encodings, if their ranges are
   disjoint, or by a bound.
3. *Inputs that depend on the tape.* `plainLeaves_fail_prob_le` takes leaf inputs that are
   functions of the state alone. Here they are functions of the state and of `x₀`. A form on
   average over the draw is needed.
4. *The columns of the prover.* `ColumnCode.column₁` must be identified with the rows that the
   hashed prover of the key puts in its second tree, as `PlainColumnKeys.lean` does for the
   first tree (`key_plainLeafLaw`).
5. *The root on fresh digests.* For (b): the root of the second tree on uniform digests is a
   given value with probability at most some `ρ₂`, the hypothesis `hroot` of
   `plainPass_fail_avg_le` for the second tree, and then the bound `q τ · ρ₂`.
6. *For (B) only.* A bound given `R₀`, the messages between the commitments and `x₀`. Its
   linear part is the rank of a column of the folded message on the pad changes that keep the
   values sent before the second commitment. The library has no such statement: the bounds
   above condition on nothing, and coverage says that the law does not depend on the data, not
   that it has entropy. The measured `K_f = 72` (top table) is the dimension that the folded
   message keeps given every sent value of a whole proof, and is MEASURED only. `R₀` is a hash
   of the pads and would have to be handled as the closed columns of the first tree are.

**Open.** No independence statement on curves. The missing step above is open. The size of
step (iii) is the rest of the cost; beyond the steps listed no mathematical obstacle was found,
and none was ruled out.

### 8.2 Keys with block pads (`laneEnd < finalWords`: JS2 and the other three)

> **Conjecture (rank of a closed column of level 1).** `β = beta128`, `S` a placement of the
> family with `m₁ = laneEnd / 2^lanes₁` blocks before the block pads, coins
> `κ = novelCoins β raw` with `x_0 x_1 x_2 x_3 ≠ 0`, weights `ℓ′ = D.extend ℓ`. Let `x` be a
> position of the second tree with
> (i) `x` not opened;
> (ii) **(positions only)** on the first `m₁` final words, `a(x)` is not in the span of the
> `a(x_i)` of the opened positions of level 1 and the `c(o)` of the opened octets of level 0;
> (iii) the field coins outside an exceptional set `Bad(x)` of small probability (the `r` further
> values in general position, (G1⁺); `hits₁` (proposed) counts the DEEP points of level 1 on
> `x`).
> Then for every `A` with `ker (view κ ℓ′) ≤ ker A`:
> `2^lanes₁ − 1 ≤ hits₁ raw x + finrank ((ker (A ∘ P S)).map (column₁At β x ∘ fold₀ κ ∘ P S))`,
> where `column₁At β x` (proposed; it does not exist) is the column of the second code at `x`.
> **Conjecture (positions).** (ii) fails only for `x` in a block of the law with an opened
> position of level 0 in its range. A form that suffices for the salt term: `2 ≤ …` for every
> closed `x` on every draw accepted by the check with the position rule.

The first statement is Lemma 3 with (ii) as the necessary condition of §3.3; its content is
(iii). The second is the open one.

* **Carries over.** The fibre lemma and its staged form (`staged_guess_prob_le`), the
  identification of the view (`roundsProver_view_staged_capstone`), the average over hit coins,
  `plainColumnGuess_of_view` (a cache that reads only the view), the plain-leaf plumbing
  (`LeavesPlain.lean`, `FiatShamirPlain*.lean`) with the second tree as a second plain tree, and
  the unconditional laws (`δv = δp = |F|^-8`, a one-line analogue of `leaf_value_prob_le`: block
  0 is a cube block).
* **New and open: an independence statement on two curves.** The level-0 lemma builds its pad
  directions `τ ⊗ b` inside the cube, where the weights vanish, and `b` only has to vanish at
  `q₀ + pins + deep₀ + 1 ≤ 80` points of **one** curve (`exists_cube_interpolant`). At level 1:
  1. the cube has 10 coefficients a lane, fewer than `q₁`, so the directions must use the
     lane-padded blocks, where the weights do not vanish: the sumcheck values of both levels
     become conditions, and the statement cannot hold for every `ℓ′` by the level-0 argument (it
     needs the weights in general position, or the route through `Covers` below);
  2. `b ∈ F^88` has to vanish on the `q₁` opened `a(x_i)` **and** on the opened octets' `c(o)`
     and be 1 on `a(x)`: `a(x) ∉ span{a(x_i), c(o)}` on the first 88 coordinates. This is the
     two-curve statement of [`exact-coverage.md`](exact-coverage.md) §4.3 with `q₁ + 1` points,
     of the kind of `CoinFreeIndepPruned`: it is a statement about the basis (the two curves
     differ, [`cantor.md`](cantor.md) §2), is false inside the law, and has no proof. For a basis
     equal to its own twist it would be a Vandermonde statement
     ([`exact-coverage.md`](exact-coverage.md) §7).

  The alternative route is Lemma B of `drop-salts.md` §5.2: `t₁(x)` from `Prune.coversSPruned`
  at `q₁ + 1` rows. It needs the pruned predicate at the positions with `x` added **for every
  closed `x`**, which is the same independence statement; the proved bounds on the predicate
  (about `10^-4` a draw) cannot be summed over `2^17` leaves.
* **The game.** `keyPlainRealGame` would hash both trees plain. Either the model's check gains
  the position rule (its failure probability enters the exhaustion and release bounds), or the
  simulator computes the leaves that the view determines. A second `PlainColumnGuess` for the
  second tree with `εg = budget · 2^h₂ · 2^hits · |F128|^-2` or better.

## 9. Caveats, and what was cut short

* **Nothing here is machine-checked.** The statements marked PAPER are arguments in this note;
  the ones marked MEASURED are counts on the patterns that were run. *(Added with §8.1: the
  Proposition of §3.5 and its consequences in the interactive model are now in the library.
  Nothing about the hashed protocol without these salts is.)*
* **JS2 rests on a conjecture.** Off the structural family, `t₁ = 7` and `w = 0` are measured
  (every closed leaf of 267 openings in the black box, 35 million leaves, and of 2,620 patterns
  by the criterion, 343 million), not proved. A pattern with a dependency that does not extend
  would give a closed leaf of low rank that carries witness data; sampling bounds its rate only
  by `3 / N`.
* **The hiding at JS2 is computational.** The second tree as a whole is a function of 386 pad
  dimensions and the witness. What hides the witness is that each leaf input has at least 7 field
  elements of min-entropy and is only seen through a hash modelled as a random oracle. At KS
  nothing of that kind is used for the closed leaves given the view. *(Added with §8.1.)* The
  hashed protocol at KS still needs one entropy statement in the random-oracle model: the
  second root must be hard to find before it is sent (§8.1, "The missing step"). It is open.
* **The law is measured as an equality.** Its upper bounds are identities. The probabilities of
  §5 are exact for the law; only the part of the blocks `{0}` and `{1}` is a proved lower bound
  for the truth, and nothing here is a proved upper bound.
* **General draws.** As in [`exact-coverage.md`](exact-coverage.md) §8: the exceptional set of
  field challenges is proper and algebraic for every pattern that was run; its probability is not
  computed. The claim's weights are those of `PackedWeights::for_test` (the production shape,
  random point). A level-1 statement for all weights is not available by the level-0 argument
  (§8.2).
* **KS for all patterns is a paper proof** (§3.5), checked on the patterns that were run.
  *(Added with §8.1: now a theorem, `LanePads.coversS_folded`, for coins that pass the test of
  level 0. It is a statement about fixed coins, and through `FoldedHiding.lean` about the
  interactive model. It does not say that the salt can be removed from the hashed protocol.)*
* **`w` is measured through 16 random probes**: a data dependence is missed with probability
  about `2^-128`, and values above 16 show as 16. `t₀` is a lower bound from 24 random kernel
  vectors.
* **The pads are taken uniform.** The Rust expands them from a seed; as for the first tree, a
  statement about the Rust's pads needs a term for that.
* Only JS2 and KS were run. OrchardRecovery, SaplingRecovery and JS5 have the layout of JS2.
* The hashing and byte costs of the salt were not re-measured at `a71b2fe4`.
* **Cut short:**
  * Black box: 638 runs at the production pads (JS2 267, KS 371), of them 128 honest or uniform
    at JS2 and 206 at KS; the exact-coverage study has 4,041. A JS2 run costs 30 to 60 s.
  * In a black-box run every closed leaf of the second tree gets the certified lower bound (7 is
    exact), but the exact rank and `w(x)` are computed only for the leaves below the bound, the
    targets and a sample of 64 (about 115,000 leaves in all). For the other leaves `w(x) = 0`
    rests on the criterion: no dependency that does not extend, for any closed leaf of the 2,620
    JS2 patterns of §4.2.
  * Positions only: 5,160 patterns at the production pads (the chunks were cut after timing:
    2.5 s a pattern at KS, 1 s at JS2). No saturation runs (more opened positions than the
    profile has) for the statement with `q₁ + 1` points.
  * Coins: only coins over a leaf of the first tree, on hand-made tapes without the real prover.
    A DEEP point of level 1 over a closed leaf of the second tree was not run.
  * Remedy (c) was not built: a paper argument, KS as its instance, and the criterion with
    `m₁ = F′` on 360 patterns.
  * No Lean was written *(added with §8.1: for the study as it stood; see §8.1 for what was
    written since)*. The three other keys were not run.
  * Compute: about 75 minutes of 8 single-threaded workers (validation 10, black box 41,
    positions 19, second validation 3), on a machine that was also busy with other work.

## 10. Reproduce

A local research branch `research/second-tree-salt` of `zakura-core/common` on `a71b2fe4`, not
published: commits `484aae010` and `bf850fcd7` on top of `research/exact-cover` `91e31e561`,
itself five commits on `a71b2fe4` (the harness of [`exact-coverage.md`](exact-coverage.md) §9).
Files:

* `crates/hinoki/src/pcs/beep/salt2.rs`: the tests (test-only module; `exact_cover.rs` only had
  items made visible to it).
* `crates/hinoki/docs/research/second-tree-salt/`: `run.sh`, the job lists `jobs-*.txt`,
  `tables.py`, `probabilities.py`, and the records `results/*.jsonl` (one JSON line a run, with
  the opened positions), `results/confirm-*.txt` (the output of §2.3), `results/tables-*.md`
  (every table per family), `results/probabilities.txt` (§5, per block, also for `t₁ ≤ 5` and
  for the three keys not run). These are kept with the harness and are not tracked here.

```sh
RUSTFLAGS="-C target-cpu=native" cargo test -p zakura-hinoki --lib --release --no-run
BIN=target/release/deps/hinoki-<hash>
export RAYON_NUM_THREADS=1

$BIN --ignored --nocapture salt2_structure        # §2.1
# black box: one record a pattern; asserts 0 mismatches with the real prover and commitment
EC_PROFILE=js2|ks EC_FAMILY=<family>|force EC_PADS=full|tie:a:b EC_SEED=1 EC_FIRST=0 EC_COUNT=5 \
  [EC_HONEST=1] [S2_FORCE0=0,1,2,3,4,5,6 S2_FORCE1=… S2_LO0=… S2_LO1=…] [S2_FOLDED=1] \
  [S2_HIT=pin|deep|both] EC_OUT=out.jsonl $BIN --ignored salt2_run
# positions only: EC_COUNT chunks of EC_CHUNK patterns, every closed leaf of the second tree
# (S2_FREE=all: the criterion for a pad at every cell of every block)
EC_PROFILE=js2 EC_FAMILY=uniform EC_FIRST=0 EC_COUNT=1 EC_CHUNK=100 [S2_FREE=all] \
  EC_OUT=out.jsonl $BIN --ignored salt2_positions
# a closed leaf of rank zero against the real prover and the real leaf hash (§2.3)
EC_PROFILE=ks EC_FAMILY=force S2_FORCE0=0,1,2,3,4,5,6 $BIN --ignored --nocapture salt2_confirm
EC_PROFILE=js2 EC_FAMILY=low:25:6:0:9 EC_PADS=tie:25:64 $BIN --ignored --nocapture salt2_confirm
```

In `crates/hinoki/docs/research/second-tree-salt/`: `./run.sh bb jobs-bb-1.txt
results/bb-1.jsonl 8` (also `jobs-val-1.txt`, `jobs-val-2.txt`), `./run.sh pos jobs-pos-1.txt
results/pos-1.jsonl 8`, `python3 tables.py bb results/bb-1.jsonl`, `python3 tables.py short
results/val-1.jsonl results/bb-1.jsonl results/val-2.jsonl`, `python3 tables.py pos
results/pos-1.jsonl`, `python3 probabilities.py`. Seed 1 throughout; the stream of a pattern is
seeded by the seed, the index and a hash of profile, family and pads, so any record can be
recomputed (two records of `bb-1` were recomputed with the final binary: identical but for the
timings). Families are those of [`exact-coverage.md`](exact-coverage.md) §9, plus `force`: the
listed positions, completed with uniform positions from `S2_LO1` (default 256) and `8 · S2_LO1`
on.

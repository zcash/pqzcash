# A basis equal to its own twist: what it would buy for completeness

Written 2026-12-25. Status of this note: **evidence for the decision "Cantor basis: deferred"**
(the working plan, decision 3). It changes no design, no existing Lean file and no Rust. The Lean it
refers to is in two new modules that nothing imports:

* `PQZcash/Hinoki/ZK/CoinFreeCantor.lean` (namespace `PQZcash.Hinoki.ZK.CoinFreeCantor`)
* `PQZcash/Hinoki/ZK/CoinFreeCantorExists.lean` (same namespace)

Census lines: `cantor-census.draft`. Working log: `coinfree.draft`
§15–§17. Both are working drafts, not in this PR. Status words: **PROVED** (in Lean, axioms `propext`, `Classical.choice`,
`Quot.sound`), **ON PAPER** (argument written here, not in Lean), **CHECKED** (numerical,
scratch scripts, not in the tree), **CONJECTURE**.

## 1. Summary

* The one unproved statement of the completeness analysis, `CoinFreeIndepPruned beta128
  recoveryS (2^17) (2^16) 5`, stays unproved for the basis `β_b = X^b` of the code. A proof
  that uses only structure independent of the field modulus is impossible: the same statement
  is false for another irreducible modulus of degree 128 (§2, CHECKED). What is proved for
  `beta128` is the bound `687/10^6` on the set of bad positions (`PruneStruct.lean`).
* For a basis equal to its own twist the statement is true with no exceptional set, for every
  geometry and placement, by a Vandermonde argument (§3, PROVED). The pruned check then fails
  only on the field coins: `(74 + 57·2^15 + 155822)/2^128 ≈ 2^-107` at the 2^15 Recovery
  geometry (PROVED). This is the pruned check alone; the designed check also rejects zero
  coins, which adds `85/2^128` (review 7, N1).
* `F128` has such a basis, of length 128 (§4, PROVED).
* Privacy does not depend on the basis: the hiding theorems use the definition `beta128` as
  the parameter of the decoder and no lemma about it (§6, CHECKED by a walk of the constants
  the theorems use).
* The cost is a protocol change: a new evaluation domain, hence new commitments, keys and
  fixtures (§7).
* The production keys are now at `packed_log` 16 and 17 (`notes/rust-drift.md` §0). The
  self-twisted theorem is stated for a general geometry, and its hypotheses at those numbers
  are worked out in §5. The `beta128` analysis (`structLow`, `extraWide`, Tier 2) is specific
  to 28/37/80 and would have to be redone there.

## 2. Why the statement does not yield for `β_b = X^b`

Notation: `a(x) = (X_i(x))_{i<80}` for an opened position `x` of level 1, `c(t) =
(X_{8i}(y))_{i<80}` for an opened position `y` of level 0 with octet `t`; `c(t)` is the column of
the twisted basis `β'_b = Ŝ_3(β_{3+b})` at `t`.

What was found (all CHECKED with pure Python arithmetic in `GF(2)[X]` and `GF(2^128)`;
details in `coinfree.draft` §15):

1. For `β_b = X^b` the normalizers are the Carlitz factorials, and `Ŝ_b² + Ŝ_b = c_b Ŝ_{b+1}`
   with `c_b = X^(2^(b+1)) + X`. The twisted basis has the constants `c_{b+3}` in place of
   `c_b`. The basis is its own twist exactly when `c_b = c_{b+3}`, which fails for every `b`
   tested (`b ≤ 11`).
2. The operator from the novel basis to the twisted novel basis keeps bit 0 of the index and
   is otherwise a dense lower triangle. It is not a substitution, and the mixed matrix
   `[a(R) | c(O)]` is not a Vandermonde or Moore matrix in any coordinates found.
3. Degree counting forces a dependence only inside `extraWide 5` (ON PAPER, for the three
   rounds). So there is no counterexample by dimension.
4. Outside `extraWide 5` the statement is a statement about the modulus. Let `Θ_k` be the
   matrix of the values `c(t)` of block `k` in the basis of the columns `a(x)` of block `k`. Its
   entries, lifted to `GF(2)[X]`, are nonzero and have no irreducible factor of degree 128
   for `k ≤ 4`, so "all columns but one of a block, and one value" is independent for every
   modulus. Its 2×2 minors are not: the minor of `Θ_4` at octets `(19, 20)`, columns `(23, 29)`
   is divisible by the irreducible polynomial

   `p' = 0x10c1e18d2ed74e802344227b900f8287b` (degree 128, `p' ≠ p`).

   With the field `GF(2)[X]/(p')` and `β_b = X^b` the pattern "columns `{16..31} ∖ {23, 29}` and
   14 columns above `2^15`; octets `19, 20` four times each and 29 positions above `2^16`"
   (listed in `coinfree.draft` §15.3) is outside `extraWide 5`, nothing is pruned, and the
   149 functionals of round 0 have rank 145. With the real modulus `p` the same pattern has
   rank 149.

So `CoinFreeIndepPruned` for `X^b` is false over `GF(2)[X]/(p')` and, as far as tested, true
over `F128`. A proof for `F128` must therefore use `p`. The finite part alone is the
non-vanishing in `F128` of every minor of `Θ_4`, `Θ_5` that a pattern outside `extraWide 5`
can select (14,400 minors of size 2 in block 4 alone, up to about `5·10^11` over the sizes
allowed), and the positions `≥ 64` have no finite description at all. No counterexample over
`F128` was found. The conjectured rate of bad patterns stays `≈ 8.3·10^-10`.

## 3. What is proved for a self-twisted basis

**Definition** (`SelfTwisted β k r`). For `b < r`: `S_b(β'_b) = S_b(β_b)`, where `β'_b =
twistBasis β k b = Ŝ_k(β_{k+b})`. Under linear independence this says `β'_b ∈ β_b + span(β_0,
…, β_{b-1})`: the twisted basis has the same flag of subspaces as the basis, up to index `r`.
A basis with `β'_b = β_b` has the property (`selfTwisted_of_twistBasis_eq`). `beta128` does
not (`coincide_ne_beta128`, at `k = 3`, `b = 1`).

**Consequences**, all PROVED, all for a field `B` of characteristic 2, a geometry `G` and a
placement `S`:

* `typeVal_eq_evalFun_of_selfTwisted`: the value functional of level `k` at `y` is the column
  functional at the point `Ŝ_k(y)`, on `m ≤ 2^r` coordinates. So columns and values are points of
  **one** rational normal curve.
* `mem_prune_iff_of_selfTwisted`: the pruning rule drops the single of an opened position `y`
  of level 0 exactly when `Ŝ_L(y)` is the point of an opened position of level 1. For a
  Cantor basis: when the block of `2^L` positions of `y` is the opened position.
* `coinFree_prune_of_selfTwisted`: `CoinFree` holds for the pruned singles **for all
  positions**, at all three rounds. The argument: the pruned singles are at points different
  from the columns, the columns are at different points, at most `q₀ + q₁ ≤ d` points in all, and
  any `d` different points of the curve are independent on the first `d` coordinates; the
  lane weights and the pairing at rounds 1 and 2 are handled by `weightsIndep_shiftPoint` and
  `coinFree_of_indep`, which were already generic in the basis.
* `coinFreeBadPruned_eq_empty_of_selfTwisted`, `coinFreeIndepPruned_of_selfTwisted`: the set of
  bad patterns is empty, so `CoinFreeIndepPruned β S N₀ N₁ nb` holds for every `nb`.
* `goodCheckPruned_fail_pins_selfTwisted_prob_le`: for binding points outside `HeaderBad`,

  `Pr[goodCheckPruned fails] ≤ (scalarCount G + h2Count · 2^(lanes₀+lanes₁) · finalWords +
  4 + goodCount …) / |B|`,

  the three terms of the field coins, with no term for the positions.
* At Recovery (`F128`, `recoveryS`, `2^17` and `2^16` positions, `SelfTwisted β 3 8`, 17
  independent elements): `recovery_coinFreeBadPruned_eq_empty_of_selfTwisted` and
  `recovery_goodCheckPruned_fail_pins_selfTwisted_prob_le` with the bound
  `74/2^128 + (57·2^15/2^128 + 155822/2^128)`.
* `recovery_goodCheckPruned_fail_pins_basis_struct_prob_le`: the existing chain
  (`Prune.recovery_goodCheckPruned_fail_pins_struct_prob_le`) restated for every basis of
  `F128` with 17 independent elements. It shows that the chain from `coinFreeBadPruned ⊆
  Struct` to the bound never used a property of `beta128` beyond independence.

**The unpruned check is not rescued.** For a self-twisted basis a value `c(t)` equals the column
`a(t)` whenever the image of an opened level-0 position is an opened level-1 position, and the
unpruned `CoinFree` is then false. The rate is about `q₀·q₁/N₁`: `37·28/2^16 ≈ 1.6%` at 2^15,
`38·28/2^17 ≈ 0.8%` at 2^16, `38·28/2^18 ≈ 0.4%` at 2^17 (ON PAPER; CHECKED on the toy in
`coverage.md` §"Would a Cantor basis remove the type obstruction?"). With a self-twisted
basis pruning is mandatory, and `mem_prune_iff_of_selfTwisted` says what it does.

## 4. Existence, and "self-twisted" against "Cantor"

**Cantor basis.** `β_0 = 1`, `β_{i+1}² + β_{i+1} = β_i` for `i + 1 < m` (length `m`).

* **Exact condition (ON PAPER).** A Cantor basis of length `m` exists in `GF(2^n)` iff
  `m ≤ 2^e`, where `2^e` is the largest power of 2 dividing `n`; equivalently iff `2^k | n`
  for the least `k` with `m ≤ 2^k`. Proof: `N(z) = z² + z` is `GF(2)`-linear with kernel
  `GF(2)`, and `N^(2^j)(z) = z^(2^(2^j)) + z`, whose kernel in `GF(2^n)` is
  `GF(2^gcd(2^j, n))`. So the kernels of `N^i` grow by one dimension up to `i = 2^e` and then
  stop: `N` is one Jordan block of size `2^e` on its generalized kernel. `β_i` lies in
  `ker N^(i+1) ∖ ker N^i`, so `i < 2^e`; conversely `N^(m-1)` maps `ker N^m` onto `ker N ∋ 1`
  for `m ≤ 2^e`.
* **In Lean (PROVED)**, the case `n = 2^k`: `exists_cantor` (a field with `2^(2^k)` elements
  has a Cantor sequence of length `2^k`), `exists_cantor_F128` (length 128),
  `linearIndependent_of_cantor` (the elements are independent over `GF(2)`),
  `cantor_twistBasis_eq` (`Ŝ_k(β_{k+b}) = β_b`, and every normalizer is 1),
  `selfTwisted_of_cantor`, and `exists_selfTwisted_F128`: `F128` has 128 independent
  elements with `twistBasis β k b = β b` for all `k + b ≤ 127`.
* **Needed length.** The theorems need `n` independent elements with `N₀ ≤ 2^n`: 17 at 2^15,
  18 at 2^16, 19 at 2^17. All are far below 128. (The first `2^j` Cantor elements span
  `GF(2^(2^j))`, so the 17 to 19 elements lie in `GF(2^32)` and the points of level 1 at
  2^15 are exactly `GF(2^16)`. The code is still Reed–Solomon on a `GF(2)`-subspace of
  `F128`; whether evaluation points in a subfield matter to any soundness argument was not
  examined here.)
* **End point**: `exists_basis_recovery_pruned_complete` (PROVED): there is a basis of `F128`
  with `coinFreeBadPruned β recoveryS (2^17) (2^16) = ∅` and the bound of §3 for every header
  outside `HeaderBad`.

**Is "self-twisted for `Ŝ_3`" the same as "Cantor"? No (ON PAPER).**

* Cantor ⟹ `β' = β` for every `k` (PROVED, above) ⟹ `SelfTwisted β k r`.
* `SelfTwisted β 3 r` is weaker in two ways. First, it asks only for the same flag: from a
  Cantor basis replace `β_10` by `β_10 + β_3`; then `β'_7 = β_7 + 1`, every `S_b` with
  `b < 8` is unchanged, `SelfTwisted β 3 8` still holds, and `(β_10 + β_3)² + (β_10 + β_3) =
  β_9 + β_2 ≠ β_9`. Second, even `β'_b = β_b` for `k = 3` alone says only: `β_0 = 1`, and
  `β_{3+b}` is a preimage of `β_b` under the linearized polynomial `Ŝ_3` of degree 8 with
  kernel `span(β_0, β_1, β_2)`. That is three interleaved chains with `β_1, β_2, β_3` free;
  Cantor is the case `Ŝ_3 = N∘N∘N`. Whether a non-Cantor choice of `β_1, β_2` admits chains of
  the needed length in `F128` was not checked.
* Scaling the basis does not help `beta128`: `β ↦ λβ` leaves every column and value unchanged
  (`Ŝ_b^{λβ}(λy) = Ŝ_b^β(y)`), so the code and all the matrices are the same.

The Lean theorems take `SelfTwisted` as the hypothesis, so they cover every such basis, not
only Cantor.

## 5. The hypotheses at the 2^16 and 2^17 numbers

`goodCheckPruned_fail_pins_selfTwisted_prob_le` is stated for any `G` and `S`. No placement is
defined at 2^16 or 2^17, so what follows evaluates its numerical hypotheses on geometry
records with the numbers of `rust-drift.md` §0 (4 and 3 lane bits, 2 pins, 2 switch pins; the
records reproduce the counts of disclosed values 1,410 and 1,926, CHECKED with
`Geometry.laterCount`), and **assumes** a placement of the same shape as S: `cubeBlocks = 8`, cube
blocks first, and `lowFinal` containing the first `d` coordinates.

| hypothesis | 2^15 (proved instance) | 2^16 | 2^17 |
|---|---|---|---|
| final words `≤ 2^r`, `SelfTwisted β 3 r` | `r = 8` | `r = 9` | `r = 10` |
| independent elements `n` (`N₀ ≤ 2^n`) | 17 | 18 | 19 |
| `hqd`: `q₀ + q₁ ≤ d` | `65 ≤ 80` | `66 ≤ d` | `66 ≤ d` |
| `hroom₁`: `RoomL q₁ d q₀ deep₁ (2 + deep₀ k₃)` | needs `d ≥ 77` | needs `d ≥ 78` | needs `d ≥ 78` |
| `hroom₀`: `Room q₀ (8·cubeBlocks) deep₀ 2 0`, `cubeBlocks = 8` | `61 ≤ 64` | `63 ≤ 64` | `64 ≤ 64` |
| `hq`: `q₀ + 2 ≤ 8·cubeBlocks` | `39 ≤ 64` | `40 ≤ 64` | `40 ≤ 64` |
| bound on the failure, numerator over `2^128` | `74 + 57·2^15 + 155822` | `75 + 59·2^16 + 311473` | `75 + 60·2^17 + 671923` |
| bound, rounded | `2^-107.05` | `2^-106.0` | `2^-105.0` |

Reading:

* The basis hypotheses hold for the Cantor basis of `F128` at all three sizes (PROVED:
  `exists_selfTwisted_F128` gives `twistBasis β k b = β b` for `k + b ≤ 127`).
* "Columns + octets ≤ low coordinates" (`hqd`) is `66 ≤ d`. With the 80 low coordinates of S it
  holds. It is implied by `hroom₁`, whose last round reads `q₁ + q₀ + deep + nq + 2 ≤ d`:
  `28 + 38 + 5 + 5 + 2 = 78`. So the binding condition at level 1 is `d ≥ 78`, one more than
  at 2^15, and it is the condition of the coin part, the same for every basis.
* `hroom₀` at 2^17 holds with equality at the last round (`38 + 2 + 6 + 18 = 64`). One more
  query or DEEP sample at level 0 would need a ninth cube block.
* `Room`/`RoomL` at the new numbers were CHECKED by `decide` on scratch records
  (`Room 38 64 ![6,6,6,5] 2 0`, `Room 38 64 ![6,6,6,6] 2 0`, `RoomL 28 78 38 ![5,5,5] 7`,
  `RoomL 28 78 38 ![6,5,5] 8`); the counts by `#eval`.
* **CONJECTURE**, because it needs a placement that does not exist yet: that a family
  generalizing S keeps `d ≥ 78` low coordinates and 8 cube blocks first. If it does, the
  bounds of the last rows hold for a self-twisted basis with no further work.
* Not addressed by any of this: at 2^17 the opening discloses 1,926 values and S has 1,776
  pads (`rust-drift.md` §0). That is a condition of the hiding proof on the placement,
  independent of the basis.
* For `beta128` nothing above carries over: the sets `structLow`, `extraWide 5` and the
  Tier 2 count are tied to 28, 37 and 80, and the conjecture of §2 would have to be restated
  and re-examined at each size.

## 6. Where `beta128` enters the Lean

Method: transitive closure of the constants used by each theorem (scratch `#uses` command).

**Hiding: generic in the basis.**

* `Recovery.recovery_final_rom_successOnly_finite_security` and
  `recovery_final_rom_numeric_successOnly_finite_security` use the definition `Novel.beta128`
  (the basis argument of `rustCode` / `rustDecoder`, `RecoveryFinal.lean:149,230`,
  `RecoveryPins.lean:299`) and **no lemma about it**: not `linearIndependent_beta128`, not
  `normalizer_beta128_ne_zero`, not `beta128_zero`, not `coincide_ne_beta128`.
* The pruned compact endpoints `recovery_placementS_sampled_successOnly_pruned_hvzk_prob_le`
  and `recovery_compact_successOnly_pruned_hvzk_capstone` do not mention `beta128` at all.
* `RustDecoder.recovery_rustDecoder_hdec` / `_hzlaw` use the definition only.

So hiding is conditional on the runtime check and holds for any basis the decoder is run
with. A change of basis would touch these files only where `Novel.beta128` is written as an
argument.

**Completeness: the `beta128`-specific lemmas.**

| lemma | used by | with a self-twisted basis |
|---|---|---|
| `Novel.linearIndependent_beta128` | every completeness bound | replaced by `linearIndependent_of_cantor` |
| `Novel.normalizer_beta128_ne_zero`, `Novel.beta128_zero` | Tier 2 | follow from independence; normalizers are 1 |
| `coincide_ne_beta128` (`Ŝ_3(X^4) ≠ X` up to the flag) | Tier 2 | **false**: its negation is the hypothesis |
| `row_eq_value_beta128`, `typeVal_eq_of_shatVal_beta128`, `sVal_beta128_ne_zero` | Tier 2 | unnecessary |
| `linearIndependent_twist3_beta128` | Tier 2 | unnecessary |
| `structLow`, `extraWide`, `CoinFreeIndep(Pruned)` as hypotheses; the `687/10^6` bound | `PruneStruct`, `CoinFreeTier2*`, `RecoveryFinalCompleteTier2` | unnecessary: the set is empty |
| `HeaderBad`, `coinLawPins`, the pins lemmas | all | generic in the basis already |

Files that state something about `beta128` beyond passing it along: `Novel.lean` (the
definition and three lemmas), `CoinFreeCoincide.lean`, `CoinFreeTier2Bound.lean`,
`CoinFreeBound.lean`, `GoodProbLevelNovel.lean`, `GoodProbLevelRecovery.lean`,
`PruneComplete.lean`, `PruneStruct.lean`, `NovelCheckMini.lean` (the non-vacuity instance),
and the completeness endpoints `Recovery*Complete*.lean`, `RustDecoderLaw.lean` (the last two
theorems).

**What a switch would need in Lean** (not done; this note is not a redesign):

1. A **computable** basis. `exists_cantor_F128` is an existence statement, and the decoder
   needs concrete elements: 19 constants of `F128` with a kernel proof of `β_0 = 1` and of
   18 instances of `β_{i+1}² + β_{i+1} = β_i` (18 multiplications in `F128`; cost by `decide`
   not measured).
2. The decoder law and the ROM/retry statements for the pruned check. They are not restated
   for `goodCheckPruned` today for any basis (`coinfree.draft` §10–§11): the one-header bound
   is the top of the pruned completeness chain. This is the same work for either basis.
3. Replacing `Novel.beta128` by the new basis where it is an argument.

## 7. What a switch would touch in the Rust, and what is lost

Rust (`zakura-core/common`, `crates/hinoki/src/pcs/commitment.rs` at `8fd5d966`; nothing was
changed). The basis enters in one file:

* `NovelBasis::new`: basis element `i` is `F::from_bits(1 << i)`. A Cantor basis is a table
  of constants. The normalizers become 1, so `normalizers`/`inverses` and the multiplications
  by them in `scaled_at`, `subspace`, `evaluate_coset` go away (`value *= value + 1`).
* `NovelBasis::twiddles`: `subspace(i, F::from_bits(1 << bit))` becomes the constant
  `β_{bit-i}`.
* The map from a position to a point, `F::from_bits(position)` (`commit` coset offsets,
  `evaluate_rows`, the fold in the verifier path, lines 58, 101, 166, 197, 439): becomes the
  `GF(2)`-linear map `position ↦ Σ_b bit_b · β_b`.
* The prover's public check (`good_S`, not in the Rust yet): the rank conditions without a
  coin hold always, so only the pruning rule and the coin conditions remain.
* Everything derived from the domain: every commitment, the pinned keys and their digests,
  the stored proof fixtures and test vectors, and any verifier outside this crate that
  hard-codes the points.

`F::from_bits(1 << i)` in `ring_switch/trace_packing.rs` and `projection/execute.rs` is the
bit basis of the packing, not the evaluation domain, and is not affected.

What is lost or newly required:

* Compatibility: it is a protocol change (new domain), an owner decision, as `coverage.md`
  already says.
* The unpruned check becomes unusable (§3): pruning is part of the protocol, not an
  optimization.
* The `beta128` completeness work (Tier 2, the `687/10^6` bound, the structural sets) is
  discarded, and the non-vacuity miniature `NovelCheckMini.lean` needs a new instance.
* Nothing is lost for hiding or soundness in the Lean model (§6); soundness outside the model
  was not examined.

## 8. Recommendation

Keep the decision as it is: with `beta128` the public check is correct, hiding and soundness
do not depend on the open statement, and completeness has the proved bound `687/10^6` per
attempt with a conjectured true rate near `10^-9`. The self-twisted basis is the route to a
proved negligible rate that is uniform in the geometry (`≈ 2^-105` at all three sizes, under
the placement assumptions of §5); it becomes worth its protocol change only if a proved
negligible retry rate is required, or if redoing the `beta128` structural analysis at the
2^16 and 2^17 geometries turns out to cost more than the change of domain.

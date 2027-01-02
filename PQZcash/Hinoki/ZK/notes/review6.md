# Sixth independent review of `PQZcash/Hinoki/ZK`

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

FINAL (review complete, 2026-12-25).

Reviewed: branch `fv-zk`, working tree of 2026-12-25 (Rust read-only at
`zakura-core`). The reviewer wrote none of the Lean and changed no file but this
one. Scratch files: a scratch directory, written `<scratch>` below, not in this PR. Marks: **[ran]** = Lean
or Rust run on a scratch file; **[read]** = concluded by reading; **[computed]** = arithmetic
outside Lean.

Scope (narrow): Part A, the files added after review 5 (the Tier 2 completeness bound and its
consumers, `PruneStruct`, `RecoveryAtInstancePublish`); Part B, proof bodies that no earlier
review read; Part C, one cross-check of the opening policy by running the Rust.

## Progress

- [x] Part A: A1–A4 done
- [x] Part B: B1 (leaf hiding), B2 `HiddenRun`, B3 `JunkLoop`, B4 `PallasRows`/`Fp64Rows`, B5 `ShadowFreeRust`/`PruneComplete` done
- [x] Part C: C1, C2, C3 done

## Verdict

**No BLOCKER and no new MAJOR.** Everything in scope was read at the level of proof bodies and
found sound; the one number to re-derive (`689/10^6`) re-derives; the cross-check against the
compiled Rust agrees on all 18 widths and on `414 = 356 + 18 + 40`.

| id | rating | where | what | smallest fix |
|---|---|---|---|---|
| M-A | MAJOR (carried over from reviews 4, 5; **not re-examined here**) | hypotheses `hread`, `hcirc`, `hrel` of the headline | not shown for the compiled relation | as in review 5 |
| n-A1 | NOTE | `RecoveryAtInstancePublish.lean` | the two theorems take `D : DualBasis` as a hypothesis; they use `159/10^4`, not the Tier 2 `7/10^4` | state them at the instance's own `D`; add the Tier 2 twin (mechanical) |
| n-B1 | NOTE | `PruneComplete.lean:591` | conditional on the unproved `CoinFreeIndepPruned` (disclosed; alternative check only) | none needed; keep it off any summary of proved numbers |
| n-B2 | NOTE | `PruneComplete.lean:33-40` | header predates `PruneStruct.lean`: says `1036/65509` is the proved number and pruning does not improve it | one sentence pointing to `687/10^6` |
| n-B3 | NOTE | `Blake3.lean:44-48` | "serve hiding, which nothing here proves" predates the ZK tree | pointer to `fsOpenSeededGame` |
| n-B4 | NOTE | `JunkLoop.lean:659-679` | `EventClose` pays `Pr[none]` of both loops in both directions; loose, not wrong | none |
| n-B5 | NOTE | `LeavesOpen.lean` loop bound | third term `C(c,2)·m²` where `C(c,2)·m·|I₁|` would do (said in its header) | none |
| n-C1 | NOTE | Part C | the run compares widths, counts and order of the opening searches; not the bytes hashed, the nonce search itself, nor the order of the 356 compact searches | a byte-level trace test, if wanted |

Answers to the questions of the brief:

- **Tier 2 (A1).** Sound. The three events are a superset decomposition of `coinFreeBad` and
  the split is exhaustive (case on `Simple`; then `exists_closed_of_not_coinFree` and a case
  on how the closed row is spanned). "Closed by one value" is *equal* as a set to the event of
  `recovery_rowValue_eq` (two inclusions proved). The counts are derived in Lean from
  `patternLaw` by double counting (`posLaw_exists_pair_le`, `card_pairs_le`), not asserted.
  The product "octet event × Tier 1" is a *conditional* bound, proved
  (`prodLaw_prob_inter_fst_le` with `coinFreeBad_snd_prob_le` for every fixed level-0 set),
  not an independence claim. The law is the `patternLaw` that the attempt bound consumes.
  `1.9297e-6 + 1.238422e-4 + 5.628030e-4 = 6.885749e-4 ≤ 689/10^6` [computed].
- **Consumers (A2).** Mechanical: the three files differ from their `_free_` twins in numerals,
  docstrings and one lemma name only [ran `diff`]; same hypotheses; `689/10^6 → 69/10^5 →
  7/10^4`.
- **Leaf hiding (B1, B2).** Sound. Nothing is assumed of the hash beyond a lazy random oracle
  per domain-separated context with uniform 64-byte answers (both disclosed in `Blake3.lean`).
  The salts of unopened leaves reach no stage and no observer, by typing (`reveal I s`).
  Several attempts on one cache are handled, with the entries of failed attempts charged.
- **`JunkLoop` (B3), `PallasRows` / `Fp64Rows` (B4), `ShadowFreeRust` / `PruneComplete` (B5).**
  Sound; no circularity, no reversed inequality or `EventClose`, no vacuous hypothesis, no
  degenerate witness found. Hypotheses of the row steps are discharged in `PInv.next`.
- **Part C.** Passed, by execution: see C1–C3.

## Not reached

- M-A (the hypotheses `hread`, `hcirc`, `hrel` for the compiled relation): not re-examined.
- `LeavesTrees.lean` and `LeavesRetry.lean`: only the helper lemmas that `LeavesOpen.lean`
  uses were read; their own two-tree and single-tree loop theorems
  (`honestLoop₂_cache_error_bound` and around) were not. `LeavesOpen` re-proves the loop for
  three stages, and that is the one `FiatShamirOpen.lean:1045` consumes.
- `ShadowParts.lean`, `ShadowFree.lean` (definitions `SameRead`, `LoopParts`, `SameRuns` and
  `fsOpenRealGame_shadow_free`): not read here.
- The bodies of the lemmas that `Inv.equation` cites (`sum_foldWeight`,
  `fieldSum_signedBits_masked`, `defect_eq`, `fieldSum_roundTerms`): statements as used, not
  bodies. Where `Bridge.Layout` is discharged: not re-opened.
- Part C does not compare hashed bytes, absorb order, samples per step, or the order of the
  356 compact searches (only their multiset of widths).
- No whole-tree build was run by this review (the tree was taken as green; the scratch file
  `A1.lean` elaborated against the existing build).

## Part A. Files added after review 5

### A1. The Tier 2 bound: `CoinFreeTier2.lean`, `CoinFreeTier2Count.lean`, `CoinFreeTier2Bound.lean` [read every proof; ran axioms; computed the number]

Verdict: **sound; `689 / 10 ^ 6` re-derives; no hypothesis.** `#check` of
`CoinFreeBound.recovery_coinFreeBad_tier2_prob_le` is a closed statement
`(patternLaw (2^17) (2^16) _ _).toOuterMeasure (coinFreeBad beta128 recoveryS (2^17) (2^16)) ≤
689 / 10^6`; axioms `[propext, Classical.choice, Quot.sound]` (scratch `A1.lean`) [ran].

**The decomposition is a superset decomposition, and it is complete.**
`coinFreeBad_subset_tier2` (`CoinFreeTier2Bound.lean:106`) is a case split on
`Simple (2 ^ lanes₁) s.1` (no two opened positions of level 0 in one block of eight):

- not `Simple`: the pattern is put in `{s | s.1 ∈ crowded ∧ s ∈ coinFreeBad}` (`Or.inr ⟨hsim, hs⟩`);
- `Simple`: `exists_rowValue_or_pairBad` at `keep := Set.univ` (`fixedSingles = Set.range … =
  image of univ`, `Set.image_univ`), which gives `rowValue ∨ pairBad`.

So no pattern of `coinFreeBad` falls in none of the three sets: the third set is the remainder
by construction. The work is in the `Simple` branch, `exists_of_not_coinFree_simple`
(`CoinFreeTier2Count.lean:310`), a proof by contradiction from `coinFree_of_simple`
(`CoinFreeTier2.lean:471`). I followed it to the bottom:

1. `round_indep_of_pairs` (`CoinFreeTier2.lean:241`). A dependence `r` of the opened lanes
   and the upper functionals of the singles is read lane by lane (`laneParts`): for every lane
   `lam`, `Σ_i r(i,lam) a_i + Σ_j r_j u_j(lam) c_j = 0` with `a` the rows, `c` the values on
   `N`. If all `r_j = 0` the rows are independent. Otherwise the lanes `lam = 0` (`u_j = 1`,
   `hu0`) and `lam = e_0` (`u_j = (pt j).1 1`, `hu1`, `laneWeight_single_zero`) are two
   relations with coefficients `g_j` and `g_j v_j` on the values, `v` injective.
2. `exists_value_or_pair_of_lanes` (`:130`): if `g` has one nonzero entry, that value is in the
   span of the rows; if two, `A = α₁ − v_{j₀} α₀` and `A' = α₁ − v_{j₁} α₀` are relations
   modulo `W = span c`, and they are independent because `s·A + t·A' = 0` gives
   `Σ_j g_j (s (v_{j₀} − v_j) + t (v_{j₁} − v_j)) c_j = 0`, and `c` independent with
   `g_{j₀}, g_{j₁} ≠ 0`, `v_{j₀} ≠ v_{j₁}` forces `s = t = 0`. Checked by hand; right.
3. `exists_pair_mem_span_of_relations` (`:88`): two independent relations modulo `W` put two
   of the vectors in the span of the others and `W` (elimination; both memberships derived).
4. Later rounds: `carryFixed (Set.range pt) = ∅` because the values are distinct
   (`Prune.snd_eq_of_evalPt_eq`, `hval.injective`), and `CoinFree` with no single is the
   independence of the rows (`coinFree_empty`).
5. Distinct values and distinct directions come from `Simple`: `injective_shatVal_of_simple`
   (`shatVal_bitsPoint`: `Ŝ_L` of the element of index `i` is the element of index `i / 2^L`
   in the twisted basis; injective on indices below `2^(n−L)`), and injectivity of `Ŝ_1`
   follows from that of `Ŝ_L` by `shatVal_congr` (the direction is right: equal `Ŝ_1` implies
   equal `Ŝ_L`).
6. `span_image_cases` (`Count:201`) turns "a value is in the span of the rows" into: zero
   (excluded: both are `1` on the first unit vector, which is in `N` since `0 < d`), a multiple
   of one row (then *equal* to it, same normalisation), or needing two rows (`ValuePair`).

**"Closed by one value" is exactly what `recovery_rowValue_eq` says.** `rowValue`
(`Bound:62`) is "the value functional of an opened position of level 0 equals, on
`lowFinal S`, the row of an opened position of level 1" — equality on the reached vectors
only, which is what case (6) produces. `recovery_rowValue_eq` (`:379`) proves
`rowValue beta128 recoveryS (2^17) (2^16) = lowPairs …` as a set equality, both inclusions:
`⊆` by `recovery_low_of_value_eq_row` (coordinate 1 gives `Ŝ_3(y) = x`, coordinate 2 with
`coincide_ne_beta128`, one `decide +kernel` inequality of `F128`, gives `x ∈ {0,1}`; then
`bitsPoint_inj` twice gives `j ≤ 1 ∧ i / 8 = j`), `⊇` by `recovery_value_eq_row_of_low`. The
coordinates `1, 2` used are below `d = 80`, so the unit vectors are in `lowFinal recoveryS`
(`recovery_lowFinal_of_low`). Only `⊆` is needed for the bound; the equality is stronger.

**The counts are derived from `patternLaw`, not asserted.** `patternLaw = prodLaw (posLaw P₀ q₀)
(posLaw P₁ q₁)`, two independent uniform `q`-subsets (`GoodProbCoins.lean:150-172`).

- `posLaw_exists_pair_le` (`Count:51`): double counting. Every bad `q`-set is
  `insert j (insert j' Q)` for `|Q| = q − 2` and one of at most `r` pairs over `Q`;
  `C(P, q−2)·(P−q+2)(P−q+1) = C(P, q)·q(q−1)` (`Nat.choose_succ_right_eq` twice). Gives
  `r·q(q−1) / ((P+1−q)(P+2−q))`.
- `pairClosed_prob_le`: `r = C(q₀, 2)`, because at most `q₀` positions outside `Q` are closed
  over `Q` (`card_closed_le`, needs `|Q| + q₀ < d`: `26 + 37 < 80`) and the pairs are pairs of
  those (`card_pairs_le`). `C(37,2)·28·27 = 503496`.
- `valuePair_prob_le`: `r = 1` for one functional `ψ`: two different pairs over `Q` that both
  complete `ψ` would put a row in the span of at most `q₁ + 1` other rows (`hexch`), against
  the independence of fewer than `d` rows (`columnAt_notMem_span`; needs `q₁ + 2 ≤ d`). A union
  over the `q₀` values: `37·756`.
- `not_simple_prob_le`: `r = nb·w` with `nb = 2^14` blocks and `w = 28 = C(8,2)` pairs in a
  block (`hw` by `decide`), injection `x ↦ (x.1/c, x.1 % c, x.2 % c)`.
- `lowPairs_prob_le`: `q₁/P₁ · (2·2^lanes₁·q₀/P₀)` by `prodLaw_prob_prod_le` (independence of
  the two levels), `posLaw_mem` and `posLaw_meets_le`.

**The product "octet event times Tier 1" is a conditional bound, and it is proved.**
`prodLaw_prob_inter_fst_le` (`Count:173`): `Pr[x.1 ∈ A ∧ x ∈ E] ≤ Pr[A]·ε` when for every
`a ∈ A` the fibre `{b | (a,b) ∈ E}` has probability at most `ε`. It is applied with
`A = crowded`, `E = coinFreeBad`, and `ε` from `coinFreeBad_snd_prob_le` (`Bound:159`), which
proves `q₀ q₁ / (N₁+1−q₁)` over the positions of level 1 **for every fixed set of level 0**
(the Tier 1 argument before its average: `exists_closed_of_not_coinFree`,
`posLaw_exists_closed_le`, `card_closed_le`). No independence of the two events is claimed or
needed; only the product form of `patternLaw` is used.

**The law is the one the attempt bound consumes.** `recovery_attempt_fail_tier2_prob_le`
(`RecoveryCompleteTier2.lean`) is `recovery_attempt_fail_struct_prob_le` with
`Struct := coinFreeBad beta128 recoveryS (2^17) (2^16)`, `hcf := subset_rfl`,
`hstruct := CoinFreeBound.recovery_coinFreeBad_tier2_prob_le`: the term is
`(patternLaw (2^17) (2^16) _ _).toOuterMeasure Struct`, the left side of the Tier 2 theorem,
with no cast (as for the `_free_` twin, review 5 A5).

**The number, by hand** [computed, exact rationals]:

| term | value |
|---|---|
| `28/2^16 · 16 · 37/2^17` | `1.9297e-6` |
| `(C(37,2) + 37)·756 / (65509·65510) = 531468 / 4291494590` | `1.23842e-4` |
| `2^14·28·37·36 / (131036·131037) · 1036/65509 = 0.0355875 · 0.0158146` | `5.62803e-4` |
| sum | `6.88575e-4 ≤ 689/10^6` |

Sanity of the crowded factor: the expected number of pairs of 37 positions among `2^17` in
one octet is `C(37,2)·7/131071 = 0.03557`; the Lean bound `0.035588` is that with the
denominators of the double counting. The integers `503496`, `4291494590`, `611057664`,
`17170564332` in the statement are `decide`d from the geometry (`n1`–`n8`).

Side conditions at Recovery, all `by decide`: `2 ≤ lanes₁ = 3 < 128`, `d = 80 ≤ 2^125`,
`80 ≤ finalWords`, `37 + 28 ≤ 80`, `2^17 ≤ 2^3 · 2^14`. `hβ` is
`linearIndependent_beta128` (proved, review 5 A6).

Nothing found. Two remarks, not findings: the third term dominates (82 % of the bound) and is
a product of two crude bounds, so `689/10^6` is a proved upper bound and not a rate, which
the docstrings say; `d = 80` leaves the slack `q₀ + q₁ = 65 ≤ 80` used three times.

### A2. The consumers: `RecoveryCompleteTier2`, `RecoveryAtWorkCompleteTier2`, `RecoveryFinalCompleteTier2` [ran diff; read]

Mechanical. `diff` of each file against its `_free_` twin after replacing `tier2`/`Tier2` by
`free` shows only docstring lines and these numerals: `1036/65509 → 689/10^6`,
`1582/10^5 → 69/10^5`, `159/10^4 → 7/10^4`, and the lemma name
`recovery_coinFreeBad_prob_le → recovery_coinFreeBad_tier2_prob_le`. The hypotheses of every
theorem are token-for-token those of the twin (the argument lists of the applications differ
only by line breaks). `recoveryAttemptBoundTier2 := recoveryAttemptBoundOf (689/10^6)`, the
same function of `pS` as the twin; its other terms sum to about `2^-106`, so `≤ 69/10^5`
holds with room `1e-6` [computed], and `69/10^5 + 2/2^184 + 58/2^128 ≤ 7/10^4`
(`recoveryFinalAttemptTier2_le`). The final statement
`recovery_final_rom_exhaustion_tier2_numeral_prob_le` is
`(7/10^4)^c + c·X·(2^21 + 8T)/2^256` for the event `{some false}` of `finalRealGame` with
`post := pure o.isSome`, as its twin. Axioms: the three standard ones [ran].

### A3. `RecoveryAtInstancePublish.lean` [read; ran axioms]

Closes review 5's m-A2. `recovery_final_instance_exhaustion_free_prob_le` applies
`recovery_final_rom_exhaustion_free_numeral_prob_le` at the artificial key of
`RecoveryAtInstance.lean`, with `PALLAS_BASE_CARD` and two `decide +kernel` for its size; the
`c = 1`, `Q₁ = 0` corollary gives `≤ 159/10^4 + 1/2^197` (`193987913·1549806152 ≤ 2^59`
[computed: `≈ 2^58.06`]). Sound.

**n-A1 (NOTE).** The two theorems take `D : DualBasis …` as a hypothesis, while the instance of
`RecoveryAtInstance.lean` is the existential `∃ basis dual rho, DualBasis … ∧ …`. So "the
instance publishes" is two statements about a common triple that no theorem ties together;
the publishing bound is not vacuous (a `DualBasis` exists, by that other theorem), but one
existential with both conjuncts would say it in one line. Also it uses the `159/10^4` bound,
not the Tier 2 `7/10^4`; nothing wrong, only not the sharpest.

### A4. `PruneStruct.lean` (alternative check, not the pinned design) [read whole file]

Sound. `coinFreeBadPruned_subset_tier2` is the Tier 2 inclusion with
`keep := {a | value ∉ Set.range rows}`; the `rowValue` case is excluded by `hfull` (equality
on the reached vectors is equality everywhere), which at Recovery is
`recovery_row_eq_value` — proved, not assumed. The conditional bound for the crowded term goes
through `coinFreeBadPruned_subset` to the same `coinFreeBad_snd_prob_le`. `687/10^6`
[computed: `6.86645e-4`]. The header says what is not proved (`CoinFreeIndepPruned`) and that
the gain of pruning in a proved bound is the `rowValue` term only. No ROM endpoint for the
pruned check, as before (review 5 n-A5).

## Part B. Proof bodies no review had read

### B1. Leaf hiding: `Program.lean` (coupling), `LeavesOpen.lean` whole, the lemmas of `Trees.lean`, `LeavesRetry.lean`, `LeavesTrees.lean` that it uses [read]

Verdict: **sound.** Review 1 had read `Program.lean` "not beyond signatures", so I read it
whole first: it is the base of every leaf-hiding statement.

**The model of the hash.** `ProgComp.run` (`Program.lean:305`) and `runRandom` are a lazy
random oracle on one cache (`spec.Log`): a new query gets a uniform answer, a repeated one the
cached answer; `program` fails (`none`) if the input is cached and never overwrites. Nothing
is assumed about the hash beyond that, with two modelling choices that are disclosed in
`Blake3.lean:10-36`: the uses of BLAKE3 under different contexts are *independent* oracles
(the salted-leaf oracle `ℓ` is not the node oracle nor the transcript oracle; the Rust has
`SALTED_LEAF_HASHER` as its own context, `pcs/commitment.rs:447`), and all 64 bytes of an
answer are uniform. The loop theorem needs "the stages do not ask the leaf oracle"
(`hqa hqb hqc : q ℓ = 0`); the application discharges it from `τ ≠ ℓ` and a zero budget of
the tree hashing at `ℓ` (`FiatShamirOpen.lean:1047-1052`), so it is not vacuous.

**The coupling** (`expect_runRandom_le_of_hidden`, `_ge_`, `Program.lean:745, 781`). Induction
on the computation, for two caches with `HiddenIn h l r` (lookups in `l` are those of `h`
first, then `r`) and `Unasked h r`. A query outside `h.keys` is answered alike in both
(`hsame`), and a fresh answer keeps both relations (`HiddenIn.cons`, `Unasked.cons`); a query
at a hidden key makes `r` not `Unasked` for ever (`not_unasked_append`), where `g ≥ 1`
(resp. `g = 0`). Both directions are right: the upper bound needs `f ≤ 1`, the lower bound
needs `g = 0` on bad. This is identical-until-bad with nothing hidden in it.

**The games of `LeavesOpen.lean`.**
- Honest attempt `honestCont₃` (`:580`), for *given* salts `s`: `askAll` the first salted columns,
  `mid₁` on the digests, `askAll` the second columns, `mid₂`, then `honestTail`: `mid₃` on
  `reveal I₁ s`, `post` on `reveal (I₁ ∪ I₂) s`. The salts are averaged uniformly outside
  (`uniform (Fin (m₁+m₂) → Salt)` in every theorem). **The stages never receive a salt of an
  unopened leaf: by typing.** `mid₁`, `mid₂` take digests only; `mid₃` and `post` take
  `reveal I s : Fin m → Option Salt`, which is `none` outside `I` (`Trees.lean:103`). The
  salts enter otherwise only as inputs of `askAll`.
- Delayed attempt `delayedCont₃` (`:645`) / `delayedTry₃` (`:1062`): uniform digests where the
  honest one hashes; salts drawn at the first opening; `programAll` of the salted columns of
  `I₁`, `mid₃`, `programAll` of those of `I₂ \ I₁`. It reads columns at opened positions only
  (`openedEntries … (fun j _ => rows j)`).
- Bad event `OpenTrace.Bad` (`:153`): two leaf inputs coincide; or one was in the cache when
  the first opening starts; or the input of a position outside `I₁` is in the cache when the
  second opening starts; or the input of a position outside `I₁ ∪ I₂` is in the final cache.
  The four cover every way the two runs can part: I checked each `Unasked`-failure branch of
  `expect_honestTail_le` and `expect_honestCont₃_le` lands in one of them
  (`:253-262`, `:727`, `:757`, `:764-774`, `:781`), and a failed programming is one of them too
  (a key already cached).
- The bound on `Bad` (`openTail_bad_prob_le`, `:504`): up to the end of `mid₃` it is the trace
  of `Trees.lean` with `mid₃` as last phase (`openTail_map_fst`, `delayedTail_bad_prob_le`);
  for `post`, `coord_prob_le` (`Trees.lean:616`) averages over the salt of one position `j`:
  the set `lateSalts` of values that would be bad has at most `q₃ ℓ` elements
  (`ncard_lateSalts_le`, one per new leaf entry of `post`, by injectivity of `enc · row`) and
  its law does not depend on `s j` (`toOuterMeasure_lateSalts_congr`: if `j ∈ I₁` or `j ∈ I₂`
  the set is empty, otherwise neither `mid₃` nor `post` nor the programmed entries read
  `s j`). `coord_prob_le` itself is right: split the tuple at `j`, replace the coordinate by a
  fixed one under `hinv`, exchange the two expectations.
- In `delayedCont₃_bad_prob_le` the draw of the salts is moved after `mid₁`, `mid₂`
  (`PMF.bind_comm`), which is legitimate because in the *delayed* game nothing before the
  first opening reads them. This is the point of the hop; it would be false in the honest
  game and is not used there.
- `delayedLeaves₃_cache_error_bound` (`:944`): `EventClose` two-sided, from the two couplings
  and the bound on `Bad`; `Pr_honest[T] ≤ Pr_delayed[T ∨ Bad]` and
  `Pr_delayed[T ∧ ¬Bad] ≤ Pr_honest[T]`. Both directions present, no factor lost.

**Several attempts on one cache** (`honestLoop₃_cache_error_bound`, `:1455`). Induction on `c`.
The first attempt is one `honestCont₃` whose *last phase* is the rest of the honest loop (for
fixed later salts) followed by the observer (`honestEnd₃_succ`, a rewriting that I followed
through its four cases), so the leaf queries of the later honest attempts, `c·m` of them, are
charged as guesses against the first attempt's hidden salts. After the hop the first attempt is
`delayedTry₃`; if it failed, the cache has at most `m` more leaf entries (the programmed
leaves of its first opening, `count_of_delayedTry₃_none`, which uses `q ℓ = 0` of the stages),
and the induction hypothesis is applied at `a + m` on *every* cache a failed attempt can leave
(`afterTry_eventClose`). The arithmetic [computed by hand]:
`m(a + cm + q₃) + C(m,2) + cm(a + m + q₃) + C(cm,2) + C(c,2)m² =
(c+1)m(a + q₃) + C((c+1)m, 2) + C(c+1, 2)m²`, using `C(x+y,2) = C(x,2)+C(y,2)+xy`. The
statement's three terms are these. The entries of discarded attempts are therefore charged,
here for the leaf oracle (and in `JunkLoop` for the rest, B3).

After a failure in the third stage the observer and the later attempts get nothing of the
failed attempt: `tryPost₂ … none = rest` ignores its `salts` argument. The salts of `I₁` were
given to `ch₃₀` only; what `ch₃₀` asked stays in the cache, which no one reads.

The counting under `openTail_bad_prob_le` is that of `Trees.lean`, which I read to the bottom
(`badSalts :692`, `exists_badSalt_of_bad :705`, `toOuterMeasure_badSalts_congr :739`,
`ncard_badSalts_le :781`, `delayedTail_bad_prob_le :839`): a bad trace has a position `j`
whose own salt is in a set of at most `j + c₂ + q₃` values (a collision is charged to the
larger index, which gives `C(m,2)`; a closed leaf input that equals an opened one is a
collision, `:725-729`), and the law of that set does not depend on the salt of `j` (opened
`j`: the set is fixed before the opening; closed `j`: `delayedTail` reads `s` through the
opened entries and `reveal I s` only, `:759-769`).

Nothing found. Notes only: the third term has `m·m` where `m·|I₁|` would do (said in the
header); the hop is from honest to delayed leaves, and "two row vectors that agree on the
opened positions give close views" is still not a stated theorem (review 1 m5, unchanged) —
the later simulator statements do not need it in that form.

### B2. `HiddenRun.lean` [read whole file]

Sound. It is the coupling of `Program.lean` for a challenger that also draws and programs
(`expect_run_le_of_hidden`, `expect_run_ge_of_hidden`). The four constructors, in both
directions:
- `query` at a key not hidden: same lookup in both caches (`hsame`), same continuation; at a
  hidden key: the run on `r` takes a fresh answer and its cache is not `Unasked` from then on
  (`one_le_expect_run_of_asked` / `expect_run_eq_zero_of_asked`, by induction, a run only adds).
- `draw`: same coins.
- `program` at a hidden key: fails on `l`, succeeds on `r` and makes `r` not `Unasked`; at a
  key not hidden: both install or both fail (`f none ≤ 1 ≤ g none`, resp. `g none = 0`).
The hypothesis `hnone` (a failed run on `r` scores `1`, resp. `0`) is the right price: after a
failure the cache is lost, so "a hidden input was taken" cannot be read from the outcome; the
header says so and the users pay `Pr[none]`. `fresh_of_mem_support` and `log_hit_prob_le` (a
union bound over the entries of one oracle in a fixed cache) are as stated. No hypothesis is
vacuous; no direction is reversed.

### B3. `JunkLoop.lean`: the expectation algebra of `expect_junkLoopEnd_le` and `expect_plainLoopEnd_le` [read both bodies line by line]

Sound. What review 5 left ("the 200 lines of expectation algebra of each") was followed. For
`expect_junkLoopEnd_le`, step `c + 1`:

1. The first draw `x` is split off (`expect_piLaw_succ`); `hstar x` is the claim
   `LHS_x ≤ (RHS_x + c·ε) + hit_x` with
   `hit_x = E_{o ∼ (J x).run l} E_{o' ∼ B (π x)} 1[junkHit l o'.cache](o)`.
2. `expect_mix_run_bind` moves the expectation over the later draws inside the run of `J x`
   (Tonelli, `expect_comm`). A failed `J x` contributes `0` on the left. Otherwise the cache
   is `hk ++ l` with `hk` fresh (`exists_fresh_append_of_run`); the hidden list becomes
   `hk ++ h`, and `Unasked (hk ++ h) r` holds because the keys of `r` are keys of `l`
   (`HiddenIn.mem_keys`) — the direction is right.
3. `R (π x)` is run on `hk ++ l` and on `r` under `expect_run_le_of_hidden` with scores `f`
   (the rest of the first loop) and `g` (the rest of the second loop, `+ c·ε`). The budgets are
   carried as guards `Gl`, `Gr`: the coupling asks for `f ≤ g` on *all* related caches while the
   induction hypothesis holds only within the budget, so `f` is cut to `Gl` and `g` gets `1`
   outside `Gr`; `hLg` and `hRg` then remove the guards because every reachable cache
   satisfies them (`hl`, `hr`). I checked the four obligations of the coupling: `f ≤ 1`;
   related caches (pass: `expect_run_le_asked`; fail: the induction hypothesis at
   `hk ++ h, l₃, r₃` with budgets `l₃ + c·foot ≤ qL + foot` and
   `r₃ + c·footC + footP + q₃ ≤ qK`, both by `omega` from the guards and `hlb`, `hrb`);
   `1 ≤ g none` (`1 + c·ε`); and `1 ≤ g` once a hidden key is in the cache
   (`one_le_expect_run_of_asked`, the score is `φ + 1[¬Unasked]`).
4. Back from `hk ++ h` to `h`: `1[¬Unasked (hk ++ h) K] ≤ 1[¬Unasked h K] + 1[junkHit l K]`
   (`indicator_not_unasked_append_le`), and the second summand, averaged over the rest of the
   second loop, is `E_{B (π x)}[…]` *by the definition of `B`* (`:295-297`: the later draws,
   `R z`, the later attempts, and the last phase `K`). So the cache that must miss the junk is
   the final cache of the whole rest of the second game, as review 5 said from the set-up.
5. `E_x[hit_x] ≤ ε` is `JunkGuessMix` at `l` (within `qL`, `hl0`) and `B` (within `qK`,
   `hBcount`, where both branches of the first attempt are bounded). `(c + 1)·ε` follows.

`expect_plainLoopEnd_le` is the mirror with `expect_run_ge_of_hidden`, the score
`1[Unasked h]·φ` on the right loop and `elim 1` on a failure of the left; its one extra case
(a failed `J x`) is bounded by `1` on the left-loop side, correctly.
`junkLoopEnd_plainLoopEnd_eventClose` starts both at `h = []` (so the `Unasked` indicators
are trivial, `hnil`) and pays `Pr[none]` of both loops in both directions: slightly more than
needed, never less. `junkGuessMix_of_fibre`: on the fibre `π x = z₀` the law `B z₀` does not
depend on `x`, so the two expectations commute and the hypothesis for a fixed cache applies;
off the fibre the hit is `0` by `hoff`. No circularity (the recursion is structural in `c`).

### B4. `PallasRows.lean` steps `factor`, `operands`, `projection`, `mixing`, `bround` (and `terminal`, `final`); `Fp64Rows.lean` `Inv.equation` [read]

Sound. `PInv` (`PallasRows.lean:374`) is a conjunction of statements "this form of the
verifier's state evaluates to this clear value on every pad vector that begins with the words
drawn"; each field is guarded by the flag that gives the form a meaning. I read the definitions
of the steps (`facStep` … `finalStep`, `:263-356`) against the invariant's fields, with one
question: can a later step leave a stale form with its flag still set?

- `prod g` and `fac g j` are stated against the *tables* (`tableAt st.point (table g j)`), not
  against other forms, so overwriting a factor (`facStep`) cannot break a product formed
  earlier. Everything that reads `point` is cleared when `point` changes (`toRounds` in
  `linStep`, `gateStep`); `proj`, `bOk`, `tOk`, `out` are cleared by `toFactors`; `eta` is set
  only by `projStep`, whose two branches either set `proj` afresh or clear it; `header` resets
  to `init`. `checks` and `starts` hold forms that were proved zero / products when appended
  and depend on no flag. I found no path that keeps a guarded form past the change of what it
  is stated against.
- `factor`: `m − π n = tableAt …` gives `(unmask m n).eval`; with `j = 0` it starts the product
  at `count = 1`. `operands`: under the guard `count g = j ∧ 0 < j ∧ facOk g j`,
  `(product x y n).eval π = (x − π n)(y − π(n+1))` when `π(n+2) = π n · π(n+1)`, which is
  `prod·fac` by the hypothesis, hence `∏_{i<j+1}`; the two new checks are `x − π n − prod` and
  `y − π(n+1) − fac`, zero. Without the guard the group loses its product (`count := 0`).
- `projection`: needs nothing but the invariant. The new check `∑_g prod g − claim` is zero
  because the claim at `point.length = gateRounds` is `∑_g ∏_j tableAt …` (`gateSum … 0`), and
  `ready` gives every group its full product. `proj` evaluates to
  `linear + ∑_g ∑_j η^(offset g + j + 1) · tableAt(g,j) = ∑_s words s · v s` by
  `Gate.tableAt_table` and an exchange of sums; the exponents are those of `GState.words`.
- `mixing`: `∑_k eqW mix k · π(s_k + 2) = ∑_k π(s_k)·(π(s_k+1)·eqW mix k)` by the `starts`
  field; `bOk` records `starts.length ≤ 2^batchRounds`, which the sum over the cube needs.
- `bround`: the usual sumcheck step (`evalRound_cubeSum`), with the tables depending on `π`.
- `terminal` [computed by hand]: the fifth check
  `d·e − π(n+2) + τ·π(n+5) + τ·e·π(n+3) + d·π(n+4)` with `d = a − τa'`, `e = b − b'`,
  `π(n+2) = ab`, `π(n+5) = a'b'` is `0`; the sixth is `left·right − bclaim = 0` at zero
  remaining rounds. `final`: `out = proj + ∑ η^(k+1)·check_k = proj`.

The hypotheses of the steps (`hm`, `h`) are of the form "the message is the clear value under
pad word `n`" and would be false for a word not drawn; they are discharged, not assumed, in
`PInv.next` (`PallasBridge.lean:226-395`) from `Kind.Sent` and `st.n = l.length`, case by case
(I read all cases). What stays a hypothesis there is `hrel` (the relation as the gate sum),
which is review 4/5's M-A, unchanged.

`Fp64Rows.lean` `Inv.equation` (`:748-811`) [re-derived by hand]: with `W`, `D` the two tables
at the point, `m_i` the masked folds with weights `w_i`, `S = start − cubeSum`,

    folds:   ∑_i w_i (clear_i − m_i) = W·D − ∑_i w_i m_i     (h1, `sum_foldWeight`)
    rounds:  padSum                                            (h2)
    columns: tw₂ · S                                           (h3; weight −tw₂·mix_k on clear_k − masked_k)
    target:  value − ∑_i w_i m_i,  value = W·D + tw₂·S + padSum  (`Inv.value` at 0 rounds, `defect_eq`)

and the three sum to the target. The step "signed bits of a masked value give clear − masked"
is `fieldSum_signedBits_masked` with the range hypothesis (`I.fold … .1`, `I.column_lt`), so
no wrap-around is hidden. The hypotheses `hcol`, `hround`, `hfold` are the fields of
`Bridge.Layout` (`:891`), which is a hypothesis of `coordinate_before`; reviewed before
(review 5 Part B); I did not re-open where `Layout` is discharged.

### B5. `ShadowFreeRust.lean` lines 1–755 and 856–912; `PruneComplete.lean` whole [read]

**`ShadowFreeRust.lean`.** Sound as far as its own content goes. The file proves that two
prover states which differ in the "shadow" blocks (the unsqueezed part of each wide challenge
and the tapes that complete a stage after its loop stopped) have the same runs. What carries
meaning is `RustEq` (`:74`), the relation "the decoder reads the wide challenges `c`, `c'` of
round `i` alike": block `0` before round `n`; the first `groupWidth g` blocks for a group of
field coins; the *set of positions* `loopPos` for the two groups of positions. I checked that
each claim of "not read" is backed by a lemma about the actual decoder and not by the
definition of the relation:
- `rustEq_of_agree` (`:96`): agreement on the squeezed blocks gives `RustEq`, through
  `loopPos_congr` for the positions (needs `hk : groupWidth ≤ k`, a hypothesis of the
  endpoints, and it is the reason a squeezed block is a block of the wide challenge);
- `sameRead_of_relFrom` (`:163`): `RustEq` round by round gives `Decoder.SameRead` for
  `rustDecoder` and `rustCode`, field by field (header, step list, tape, frame coins, the two
  stop tests through `zeroBad_congr`, the two position maps), each from a congruence lemma of
  the decoder (`rustDecoder_dec_congr`, `rustDecoder_decH_congr`, `rustFrame_coins_eq_of`);
- `loopPos_fill_congr_of_stop` (`:350`): once the loop has stopped on the squeezes `D`
  (`posStop q (D.map posOfBlock) = true`, `D.length ≤ K`), what completes the round is not read
  (`loopPos_congr_of_stop`); used with the stop rule of the *chain* (`stop₂`, `stop₃`), which
  is evaluated on the squeezes common to both states, so the number of squeezes — which an
  observer sees — is the same by hypothesis and not by this lemma;
- `relFrom_stage₂` (`:388`), `relFrom_pos₁`, `relFrom_stage₃`, `relFrom_stage₃_run`,
  `relFrom_three`, `relFrom_run` (`:591`), `relFrom_run₁₂`: list bookkeeping (`regroup`,
  `take`/`drop`, lengths by `omega`) that glues the three stages; `posStop_drop_append` is
  monotonicity of the stop rule in more squeezes in front (the `E₀` of the header's last
  section). The case split of `relFrom_run` on `stage₂.sum ≤ b₂.length` is exhaustive, and in
  the short case `hend` forces `stop₂`.
- the endpoints `sqProver₃_sameRuns_rust`, `fullProver₃_sameRuns_rust` (`:860`, `:885`) are
  `sameRuns_loopProver₃` / `sameRuns_rulesLoopProver₃` applied to `sq_loopParts_rust`, for
  every test `good`; hypotheses `hk`, `hq : 0 < queries₁` only.
The names do not say more than the statements. I did not read `ShadowParts.lean` /
`ShadowFree.lean` (`SameRead`, `LoopParts`, `SameRuns` are taken as defined there), nor lines
755–856 again (review 5).

**`PruneComplete.lean`** (alternative check; not the pinned design). Sound.
- `coinFree_mono` (`:84`): fewer singles keep `CoinFree`: the family of the fixed uppers is
  restricted along an inclusion (`LinearIndependent.comp` with an injective map) and
  `carryFixed` is monotone. Right direction.
- `level₁CheckPruned_fail_prob_le` (`:129`): `good_fail_prob_le` with `prune … (fixedSingles …)`
  in the place of `fixedSingles`, the same coins and counts; the union bound has the same five
  events as the design's lemma, and `hsub` (`:287-330`) puts every single of `singlesList`
  that is not a row either among the pruned fixed singles or among the singles with a coin
  (which are *kept* in the set whether or not they are rows; `Good` is antitone in the set, so
  this only makes the hypothesis stronger than needed). The count `155822` is `decide`.
- `goodCheckPruned_fail_prob_le_goodCheck` (`:471`): monotone from
  `goodCheckPruned_of_goodCheck`; `coinFreeBadPruned_subset` (`:503`) from `coinFree_mono`.
  Both in the right direction (the pruned check fails less often).
- `recovery_value_eq_row_iff` (`:520`): an `iff` whose content is the `mpr`
  (`recovery_row_eq_value`, the `decide +kernel` fact of `CoinFreeCoincide`).
- The numerals: `74 + 57·2^15 + 155822` over `2^128` as in the design's bound; `825/10^12` is
  `recovery_extraWide_prob_le`.

**n-B1 (NOTE).** `recovery_goodCheckPruned_fail_pins_indep_prob_le` (`:591`) is conditional on
`CoinFreeIndepPruned beta128 recoveryS (2^17) (2^16) 5`, which is unproved and for which the
only evidence is a sample (`:25-29`); the header says so. If the hypothesis is false the
theorem says nothing. It is not on the path of any pinned statement of the design.

**n-B2 (NOTE, stale prose).** The header of `PruneComplete.lean` (`:33-40`) presents
`1036/65509` as the proved number for the pruned check and says "pruning does not improve this
number". Since `PruneStruct.lean` the proved number is `687/10^6`
(`recovery_coinFreeBadPruned_tier2_prob_le`), and pruning does improve a proved bound (by the
`rowValue` term, `2/10^6`). Fix: one sentence in the header of `PruneComplete.lean` that
points to `PruneStruct.lean`.

**n-B3 (NOTE, stale prose).** `PQZcash/Hinoki/Blake3.lean:44-48` says of the prover's secret
seeds that "they serve hiding, which nothing here proves". True of that file; but the seeded
prover is now the subject of the headline (`fsOpenSeededGame`, `RecoveryFinal.lean:186-197`),
where the salts come from two seeds through the stream oracle. The pads, by contrast, are
exactly uniform in the model and derived from a seed in the Rust; `RecoveryFinal.lean:394-396`
discloses this. Fix: a pointer in `Blake3.lean` to the ZK tree.

## Part C. One cross-check by running the Rust [ran]

Toolchain: `cargo 1.100.1`, the workspace pins `1.97.1` (installed). No network was used
(`--offline --locked`). Nothing was written under `zakura-core`.

**C1. The Rust's own policy test, unmodified source.**

```
cd zakura-core/common
CARGO_TARGET_DIR=<scratch>/review6/target \
  cargo test --offline --locked -p zakura-hinoki --lib smaller_compact_profile -- --nocapture
```

Output: `test pcs::beep::tests::smaller_compact_profile_counts_distinct_queries_and_mask_views
... ok`, `1 passed; 0 failed` (build 19 s). That test asserts, for
`Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10]))`: queries `(37, 28)`, lists
`(4780, 430)`, `fold_work (17, 16)`, `batch_work (13, 9)`.

**C2. The 18 widths in the order the prover searches, from a run of `prove`.** `Policy` is
`pub(crate)`, so a scratch program that depends on the crate by path cannot call it. I copied
the workspace without `target` to
`<scratch>/review6/zcopy/common` (`rsync -a --exclude target`)
and changed the copy only, in `crates/hinoki/src/pcs/beep/mod.rs`: one `eprintln!` of `bits`
and the phase as the first line of `Transcript::work` (the only place the opening searches or
checks a nonce), and one test `review6_recovery_policy_work_bits` that builds
`Policy::new(15, [6, 8], 18, 3, 29_853, Some([14, 10]))` (the profile of
`orchard/.../recovery/proof/mod.rs:36-42`, `29853` the headline's bound on the words), masks and
commits a message of `29853` words, and calls `prove` and then `verify` of that module.

```
cd <scratch>/review6/zcopy/common
CARGO_TARGET_DIR=<scratch>/review6/target2 \
  cargo test --offline --locked --release -p zakura-hinoki --lib \
  review6_recovery_policy_work_bits -- --nocapture
```

Output (log `<scratch>/review6/cargo_test2.log`):
`packed_log=15 data_words=29853`; the prover's 18 calls of `work`, in order,

```
13 batch, 17 fold, 13 batch, 17 fold, 13 batch, 17 fold, 13 batch, 17 fold, 13 batch,
18 query, 9 batch, 16 fold, 9 batch, 16 fold, 9 batch, 16 fold, 9 batch, 18 query
```

`proof bytes=42864`; the verifier's 18 calls print the same sequence; `verify` returns true;
`test result: ok. 1 passed`. This is `recoveryBits =
[13,17,13,17,13,17,13,17,13,18,9,16,9,16,9,16,9,18]` (`RecoveryPolicyBits.lean`), value for
value and in the same order. Review 5's reading (A1) is confirmed by execution.

C2 alone is the opening at `packed_log = 15`; C3 runs the real Recovery key.

**C3. The number of searches of a whole Recovery proof, from a run of the Rust's own Recovery
test.** In the same copy I added one `eprintln!` as the first line of each of the two
functions through which every search of the prover goes [read: `grep '\.grind(\|grind('` over
`crates/hinoki/src`]: `Blake3Transcript::grind(bits)` (`transcript/mod.rs:93`; called by the
compact challenges `pcs/mod.rs:546` and by the opening `pcs/beep/mod.rs:667`) and
`sumcheck::grind` (`proof/reductions/sumcheck.rs:58`, `WORK_BITS = 10`; called at
`prover.rs:66`, `sumcheck.rs:142`, `masked_pallas.rs:222`). Then the unmodified test
`recovery_binds_public_inputs` (`orchard/src/circuit/halo2/recovery/testing.rs:224`), which
builds the Recovery fixture with the pinned key and `PROFILE`, proves once and verifies:

```
cd <scratch>/review6/zcopy/common
CARGO_TARGET_DIR=<scratch>/review6/target2 \
  cargo test --offline --locked --release -p zakura-orchard --features recovery-circuit \
  --lib recovery_binds_public_inputs -- --nocapture --test-threads=1
```

Output (log `<scratch>/review6/cargo_test3.log`; build 49 s,
test 2.5 s, `1 passed`): 414 searches by the prover, in this order,

```
40  x sumcheck-grind bits=10                                   (circuit transcript)
356 x transcript-grind: 5, 2 x306, 8, 6, 2 x22, 4, 2 x22, 9, 2  (compact proof)
18  x transcript-grind, each preceded by its beep-work line:
      13,17,13,17,13,17,13,17,13,18,9,16,9,16,9,16,9,18          (opening)
```

and then the verifier's 18 `beep-work` lines with the same widths. Compared with the Lean:

| Lean | Run |
|---|---|
| `414 = 356 + 18 + 40` (`recovery_site_counts`) | `356 + 18 + 40 = 414` |
| `hinokiCompactBits = replicate 351 2 ++ [4, 5, 6, 8, 9]` (`Blake3OpenWork.lean:252`) | 351 searches of 2 bits and one each of 4, 5, 6, 8, 9 |
| `recoveryBits` | the 18 widths, same order, now from the pinned Recovery key itself |
| circuit searches: cap `2^10 · m`, 40 of them | 40 searches of `WORK_BITS = 10` |

No mismatch. `hinokiCompactBits` is a multiset in the Lean (`closedSites_perm` is a `Perm`), so
the order of the compact searches was not compared. What this run does not check: the bytes
hashed by a search, the order of message and nonce (disclosed as different,
`RecoverySites.lean:68-72`), and the number of samples per step.

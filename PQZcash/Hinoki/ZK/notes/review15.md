# Review 15: the first tree without salts, trusted definitions only

Reviewed: the trusted definitions of the game whose first tree has no salts against the Rust at
upstream `18b3a519`. Its should-fix items S1–S4 and its notes N1–N7 are addressed in this branch
(N3 and N7 by documentation).

Under review: the first version of the game without salts at level 0 (37 files), read only. Rust:
`zakura-core/common` at `18b3a519`, read with `git show` only. Rust line numbers are at
`18b3a519`. Lean places are given by file and declaration.

**Counts: 0 BLOCKER, 4 SHOULD FIX, 7 NOTE.**

## How I checked

* **Leaf hashing.** I read the leaf hashing of `pcs/commitment.rs`, the BLAKE2s lanes in
  `transcript/blake2s_avx2.rs` (`hash_lanes`, `hash_padded`, `hash_blocks`) and the transcript
  helpers of `pcs/beep/mod.rs` (`fields`, `framed_bytes`, `final_rows`, `positions`). I also read
  `absorb_fields` in `transcript/mod.rs`.
* **The two commits.** I read the commit of level 0 (`pcs/mod.rs:267`), the commit of level 1
  (`beep/mod.rs:1261`) and the opening (`beep/mod.rs:1290-1320`).
* **The upstream commits.** I diffed `e10e6383` (#1072) and `20223ea8` (#1382) against their
  parents, and checked their ancestry with `git merge-base`:
  * `9e958c4c` and `8fd5d966` are before `e10e6383`, so both trees are salted at those revisions.
  * `e10e6383` and `dfe5dda7` are ancestors of `18b3a519`.
  * Between `e10e6383` and `18b3a519`, the leaf, salt and opening code changes only for
    performance: in-place hashing in #1397, workers filling the stream in #1393. The bytes are the
    same.
* **The Lean.** I read every new trusted definition in full, and the main theorem statements.
* **Scans of the added lines.** I scanned for `sorry`, `native_decide`, axioms, `csimp`,
  `set_option`, local paths and hashes, development labels, doc comments and line length, and
  compared the pins in `TrustBoundary.lean` with those of the salted counterparts.

## 1. The oracle: `Blake2sOracle`, `blake2s`, `blake2sCall`, `LeafKind.personal`, `saltedLeafBytes`, `plainLeafBytes`

**No finding (faithful).**

* **One oracle is two random functions.** The domain `LeafKind × List UInt8` (`blake2s`,
  `Blake2s.lean`) is the disjoint union of two copies of `List UInt8`. A uniform function on it
  restricts to two independent uniform functions.
* **No collision between the kinds.** `blake2sCall` (`Blake2s.lean`) maps `(kind, x)` to
  `.personal kind.personal x`. `LeafKind.personal_injective` and
  `plainLeafBytes_ne_saltedLeafBytes` (`Trees.lean`) rule out a collision across kinds. A cache
  entry of one kind never answers a query of the other.
* **The budgets.** `q .merkleLeaf` now counts both kinds. Every bound term that uses it is
  conservative:
  * `Λ`'s `c m₂ (q₁ ℓ + q₃ ℓ)/|Salt|` counts plain queries against salted columns, which can never
    match.
  * `m₁ · qB ℓ · δv` counts salted entries against plain columns, which can never match.
  * The `StageGuess` budget of tree 2 adds `m₁` for the plain columns (`htree₂` of
    `fiatShamir_plain_root_error_bound`, `FiatShamirPlainRoot.lean`).
* **The bytes are the Rust's** (`commitment.rs:957-971` `hash_leaf`, `:860-911` batched):
  * Personalizations: `HinokiL1`, `HinokiA1` and `HinokiN1` (`commitment.rs:744-746`), with
    unkeyed default parameters (`tree_domain`, `:740`).
  * A salted leaf hashes the salt first, then each field element as `to_bytes` =
    `u128::to_le_bytes` (`binary_field.rs:55-57`).
  * The in-place batch path hashes `F::slice_bytes`, the in-memory LE bytes, which are the same
    (`binary_field.rs:70-76`).
  * The Lean side is `ByteCodec.encodeList` at width 16, which is pre-existing.
* **Padding: the hashed length is the true length, not the padded one.**
  * `hash_leaves_batched` passes `salt_bytes + LANES*16` (`commitment.rs:902`), for example 160
    for a salted column of 8 lanes in a 192-byte buffer.
  * `hash_lanes` sets the counter to `min((block+1)*64, len)` and sets the last flag when that
    equals `len` (`blake2s_avx2.rs:501-528`).
  * A plain column of 16 lanes is 256 bytes, which is whole blocks, and is hashed in place.
  * So the model's input, `encodeList row` or `salt ++ encodeList row`, is exactly the hashed
    message.

## 2. The new games and formats

### `fsPlainRealGame`, `plainChoose₁/₂/₃`, `plainOutput`, `plainSalts`, `secondPositions` (`FiatShamirPlain.lean`)

**No finding.**

* **Order of the stages.** All `2^h₁` plain columns are hashed as ordinary leaf queries before the
  first stage (`askAll`). This is the order of the Rust: commit level 0 (`pcs/mod.rs:267`), then
  absorb the root.
  * Equal columns get equal digests through the cache, as in the Rust.
  * The salted columns of tree 2 come at stage 2. The Rust commits level 1 inside the level-0 loop,
    before the level-0 query (`beep/mod.rs:1261`).
* **What is published.** `plainOutput` publishes `plainSalts σ`: `none` on tree 1 and the
  revealed salts of tree 2.

### `blake2sPlainLayoutFormat₃`, `PlainOpening`, `Merkle.Opening.toPlain`, `plainOpeningEntries`, `Blake2sPlainProof₃`, `keepRows`, `plainFirstOpening`, `plainLayoutProver` (`Blake2sPlainOpen.lean`)

**No finding.**

* **What the proof publishes.**
  * The first opening has the columns at the opened tree-1 positions in increasing position, plus
    `paths₁`, and no salt.
  * The last opening has the tree-2 columns with their salts.
  * Rust: `transcript.fields(queries*width)` at level 0 (`beep/mod.rs:1299-1300`); `indices` is
    sorted by the `BTreeSet` in `positions` (`:826-832`); then `framed_bytes` of the siblings
    (`:1303`); salts only `if salted(level)`, with `salted(level) = level > 0` (`:87-89`,
    `:1306-1312`).
* **What the transcript absorbs.** `plainOpeningEntries` is each field as one 16-byte message,
  then each sibling as one message.
  * This is `absorb_fields`, one `absorb_slice` per field (`transcript/mod.rs:59-64`; the batched
    path keeps the same framing), followed by `framed_bytes` (`beep/mod.rs:788-798`).
  * `openingEntries_eq_plain` shows it is exactly the salted entries without the trailing salts.
    This matches the #1072 diff, whose only transcript change is that the level-0 `framed_bytes`
    of the salts is skipped.

### The placeholder salts (`keepRows`)

**Sound for the one instance used. NOTE N3 below.**

The opening `plainFirstOpening … (keepRows _)` that carries the zero salts reaches three
consumers:

* **(a)** `lay.inputs₃`. For `Rules₃.layout`, `inputs₃` calls only `R.q₃`
  (`Blake2sChains.lean`), and `plainRules.q₃` reads only `o.toPlain` (`WorkChainsPlain.lean`).
* **(b)** `publish`, which applies `.toPlain`.
* **(c)** the prover. `plainLayoutProver.next₃ = P.next₃ … (keepRows _)`, and `rulesProver₃`'s
  `next₃` goes through `R.q₃`. Its `msg₃` and `opened` take no opening.

Other places:

* `plainFormat`'s `inputs₃` passes `fun _ => none`. The plain format ignores `σ` there.
* `keepRows` matters only for `openedRowsAt`'s filter: it keeps every opened column, as the Rust
  does.
* The only instantiations of `blake2sPlainLayoutFormat₃` use `L.plainRules.layout`
  (`keyPlainRealGame` and `keyPlainSimGame`, `KeyPlainRom.lean`;
  `recovery_rust_plain_rom_close_of_columnGuess`, `RecoveryPlainRom.lean`).

So no consumer reads the zero salts.

### `WorkChainLayout.tail₃E`, `q₃E`, `plainRules` (`WorkChainsPlain.lean`)

**No finding.**

* `q₃E` with `E = openingEntries o` is `q₃` by `rfl` (`q₃_eq_q₃E`), so only the steps of the
  opening changed.
* `E` comes after `steps₂` and the second root, as in the Rust: root of level 1, pins and query
  work before the level-0 opening, then the columns and siblings.

### Simulator: `fsPlainSimGame`, `plainSimAttempt`, `plainPass`, `plainOpenedEntries`, `plainOpened` (`FiatShamirPlainForget.lean`); `keyPlainSimGame` (`KeyPlainRom.lean`)

**No finding.**

* **It uses public information only.** It reads the simulated view (`F.opened₁`, `F.openedRow₁`,
  `F.opened`, `F.openedRow`), draws its own `d₁`, and runs `fsPass₃` of `plainFormat F d₁`.
  * It takes no state, witness or pads.
  * `keyPlainSimGame` takes no `Cm`, `M₀`, `Sat`, `w` or `Src`; `P` and `D` are public.
  * `sim = (uniform _).map (workSimView₃ … x)` is the same simulator as `keySimGame`.
* **The bookkeeping.** `plainOpened` takes the opened positions of either opening, restricted to
  tree 1. The closed columns are left unprogrammed, which is the forget step, charged as `εg`/`εd`.

### Seeds: `fsPlainSeededGame`, `plainSeedInput`, `plainSaltExpand` (`FiatShamirPlainSeed.lean`, `Blake2sPlainBound.lean`)

**No finding. NOTE N5 below.**

* **One seed per attempt, for tree 2 only.** The Rust draws one `random_seed()` per commit of
  level 1, from `SysRng` (`beep/mod.rs:536-556, 1261`). Level 0 is committed with `None`
  (`pcs/mod.rs:267`).
* **The salt of column `j` is block `j`.** In the Rust it is `row_salts(seed, j, 1)`, bytes
  `[32j, 32j+32)` of `suite::salts(seed)`, which is block `j` (`commitment.rs:793-799, 1116-1126`;
  `suite.rs:39-41, 139-176`). This matches `plainSeedInput s i = (s, i)` with
  `plainSaltExpand h₂ B j = B[j]`.
* **The block count.** `nb = saltBlocks h₂ = 2^h₂`. The Rust derives salts for every column of level
  1 when it commits (`commitment.rs:133, 1020`).

### Per key: `keyPlainRealGame` (`KeyPlainRom.lean`)

**Faithful except for one docstring claim (S2).** It is `keyRealGame` with:

* the plain format and `plainRules`;
* leaves `plainLeafBytes`;
* one seed for tree 2;
* the same state law (shadow-free), `workGood`, stop rules and searches.

### Hypotheses: are they satisfiable, or vacuous?

None is contradictory: each is an upper bound on a probability with a free `ε`, so `ε = ⊤`
satisfies it. Non-vacuity holds as follows.

* **Generic theorems.**
  * `fiatShamir_plain_forget_error_bound`: `PlainPassFail`, `PlainSimFail` and `PlainJunkGuess`
    are discharged in `fiatShamir_plain_root_error_bound`. They come from `hroot`
    (`rootGuess`), `OpenClean` (`openClean_of_shape`) and `StageGuess`
    (`merkleLevels_stageGuess`), which are all existing instances.
  * `fsPlainSeededGame_error_bound`: every hypothesis is discharged in
    `blake2s_plain_seeded_close`:
    * `hinj = 0`;
    * `plainSeedInput_hit_prob_le`;
    * `plainSaltExpand_uniform`;
    * `rowSalts` is not the transcript oracle or the leaf oracle, by `decide`;
    * the trees ask no `rowSalts`.
* **Per-key `hleaf` (`KeyPlainLeafLaw`).** Witness: `δv = δp = |F128|^-16`, from
  `LeafRoom.leaf_value_prob_le` and `leaf_pair_prob_le` (`LeafRankMembers.lean`). The
  pair bound needs distinct points, which `bitsPoint` gives for `h₁ ≤ n`. The S′ region is at the
  start of the message (`dataOf`, `KeyOpening.lean`), so even column 0 (the zero point,
  coefficient 0 of each lane) is a pad, as in the Rust (`compact_mask.rs:8-11`).
* **Per-key `hrow` (`KeyPlainColumnGuess`).** It is not discharged. It is a guess of a closed column
  given the view within `qK`, and does not read the published siblings. That is right, because
  in the hybrid those are the independent uniform `d₁`.
  * The existing `rust_withPoints_leaf_expect_prob_le` gives the expected shape, about
    `|F128|^-8` per column.
  * I found no reason it is unsatisfiable. A closed column keeps at least half of its lanes free
    given the view, and the Lean's pad budget (2048 words) exceeds the count of disclosed values
    at every key.
* **Other per-key hypotheses.** They are those of the salted `key_rom_successOnly_…`, already
  discharged per profile.

## 3. Changed literals

**No finding on the arithmetic. The measurement was not reproduced.**

* **`witnessBits = 6488678`.**
  * `firstBit = ⌈6488678/128⌉·128 = 50693·128 = 6488704`. The old value 6488484 gives 6488576, so
    every start moves by +128, as `saplingRecoveryAddresses_starts` and `Below 6488704` say.
  * `endBit = 51037·128 = 6532736`.
* **Data words.**
  * `dataWords = 51037 + 765 + 130 = 51932`.
  * `51840 < 51932 ≤ 51968`, so the key still has 406 data blocks and 422 occupied blocks, and no
    `ε` moves.
  * `policyBits_saplingRecovery` at `occupiedWords 2048 51932` is unchanged.
* **The measurement.** `dfe5dda7` (#1296, the public withdrawal limit) is an ancestor of
  `18b3a519` and touches only the Sapling withdrawal circuit, which fits "+194 bits, one word".
  * `18b3a519` has no literal with these counts; `circuit_description_*` is a digest.
  * So the measured value itself is taken on trust from the probe (`notes/key-profiles-tz.md`).
* **The miniature.** `KeyOpeningInstance.lean` keeps 51931 at `9e958c4c`, on purpose, and says so.
  The other remaining `51931`s all name `9e958c4c`.

## 4. Changes to the meaning of existing statements

* **The leaf budget** (NOTE N1).
* **The Sapling salted endpoints at 51932** (SHOULD FIX S4).
* **The refactor in `FiatShamirOpenRoot` / `FiatShamirWork`.** The new `…_hit` lemmas are added.
  The `…_of_clean` lemmas are re-stated with identical binders and conclusions; I compared the
  `-`/`+` text. **No finding.**
* **`.merkleSaltedLeaf` → `.merkleLeaf`.** `Merkle.OpenedRow.hash` now asks
  `(.salted, r.bytes)` (`Blake2sMerkle.lean`). This is the same call, `HinokiA1` on salt ++ column.
  **No finding.**

## Findings

### SHOULD FIX

**S1. The new trusted definitions of the plain chain are not pinned, unlike their salted
counterparts.**

`TrustBoundary.lean` pins these salted definitions:

* `saltedLeafBytes`, `twoSeedInput`, `fsOpenSeededGame`, `openingEntries`,
  `blake2sLayoutFormat₃`, `blake2sSaltExpand`, `WorkChainLayout.rules`, `Recovery.keyRealGame` and
  `keySimGame`.

The block "the first tree without salts, the format" lists the new trusted
definitions in its header but pins none of them. These are unpinned:

* the games: `fsPlainRealGame`, `fsPlainSeededGame`, `Recovery.keyPlainRealGame`,
  `Recovery.keyPlainSimGame`;
* the format: `blake2sPlainLayoutFormat₃`, `plainFirstOpening`, `keepRows`, `plainLayoutProver`,
  `PlainOpening`, `Blake2sPlainProof₃`, `Merkle.Opening.toPlain`, `plainOpeningEntries`;
* the rules: `WorkChainLayout.plainRules`, `q₃E`, `tail₃E`;
* the salts: `plainSeedInput`, `plainSaltExpand`;
* the leaves: `plainLeafBytes`, `LeafKind.personal`;
* the stages: `plainFormat`, `plainProver`, `plainChoose₁/₂/₃`, `plainOutput`, `plainSalts`,
  `secondPositions`;
* the hypotheses and bound: `KeyPlainLeafLaw`, `KeyPlainColumnGuess`, `keyPlainBound`.

Only the simulator definitions of `FiatShamirPlainForget.lean` are pinned.

This is not a soundness problem; the census passes. But a reader of the trust boundary cannot see
the trusted surface of the new game. Fix: add `assert_axioms` or `assert_computable +choice` lines
for these, as for the salted ones.

**S2. `keyPlainRealGame` overclaims** (its docstring, `KeyPlainRom.lean`).

* The docstring says: "This is the opening of BEEP of `zakura-core/common` at `18b3a519`, where
  `salted(level) = level > 0`".
* What is at `18b3a519` is the treatment of the salts. The rest of the game keeps every known
  difference from the Rust that `recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`
  and `recovery_final_rom_successOnly_finite_security` (`RecoveryFinal.lean`) list:
  * the binding-point transcript;
  * the seed drawn at the start of the attempt;
  * the caps of the searches;
  * `bindWeight`;
  * the S′ region of 2048 words, against the Rust's `PAD_WORDS = 3072`;
  * #1382's weight descriptor, taken only through the free `hdr` / `frame`;
  * the last opening publishing the lane that the Rust omits.
* `key_plain_rom_close_of_columnGuess` (`KeyPlainRom.lean`) states this correctly ("The
  scope and what still differs … are those of …"); the trusted definition does not.
* Fix: "This is the game of `keyRealGame` with the first tree as in the opening of BEEP at
  `18b3a519` (`salted(level) = level > 0`); the other differences from the Rust are those listed
  at …".

**S3. The "NOT SHOWN" line in `TrustBoundary.lean` is out of date** (block "the first tree
without salts, generic steps").

* The header of the "generic steps" block still says "NOT SHOWN: `PlainColumnGuess` at a key, the
  BLAKE2s format without salts at level 0, and every per-key endpoint".
* The next block ("the first tree without salts, the format") shows that format.
* Fix: drop "the BLAKE2s format without salts at level 0" from that line, or refer to the next
  block.

**S4. The salted SaplingRecovery endpoints now match no Rust revision.**

* **The change.** `saplingRecovery_rom_numeric_successOnly_finite_security` (`hdata : … = 51932`,
  then in `KeyOpeningRom.lean`, now in `KeyOpeningRomPlain.lean`) changed. So did the Pallas,
  profile and uncapped endpoints (`51037` witness words, `Below 6488704`).
* **Before.** Their game is `keyRealGame`, with two salted trees and `twoSeedInput`, the Rust
  before `e10e6383`. Before this diff they stated it at the sizes of `9e958c4c`, where both trees
  are salted (`9e958c4c` has no `salted()`; I confirmed it is an ancestor of `e10e6383`).
* **After.** They state it at the data words of `18b3a519`, where tree 0 has no salts. The pair
  (game, size) is now at no revision.
  * At `9e958c4c` the size is excluded.
  * At `18b3a519` the game is not the Rust's.
  * The docstring says "measurements of one honest proof of the Rust … the data words at upstream
    `18b3a519`" without saying that the game bounded is the two-salted one.
* **Concrete consequence.** A profile of the `9e958c4c` Sapling key (51931 words) no longer
  satisfies `hdata`, so the only hypothesis-free per-key Sapling endpoint does not apply to the
  revision whose game it models.
* **Fix, either of:**
  * State `hdata` as the occupancy range `51840 < n ≤ 51968` (`saplingRecovery_occupied` already
    gives 406 blocks). The bound does not depend on the exact count. The profile-level statements
    (`KeyProfiles.lean`) can stay at `18b3a519`.
  * Keep the salted endpoints at `9e958c4c` and say in the docstrings that they are the game before
    `e10e6383`.

### NOTE

**N1. Existing statements: one leaf budget instead of two.**

* Before: the observer had separate budgets `q .merkleLeaf` (plain, unused by the games) and
  `q .merkleSaltedLeaf`.
* Now `q .merkleLeaf` bounds the total over both kinds.
* For the per-key endpoints at "`2^64` queries to each oracle", the class of observers shrinks
  from (≤ 2^64 plain and ≤ 2^64 salted) to ≤ 2^64 leaf queries in all.
* This is a factor of 2 on one budget and harmless, since plain-leaf queries could never help
  against a salted game. But it is a change of meaning, beyond the rename, that no docstring
  mentions.

**N2. Out-of-date Rust citations in docstrings edited by this diff.**

* `saltedLeafBytes` (`Trees.lean`) cites "`hash_salted_leaf` (`pcs/commitment.rs:386-400`)".
  Since `e10e6383` this is `hash_leaf(row, Some(salt))`, at `commitment.rs:957-971` at `18b3a519`.
* The module doc of `Blake2s.lean` and `blake2sCall` cite `pcs/commitment.rs:340-348` /
  `344-348` at `8fd5d966`, while the
  new text beside them cites `e10e6383`.
* `LeafKind.salted`'s "The tree of level 1 has these" is false for the salted chain that is kept,
  whose two trees are both salted.

**N3. The placeholder salts are sound today, but nothing in the types enforces it.**

* `blake2sPlainLayoutFormat₃` takes any `lay : Layout₃`.
* With `(𝔏).rules.layout` in place of `plainRules.layout`, the third stage would silently absorb
  32 zero bytes per opened column.
* The docstring says this, and the two uses are correct.
* Hardening, optional, either of:
  * a lemma or field that `lay.inputs₃` depends on the opening only through `toPlain`;
  * a `Layout₃` variant whose third stage takes a `PlainOpening`.

**N4. Two lines exceed 100 columns.**

* One line of the module doc of `Blake2sTrees.lean` has 119.
* One line of `FiatShamirPlainRun.lean` has 105.
* The summary of the work said all lines were ≤ 100.

**N5. The seed timing is not documented on the plain game.**

* `keyPlainRealGame` draws the seed of tree 2 at the start of the attempt; the Rust draws it at
  the commit of level 1 (`beep/mod.rs:1261`).
* The law is the same, because the seed is private and read only there.
* The salted docs record this (`recovery_final_rom_successOnly_finite_security`); the plain
  game's docs do not.

**N6. Development references in the notes.**

* `notes/drop-salts-lean.md` §7 says "This is U2's `Bad₀`", but neither `U2` nor `Bad₀` is defined
  in the note.
* This is a notes file, not a docstring, so it is not a preflight violation, but it reads as
  development history.

**N7. The closed-column reserve is not modelled, and does not need to be.**

* The Rust's `closed_row_reserve` (`beep/mod.rs:162-164`, `view_count + 16 ≤ PAD_WORDS`) is in no
  Lean statement.
* That is consistent: the Lean argument for `PlainColumnGuess` will rest on its own S′ region and
  counts of disclosed values, not on the Rust's check.
* I mention it only because it is the Rust's own argument that closed columns of level 0 stay
  hidden.

## Preflight on the diff

* `sorry`, `native_decide`, `axiom`, `@[csimp]`, `maxHeartbeats`: none added.
* `set_option`: only `quotPrecheck false` on local notations, as in `KeyOpeningRom.lean`.
* Field defaults: none (`PlainOpenedRow`, `PlainOpening`, `Blake2sPlainProof₃`).
* Doc comments: every new theorem and definition has one. The only declarations without one are
  the existing `instance`s of `Blake2s.lean`.
* Docstrings: no local paths, session labels or local hashes. The cited hashes (`18b3a519`,
  `e10e6383`, `9e958c4c`, `dfe5dda7`, `dd2f4dd1`, `8fd5d966`, `9193b6fe`) are all upstream
  `zakura-core`.
* Pins: all new `assert_axioms` use fully qualified names. The census-suffix endpoints are pinned;
  the unpinned new theorems are helper lemmas (`plainChoose*_queryBound`, `plainSaltExpand_ofFn`,
  `plainSeedInput_injective`, …).
* Trusted definitions not pinned: see S1.
* Line length: see N4.

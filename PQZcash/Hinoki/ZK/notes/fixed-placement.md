# The fixed pad placement at 3,072 pads

Design note. It states the one placement that the per-key Lean statements use at the four Recovery
keys and the key switch authorization (`KeyOpening.lean`), and the numbers of each key. It replaces
the region rule of [`s-3072.md`](s-3072.md) §4 and the frame-bit proposals of
[`s-trailing-zero.md`](s-trailing-zero.md) §3. Lean paths are relative to `PQZcash/Hinoki/ZK/`.

Marks:

* **[read]**: read in the source at the cited commit or pull request.
* **[computed]**: computed with the integer transcription of `Policy::security`, `view_count` and the
  layout conditions used for [`s-trailing-zero.md`](s-trailing-zero.md) and
  [`s-3072.md`](s-3072.md); every number marked so that the Lean states is also proved there, by
  `decide` or `norm_num`, and the file is named.
* **[inferred]**: an argument, not a computation and not a theorem.

## 1. The rule [read]

The [fixed layout in common #1431](https://github.com/zakura-core/common/blob/a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6/crates/hinoki/src/pcs/beep/fixed_mask.rs)
uses the key’s final fold to determine the block width. Six of the seven Lean profiles here
use 128 words per block. The seventh, the key switch validity, folds four variables at level 1 and
uses 256 (its row in section 3). The [measured KS instance](../../TraceRefinement/Internal/Measured.lean) uses this same rule.

Constants: `PAD_WORDS = 3072`, `RESERVED = 1280`, groups of 16 words, `FIRST_BLOCK_PAD = 88`, block
`B = 128`. For a key with `a` data words the occupied prefix is
`E = 3072 + B ⌈a / B⌉` words, and `lane_end = min(E, 88 B)`.

| Words | Hold |
| --- | --- |
| `[0, 1280)` | fresh pads (the cube) |
| `[1280, 3072)` | 112 groups of 16 words: slot 15 a fresh pad; slot `j < 15` of group `g` the copied pad `15 g + j` if it exists, else 0 (the home blocks, 1,680 slots) |
| `[3072, lane_end)` | group `i` of 16 words (from 3072) gets copied pad `i` added (the lane-pad blocks) |
| `[lane_end, E)` | block `b` (from `lane_end`) gets copied pad `(lane_end − 3072) / 16 + b` added (the block-pad blocks) |
| `[E − a, E)` | the data, under the pads above; `[3072, E − a)` are fillers |
| `[E, 2^n)` | zero, not sent (the zero suffix) |

There is no masking seed, no region rule and no per-key layout flag. The region is 3,072 words at
every key; N=5 is not a special case.

## 2. As a member of the family [computed]

In `LayoutSFamily.lean` this is the member `(C, H, m₁) = (10, 14, min(F′, 88))` on a geometry whose
`finalWords` `F′` is `E / 128`: the cube is the 10 blocks of `RESERVED`, the 14 blocks after it are
home blocks, and the lane-pad blocks run up to block `m₁`. The data are `Family.data (E − a)`, with
region `128 · 24 = 3072 ≤ E − a`.

* `card PadIdx = 15 · 8 · C + 7 m₁ + F′ = 1200 + 7 m₁ + F′` (`Family.card_padIdx_eq`).
* The copied pads are `8 (m₁ − 24) + (F′ − m₁)`, at most the 1,680 home slots for every `F′ ≤ 1256`,
  so for every key of `2 ^ 17` words.
* Each level-0 lane has `8 C = 80` cube coefficients, and `RoomL` and `queries_low` read `m₁ = 88` for Recovery and 53 for KS.

## 3. The keys [computed]

The data words were first measured by the key probe (`notes/key-profiles-tz.md` at `9e958c4c`,
`notes/key-profiles-3072.md` at `9193b6fe`; SaplingRecovery's 51,932 is from `18b3a519`) [read].
The [capture ledger](../../TraceRefinement/STATUS.md#identities-and-geometry) gives the
separate measurements for JS2 and key switch authorization at the recorder pin. The key probe of
section 3.0 measured OrchardRecovery, SaplingRecovery and JS5 again at common `a71b2fe4`. The
“later disclosures” column below excludes the two initial pins included in that ledger.

| Key | `a` | `E` | `F′` | `(C, H, m₁)` | queries | DEEP L0 / L1 | pads | later disclosures | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| IronwoodJoinSplit, N=2 | 30,916 | 34,048 | 266 | 10, 14, 88 | 32 / 25 | 3,3,3,3 / 3,2,2 | 2,082 | 1,007 | `KeyOpening.joinSplit2` |
| OrchardRecovery | 34,525 | 37,632 | 294 | 10, 14, 88 | 33 / 26 | 3,3,3,3 / 3,3,3 | 2,110 | 1,062 | `KeyOpening.orchardRecovery` |
| SaplingRecovery | 51,932 | 55,040 | 430 | 10, 14, 88 | 36 / 28 | 3,3,3,3 / 3,3,3 | 2,246 | 1,260 | `KeyOpening.saplingRecovery` |
| IronwoodJoinSplit, N=5 | 69,332 | 72,448 | 566 | 10, 14, 88 | 33 / 26 | 3,3,3,3 / 3,3,3 | 2,382 | 1,334 | `KeyOpening.joinSplit5` |
| key switch authorization | 3,692 | 6,784 | 53 | 10, 14, 53 | 54 / 32 | 3,3,3,3 / 2,2,2 | 1,624 | 1,193 | `KeyOpening.keySwitch` |
| Orchard key switch (`KeySwitchOrchardKey`) | 125,201 | 128,384 | 1,003 | 10, 14, 88 | 37 / 28 | 3,3,3,3 / 3,3,3 | 2,819 | 1,849 | `KeyOpening.keySwitchOrchard` |
| key switch validity (`KeySwitchValidityKey`), blocks of 256 | 115,377 | 118,528 | 463 | 5, 7, 88 | 37 / 28 | 3,3,3,3 / 3,3,3,3 | 2,983 | 1,541 | `KeyOpening.keySwitchValidity` |

* At the four Recovery keys `E` is upstream's `message_end` with 3,072 pads. The final words,
  queries, DEEP counts and disclosed values (`2 +` later disclosures) are measured: for JS2
  from the trace capture at the recorder pin, for the other three from the key probe of
  section 3.0 at common `a71b2fe4` [read: measured]. The final words and queries are the same as at `9193b6fe`; the
  DEEP counts and disclosures are not. The final words 266 and 566 are those of the key table of
  "How Hinoki Works" for the signed Recovery 2×2 and 5×5 keys [read].
* All seven profiles use the DKT26 schedule. For the first five rows it is proved in
  `RecoveryPolicyBits.lean` (`policyBits_*`) and `Spec/Keygen/BeepPolicy.lean` (`policy_js2`,
  `policy_orchard_recovery`, `policy_sapling_recovery`, `policy_js5`, `policy_ks_auth`).
* The row of the Orchard key switch has its own files. A key probe of common `a71b2fe4` measured
  it, as section 3.0 describes for the three keys there [read: measured]; its schedule is
  `policy_key_switch_orchard` and `policyBits_keySwitchOrchard`, its opening
  `KeySwitchOrchard/Opening.lean`, and it serves the data lengths 125,185–125,312
  (`keySwitchOrchard_occupied`).
* The row of the key switch validity is the one row with `B = 256`. Its blocks are of 256 words,
  so `F′ = E / 256`, the member is `(5, 7, 88)` of `FamilyL` in `LayoutSFamilyLanes.lean` (the
  same 1,280 and 1,792 words of cube and home blocks), a block has 16 lanes, and the copied pads
  are `16 (m₁ − 12) + (F′ − m₁) = 1,591`. The key probe measured it [read: measured]
  ([`sixteen-lanes.md`](sixteen-lanes.md)); its schedule is `policy_key_switch_validity`
  (`policyLanes` with four folds) and `policyBits_keySwitchValidity`, its opening is in
  `KeyOpeningWide.lean` with the chain of theorems in `KeySwitchValidity/`, and it serves the
  data lengths 115,201–115,456 (`keySwitchValidity_occupied`). The formulas of section 2 are for
  `B = 128` and do not apply to this row as written.
* The occupancy theorems (`joinSplit2_occupied` and its siblings) give the data lengths each opening
  serves: 30,849–30,976, 34,433–34,560, 51,841–51,968, 69,249–69,376, and at the key switch every
  `3,585 ≤ a ≤ 3,712` (`keySwitch_occupied`).

### 3.0 The key probe at common `a71b2fe4` [read: measured]

OrchardRecovery, SaplingRecovery and JS5 have no trace capture. A probe built each production key
at common `a71b2fe4` (`a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6`) and printed its BEEP policy. The
probe adds a print to `Policy` and to the key's `opening_policy` and three tests that build the
key: `OrchardRecoveryKey::from_circuit` (no pinned digest exists for this key),
`SaplingRecoveryKey::from_circuit` (its digest equals the pinned digest) and
`RecoveryKey::<5>::from_circuit` (equal to the pinned digest). The same test built JS2, and its
numbers equal those of the trace capture. All three keys use the opening profile
`beep-mask-pallas-compact:6-8~14-10`, row log 16, second fold 3, 18 bits of query work and no
fold raise.

```sh
git -C <common> worktree add --detach .agents/worktrees/probe-dkt26 a71b2fe4
# apply the print patch (not committed anywhere), then
cargo test --offline --locked --release -j 3 -p zakura-orchard --features recovery-circuit \
  --lib --no-run
HINOKI_DKT26_PROBE=1 <test binary> <path>::dkt26_probe_<key> --exact --nocapture
```

| Quantity | OrchardRecovery | SaplingRecovery | JS5 |
| --- | ---: | ---: | ---: |
| Active data words | 34,525 | 51,932 | 69,332 |
| Packed log, occupied words, blocks of 128 | 16, 37,632, 294 | 16, 55,040, 430 | 17, 72,448, 566 |
| Live pads, `view_count` | 2,110, 1,064 | 2,246, 1,262 | 2,382, 1,336 |
| Positions at levels 0 / 1 | 2^18 / 2^17 | 2^18 / 2^17 | 2^19 / 2^18 |
| Code dimensions at levels 0 / 1 | 2,352 / 294 | 3,440 / 430 | 4,528 / 566 |
| Lists at levels 0 / 1 | 5,496 / 455 | 5,584 / 454 | 6,274 / 473 |
| Queries at levels 0 / 1 | 33 / 26 | 36 / 28 | 33 / 26 |
| Binding samples at levels 0 / 1 | 2 / 2 | 2 / 2 | 2 / 2 |
| DEEP points by fold | 3,3,3,3 / 3,3,3 | 3,3,3,3 / 3,3,3 | 3,3,3,3 / 3,3,3 |
| Fold, batch, query bits | 14 13 18 / 11 9 18 | 14 13 18 / 11 9 18 | 14 13 18 / 11 9 18 |

Against the earlier schedule (`9193b6fe`): the data words, blocks, queries, pads and binding
samples did not move. The DEEP counts fell from 6,6,6,5 / 5,5,5 (JS5: 6,6,6,6 / 6,5,5), the
disclosed values from 1,098 / 1,296 / 1,374 to 1,064 / 1,262 / 1,336, and the fold work from
18 / 17 (JS5: 19 / 18) to 14 / 11. `Spec.policy_orchard_recovery`, `Spec.policy_sapling_recovery`
and `Spec.policy_js5` derive every row of this table from the data words with the Lean DKT26
policy [computed, by `decide`]. That this policy is the Rust's is a reading. The probe did not
measure the search counts of the compact proof and the circuit transcript (`KeySizes`), which
remain those of `9e958c4c`.

### 3.1 Layout conditions and available capacity

| Key | R0, last round | `RoomL`, last round | `q₀ + q₁ ≤ m₁` | Lean |
| --- | --- | --- | --- | --- |
| N=2 | 46 / 80 | 63 / 88 | 57 / 88 | `joinSplit2_checkRoom` |
| Orchard | 47 / 80 | 67 / 88 | 59 / 88 | `orchardRecovery_checkRoom` |
| Sapling | 50 / 80 | 72 / 88 | 64 / 88 | `saplingRecovery_checkRoom` |
| N=5 | 47 / 80 | 67 / 88 | 59 / 88 | `joinSplit5_checkRoom` |
| key switch | 68 / 80 | 92 > 53 (fails) | 86 > 53 (fails) | `keySwitch_roomH` uses 191 / 212, 97 / 106, 51 / 53 |

### 3.2 Completeness per attempt, as the Lean proves it

| Key | positions | per attempt | `c` for `2 ^ -128` | Lean |
| --- | --- | --- | --- | --- |
| N=2 | `100 / 10^6` | `101 / 10^6` | 10 [computed] | `Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le` |
| Orchard | `114 / 10^6` | `115 / 10^6` | 10 [computed] | `Prune.orchardRecovery_…` |
| Sapling | `159 / 10^6` | `160 / 10^6` | 11 [computed] | `Prune.saplingRecovery_…` |
| N=5 | `29 / 10^6` | `30 / 10^6` | 9 [computed] | `Prune.joinSplit5_…` |
| key switch | `13 / 50` (degree count, `d = 14`) | `2601 / 10^4` | 66 | `keySwitch_rom_exhaustion_degree_cap_prob_le` |

SaplingRecovery's bound moves with its level-1 query (27 at 2,048 pads, 28 here); the other three
depend only on the queries and the tree sizes, which are unchanged. The DKT26 move of section 3.0
changes no row: the DEEP counts enter only the coin terms, which stay below `10 ^ -30`.

## 4. Why the key switch fits 53 blocks

Rust rounds the 3,692 payload words up to 29 blocks after the 24 reserved
blocks. The 6,784 occupied words include 20 filler words and 232 groups
with copied pads. Adding six more blocks would change the payload offset
and the query counts.

The grouped proof carries a single into the next round only as part of a
pair. Starting with 54 opened first-level positions leaves at most 27 and
then 13. The last round also needs the 32 second-level queries, the previous
and current DEEP samples and two helpers. The former five-sample policy gave
`32 + 13 + 5 + 5 + 2 = 57`. That motivated the proposed floor of 59, where
the query counts themselves rose to 56 and 33. It was never a Rust rule.

The DKT26 policy gives `32 + 13 + 2 + 2 + 2 = 51`. All three rounds fit
([grouped room](../KeyOpeningSwitch.lean)). The regular joint independence
argument still requires 86 low coordinates. The [degree proof](../KeyOpeningSwitchDegree.lean)
uses `d = 14`, satisfying both `2 · 54 ≤ 8d` and `d + 32 ≤ 53`. It retains
the bound `13 / 50` on exceptional positions and the model’s 66-attempt
corollary. The pinned Rust prover has no such retry loop.

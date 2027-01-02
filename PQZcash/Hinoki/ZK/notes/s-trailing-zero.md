# S′: the structured placement S on the zero-suffix layout

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Design note. Repositories: the Rust is `zakura-core/common` (paths under it); the Lean is this
repository, `PQZcash/Hinoki/ZK/` (paths relative to that directory unless said otherwise).
Revisions: upstream `9e958c4c` (layout commits `30cc90b9`, `57aa8b76`, `75fe3f35`); the old S at
`70382ecb`; commit 1 (zero-coin reject, error split, retry) rebased at `51fd6c3e`, on which S′ is
to be built. Lean read at `0ebda24` of `fv-hinoki-zk`.

> **Which numbers hold.** The per-key tables of §2.2 and §5.3 (and those of §1, §2.3 and §4)
> were first computed from the data words measured at `8fd5d966`. The values the Lean states
> come from the key probe at `9e958c4c` (data words 30,916 / 34,525 / 51,931 / 69,332 / 3,692)
> and are in [`key-profiles-tz.md`](key-profiles-tz.md) and in the Lean (`KeyOpening.lean`,
> `KeyOpeningRoom.lean`, `KeyOpeningComplete.lean`); where this note differs, they hold. The
> tables below are given at the probe's data words, by the formulas of this note.
>
> On upstream `main` at `9193b6fe` the mask has 3,072 pads (`8fb68c5a`) and the data words are
> unchanged. S′ keeps its region of 16 blocks (17 at N=5), so every S′ number of this note and of
> the Lean stands there, but the seeded numbers move: the seeded `E` is 1,024 words more, and
> "S′ and seeded keys share `E`" (§2.4) holds only at 2,048 pads
> ([`s-3072.md`](s-3072.md), [`key-profiles-3072.md`](key-profiles-3072.md)). The order in which
> the BEEP transcripts absorb the policy is that of §1: `bind_policy` per proof upstream, a head
> absorbed at key generation on the local branch at `316c2238`.

Marks used below:

* **[read]** read in the source at the cited file:line.
* **[computed]** computed with an integer transcription of `Policy::security`, `view_count` and the
  old `Blocks::for_key`. The transcription reproduces every number of upstream's own unit tests at
  `9e958c4c` (`crates/hinoki/src/pcs/beep/mod.rs:1252-1325`: queries 39/34 and 1,379 disclosed
  values; 1,177 and 1,132 disclosed values; lists 4,581/430; fold work 17/16; batch work 13/9; DEEP
  counts 6,6,5,5 / 5,5,5; 45 final words, dimensions 360/45, queries 52/31), the old-layout numbers
  of the Lean (`recovery16BitsList`, `recovery17BitsList`, `keySwitchBitsList`) and the old S
  members (8/8/80, 2,032 pads, 1,410 disclosed values at `2^16`; 8/12/80, 2,544, 1,926 at `2^17`;
  10/6/64, 1,712, 1,311 at the key switch).
* **[probe]** depends on the committed data words of each key. The computation uses the words
  measured by the key probe at `9e958c4c` (30,916 / 34,525 / 51,931 / 69,332 / 3,692,
  `key-profiles-tz.md` §2). Every number marked [computed] moves with them.
* **[inferred]** an argument, not checked by a computation or a build.

## 0. Summary and the decisions

**S′ in one paragraph.** Keep the four kinds of blocks of S (cube, home, lane-pad, block-pad) and
its slot map, but lay them over the *occupied prefix* of upstream's layout instead of the whole
message: blocks `0 … R−1` are the pad region (cube then home), the data are the last `a` words of
the prefix, the prefix ends at `E = 128 F′` with `F′ = R + ⌈a/128⌉`, and the words from `E` to `2^n`
are zero and carry no pad. With `R = 16` blocks this is upstream's `message_end` exactly
(`PAD_WORDS = 2,048`), so an S′ key has upstream's code dimensions, query counts, DEEP counts, final
words and disclosed values; only the witness masking differs. The Lean needs no new placement: S′ is
the existing `LayoutS.Family` on a geometry whose `finalWords` is `F′` ("prefix model", §5.1). The
tail is outside the model; coverage does not see it (§2.5).

At the four Recovery keys S′ fits with a large margin; the N=5 key needs a region of 17 blocks
(2,176 words) instead of 2,560. The key switch does not fit at all: its occupied prefix is 45
blocks, and the first round of level 1 has more functionals than dimensions (190 > 180), so the
public check could never pass there.

**Decisions for the user** (details in §7). D1–D4 are settled by
[`fixed-placement.md`](fixed-placement.md): one region of 3,072 words at every key, the key switch
on the fixed placement with a floor of 59 blocks, no flag and no region bits, and the fixed
placement only. The options as they were posed:

* **D1. The region at `2^17`.** (A) region by rule, least `R ≥ 16` blocks with enough home
  slots: 2,176 words at N=5, 2,048 elsewhere; or (B) region fixed at 2,048 everywhere and the
  lane-pad band shortened to `m₁ = 75` at N=5 (copied pads 955 of 960 slots; the last round of
  the Lean's `CheckRoom` room is 71 of 75). Recommended: (A).
* **D2. The key switch.** (a) it stays on the seeded witness masking; (b) S′ with a floor on the
  occupied prefix: 49 blocks (passes R1, but R1c fails, so the Lean has no `CheckRoomHalf` there),
  or 59 blocks (R1 and R1c hold; queries 56/33 instead of 52/31; disclosed values 1,274 instead of
  1,182). The key switch is the hardware-wallet key, and the old S refused device keys. Recommended:
  (a), unless the device path is in scope.
* **D3. The frame.** Byte 0 is full. Put the S′ flag in bit 7 of byte 2, and the region
  excess `R − 16` in bits 3–6 of byte 2. Also absorb the occupied words `E` into the key digest
  and into the policy that the two BEEP transcripts absorb, for S′ keys (`bind_policy` upstream,
  the key-generation head at `316c2238`, §1; needed if D2(b) adds a floor; harmless otherwise).
  The digest's `data_words` does **not** separate S′ from seeded keys (§3). The local branch
  (`e4f2aa4c`) also absorbs `E` after the frame in the circuit transcript and the exchanges, and
  gives S′ a layout version of its own in the head and the key digest (§1).
* **D4. S′ selectable or default.** As the old S: selectable by ladder prefix, no production
  profile changed, no pinned digest moved. Switching production is a separate decision.
* **D5–D8** carried over from the old S (R1c as a refusal, pin solve, check cost, Lean
  structure per key): §7.

## 1. Upstream's layout at `9e958c4c`

All paths under `crates/hinoki/src/pcs/beep/`; all [read].

**Where everything sits.** `compact_mask::Layout { active, words, final_lanes }`
(`compact_mask.rs:38-42`), built by `Policy::mask_layout` with `words = 2^n`,
`active = data_words`, `final_lanes = 2^(n − final_log) = 128` (`mod.rs:198-204`).

```text
message_end E = PAD_WORDS + ⌈active / final_lanes⌉ · final_lanes        compact_mask.rs:46-48
              = 2048 + 128 ⌈a / 128⌉
words [0, 2048)        the 2,048 random pad anchors                     compact_mask.rs:92
words [2048, E)        whole final-fold blocks; data at [E − a, E),     compact_mask.rs:94-95
                       mask-only words at [2048, E − a) (< 128 of them)
words [E, 2^n)         zero                                             compact_mask.rs:93
```

The witness masking visits lane `j` of every block from `PAD_WORDS + j` to `E`
(`compact_mask.rs:63-83`) and refuses `E > words` (`:54-56`). `data_words` is the number of
committed words, `a` (`Policy::data_words`, `mod.rs:62`). `used_words` is the local name in
`prove_or_verify` for `final_message_words()` (`mod.rs:981`):

```text
final_message_words = F′ = E / 128 = 16 + ⌈a / 128⌉                      mod.rs:206-209
```

**The code dimension.** `code_dimension(params) = E >> (n − message_log + lanes_log)`
(`mod.rs:211-216`): `E / 16` per lane at level 0 (`message_log = n`, 16 lanes) and `E / 128 = F′`
at level 1 (`message_log = n − 4`, 8 lanes). The commitment itself does not change: each level
is still the Reed–Solomon code of the whole `2^message_log`-word message at the same rate and
with the same number of positions, `2^(message_log − lanes_log + rate)` (`commitment.rs:84-86`);
the tail makes every committed codeword lie in the subcode of degree `< E / 16` (resp. `< F′`).
The dimension enters only through `johnson(positions, code_dimension, slack)` (`mod.rs:333`,
`:430-443`), which is used **only when the profile has explicit slacks** (`slack_logs` is
`Some`; all five production profiles have them). From the list and the bad positions it changes:

* the distinct-query count `distinct_queries(N, N − bad, 129 − query_work)` (`mod.rs:350-353`);
* `fold_work = ceil_log2(bad + 1 + 2 list)`, `batch_work = ceil_log2(list)` (`mod.rs:361-362`);
* the DEEP samples per fold through `fold_sample_bits` (`mod.rs:341-348`, `:600-609`) and the
  binding samples at the switch (`mod.rs:611`).

**The disclosed values.** `view_count` counts `final_message_words()` for the final message where it
counted `2^final_log` (`mod.rs:155-156`); the query terms shrink with the queries.

**The verifier and the tail.** At the last level the prover refuses a message whose words from `F′`
on are not zero (`mod.rs:981-988`), sends the first `F′` words (`:989-991`), and both sides pad with
zeros to `2^final_log` (`:994`) before checking the claim (`:995`) and before reconstructing the
omitted lane of each opened column of level 1 from that padded polynomial (`:1035-1038`). So the
verifier enforces the degree bound `< F′` on the final polynomial.

**The frame and the digest.** Byte 0 of the frame is `packed_log | 0b1110_0000`
(`COMPACT_MASK_FLAGS`, `mod.rs:27`; `:246`): bits 0–4 the size, bits 5–7 the compact mask and the
zero-suffix layout. The frame is `[byte 0, query_work, 4, rate₀ | slack₀, lanes₁, rate₁ | slack₁]`
(`mod.rs:236-253`). The key digest absorbs the frame, then `data_words` as a `u64`, then the
constants and the slacks (`mod.rs:255-265`); `bind_policy` absorbs the root, the frame, `data_words`
and the masking seed (`mod.rs:267-272`). The frame is also absorbed by the circuit transcript
(`crates/hinoki/src/proof/mod.rs:219`) and the transcript of the exchanges
(`crates/hinoki/src/pcs/mod.rs:335-336`).

**The order of the policy in the BEEP transcripts** [read]. Both BEEP transcripts, the binding
transcript and the opening transcript, absorb the policy.
* Upstream, at `9e958c4c` and at `main` `9193b6fe` (`mod.rs:279-284` there), `bind_policy`
  absorbs, per proof, the root, then the frame, `data_words` (`u64`, little-endian) and the
  masking seed.
* The local branch `hinoki-zk-3072` at `316c2238` puts the static part first, as a head that
  both transcripts absorb once at key generation (`PolicyTranscripts::new`, `mod.rs:126-139`):
  the frame, the layout version (`u64`, little-endian, provisional value 1,
  `compact_mask.rs:27`), `PAD_WORDS` and `data_words` (each `u64`, little-endian). Each proof
  clones the head and absorbs the root and then the masking seed (`PolicyTranscripts::begin`,
  `:142-147`). That branch has no `bind_policy`.
* For S′ keys the local commit `e4f2aa4c` (on `316c2238`) takes the head
  `frame ‖ version ‖ 128 R ‖ data_words ‖ E`, where the version is S′'s own
  (`placement_s::LAYOUT_VERSION`, provisional value 1) and not that of the seeded witness masking,
  and per proof the root alone, since an S′ key has no masking seed. The circuit transcript and the
  exchanges absorb an S′ key's `E` after the frame, and a seeded key's frame alone; the S′ key
  digest absorbs `E` and then S′'s version after `data_words`
  ([`rust-placement-s-tz.md`](rust-placement-s-tz.md), §1).

**At the five keys** [computed, probe]:

| key | `n` | `a` | `F′` | `E` | dims (L0 / L1) | queries | DEEP | disclosed values (old full layout) |
|---|---|---|---|---|---|---|---|---|
| IronwoodJoinSplit N=2 | 16 | 30,916 | 258 | 33,024 | 2,064 / 258 | 32 / 25 | 6,6,6,5 / 5,5,5 | 1,039 (1,410) |
| OrchardRecovery | 16 | 34,525 | 286 | 36,608 | 2,288 / 286 | 33 / 26 | 6,6,6,5 / 5,5,5 | 1,090 (1,410) |
| SaplingRecovery | 16 | 51,931 | 422 | 54,016 | 3,376 / 422 | 36 / 27 | 6,6,6,5 / 5,5,5 | 1,281 (1,410) |
| IronwoodJoinSplit N=5 | 17 | 69,332 | 558 | 71,424 | 4,464 / 558 | 33 / 26 | 6,6,6,6 / 6,5,5 | 1,366 (1,926) |
| key switch (`4-7~12-10`, 13) | 13 | 3,692 | 45 | 5,760 | 360 / 45 | 52 / 31 | 5,5,5,5 / 5,5,5 | 1,182 (1,311 at `12-11`) |

The ladders are read at `9e958c4c`: the four Recovery keys share `PROFILE`
(`crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs:45-51`,
`6-8~14-10`, grinding 18); the key switch moved from `4-7~12-11` to `4-7~12-10`
(`crates/orchard/src/circuit/halo2/recovery/key_switch/authorization.rs:54-60`, commit
`57aa8b76`). The DEEP counts of the Recovery keys do not change; the lists do (N=2: 5,475 / 452
where the full layout had 5,736 / 456).

## 2. S′

### 2.1 Definition

Fixed: `l₀ = 4`, `l₁ = 3` (16 and 8 lanes), blocks of 128 words, 2 binding points, the novel
basis. A word `w = j + 16 j′ + 128 B` has level-0 lane `j`, level-1 lane `j′` and block `B`.

Inputs: the size `n` and the counts of the opening (`q₀, q₁`, DEEP counts `d₀,k`, `d₁,k`, 2
pins, 2 switch pins), which depend on `E` (§1); the data words `a`; the region `R` in blocks.

```text
D   = ⌈a / 128⌉                                   data blocks
F′  = R + D        (or max(R + D, L) with a floor L, D2(b))
E   = 128 F′                                      occupied words; E ≤ 2^n by the size rule
C   = ⌈(q₀ + 2 + Σ_k d₀,k) / 8⌉                   cube blocks; m₀ = 8 C
H   = R − C                                        home blocks
m₁  = min(F′, 80)                                  first block-pad block
K   = 8 (m₁ − R) + (F′ − m₁)                       copied pads
s   = E − a                                        first data word (≥ 128 R)
```

| Blocks `B` | Word `(j, j′, B)` holds |
|---|---|
| `0 ≤ B < C` (cube) | a fresh pad |
| `C ≤ B < R` (home), `j = 15` | a fresh pad `r(j′, B)` |
| `C ≤ B < R`, `j < 15` | home slot `σ = j + 15 (j′ + 8 (B − C))`: `h_σ` if `σ < K`, else 0 |
| `R ≤ B < m₁` (lane-pad) | `data[w − s]` if `w ≥ s`, plus `h_σ`, `σ = j′ + 8 (B − R)` |
| `m₁ ≤ B < F′` (block-pad) | `data[w − s]` if `w ≥ s`, plus `h_σ`, `σ = 8 (m₁ − R) + (B − m₁)` |
| `F′ ≤ B < 2^(n−7)` (tail) | 0: no data, no pad |

This is the slot map of the old S (`crates/hinoki/src/pcs/beep/placement_s.rs:224-227` at
`70382ecb`: copied pad `σ` at lane `σ mod 15` of group `σ div 15` of the home blocks) with
`self.words` replaced by `E` wherever it bounds the copies or places the data
(`placement_s.rs:200`, `:211-219`, `:232-244`, `:267`, `:309`), and the message still `2^n`
words long. Pads: `128 C + 8 H + K = 15 m₀ + 7 m₁ + F′` (H cancels). Extended weights: `ℓ` at the
data words, and at the home slot of `σ` the sum of the weights of its copies.

**Region rule (D1).** (A) least `R ≥ 16` with `K ≤ 120 H`. With `F′ = R + D ≥ 80`:
`K ≤ 120 H ⇔ 7 (m₁ − C) + D ≤ 127 H`, so `H_min = ⌈(7 (80 − C) + D) / 127⌉` and
`R = max(16, C + H_min)`. Since the counts depend on `E`, which depends on `R`, key generation
computes the counts at `R = 16`, derives `R`, and recomputes once (the counts are nondecreasing
in `E`; at N=5 they do not change from `R = 16` to 17 [computed]). (B) `R = 16` and
`m₁ = min(F′, 80, ⌊(120 H + 128 − F′) / 7⌋)`; no loop.

### 2.2 The five keys [computed, probe]

Rule (A), and for the key switch the floors of D2(b).

| key | `R` | `F′` | `E` | queries | `C, H, m₁` | `K` / slots | pads | disclosed values |
|---|---|---|---|---|---|---|---|---|
| N=2 | 16 | 258 | 33,024 | 32 / 25 | 8, 8, 80 | 690 / 960 | 1,778 | 1,039 |
| Orchard | 16 | 286 | 36,608 | 33 / 26 | 8, 8, 80 | 718 / 960 | 1,806 | 1,090 |
| Sapling | 16 | 422 | 54,016 | 36 / 27 | 8, 8, 80 | 854 / 960 | 1,942 | 1,281 |
| N=5, `R = 16` | 16 | 558 | 71,424 | 33 / 26 | 8, 8, 80 | **990 / 960** | — | refused (G2) |
| N=5, `R = 17` | 17 | 559 | 71,552 | 33 / 26 | 8, 9, 80 | 983 / 1,080 | 2,079 | 1,367 |
| N=5, `R = 20` (old 2,560) | 20 | 562 | 71,936 | 33 / 26 | 8, 12, 80 | 962 / 1,440 | 2,082 | 1,370 |
| N=5, rule (B) | 16 | 558 | 71,424 | 33 / 26 | 8, 8, **75** | 955 / 960 | 2,043 | 1,366 |
| key switch, no floor | 16 | 45 | 5,760 | 52 / 31 | 10, 6, 45 | 232 / 720 | 1,560 | refused (R1) |
| key switch, floor 49 | 16 | 49 | 6,272 | 53 / 32 | 10, 6, 49 | 264 / 720 | 1,592 | 1,209 |
| key switch, floor 59 | 16 | 59 | 7,552 | 56 / 33 | 10, 6, 59 | 344 / 720 | 1,672 | 1,274 |

The old S members, for comparison: 2,032 pads and 1,410 disclosed values at `2^16`; 2,544 and 1,926
at `2^17` with 2,560 words; 1,712 and 1,311 at the key switch.

At every Recovery key the data start in the first block after the region, block 16 (block 17
at N=5 with `R = 17`; `s` = 2,108, 2,083, 2,085, 2,220): **the data now lie under the lane pads**, where at the old layout they started at block 106 or above and
the lane pads covered zeros only (`coverage-general.md` §2.4). This is inside the theorem (a
`DataLayout` may use lane-pad blocks), but it is a different regime from the one the rank tests
measured (§6).

### 2.3 The layout conditions for S′

Restated from `coverage-general.md` §2.1, with `F` replaced by `F′`. Values at the five keys
[computed, probe]; "dims" are the slice dimensions `8 m₀, 4 m₀, 2 m₀, m₀` and `4 m₁, 2 m₁, m₁`.

* **(G1) Shape.** Two levels, 16 and 8 lanes, the novel basis at every level, `n ≤ 128`,
  `pins ≥ 2`. Holds at all five (read: `FIRST_FOLD_LOG = 4`, `mod.rs:25`; the second fold is 3
  in all profiles; `BINDING_SAMPLES = 2`, `mod.rs:28`).
* **(G2) Layout.** `1 ≤ C`, `H ≥ 1`, `C + H = R ≤ m₁ ≤ F′`, `K ≤ 120 H`, `s ≥ 128 R`, and new:
  `E ≡ 0 (mod 128)` and `E ≤ 2^n` (the tail is whole final blocks, so each fold keeps it zero;
  both are automatic from the definition and the size rule
  `n = max(n_profile, ⌈log₂(a + 128 R)⌉)`). Holds at N=2, Orchard, Sapling; at N=5 only with
  `R ≥ 17` (or rule (B)); at the key switch (`K` = 232).
* **(R0) Room at level 0**, `2^(3−t) q₀ + 2 + d₀,0 + … + d₀,t ≤ 2^(3−t) m₀`:

  | | t = 0 | 1 | 2 | 3 (last) | dims |
  |---|---|---|---|---|---|
  | N=2 | 264 | 142 | 84 | **57** | 512, 256, 128, 64 |
  | Orchard | 272 | 146 | 86 | **58** | same |
  | Sapling | 296 | 158 | 92 | **61** | same |
  | N=5 | 272 | 146 | 86 | **59** | same |
  | key switch (45 / 49 / 59) | 423 / 431 / 455 | 220 / 224 / 236 | 121 / 123 / 129 | 74 / 75 / 78 | 640, 320, 160, 80 |

  The zero margin of the old `2^17` member (64 of 64) becomes 5.
* **(R1) Room at level 1**, `2^(2−i) q₁ + d₁,i + s_i + 2 ≤ 2^(2−i) m₁` with
  `s₀ = 2 + q₀ + d₀,3`, `s_i = d₁,i−1`; **(R1c)** adds `⌊q₀ / 2^i⌋` for `i ≥ 1`:

  | | i = 0 | i = 1 (R1c) | i = 2 (R1c) | dims |
  |---|---|---|---|---|
  | N=2 | 146 | 62 (78) | 37 (45) | 320, 160, 80 |
  | Orchard | 151 | 64 (80) | 38 (46) | 320, 160, 80 |
  | Sapling | 158 | 66 (84) | 39 (48) | 320, 160, 80 |
  | N=5 | 153 | 65 (81) | 38 (46) | 320, 160, 80 |
  | key switch, `F′ = 45` | **190** | 74 (**100**) | 43 (**56**) | 180, 90, 45 |
  | key switch, floor 49 | 195 | 76 (**102**) | 44 (**57**) | 196, 98, 49 |
  | key switch, floor 59 | 202 | 78 (106) | 45 (59) | 236, 118, 59 |

  The Lean's own room for completeness, `CheckRoom.room₁` (`RoomL`,
  `GoodProbLevelBound.lean:116-119`), counts all `q₀` singles at every round, which is stronger:
  N=2 146, 94, 69 of 320, 160, 80; Orchard 151, 97, **71**; Sapling 158, 102, 75; N=5 153, 98,
  71; with rule (B) at N=5 the last round is **71 of 75**. `CheckRoom.queries_low`,
  `q₀ + q₁ ≤ m₁`: 57, 59, 63, 59 of 80. `RoomH` (`GoodProbLevelHalf.lean:155`, the room of
  `KeyOpeningSwitch.CheckRoomHalf`) is (R1c).

**The key switch** [computed]: with its natural prefix of 45 blocks, the first round of level 1
has 190 functionals in a slice of dimension 180. The public check's test there
(`public_check.rs` step 5 at `70382ecb`) is an independence test, so it fails on every opening:
the key cannot use S′ without a floor. [inferred] This is a property of the zero-suffix
geometry, not of S: the slice `4 × F′` is the whole level-1 message after one fold, whatever the
placement. Whether the *seeded* key switch at `9e958c4c` leaks is not decided by this count (a
dependent family need not leak); a rank test at that key would say (§6, M5).

### 2.4 What the zero suffix allows

* **Fewer copied pads, automatically.** Block-pad blocks stop at `F′`: 690 copied pads at N=2
  where the old member had 944; 2,079 pads at N=5 where it had 2,544. [computed]
* **A smaller region at `2^17`.** 2,176 words (17 blocks, `H = 9`) suffice, against 2,560.
  Rule (B) even keeps 2,048 by shortening the lane-pad band to 71 blocks. [computed]
* **Region 2,048 makes S′ and seeded keys share `E` at 2,048 pads.** At `9e958c4c`, where
  `PAD_WORDS` is 2,048, code dimensions, queries, DEEP counts, disclosed values and proof lengths
  are equal for the two placements of one circuit (true at N=2, Orchard, Sapling, key switch; off by
  one final word at N=5 under rule (A)), and the probe's numbers for the seeded keys are the S′
  numbers. [computed] At `9193b6fe`, where `PAD_WORDS` is 3,072, the seeded `E` is 1,024 words more,
  and the S′ key is the smaller: 8 final words fewer at N=2, Orchard and Sapling, 7 at N=5, and one
  level-1 query fewer at Sapling (27, not 28) ([`s-3072.md`](s-3072.md), §0).
* **Not worth taking:** a region below 2,048 (N=2 needs only `H_min = 6`, 14 blocks) saves 256
  words of `E` and no query; a lane-pad band below 80 saves `7` pads per block and spends the
  margins of (R1c) and of the Lean's `RoomL`. [computed]
* **The positions to cover do not change.** Coverage is about functionals of the words. The
  reduced dimension lowers how many positions are opened (`q₀`, `q₁`) and how many final words
  are sent (`F′`), but the evaluation domain and the shape of every functional are those of the
  old layout restricted to the prefix. [inferred, from §1 and `NovelCoins.lean:100-113`]

### 2.5 What the hiding argument needs from the tail

[inferred, from the cited code and Lean]

1. The honest message is zero on the tail: by construction (§2.1), and the prover refuses
   otherwise (`mod.rs:981-988`).
2. Every disclosed field is a functional of the prefix. Each is `⟨row, M⟩` for a row of
   `NovelBasis::at`, of `interleaved_evaluation_weights`, of the sumcheck weights or of the
   expectation of an opened column of level 1; with `M` zero on the tail it equals the row
   restricted to the first `E` words. For the novel basis the restricted row is the Lean's tensor
   point on `F′` final words: `typeVal β k m y = Σ_{i<m} u_i X_{2^k i}(y)`
   (`NovelCoins.lean:100-103`), and `X_{2^k i}` does not depend on the length of the message.
3. The final message sent is the prefix: `F′` words (`mod.rs:989-991`), which is `finalRows`
   with `finalWords = F′` (`Disclosures.lean:213-216`). The verifier's zero padding
   (`mod.rs:994`) is public.

**Does the tail count as covered?** It needs no cover. `Covers ℓ E P A` quantifies over data
changes `d` and asks for pads `b` with `A (P b) = A (E d)` (`Covers.lean:54-56`); a word in
neither `range E` nor `range P` contributes nothing to either side ("coverage depends on `A`
only through its kernel on `range E ⊔ range P`", `Covers.lean`, module docstring). The Lean
already has such known-zero words: the home slots with `σ ≥ K` hold 0 (`LayoutS.padFun`,
`LayoutS.lean:140-146`), and the reach statements F0–F2 are about `range P` only. Formally, with
`ι` the extension by zeros from the prefix to `2^n` words,
`Covers ℓ (ι ∘ E′) (ι ∘ P′) A ↔ Covers ℓ E′ P′ (A ∘ ι)`, a two-line lemma. In the prefix model
(§5.1) the tail is not a variable of the openings. `ZeroSuffix.lean` states the lemma
(`covers_comp_iff`), the zero extension of the message and of the final message
(`mem_range_extendWords_iff`, `fold_extendWords`) and point 2 for the final functional
(`typeVal_comp_extendFinal`).

**Point 2 for every disclosure is proved** [proved]. `LevelComap.lean` proves that the maps of a
level (`tens`, `openColumn`, `stepWeight`, `roundRows`, `endWeight`, `foldRows`) commute with
reading the values through a linear map, for the coins whose functionals of the values are read
through it (`Coins.comap`). `ZeroSuffixRows.lean` applies this to the extension by zeros: open the
message with the geometry `G.withFinal (2^(n-7))` (the lanes, DEEP counts and queries of the
model, `f` final words) at coins `κ`; then its pins and later disclosures, read on the model's
words extended by zeros, are the model's at `κ.restrict`, with `f − F′` zero final rows after the
model's (`laterRows_comp_extendMsg`). The extended weights only need to agree with the model's
on extended words; the model's weights extended by zeros do
(`comp_truncWords_comp_extendMsg`). So coverage in the message is coverage in the model
(`covers_extendMsg_iff`), `GoodSPruned` at `κ.restrict` gives coverage in the message
(`coversSPruned_extendMsg`), and `ZeroSuffixHiding.lean` proves one attempt on the message
perfect HVZK (`placementS_message_late_checked_hvzk_capstone`). What remains a reading: that the
Rust's prover commits to the zero extension of the model's words with the data and pads where
the model puts them (points 1 and 3 above), with that geometry, and with extended weights that
are zero on the tail (`compact_mask.rs:81-95`). The per-key statements are not restated on the
message.

## 3. Frame and digest

**Byte 0 is full** [read]: bits 0–4 hold `packed_log ≤ 18`, bits 5–7 are `0b111`
(`mod.rs:27`, `:246`). Free bits [read, from the ranges in `Policy::new`, `mod.rs:92-103`]:
byte 1 bits 5–7 (`query_work ≤ 24`), byte 2 bits 3–7 (`lanes_log = 4`), byte 4 bits 3–7
(`second_fold_log ∈ {3, 4}`). Bytes 3 and 5 are full (rate nibble and slack nibble).

The frame proposals of this section (a placement flag and region bits in byte 2, `E` absorbed
after `data_words`) are superseded: with one fixed placement there is no flag and no region bits
([`fixed-placement.md`](fixed-placement.md)).

## 4. The public check

**Shape.** Unchanged in form: `Shape { packed_log, lanes_log, cube_coefficients, lane_end }`
(`public_check.rs:60-70` at `70382ecb`), with `packed_log = n` (the physical size: the
weights and the basis factors are still on `2^n` words), `lanes_log = [4, 3]`,
`cube_coefficients = 8 C`, `lane_end = m₁`. The tape keeps the weights of the first
`m₁ · 2^(3−i)` words before fold `i` of level 1 (`public_check.rs:110-113`), all inside the
prefix. **No code of the check changes.** [read]

**What it tests, under the new counts** [computed, probe]:

| | N=2 | Orchard | Sapling | N=5 | key switch (59) |
|---|---|---|---|---|---|
| levels, folds | 2; 4 + 3 | same | same | same | same |
| opened columns `q₀ / q₁` | 32 / 25 (was 38 / 28) | 33 / 26 | 36 / 27 | 33 / 26 | 56 / 33 (was 58 / 33) |
| DEEP points per fold | 6,6,6,5 / 5,5,5 | same | same | 6,6,6,6 / 6,5,5 | 5,5,5,5 / 5,5,5 |
| coins of H0 (`h0Count`) | 90 (was 96) | 91 | 94 | 93 (was 98) | 111 (was 113) |
| level-0 elimination | 32 rows × 64 cols | 33 × 64 | 36 × 64 | 33 × 64 | 56 × 80 |
| level-1 columns | 80 | 80 | 80 | 80 | 59 |

`h0Count = 1 + pins + Σ(2 + d₀,k) + (1 + switchPins + q₀) + Σ(2 + d₁,k)`
(`GoodProbScalarBound.lean:192-193`). The matrices are smaller than at the old members, so the
check should be cheaper by roughly the ratio of the opened columns [inferred; measure, §6].

**Does `Prune.goodCheckPruned` carry over unchanged?** Yes, as a function of the shape
[read + inferred]. It is stated for every `G` and `S` (`PruneCheck.lean:94`, `GoodCheck.lean:488-496`;
completeness `PruneComplete.lean:458`, `:487`); with `G.finalWords = F′` it compares functionals on the `F′` final
coordinates where the Rust compares the basis factors of all `n` bits ("equal on the whole
table", `public_check.rs:53-54`). The two agree as soon as `F′ ≥ 2`: coordinate 1 of
`typeVal (s+L) m y` is the first factor `Ŝ_{s+L}(y)`, and each higher factor `Ŝ_{b+1}` is a
function of `Ŝ_b`, so equality of the first factor is equality of all. The same holds for the
pruning test (`public_check.rs:443`). The completeness argument is the generic one under
`CheckRoom G S N₀ N₁ d` (`KeyOpeningRoom.lean:57-89`), whose conditions hold at the four
Recovery keys with `d = m₁ = 80` (§2.3); `N₀`, `N₁` are the unchanged tree sizes (`2^18`, `2^17` at
`2^16`; `2^19`, `2^18` at `2^17`), and no Lean condition ties them to `finalWords`. At the key
switch only `CheckRoomHalf` (floor 59) can hold; `queries_low` (`q₀ + q₁ ≤ d ≤ F′`) fails at
every floor below 89, as it failed before.

## 5. The Lean

### 5.1 The prefix model

Model the S′ opening of a key by the geometry with `finalWords := F′` and the placement
`Family.placement` with `(C, H, m₁)`; `Family.words = 128 F′` is then the occupied prefix `E`,
`Family.region = 128 R`, and `KeyOpening.dataOf` puts the data at `E − a + i`, which is
upstream's `start = end − active` (`compact_mask.rs:94-95`). Nothing in the generic chain needs
`finalWords` to be a power of two [read]: `Geometry` takes any `finalWords`
(`Disclosures.lean:40-58`); the tensor points read `Fin m` for any `m` (`NovelCoins.lean:100-113`);
the degree bounds take `2^(l₀+l₁) · finalWords ≤ 2^n` (`GoodProbH2Novel.lean:258`;
`2^l₁ · finalWords ≤ 2^n` at `GoodProbLevelNovel.lean:199`), which with `F′` is the true degree bound of the occupied words
and tightens the constants. The cost is that **an opening is per key, not per size**: `F′` and
the query counts depend on `⌈a/128⌉`.

**Where the Lean assumes the data are in the top words** [read]: `KeyOpening.dataOf`
(`KeyOpening.lean:128-133`, `words − n + i`), `KeyOpening.layout`
(`KeyOpeningHiding.lean:89-96`), `RecoveryCompact.dataStart`/`recoveryLayout` (the `2^15` design).
Under the prefix model the formula stays and its meaning changes from "top of the `2^n`
message" to "top of the occupied prefix". What breaks is the quantifier: `recovery16_fit`
(`KeyOpening.lean:215`, any `n ≤ 63,488`) and every wrapper with
`hwords : dataWords … ≤ 63488` / `≤ 128512` / `≤ 6144` say that one opening serves every data
length that fits. Under S′ the opening serves exactly the lengths with the same `⌈a/128⌉`.

**Where the Lean assumes the code dimension is the full message** [read]: one place,
`RecoveryPolicyBits.johnson` (`RecoveryPolicyBits.lean:74-82`, `dimension := positions / 2^rateLog`)
and through it `foldWork`, `batchWork`, `policyBits` (`:86-101`) and the theorems
`johnson_recovery`, `policyBits_recovery16`, `_recovery17`, `_keySwitch` (`:108`, `:158`,
`:179`, `:200`). Nothing else in the ZK development derives a query, list or DEEP count; those
are literals of the geometries. (`grep` for `dimension`, `rateLog`, `finalWords`, `2 ^ 18`.)

### 5.2 Classification

(i) unchanged, (ii) re-instantiated with new literals, (iii) statements to rewrite.

| File | Class | What |
|---|---|---|
| `Disclosures.lean` | (i) | `Geometry`, `laterRows`, `finalRows` generic. `Geometry.recovery` is the `2^15` design and stays. |
| `LayoutS.lean`, `LayoutSFamily.lean` | (i) | The family is S′ on the prefix. Docstring of `Family.words` ("The number of physical words") to read "occupied words"; the module docstrings to say that the tail is outside the model. |
| `RecoveryS.lean`, `RecoveryCompact.lean`, and the `2^15` sections of `PruneComplete.lean`, `PruneStruct.lean`, `CoinFreeCantor*.lean`, `GoodProb*`, `CoinFree*` | (i) | The `2^15` design instance and its numerals; not a production key. The generic statements in the same files (e.g. `goodCheckPruned_fail_prob_le_goodCheck`, `PruneComplete.lean:487`) are in the next row. |
| `Covers.lean`, `CoversS.lean`, `Peel.lean`, `GoodS.lean`, `GoodCheck.lean`, `GoodCheckCompact.lean`, `PruneCheck.lean` (`goodCheckPruned`, `:94`), the generic parts of `PruneComplete.lean`, `PruneGood.lean`, `PruneGen.lean`, `PruneStructAny.lean`, `PruneCompact.lean`, `CompactS.lean`, `CompactSDecode.lean`, `CompactSBridge.lean`, `PlacementSRounds.lean`, `PlacementSColumns.lean`, `Novel*.lean`, generic `GoodProb*`, `CoinFree*` lemmas, `RecoveryPins.lean`, `RustDecoder*.lean`, `LoopCap.lean`, `RecoverySites.lean` | (i) | Generic in `G`, `S`, `D`; no fixed-size literal on the S′ path. Optional new lemma: the zero-extension form of §2.5, in a new file. |
| `KeyProfiles.lean` | (i) w.r.t. the layout | Circuit profiles; changes only if the probe finds circuit drift at `9e958c4c`. |
| `RecoveryPolicyBits.lean` | **(iii)** | `johnson posLog dim slackLog` with the dimension an argument; `policyBits packedLog occupied l₀ r₀ s₀ l₁ r₁ s₁ qw` with `dim₀ = occupied / 2^l₀`, `dim₁ = occupied / 2^(l₀+l₁)`. Values [computed]: the Recovery lists are unchanged (`[13,18,…,9,17,…,18]` at `2^16`, `[13,19,…,9,18,…,18]` at `2^17`) but are now theorems at `occupied = 33024, 36608, 54016, 71552` (and 71424, the Rust's `E` at N=5); the key switch at `4-7~12-10` gives level-1 batch work 8 at `F′ = 45` or 49 and 9 at 59. |
| `KeyOpening.lean` | **(iii)** | Replace the three per-size geometries (`:59-94`) by five per-key S′ geometries; replace `recovery16_fit` etc. (`:215-233`) by the exact occupancy, e.g. `2048 + 128 * ((30916 + 127) / 128) = 128 * 258`; new `laterCount` and `card_padIdx` (§5.3). The `KeyOpening` structure (`:112-122`) can stay. |
| `KeyOpeningHiding.lean` | **(iii)** for the per-size wrappers, (i) for `opening_*` | `recovery16Layout` and the `recovery16_`, `recovery17_`, `keySwitch_` endpoints (`:103-119`, `:293` to the end) take `hwords : dataWords p words ≤ 63488`; per key they take `hblocks : (dataWords p words + 127) / 128 = D` (242, 270, 406, 542), the exact condition under which the key's geometry is the Rust's. |
| `KeyOpeningRoom.lean` | (ii) | Per-key `CheckRoom`: `room_pins` (last rounds 57, 58, 61, 59 of 64), `roomL`, `h0Count`, `h0ExtraCount`, `goodCount`; `h2Count`, `scalarCount`, `headerCount` unchanged. Key switch: `CheckRoom` stays false. |
| `KeyOpeningComplete.lean` | (ii) | Per-key constants (§5.3). The three `2^16` keys no longer share one geometry: three sections where there was one. |
| `KeyOpeningRust.lean` | (ii) | `capBound (2^18) q₀ 64`, `capBound (2^17) q₁ 64` with `q₀, q₁` = 32, 25 (N=2), 33, 26 (Orchard), 36, 27 (Sapling), and the squeezes and group widths per key (by `decide`). |
| `KeyOpeningSites.lean` | (ii) | `OpenSized` per key geometry; `KeySizes` (`:124-144`) per probe. |
| `KeyOpeningRom.lean`, `KeyOpeningRomComplete.lean`, `KeyOpeningInstance.lean`, `KeyOpeningRomPallas.lean`, `KeyOpeningRomOrder.lean` | (ii), with the `hwords` hypotheses of (iii) | Per-size games and endpoints become per key. The per-key endpoints that exist at `0ebda24` (`hdata : dataWords … = 32460`, the data words of `8fd5d966`, `KeyOpeningRom.lean:652`, `:701`, `:750`) move to their own geometry. |
| `KeyOpeningSwitch.lean`, `KeyOpeningSwitchRom.lean`, `KeyOpeningSwitchDegree.lean`, `KeyProfilesSwitchDegree.lean` | (ii) if D2(b), else they stay as the seeded key's statements are not about S′ | With floor 59: `CheckRoomHalf` at `F′ = 59`, rounds 202, 106, 59 of 236, 118, 59; the degree count needs `d + 33 ≤ 59` and `56 · 2 ≤ 8 d`, so `d ∈ [14, 26]`; constants recomputed. With D2(a): delete the S′ key-switch statements or keep them as statements about a geometry no key has. |
| `KeyProfilesRom.lean`, `KeyProfilesOrder.lean` (and, in the working tree, `KeyProfilesUncapped.lean`) | (ii) | Wire each profile to its own opening; `joinSplit2_words_le … ≤ 63488` (`KeyProfilesRom.lean:205`) becomes the block count. |

### 5.3 Per-key literals that upstream's layout changes [computed, probe]

| literal | N=2 | Orchard | Sapling | N=5 (`R` = 17) | key switch (floor 59) |
|---|---|---|---|---|---|
| `finalWords` | 258 (was 512) | 286 (512) | 422 (512) | 559 (1,024) | 59 (64) |
| `queries₀ / queries₁` | 32 / 25 (38 / 28) | 33 / 26 | 36 / 27 | 33 / 26 (38 / 28) | 56 / 33 (58 / 33) |
| `deep₀ / deep₁` | unchanged | unchanged | unchanged | unchanged | unchanged |
| code dimension L0 / L1 (not a Lean literal; `RecoveryPolicyBits`) | 2,064 / 258 | 2,288 / 286 | 3,376 / 422 | 4,472 / 559 | 472 / 59 |
| disclosed values `V` (`laterCount = V − 2`) | 1,039 (1,410) | 1,090 | 1,281 | 1,367 (1,926) | 1,274 (1,311) |
| BEEP pad words `card PadIdx` | 1,778 (2,032) | 1,806 | 1,942 | 2,079 (2,544) | 1,672 (1,712) |
| `C, H, m₁`; region | 8, 8, 80; 2,048 | same | same | 8, 9, 80; 2,176 (8, 12, 80; 2,560) | 10, 6, 59; 2,048 |
| `h0Count` / `h0ExtraCount` | 90 / 81 | 91 / 82 | 94 / 85 | 93 / 84 | 111 / 102 |
| level-0 term, `h2Count · 128 F′` | 59 · 33,024 (59 · 2^16) | 59 · 36,608 | 59 · 54,016 | 60 · 71,552 (60 · 2^17) | 50 · 7,552 |
| level-1 term, `4 + goodCount` | 157,023 (311,473) | 174,050 | 256,747 | 366,868 (671,923) | `goodCountH`, recompute |
| `coinFreeBadPruned`, first bound `q₀ q₁ / (N₁ + 1 − q₁)` | 800 / 131,048 | 858 / 131,047 | 972 / 131,046 | 858 / 262,119 | n/a |
| tier-2 bound, as the Lean proves it (was 186 / 10⁶, 47 / 10⁶) | 100 / 10⁶ | 114 / 10⁶ | 153 / 10⁶ | 29 / 10⁶ | n/a |
| opening search bits (`policyBits`) | unchanged values | unchanged | unchanged | unchanged | `[10,13]×5, [9,13]×4` |
| opening searches, compact / circuit searches, Pallas pad words | unchanged by the layout | | | | [probe] |

`goodCount` is `GoodProbLevelBound.lean:108-111` at `d = 2^(l₁+1) F′`, `e = 8`, `nf = q₀`,
`nq = 2 + d₀,3`; it reproduces 311,473 at the old `2^16` geometry. The tier-2 bounds are the
second bounds of `KeyOpeningComplete.lean`, re-derived per key. The search bits (`bb`) are a
parameter of the ROM statements (`RecoverySites.lean:166`), so their change touches only
`RecoveryPolicyBits` and the block counts of `KeyOpeningSites`.

## 6. Measurements to redo

**The old evidence does not transfer** [inferred]. The 0 failures in 1,398 real openings and
600,000 random tapes, and `rank(A·P) + 1 = rank(A|W)` on 834 openings (`rust-placement-s.md`
§7), were taken at the old geometries: other query counts, `F = 2^(n−7)` final words, data
above block 106 at `2^16` and `2^17`, a 2,560-word region at `2^17`, and the `12-11` key switch.
Under S′ the counts are smaller (more room), but the data now sit under the lane pads at every
Recovery key, which only the `2^15` design (data from block 20) and the old key switch had been
measured with. The theorem does not care; the rank test is the check that the Rust is the model,
and it must be re-run.

* **M1. Gate 1 rank test** (`structured_tests::the_pads_cover_every_honest_opening_that_passes_the_check`),
  at the five S′ members, on real openings with fresh pads, a few hundred per key. Predicted
  [inferred, from `rank(A|W) = V − d_last`]: `rank(A|W)` / `rank(A·P)` = 1,034 / 1,033 (N=2),
  1,085 / 1,084 (Orchard), 1,276 / 1,275 (Sapling), 1,362 / 1,361 (N=5), 1,269 / 1,268 (key
  switch, floor 59). The test must build the view from the `2^n`-word message and check that it
  equals the view of the prefix (the tail columns multiply zeros).
* **M2. Rejection rate of the check** (`measure_the_public_check`): real openings and ≥ 100,000
  random tapes per key. The old bound (`3/n` for zero failures) applies only to the new runs.
* **M3. Cost of the check**, native and stock builds, at `2^16`, `2^17` and the key switch.
* **M4. Counts of disclosed values and proof lengths** from the real policies (`view_count`,
  `accepts_proof_len`), against §5.3; and the key probe's data words.
* **M5 (optional, D2).** The rank test at upstream's *seeded* key switch, to learn whether the
  overfull first round of level 1 (§2.3) shows as a leak or only as dependence.
* **Completeness constants**: recomputed in Lean by `decide` / `norm_num` from the new
  geometries (§5.3); no measurement needed, except that the tier-2 positions bound has to be
  re-derived per key.

## 7. Risks and open decisions

* **D1** (region at N=5). (A) costs 128 words of `E` (one final word, no query) and 4 bits of
  the frame; keeps `m₁ = 80` and every margin. (B) keeps `E` equal to the seeded key's but sits
  at 955 / 960 slots and at `RoomL` 71 / 75: a few more data blocks at N=5 exhaust the slots.
* **D2** (key switch). S′ needs a floor; with it the key switch pays 4 + 2 queries (floor 59) or
  1 + 1 (floor 49, without a Lean completeness statement). The device path (`lowmem`) would
  need the placement in the device key and the public check on the device; the old S refused
  `into_device` on an S key. Keeping the key switch seeded leaves the one device key without a
  hiding theorem, as today.
* **D3** (frame bits): byte 2 bit 7 and bits 3–6, plus `E` in the digest and in the policy of
  the BEEP transcripts (§1); on the local branch also after the frame in the circuit transcript
  and the exchanges.
* **D4** (selectable or default), **D5** (R1c as a refusal at key generation: it is what refuses
  floor 49 at the key switch), **D6** (pin solve or "draw and compute"), **D7** (check cost),
  carried from `rust-placement-s.md` §10.
* **D8** (Lean structure): five per-key openings with literals, or a per-key record of
  `(F′, q₀, q₁, C, H, m₁)` with the integer facts as hypotheses and one generic section per
  statement. The second is less text but a larger refactor of `KeyOpening*.lean`.
* **Risk: the probe.** Every per-key literal here uses the data words of the probe at
  `9e958c4c`. A change of `⌈a/128⌉` changes `F′`, possibly the queries, and under rule (B)
  possibly `m₁`.
* **Risk: upstream drift in the files the old S touched.** Between `70382ecb` and `9e958c4c`,
  `pcs/commitment.rs` (+747 lines), `pcs/mod.rs`, `proof/keygen.rs`, `proof/proof_encoding.rs`
  and `lowmem/mod.rs` changed (`git diff --stat`); the old patch does not apply and must be
  ported by hand.
* **Risk: the key switch under upstream's layout.** §2.3: its first level-1 round is overfull
  for any placement. Not a finding of a leak; a reason for M5.

## 8. Implementation plan

### Rust (on `51fd6c3e`, in order; each step builds and passes the tests)

1. **`placement_s.rs`** (port of `70382ecb`, ~500 lines carried, ~40 changed): `Layout` gains
   `end: usize` (= `E`); `copied`, `copies`, `valid`, `mask_with` (data at `end − active`),
   `extend_weights`, `on_pads` use `end` where they used `words`; the message stays `words`
   long with a zero suffix. `Blocks::for_key(counts, lanes_log, final_words = end / 128, region)`
   unchanged in its checks. Unit tests: the member table of §2.2, the refusals (N=5 at 2,048,
   key switch without floor), every pad cancels, the tail is zero.
2. **`mod.rs`** (~350 lines): `enum Placement { Seeded, Structured(Blocks) }` with
   `serde(skip)`; `Policy::new_structured(…, region)` with the region rule and its one
   recomputation; an `occupied_words()` used by `final_message_words` (`mod.rs:206`) and
   `code_dimension` (`:211`), equal to `mask_layout().message_end()` for seeded keys;
   `counts()`; the frame byte 2 (§3); `E` in `update_key_digest` and in the policy of the BEEP
   transcripts for S′ (`bind_policy` upstream, `PolicyTranscripts::new` at `316c2238`, §1);
   `prepare_message` and `physical_weights` with an optional seed; the tape in
   `Transcript::points`, `Transcript::coins` (new in commit 1, `mod.rs:819` at `51fd6c3e`),
   `positions`, and `record_weights` at level 1; the check in `beep::prove` returning
   `ProveError::Retryable(PublicAbort::PublicCheck)`.
3. **`public_check.rs`** (~715 lines carried, ~30 changed): code unchanged; the hand-built
   tapes of its tests move to the S′ counts (33/26 at `2^16`).
4. **Ports into drifted files** (~120 lines): `NovelBasis::factors` in `pcs/commitment.rs`;
   `Binding::mixer_seed: Option<Seed>` in `pcs/mod.rs` and `proof/proof_encoding.rs`; the
   ladder prefix `beep-mask-pallas-compact-s[/<region>[/<floor>]]:` in `proof/keygen.rs`
   (`:237-275`); `into_device` refusal in `lowmem/mod.rs` (or, for D2(b) on the device, the
   placement in the device key and a version bump, ~100 more); the message of
   `PublicAbort::PublicCheck` in `error.rs`.
5. **`structured_tests.rs`** (~770 carried, ~150 changed): members from real policies; frames;
   cross-rejection, now with the decisive case of an S′ and a seeded key with **equal `E`**;
   the rank test on the `2^n` message with the prefix check of M1; the measurement test.
6. **Orchard test** (~30): the N=2 relation under S′ against the pinned seeded key.
7. **Measurements M1–M4** (and M5 if D2 is open).

Total about 2,600 lines in the diff, of which about 1,500 are tests, as for the old S.

### Lean (after the probe and D1–D2; each step builds before the next)

1. **`RecoveryPolicyBits.lean`** (iii, ~80 lines): `johnson` with the dimension, `policyBits`
   with the occupied words, the four lists as theorems at the per-key `E`.
2. **`KeyOpening.lean`** (iii, ~250): five per-key geometries and `Family` members, exact
   occupancy theorems, `laterCount`, `card_padIdx`; docstrings of `LayoutSFamily.lean` (words =
   occupied prefix; tail outside the model).
3. **Optional `ZeroSuffix.lean`** (new, ~60): `Covers` under extension by zeros (§2.5), so that the
   prefix model is a lemma and not only a reading.
4. **`KeyOpeningRoom.lean`, `KeyOpeningRust.lean`, `KeyOpeningSites.lean`** (ii, ~450):
   `CheckRoom`, counts, cap bounds, squeezes, `OpenSized` per key.
5. **`KeyOpeningComplete.lean`** (ii, ~400): per-key constants; re-derive the tier-2 bound.
6. **`KeyOpeningHiding.lean`** (iii, ~300): per-key wrappers with `hblocks`.
7. **`KeyOpeningRom.lean`, `KeyOpeningRomComplete.lean`, `KeyOpeningInstance.lean`,
   `KeyOpeningRomPallas.lean`, `KeyOpeningRomOrder.lean`** (ii, ~1,500 changed lines, mostly
   mechanical: the shared `2^16` section splits into three).
8. **Key switch files** (ii, ~400) per D2.
9. **`KeyProfilesRom.lean`, `KeyProfilesOrder.lean`** (and `KeyProfilesUncapped.lean` where it
   exists) (ii, ~600).
10. **Notes**: `key-profiles.md`, `generic-geometry.md`, `rust-placement-s.md` (pointer to this
    note).

About 4,000 changed lines; no new mathematics beyond step 1's argument and the optional
step 3. The main risks are elaboration time of `decide` on the new counts (they stay sums over
`Fin 4` and `Fin 3`, as in `generic-geometry.md` §8) and the length of the per-key statements in
step 7.

# The five key profiles at 3,072 pads, and the Lean literals of `key-profiles-tz.md` they move

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

This note measures the profiles of the five production Hinoki keys on the local Rust branch
`hinoki-zk-3072` of `common` at `316c2238`, and compares them with the numbers at `9e958c4c`
(`notes/key-profiles-tz.md`). The branch has three parts:
* upstream `main` at `9193b6fe`, 125 commits after `9e958c4c`, 51 of them in `crates/hinoki`;
* `9ab3e3e1`, the zero-coin rejection and the retryable public abort (`51fd6c3e` rebased);
* `316c2238`, which absorbs the static BEEP policy into both BEEP transcripts at key generation.

The placement S′ commit (`adc8c024`) is not on the branch.

One upstream change moves the numbers: the compact mask grows from 2,048 to 3,072 pads
(`8fb68c5a`, with `35bfda8a` and `873ad2bf`). The relations, the Pallas and fp64 layouts, the
binary masks and every circuit, Akita and ring-switch count are the same as at `9e958c4c`. Only
the digests changed besides the opening (`8d4e72c6`).

The five keys:
* IronwoodJoinSplit N=2 (`js2`);
* IronwoodJoinSplit N=5 (`js5`);
* OrchardRecovery (`orchard`);
* SaplingRecovery (`sapling`);
* the key switch authorization (`keyswitch`).

How each value was obtained:
* **M**, measured: printed by the probe during key generation and one honest proof;
* **R**, read: read from the source at `316c2238`, with file and line;
* **D**, derived: computed from measured values with the Python transcription of the Lean
  definitions of `key-profiles-tz.md` (`<scratch>/probe-3072/tools/derive-3072.py`). The Lean
  itself was not run.

Rust paths are relative to `crates/hinoki/src/` unless they start with `orchard/`, which stands
for `crates/orchard/src/circuit/halo2/recovery/`. The Lean names and lines are those of
`key-profiles-tz.md`; many of them no longer exist in the Lean (section 3).

## 1. Method

1. `git archive 316c2238` of `common` (`crates`, the workspace manifest, the lock file and the
   toolchain file), extracted into `<scratch>/probe-3072/src-pristine` and copied to
   `<scratch>/probe-3072/src`. No git state and no working tree of `common` was touched.
2. The probe of `9e958c4c` was ported (`<scratch>/probe-3072/tools/probe-3072.py`). It prints
   the same lines as before (section 1 of `key-profiles-tz.md`). Four anchors moved:
   * `Blake2sTranscript::with_domain` now builds `Self(…, None)` (`9ab3e3e1`);
   * the fold challenge is drawn by `transcript.coins(1)?[0]` (`9ab3e3e1`);
   * the BEEP prover returns `Ok(proof)` (`9ab3e3e1`);
   * `Transcript::new` takes the transcript that `Policy::opening_transcript` starts
     (`316c2238`).

   Since `316c2238` the two BEEP transcripts take their domain at key generation, and a proof
   clones them. So the probe prints a `DOMAIN` line, marked `(key prefix)`, in
   `Policy::binding_points` and `Policy::opening_transcript`, and `count.py` attributes the BEEP
   samples to the same transcripts as before.
3. One release build (`--features recovery-circuit,test-rigidity,test-device-key`). The same five
   tests as at `9e958c4c`, each under `systemd-run --user --scope -q -p MemoryMax=24G`. All five
   passed.
4. `count.py` counts the samples, the searches and the BEEP draws per proof (unchanged).
   `table.py` sets the `BEEP` lines of the two revisions side by side. `derive-3072.py` is
   `derive.py` with the geometry of `9e958c4c` as the old one and that of `316c2238` as the new
   one.

## 2. Probe output per key

New values, with the value at `9e958c4c` in parentheses where it differs. All values are **M**
unless marked.

### Profile of the relation and opening

Every quantity of this table in `key-profiles-tz.md` is unchanged, at all five keys:
* relation bits, slots, limbs, equations, products, `binary_start`, arithmetic bits;
* binary gates and products, Pallas messages, products, words and `proof_len`;
* `columns_log`, `log_bits`, `column_bits`, data columns, `folds`, `fold_bits`;
* `first_bit`, `column_start`, `round_start`, `pallas_start`, `quotient_start`, `end_word`;
* mask words, `data_words` (30916, 69332, 34525, 51931, 3692) and `compact_opening_work`;
* `group_terms`.

The probe lines `RELATION`, `BINARY`, `PALLAS`, `OPENING`, `MASKS`, `PROFILE` and `POLICY` agree
byte for byte with those of `9e958c4c`, except that `POLICY` now prints the policy's transcripts
as `PolicyTranscripts { .. }`.

The digests changed (`8d4e72c6`, which halves what a key digest hashes, and with it the circuit
digest). The pinned files in `crates/orchard/src/circuit_data/` changed with them in that
commit.

| key | circuit digest (first 4 bytes) | key digest (first 4 bytes) |
|---|---|---|
| js2 | `8690cfad` (`6cafe189`) | `f76641ff` (`6d74e0ee`) |
| js5 | `6d395b74` (`73d21c91`) | `384b6d38` (`7544dec4`) |
| orchard | `d2e5ae0f` (`3b180fe3`) | `fbd088dd` (`add1be86`) |
| sapling | `847a785c` (`24efa34d`) | `952d2bc4` (`46b0cc7e`) |
| keyswitch | `04ef8751` (`49551842`) | `899d77a5` (`58bffa67`) |

`316c2238` leaves the key digest as it was: these are also the digests at `9193b6fe`.

### Policy, layout and security of the opening

| quantity | js2 | js5 | orchard | sapling | keyswitch |
|---|---|---|---|---|---|
| ladder (**R**) | `6-8~14-10` | same | same | same | `4-7~12-10` |
| `packed_log`, words | 16, 65536 | 17, 131072 | 16, 65536 | 16, 65536 | 13, 8192 |
| frame | `f0 12 04 76 03 38` | `f1 …` | `f0 …` | `f0 …` | `ed 0d 04 54 03 37` |
| `PAD_WORDS` (**R**, `pcs/beep/compact_mask.rs:18`) | **3072** (2048) | same | same | same | same |
| `message_end` (occupied words) | **34048** (33024) | **72448** (71424) | **37632** (36608) | **55040** (54016) | **6784** (5760) |
| `data_start` = `message_end − data_words` | **3132** (2108) | **3116** (2092) | **3107** (2083) | **3109** (2085) | **3092** (2068) |
| zero suffix (`words − message_end`) | 31488 (32512) | 58624 (59648) | 27904 (28928) | 10496 (11520) | 1408 (2432) |
| `final_log` (final-message domain) | 9 (512) | 10 (1024) | 9 (512) | 9 (512) | 6 (64) |
| `final_message_words` (sent) | **266** (258) | **566** (558) | **294** (286) | **430** (422) | **53** (45) |
| unsent final tail | 246 (254) | 458 (466) | 218 (226) | 82 (90) | 11 (19) |
| masked blocks per lane, hidden pads per lane | 242, **3048** (2032) | 542, 3048 | 270, 3048 | 406, 3048 | 29, 3048 |
| `view_count` | **1047** (1039) | **1374** (1366) | **1098** (1090) | **1296** (1281) | **1229** (1182) |
| level 0: `code_dimension` (Reed–Solomon dimension) | **2128** (2064) of 4096 | **4528** (4464) of 8192 | **2352** (2288) of 4096 | **3440** (3376) of 4096 | **424** (360) of 512 |
| level 0: explicit `johnson` (bad, list) | (238509, 5458) ((238867, 5475)) | (475532, 6274) ((475878, 6346)) | (237297, 5496) ((237637, 5445)) | (232098, 5584) ((232379, 5674)) | (6326, 706) ((6472, 638)) |
| level 0: queries | 32 | 33 | 33 | 36 | **54** (52) |
| level 0: `fold_work`, `batch_work` | 18, 13 | 19, 13 | 18, 13 | 18, 13 | 13, 10 |
| level 0: `fold_sample_bits` | 578 | 580 | 578 | 578 | 565 |
| level 0: DEEP points per fold | 6,6,6,5 | 6,6,6,6 | 6,6,6,5 | 6,6,6,5 | 5,5,5,5 |
| level 1: `code_dimension` (Reed–Solomon dimension) | **266** (258) of 512 | **566** (558) of 1024 | **294** (286) of 512 | **430** (422) of 512 | **53** (45) of 64 |
| level 1: explicit `johnson` | (125039, 454) ((125128, 452)) | (249707, 473) ((249793, 473)) | (124736, 455) ((124821, 454)) | (123436, 454) ((123506, 453)) | (7525, 266) ((7576, 246)) |
| level 1: queries | 25 | 26 | 26 | **28** (27) | **32** (31) |
| level 1: `fold_work`, `batch_work` | 17, 9 | 18, 9 | 17, 9 | 17, 9 | 13, **9** (8) |
| level 1: DEEP points per fold | 5,5,5 | 6,5,5 | 5,5,5 | 5,5,5 | 5,5,5 |
| coins (7 fold challenges + batching scalars) | 90 | 93 | 91 | 94 | **109** (107) |
| salts (queries of both levels) | 57 | 59 | 59 | **64** (63) | **86** (83) |
| `fixed_bytes` of the opening | 18720 (18592) | 24016 (23888) | 19600 (19472) | 22928 (22656) | 22560 (21712) |
| proof-byte bounds | 19616..=41856 | 25072..=49744 | 20592..=43440 | 23824..=48528 | 23104..=43168 |
| BEEP proof bytes, `accepts_len` | 40416 (40608), true | 48240 (47632), true | 41904 (40816), true | 46864 (46400), true | 40672 / 41088 / 41056 (39632 / 39824 / 39248), true |

Coin blocks, in the form of `coin_blocks` (`pcs/beep/mod.rs`, tests):
* js2 `[3, 1,7, 1,7, 1,7, 1,6, 35, 1,6, 1,6, 1,6]`, unchanged;
* js5 `[…, 36, …]`, orchard `[…, 36, …]`, sapling `[…, 39, …]`, unchanged;
* keyswitch `[3, 1,6, 1,6, 1,6, 1,6, 57, 1,6, 1,6, 1,6]`, was `… 55 …`.

The block after the level switch is `1 + pins + q₀`, so only the key switch's level-0 queries move
it. `9ab3e3e1` makes every one of these coins a zero test (`pcs/beep/mod.rs:959`, `coins`), so
`h0Count` now counts coins that the Rust tests, at all five keys.

The probe's `wire_fields` equals `view_count − BINDING_SAMPLES` at every key: 1045, 1372, 1096,
1294, 1227. This is the Lean `laterCount` with `finalWords` set to `final_message_words` (**D**,
section 3).

The proof bytes vary from proof to proof with the multiproof siblings, as before. Every proof
stays inside the bounds.

### Searches and samples per proof

These are unchanged at all five keys:
* the searches: compact 357, 394, 369, 370, 300; circuit 40, 44, 41, 43, 34; opening 18;
* the widths of the compact searches, and the largest search, 9 bits;
* the 16-, 32- and 64-byte samples of the circuit, Akita and ring-switch transcripts. The
  8-byte samples are prime rejections and vary from run to run.

So `nRounds` and the stop counts are unchanged.

The opening's 16-byte samples are 189, 196, 192, **200** (199) and **234** (229). Each is still
the sum of the drawn points, the 7 fold challenges, the positions drawn and 2. No position was
drawn twice.

Opening search bits, by phase:
* 2^16 keys: equal to `recovery16BitsList`, unchanged;
* js5: equal to `recovery17BitsList`, unchanged;
* keyswitch: **`[10,13]×5 ++ [9,13]×4`** (`[10,13]×5 ++ [8,13]×4`). The level-1 `batch_work`
  is 9 again, the value of the Lean's `keySwitchBitsList`.

## 3. The Lean literals

**What the Lean takes.** The only Lean definitions that change at `9193b6fe` are
`Geometry.keySwitchTz`, `keySwitchTz_laterCount`, `keySwitchTz_occupied` and
`policyBits_keySwitchTz`: the seeded key switch on the zero-suffix layout, which no game uses,
now with the key switch column of section 2 (53 final words, 54 / 32 queries, 1227 values after
the pins, `3072 + 128 ⌈n/128⌉ = 128 · 53`, the bits `[10,13]×5 ++ [9,13]×4`). The rest of
this section does not describe the Lean as it is:

* The four Recovery keys are stated on the per-key S′ geometries of `KeyOpening.lean`
  (`Geometry.joinSplit2`, `orchardRecovery`, `saplingRecovery`, `joinSplit5`). S′ takes its own
  region and does not read `PAD_WORDS`, so their constants do not change at 3,072 pads
  (`s-3072.md`, section 8). The `recovery16` and `recovery17` geometry names of the rows below
  (`Geometry.recovery16`, `Geometry.recovery17`, `recovery16_laterCount`, `recovery16_fit`,
  `recovery17_fit`, `recovery16_goodCount`, `recovery16_openSized` and the like) are those of
  `key-profiles-tz.md` and no longer exist; the S′ geometries replace them.
* The key switch rows with `Geometry.keySwitch`, `keySwitch_laterCount`, `keySwitch_h0Count`,
  `capBound_keySwitch₀` / `₁`, `keySwitch_beepBlocks`, `keySwitch_fit` and the other
  `keySwitch_` names compare the measured zero-suffix key switch with literals of the
  full-message key switch of `8fd5d966` (`KeyOpeningFull.lean`). The Lean keeps the key switch
  games at `8fd5d966` on purpose, so these literals do not change.

Rows are the rows of section 3 of `key-profiles-tz.md` whose value at 3,072 pads differs from
the value at `9e958c4c`, then the rows that the larger mask adds. "Lean" is the literal in the
Lean; "at `9e958c4c`" and "at 3,072" are **M** unless marked **D**.

The derived values read `finalWords` in the two ways of `key-profiles-tz.md`: *dom*, the
final-message domain `2 ^ final_log`, and *sent*, `final_message_words`. Only *sent* matches the
disclosures of the Rust.

### 3.1 Changed from `9e958c4c`

| key | Lean name, file:line (as in `key-profiles-tz.md`) | Lean | at `9e958c4c` | at 3,072 |
|---|---|---|---|---|
| sapling | `Geometry.recovery16.queries₁`, `KeyOpening.lean:66` | 28 | 27 | 28 |
| keyswitch | `Geometry.keySwitch.queries₀`, `.queries₁`, `KeyOpening.lean:91-92` | 58, 33 | 52, 31 | 54, 32 |
| js2 / orchard / sapling | `Geometry.recovery16.finalWords`, `KeyOpening.lean:62` | 512 | dom 512; sent 258 / 286 / 422 | dom 512; sent 266 / 294 / 430 |
| js5 | `Geometry.recovery17.finalWords`, `KeyOpening.lean:75` | 1024 | dom 1024; sent 558 | dom 1024; sent 566 |
| keyswitch | `Geometry.keySwitch.finalWords`, `KeyOpening.lean:88` | 64 | dom 64; sent 45 | dom 64; sent 53 |
| js2 / orchard / sapling | `recovery16_laterCount`, `KeyOpening.lean:97` | 1408 | sent 1037 / 1088 / 1279; dom 1291 / 1314 / 1369 | **D** sent 1045 / 1096 / 1294 (= `view_count − 2`, **M**); dom 1291 / 1314 / 1376 |
| js5 | `recovery17_laterCount`, `KeyOpening.lean:100` | 1924 | sent 1364; dom 1830 | **D** sent 1372 (**M**); dom 1830 |
| keyswitch | `keySwitch_laterCount`, `KeyOpening.lean:103` | 1309 | sent 1180; dom 1199 | **D** sent 1227 (**M**); dom 1238 |
| keyswitch | `keySwitchBitsList`, `RecoveryPolicyBits.lean:194`; `policyBits_keySwitch … 11 13`, `:200` | `[10,13]×5 ++ [9,13]×4`, slack 11 | `[10,13]×5 ++ [8,13]×4`, slack 10 | `[10,13]×5 ++ [9,13]×4` (the Lean list again), slack 10 (**R**, `orchard/key_switch/authorization.rs:56`) |
| keyswitch | `keySwitch_beepBlocks`, `KeyOpeningSites.lean:182` | 10354706 | **D** 10223634 | **D** 10354706 (the Lean value again) |
| keyswitch | `keySwitch_openSized` stage 3, `KeyOpeningSites.lean:92`; `KeyOpeningRust.lean:99-108`; "the batch at the switch has 66 squeezes" | 225; 66 | **D** 219; 60 | **D** 221; 62 (stages 1 and 2 stay 51, 130) |
| keyswitch | opening squeezes `+ 408`, `KeyOpeningSites.lean:237`; `KeyOpeningRom.lean:1122`, `:1136`; `KeyOpeningRomPallas.lean:1715` | 408 | **D** 402 | **D** 404 |
| keyswitch | `keySwitch_keyBlocks`, `KeyOpeningSites.lean:237` | 34473580 | **D** 34342490 | **D** 34473568 |
| keyswitch | `Tt` bound `34670188`, `KeyOpeningRom.lean:62` | 34670188 | **D** 34539098 | **D** 34670176 (`keyBlocks` + 3·2^16, as before) |
| sapling | `capBound_recovery16₁`, `KeyOpeningRust.lean:117`: `capBound (2^17) 28 64 ≤ 2^-380` | q 28 | q 27; **D** 433.6 | q 28; **D** 417.8, so 380 still holds |
| keyswitch | `capBound_keySwitch₀`, `₁`, `KeyOpeningSwitchRom.lean:59`, `:64`: `≤ 2^-430`, `2^-725` | 58, 33 | 52, 31; **D** 495.0, 753.7 | 54, 32; **D** 473.4, 739.6, so both still hold |
| keyswitch | `keySwitch_h0Count`, `_h0ExtraCount`, `KeyOpeningRoom.lean:365`, `:368` | 113, 104 | **D** 107, 98 | **D** 109 (= coins **M**), 100 |
| js2 / orchard / sapling | `recovery16_goodCount`, `KeyOpeningRoom.lean:215`; `311473` in `KeyOpeningComplete.lean` | 311473 | **D** dom 311455 / 311458 / 311467; sent 157023 / 174050 / 256747 | **D** dom unchanged; sent 161887 / 178914 / 261611 |
| js2 / orchard / sapling | `59 * 2 ^ 16` (`h2Count · 2^lanes · finalWords`), `KeyOpeningComplete.lean:226-229` | 59·2^16 | **D** sent 1948416 / 2159872 / 3186944 | **D** sent 2008832 / 2220288 / 3247360 |
| js5 | `recovery17_goodCount` `671923`, `KeyOpeningRoom.lean:298`; `60 * 2 ^ 17` | 671923 | **D** dom 671908; sent 366212 (and 4285440) | **D** dom 671908; sent 371460 (and 4346880) |
| keyswitch | `keySwitch_goodCountH` `39076`, `KeyOpeningSwitch.lean:526`; `50 * 2 ^ 13` | 39076 | **D** dom 39066; sent 27514 (and 288000) | **D** dom 39069; sent 32381 (and 339200) |
| sapling | `recovery16_coinFreeBadPruned_prob_le` `1064 / 131045`, `KeyOpeningComplete.lean:236-250` | 1064, 131045 | **D** 972/131046 | **D** 1008/131045 |
| sapling | tier-2 numerals `531468`, `756`, `17172923070`, `1290010624`, `68700341556`, `KeyOpeningComplete.lean:252-275` | as listed | **D** 442260, 702, 17173185162, 1114767360, 68701389990 | **D** 476280, 756, 17172923070, 1156055040, 68701389990 |
| sapling | tier-2 value `186 / 10 ^ 6`, `187 / 10 ^ 6` (and its copies, `key-profiles-tz.md` 3.1) | 186, 187 | **D** ×10^6: 152.04 | **D** ×10^6: 158.75 |
| sapling | `wideBoundReal` sum `106 / 10 ^ 12`, `107`, `KeyOpeningRomComplete.lean:382-391`, `:512` | 106, 107 | **D** ×10^12: 93.24 | **D** ×10^12: 100.27 |
| keyswitch | `keySwitch_coinFreeBadPruned_degree_prob_le` `7 / 25`, `1980/8160 + 1653/8135 · 1485/8160`, `KeyOpeningSwitchDegree.lean:76-112`; `2801 / 10 ^ 4`, `:159` | d = 15, 0.2796 | **D** d = 15: 0.2557; least d 13: 0.2216 | **D** d = 15: 1920/8161 + 1431/8139 · 1440/8161 = 0.2663; the least d is now 14: 1792/8161 + 1431/8139 · 1344/8161 = 0.2485 |
| keyswitch | `keySwitch_extraWide_prob_le` `67 / 10 ^ 6`, `68`, `KeyOpeningSwitchDegree.lean:127`, `:183` | 67, 68 | **D** ×10^6: 24.34 | **D** ×10^6: 34.80 |

Unchanged from `9e958c4c` (the values of `key-profiles-tz.md` 3.1 stand):
* `folds`, `witnessBits`, the starts, `end_word`, data columns, `dataWords`, `keyNumbers`, the
  `words_le`/`end_le` bounds and the endpoint hypotheses of js2, js5 and orchard;
* the queries of js2 (32, 25), orchard (33, 26), js5 (33, 26), and sapling's level 0 (36);
* `recovery16_openSized` and `recovery16_squeezes` (135 / 136 / 139), `recovery17_openSized`
  (138), the opening squeezes 260 / 261 / 264 and 265, the `keyBlocks` of js2, orchard, sapling
  and js5, and the `Tt` bounds 287245597 and 473498939;
* `h0Count`, `h0ExtraCount` of the 2^16 keys (90 / 91 / 94, 81 / 82 / 85) and of js5 (93, 84);
* `capBound` exponents of js2, orchard, js5, and sapling's level 0;
* the `coinFreeBadPruned` bounds, tier-2 and `wideBoundReal` values of js2, orchard and js5.

`policyBits` was not run. The measured bit lists are given instead.

### 3.2 Added by the larger mask

The mask size enters the Lean through the region before the data, not only through the
geometry. These literals of section 3.2 of `key-profiles-tz.md` move with `PAD_WORDS`:

| key | Lean name | Lean | at `9e958c4c` | at 3,072 |
|---|---|---|---|---|
| 2^16 keys | `recovery16_fit`, `KeyOpening.lean:215`; `words_le` bounds 63488 | 63488 | **R** 63488 = 2^16 − 2048 | **D** 62464 = 2^16 − 3072 |
| js5 | `recovery17_fit`, `KeyOpening.lean:221` | 128512 | **R** 129024 | **D** 128000 = 2^17 − 3072 |
| keyswitch | `keySwitch_fit`, `KeyOpening.lean:226`; `words_le` bound 6144 | 6144 | **R** 6144 = 2^13 − 2048 | **D** 5120 = 2^13 − 3072 |
| all | the pad region before the data in `KeyOpening.dataOf` and the layout of section 4.1 of `key-profiles-tz.md` | 2048 | 2048 | 3072 |

The bound is `PAD_WORDS + data_words.next_multiple_of(final_lanes) ≤ words`
(`pcs/beep/compact_mask.rs:61-62`, `message_end`, checked by `Layout::visit` and `mask`). Every
key still fits: the largest `message_end` is 72448 of 131072 (js5). The per-lane bound
`⌈data_words / final_lanes⌉ ≤ PAD_WORDS − ⌈PAD_WORDS / final_lanes⌉` (`pcs/beep/mod.rs:217`)
is now 3048 per lane, and `view_count ≤ PAD_WORDS` (1374 at most) holds with more room.

The `2 ^ 15` policy of the Rust tests moved from 30,100 to 29,076 data words, which keeps its
occupied prefix beside 3,072 pads (`873ad2bf`). It was not measured again.

## 4. The upstream commits behind each difference

Each row names the columns of section 2 that it moves.

1. **`8fb68c5a` raises the compact mask to 3,072 pads** (`pcs/beep/compact_mask.rs:18`).
   Merged in `39fd4026`, with `35bfda8a` (a compile-time check that the pads fill whole
   final-fold blocks at the widest second fold; no number changes) and `873ad2bf` (the 2^15 test
   policy keeps its domain).
   * `message_end`, `data_start` and the zero suffix move by 1,024 words at every key.
   * The code dimension is `message_end >> (…)`, so it grows by 64 words per level-0 lane and 8
     per level-1 lane. With it the Johnson list and `bad_positions`, and so the queries where
     they cross a step: sapling's level 1 (27 → 28), the key switch's two levels (52 → 54,
     31 → 32), and the key switch's level-1 `batch_work` (8 → 9).
   * `final_message_words` grows by 8 at every key, so `view_count`, the wire fields and
     `laterCount` grow by 8, plus the new queries' rows at sapling (+7) and the key switch (+39).
   * The coins, salts, proof-byte bounds and the opening's 16-byte samples follow the queries.
   * The hidden pads per lane grow from 2032 to 3048, and the fit bounds of section 3.2 drop by
     1,024.
2. **`8d4e72c6` halves what a key digest hashes**. It changes every circuit digest and key
   digest, and their pinned files. No opening quantity changes.
3. **`9ab3e3e1` (`51fd6c3e` rebased) rejects every fold challenge and batching scalar at zero**.
   No count changes. Every coin of the `coins` row is now tested, so `h0Count` counts tested
   coins at all five keys.
4. **`316c2238` absorbs the static policy at key generation**. Both BEEP transcripts absorb the
   frame, `LAYOUT_VERSION` (1, provisional), `PAD_WORDS` and `data_words` once
   (`pcs/beep/mod.rs:118-147`, `PolicyTranscripts`), and a proof clones them and absorbs the root
   and then the seed (`:375-381`). Before, each proof absorbed the root, the frame, `data_words`
   and the seed. No count changes. The `DOMAIN` lines of the two BEEP transcripts now appear at
   key generation, and the probe marks the clones (section 1).

The other upstream commits since `9e958c4c` leave every measured number as it was:
* `7d349f90` folds the payment and the key switch *validity* openings by 16; it changes neither
  the key switch authorization nor the four recovery keys;
* `33aed3c3` adds a study of one fewer query for Bonsai payments as a test; the policy is
  unchanged;
* `ce6c6951` defers the verifier's evaluation rows to the terminal check; the transcript is
  unchanged;
* the remaining `perf(hinoki)` commits change how the key is built, not the relation: the
  `RELATION`, `BINARY`, `PALLAS`, `OPENING` and `MASKS` lines are identical.

## 5. Not measured

* The Lean was not built or run. Every **D** value comes from the Python transcription of
  `key-profiles-tz.md` section 6. The transcription reproduces the `9e958c4c` values of that
  note exactly.
* `policyBits` was not run with the new dimension. The measured bits are given instead.
* The Lean line numbers are those of `key-profiles-tz.md`; the Lean files were not read again
  for the rows of section 3 (see its first paragraph for what the Lean takes).
* The 8-byte prime-rejection samples are random and were not compared.
* `placement S′` is not on this branch; its public check and its effect on the coins and the
  layout are not measured here.

## 6. Reproduce

`<scratch>` is a scratch directory and `<common>` a checkout of `common` that contains
`316c2238`.

```sh
P=<scratch>/probe-3072
mkdir -p $P/src-pristine $P/logs-run
git -C <common> archive 316c2238 crates Cargo.toml Cargo.lock rust-toolchain.toml \
  | tar -x -C $P/src-pristine
cp -a $P/src-pristine $P/src
python3 -I $P/tools/probe-3072.py $P/src

cd $P/src
CARGO_TARGET_DIR=<target> systemd-run --user --scope -q -p MemoryMax=16G \
  cargo test --locked --release -p zakura-orchard \
  --features recovery-circuit,test-rigidity,test-device-key --lib --no-run

$P/tools/run.sh $P/logs-run      # the five tests, as in key-profiles-tz.md section 7
python3 -I $P/tools/count.py $P/logs-run > $P/logs-run/count.txt
python3 -I $P/tools/table.py <scratch>/probe-tz/logs $P/logs-run
python3 -I $P/tools/derive-3072.py > $P/logs-run/derive.txt
```

The key switch test makes three proofs; the others make one.

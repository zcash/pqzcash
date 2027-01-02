# The five key profiles at `9e958c4c`, and the Lean literals they change

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

This note measures the profiles of the five production Hinoki keys at the Rust revision `9e958c4c`
(upstream `main` of `common`) and compares them with every per-key number that the Lean uses. The
Lean numbers were measured at `8fd5d966` (`notes/key-profiles.md`). Between the two revisions
there are 177 commits, 63 of them in `crates/hinoki`. One of them, the zero-suffix layout of the
compact BEEP opening (`30cc90b9`, `57aa8b76`, `75fe3f35`), changes the opening; three others
inline private advice (`88a9a969`, `14964f64`) and shrink three relations.

The five keys:
* IronwoodJoinSplit N=2 (`js2`);
* IronwoodJoinSplit N=5 (`js5`);
* OrchardRecovery (`orchard`);
* SaplingRecovery (`sapling`);
* the key switch authorization (`keyswitch`).

In the key table of "How Hinoki Works" (`crates/hinoki/docs/writeup.typ` of zakura-core/common#1420,
at `133038b9`, `tab-keys`), IronwoodJoinSplit N=2 and N=5 are the signed Recovery 2×2 and 5×5 keys:
their data words (30,916 and 69,332) and queries (32 + 25 and 33 + 26) in section 2 are those of
that table. OrchardRecovery and SaplingRecovery are not in it. The key switch here is the key
switch authorization key, not the writeup's key switch validity key, which folds the second BEEP
level by `s = 16`. The writeup's Bonsai payment keys are not covered.

How each value was obtained:
* **M**, measured: printed by the probe during key generation and one honest proof;
* **R**, read: read from the source at `9e958c4c`, with file and line;
* **D**, derived: computed from measured values with a Python transcription of the Lean
  definition that produces the literal (`<scratch>/probe-tz/tools/derive.py`). The Lean itself was
  not run.

Rust paths are relative to `crates/hinoki/src/` unless they start with `orchard/`, which stands for
`crates/orchard/src/circuit/halo2/recovery/`. Lean paths are relative to `PQZcash/Hinoki/ZK/` on
the branch `fv-hinoki-zk`.

## 1. Method

1. `git archive 9e958c4c` of `common`, extracted into `<scratch>/probe-tz/src-pristine` and copied
   to `<scratch>/probe-tz/src`. No git state and no working tree of `common` was touched.
2. The probe of `8fd5d966` was ported to the new code (`<scratch>/probe-tz/tools/probe-tz.py`; the
   resulting diff is `<scratch>/probe-tz/probe-tz.patch`). It prints:
   * at key generation:
     * `KEY`, `RELATION`, `BINARY`, `PALLAS` (now with `proof_len`), `OPENING`, `MASKS` (now with
       `fits_compact_work`), `POLICY`, `PROFILE`;
     * `BEEP`: the new layout, per-level security and coins;
     * `DIGEST`: the circuit digest and the key digest;
   * at proving:
     * `DOMAIN`, `SAMPLE` and the three kinds of `SEARCH`, as before;
     * `BEEPDRAW` for every draw of the opening (points, fold challenges, positions with the number
       of draws);
     * `BEEPFINAL` (`used_words`, and whether the unsent suffix is zero);
     * `BEEPPROVE` (the proof bytes and `accepts_len`).

   The new `BEEP` line prints these layout quantities:
   * `data_words`, `message_end` (the occupied words), `data_start`, `tail_words`;
   * `final_log`, `final_message_words`, `final_tail`;
   * `view_count`, the frame bytes, `hidden_pads_per_lane`, `data_blocks_per_lane`;
   * per level:
     * `code_dimension` and, for comparison, the Reed–Solomon dimension `positions >> log_inv_rate`;
     * the default and the explicit `johnson` (bad positions, list size), `queries`;
     * `fold_work`, `batch_work`, `fold_sample_bits`, `fold_samples`, the sibling bounds;
   * the coin blocks, in the form of `coin_blocks` of `51fd6c3e`. That commit is not an ancestor
     of `9e958c4c`, so the probe recomputes the blocks from the policy;
   * the wire fields, the proof-byte bounds and the policy digest bytes.
3. Three quantities of the old probe no longer exist:
   * `Relation::sumcheck_counts()` is gone; the probe prints `gate_count()` and `product_count()`;
   * `relation.binary.levels` is gone; the probe prints `temporary_levels()`;
   * `Slot.width` is now a method; same value.

   `circuit::sumcheck::grind` moved: the circuit `SEARCH` hook now sits after
   `first_nonce(..).unwrap_or_else` in `proof/reductions/sumcheck.rs`. `ZERO_TAIL_FLAG` and
   `packed_log_and_flags` existed on the branch of `30cc90b9` but are gone in `57aa8b76`; nothing
   at `9e958c4c` reads them.
4. One release build. Five test runs, the same tests and features as at `8fd5d966`, each under
   `systemd-run --user --scope -q -p MemoryMax=24G`. All five passed.
5. `<scratch>/probe-tz/tools/count.py` counts, per proof and transcript:
   * the samples by width;
   * the searches by kind and bits;
   * the BEEP draws.
6. Every numeral of the Lean files was listed with its file and line
   (`<scratch>/probe-tz/tools/lean_nums.py`, output `<scratch>/probe-tz/lean/nums.txt`) and mapped
   by hand to a profile quantity.

## 2. Probe output per key

New values, with the value at `8fd5d966` in parentheses where it differs. All values are **M**
unless marked.

### Profile of the relation and opening

| quantity | js2 | js5 | orchard | sapling | keyswitch |
|---|---|---|---|---|---|
| relation bits | 3792238 (3989094) | 8686201 (9211109) | 4243856 (4506000) | 6488484 | 357139 |
| slots | 82203 (83123) | 180480 (182665) | 160044 (160872) | 184933 (184773) | same |
| limbs | 190467 (202427) | 414420 (442825) | 331477 (342817) | 441482 (441322) | same |
| equations (`eqLog`) | 21880 (22800), 15 | 49014 (51200), 16 | 44474 (45350), 16 | 51059, 16 | 1220, 11 |
| products | 38104 (33670) | 86053 (74932) | 46416 (37054) | 130478 | same |
| `binary_start` | 2166841 (2401441) | 4930078 (5487253) | 2077729 (2301109) | 4684062 | same |
| arithmetic bits | 2424832 (2621440) | 5177344 (5701632) | 4194304 (4456448) | 6422528 | same |
| binary gates (`gateLog`) | 1459810 (1460058), 21 | 3563731 (3564351), 22 | 1061524, 21 | 897031, 20 | 132733, 18 |
| binary products (`productLog`) | 1322120 (1321856), 21 | 3390281 (3389621), 22 | 27702, 15 | 39806, 16 | 92947, 17 |
| Pallas messages, products, words | 93, 12, 143 | 103, 12, 153 | 93, 12, 143 | 37, 1, 43 | 25, 1, 31 |
| Pallas `proof_len` (new) | 4264 | 4600 | 4264 | 1464 | 1032 |
| Pallas gate degree, rounds, groups | 5, 15, `[2,3,4,5,3]` | 5, 17, same | 5, 15, same | 2, 17, `[2]` | 2, 11, `[2]` |
| `columns_log`, `log_bits`, `column_bits` | 6, 22, 58 | 8, 24, 59 | 7, 23, 59 | 7, 23, 59 | 6, 20, 55 |
| data columns (`active`) | **37 (40)** | **79 (87)** | **64 (68)** | 98 | 16 |
| `folds` | **74 (80)** | **158 (174)** | **128 (136)** | 196 | 32 |
| `fold_bits` | 80 | 80 | 80 | 80 | 78 |
| `first_bit` | **3792256 (3989120)** | **8686208 (9211136)** | **4243968 (4506112)** | 6488576 | 357248 |
| `column_start` | 3801728 (3999360) | 8706432 (9233408) | 4260352 (4523520) | 6513664 | 361344 |
| `round_start` | 3803392 (4001024) | 8708096 (9235072) | 4262016 (4525184) | 6515328 | 363008 |
| `pallas_start` | 3809024 (4006656) | 8714240 (9241216) | 4267904 (4531072) | 6521216 | 368128 |
| `quotient_start` | 3845632 (4043264) | 8753408 (9280384) | 4304512 (4567680) | 6532224 | 376064 |
| `end_word` | **30047 (31591)** | **68389 (72506)** | **33632 (35688)** | 51036 | 2941 |
| mask words | 739 | 813 | 763 | 765 | 621 |
| `data_words` (committed) | **30916 (32460)** | **69332 (73449)** | **34525 (36581)** | 51931 | 3692 |
| `compact_opening_work` | true | true | true | false | false |

**At upstream `18b3a519`** (measured by the same key probe; the table above is the earlier
revision). The layout of every key is the same except SaplingRecovery's, and only the Pallas
relation of three keys shrank:

* SaplingRecovery: relation bits 6488484 → **6488678** (+194: the public withdrawal limit of 63
  bits, upstream `dfe5dda7`, #1296: 63 input bits and 131 gates); limbs 441482 → 441485;
  `binary_start` 4684062 → 4684124; binary gates 897031 → 897162 and binary products
  39806 → 39937 (`gateLog` 20 and `productLog` 16 unchanged); `first_bit`, `column_start`,
  `round_start`, `pallas_start`, `quotient_start` each +128 (6488704, 6513792, 6515456, 6521344,
  6532352); `end_word` 51036 → **51037**; `data_words` 51931 → **51932** (mask words 765 and
  trace packing 130 unchanged; still 406 blocks of 128 words). The Lean follows these numbers
  (`saplingRecoveryAddresses`, `saplingRecovery_dataWords`, `KeySizes.saplingRecovery`).
* IronwoodJoinSplit with two and five inputs, OrchardRecovery (Pallas side only): slots
  82203 → 82191, 180480 → 180456, 160044 → 160036; limbs 190467 → 190527, 414420 → 414540,
  331477 → 331517; equations 21880 → 21832, 49014 → 48918, 44474 → 44442 (`eqLog` 15, 16, 16
  unchanged); products 38104 → 37522, 86053 → 84889, 46416 → 46028; `binary_start` +1512,
  +3024, +1008. The witness bits, the pad starts, `end_word` and the data words are unchanged,
  and no Lean statement has these counts. The likely cause is upstream `dd2f4dd1` (#1347), not
  bisected.
* The key switch authorization: nothing moved.

`group_terms` changed with the inlining:
* js2 `[19027,14727,3078,1272]`, was `[18754,10764,3104,1048]`;
* js5 `[42514,33738,6837,2964]`;
* orchard `[22359,19363,3192,1502]`.

The Lean does not use them.

### Policy, layout and security of the opening

| quantity | js2 | js5 | orchard | sapling | keyswitch |
|---|---|---|---|---|---|
| ladder (**R**) | `6-8~14-10` | same | same | same | **`4-7~12-10` (`4-7~12-11`)** |
| `packed_log`, words | 16, 65536 | 17, 131072 | 16, 65536 | 16, 65536 | 13, 8192 |
| frame | **`f0 12 04 76 03 38`** (`d0…`) | **`f1 …`** (`d1…`) | **`f0 …`** | **`f0 …`** | **`ed 0d 04 54 03 37`** (`cd 0d 04 54 03 47`) |
| `message_end` (occupied words) | 33024 | 71424 | 36608 | 54016 | 5760 |
| `data_start` = `message_end − data_words` | 2108 | 2092 | 2083 | 2085 | 2068 |
| zero suffix (`words − message_end`) | 32512 | 59648 | 28928 | 11520 | 2432 |
| `final_log` (final-message domain) | 9 (512) | 10 (1024) | 9 (512) | 9 (512) | 6 (64) |
| `final_message_words` (sent) | **258** (512) | **558** (1024) | **286** (512) | **422** (512) | **45** (64) |
| unsent final tail | 254 | 466 | 226 | 90 | 19 |
| masked blocks per lane, hidden pads per lane | 242, 2032 | 542, 2032 | 270, 2032 | 406, 2032 | 29, 2032 |
| `view_count` | **1039** (1410) | **1366** (1926) | **1090** (1410) | **1281** (1410) | **1182** (1311) |
| level 0: `code_dimension` (Reed–Solomon dimension) | 2064 (4096) | 4464 (8192) | 2288 (4096) | 3376 (4096) | 360 (512) |
| level 0: explicit `johnson` (bad, list) | (238867, 5475) | (475878, 6346) | (237637, 5445) | (232379, 5674) | (6472, 638) |
| level 0: queries | **32** (38) | **33** (38) | **33** (38) | **36** (38) | **52** (58) |
| level 0: `fold_work`, `batch_work` | 18, 13 | 19, 13 | 18, 13 | 18, 13 | 13, 10 |
| level 0: DEEP points per fold | 6,6,6,5 | 6,6,6,6 | 6,6,6,5 | 6,6,6,5 | 5,5,5,5 |
| level 1: `code_dimension` (Reed–Solomon dimension) | 258 (512) | 558 (1024) | 286 (512) | 422 (512) | 45 (64) |
| level 1: explicit `johnson` | (125128, 452) | (249793, 473) | (124821, 454) | (123506, 453) | (7576, 246) |
| level 1: queries | **25** (28) | **26** (28) | **26** (28) | **27** (28) | **31** (33) |
| level 1: `fold_work`, `batch_work` | 17, 9 | 18, 9 | 17, 9 | 17, 9 | 13, **8** (9) |
| level 1: DEEP points per fold | 5,5,5 | 6,5,5 | 5,5,5 | 5,5,5 | 5,5,5 |
| coins (7 fold challenges + batching scalars) | 90 | 93 | 91 | 94 | 107 |
| proof bytes, `accepts_len` | 40608, true | 47632, true | 40816, true | 46400, true | 39632 / 39824 / 39248, true |
| key digest (first 4 bytes) | `6d74e0ee` | `7544dec4` | `add1be86` | `46b0cc7e` | `58bffa67` |

js2 coin blocks: `[3, 1,7, 1,7, 1,7, 1,6, 35, 1,6, 1,6, 1,6]`; the other keys follow the same pattern.

`view_count − BINDING_SAMPLES` equals the Lean `laterCount` evaluated with `finalWords` set to the
words sent, `final_message_words`: 1037, 1364, 1088, 1279, 1180 (**D**, `tools/derive.py`). So
the Rust now discloses `final_message_words` final words, not `2 ^ final_log`.

The Rust does not check the queries `bad_positions` it prints: they are inputs to
`distinct_queries`, `beep/mod.rs:447-464`.

### Searches and samples per proof

These are unchanged at all five keys.
* Searches (compact, circuit, opening):
  * js2 357, 40, 18;
  * orchard 369, 41, 18;
  * sapling 370, 43, 18;
  * js5 394, 44, 18;
  * keyswitch 300, 34, 18.
* The widths of the compact searches equal the Lean `…CompactBits` lists: `352×2 ++ [4,5,6,8,9]`,
  `364×2 ++ …`, `389×2 ++ [4,5,7,8,9]`, `365×2 ++ …` and `295×2 ++ …`. Every search has at most
  9 bits.
* The 16-, 32- and 64-byte samples of the circuit, Akita and ring-switch transcripts are
  unchanged. The 8-byte samples are prime rejections and vary from run to run. So `nRounds` and
  the stop counts are unchanged. The `folds` steps of `schedule` carry no coin
  (`Prefix.lean`, `CoinCode.none`), so the smaller `folds` does not change `nRounds` either.
* The opening's 16-byte samples in the binding transcript are 189, 196, 192, 199 and 229 (204,
  208, 204, 204, 243). Each is the sum of the drawn points, the 7 fold challenges, the positions
  drawn and 2. For js2:
  * points: 3, then 6+1+7, 6+1+7, 6+1+7, 5+1+6, then 2, then 35, then 5+1+6 three times;
  * positions: 32 + 25 (32 + 25 draws, no repeats).

  This is the Lean's stage sum with the caps replaced by the queries:
  `pins + stage₁ + (pins + q₀) + (1 + switchPins + q₀ + Σ(2d+2) + q₁) = 189`.
* Opening search bits, by phase:
  * 2^16 keys: equal to `recovery16BitsList`;
  * js5: equal to `recovery17BitsList`;
  * keyswitch: **`[10,13]×5 ++ [8,13]×4`**, where `keySwitchBitsList` has `[9,13]×4` at the
    end. The level-1 `batch_work` is now 8.

## 3. The Lean literals

Rows with a change come first. "Exists" says whether the Rust quantity behind the literal still
exists at `9e958c4c`. "Value at `9e958c4c`" is **M** unless marked **D**.

Two notes on the derived values:
* Where a derived value depends on what the Lean's `finalWords` should mean, both readings are
  given:
  * *dom*: the final-message domain `2 ^ final_log`, which keeps `Words = Tab lanes₀ (Tab lanes₁
    Final)` the physical words;
  * *sent*: `final_message_words`.

  Section 4 explains why only *sent* matches the disclosures of the Rust.
* The Lean shares one `Geometry.recovery16` among js2, orchard and sapling. At `9e958c4c` these
  three keys have different queries, so every geometry literal of `recovery16` splits into three
  values.

### 3.1 Changed

| key | Lean name, file:line | old | at `9e958c4c` | changed | exists |
|---|---|---|---|---|---|
| js2 | `Profile.joinSplit2.folds`, `KeyProfiles.lean:117`; `joinSplit2Addresses.folds` `:238` | 80 | 74 | yes | yes |
| js5 | `Profile.joinSplit5.folds`, `KeyProfiles.lean:140`, `:247` | 174 | 158 | yes | yes |
| orchard | `Profile.orchardRecovery.folds`, `KeyProfiles.lean:167`, `:256` | 136 | 128 | yes | yes |
| js2 | `joinSplit2Addresses.witnessBits`, `KeyProfiles.lean:236` | 3989094 | 3792238 | yes | yes |
| js5 | `joinSplit5Addresses.witnessBits`, `KeyProfiles.lean:245` | 9211109 | 8686201 | yes | yes |
| orchard | `orchardRecoveryAddresses.witnessBits`, `KeyProfiles.lean:254` | 4506000 | 4243856 | yes | yes |
| js2 | `joinSplit2_starts`, `KeyProfiles.lean:281-284`: first, column, round, pallas, quotient, end word | 3989120, 3999360, 4001024, 4006656, 4043264, 31591 | 3792256, 3801728, 3803392, 3809024, 3845632, 30047 | yes | yes |
| js5 | `joinSplit5_starts`, `KeyProfiles.lean:292-295` | 9211136, 9233408, 9235072, 9241216, 9280384, 72506 | 8686208, 8706432, 8708096, 8714240, 8753408, 68389 | yes | yes |
| orchard | `orchardRecovery_starts`, `KeyProfiles.lean:303-308` | 4506112, 4523520, 4525184, 4531072, 4567680, 35688 | 4243968, 4260352, 4262016, 4267904, 4304512, 33632 | yes | yes |
| js2 | `joinSplit2_fits` data columns, `KeyProfiles.lean:343` (and the docstring bits `2621440`, `4043648`) | 40 | 37 (bits 2424832, 3846016) | yes | yes |
| js5 | `joinSplit5_fits`, `KeyProfiles.lean:363` | 87 (5701632, 9280768) | 79 (5177344, 8753792) | yes | yes |
| orchard | `orchardRecovery_fits`, `KeyProfiles.lean:383` | 68 (4456448, 4568064) | 64 (4194304, 4304896) | yes | yes |
| js2 | `joinSplit2_dataWords`, `KeyProfiles.lean:445`: `dataWords p 31591 = 32460` | 31591, 32460 | 30047, 30916 | yes | yes |
| js5 | `joinSplit5_dataWords`, `KeyProfiles.lean:455` | 72506, 73449 | 68389, 69332 | yes | yes |
| orchard | `orchardRecovery_dataWords`, `KeyProfiles.lean:465` | 35688, 36581 | 33632, 34525 | yes | yes |
| js2 | `joinSplit2_keyNumbers`, `KeyProfiles.lean:529-541`: active, `count` term | 40, `80 * 80` | 37, `74 * 80` (still `< 2^24`, `≤ 2·2^16`) | yes | yes |
| js5 | `joinSplit5_keyNumbers`, `KeyProfiles.lean:551-563` | 87, `174 * 80` | 79, `158 * 80` | yes | yes |
| orchard | `orchardRecovery_keyNumbers`, `KeyProfiles.lean:573-585` | 68, `136 * 80` | 64, `128 * 80` | yes | yes |
| js2 | `joinSplit2_words_le`, `joinSplit2_end_le`, `KeyProfilesRom.lean:205-211` | 31591 | 30047 | yes | yes |
| orchard | `orchardRecovery_words_le`, `_end_le`, `KeyProfilesRom.lean:273-278` | 35688 | 33632 | yes | yes |
| js5 | `joinSplit5_words_le`, `_end_le`, `KeyProfilesRom.lean:341-347` | 72506 | 68389 | yes | yes |
| js2 | endpoint hypotheses `hlimb … ≤ 40 * 2 ^ 16`, `hread … Below 3989120`, `KeyProfilesRom.lean:557-559`, `:627-629`; same in `KeyProfilesOrder.lean:205-208`, `:274-277`, `:375-378`, `:431-434` | 40, 3989120 | 37, 3792256 | yes | yes |
| orchard | same, `KeyProfilesRom.lean:787-789`, `:857-859`; `KeyProfilesOrder.lean:601-604`, `:669-672`, `:769-772`, `:825-828` | 68, 4506112 | 64, 4243968 | yes | yes |
| js5 | same, `KeyProfilesRom.lean:1018-1020`, `:1090-1092`; `KeyProfilesOrder.lean:997-1000`, `:1067-1070`, `:1169-1172`, `:1226-1229` | 87, 9211136 | 79, 8686208 | yes | yes |
| js2 | `end_word` argument `31591`, `KeyProfilesOrder.lean:178`, `:188`, `:252`, `:323`, `:339` | 31591 | 30047 | yes | yes |
| orchard | `KeyProfilesOrder.lean:574`, `:584`, `:648`, `:718`, `:734` | 35688 | 33632 | yes | yes |
| js5 | `KeyProfilesOrder.lean:969`, `:979`, `:1044`, `:1116`, `:1132` | 72506 | 68389 | yes | yes |
| js2 | `data_words` in `KeyOpeningRomPallas.lean:808` | 32460 | 30916 | yes | yes |
| orchard | `KeyOpeningRomPallas.lean:870` | 36581 | 34525 | yes | yes |
| js5 | `KeyOpeningRomPallas.lean:1374` | 73449 | 69332 | yes | yes |
| js2 / orchard / sapling | `Geometry.recovery16.queries₀`, `.queries₁`, `KeyOpening.lean:65-66` | 38, 28 | 32, 25 / 33, 26 / 36, 27 | yes | yes, now depends on `data_words` |
| js5 | `Geometry.recovery17.queries₀`, `.queries₁`, `KeyOpening.lean:78-79` | 38, 28 | 33, 26 | yes | yes, depends on `data_words` |
| keyswitch | `Geometry.keySwitch.queries₀`, `.queries₁`, `KeyOpening.lean:91-92` | 58, 33 | 52, 31 | yes | yes, depends on `data_words` |
| js2 / orchard / sapling | `Geometry.recovery16.finalWords`, `KeyOpening.lean:62` | 512 | dom 512; sent 258 / 286 / 422 | sent: yes | the domain exists; the sent length is new |
| js5 | `Geometry.recovery17.finalWords`, `KeyOpening.lean:75` | 1024 | dom 1024; sent 558 | sent: yes | same |
| keyswitch | `Geometry.keySwitch.finalWords`, `KeyOpening.lean:88` | 64 | dom 64; sent 45 | sent: yes | same |
| js2 / orchard / sapling | `recovery16_laterCount`, `KeyOpening.lean:97` | 1408 | **D** sent 1037 / 1088 / 1279 (= `view_count − 2`, **M**); dom 1291 / 1314 / 1369 | yes | yes |
| js5 | `recovery17_laterCount`, `KeyOpening.lean:100` | 1924 | **D** sent 1364 (**M**); dom 1830 | yes | yes |
| keyswitch | `keySwitch_laterCount`, `KeyOpening.lean:103` | 1309 | **D** sent 1180 (**M**); dom 1199 | yes | yes |
| keyswitch | `keySwitchBitsList`, `RecoveryPolicyBits.lean:194`; `policyBits_keySwitch … 11 13`, `:200` (slack argument 11) | `[10,13]×5 ++ [9,13]×4`, slack 11 | `[10,13]×5 ++ [8,13]×4`, slack 10 (**R**, `orchard/key_switch/authorization.rs:55`) | yes | yes |
| keyswitch | `keySwitch_beepBlocks`, `KeyOpeningSites.lean:182` | 10354706 | **D** 10223634 | yes | yes |
| js2 / orchard / sapling | `recovery16_openSized` stage 3, `KeyOpeningSites.lean:60`; `recovery16_squeezes`, `KeyOpeningRust.lean:74-84` | 141 | **D** 135 / 136 / 139 (stages 1 and 2 stay 57, 66) | yes | yes |
| js5 | `recovery17_openSized`, `KeyOpeningSites.lean:76`; `KeyOpeningRust.lean:86-96` | 143 | **D** 138 (59, 66 unchanged) | yes | yes |
| keyswitch | `keySwitch_openSized`, `KeyOpeningSites.lean:92`; `KeyOpeningRust.lean:99-108`; "the batch at the switch has 66 squeezes" | 225; 66 | **D** 219; 60 (51, 130 unchanged) | yes | yes |
| js2 / orchard / sapling | opening squeezes `+ 266`, `KeyOpeningSites.lean:191`, `:202`, `:213`; `KeyOpeningRom.lean:556`, `:627`; `KeyOpeningRomPallas.lean:707` | 266 | **D** 260 / 261 / 264 | yes | yes |
| js5 | `+ 270`, `KeyOpeningSites.lean:225`; `KeyOpeningRom.lean:884`, `:955`; `KeyOpeningRomPallas.lean:1269` | 270 | **D** 265 | yes | yes |
| keyswitch | `+ 408`, `KeyOpeningSites.lean:237`; `KeyOpeningRom.lean:1122`, `:1136`; `KeyOpeningRomPallas.lean:1715` | 408 | **D** 402 | yes | yes |
| js2 | `joinSplit2_keyBlocks`, `KeyOpeningSites.lean:191` | `3n + 285803789` | **D** `3n + 285803771` (at `+ 260`) | yes | yes |
| orchard | `orchardRecovery_keyBlocks`, `KeyOpeningSites.lean:202` | 286721308 | **D** 286721293 (at `+ 261`) | yes | yes |
| sapling | `saplingRecovery_keyBlocks`, `KeyOpeningSites.lean:213` | 287048995 | **D** 287048989 (at `+ 264`) | yes | yes |
| js5 | `joinSplit5_keyBlocks`, `KeyOpeningSites.lean:225` | 473302346 | **D** 473302331 | yes | yes |
| keyswitch | `keySwitch_keyBlocks`, `KeyOpeningSites.lean:237` | 34473580 | **D** 34342490 | yes | yes |
| 2^16 keys | `Tt` bound `287245603`, `KeyOpeningRom.lean:60`, `:588`, `:627` | 287245603 | **D** 287245597 (sapling's constant + `3·2^16`, as before) | yes | yes |
| js5 | `473498954`, `KeyOpeningRom.lean:61`, `:916`, `:955` | 473498954 | **D** 473498939 | yes | yes |
| keyswitch | `34670188`, `KeyOpeningRom.lean:62` and its proof | 34670188 | **D** 34539098 | yes | yes |
| js2 / orchard / sapling | `capBound_recovery16₀`, `₁`, `KeyOpeningRust.lean:112`, `:117`: `capBound (2^18) 38 64 ≤ 2^-280`, `(2^17) 28 64 ≤ 2^-380` | q 38, 28 | q 32/33/36, 25/26/27; **D** exponents 389.6/373.7/326.7 and 465.6/449.5/433.6, so 280 and 380 still hold | the q literal: yes | yes |
| js5 | `capBound_recovery17₀`, `₁`, `KeyOpeningRust.lean:122`, `:127` | 38, 28 | 33, 26; **D** 405.7, 488.5 | q: yes | yes |
| keyswitch | `capBound_keySwitch₀`, `₁`, `KeyOpeningSwitchRom.lean:59`, `:64`: `≤ 2^-430`, `2^-725` | 58, 33 | 52, 31; **D** 495.0, 753.7 | q: yes | yes |
| js2 / orchard / sapling | `recovery16_h0Count`, `KeyOpeningRoom.lean:222` | 96 | **D** 90 / 91 / 94 (= coins **M**) | yes | yes |
| js2 / orchard / sapling | `recovery16_h0ExtraCount`, `KeyOpeningRoom.lean:225`; `87` in `KeyOpeningRomComplete.lean` | 87 | **D** 81 / 82 / 85 | yes | yes |
| js5 | `recovery17_h0Count`, `_h0ExtraCount`, `KeyOpeningRoom.lean:305`, `:308`; `89` in `KeyOpeningRomComplete.lean` | 98, 89 | **D** 93 (= coins **M**), 84 | yes | yes |
| keyswitch | `keySwitch_h0Count`, `_h0ExtraCount`, `KeyOpeningRoom.lean:365`, `:368` | 113, 104 | **D** 107 (= coins **M**), 98 | yes | yes |
| js2 / orchard / sapling | `recovery16_goodCount`, `KeyOpeningRoom.lean:215`; `311473` in `KeyOpeningComplete.lean:212-231`, `:292-304` | 311473 | **D** dom 311455 / 311458 / 311467; sent 157023 / 174050 / 256747 | yes | yes |
| js2 / orchard / sapling | `59 * 2 ^ 16` (`h2Count · 2^lanes · finalWords`), `KeyOpeningComplete.lean:226-229` | 59·2^16 | **D** dom unchanged; sent 1948416 / 2159872 / 3186944 | sent: yes | yes |
| js5 | `recovery17_goodCount` `671923`, `KeyOpeningRoom.lean:298`; `60 * 2 ^ 17` | 671923 | **D** dom 671908; sent 366212 (and 4285440) | yes | yes |
| keyswitch | `keySwitch_goodCountH` `39076`, `KeyOpeningSwitch.lean:526`; `50 * 2 ^ 13`, `:63`, `:559-580` | 39076 | **D** dom 39066; sent 27514 (and 288000) | yes | yes |
| js2 / orchard / sapling | `recovery16_coinFreeBadPruned_prob_le` `1064 / 131045`, `KeyOpeningComplete.lean:236-250` | 1064, 131045 | **D** 800/131048, 858/131047, 972/131046 | yes | yes |
| js2 / orchard / sapling | tier-2 numerals `531468`, `756`, `17172923070`, `1290010624`, `68700341556`, `KeyOpeningComplete.lean:252-275` | as listed | **D** js2: 297600, 600, 17173709352, 812646400, 68703486882; orchard: 343200, 650, 17173447256, 899678208, 68702962656; sapling: 442260, 702, 17173185162, 1114767360, 68701389990 | yes | yes |
| js2 / orchard / sapling | `186 / 10 ^ 6`, `KeyOpeningComplete.lean:277`; `187 / 10 ^ 6`, `KeyOpeningRomComplete.lean:503` and in `KeyOpeningInstance.lean`, `KeyOpeningRomOrder.lean:441`, `KeyOpeningRomPallas.lean:1048`, `KeyProfilesOrder.lean:306`, `:464`, `:701`, `:858` | 186, 187 | **D** tier-2 value ×10^6: 99.32 / 113.57 / 152.04 (was 185.08) | value: yes | yes |
| js5 | `recovery17` analogues: `131045 → 262117`, `47 / 10 ^ 6`, `48 / 10 ^ 6`, `KeyOpeningComplete.lean:351-405`, `KeyOpeningRomComplete.lean:871`, and `48` in `KeyProfilesOrder.lean:1099`, `:1259`, `KeyOpeningRomOrder.lean:679`, `KeyOpeningRomPallas.lean:1492` | 1064/262117; 47, 48 | **D** 858/262119; tier-2 28.39·10^-6 (was 46.26) | yes | yes |
| 2^16 keys | `wideBoundReal` sum `106 / 10 ^ 12`, `107`, `KeyOpeningRomComplete.lean:382-391`, `:512` | 106, 107 | **D** ×10^12: 71.05 / 79.25 / 93.24 (was 105.84) | value: yes | yes |
| js5 | `14 / 10 ^ 12`, `15`, `KeyOpeningRomComplete.lean:744-753`, `:880` | 14, 15 | **D** 9.91 (was 13.23) | value: yes | yes |
| keyswitch | `keySwitch_coinFreeBadPruned_degree_prob_le` `7 / 25`, `1980/8160 + 1653/8135 · 1485/8160`, `KeyOpeningSwitchDegree.lean:76-112`; `2801 / 10 ^ 4`, `:159`; `KeyProfilesSwitchDegree.lean:174`, `:293`, `:423`, `:552`, `:600` | d = 15, 0.2796 | **D** d = 15: 1860/8162 + 1326/8141 · 1395/8162 = 0.2557; the least d is now 13: 0.2216 | yes | yes |
| keyswitch | `keySwitch_extraWide_prob_le` `67 / 10 ^ 6`, `68`, `KeyOpeningSwitchDegree.lean:127`, `:183`; `KeyProfilesSwitchDegree.lean:237` | 67, 68 | **D** ×10^6: 24.34 (was 66.94) | value: yes | yes |
| js2 / orchard / sapling | `johnson_recovery`'s use of the Reed–Solomon dimension `positions / 2^rateLog`, `RecoveryPolicyBits.lean:74` | dimension 4096 / 512 | `code_dimension` 2064, 2288, 3376 / 258, 286, 422 | meaning | the Reed–Solomon dimension no longer enters |

### 3.2 Unchanged

| key | Lean name, file:line | value | note |
|---|---|---|---|
| all | `Profile.*`: `eqLog`, `degree`, `gateRounds`, `groups`, `batchRounds`, `columns`, `columnBits`, `logBits`, `foldBits`, `quotientBits`, `columnsLog`, `rowsLog`, `gateLog`, `productLog`, `lanes`, `KeyProfiles.lean:108-227` | as before | **M** |
| sapling | every literal of `saplingRecovery*` in `KeyProfiles.lean`, `KeyProfilesRom.lean`, `KeyProfilesOrder.lean`, `KeyOpeningRomPallas.lean:932` (6488484, 6488576, …, 51036, 51931, 98, 196) | as before | slots and limbs changed (184933, 441482), but the Lean does not use them |
| keyswitch | every literal of `keySwitchKey*` in `KeyProfiles.lean`, `KeyProfilesRom.lean`, `KeyProfilesSwitchDegree.lean`, `KeyOpeningRomPallas.lean:1824` (357139, 357248, …, 2941, 3692, 16, 32) | as before | **M** |
| all | Pallas words `143`, `153`, `143`, `43`, `31` (`KeyProfiles.lean:237`, …; `rustLayoutWords`, `KeyProfilesOrder.lean:141`, `:537`, `:932`, `:1316`, `:1323`) | as before | messages 93/103/93/37/25 and products 12/12/12/1/1 unchanged |
| js2 / js5 | `joinSplit2_rustOrder_slot` 78→93, 81→78, `KeyProfilesOrder.lean:113-116`, `:510-513`; `joinSplit5` 88→103, 91→88, `:904-907` | as before | messages and products unchanged |
| all | mask words 739, 813, 763, 765, 621 (`KeyProfiles.lean:444-492`) | as before | **M** |
| all | `…CompactBits`, `KeyProfilesRom.lean:152`, `:221`, `:288`, `:357`, `:424`; lengths 357/369/394/370/300 | as before | **M** |
| all | `_nRounds` 716, 732, 764, 720, 614, `KeyProfilesRom.lean:168`, `:237`, `:304`, `:373`, `:440`; `R₀.nh + 716 ≤ 2^16` and the like | as before | **M**: sample counts unchanged, and `folds` carries no coin |
| all | `_Sites_sized` circuit searches 40, 41, 44, 43, 34; `hcb`/`hnc` 357/40, 369/41, 370/43, 394/44, 300/34 (`KeyOpeningRom*.lean`, `KeyOpeningInstance.lean`) | as before | **M** |
| all | `hcbits : b ≤ 9` | 9 | **M** |
| 2^16, 2^17 | `recovery16BitsList`, `recovery17BitsList`, `RecoveryPolicyBits.lean:152`, `:173`; `beepBlocks` 257163282, 441712658, `KeyOpeningSites.lean:170`, `:176` | as before | **M**: the bits agree although the dimension changed |
| all | `deep₀`, `deep₁`, `pins`, `switchPins`, `lanes₀`, `lanes₁` (`KeyOpening.lean:59-94`) | as before | **M** |
| all | `scalarCount` 75, 75, 69; `h2Count … 0` 59, 60, 50 (`KeyOpeningRoom.lean:180`, `:212`, `:263`, `:295`, `:346`, `:362`) | as before | **D** from the unchanged DEEP counts |
| all | `recovery16_fit` 63488, `keySwitch_fit` 6144 (`KeyOpening.lean:215`, `:226`); `words_le` bounds 63488, 6144 | as before | **R** the Rust bound is `data_words ≤ words − PAD_WORDS` for both layouts (`beep/compact_mask.rs:46-56`; at `8fd5d966` the `first_block ≥ PAD_WORDS` test) |
| js5 | `recovery17_fit` 128512 (`KeyOpening.lean:221`) | 128512 | the Lean's own region 2560. The Rust bound is 129024 at both revisions |
| all | `Room`/`RoomL`/`CheckRoom` conditions (`KeyOpeningRoom.lean`) | hold | **D**: every condition is a `≤` in the queries, and the queries went down. `low_le` and the block placement read `finalWords` (section 4) |

The `2 ^ 15` literals of `Geometry.recovery`, `recovery15`, `RecoveryFinal*` and `KeyOpeningInstance` are
not literals of a production key: 29853, 3703040, 715, 30720, `(114680,4780),(61376,430)`. The Rust
test of that policy at `9e958c4c` (`beep/mod.rs` tests) now gives:
* the list `(4581, 430)`, where the Lean's `johnson_recovery` gives 4780;
* the counts of disclosed values 1177 and 1132 (were 1182 and 1136).

## 4. Structural changes since `8fd5d966`

These are the upstream changes since `8fd5d966` that touch what the Lean models. Lines are at
`9e958c4c`. Each is classed as **meaning**, if a Lean statement must change its definitions to stay
a statement about the Rust, or **literal**, if only numbers change.

1. **Data after the pads, a zero suffix.** `30cc90b9`; `beep/compact_mask.rs:46-48` (`message_end`)
   and `:87-138` (`mask`).
   * Layout at `9e958c4c`:
     * pads at `[0, 2048)`;
     * masked words at `[2048, message_end)`, where
       `message_end = PAD_WORDS + data_words.next_multiple_of(final_lanes)`;
     * the data on the last `data_words` of the masked words;
     * zeros from `message_end` to `words`.
   * Layout at `8fd5d966`: the data were on the last `data_words` of all the words. Masking started
     at the block boundary below them, and the words between the pads and that boundary were zero.

   The masking rule is unchanged:
   * the same domain `"Halo2 BEEP compact mixer v1"`;
   * one distinct pad of another lane per masked word;
   * the same number of masked blocks per lane.

   **Meaning**: `KeyOpening.dataOf` (`KeyOpening.lean:130`) places the `n` committed words on the
   last `n` physical words, the old layout. The new layout puts them at
   `[region + ⌈n/128⌉·128 − n, region + ⌈n/128⌉·128)`, with words that are zero in every honest
   proof after them. `tail` and `DataLayout` need a layout at a start below the zeros, and the
   hiding statements need the zero suffix as public.
2. **The final message is truncated.** `30cc90b9`, `75fe3f35`; `beep/mod.rs:206-209`
   (`final_message_words`) and `:980-998` (the prover checks that `message[used_words..]` is zero
   and sends only `used_words` words; the verifier reads only those).

   **Meaning**: the Lean's `Final B G = Fin G.finalWords → B` is both the domain of the final
   message and the disclosed values (`laterCount` counts `G.finalWords`). The Rust now discloses
   `final_message_words < 2^final_log` words and fixes the rest to zero. `view_count − 2` matches
   *sent* at all five keys (section 3). The following read `finalWords` and must choose between
   the domain and the sent length:
   * `Words`;
   * `laterCount`;
   * `goodCount`/`goodCountH` (the table dimension `2^(lanes₁+1)·finalWords`);
   * `h2Count · 2^lanes · finalWords`;
   * `Family` (`laneEnd` 80 / 80 / 64);
   * `lowFinal_of_low`.

   For the key switch, `laneEnd = 64 = finalWords`, but only 45 words are sent.
3. **The code dimension is the occupied prefix.** `30cc90b9`, `57aa8b76`; `beep/mod.rs:211-216`
   (`code_dimension = message_end >> (packed_log − message_log + lanes_log)`), `:327-365`
   (`security`), `:430-443` (`johnson(positions, dimension, slack)`) and `:447-464`
   (`distinct_queries`).

   The following now depend on `data_words` through the dimension:
   * the list size;
   * `bad_positions`;
   * `fold_work`, `batch_work`;
   * the queries;
   * `fold_sample_bits`.

   **Meaning** in `RecoveryPolicyBits.lean`: `johnson` (`:74`) and `policyBits` take
   `positions / 2^rateLog`. A faithful `policyBits` needs `data_words` (or the dimension) as an
   argument. At the four recovery keys the resulting bit lists happen to be unchanged
   (**M**).

   **Literal** in `KeyOpening.lean`: `Geometry` keeps its shape, but the queries are now per key.
   So one `Geometry.recovery16` no longer describes js2, orchard and sapling: each needs its own
   geometry, or a geometry built from `data_words`.
4. **One compact layout, and a new frame flag.** `57aa8b76`; `beep/mod.rs:26-27`
   (`COMPACT_MASK_FLAGS = 0b1110_0000`, was `0b1100_0000`) and `:236-253` (`frame`).
   * Frame byte 0 is `0xf0 | …` (was `0xd0`).
   * The `zero_tail` option of the branch was removed, so there is one layout.

   **Literal**: the Lean takes `frame` as a parameter (`hframe`) and has no frame bytes.
5. **The key digest binds `data_words`.** `75fe3f35`; `beep/mod.rs:255-265` (`update_key_digest`,
   the new `data_words as u64` after the frame), called at `proof/mod.rs:167`.
   * `bind_policy` (`:267-272`) absorbs root, frame, `data_words` and seed. This order is
     unchanged: `8fd5d966` absorbed `data_words` there already. Upstream `main` at `9193b6fe`
     keeps it (`mod.rs:279-284` there).
   * The local branch at `316c2238` puts the static part first: both BEEP transcripts absorb,
     once at key generation, the frame, the layout version (`u64`, provisional value 1),
     `PAD_WORDS` and `data_words` (`PolicyTranscripts::new`, `mod.rs:126-139` there), and each
     proof absorbs the root and then the seed into a copy (`:142-147`). See
     `s-trailing-zero.md`, §1.
   * The domain `"zcash/halo2-hinoki/key/v2"` (`proof/mod.rs:162`) is unchanged.

   **Literal**: the Lean models neither the key digest bytes nor the policy's bytes in the BEEP
   transcripts. The order of the binding transcript is unchanged from `8fd5d966` to `9193b6fe`.
   The Lean's five-chain layout (`rustWorkChains`, `WorkChainsShape.lean`) takes a key-fixed
   `head` before the root: `[]` for the order of `9193b6fe`, the static items for that of
   `316c2238`.
6. **The ladder of the key switch.** `57aa8b76`; `orchard/key_switch/authorization.rs:54-60`:
   `4-7~12-11` → `4-7~12-10`, so the second Johnson slack is 2^-10.

   **Literal**: `policyBits_keySwitch`'s slack argument 11 becomes 10, and
   `keySwitchBitsList` changes.
7. **Relations shrink at three keys.** `88a9a969` (inlining of private advice by default) and
   `14964f64` (inlining chosen at key generation).
   * Fewer equations and bits at js2, js5 and orchard, so fewer active columns, `folds`, and a
     lower `end_word`/`data_words`.
   * Sapling and the key switch keep their opening.
   * Sapling's slots changed (+160) without changing its opening. The cause was not traced; the
     Recovery-circuit commits `37e88aa9` and `7ff3913e` (the personalization of the recovery tree)
     are candidates.

   **Literal**.
8. **Relation-digest format and chunked sections.** `8a3fc350`, `6c13e948`, `5fb738a8`,
   `944a6261`, `5445f9c6`:
   * format tags `bitz-binary-circuit-v7/v8`, `layered-products-v4`,
     `separated binary witness v3`, `hinoki-block-shapes-v1`;
   * `transcript/mod.rs` `ChunkedSection` with personalization `HinokiKC`.

   These change the digest bytes only. **Literal** (no Lean literal).
9. **Proof-of-work search.** `dda6dff1`, `a6f5a8c9`; `proof/reductions/sumcheck.rs:95` (`grind`),
   `transcript/mod.rs:26` (`SUMCHECK_WORK_DOMAIN = "zcash/halo2-blake2s-bitz/work/v1"`, the label
   `8fd5d966` used inline) and `:104` (`first_nonce`, AVX2 for 12 to 32 bits).
   * The first nonce found is the same: the searches and their widths are unchanged (**M**).
   * The positions loop (`beep/mod.rs:757-763`) is unchanged and uncapped.
   * Only the first fold challenge is rejected at zero (`:948`), as at `8fd5d966`.

   **Neither** meaning nor literal changes.
10. **Unchanged.** Comparing the logs, the diffs of `masked_pallas.rs` (no diff),
    `pallas_gate_sumcheck` and `pcs/bitz/mod.rs` (vectorised arithmetic only), and the `DOMAIN`
    lines of the probe:
    * the transcript domains, the same set and the same number of each in the logs (circuit proof,
      Akita reduction, ring switch, BEEP witness binding, BEEP opening);
    * the header items;
    * the Pallas pad order and pad words;
    * the step sites.

    `89f804cc` halves the Pallas relation held in a key without changing proofs or digests.

`51fd6c3e` (rejecting every fold and batching coin at zero) is not on `main`.

## 5. Source-read constants at `9e958c4c`

These recompute the **R** values of `key-profiles.md`. Lines are in `crates/hinoki/src/` unless
marked.

| constant | value | file:line | at `8fd5d966` |
|---|---|---|---|
| `LIMB_BITS`, `LIMBS`, `COLUMNS` | 20, 13, 25 | `pcs/bitz/mod.rs:35-37` | same lines |
| `QUOTIENT_BITS` | 24 | `pcs/bitz/mod.rs:44` | same |
| `Layout::new`, `active_columns`, `first_bit` | | `pcs/bitz/mod.rs:62-98`, `:73-79`, `:77` | same |
| `folds = active · COORDINATES`, `fold_bits` | | `pcs/bitz/mod.rs:100-102`, `:121` | same |
| `pallas_start`, `quotient_start`, `end_word` | | `pcs/bitz/mod.rs:139-149` | same |
| Pallas word `i` at `pallas_start + 256 i` | | `pcs/bitz/mod.rs:365` (`pallas_bridge` `:340`, loop `:361-371`) | `:200-207`, `:346-356` |
| `LANES` | 128 | `pcs/ring_switch/trace_packing.rs:14` | same |
| `TRIPLE_WORDS`, `SACRIFICE_WORDS` | 3, 6 | `proof/reductions/masked_pallas.rs:20-21` | same |
| `batch_products` (`products ≥ 4`), `proof_len`, `words` | | `masked_pallas.rs:44-48`, `:62-68`, `:76-83` | same (file unchanged) |
| equations arity | | `proof/mod.rs:227` | `:222` |
| Pallas gate degree | | `proof/reductions/pallas_gate_sumcheck/mod.rs:135-139` | `:121` |
| `column_bits` | | `proof/reductions/fp64_bit_sumcheck.rs:116` | `:115-116` |
| binary gate and product arity | | `proof/reductions/binary_sumcheck.rs:41`, `:76` | `:40-41` |
| `committed_words` | | `pcs/mod.rs:194` | same |
| `compact_opening_work` | | `circuit/relation/mod.rs:989-991` | `:710-712` |
| `COMPACT_WORK_BITS`, `"compact opening work v1"`, `u16` nonce | 11 | `pcs/mod.rs:475`, `:338`, `:557` | `:337-339`, `:553-560` |
| circuit `WORK_BITS`, `arity`, `grind` | 10 | `proof/reductions/sumcheck.rs:18`, `:20-22`, `:95` | `:16-18`, `:59-64` |
| `PAD_WORDS` | 2048 | `pcs/beep/compact_mask.rs:18` | same |
| `FIELD_BITS`, `TARGET`, `JOHNSON_SLACK_LOG`, `MIN/MAX_SLACK_LOG`, `FIRST_FOLD_LOG`, `COMPACT_MASK_FLAGS`, `BINDING_SAMPLES` | 128, 128, 8, 8/14, 4, `0b1110_0000`, 2 | `pcs/beep/mod.rs:19-28` | flags `0b1100_0000` |
| hidden-pads and `view_count ≤ PAD_WORDS` checks | | `pcs/beep/mod.rs:128-135` | present already |
| `view_count`, `final_message_words`, `code_dimension` | | `pcs/beep/mod.rs:143-163`, `:206-209`, `:211-216` | the last two are new |
| positions loop, first-fold zero test | | `pcs/beep/mod.rs:757-763`, `:948` | `:715-721`, `:867` |
| JoinSplit profile `6-8~14-10`, query grinding 18, `row_log` 16 | | `orchard/ironwood_join_split/proof/mod.rs:45-51` | `:40-46` |
| key switch `ROW_LOG` 14, profile `4-7~12-10`, grinding 13 | | `orchard/key_switch/authorization.rs:49`, `:54-60` | `4-7~12-11` |
| "Nothing pins its digest" | | `orchard/sapling_recovery/proof.rs:31`, `orchard/orchard_recovery/proof.rs:31` | `:29` |

## 6. Not measured

* The Lean was not built or run. Every **D** value comes from a Python transcription of:
  * `laterCount`;
  * the stage sums;
  * `keySearchBlocks`, `keyBlocks`;
  * `h0Count`, `h0ExtraCount`, `scalarCount`, `h2Count`;
  * `goodCount`, `goodCountH`;
  * `capBound`;
  * the tier-2 and `wideBoundReal` bounds;
  * the degree bound of the key switch.

  The old values of all of these reproduce the Lean literals exactly.
* `policyBits` was not re-run with the new dimension. The measured bits are given instead.
* The order of the step sites (`StepSites.ofProfile`) and the order of the Pallas pads were not
  re-derived. The inputs they read are unchanged (messages, products, groups, the compact and
  circuit search counts), except `folds`.
* The 8-byte prime-rejection samples are random and were not compared.
* Coins: the probe counts them. The Rust at `9e958c4c` tests only the first fold challenge for
  zero, so `h0Count` counts coins that the Rust does not test, as at `8fd5d966`.

## 7. Reproduce

`<scratch>` is a scratch directory and `<common>` a checkout of `common` that contains `9e958c4c`.

```sh
mkdir -p <scratch>/probe-tz/src-pristine <scratch>/probe-tz/logs
git -C <common> archive 9e958c4c | tar -x -C <scratch>/probe-tz/src-pristine
cp -a <scratch>/probe-tz/src-pristine <scratch>/probe-tz/src
python3 <scratch>/probe-tz/tools/probe-tz.py <scratch>/probe-tz/src   # or: patch -p1 < probe-tz.patch

cd <scratch>/probe-tz/src
CARGO_TARGET_DIR=<scratch>/probe-tz/target systemd-run --user --scope -q -p MemoryMax=24G \
  cargo test --offline --release -p zakura-orchard --features recovery-circuit,test-rigidity --lib --no-run

B=<scratch>/probe-tz/target/release/deps/orchard-<hash>     # printed by the build
cd <scratch>/probe-tz/src/crates/orchard
run() { systemd-run --user --scope -q -p MemoryMax=24G "$B" --exact "$2" --test-threads 1 --nocapture \
          > <scratch>/probe-tz/logs/$1.txt 2>&1; }
run js2       recovery::ironwood_join_split::tests::zero_value_input_can_omit_membership
run js5       recovery::ironwood_join_split::tests::five_note_joinsplit_checks_every_input
run orchard   recovery::orchard_recovery::tests::spends_orchard_notes_of_both_scopes
run sapling   recovery::sapling_recovery::tests::recovers_sapling_notes_under_a_zip_32_child
run keyswitch recovery::key_switch::authorization::tests::proves_each_vector

python3 -I <scratch>/probe-tz/tools/count.py  <scratch>/probe-tz/logs > <scratch>/probe-tz/logs/count.txt
python3 -I <scratch>/probe-tz/tools/derive.py > <scratch>/probe-tz/logs/derive.txt
```

The key switch test makes three proofs; the others make one. Each test finishes in under 11
seconds once the binary is built.

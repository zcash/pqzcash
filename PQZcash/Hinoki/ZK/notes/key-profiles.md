# The profiles of the five production keys

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

Written 2026-12-26 (stream S87), final state after parts 2a, 2b and 2c; section 7 rewritten
the same day in stream S91 (the order of the pad words). Rust: `zakura-core/common` at
`8fd5d966`, paths under `crates/hinoki/src` unless a crate is named. Lean: `KeyProfiles.lean`
(the profiles and their integers), `KeyProfilesRom.lean` (the statements with the profile
fixed), and for the order of the pad words `PallasOrder.lean`, `KeyOpeningRomOrder.lean`,
`KeyProfilesOrder.lean`. Log: `profiles.draft` (a working draft, not in this PR).

**At `9e958c4c`.** The five profiles were measured again at zakura-core `9e958c4c`, with the
method of section 4: [`key-profiles-tz.md`](key-profiles-tz.md) has the probe output and, in
its section 3.1, every literal that moved, old and new. `KeyProfiles.lean` has the values of
`9e958c4c`. At IronwoodJoinSplit with two and five inputs and at OrchardRecovery `folds`, the
data columns, the witness bits, the pad starts, the witness words and the committed words
moved; SaplingRecovery and the key switch did not. The statements of `KeyProfilesRom.lean`
and `KeyProfilesOrder.lean` at the four Recovery keys are at the opening of each key with the
placement S′ on the occupied prefix of the zero-suffix layout (`KeyOpening.lean`,
[`s-trailing-zero.md`](s-trailing-zero.md)); the key switch keeps its full-message opening
(`KeyOpeningFull.lean`). Sections 1, 2 and 7 give the names and numbers of the tree;
sections 3 to 6 are the measurement and the reading at `8fd5d966`.

## 1. Result

**Each of the five production keys has its profile in Lean, the integer facts `KeyNumbers`
proved with no hypothesis, and a zero-knowledge statement with the profile fixed. Four of the
five have a completeness statement; the key switch has none.**

**Correction, 2026-12-26 (S94, S97).** The key switch now has one, in
`KeyProfilesSwitchDegree.lean`: `keySwitchKey_profile_exhaustion_prob_le`, with no hypothesis on
the positions and a weak constant (`2801 / 10 ^ 4` per attempt, from the degree count of
`generic-geometry.md` §9.5), the view of the simulator and the instance. The row of the table
and the paragraphs below marked "corrected" are changed in place; the facts on the compiled
circuit are assumed there as at the other keys.

| key | opening | products | (3) zero knowledge, real vs simulated game | (2) no proof after `c` attempts |
|---|---|---|---|---|
| IronwoodJoinSplit N=2 | `KeyOpening.joinSplit2`, 258 blocks | 12, product sumcheck | `joinSplit2_profile_rom_finite_security`: `1 / 2 ^ 149` | `joinSplit2_profile_exhaustion_prob_le`: `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| OrchardRecovery | `KeyOpening.orchardRecovery`, 286 blocks | 12, product sumcheck | `orchardRecovery_profile_rom_finite_security`: `1 / 2 ^ 149` | `orchardRecovery_profile_exhaustion_prob_le`: `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| IronwoodJoinSplit N=5 | `KeyOpening.joinSplit5`, 559 blocks | 12, product sumcheck | `joinSplit5_profile_rom_finite_security`: `1 / 2 ^ 149` | `joinSplit5_profile_exhaustion_prob_le`: `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| SaplingRecovery | `KeyOpening.saplingRecovery`, 422 blocks | **1, its own sacrifice** | `saplingRecovery_profile_rom_finite_security`: `1 / 2 ^ 149` | `saplingRecovery_profile_exhaustion_prob_le`: `(154 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| key switch authorization | `KeyOpening.keySwitch`, `2^13` words | **1, its own sacrifice** | `keySwitchKey_profile_rom_finite_security`: `1 / 2 ^ 152` | `keySwitchKey_profile_exhaustion_prob_le` (`KeyProfilesSwitchDegree.lean`): `(2801 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, weak constant; `1 / 2 ^ 128` for `70 ≤ c` (corrected 2026-12-26; was "none") |

For `c ≤ 2 ^ 10` attempts and `2 ^ 64` queries to each oracle in each phase. Kind (1), hiding
given the check, is `KeyOpeningHiding.lean` and is not restated per key.

What these statements are and are not:

* **The profile is fixed, the circuit is not.** Every endpoint assumes the facts on the
  compiled circuit (`hshape`, `hread`, `hcirc`, `hrel` and the limbs), and they are proved for
  no circuit of Hinoki. The scope, by the owner's decision, is the proof system.
* **The numbers of a profile are literals measured on one build** (section 3). No theorem
  says that a production relation has them. Nothing pins the digests of the keys of
  OrchardRecovery and SaplingRecovery, so theirs can still move.
* **The two keys with one product** take the branch of the Rust below four products: one
  sacrifice for the product, no product sumcheck. The model of the Pallas side has that branch
  since part 2a (section 5). **No new condition was needed for hiding, and nothing was found
  that the designers should hear about.**
* **At the same two keys the cap `2^16` on a search of the compact proof is of the model
  alone** (section 6). Completeness counts the cap as a failed attempt; the zero-knowledge
  bound is between the two modelled games, both capped; the distance to a prover without the
  cap, at most `2^10 · 370 / 2^184`, is in no theorem.
* **The order of the Pallas pad words** in the statements of the table is the order of the
  draws, for the addresses of the words and for the order of their terms in the Pallas
  congruence (the order of their leaves in its trees). At the three keys with a product
  sumcheck the Rust's order is another one in both respects, and the same statements are
  proved for every order and at the Rust's order, with the same hypotheses and numbers
  (`joinSplit2_rust_rom_finite_security` and the others, section 7); at an order the model
  lists the terms by address, as the Rust does. At the two keys with one product the Lean list
  of the Rust's indices is the order of the draws, by a theorem about that list. That the list
  is the Rust's index arithmetic, and that the Rust lists the terms by word index, are
  readings.

## 2. Per key: what is proved, and what each endpoint assumes

### Proved for each of the five keys, with no hypothesis

`KeyProfiles.lean` (integers only):

* `Profile.joinSplit2`, `.joinSplit5`, `.orchardRecovery`, `.saplingRecovery`, `.keySwitchKey`:
  the profile, `slackBits` an argument. `joinSplit2Addresses` and four more: the pad addresses.
* `_starts`: the starts of the pad regions computed from the witness bits are the measured
  ones. `_fits`: `PadAddresses.Fits`. `_dataWords`: `dataWords p end_word` is the measured
  number of committed words.
* `_padTotal`: 143, 153, 143, **43, 31**, each the measured `Layout::words`.
* `_batched` (the three keys with twelve products); `_products`, `_unbatched`, `_shaped` (the
  two keys with one).
* `_keyNumbers`: `KeyNumbers` for all five. Its field `shaped : p.Shaped` holds in both
  branches.

`KeyProfilesRom.lean` (the step sites of the profile):

| key | sites | samples (`_nRounds`) | compact searches (`CompactBits`) | circuit searches | stops (`_stopCounts`) |
|---|---|---|---|---|---|
| N=2 | `joinSplit2Sites` | 716 | 357: `replicate 352 2 ++ [4, 5, 6, 8, 9]` | 40 | 1 Pallas, 18 `F128` |
| Orchard | `orchardRecoverySites` | 732 | 369: `replicate 364 2 ++ [4, 5, 6, 8, 9]` | 41 | 1, 18 |
| N=5 | `joinSplit5Sites` | 764 | 394: `replicate 389 2 ++ [4, 5, 7, 8, 9]` | 44 | 1, 18 |
| Sapling | `saplingRecoverySites` | 720 | 370: `replicate 365 2 ++ [4, 5, 6, 8, 9]` | 43 | 1, 18 |
| key switch | `keySwitchKeySites` | 614 | 300: `replicate 295 2 ++ [4, 5, 6, 8, 9]` | 34 | 1, 16 |

The sites are `StepSites.ofProfile` of the profile: the table `labelSites` of the model applied
to the measured profile, not a witness of sizes. `_Sites_sized` proves `StepSites.Sized` with
the numbers above (`hT`, `hcb`, `hnc`), `_CompactBits_le` the 9 bits (`hcbits`), `_stopCounts`
the stops (`hsp`, `hsf`), `_dataBlocks` that the committed words fill the 242, 270, 542, 406
data blocks of the opening of the key (`_words_le` at the key switch: they fit its opening),
and `_end_le` that the pads end inside the witness words. The counts and the bits are those of one measured
honest proof of the key, transcript by transcript. **The order of the sites in a production
proof was not compared, and `labelSites` is a reading at `aebabca8` that was not read again at
`8fd5d966`.**

### The endpoints

The games are `joinSplit2ProfileRealGame` and `joinSplit2ProfileSimGame` and their siblings:
`joinSplit2PallasRealGame`, `orchardRecoveryPallasRealGame`, `joinSplit5PallasRealGame`,
`saplingRecoveryPallasRealGame` (each at the opening of its key) and `keySwitchPallasRealGame`
(key switch) at the profile, the pad addresses, the witness words (30047, 33632, 68389, 51036,
2941) of `2 ^ 7` bits, the data columns (37, 64, 79, 98, 16), 13
digits of 20 bits, the Pallas base field with `pallasCanon`, and the step sites above. Each
endpoint is the `_pallas_` endpoint of the same kind (`KeyOpeningRomPallas.lean`) applied to
these.

What every endpoint still assumes (the same list at the five keys; the numerals in `hlen`,
`hlimb`, `hshape`, `hread`, `hcirc`, `hrel`, `hn` are those of the key):

| hypothesis | what it is | kind |
|---|---|---|
| `hshape`, `hread`, `hcirc`, `hrel` | the binary circuit is well formed, reads no pad, holds on the witness bits; the Pallas gate sums to minus its constant minus its linear part | circuit fact, **proved for no circuit of Hinoki** |
| `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb` | the limbs of the relation | circuit fact, same |
| `D` | the basis of the trace packing is trace-dual | **the basis is a parameter.** *Since 2027-01-01* `RustBasis.lean` defines the basis of the Rust and `RustBasis.dualBasis` proves `D` for it; the profile theorems are not restated at it. The instances use a basis from `exists_dualBasis` |
| `hall₀`, `hn` | the header reading: every header is read from some blocks; `R₀.nh +` samples `≤ 2 ^ 16` | header |
| `hser`, `hserO`, `hstmt`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe` | lengths of the encodings below `2 ^ 64` | encodings |
| `hw` | the witness satisfies the relation | witness |
| `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃` | at most `2 ^ 10` attempts, `2 ^ 64` queries (`hpost`, `hQ₃` for kind (3) only) | budgets |

Gone, against the `_pallas_` endpoints: the profile `p`, `Ad`, `words`, `packingLog`, `active`,
`limbBits`, `digits`, the field and `C`; `hdata`/`hblocks`/`hwords`, `N`, `hpk`, `hpacking`, `hend`, `hm`;
`T`, `hT`, `hcb`, `hnc`, `hcbits`; `hsp`, `hsf`; `q`, `hK`, `hlo`, `hhi`.

Per key, beyond that list:

* **N=2.** Nothing more. Its key is checked against a pinned digest.
* **OrchardRecovery.** No digest is pinned for its key.
* **N=5.** The region of 17 blocks (2,176 words) of the opening of this key is NOT decided by
  the designers; the statements are for the region that `KeyOpening.lean` takes. Its key is checked
  against a pinned digest.
* **SaplingRecovery.** One product with its own sacrifice. No digest is pinned for its key.
  The cap of the compact searches is of the model alone: the completeness bound counts it as a
  failed attempt (`370 / 2 ^ 184` for one attempt, inside the `154 / 10 ^ 6`), the
  zero-knowledge bound is between two capped games.
* **Key switch.** One product with its own sacrifice. Its key is checked against a pinned
  digest. The cap of the compact searches is of the model alone (300 searches).
  **Completeness (corrected 2026-12-26; this paragraph said "no completeness statement")**:
  `keySwitch_rom_exhaustion_prob_le_of` (`KeyOpeningSwitchRom.lean`) is CONDITIONAL on a bound
  `hatt` on the failure of one attempt; S94 proved that bound with `pS = 7/25` on the positions
  (`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`; `notes/keyswitch-completeness.md` §9), and
  `keySwitchKey_profile_exhaustion_prob_le` (`KeyProfilesSwitchDegree.lean`) restates it with
  the profile fixed: `(2801 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, no hypothesis on the positions, a
  weak constant (the measured rate of the positions is about `1.9 / 10 ^ 6`).

### The simulator returns a view

`joinSplit2_profile_sim_view_exists`, `orchardRecovery_`, `joinSplit5_`, `saplingRecovery_`:
for every statement there is randomness for which one attempt of the simulator
(`joinSplit2SimView` and its three siblings, the function that the simulated game runs at most
`c` times) returns a view. No hypothesis: the limbs, the gate and the circuit are parameters
and nothing is assumed of them. At the key switch it is
`keySwitchKey_profile_sim_view_exists` (`KeyProfilesSwitchDegree.lean`, for `keySwitchSimView`;
corrected 2026-12-26, S97: this sentence said "none at the key switch, where no bound on one
attempt is proved").

### The instances

`exists_joinSplit2_profile_instance`, `exists_orchardRecovery_profile_instance`,
`exists_joinSplit5_profile_instance`, `exists_saplingRecovery_profile_instance`: for a
trace-dual basis that exists, an empty circuit, the zero gate, no limb and `Unit`, both
endpoints of the key apply. `exists_keySwitchKey_profile_instance`: the same for the
zero-knowledge endpoint alone. Consistency checks of the hypotheses at the production profile;
the circuit is not the key's.

## 3. The numbers

MEASURED = printed by the probe at key generation (section 4). READ = a constant of the source.
The values are those of `8fd5d966`. At `9e958c4c` the rows `folds`, data columns, witness bits,
the five starts, `end_word` and committed words moved at N=2, N=5 and Orchard; the Lean has the
values of `9e958c4c`, listed in [`key-profiles-tz.md`](key-profiles-tz.md) section 3.1. Every
other row is the Lean value at both revisions.

| field | N=2 | N=5 | Orchard | Sapling | key switch | kind | Rust |
|---|---|---|---|---|---|---|---|
| `eqLog` (equations) | 15 (22800) | 16 (51200) | 16 (45350) | 16 (51059) | 11 (1220) | MEASURED | `arity(relation.equations.len())`, `proof/mod.rs:222` |
| `degree` | 5 | 5 | 5 | **2** | **2** | MEASURED | `proof/reductions/pallas_gate_sumcheck/mod.rs:121` |
| `gateRounds` | 15 | 17 | 15 | 17 | 11 | MEASURED | same file `:122` |
| `groups` (`degrees()`) | [2,3,4,5,3] | [2,3,4,5,3] | [2,3,4,5,3] | **[2]** | **[2]** | MEASURED | same file `:294-299` |
| lookup selections | 1 | 1 | 1 | **0** | **0** | MEASURED | `relation.selections` |
| terminals / products | 17 / 12 | 17 / 12 | 17 / 12 | **2 / 1** | **2 / 1** | MEASURED | `terminal_products` |
| `batch_products()` | true | true | true | **false** | **false** | MEASURED | `proof/reductions/masked_pallas.rs:44-48` |
| `batchRounds` | 4 | 4 | 4 | 0 (unused) | 0 (unused) | MEASURED | `arity(products)`, `masked_pallas.rs:79` |
| `columns` | 25 | 25 | 25 | 25 | 25 | READ | `COLUMNS`, `pcs/bitz/mod.rs:37` |
| `columnBits` | 58 | 59 | 59 | 59 | 55 | MEASURED | `proof/reductions/fp64_bit_sumcheck.rs:115-116` |
| `rowsLog` | 16 | 16 | 16 | 16 | 14 | READ and MEASURED | `row_log` of the `OpeningProfile` (orchard crate: `ironwood_join_split/proof/mod.rs:40-46`, `key_switch/authorization.rs:49-60`) |
| `columnsLog` | 6 | 8 | 7 | 7 | 6 | MEASURED | shape after `Layout::new`, `pcs/bitz/mod.rs:62-98` |
| `logBits` | 22 | 24 | 23 | 23 | 20 | MEASURED | `rowsLog + columnsLog` |
| data columns (`active`) | 40 | 87 | 68 | 98 | 16 | MEASURED | `pcs/bitz/mod.rs:74` |
| `folds` | 80 | 174 | 136 | 196 | 32 | MEASURED | `pcs/bitz/mod.rs:100-102` |
| `foldBits` | 80 | 80 | 80 | 80 | 78 | MEASURED | `pcs/bitz/mod.rs:121-123` |
| `quotientBits` | 24 | 24 | 24 | 24 | 24 | READ | `QUOTIENT_BITS`, `pcs/bitz/mod.rs:44` |
| `gateLog` (gates) | 21 (1460058) | 22 (3564351) | 21 (1061524) | 20 (897031) | 18 (132733) | MEASURED | `proof/reductions/binary_sumcheck.rs:40-41` |
| `productLog` (products) | 21 (1321856) | 22 (3389621) | 15 (27702) | 16 (39806) | 17 (92947) | MEASURED | same file `:102` |
| `lanes` | 128 | 128 | 128 | 128 | 128 | READ | `LANES`, `pcs/ring_switch/trace_packing.rs:14` |
| `slackBits` | argument | argument | argument | argument | argument | NOT MEASURED | free in every statement |
| limb bits, digits | 20, 13 | 20, 13 | 20, 13 | 20, 13 | 20, 13 | READ | `LIMB_BITS`, `LIMBS`, `pcs/bitz/mod.rs:35-36` |
| witness bits `W` | 3989094 | 9211109 | 4506000 | 6488484 | 357139 | MEASURED | `relation.bits` |
| Pallas pad words | 143 | 153 | 143 | 43 | 31 | MEASURED | `Layout::words`, `masked_pallas.rs:76-83` |
| `first_bit` | 3989120 | 9211136 | 4506112 | 6488576 | 357248 | MEASURED, and proved from `W` | `pcs/bitz/mod.rs:77` |
| `column_start` | 3999360 | 9233408 | 4523520 | 6513664 | 361344 | same | |
| `round_start` | 4001024 | 9235072 | 4525184 | 6515328 | 363008 | same | |
| `pallas_start` | 4006656 | 9241216 | 4531072 | 6521216 | 368128 | same | |
| `quotient_start` | 4043264 | 9280384 | 4567680 | 6532224 | 376064 | same | |
| `end_word` (witness words) | 31591 | 72506 | 35688 | 51036 | 2941 | same | `pcs/bitz/mod.rs:147` |
| committed (data) words | 32460 | 73449 | 36581 | 51931 | 3692 | MEASURED, and proved (`_dataWords`) | `committed_words`, `pcs/mod.rs:194` |
| `packed_log`, frame | 16, `d0 12 04 76 03 38` | 17, `d1 12 04 76 03 38` | 16, `d0…` | 16, `d0…` | 13, `cd 0d 04 54 03 47` | MEASURED | `Policy` |
| searches compact / circuit / opening | 357 / 40 / 18 | 394 / 44 / 18 | 369 / 41 / 18 | 370 / 43 / 18 | 300 / 34 / 18 | MEASURED (one proof) | agrees with `rust-drift.md` §2 and `KeySizes` |
| widest compact search | 9 | 9 | 9 | 9 | 9 | MEASURED | |
| `compact_opening_work` | true | true | true | **false** | **false** | MEASURED | `circuit/relation/mod.rs:710-712` |

The keys of IronwoodJoinSplit and of the key switch are checked against their pinned digests by
the code that builds them. No digest is pinned for OrchardRecovery or SaplingRecovery; the
source says of SaplingRecovery that "the specification still has placeholders in the domains"
(orchard crate, `sapling_recovery/proof.rs:29`). Their numbers can still move.

Not one of the five profiles is the old `Profile.recovery [2,3,4,5,3]`: N=2 differs from it in
`folds` (80 at `8fd5d966` and 74 at `9e958c4c`, against 88) and `productLog` (21, against 20).

## 4. The measurement

Commands, in a scratch copy of `8fd5d966` (`git archive 8fd5d966 | tar -x`), with the probes of
`profiles-probe.py.draft` (a working draft, not in this PR); nothing in the repository was touched:

    CARGO_TARGET_DIR=zakura-core/common/target/zk-mirror \
      cargo test --offline --release -p zakura-orchard \
      --features recovery-circuit,test-rigidity --lib --no-run
    <test binary> --exact <test> --test-threads 1 --nocapture

Tests: `recovery::ironwood_join_split::tests::zero_value_input_can_omit_membership` (N=2),
`recovery::ironwood_join_split::tests::five_note_joinsplit_checks_every_input` (N=5),
`recovery::orchard_recovery::tests::spends_orchard_notes_of_both_scopes`,
`recovery::sapling_recovery::tests::recovers_sapling_notes_under_a_zip_32_child`,
`recovery::key_switch::authorization::tests::proves_each_vector`. Each: "1 passed; 0 failed".

The lines that carry the finding (whole lines; the other keys are in the log's scratch output):

    SaplingRecovery
    ZKPROBE RELATION bits=6488484 rows=65536 slots=184773 limbs=441322 max_slot_width=255 equations=51059 eq_log=16 products=130478 bit_products=0 factored=false selections=0 ... compact_opening_work=false
    ZKPROBE PALLAS messages=37 products=1 gate_rounds=17 batch=false batch_rounds=0 words=43 | gates: degree=2 rounds=17 terminals=2 selections=0 groups=[2] group_terms=[130478] bit_groups=[0] degrees=[2] terminal_products=1
    ZKPROBE OPENING rows_log=16 columns_log=7 log_bits=23 log_packed_len=16 first_bit=6488576 active_columns=98 column_bits=59 folds=196 fold_bits=80 column_start=6513664 round_start=6515328 pallas_start=6521216 quotient_start=6532224 end_word=51036 pallas_words=43 COLUMNS=25 LIMBS=13 LIMB_BITS=20 QUOTIENT_BITS=24 CONGRUENCES=5

    key switch authorization
    ZKPROBE RELATION bits=357139 rows=16384 slots=8852 limbs=20533 max_slot_width=255 equations=1220 eq_log=11 products=2008 bit_products=0 factored=false selections=0 ... compact_opening_work=false
    ZKPROBE PALLAS messages=25 products=1 gate_rounds=11 batch=false batch_rounds=0 words=31 | gates: degree=2 rounds=11 terminals=2 selections=0 groups=[2] group_terms=[2008] bit_groups=[0] degrees=[2] terminal_products=1
    ZKPROBE OPENING rows_log=14 columns_log=6 log_bits=20 log_packed_len=13 first_bit=357248 active_columns=16 column_bits=55 folds=32 fold_bits=78 column_start=361344 round_start=363008 pallas_start=368128 quotient_start=376064 end_word=2941 pallas_words=31 COLUMNS=25 LIMBS=13 LIMB_BITS=20 QUOTIENT_BITS=24 CONGRUENCES=5

    for comparison, IronwoodJoinSplit N=2
    ZKPROBE PALLAS messages=93 products=12 gate_rounds=15 batch=true batch_rounds=4 words=143 | gates: degree=5 rounds=15 terminals=17 selections=1 groups=[2, 3, 4, 5] group_terms=[18754, 10764, 3104, 1048] bit_groups=[3409, 0, 0, 0] degrees=[2, 3, 4, 5, 3] terminal_products=12

The honest proofs of the two keys agree with the one-sacrifice path: 36 and 25 samples of 64
bytes (16 + 17 + 3 and 11 + 11 + 3: the equation point, the gate rounds, and the projection,
one `tau` and the final scalar), where a batched key with the same rounds has eight more.

## 5. The branch below four products

### What the Rust does (READ at `8fd5d966`, line by line, twice)

`proof/reductions/masked_pallas.rs`:

* `:20-21` `TRIPLE_WORDS = 3`, `SACRIFICE_WORDS = 6`.
* `:44-48` `batch_products`: `self.products >= 4`, with the comment "Below four products, the
  sumcheck has more messages than the individual sacrifices and also needs more committed
  pads."
* `:50-56` `product_stride`: three pad words for a product when batched, six otherwise.
* `:62-74` `proof_len`: `2 * products` more fields when not batched (the two differences of each
  sacrifice), `2 * arity(products) + 4` when batched.
* `:76-83` `words`: `messages + 6 * products` when not batched (43 = 37 + 6, 31 = 25 + 6).
* `:85-98` `prepare`: in each stride, the third word of each chunk of three is the product of
  the first two. Below four products that is `c = a * b` and `c_alt = a_alt * b_alt` for each
  product.
* `:240-251` `Exchange::mul`: fails if all products were used; `masked_product`, and then
  `if !self.layout.batch_products() { self.sacrifice(start)?; }`.
* `:253-272` `masked_product`: reads `x = left + pads[a]`, `y = right + pads[b]`; pushes the
  checks `masked(x, a) - left` and `masked(y, b) - right`; returns the form
  `x * y - y * pad_a - x * pad_b + pad_c`.
* `:274-299` `sacrifice`: `tau = self.challenge()` (a sample, no search); `None` on `tau = 0`;
  reads `d = pads[a] - tau * pads[a_alt]`, `e = pads[b] - pads[b_alt]`; pushes the three checks
  `d - pad_a + tau * pad_a_alt`, `e - pad_b + pad_b_alt`,
  `d * e - pad_c + tau * pad_c_alt + tau * e * pad_a_alt + d * pad_b_alt`.
* `:368-389` `finish`: fails unless all messages and all products were used;
  `check_batched_products` only when batched (`:372-374`); then the scalar `eta` by a search
  and the final claim, the value plus the checks with the powers of `eta`, with weights over
  `layout.words()`.

So with `k < 4` products the proof has, for each product, the two masked operands, one
challenge and the two differences; five checks for each product; no product sumcheck; and a
final claim over `messages + 6 * k` pad words. The order on the wire for one product is `x`,
`y`, then `tau`, then `d`, `e`. `sacrifice` is the same function that ends the product sumcheck
of a batched key (`:362`), on the six words of the product in place of the six last words.

### What the model has (since part 2a)

The step list had both branches before (`kind p (.productOperands _ _)` is
`.triple .pallas (.pallas 1)` when `p.batched = false`, `Prefix.lean:285-286`; `pallasSteps`
drops rows 7 to 9, `Prefix.lean:327-333`; the sites and the stops, `RecoverySites.lean:391`,
`RecoveryStops.lean:175`, `:202`). The replay of the Pallas side now has them too:

| Rust | Lean (`PallasRows.lean`) |
|---|---|
| `masked_product` | `opStep`, unchanged, now run in both branches: `opMsg false rec = some (rec.1.1, rec.1.2)` |
| `sacrifice` | `sacStep st n (some (τ, d, e))`: the three checks on the words `n … n + 5`; `opSac false rec = some (rec.2.1, rec.2.2.1.1, rec.2.2.1.2)`, `opSac true rec = none` and `sacStep st n none = st` |
| `mul` | `gstep` on `.productOperands g j`: `sacStep (opStep st g j (opMsg p.batched rec)) st.n (opSac p.batched rec)` |
| six pad words, `prepare` | `opPads false u = [a, b, a * b, a', b', a' * b']`, `opCount false = 6` |
| `finish` without `check_batched_products` | `finalStep`: the guard is `(st.tOk = true ∨ p.batched = false) ∧ …` |

The clear values of the step were right before (`clearOf` gives the pair of the two forms on
the pad words, `opClear false x y = (x, y)`). The record of a `Kind.triple` step is
`((X, Y), τ, (d, e), coin)` with `τ` the rule on the coin and `(d, e) = Triple.respond τ pads`
(`Schedule.lean:418-421`, `Triple.lean:155`): `d = a - τ a'`, `e = b - b'`, the Rust's.

The proofs (`PallasBridge.lean`, `PallasFinal.lean`):

* `PInv.sacrifice`: the three checks are zero on honest pad words. `PInv.next` proves the
  hypotheses of `PInv.operands` and `PInv.sacrifice` from `Kind.Sent` in both branches
  (`op_sent`, `sac_sent`).
* `GBound.sacStep`: the checks name the six words of the product.
* `leads_operands`, `leads_group`, `leads_terminal` hold in both branches (the hypothesis
  `p.batched = true` is gone); `frontSteps` has rows 7 to 9 only when batched;
  `leads_front`, `gfold_out_isSome`, `Pallas.state_out_isSome`, `Pallas.pallasCong_eq`,
  `Pallas.final_claim_before` take `Profile.Shaped`.
* `Pallas.incoming_shaped`: `Bridge.Incoming` with the congruence of the final claim, never
  the empty one, in both branches. `Pallas.incoming_batched` keeps its statement and is now
  its case.

`Profile.Shaped p`: every group has a factor, and `p.batched = true → p.products ≤
2 ^ p.batchRounds`. `Profile.Batched` is unchanged; `Profile.Batched.shaped` and
`Profile.shaped_of_unbatched` give `Shaped` in the two branches. `KeyNumbers.shaped` replaces
`KeyNumbers.batched`.

**One, two and three products are covered alike**: the theorems are for every `Shaped`
profile, and the step is per product. A scratch check
(`unbatched/lean/Same.lean`, a scratch file not in this PR) at profiles with groups `[3]` and `[2, 3]`:
`padTotal = messages + 6 * products` (67 and 75) and `Shaped` holds.

### Hiding (checked, not assumed)

* **The step.** `Kind.real_hvzk` (`Schedule.lean:461-528`) is the per-step statement: the public
  part of the real step has the law of the simulated step, for every kind, **every rule** and
  every admissible clear values, with the invariant `True`. Its case `triple` is
  `Triple.coinStage_hvzk_capstone`, the lemma that row 9 of a batched key already uses.
  `productRule p.batched` (`Replay.lean:397-403`) enters as the argument `rule` and nowhere
  else: below four products it is `fun _ _ coin => coin 0`, the challenge is the coin. The
  clear values are admissible in both branches (`Prefix.lean:428-432`). The other users of the
  branch are `RecoveryRomRustPass.lean:102-113` (a non-aborting value of the coins exists:
  `Kind.exists_triple`, challenge 1), `RealPassAttempt.lean:183`, `:224` and
  `RecoveryStops.lean:175`, `:202`, `:236` (one stop on `tau = 0` for each product), and
  `RecoverySites.lean:391` (the sample of `tau`). Each has both cases.
* **No hiding lemma assumed the batched shape.** `p.batched = true` or `p.Batched` was a
  hypothesis only in `PallasFinal.lean` (the final claim of the replay exists) and in what
  uses it: `Pallas.Built.tableFacts`, `KeyNumbers`, and the endpoints at the `2^15` key
  (`RecoveryRomFullWorkPallas.lean`, `RecoveryRomWorkPlain.lean`, the mini instance). In
  `pallas_tableFacts_of_data` the field was used once, for `Pallas.incoming_batched`.
* **The pads.** Four fresh words for each product, `a`, `b`, `a'`, `b'` (`Triple.Factors`,
  uniform), and four disclosed values `x`, `y`, `d`, `e`; for `tau ≠ 0` the map is a bijection,
  and `tau = 0` stops the attempt in the Rust (`:279-281`) and in the model. The third and
  sixth words are products and are never sent. This is the count of row 9. **No rank or
  pad-count condition beyond `padTotal p ≤ Ad.pallasWords` was needed**, and that one is an
  equality at both keys (43, 31).
* **What the Pallas side adds to the statement.** With `Shaped`, `TableFacts` at these two
  keys is for the prover whose rows 11 to 15 open the congruence of the final claim over all
  43 (31) pad words, the six of the sacrifice among them, as the Rust's.

### What changed in existing statements (against the snapshot `unbatched/before`)

After part 2a, 239 of the 245 files of `ZK/` were byte-identical; after parts 2b and 2c, 234 are
byte-identical, 5 differ in docstrings only and 6 in code. By declaration (comments stripped;
`unbatched/tools/decls.py`):

* `PallasRows.lean`. New: `sacStep`, `PInv.sacrifice`, `opSac`. Bodies: `opMsg`, `opPads`,
  `opCount` (the case `false`), `finalStep` (the guard), `gstep` (row 5). No statement changed.
* `PallasBridge.lean`. New: `sacStep_frozen`, `sac_sent`. Statement: `op_sent` (the pad words
  now *begin with* the triple: `∃ u₀ u₁ rest, opPads b c.1 = u₀ :: u₁ :: (u₀ * u₁) :: rest`).
  Bodies: `gstep_frozen`, `PInv.next`.
* `PallasFinal.lean`. New: `Profile.Shaped`, `Profile.Batched.shaped`,
  `Profile.shaped_of_unbatched`, `GBound.sacStep`, `three_le_opCount`, `opCount_of_opSac`,
  `Pallas.incoming_shaped`. Removed: `opCount_of_opMsg` (false below four products).
  Hypothesis `p.batched = true` dropped: `opMsg_some`, `leads_operands`, `leads_group`,
  `leads_terminal`, `schedule_eq_front`, `sum_padCount_front`. Hypothesis `p.Batched` → `p.Shaped`:
  `leads_front`, `gfold_out_isSome`, `Pallas.state_out_isSome`, `Pallas.pallasCong_eq`,
  `Pallas.final_claim_before`. Hypothesis `st.tOk = true` → `st.tOk = true ∨ p.batched = false`:
  `finalStep_out_isSome`. Bodies: `AfterTerminal` (the same disjunction), `frontSteps`,
  `GBound.next`, `leads_bterminal`, `Pallas.incoming_batched`. **`Profile.Batched`,
  `recovery_batched`, `recovery_padTotal`, `Pallas.incoming_batched`: statements unchanged.**
* `KeyOpeningRomPallas.lean`. `KeyNumbers`: field `batched : p.Batched` → `shaped : p.Shaped`.
  `Pallas.Built.tableFacts`: `hB : p.Batched` → `hS : p.Shaped`. Bodies: `recovery_keyNumbers`,
  `pallas_tableFacts_of_data`. **No endpoint statement changed** (the 17 theorems with
  `N : KeyNumbers …` have identical text).
* `KeyProfiles.lean`. Removed: `saplingRecovery_not_batched`, `keySwitchKey_not_batched`,
  `_not_keyNumbers` (2), `_keyNumbers_but_batched` (2). New: `_unbatched`, `_shaped`,
  `_padTotal` (43, 31), `_keyNumbers` for the two keys. Bodies: the three `_keyNumbers`.
* `KeyProfilesRom.lean`: module docstring only in part 2a; parts 2b and 2c are in section 8.

At a batched profile every changed definition is what it was: checked in the scratch file
`Same.lean` for `opCount`, `opPads`, `opMsg`, `gstep` on row 5, `finalStep`, `frontSteps`,
`AfterTerminal`, `padCount` (given `p.batched = true`), and `padTotal` at the old profile and
the three batched production profiles (143, 143, 153, 143, by `decide`).

## 6. Compact work is off for the two keys with one product

`Relation::compact_opening_work` is `!self.selections.is_empty()`
(`circuit/relation/mod.rs:710-712`). With no selection the searches of the compact proof write
a nonce of 8 bytes and the prover has **no cap of `2^16`** (`pcs/mod.rs:553-560`: the
`u16::try_from(nonce).ok()?` is on the other branch). The model gives every `Site.compact` the
cap `2^16` (`Site.work`, `RecoverySites.lean`). For SaplingRecovery and the key switch that
cap is of the model only: the modelled prover gives up on an event of probability at most
`370 · e^{-128}` (`300 ·` at the key switch) in one attempt, where the Rust goes on. The
transcript absorbs the nonce as 8 bytes on both branches. The header of the two exchange
transcripts (reduction and ring switch) lacks the tag `compact opening work v1` when compact work
is off (`pcs/mod.rs:337-339` at `8fd5d966`; corrected after review 9, S1); the headers are
parameters of the model (`hdr`, `hdrO₁`, `hdrO₂`), so no statement changes. The proof bytes
differ (8 bytes for a nonce, not 2), which is inside the parameter `ser`.

What the theorems say about it:

* **Completeness counts the model's cap as a failed attempt.** The bound of one attempt has
  the term `cbits.length / 2 ^ 184` (`search_terms_le`, used in
  `saplingRecovery_rom_exhaustion_tier2_prob_le`), inside the `154 / 10 ^ 6`. Nothing was added to
  the numeral.
* **The zero-knowledge ε is between the two modelled games, and both have the cap.** Nothing
  was added to the numeral.
* **The distance to a prover without the cap is in no theorem.** It is at most
  `2^10 · 370 / 2^184`, below `2^-165`; with it the distance stays far below `1 / 2 ^ 128`.

The docstrings of the endpoints of the two keys, the module docstring of `KeyProfilesRom.lean`
and the docstring of `Site.work` say this.

## 7. The order of the pad words

**The endpoints hold for every order of the Pallas pad words inside the pad region, with the
same hypotheses and the same numbers, and so for the order `rustOrder`. At an order the model
has pad word `i` of the draws at slot `O.slot i` and lists the terms of the pad words by
address, which is the order of the leaves of the trees of the Pallas congruence. At
`groups = [2]` the list `rustSlots` is the order of the draws, by a theorem about the list.
That `rustSlots` is the Rust's index arithmetic and that the Rust lists the terms by word index
are readings.**

### The two orders

The model lists the pad words of the Pallas reduction in the order of the draws, the words of
a product after the factor that it joins, and `PadAddresses.pallas` places word `i` at
`pallasStart + 256 * i`. The Rust, READ at `8fd5d966` (`proof/reductions/masked_pallas.rs`):

* a masked message takes the next word from 0 (`Exchange::private`, `:203-210`); the messages
  are the linear message (`reduce`, `:398`), `degree` for each gate round and one for each
  terminal factor (`reduce_masked`, `pallas_gate_sumcheck/mod.rs:188-238`), `messages` in all
  (`Layout::new`, `:35-43`);
* product `i`, in the order of the calls of `mul` (`:240-251`), has its words from
  `product_start(i) = messages + stride * i` (`:58-60`), stride 3 when batched and 6 otherwise
  (`:50-56`); inside a product the order is the model's (`a, b, ab`, then `a', b', a'b'`:
  `masked_product` `:253-272`, `sacrifice` `:274-299`, `prepare` `:85-98`);
* with batched products, round `t` of the product sumcheck has the words
  `batch_start + 2 * t` and the next, and the last product with its sacrifice the six words
  from `batch_start + 2 * rounds`, `batch_start = product_start(products)`,
  `rounds = arity(products)`, the least `k` with `products ≤ 2^k`
  (`check_batched_products`, `:304-366`; `arity`, `proof/reductions/sumcheck.rs:16-18`);
* word `i` is at `pallas_start + 256 * i` (`pcs/bitz/mod.rs:200-207`);
* the Pallas congruence lists the terms of the pad words BY WORD INDEX, the 256 terms of word
  `i` at `pallas_start + 256 * i`, after the pad bits of the column sums, without the words of
  weight zero (`pallas_bridge`, `pcs/bitz/mod.rs:327-359`, the loop at `:346-356`). The
  factors of the tree of the congruence and of its three fingerprints are in the order of
  this list (`congruence`, `:303-312`; `fingerprint_bridge`, `:361-415`) and leaf `k` of a
  tree is factor `k` (`Tree`, `:570-640`).

The calls come in the order of the model's step list (`groupSteps` is the loop of
`reduce_masked` over a group), so the two orders differ only in where the words of the
products are.

**The order is in a committed object.** The list of the terms is the list of the leaves of
the three fingerprint trees (the Pallas congruence itself has no tree, in the Rust or in the
model: `pallas_bridge` has the one caller `fingerprint_bridge`), so a model with the Rust's addresses and the terms
listed by draw word is not the Rust prover: at each batched key 48 words (12,288 leaves in
each tree) would be out of place (review 10, B1; confirmed by reading `pallas_bridge`,
`congruence`, `fingerprint_bridge` and the tree code). Stream S93 fixed this: see "The order
of the terms".

### In Lean (`PallasOrder.lean`)

* `rustSlots p : List ℕ`: the Rust's word index of each pad word, listed in the order of the
  draws, for every profile, in both branches. It counts the rounds of the product sumcheck by
  the field `p.batchRounds`, where the Rust has `arity(products)`. So it is the Rust's
  arithmetic for profiles with `p.batchRounds = rustArity p.products` only
  (`rustArity n = Nat.clog 2 n`); `Profile.Shaped` asks `products ≤ 2 ^ batchRounds` and no
  more. `joinSplit2_batchRounds`, `orchardRecovery_batchRounds`, `joinSplit5_batchRounds`: the
  equation at the three batched keys (`4 = arity 12`).
* `rustSlots_perm`: for every profile whose groups have a factor (the field `group_pos` of
  `Profile.Shaped`), `rustSlots p` is a rearrangement of `0 … padTotal p - 1`.
* `rustLayoutWords p`: `Layout::words` (`:76-83`) with the Rust's arity.
  `rustLayoutWords_eq_padTotal`: it is `padTotal p`, under `group_pos` and, with batched
  products, the equation above. `joinSplit2_rustLayoutWords` and the four others: 143, 143,
  153, 43, 31. (`rustWords p`, with `p.batchRounds`, is `padTotal p` under `group_pos` alone:
  `rustWords_eq_padTotal`; it is the model's count, not `Layout::words`.)
* `rustSlots_of_single`, `rustOrder_of_single`: with `p.groups = [2]` the list `rustSlots p` IS
  the order of the draws. This is a theorem about the Lean list. It reduces review 9's reading
  (N1) to the reading of `rustSlots`; it does not replace a reading of the Rust by a theorem
  about the Rust. `saplingRecovery_rustOrder`, `keySwitchKey_rustOrder` are the two keys. No
  game is restated at these two keys: a Phase D endpoint is at `rustOrder` by a rewrite with
  these and the `…_draws` equalities.
* `joinSplit2_rustOrder_slot`, `orchardRecovery_rustOrder_slot`, `joinSplit5_rustOrder_slot`
  and `…_rustOrder_ne_draws`: at the three batched keys the orders differ. Draw word 78 (88 at
  N=5), the first word of the first product, is the Rust's word 93 (103), the first after the
  messages.

Review 10 compared `rustSlots` with an independent transcription of the Rust's arithmetic at
every word of the five profiles, and the weights on random wires for each profile; after the
fix of S93 it compared the whole list of terms (address and weight, in order) with the list
of `pallas_bridge` at the five profiles, with no mismatch. Both sides of these comparisons
are Python transcriptions, with the equality table (`eq_table`, `eqW`) as one opaque function
on both sides, so the convention of that table is not covered. The same holds for
`rustLayoutWords` and `rustArity`: theorems about them are theorems about Lean
transcriptions of `Layout::words` and `arity`. That is evidence for the readings, outside
the Lean.

### The order as a parameter

`PadOrder n`: a map `slot` of the pad words `0 … n - 1` of the draws into the `n` slots of the
region, with `word` undoing it. That is the whole condition; `PadOrder.exists_slot` proves
that it is a bijection of the region. `PadOrder.draws` is the old order and `rustOrder p n` the
order `rustSlots p`, for `padTotal p ≤ n`.

* `PadAddresses.padGapAt`, `pallasAt`, `pallasBridge₀At`, `pallasSourceAt`,
  `pallasCompiledAt`: the definitions of `PallasLayout.lean` with pad word `i` at
  `pallasStart + 256 * O.slot i` and the terms of the pad word `O.word r` at place `r` of the
  congruence. At `PadOrder.draws` they are the old definitions, by `rfl`.
* `PadAddresses.pallasAt_built`: `Pallas.Built` for every order, from the hypotheses of
  `PadAddresses.pallas_built`, word for word.
* `pallasAt_tableFacts_of_data` (`KeyOpeningRomOrder.lean`): `TableFacts` for every order,
  from the hypotheses of `pallas_tableFacts_of_data`.
* `joinSplit2_order_rom_numeric_successOnly_finite_security`,
  `joinSplit2_order_rom_exhaustion_tier2_prob_le` and the same with `orchardRecovery`,
  `saplingRecovery`, `joinSplit5` (`KeyOpeningRomOrder.lean`): the statements at the opening of
  each Recovery key for every order.
* `KeyProfilesOrder.lean`, for each of the three batched keys: `_order_rom_finite_security`,
  `_order_exhaustion_prob_le`, `_order_sim_view_exists` for every order, and
  `_rust_rom_finite_security`, `_rust_exhaustion_prob_le` at `rustOrder`. The numbers are
  those of the table of section 1. The games at `PadOrder.draws` are the old games, by `rfl`
  (`joinSplit2OrderRealGame_draws` and the others).

### The order of the terms (stream S93)

The structure `Pallas` (`PallasBridge.lean`) has a field `padAt : ℕ → ℕ`, the pad word whose
terms are at place `r` of the congruence, with `padAt_lt` and `padAt_inj` (a place below
`padWords` holds a word below `padWords`, two places different words). The three fields have
defaults (`id` and its two proofs), so `PadAddresses.pallas`, `PallasRunMini.pallas` and
`recoveryPallas` are unchanged in text and in value. `Pallas.bridgeTerms` lists, for
`r = 0, 1, …`, the 256 terms at `pallasPad (padAt r)` with minus the weight of word `padAt r`.
`pallasAt O` has `padAt := O.word`.

* `Pallas.sum_padAt`: a sum over the places is the sum over the words; with it
  `Pallas.fieldSum_bridgeTerms` has its old statement.
* `PadAddresses.pallasAt_bridgeTerms`: for EVERY order the list of the terms is the pad bits
  of the column sums and then, for `r = 0, 1, …`, the 256 bits at `pallasStart + 256 * r`
  with minus the weight of the pad word `O.word r`. The addresses are in the order of the
  slots whatever the order of the draws.
* `PadAddresses.pallas_bridgeTerms`: at the order of the draws place `i` has the terms of draw
  word `i` at `pallasStart + 256 * i` (by `rfl`): sorted by draw word and by address.
* `PadAddresses.pallasAt_bridgeTerms_addresses`: the list of the addresses of the terms does
  not depend on the order.
* `PadAddresses.pallasAt_pallasCong_sorted`: the terms of the congruence (after the canonical
  filter of zero terms) are in strictly increasing address, for every order and every log,
  under `Ad.Fits p active`.
* `rustOrder_word_rustSlots`: at `rustOrder` the place `(rustSlots p)[i]` holds draw word `i`.
  So at the batched keys the terms of draw word 78 are at place 93, at
  `pallasStart + 256 * 93`.

### Hiding does not depend on the order (checked on the statements and by the proofs)

Every endpoint is a theorem for any compiled relation with `TableFacts`, applied to
`TableFacts` of the prover at pad addresses. The order enters `TableFacts` through
`Pallas.Built` and through the packing (`pallasAt_packed`, which `pallasAt_gateRel_of_data` and
`pallasAt_relation_iff_data` take as well). The proof of `pallasAt_built` uses of the order:
`slot i` is a slot of the region (so the terms of the congruence are pad bits below the
quotient pads); `word (slot i) = i` (so the 256 bits at `pallasPad i` are pad word `i`,
`Pallas.Layout`); and that the bits of the region do not read the draws of rows 15 to 17 (for
the layouts of the trees and of the quotient), which holds for every order.

What sees the order of the terms, now that it is the order of leaves:

* the public leaves (`Source.leaves`) and the public root of the compiled relation, and the
  rows of the prover. At an order `O` the real game takes `pallasCompiledAt O`,
  `pallasSourceAt O` and the rows of `Pallas.bridge` of `pallasAt O`; the simulated game takes
  `pallasCompiledAt O` and nothing else of the model. `pallasSourceAt O` is `Forest.source`
  and `pallasCompiledAt O` is `Forest.compiled` of the one bridge `pallasBridge₀At O`, whose
  congruence is `(pallasAt O).pallasCong`; `Pallas.Built.leaves` and `.root` hold by `rfl`.
  So the real and the simulated game at an order have the same leaves in the same order.
  Read on the statements `joinSplit2_order_rom_numeric_successOnly_finite_security` and
  `joinSplit2_rust_rom_finite_security`: both sides of `EventClose` carry the same `O`.
* no number: the statements read the count of the terms (`Pallas.pallas_length`, statement
  unchanged) and a bound on their addresses (`Pallas.pallas_address`, statement unchanged),
  `KeyNumbers` (which counts the `256 * pallasWords` bits of the region) and `T.Sized`. The
  statement texts of `KeyOpeningRomOrder.lean` and of the endpoints of `KeyProfilesOrder.lean`
  did not change in S93, and no numeral moved.

Nothing else:

* the pads are drawn by the steps and each step hides by its own draw (`Kind.real_hvzk`), not
  by an address or a place;
* the data layout of the opening (`hblocks`, over word indices) and the end of the pads
  (`hend`, `Ad.endBit`) are about the region `[pallasStart, quotientStart)`, which is the same
  set of committed bits for every order.

So no hypothesis was added and none mentions the order. The simulated game does depend on the
order, as it must: the order is public, in the addresses and the order of the terms of the
congruence that the verifier checks.

### What is still a reading

At the three batched keys the `_rust_` endpoints are about a prover with the Rust's word
indices and the Rust's order of leaves on three readings of the Rust at `8fd5d966`. None is a
theorem about the Rust:

1. `rustSlots` is the Rust's index arithmetic (with `p.batchRounds = arity(products)`, proved
   at the three keys on the Lean side).
2. The weights of the final claim, which the model takes per pad word of the draws, are the
   Rust's weights at the Rust's indices: `pallas_weights[r]` is the model's weight of the draw
   word at slot `r` (the Rust builds them per masked value, `finish` `:368-389`).
3. `pallas_bridge` lists the terms by word index after the column terms, skipping a word of
   weight zero where `Canon.terms` drops its zero terms, and leaf `k` of a tree is factor `k`
   (the existing model `laneLeaf` has the same reading for every tree).

No theorem says that the Rust prover is the model at `rustOrder`. The model at the order of
the draws (the table of section 1 at the three batched keys) is not the Rust's in either
respect.

Not restated at an order: the closed forms, the `_indep_prob_le` forms, the key switch and the
`2^15` Recovery key of `KeyOpeningRomPallas.lean`. Each follows from
`pallasAt_tableFacts_of_data` as its `pallas_` form follows from `pallas_tableFacts_of_data`.
The instances (`exists_joinSplit2_profile_instance` and the others) are not repeated: the
hypotheses are the same.

### What changed in existing files

Stream S91: no statement and no proof. Comments only: `PallasLayout.lean` ("Scope"), the
module docstring of `KeyProfilesRom.lean`, and in `TrustBoundary.lean` two comments, three
imports and the new block of pins "Phase E"; three imports in `PQZcash.lean`.

Stream S93 (against the snapshot `padat/before`): NO STATEMENT TEXT of an existing theorem
changed. Changed:

* `PallasBridge.lean`: the structure `Pallas` (three new fields with defaults), the body of
  `Pallas.bridgeTerms`, the proof of `Pallas.fieldSum_bridgeTerms`; new `Pallas.sum_padAt`.
* `PallasShape.lean`: one line of the proof of `Pallas.pallas_address`.
* `PallasOrder.lean`: the body of `PadAddresses.pallasAt` (the three fields); new
  declarations (the section on the terms, `rustArity`, `rustLayoutWords` and its two
  theorems, `rustOrder_word_rustSlots`); docstrings.
* `KeyProfilesOrder.lean`: eight new theorems (`_batchRounds`, `_rustLayoutWords`);
  docstrings.
* Comments only: `KeyOpeningRomOrder.lean`, `PallasLayout.lean` ("Scope"),
  `KeyProfilesRom.lean` (one bullet), and the comments of Phases B, D and E in
  `TrustBoundary.lean`, with 21 new pins.

## 8. What changed in parts 2b and 2c

* `KeyProfilesRom.lean` (generated): the sites, the games, the endpoints and the instances of
  SaplingRecovery and the key switch; the four `_profile_sim_view_exists`; its import
  `RecoveryAtInstance` became `KeyOpeningInstance` (which imports it). The declarations of the
  three other keys are token-identical; their docstrings changed in the sentence on `D`.
* Docs only, code tokens identical: `KeyOpeningRom.lean`, `KeyOpeningRomPallas.lean`,
  `KeyOpeningSites.lean`, `KeyOpeningInstance.lean` (what said that no profile of a production
  relation is defined), `RecoverySites.lean` (`Site.work`: whose cap), `PallasLayout.lean`
  ("Scope": the order of the pad words), `KeyProfiles.lean` (one pointer).
* `TrustBoundary.lean`: the pins of the new declarations; the comments of Phase B (3), Phase C
  parts 1 and 2, and Phase D part 2.

## 9. Not done

* **Completeness at the key switch**, in any unconditional form, and the conditional form with
  the profile fixed (skipped on the coordinator's decision). *Done since (2026-12-26, S94 and
  S97)*: with no hypothesis on the positions and a weak constant, at the profile, with the view
  of the simulator and the instance (`KeyProfilesSwitchDegree.lean`). Still not done there: the
  sharp constant, which is conditional on `CoinFreeIndepPruned`.
* The circuit facts for a circuit of Hinoki (out of scope by the owner's decision).
* The trace-dual basis of the Rust (`D`): a hypothesis; the basis is a parameter. *Done since
  (2027-01-01)*: `RustBasis.dualBasis` proves `D` for the basis of the Rust, and
  `ReleaseRustBasis.lean` states the two release theorems at it.
* The order of the step sites against a production proof, and a second reading of
  `labelSites` at `8fd5d966`.
* A theorem that the Rust prover is the model at the Rust's order of the pad words
  (section 7: the word indices, the weights at them and the order of the leaves are three
  readings of the Rust).
* A statement for a prover without the cap on the compact searches at the two keys with one
  product (section 6).
* The region of 17 blocks (2,176 words) of IronwoodJoinSplit with five inputs is not decided by
  the designers; the N=5 statements are for the region that `KeyOpening.lean` takes.

Not proved, and not provable here: that a production relation has these numbers. They are
literals from one build.

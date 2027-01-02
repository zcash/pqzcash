# rust-placement-s-tz.md — S′ in the Rust: the structured placement on the zero-suffix layout

> Archived. The local Rust branch described here is not maintained. Upstream keeps one attempt
> with no rank or coverage check and no retry (#1489, a check with retries, was closed
> unmerged), so nothing here describes a planned behaviour of the Rust.

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

What is implemented of `s-trailing-zero.md` (the design, "the note" below), file by file, and the
measurements M1–M4 of its §6, with the commands that reproduce them. It replaces, for the
zero-suffix layout, the Rust half of `rust-placement-s.md`, whose old S was built on the full
`2^n` layout. The design's re-derivation at 3,072 pads is `s-3072.md`; the seeded profiles at
3,072 pads are `key-profiles-3072.md`.

Repository `zakura-core/common`, paths under `crates/hinoki/src/` unless they start with
`crates/`. Revisions:

* upstream `origin/main` at `9193b6fe`, whose compact mask has 3,072 pads
  (`pcs/beep/compact_mask.rs:18`);
* `9ab3e3e1`: the zero-coin reject, the split of public aborts from failures and the retry;
* `316c2238`: both BEEP transcripts absorb the static policy at key generation
  (`PolicyTranscripts`), and a proof clones them;
* **S′ at `e4f2aa4c`**, one commit on `316c2238`, on the local branch
  `hinoki-zk-3072-placement-s` (not pushed). Title: `feat(hinoki): the structured mask placement
  S on the trailing-zero layout, selected per key, with the public check`.

`adc8c024` is the same placement on upstream `9e958c4c`, whose compact mask has 2,048 pads (local
branch `hinoki-zk-placement-s-tz`). Its results appear only where marked "at 2,048 pads": §4.5
(M5) and §8.

Some measurements were taken at `03ca7b02`, an earlier form of the same commit (same parent,
same placement, same policies), and are marked so: M2 at the four Recovery keys, M3 and M4
(§4). `e4f2aa4c` changes no policy, no count and no byte of the two BEEP transcripts: the
version slot of an S′ head holds S′'s own version, whose value 1 is the value that slot held
at `03ca7b02`. What it changes is above BEEP and in the key digest (§1), which M1–M3 do not
exercise.

Marks: **[measured]** printed by a test or a probe of the real key generation, at `e4f2aa4c`
unless marked `03ca7b02`; **[read]** in the source at `e4f2aa4c`, cited `file:line`;
**[derived]** computed by hand from measured counts with the formula cited.

## 0. Summary

* S′ is selected per key by the prefix of the ladder,
  `beep-mask-pallas-compact-s[/<region>[/<floor>]]:`. Every production ladder keeps the seeded
  witness masking, so no production key, digest, transcript, known answer, fixture or stored file
  changes: the commit touches only `.rs` files and `docs/piop.md`, and the pinned-digest,
  stored-proof and known-answer tests pass unchanged (§5).
* The defaults of the open decisions, each local to one place in the code:
  * D1: rule (A), the least region of 16 blocks or more whose home blocks hold every copied pad:
    2,048 words at N=2, Orchard and Sapling, 2,176 at N=5. The rule does not read the `PAD_WORDS` of
    the seeded witness masking, so an S′ key's region is not its pad count. An explicit `/<region>`
    suffix names a region of 16 to 31 whole blocks.
  * D2: the key switch stays seeded; an optional `/<floor>` suffix lets S′ at floor 59 be built
    and measured.
  * D3: the flag in frame byte 2 bit 7, `R − 16` in bits 3–6. For S′ keys only, the occupied
    words `E` are bound in the key digest, in the key-generation head of both BEEP transcripts,
    and after the frame in the circuit transcript and the two exchanges of the opening. An S′
    key's head and key digest carry S′'s own layout version, `placement_s::LAYOUT_VERSION`.
  * D4: selectable, seeded by default. A key outside the family is refused at key generation with
    the failing condition named, R1c and the wide second fold included, and so is a key with more
    disclosed values than pads. `into_device` panics on an S′ key, and so does storing an S′
    policy as a device key's policy.
* **The transcript heads** [read]. Both BEEP transcripts start, at key generation, from
  * seeded: `frame ‖ compact_mask::LAYOUT_VERSION ‖ PAD_WORDS ‖ data_words`, then per proof
    `root ‖ seed`;
  * S′: `frame ‖ placement_s::LAYOUT_VERSION ‖ 128·R ‖ data_words ‖ E`, then per proof `root`.

  Both versions are 1, and provisional. Above BEEP, the circuit transcript and the reduction and
  ring-switch exchanges absorb `frame ‖ E` for an S′ key and the frame alone for a seeded key.
  The key digest absorbs `frame ‖ data_words`, then for S′ only `E ‖ placement_s::LAYOUT_VERSION`,
  then upstream's constants and slacks.
* At the four Recovery keys, from the real key generations, S′ fits with the members of the
  design: (8, 8, 80) at N=2, Orchard and Sapling with region 2,048, and (8, 9, 80) at N=5 with
  region 2,176. At the key switch S′ needs the floor: without it R1 fails, at 49 R1c fails, at 59
  it holds, tight (59 of 59). The data words at `9193b6fe` are those of `9e958c4c`
  (`key-profiles-3072.md`), and these are the members of `adc8c024`.
* **M1:** 2,000 real openings (400 per key, five keys), every one passed the check and is covered:
  `rank(A·P) + 1 = rank(A|W)`, with `rank(A·P)` = `V − 6` and `rank(A|W)` = `V − 5`. Run at
  `e4f2aa4c`, and before at `03ca7b02` with the same ranks.
* **M2:** at the four Recovery keys (`03ca7b02`), 0 failures of the check in 1,602 real openings
  and in 100,000 random tapes per key (95% bound `3.0 · 10⁻⁵`). At the key switch, at
  `03ca7b02` 0 in 1,602 real openings and **1 in 100,000 random tapes**; at `e4f2aa4c` 0 in
  1,000 real openings and **0 in 100,000 random tapes**. With the 0 in 100,000 of `adc8c024`
  (the same policy at 2,048 pads), 1 in 300,000 tapes, 95% bound `1.6 · 10⁻⁵` [derived]. The
  one failure is a function of the opened positions alone and needs the level-1 pair {2, 3};
  the rate from that pair is about `1.6 · 10⁻⁶` [derived]. It is a retryable abort, not a
  coverage failure (§4.2).
* **M3** (`03ca7b02`): the check costs 7.0–8.0 ms at the Recovery keys and 9.7 ms at the key
  switch with the native build, 38–43 ms and 60 ms with the stock build.
* **M4** (`03ca7b02`): S′ is smaller than the seeded key of the same circuit at every Recovery key:
  8 final words, 8 disclosed values and 128 fixed opening bytes less at N=2 and Orchard; at Sapling
  8 final words, one level-1 query (27 against 28), 15 disclosed values and 272 fixed bytes less; at
  N=5 7 final words, 7 disclosed values and 112 fixed bytes less. The key switch at floor 59 has 6
  final words, 2 + 1 queries, 45 disclosed values and 816 fixed bytes more. Every S′ proof is 32
  bytes shorter in its header (no masking seed). An S′ key that names a region of 3,072 words
  occupies the seeded key's words (tested).
* Four `zakura-primitives` tests fail at `e4f2aa4c`, as at `316c2238`: they verify the proofs of
  the frozen V7 vectors, made with the transcript order before `316c2238` (§5).
* Numbers of the note that the data words change are listed in §3. None of them changes a
  decision: no layout condition fails where the note says it holds.

## 1. What is implemented, by file

Line counts are `git show --numstat e4f2aa4c`.

| File | Lines (+/−) | What |
|---|---|---|
| `pcs/beep/placement_s.rs` (new) | 651 | The placement. `MIN_REGION_BLOCKS` = 16 (`:46`), S′'s own least region, 2,048 words; it does not follow `compact_mask::PAD_WORDS`. `LAYOUT_VERSION` = 1, provisional (`:52-64`): the version of S′'s rule (the kinds of block and where they sit, the map of the home slots and its order, `LANE_END`, the cube formula), which an S′ key's BEEP heads and key digest absorb. `check_lanes` (16 and 8 lanes, `:80`), `check_region` (16 to 31 whole blocks, `:89`) and `regions_by_rule` (16..=31, `:100`). `Blocks { cube, home, lane_end, final_words }` (`C`, `H`, `m₁`, `F′`) with `Blocks::occupied(region, data_words, block, floor) = max(region + ⌈a/128⌉, floor)` (`:119`), `has_home_slots` (the rule's test `K ≤ 120 H`), `for_key`, which checks G1, G2, R0, R1 and R1c with integers and returns the failing condition by name, `frame_bits` (`R − 16`, `:252`) and `region` (`C + H`, `:257`). R0 cannot fail under the rule for the cube and is kept as a guard. `Layout { active, words, lanes0, lanes1, blocks }`: the message is `words = 2^n` long, the occupied words end at `end() = 128 F′`, the data are the last `active` words before `end()`, and the words from `end()` on are zero. `mask` / `mask_with` place the pads and copies and refuse a layout that is not valid before counting its pads; `extend_weights` gives the weights on the physical words; `on_pads` (tests) the functional on the pads. Unit tests: the members of the design at the counts of the five keys, the refusals, every pad has its own home and cancels from the opening, and the masked message opens to the data. |
| `pcs/beep/public_check.rs` (new) | 717 | The pruned public check (`passes`, `:297`), on the prover's tape. It reads `NovelBasis::factors` (`pcs/commitment.rs`, upstream since `ce6c6951`), which returns an iterator, and collects it where it needs a slice. Its hand-built tapes are at the S′ counts: generic tapes of 33 / 26 positions (`spread(33, 100)`, `spread(26, 50)`), the low pair `[2, 3] + spread(31, 100)` and `[0] + spread(25, 50)`, eight cosets in the coset test, and the lane-end cases at 45 and 80 blocks. |
| `pcs/beep/structured_tests.rs` (new) | 1,071 | The tests of §2 below, the rank test (M1) and the measurement (M2, M3). |
| `pcs/beep/mod.rs` | +471 / −76 | See the paragraphs below the table. |
| `pcs/beep/compact_mask.rs` | +7 / −4 | The doc of `LAYOUT_VERSION` (`:20-30`) says it versions the layout of the seeded witness masking, and that an S′ key absorbs its own version in its place. |
| `proof/keygen.rs` | +64 / −13 | The prefix `beep-mask-pallas-compact-s` (`:246`), then nothing, `/<words>` or `/<words>/<blocks>`, then `:` (`structured_suffix`, `:304`). Numbers in plain digits, without a sign or a leading zero; this keeps the numbers plain and does not make a key's ladder unique (`-s:` and `-s/2048:` name one key). The structured constructor's refusal is the key-generation error (`:285`). |
| `proof/mod.rs` | +16 / −1 | `OpeningProfile::ladder` documents the three forms, that S′ is for a second fold of three variables (`recursive_k` = 3), and that key generation refuses any other (`:51-63`). The circuit transcript absorbs the frame through `Policy::absorb_frame` (`:239`). |
| `proof/proof_encoding.rs` | +13 / −2 | The seed is written if there is one (`:18`) and read only if `key.beep.has_mixer_seed()` (`:38`): an S′ header is 72 bytes, a seeded one 104. |
| `lowmem/mod.rs` | +7 | `HinokiKey::into_device` asserts that the key has a masking seed (`:441-447`). |
| `error.rs` | +5 / −6 | `PublicAbort::PublicCheck` documented as the structured placement's check (`:31-35`); message "the public check of the structured mask placement failed" (`:44`). |
| `pcs/mod.rs` | +12 / −2 | `CommittedWitness::mixer_seed: Option<Seed>` (`:248`), the masking seed. `Opening::exchange`, which starts the reduction and the ring-switch transcripts, absorbs the policy's frame through `Policy::absorb_frame` (`:340`). The test-only `Opening::first_reduction_field` (`:353-360`). |
| `proof/tests/mod.rs` | +173 | Key-level tests (§2). |
| `proof/tests/binary_circuit.rs` | +1 / −1 | Reads the seed of a seeded key. |
| `crates/orchard/…/ironwood_join_split/testing.rs` | +29 | `recovery_proves_with_the_structured_mask_placement` (`:304`): the N=2 relation under `beep-mask-pallas-compact-s:6-8~14-10` proves and verifies, has the packed words of the pinned seeded key, a different digest, and each key rejects the other's proof. |
| `crates/hinoki/docs/piop.md` | +36 | Section "The structured placement (experimental)" (`:550-584`): the ladder prefix, frame byte 2, the S′ head with its own provisional version, `E` after the frame in the circuit, reduction and ring-switch transcripts, `E` and the version in the key digest, the 72-byte header without a seed, the prover-only check, no device form. |

Total 3,273 insertions and 105 deletions, of which about 1,750 lines are tests.

**`pcs/beep/mod.rs`** [read]:

* **Placement.** `enum Placement { Seeded, Structured(Blocks) }` (`:59-65`) is a field of
  `Policy` (`:93`), beside its `transcripts`.
* **Constructors.** `Policy::new` (`:234-262`) is the seeded constructor; it alone applies the size
  rule of the seeded witness masking `⌈log₂(a + PAD_WORDS)⌉` and its budget checks (hidden pads per
  lane, `view_count ≤ PAD_WORDS`). The range and security checks are in a private `checked`
  (`:370-414`), which both constructors call, with `3..=MAX_SECOND_FOLD_LOG` for the second fold.
  `Policy::new_structured(…, region: Option<usize>, floor: usize) -> Result<Self, &'static str>`
  (`:275-366`):
  1. checks the second fold's range, then `check_lanes` (`:293`), before anything else and on
     both paths, so a wide-fold policy (16 lanes at the second fold) is refused whether or not the
     ladder names a region;
  2. sizes the message from the occupied words, `packed_log ≥ ⌈log₂ E⌉` (`:308`), and reads no
     `PAD_WORDS`;
  3. takes an explicit region in words, which must be whole blocks in 16..=31, or else the least
     `R` from 16 whose home blocks hold every copied pad, each `R` tried with its own counts
     (`:320-340`);
  4. checks the member with `for_key` (`:342`), then `assemble`s the policy with the real blocks
     (`:344-351`), so the frame and the transcripts come from them, and refuses the key if its
     counts differ from the checked ones (`:355-357`);
  5. refuses a key with more disclosed values than pads, `view_count > pads` (`:358-364`), the
     budget of the seeded witness masking with S′'s own pads. Every member of the family meets it
     with a wide margin (1,039–1,367 disclosed values against 1,672–2,079 pads, §4.4).
* **Occupied words.** `occupied_words()` (`:560-567`) is the seeded layout's `message_end()` or
  `128 F′`; `final_message_words` and `code_dimension` read it (`:569-577`). `counts()`
  (`:456`) gives the queries, DEEP counts and pins as `prove_or_verify` derives them.
* **Frame.** `opening_frame` (`:803-834`) sets byte 2 to `4 | (R − 16) << 3 | 0x80` for S′
  (`STRUCTURED_FLAG`, `:37`); a seeded frame is unchanged.
* **Transcript heads.** `assemble` (`:419-452`) builds a `Head` (`:166-177`) and
  `PolicyTranscripts::new` (`:179-196`) absorbs, under each of the two domains
  `"Halo2 BEEP witness binding v1"` and `"Halo2 BEEP opening v1"` (`:40-41`): the 6-byte frame,
  then the layout version of the key's placement, the pad item and `data_words`, each a `u64`
  in little-endian order, and for S′ the occupied words `E` as a fourth `u64`. The version is
  `compact_mask::LAYOUT_VERSION` (`compact_mask.rs:30`) for a seeded key and
  `placement_s::LAYOUT_VERSION` (`placement_s.rs:64`) for S′, both 1 and provisional; the pad
  item is `PAD_WORDS` (3,072) for a seeded key and the region `128·R` for S′ (`:429-442`).
  `PolicyTranscripts::begin` (`:200-207`) clones a head and absorbs the root, then the seed if
  there is one: an S′ key absorbs the root alone. `opening_transcript` and `binding_points`
  (`:703-709`) start from it. A seeded key's heads are those of `316c2238`.
* **Key digest.** `update_key_digest` (`:660-679`) absorbs the frame and `data_words`, then, for
  S′ keys only, `E` as a `u64` (`absorb_structured_end`, `:685-689`) and S′'s layout version as
  a `u64` (`:668-673`), then upstream's constants and slacks. A seeded key's digest absorbs
  neither a version nor the pad item, as upstream, and is unchanged. An S′ key's region is bound
  through the frame bits and `E`, its rule through its version.
* **Transcripts above BEEP.** `absorb_frame` (`:691-700`) absorbs the frame and then, for S′
  keys only, `E` as a `u64` (through `absorb_structured_end`). The circuit transcript
  (`proof/mod.rs:239`) and `Opening::exchange` (`pcs/mod.rs:340`), which starts both the
  reduction and the ring-switch transcripts, call it where they absorbed the frame. The circuit
  transcript absorbs the domain, the key digest, the rows and the instance, then the root, then
  the frame (and `E`), a tag and the binding (`proof/mod.rs:226-243`); an exchange absorbs the
  context, the root, the binding, the shape's frame, then the policy's frame (and `E`) and its
  tags (`pcs/mod.rs:333-351`). So `E` comes after the root in both. With a floor `E` is a
  parameter of the key that the frame does not carry, and two keys that differ in it alone draw
  different challenges. A seeded key absorbs the frame alone, as at `316c2238`.
* **Device keys.** `StoredPolicy` (`:97-144`, under the device features) is the bytes of a
  device key's policy: `packed_log`, `levels`, `query_work`, `slack_logs`, `data_words`, and no
  placement. `From<StoredPolicy>` assembles a seeded policy (`:111-122`), so a seeded device
  key's bytes are unchanged and any policy read from them is seeded. `From<Policy> for
  StoredPolicy` asserts that the policy is seeded (`:125-144`), so storing an S′ policy panics
  instead of reading back as another, seeded key. `into_device` panics on an S′ key
  (`lowmem/mod.rs:441-447`).
* **Masking and weights.** `Binding::mixer_seed`, the masking seed, is an `Option`;
  `prepare_message` (`:625-635`) and `physical_weights` (`:640-648`) dispatch on the placement, and
  a binding of the other placement has no weights. `bind` keeps upstream's `opt_f` path.
* **Check.** The transcript records a tape (points, coins, positions, the level-1 weights from
  the prover's dense weights, `:1597-1602`) when the key has a check; `beep::prove` runs the
  check and returns `ProveError::Retryable(PublicAbort::PublicCheck)` when it fails
  (`:1901-1916`). The verifier does not run it.

**Differences from the plan of the note's §8.**

* The floor is not in the frame: it changes `F′` and therefore `E`, which the digest, both BEEP
  transcript heads, the circuit transcript and the two exchanges absorb for S′ keys. Two S′ keys
  that differ only in their floor have the same frame and different digests, binding points,
  first circuit challenges and first reduction fields (tested).
* S′ has a layout version of its own, which the note did not plan (`s-3072.md` §7 recommended
  that the version tell the placements apart). The frame keeps the flag and the region bits.
* The region rule does not compute the counts once at `R = 16` and recompute once (§2.1): it
  tries each `R` from 16 with its own counts and takes the first whose home blocks hold the
  copied pads. The result is the same at the five keys; the loop does not rely on the counts
  being monotone in `E`.
* Inside `new_structured` the policy is first built with a provisional placement that holds only
  the occupied words (`cube = lane_end = 0`), because the counts read only `E`. The constructor
  then assembles the policy with the real blocks, recomputes the counts and refuses the key if
  they differ from the checked ones, so a later change that made the counts read the blocks would
  refuse keys rather than build unchecked ones. Nothing outside the constructor sees the
  provisional value.
* The BEEP transcripts absorb `E` and the region once, at key generation, not per proof: the
  note's per-proof binding is upstream's `316c2238` head with the S′ items. The circuit
  transcript and the exchanges also absorb `E`, after the frame, which the note did not plan.

## 2. Tests

All in the commit; none ignored unless said.

**Placement** (`placement_s.rs`): `the_family_has_the_members_of_the_design` (the five members at
their counts, including N=5 refused at region 16 with 990 copied pads for 960 slots, and the key
switch refused without a floor (R1) and at floor 49 (R1c));
`a_key_outside_the_family_is_refused_by_name`;
`every_pad_has_its_own_home_and_cancels_from_the_opening`; `the_masked_message_opens_to_the_data`.

**Policy and opening** (`structured_tests.rs`):

* `the_circuits_openings_are_the_members_of_the_family` (`:121`): the members, counts, disclosed
  values, occupied words and frames of the five keys from `Policy::new_structured` at their data
  words. The size rule at the edge of S′'s fit with its 2,048-word region: 63,488 = `2^16 − 2,048`
  data words stay at `2^16`, one more goes to `2^17` (`:189-194`). (The seeded key's fit at 3,072
  pads is 62,464 [derived, `compact_mask.rs:65`].) N=5 refused at region 2,048 (G2) and the explicit
  2,176 equal to the rule; region 2,560 at N=2 gives (8, 12, 80, 262); regions of 2,000, 1,920 and
  4,096 words refused; a key without room refused (R1); the key switch without a floor (R1), at
  floor 49 (R1c), at work 0 with floor 59 (R1c); a floor below the occupied words changes nothing;
  sixteen lanes at the second fold refused by the lane condition, with a region by the rule and with
  a named one; a second fold out of range refused as invalid.
* `a_seeded_policy_is_what_it_was_and_differs_from_a_structured_one` (`:258`): the seeded frames are
  upstream's bytes and S′ frames differ in byte 2 alone; at N=2 S′ occupies 33,024 words against the
  seeded key's 34,048, with 8 final words and 8 disclosed values less and equal counts; the named
  `-s/3072` key has the seeded key's occupied words, disclosed values, counts and frame but for byte
  2 (`0x80 | 8 << 3 | 4`), and another digest; N=5 occupies 71,552 = 72,448 − 7·128 words, byte 2
  `0x8c`; two regions give two keys; two S′ key switch keys at floors 59 and 60, with one frame,
  have different digests and different binding points.
* `a_structured_opening_verifies_without_a_seed` (`:342`): the tail past `E` is zero, the proof
  verifies without a seed, tampered bytes and a wrong target are rejected.
* `both_structured_transcripts_absorb_the_region_and_the_occupied_words_then_the_root` (`:374`):
  at the key switch (2,048 / 3,692 / 7,552) and at N=5 (2,176 / 69,332 / 71,552), the binding
  points and the first opening challenge equal those of a transcript built by hand from
  `frame ‖ placement_s::LAYOUT_VERSION ‖ 128·R ‖ data_words ‖ E ‖ root`.
* `a_structured_key_digest_absorbs_the_occupied_words_and_the_version_of_its_rule` (`:410`): at
  the key switch and at N=5 the S′ key digest equals one built by hand from
  `frame ‖ data_words ‖ E ‖ placement_s::LAYOUT_VERSION` and the constants and slacks; the
  seeded N=5 digest equals one without `E` and the version.
* `the_transcripts_above_the_opening_absorb_a_structured_keys_occupied_words` (`:440`):
  `absorb_frame` gives `frame ‖ E` at the key switch floors 59 and 60 (one frame, two `E`, two
  fields) and the frame alone for a seeded key.
* `a_structured_policy_is_not_stored` (`:471`, device features, `should_panic`): storing an S′
  policy panics.
* **`openings_of_the_two_placements_reject_each_other`, the decisive case** (`:483`): a seeded
  key and an S′ key `-s/3072` with 4,576 data words at `2^13`, **equal occupied words**
  (`E` = 7,680) and an equal pad item (3,072), whose frames differ only in byte 2 (`0xc4` against
  `0x04`). Each accepts the other's proof length, and each rejects the other's proof, also with
  the binding fitted to its own placement (seed stripped, or a seed added). A policy assembled
  from the S′ key's parameters with `Placement::Seeded` has the seeded frame and other binding
  points.
* `a_failed_public_check_is_a_retryable_error_of_the_prover_alone` (`:555`): with the zero-coin
  rule switched off, a zero first fold challenge fails the check, the prover returns
  `Retryable(PublicCheck)` and the verifier accepts the same transcript; with the rule on, the
  prover returns `Retryable(ZeroCoin)` first; the next attempt succeeds.
* `structured_openings_verify_at_the_sizes_of_the_recovery_circuit` (release only).
* `the_pads_cover_an_opening_of_the_key_switch_size` (release only): one key switch opening,
  1,274 fields, rank 1,269.
* Ignored: `the_pads_cover_every_honest_opening_that_passes_the_check` (M1),
  `measure_the_public_check` (M2, M3).

**Public check** (`public_check.rs`), the forced-tape tests of the old S with their tapes at the
S′ counts: `a_generic_opening_passes_and_a_short_tape_is_no_opening`,
`a_low_pair_of_positions_passes_only_the_pruned_check`, `dependent_points_and_zero_directions_fail`,
`a_fold_that_sends_a_deep_point_to_zero_fails`, `positions_that_carry_too_many_singles_fail`,
`two_vectors_in_the_weights_fail_the_rank_of_the_last_fold`,
`reciprocal_binding_points_fail_the_rank_of_the_links`,
`a_deep_point_of_the_last_fold_at_a_batched_vector_fails`. The mutants of `rust-placement-s.md`
§16 were run on these tapes **at `adc8c024`** (release, `pcs::beep::`) and not again; the check's
code at `e4f2aa4c` differs from it only where it collects `NovelBasis::factors` [read]:

| mutant | what it removes | tests that fail |
|---|---|---|
| M1 | step 4, the rank test of each fold | 2 (`two_vectors…`, `reciprocal_binding_points…`) |
| M2 | step 2, the nonzero deltas | 1 (`a_fold_that_sends_a_deep_point_to_zero_fails`) |
| M8 | the rank 3 of the last fold, weakened to "at least 2" | 1 (`two_vectors…`) |
| M9 | the fold's own DEEP points in step 3 | 1 (`a_deep_point_of_the_last_fold…`) |
| M6 | the scalar of the weights in step 4 | 0: equivalent |

**Key level** (`proof/tests/mod.rs`, keys of the `StaticCircuit` from the helper `static_key`,
`:673`):

* `the_structured_placement_has_its_own_keys_and_proofs` (`:692`): four keys of one small
  circuit, seeded `4-7~12-10` and S′ `/2048/59`, `/2560/59`, `/2048/60`; each verifies only its
  own proof (4 × 4); an S′ proof has no seed and re-serializes to its bytes; the refusals of
  `-s:` (R1), `/2048/49` (R1c), `/2000/59` and `/4096/59` (region), and the malformed suffixes
  (`-s2560:`, `-s/:`, `/2048/:`, `/2048/59/1`, `/+2560`, `/02560`, `/2048/059`, `-t:`); and
  `recursive_k: 4` with `-s:` and with `-s/2048/59:`, refused with "placement S needs 16 and 8
  lanes".
* `structured_keys_with_two_floors_draw_different_challenges` (`:783`): `-s/2048/59` and
  `-s/2048/60` have one frame, circuit digest, row count and column count, and for one
  instance, root and binding different first circuit challenges and different first fields of
  the reduction exchange (`Opening::first_reduction_field`).
* `a_structured_key_has_no_device_form` (`:811`, `device-key`, `should_panic`): `into_device`
  refuses an S′ key.
* `a_structured_proof_under_fixed_randomness_is_pinned` (`:823`, `device-key`): the `-s/2048/59`
  key's proof under `with_fixed_randomness` verifies and is pinned, 57,406 bytes and its blake3
  hash, the same in a debug build with `device-key` and a release build with `--all-features`.
  Keys that differ only in `E` also differ in proof length and digest, so a cross-key rejection
  test passes whether or not the head binds `E`; the pin sees every transcript's bytes. An
  intended change to what an S′ transcript absorbs must re-pin it.

**Orchard**: `recovery_proves_with_the_structured_mask_placement` (§1).

**Mutations** [measured]. Each was applied to `e4f2aa4c`, run on the release `--all-features`
hinoki lib suite (308 tests), and reverted:

| mutation | tests that fail |
|---|---|
| drop `E` from the S′ BEEP head | 3, among them the pinned S′ proof |
| `absorb_frame` drops `E` | 3: the policy-level frame test, the two-floors test, the pinned proof |
| drop `E` from the S′ key digest (`absorb_structured_end`, shared with the transcripts above BEEP) | 6 |
| drop the S′ version from the key digest | 1: the digest test |
| `placement_s::LAYOUT_VERSION` 1 → 2 | 1: the pinned proof; every seeded test passes |
| the S′ head absorbs `compact_mask::LAYOUT_VERSION` | 0: both are 1, so the bytes are equal until one moves |
| delete the `into_device` assert | 1: `a_structured_key_has_no_device_form` |
| delete the `StoredPolicy` assert | 1: `a_structured_policy_is_not_stored` |
| delete the view guard of `new_structured` | 0: no key of the family comes near it, and no cheap key breaks it |

## 3. Numbers of the note that change

The note computed its tables from the data words of `8fd5d966`. At `9193b6fe` they are js2
30,916, Orchard 34,525, Sapling 51,931, N=5 69,332, key switch 3,692, the same as at `9e958c4c`
(`key-profiles-3072.md` §2). S′ does not read `PAD_WORDS`, so its policies at these data words do
not depend on the 3,072 pads. The real key generations at `03ca7b02` (M4) and the members test
(also at `e4f2aa4c`) give [measured unless marked]:

| quantity | note | measured |
|---|---|---|
| N=2 `F′`, `E` | 270, 34,560 | **258, 33,024** |
| N=2 code dimensions L0 / L1 | 2,160 / 270 | **2,064 / 258** |
| N=2 queries | 33 / 26 | **32 / 25** |
| N=2 coins (`h0Count`) | 91 | **90** |
| N=2 disclosed values | 1,074 | **1,039** |
| N=2 copied pads `K`, pads | 702, 1,790 | **690, 1,778** |
| N=2 first data word `s = E − a` [derived] | 2,100 | **2,108** |
| Orchard `F′`, `E` | 302, 38,656 | **286, 36,608** |
| Orchard dimensions | 2,416 / 302 | **2,288 / 286** |
| Orchard disclosed values | 1,106 | **1,090** |
| Orchard `K`, pads | 734, 1,822 | **718, 1,806** |
| Orchard `s` [derived] | 2,075 | **2,083** |
| N=5 at region 16: `F′`, `K` | 590, 1,022 of 960 | **558, 990 of 960** (still refused, G2) |
| N=5 (`R` = 17) `F′`, `E` | 591, 75,648 | **559, 71,552** |
| N=5 dimensions | 4,728 / 591 | **4,472 / 559** |
| N=5 disclosed values | 1,399 | **1,367** |
| N=5 `K`, pads | 1,015 of 1,080, 2,111 | **983 of 1,080, 2,079** |
| N=5 `s` [derived] | 2,199 | **2,220** |
| M1 prediction, `rank(A\|W)` / `rank(A·P)` | 1,069 / 1,068 (N=2), 1,101 / 1,100 (Orchard), 1,394 / 1,393 (N=5) | **1,034 / 1,033, 1,085 / 1,084, 1,362 / 1,361** (`V − 5` / `V − 6` with the measured disclosed values) |

[derived] The N=2 margins of §2.3 at 32 / 25 queries: R0 264, 142, 84, 57 of 512, 256, 128, 64;
R1 146, 62 (R1c 78), 37 (R1c 45) of 320, 160, 80. Orchard and N=5 keep their queries, so their
margins are the note's.

Unchanged and confirmed [measured]: Sapling in every column (`F′` 422, `E` 54,016, 36 / 27, 1,281
disclosed values, 854 copied, 1,942 pads, coins 94); Orchard and N=5 queries (33 / 26) and coins
(91, 93); the DEEP counts of all keys; the N=5 region of 2,176 words; the key switch at floor 59
(`F′` 59, `E` 7,552, dimensions 472 / 59, queries 56 / 33, coins 111, 1,274 disclosed values,
`C, H, m₁` = 10, 6, 59, 344 copied, 1,672 pads); the frames of §3. The key switch is refused without
a floor (R1) and at floor 49 (R1c), as §2.3 says.

**A statement of the note that fails at 3,072 pads.** The note's §2.4 says region 2,048 makes S′
and seeded keys share `E`. That holds against a seeded key of 2,048 pads (§8). Against the
seeded key at `9193b6fe` S′ occupies 1,024 words less (896 at N=5); `-s/3072` names the S′ key
that shares the seeded key's `E` (§2).

Literals of the note's §5.3 that follow from these (`laterCount`, `card PadIdx`, `h0ExtraCount`,
`h2Count · 128 F′`, `goodCount`, `coinFreeBadPruned`, the tier-2 bound) were not recomputed here;
they follow from the measured `F′`, queries and DEEP counts of §4.4.

## 4. Measurements

Machine: AMD Ryzen 7 PRO 8840HS, 16 threads; rustc 1.97.1. "Native" is `RUSTFLAGS="-C
target-cpu=native"` (the field multiplication uses `pclmulqdq`); "stock" is `cargo test
--release`. Keys: the policies of the real key generations, which `structured_tests::named`
reproduces from the data words and ladders (`HINOKI_S_KEY` = `js2`, `orchard`, `sapling`, `js5`,
`keyswitch`; the last is `-s/2048/59:4-7~12-10`). M4 printed them from the real key generations
(§4.4) and they agree in every field. §4.1 is at `e4f2aa4c`; §4.2 has runs at both commits;
§4.3 and §4.4 are at `03ca7b02` (the head of this note says what `e4f2aa4c` changes).

### 4.1 M1: the rank test

`the_pads_cover_every_honest_opening_that_passes_the_check`, native, real openings with fresh pads,
at `e4f2aa4c`.
The test builds every field of the view as a row on the whole `2^n`-word message, checks that
it gives the field the prover sent both on the whole message and on the occupied words alone,
then computes `rank(A·P)` and `rank(A|W)` with four random data directions.

| key | openings | passed the check | covered | fields `V` | `rank(A·P)` | `rank(A\|W)` | predicted | median time per opening |
|---|---|---|---|---|---|---|---|---|
| N=2 | 400 | 400 | **400** | 1,039 | 1,033 | 1,034 | 1,034 / 1,033 | 1.0 s |
| Orchard | 400 | 400 | **400** | 1,090 | 1,084 | 1,085 | 1,085 / 1,084 | 1.1 s |
| Sapling | 400 | 400 | **400** | 1,281 | 1,275 | 1,276 | 1,276 / 1,275 | 1.5 s |
| N=5 | 400 | 400 | **400** | 1,367 | 1,361 | 1,362 | 1,362 / 1,361 | 1.9 s |
| key switch, floor 59 | 400 | 400 | **400** | 1,274 | 1,268 | 1,269 | 1,269 / 1,268 | 1.2 s |

The same run at `03ca7b02` (400 openings per key) gave the same counts and ranks.

**No refutation.** The ranks are the same in every opening of a key, and equal the note's
prediction `rank(A|W) = V − 5` once `V` is the measured view count (§3). The five fields of the
view more than its rank are relations among the sent fields that hold for every message. In
every opening each field of the view equals the prover's on the whole message and on the
occupied words alone, and the tail of the message is zero.

The test is on honest openings only, and no honest opening failed the check, so the direction
"check fails" is sampled only by the forced tapes of `public_check.rs` (§2) and the random tapes
of M2.

### 4.2 M2: the rejection rate of the check

`measure_the_public_check` and the rank test, native build. A real opening is a whole run of the
prover's `prove_or_verify` with a tape, on a fresh commitment with fresh pads; a random tape has
uniform binding points, evaluation points, coins and distinct positions, and the weights that
follow from them for one fixed claim (the law of an honest tape when the hash is a random
oracle, without the grinding). The bound is the one-sided 95% bound (`3/n` for a count of zero).

At `03ca7b02`:

| key | real openings checked | failed | random tapes | failed | 95% bound from the tapes | time of the tapes (16 threads) |
|---|---|---|---|---|---|---|
| N=2 | 1,602 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 202 s |
| Orchard | 1,602 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 207 s |
| Sapling | 1,602 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 218 s |
| N=5 | 1,602 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 318 s |
| key switch, floor 59 | 1,602 | 0 | 100,000 | **1** | `4.7 · 10⁻⁵` | 173 s |

The real openings per key are the 400 of M1, the 1,000 of the M2 run and the 101 + 101 of M3.

At `e4f2aa4c`, at the key switch (floor 59) only: 1,000 real openings, 0 failed; **100,000 random
tapes, 0 failed** (95% bound `3.0 · 10⁻⁵`), 218 s. The Recovery keys were not re-run.

**The key switch failure.** The test prints the failed tape's positions; its level-1 positions
begin `2, 3, 73, …` (33 of 8,192). An experiment of the measurement scripts (not in this
repository) kept some of the failed tape's positions and redrew every other field at random
(points, coins, binding points and the rest of the positions), 2,000 times per row [measured]:

| level-0 positions | level-1 positions | failed |
|---|---|---|
| failed tape's | failed tape's | 2,000 of 2,000 |
| failed tape's | random | 0 |
| random | failed tape's | about 9.5% |
| failed tape's | failed tape's, with {2, 3} replaced by {6000, 6100} | 0 |
| failed tape's | failed tape's, with {2, 3} replaced by {6002, 6003} | 0 |
| random | random, with the pair {2, 3} inserted | 10% |

* The failure is a function of the opened positions alone. It needs the low pair {2, 3} at
  level 1, together with about one draw in ten of the level-0 positions.
* [derived] The pair {2, 3} is among 33 positions of 8,192 with probability
  `C(33, 2) / C(8192, 2) ≈ 1.6 · 10⁻⁵`; times about 0.1, the rate from this pair is about
  `1.6 · 10⁻⁶` per opening. Whether other low pairs add to that rate is not measured.
* The same S′ key switch policy gave 0 failures in 100,000 tapes at 2,048 pads (`adc8c024`) and
  0 in 100,000 at `e4f2aa4c`, whose BEEP bytes are those of `03ca7b02`. Pooled over the three
  runs, 1 in 300,000, 95% bound `1.6 · 10⁻⁵` [derived]. At the rate of about `1.6 · 10⁻⁶` from
  the pair {2, 3}, the expected count in 300,000 tapes is about 0.5, so one failure is what that
  rate predicts; the counts alone do not tell a rate of `10⁻⁶` from one of `10⁻⁵`.
* This is the key switch member, whose R1c margin is tight (59 of 59). A failure is a retryable
  abort (`PublicAbort::PublicCheck`): the prover discards the opening and tries again. It is not
  a coverage failure, and no real opening failed.

### 4.3 M3: the cost of the check

`measure_the_public_check` at `03ca7b02`, 101 real openings per key, median (least, most) in
ms, run one key after the other with no other job of this work running. The time of the check
includes the two binding points and `NovelBasis::new`; "opening" is the median of the BEEP
opening before it, with its grinding, without the commitment or the rest of the proof. The check
runs on one thread. The ratio is [derived] from the medians.

Native build:

| key | `n` | check | opening | check / opening |
|---|---|---|---|---|
| N=2 | 16 | **7.01** (5.98, 8.71) | 33.3 | 21% |
| Orchard | 16 | 7.31 (7.07, 8.73) | 33.6 | 22% |
| Sapling | 16 | 8.03 (7.69, 10.27) | 34.4 | 23% |
| N=5 | 17 | **7.53** (7.18, 8.63) | 61.4 | 12% |
| key switch, floor 59 | 13 | **9.71** (9.06, 11.48) | 5.0 | 1.9 times |

Stock build:

| key | `n` | check | opening | check / opening |
|---|---|---|---|---|
| N=2 | 16 | **37.6** (37.3, 39.9) | 133.9 | 28% |
| Orchard | 16 | 39.0 (38.8, 41.4) | 134.4 | 29% |
| Sapling | 16 | 42.6 (42.0, 44.8) | 137.5 | 31% |
| N=5 | 17 | **40.6** (40.4, 42.4) | 263.5 | 15% |
| key switch, floor 59 | 13 | **59.6** (59.0, 61.5) | 19.0 | 3.1 times |

The 1,000-opening runs of M2 (native) at `03ca7b02` agree: 7.11, 7.47, 8.02, 7.50 and
9.71 ms. At the key switch the check costs more than the opening. M3 was not re-run at
`e4f2aa4c`; there the key switch's 1,000-opening M2 run gave a check median of 11.96 ms (10.44,
51.34) and an opening median of 6.1 ms.

### 4.4 M4: the S′ keys against the seeded keys, from the real key generations

A probe (not in this repository) printed the policy at key generation and the proof lengths, in
the five tests of `key-profiles-tz.md` §7, on a `git archive` of `03ca7b02`: once with the four
Recovery ladders switched to `beep-mask-pallas-compact-s:6-8~14-10` and the key switch to
`beep-mask-pallas-compact-s/2048/59:4-7~12-10`, once with the production ladders. The S′ run
bypassed the pinned-digest checks of the N=2, N=5 and key switch keys; the production-ladder run
passed them unmodified. All ten test runs passed, and every proof had `accepts_proof_len` true.

| | N=2 | Orchard | Sapling | N=5 | key switch (floor 59) |
|---|---|---|---|---|---|
| data words, `n` | 30,916, 16 | 34,525, 16 | 51,931, 16 | 69,332, 17 | 3,692, 13 |
| S′ region (words), `R` | 2,048, 16 | 2,048, 16 | 2,048, 16 | 2,176, 17 | 2,048, 16 |
| S′ `C, H, m₁` | 8, 8, 80 | 8, 8, 80 | 8, 8, 80 | 8, 9, 80 | 10, 6, 59 |
| S′ copied pads `K` = lane-pad + block-pad [derived] | 690 = 512 + 178 | 718 = 512 + 206 | 854 = 512 + 342 | 983 = 504 + 479 | 344 = 344 + 0 |
| S′ home slots `120 H` [derived] | 960 | 960 | 960 | 1,080 | 720 |
| S′ pads `128 C + 8 H + K` | 1,778 | 1,806 | 1,942 | 2,079 | 1,672 |
| occupied words `E`, S′ (seeded) | 33,024 (34,048) | 36,608 (37,632) | 54,016 (55,040) | 71,552 (72,448) | 7,552 (6,784) |
| final words `F′`, S′ (seeded) | 258 (266) | 286 (294) | 422 (430) | 559 (566) | 59 (53) |
| code dimensions L0 / L1, S′ (seeded) | 2,064 / 258 (2,128 / 266) | 2,288 / 286 (2,352 / 294) | 3,376 / 422 (3,440 / 430) | 4,472 / 559 (4,528 / 566) | 472 / 59 (424 / 53) |
| queries, S′ (seeded) | 32 / 25 (same) | 33 / 26 (same) | 36 / **27** (36 / 28) | 33 / 26 (same) | 56 / 33 (54 / 32) |
| DEEP points per fold, both | 6,6,6,5 / 5,5,5 | 6,6,6,5 / 5,5,5 | 6,6,6,5 / 5,5,5 | 6,6,6,6 / 6,5,5 | 5,5,5,5 / 5,5,5 |
| coins, S′ (seeded) | 90 (same) | 91 (same) | 94 (same) | 93 (same) | 111 (109) |
| disclosed values `V`, S′ (seeded) | 1,039 (1,047) | 1,090 (1,098) | 1,281 (1,296) | 1,367 (1,374) | 1,274 (1,229) |
| frame, S′ | `f0 12 84 76 03 38` | `f0 12 84 76 03 38` | `f0 12 84 76 03 38` | `f1 12 8c 76 03 38` | `ed 0d 84 54 03 37` |
| frame, seeded | `f0 12 04 76 03 38` | same | same | `f1 12 04 76 03 38` | `ed 0d 04 54 03 37` |
| fixed bytes of the opening, S′ (seeded) [derived] | 18,592 (18,720) | 19,472 (19,600) | 22,656 (22,928) | 23,904 (24,016) | 23,376 (22,560) |
| fixed-byte saving of S′ [derived] | 128 | 128 | 272 | 112 | −816 |
| opening bytes (siblings), S′ | 40,128 (673) | 41,424 (686) | 46,368 (741) | 48,000 (753) | 42,640, 42,384, 42,064 |
| opening bytes (siblings), seeded | 40,096 (668) | 42,448 (714) | 46,512 (737) | 47,984 (749) | 40,416, 41,184, 40,672 |
| whole proof bytes, S′ / seeded | — | 62,624 / 63,680 | 67,702 / 67,878 | — | 58,982, 58,726, 58,406 / 56,790, 57,558, 57,046 |

* The copied pads split as `8 (m₁ − R)` lane-pad copies and `F′ − m₁` block-pad copies
  [derived from the measured blocks].
* "Fixed bytes" is the part of the opening that `accepts_proof_len` fixes [derived from the
  measured counts: `(V − 2) · 16 + 2 · (7 + 2) · 8 + 32 + (q₀ + q₁) · 32`]; the rest is the
  multiproof siblings, 32 bytes each, which vary from proof to proof. So the difference of single
  opening lengths mixes the placement's fixed saving with the siblings of the drawn positions. At
  Sapling the fixed saving is 272 bytes; the one measured pair saved 144 bytes in the opening
  (741 against 737 siblings), which one pair cannot separate.
* The whole proof is the opening plus a header and the rest of the proof. In every serialized
  pair the remainder is 32 bytes smaller for S′, the header without the masking seed: 21,200
  against 21,232 at Orchard, 21,334 against 21,366 at Sapling, 16,342 against 16,374 at the key
  switch. The N=2 and N=5 tests do not serialize their proofs.
* Every S′ and seeded number of this table except the opening and proof bytes equals the
  prediction of `s-3072.md` §2–§5.

### 4.5 M5 (at 2,048 pads): the rank test at upstream's seeded key switch

Measured at `adc8c024` on `9e958c4c`, and not re-run. A test (not in this repository) ran the
rank test of `structured_tests` on upstream's seeded key switch policy at `9e958c4c`
(`4-7~12-10`, `n` = 13, 3,692 data words, `E` = 5,760, `F′` = 45), with the seeded weights and the
pads of the witness masking: its `PAD_WORDS` pad anchors (2,048 at `9e958c4c`), and at each word
the pad that the masking adds with its scale. Native build, 400 openings:

| openings | fields `V` | `rank(A·P)` / `rank(A\|W)` | covered |
|---|---|---|---|
| 399 | 1,182 | 1,176 / 1,177 | 399 |
| 1 | 1,182 | 1,175 / 1,176 | 1 |

All 400 were covered. The first round of level 1, which at `F′ = 45` has more functionals than
dimensions (190 in 180; note §2.3), showed as dependence among the sent fields, not as a leak.

At 3,072 pads the seeded key switch occupies 53 blocks, and its first level-1 round has 196
functionals in 212 dimensions [derived, `s-3072.md` §5]: it is not overfull, so the premise of M5
does not apply to the seeded key at `9193b6fe`.

## 5. Build and test results

At `e4f2aa4c`, each heavy build or run under `systemd-run --user --scope -q -p MemoryMax=12G`,
every cargo command with `--locked` [measured]:

| command | result |
|---|---|
| `cargo +nightly fmt --all -- --check` | clean |
| hinoki clippy as CI runs it (the features of `supported_features.py`, `--all-targets --no-deps -- -D warnings`), with 1.97.1 (the pinned toolchain) and with `+stable` | clean |
| orchard clippy as CI runs it (all supported features, `-D warnings`), 1.97.1 and `+stable` | clean |
| `cargo test -p zakura-hinoki` (debug) | lib 280 passed, 0 failed, 5 ignored; `tests/opening.rs` 1 passed |
| `cargo test -p zakura-hinoki --all-features` (debug) | lib 307 passed, 0 failed, 5 ignored; `tests/device_key.rs` and `tests/opening.rs` 1 + 1 passed |
| `cargo test --release -p zakura-hinoki --lib pcs::beep::` | 48 passed, 0 failed, 2 ignored |
| `cargo test --release -p zakura-hinoki --lib structured_tests` | 10 passed, 0 failed, 2 ignored (M1, M2) |
| `cargo test --release -p zakura-orchard --features recovery-circuit,test-rigidity,test-device-key --lib recovery::` | 168 passed, 0 failed, 1 ignored (upstream's payment benchmark) |
| `cargo test --release -p zakura-orchard --features key-switch-device --test key_switch_device` | 1 passed |
| `cargo test --release -p zakura-orchard --features recovery-circuit --test join_split` | 3 passed |
| `cargo test --no-fail-fast -p zakura-primitives --features recovery-verification` | 4 failed (below) |
| `git diff --stat 316c2238 e4f2aa4c -- ':!*.rs' ':!crates/hinoki/docs/piop.md'` | empty |

The five ignored tests of the debug runs: M1, M2, the two release-only S′ tests, and upstream's
`transcript::tests::time_opening_work`. The pinned and stored tests that passed include
`keys_match_the_pinned_digests`, `recovery_circuit_and_verifying_key_are_pinned`, both
`key_matches_the_pinned_digest` (key switch authorization and validity),
`stored_join_split_proof_verifies` and hinoki's three `known_answers`: seeded digests, transcripts
and proofs are those of `316c2238`. A probe of seeded policies (frame, key digest, binding points,
first opening field, query counts, disclosed values, final words, proof length) over 28,224
parameter tuples printed the same bytes at `e4f2aa4c` as at `316c2238`.

**The four `zakura-primitives` failures.** In the lib,
`transaction::v7::tests::recovery::signed_recovery_proofs_verify_with_variant_one`,
`…::proof_binding::closed_pool_proofs_bind_every_part_of_their_statement` and
`…::proof_binding::signed_transactions_verify_only_as_what_they_are`; in
`tests/recovery_verification.rs`, `standalone_payments_require_the_matching_verifier_and_intact_proof`.
They verify the proofs of the signed V7 vectors, which were made with the BEEP transcript order
before `316c2238` and can be regenerated only in zakura-chain. The same four fail at `316c2238`
(run separately, from a `git archive`), so `e4f2aa4c` adds none.

## 6. To reproduce

`<common>` is a checkout of `common` at `e4f2aa4c` (the commands are the same at `03ca7b02`).

```sh
cd <common>
# the checks of §5
cargo +nightly fmt --all -- --check
cargo test --locked -p zakura-hinoki
cargo test --locked --release -p zakura-orchard \
  --features recovery-circuit,test-rigidity,test-device-key --lib recovery::

# M1, M2, M3 (native); for the stock rows of M3 drop RUSTFLAGS and CARGO_TARGET_DIR
export RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR=target/native
for key in js2 orchard sapling js5 keyswitch; do
  HINOKI_S_KEY=$key HINOKI_S_DRAWS=400 cargo test --locked --release -p zakura-hinoki --lib -- \
    --ignored --nocapture --exact \
    pcs::beep::structured_tests::the_pads_cover_every_honest_opening_that_passes_the_check
  HINOKI_S_KEY=$key HINOKI_S_PROOFS=1000 HINOKI_S_TAPES=100000 cargo test --locked --release \
    -p zakura-hinoki --lib -- --ignored --nocapture --exact \
    pcs::beep::structured_tests::measure_the_public_check
  # M3: HINOKI_S_PROOFS=101 HINOKI_S_TAPES=0, the same test, with and without the native flags
done
```

Each run was wrapped in `systemd-run --user --scope -q -p MemoryMax=12G`. The rank test needs
about 1 to 1.7 s per opening natively. The measurement scripts (not in this repository) run these
loops, summarize the logs and hold the forced-positions experiment of §4.2.

M4: add to `Policy` a method that prints `data_words`, `packed_log`, `occupied_words()`,
`final_message_words()`, the two code dimensions, `counts()`, `view_count()`, `frame()` and the
blocks; call it from `HinokiKey`'s policy construction in `proof/keygen.rs` for both the seeded
and the structured constructor; print the opening length with `accepts_proof_len` at the end of
`beep::prove` and the length in `to_bytes`; switch the ladders of
`crates/orchard/…/ironwood_join_split/proof/mod.rs` (`PROFILE`) and
`crates/orchard/…/key_switch/authorization.rs` (`PROFILE`) as in §4.4 and let the two
pinned-digest checks pass; then run the five tests of `key-profiles-tz.md` §7 with
`--features recovery-circuit,test-rigidity`. Build the S′ and the production-ladder variants
from separate source trees or touch the sources between them, so that Cargo does not reuse the
other variant's binary. M5 (at 2,048 pads): a test that runs the rank test of `structured_tests`
with a seeded key switch policy, the seeded weights (`physical_weights(…, Some(seed))`) and the
pads of the witness masking (pad anchors `0..PAD_WORDS`, and at each word the masking visits, the
pad it adds with its scale).

## 7. For the reviewer

* **How the two placements reject each other.** Four things separate them, and the decisive
  test has them all at equal `E` and an equal pad item: the frame (byte 2, flag and region bits),
  which both BEEP transcript heads, the circuit transcript (`proof/mod.rs:239`) and the exchanges
  (`pcs/mod.rs:338-340`) absorb; `E`, which an S′ key alone absorbs, in its key digest, as the
  last item of its BEEP heads and after the frame in its circuit transcript and exchanges; the
  seed, which a seeded proof absorbs after the root and an S′ proof lacks; and the parse of the
  header (the seed is read only for a seeded key). The layout versions of the two placements
  are separate constants but both 1 today, so their bytes do not yet tell the heads apart.
  Inside `beep::prove_or_verify`, `physical_weights` returns no weights when the binding has a
  seed and the key has none, or the reverse.
* **Each placement has its own layout version.** A seeded key's BEEP heads absorb
  `compact_mask::LAYOUT_VERSION`, whose doc says it versions the layout of the seeded witness
  masking (`compact_mask.rs:20-30`). An S′ key's heads absorb `placement_s::LAYOUT_VERSION`
  (`placement_s.rs:52-64`), which versions S′'s rule, and its key digest absorbs it after `E`, so a
  change of the rule moves S′ keys and no seeded key. Both are 1 and provisional; a mutation that
  puts the seeded constant in the S′ head is caught by no test until one moves (§2). A seeded key
  digest binds neither version nor the pad count, as upstream. The frame keeps the flag and the
  region bits, which `s-3072.md` §7 calls redundant once the region is absorbed as a number.
* **The floor is not in the frame.** It is bound through `E`, in the key digest, the BEEP heads,
  the circuit transcript and the exchanges. A reviewer may prefer it in the frame; byte 4 bits
  3–7 are free (note §3).
* **The key switch at floor 59 is tight in R1c** (59 of 59 at the last round of level 1); floor
  60 passes too (the key-level test builds it). Floor 59 is what the Lean's `CheckRoomHalf` needs
  (note §2.3). No production key uses it. It is also the only key at which the check has failed
  on a random tape (M2, §4.2): 1 in 100,000 at `03ca7b02`, 0 in 100,000 at `e4f2aa4c`, a
  retryable abort.
* **The provisional placement** in `new_structured` (§1): the counts are taken from a policy
  whose placement holds only the occupied words. `counts()` reads nothing else; the constructor
  re-assembles the policy with the real blocks, recomputes the counts and refuses the key if they
  differ.
* **Aliases.** `-s:` and `-s/2048:` give the same S′ key at the three `2^16` keys (same frame,
  same `E`); `-s:` and `-s/2176:` at N=5. The region is a property of the key, and the suffix only
  names it. These S′ keys do not share `E` with the seeded key: at 3,072 pads S′ has 8 final words
  less (7 at N=5). `-s/3072` names the S′ key with the seeded key's `E`. The parser's refusal of
  `+` and of leading zeros keeps the numbers plain; it does not claim one spelling per key.
* **The region rule does not read `PAD_WORDS`.** A change of the pad count of the seeded witness
  masking changes no S′ key, and the fit of S′ at `2^16` is 63,488 data words against the seeded
  key's 62,464.
* **The check is the prover's.** The verifier does not run it; a prover that skips it loses only
  its own hiding. It is a retryable abort.
* **`into_device` panics** on an S′ key (an `assert!`), since it returns the device key, not a
  `Result`. `StoredPolicy` has no field for the placement, so a device key is seeded by
  construction, and storing an S′ policy panics too. A test catches the removal of each assert.
* **The view guard of `new_structured`** (`view_count ≤` pads) is not exercised: no key of the
  family comes near it, and deleting it fails no test (§2).
* **The pinned S′ proof** (§2) is the one end-to-end check of the bytes an S′ key absorbs; an
  intended change to them must re-pin it.
* **Wide folds.** The Bonsai payments and the key switch validity proof use upstream's
  `WIDE_FOLD_PROFILE` (`recursive_k = 4`, 16 lanes at the second fold). S′'s family is for 16 × 8
  lanes, and `new_structured` refuses such a key before it looks at the region.
* **Test-only cost.** The tape records the sent fields (`views`) only under `cfg(test)`; in a
  normal build the tape holds the points, coins, positions and the level-1 weights of an S′ key,
  and nothing for a seeded key.
* **What M1 does not show**: no honest opening failed the check, so the direction "check fails"
  is covered only by the forced tapes of `public_check.rs` and the random tapes of M2; the rank
  test is on honest openings only.

## 8. At 2,048 pads: `adc8c024` against `e4f2aa4c`

A comparison, for readers of earlier copies of this note. `adc8c024` is S′ on `9e958c4c`, whose
compact mask has 2,048 pads; `e4f2aa4c` carries its code onto `316c2238`.

* **The S′ policies are equal.** Same data words, same region rule, same members, `E`, `F′`,
  queries, DEEP counts, coins, disclosed values, pads and frames at all five keys; M1 gives the same
  ranks.
* **The seeded keys differ.** At 2,048 pads an S′ key with region 2,048 and the seeded key of the
  same circuit had the same occupied words, code dimensions, queries, DEEP counts, coins and
  disclosed values at N=2, Orchard and Sapling; at N=5 S′ had one final word and one disclosed value
  more; at the key switch (floor 59) 4 + 2 queries and 92 disclosed values more. So `-s:` and
  `-s/2048:` then named the S′ key with the seeded key's `E`; at 3,072 pads that key is `-s/3072`.
* **Transcripts.** At `adc8c024` each proof absorbed, in `bind_policy`, the root, the frame,
  `data_words`, `E` (S′ only) and the seed. At `e4f2aa4c` the frame, the layout version of the
  placement, the pad item, `data_words` and `E` are absorbed once at key generation, and a proof
  absorbs the root and the seed; `bind_policy` is not in the code. The key digest absorbs `E` for
  S′ keys in both, and at `e4f2aa4c` S′'s version after it. The circuit transcript and the
  exchanges absorbed the frame alone at `adc8c024`; at `e4f2aa4c` an S′ key's absorb `E` after
  it.
* **Device keys.** `adc8c024` kept the placement out of a device key with `serde(skip)`;
  `e4f2aa4c` serializes through `StoredPolicy`, which has no placement field and refuses an S′
  policy.
* **Code.** `e4f2aa4c` uses upstream's `NovelBasis::factors` (`ce6c6951`) where `adc8c024` added
  its own; `check_lanes` runs before the region is handled on both paths; the real blocks
  re-assemble the policy rather than replace its placement field.
* **Decisive test.** At `adc8c024` it used 5,600 data words at `2^13`, an S′ key with region
  2,048 and the seeded key, both at `E` = 7,680, frames differing only in the flag. At 3,072 pads
  the seeded key with those data words needs `2^14`, so `e4f2aa4c` uses 4,576 data words and
  `-s/3072`.
* **M2.** At `adc8c024`: 0 failures in 1,002 real openings and 100,000 random tapes at each of
  the five keys. At the key switch the pooled count over the three commits is 1 in 300,000
  (§4.2).
* **M3.** At `adc8c024` the check cost 6.92 / 7.23 / 7.82 / 7.62 / 11.12 ms native and
  40.1 / 40.3 / 43.9 / 44.3 / 60.6 ms stock (N=2, Orchard, Sapling, N=5, key switch); the
  `03ca7b02` values of §4.3 are within noise of these except the key switch, 9.71 ms native
  (11.96 ms in the 1,000-opening run at `e4f2aa4c`).

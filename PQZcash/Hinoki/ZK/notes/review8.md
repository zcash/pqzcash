# Review 8: the statements generic in the geometry (Phase B and Phase C)

Date: 2026-12-26. Reviewer: an agent that did not write the code, read-only.

Subject: the Lean snapshot (a scratch copy, not in this PR; 245 files; every `*.lean` of
`PQZcash/Hinoki/ZK/`, `PQZcash.lean`, `TrustBoundary.lean`), the notes under
`PQZcash/Hinoki/ZK/notes/`, the working plan, the progress log, and the Rust working tree of
`zakura-core/common` on the branch `hinoki-zk-placement-s` (HEAD `8fd5d966` plus uncommitted
changes). File and line numbers of Lean files are those of the snapshot.

Method: statements and definitions first; proofs only where the meaning of a statement depends
on how a definition computes. Nothing was built and no script of the repository was run.
Numerals were recomputed with Python (a scratch script `num.py`, not in this PR, and inline scripts).
The sections of the generated files that differ by size were compared after renaming
(`recovery16` / `recovery17` / `keySwitch` to one name) and diffed line by line.

By the owner's decision the circuit facts (`hread`, `hcirc`, `hrel`, `hshape`, the limb facts)
are hypotheses and the profile is a parameter. That is not reported below.

## 0. Result

No blocker. No statement of Phase B or Phase C was found false or vacuous, and none contradicts
its own docstring. The generic theorem is the theorem of the `2^15` headline with its
parameters freed; nothing was weakened on the way. Every numeral that was recomputed agrees.

| Severity | Count |
| --- | ---: |
| blocker | 0 |
| should fix | 2 |
| note | 8 |

Both should-fix items are prose. S1 is the account of why the tier 2 bound does not apply at
the key switch: the conclusion is right, the stated reason is not the reason, and the theorem
cited for it does not cover it. S2 is four status sentences that were not updated and now
contradict the tree; all four understate.

## 1. Findings

### S1 (should fix; b). The stated reason why the tier 2 bound fails at the key switch is not what tier 2 asks, and the cited theorem does not cover it

Locations and text:

- `KeyOpeningSwitch.lean:28-32`: "The two bounds on the set `coinFreeBadPruned` of positions at
  which the part of level 1 without a coin fails (`checkRoom_coinFreeBadPruned_prob_le`,
  `checkRoom_coinFreeBadPruned_tier2_prob_le`) rest on it: they ask that the rows of level 1
  and the values of level 0 be independent functionals of the final words, and more than 64
  functionals of 64 words never are (`keySwitch_not_linearIndependent_final`)."
- `notes/generic-geometry.md:640-644`: "Every bound on this set in the tree
  (`coinFreeBad_prob_le`, the tier 2 bound, and `coinFree_prune_of_selfTwisted` for a Cantor
  basis) goes through one step, `CoinFreeBound.coinFree_of_indep`: the rows and the values are
  independent **as functionals of the final words** […] That is `queries_low`".
- The progress log, lines 3458-3461: "Every bound in the tree goes through independence of rows and
  values on the final words".
- The same sentence in `generic.draft` (a working draft, not in this PR), entry [14].

What is wrong. The first bound does go through `coinFree_of_indep` (`CoinFreeNovel.lean:435`).
The tier 2 bound does not. Its path is `coinFreeBadPruned_subset_tier2` (`PruneStruct.lean:96`)
→ `exists_rowValue_or_pairBad` (`CoinFreeTier2Bound.lean:77`) → `coinFree_of_simple`
(`CoinFreeTier2.lean:471`) → `coinFree_of_pairs` (`:324`), and `coinFree_of_indep` is used there
only with no single, for the later rounds (`:227`). `coinFree_of_pairs` does not ask that rows
and values be independent together. It asks: the rows independent, the values independent, no
value in the span of the rows, and **no two rows in the span of the other rows and of the
values** (`hpair`). The module docstring of `CoinFreeTier2.lean:12-16` says so itself ("from a
weaker condition").

Two consequences for what the Lean shows at the key switch:

1. `coinFree_of_simple` is *applicable* there. Its size hypotheses are `q₀ ≤ d` and `q₁ ≤ d`
   separately (`hq₀`, `hq₁`, `CoinFreeTier2.lean:475`), not `q₀ + q₁ ≤ d`, and `58 ≤ 64`,
   `33 ≤ 64`. What cannot be had is its hypothesis `hpair`: at a draw where 31 rows and the 58
   values span the 64 final words, every row is `Closed` over the others, so every pair is.
   The count that makes `hpair` likely at the other sizes, `card_closed_le`
   (`CoinFreeNovel.lean:377`), needs `|Q| + q₀ < d`, here `31 + 58 < 64`.
2. `keySwitch_not_linearIndependent_final` (`KeyOpeningSwitch.lean:524`) rules out the
   hypothesis `hv` of `coinFree_of_indep`. It says nothing about `hpair`. That the tier 2
   criterion fails on (almost) every draw is the paper argument of candidate 4 in
   `generic-geometry.md:657-660`; no Lean statement says it. What Lean does say for both
   bounds is only that their probability theorems take `CheckRoom`, whose field `queries_low`
   is false for every `d` (`keySwitch_not_queries_low`).

The conclusion of all four texts, "no bound on `coinFreeBadPruned` is proved at the key
switch", is correct, and so is the list of candidates in §9.4 (d), whose item 4 has the right
reason. Only the one-sentence summary is wrong, and it is the sentence a reader takes away. It
also hides the most precise form of the obstacle: the lemma that would have to be replaced is
the two-lane step `round_indep_of_pairs` (`CoinFreeTier2.lean:241`), which reads lanes 0 and 1
and concludes "two rows are closed"; at 64 final words that conclusion is always true, and a
proof would have to read all four lanes (the statement written out in
`generic-geometry.md:669-677`).

Smallest fix. In `KeyOpeningSwitch.lean:28-33` replace the sentence by: "Both probability
theorems take `CheckRoom`, whose condition `queries_low` is `91 ≤ d ≤ 64` here
(`keySwitch_not_queries_low`). The first goes through `coinFree_of_indep`, which asks that
rows and values be independent functionals of the final words; more than 64 never are
(`keySwitch_not_linearIndependent_final`). The second goes through `coinFree_of_simple`, which
asks that no two rows be closed over the other rows and the values; when those 89 functionals
span the 64 final words every row is closed (argued in `notes/generic-geometry.md` §9.4 (d),
item 4; not a Lean statement)." Change "goes through one step, `coinFree_of_indep`" in the
note, the log and the draft to match.

### S2 (should fix; b, stale, all four understate). Four status sentences contradict the tree

1. The working plan, lines 851-854: "the opening searches' bit widths a literal list that review 6 compared
   with the compiled Rust (the Lean transcription of the policy formulas was pruned; review 7,
   S1, asks to restore it)". And the working plan, lines 887-891: "four should-fix items […] being folded
   into the geometry work". In the snapshot the formulas are restored and pinned
   (`RecoveryPolicyBits.lean`: `ceilLog2`, `johnson`, `foldWork`, `batchWork`, `policyBits`,
   `policyBits_recovery`; `TrustBoundary.lean:4120-4126`), and `TrustBoundary.lean:3623-3624`
   and the progress log, lines 3352-3355, say so. All of S1 to S4 and N1 to N9 of review 7 are done
   (section 2, G).
2. `notes/generic-geometry.md:11`: "**State: Phase A is DONE** (six new files, §9). Phase B is
   not started." §9.1 to §9.4 of the same note report Phase B and Phase C as done.
3. `TrustBoundary.lean:3989`, in the comment of the Phase B block: "No Pallas-form corollary at
   these layouts." The comment of the Phase C block (`:4178-4189`) and 29 pins
   (`:4266-4294`) are those corollaries.
4. `KeyOpeningRom.lean:85-88`, under "What is not shown": "The corollary for the model of the
   Pallas side […] is stated only for every layout […] and at `2 ^ 15` words, not at the
   layouts of this file." `KeyOpeningRomPallas.lean` states it at the three layouts and per
   key.

Smallest fix: in 1, "evaluated from a Lean transcription of the policy formulas
(`policyBits_recovery`, restored after review 7)" and "all folded in"; in 2, the state line of
§9; in 3 and 4, "see `KeyOpeningRomPallas.lean` (Phase C)".

### Notes

**N1 (note; b). `TrustBoundary.lean:4198-4200` and the progress log, lines 3431-3433, drop the conditions
of the simulator's attempt bound.** "one attempt of the simulator fails with probability at
most `187/10^6` (`48/10^6`), for every profile; no witness, relation or circuit fact is a
hypothesis." The second half is true. "For every profile" is true only with the hypotheses the
docstring lists (`KeyOpeningInstance.lean:178-181`): `hT` with at most 370 and 43 searches,
`hcbits` (at most 9 bits), `hsp`, `hsf` (at most `2^16` sacrifices of each kind) and the base
field. Add "with sites of the stated sizes".

**N2 (note; c). The completeness statements assume searches of the compact proof of at most 9
bits; the Rust's rule admits 11.** `hcbits : ∀ b ∈ cbits, b ≤ 9` is a hypothesis of every
`_exhaustion_` and `_attempt_fail_` theorem with searches (for example
`KeyOpeningRomComplete.lean:549`), and the term `cbits.length / 2^184` is valid only under it.
The five production keys have at most 9 bits (`rust-drift.md` §2, widths `2, 4, 5, 6, 7, 8,
9`). Key validation in the Rust accepts up to `COMPACT_WORK_BITS = 11`
(`crates/hinoki/src/pcs/mod.rs:183-186`, `:483-486`: "exp(-32) at eleven bits"), where one
search overflows with probability about `2^-46`, far above the `1/10^30` of the rest.
`rust-drift.md:279` records the constant; no Lean docstring says that 9 is a property of the
measured keys and not of the Rust's rule. Also `KeyOpeningRomComplete.lean:605-607` gives the
9 bits among "the sizes of every production key of this size at `8fd5d966` (`KeySizes`)", and
`KeySizes` has no widths. One sentence in the docstring of `key_sim_attempt_fail_prob_le`
would do.

**N3 (note; b). "Proved it reproduces the Rust widths" is a Lean equality with a literal
list.** The progress log, lines 3352-3353: "S1 restored `policyBits` and proved it reproduces the Rust
widths at `8fd5d966` for all three sizes". The theorems are `policyBits 16 4 6 14 3 8 10 18 =
recovery16BitsList` and its two twins; that the lists are the Rust's is the measurement of
`rust-drift.md` §2. `RecoveryPolicyBits.lean:49-57` says this correctly, and is more cautious
than it needs to be: "that the formulas are unchanged between the two revisions is supported
only by the agreement of their values with the measured widths". I read the formulas in the
working tree at `8fd5d966`: `ceil_log2` (`pcs/beep/mod.rs:102-104`), `security` with
`fold_work = ceil_log2(bad_positions + 1 + 2 * list)` and `batch_work = ceil_log2(list)`
(`:475-512`), `johnson` (`:578-590`), `positions` (`pcs/commitment.rs:41-43`). They are the
Lean transcription. The docstring may say "read again at `8fd5d966`"; its line numbers
(`:284-322`, `:387-400`, `:1152-1153`) are those of `aebabca8` and are marked as such.

**N4 (note; notes). `rust-drift.md:165`: the key switch has 300 searches of the compact proof,
not 299.** The row reads "255×2, 1×5, 1×8 | 40×2, 1×4, 1×6, 1×9 | 299 | 18 | **352**": the
columns add to `257 + 43 = 300`, and `352 = 300 + 18 + 34`. The Lean uses 300 and its
docstring says why (`KeyOpeningSites.lean:137-141`). Correct the cell.

**N5 (note; b, generator artifact).** At `2^17` there is one production key, and two generated
docstrings keep the plural of `2^16`: `KeyOpeningRomComplete.lean:973` ("the sizes of every
production key of this size") and `KeyOpeningInstance.lean:731-732` ("fewer than those of the
production keys of this size").

**N6 (note; b, stale, understates; older than Phase B).** `RecoveryRomWorkPlain.lean:210-212`:
"The geometry `G` […] are parameters. No corollary is stated at `Geometry.recovery`." The
headline `recovery_final_rom_successOnly_finite_security` is that corollary, and
`KeyOpeningRom.lean` has three more.

**N7 (note; b). Residue of review 7, N1.** `notes/cantor.md:24` was left as it was ("The
pruned check then fails only on the field coins", with no sentence on the zero-coin rule);
`generic.draft` [9] says it was left to the coordinator. The sentence is true as named.

**N8 (note; b). What `T` is in the per-key theorems.** Not an error, and the docstrings say it
("the schedule is sizes only and not a site-by-site reading of the Rust",
`KeyOpeningRom.lean:34-36`; "Nothing is said of the order of the sites", `RecoverySites.lean:540-542`).
For the record of what the per-key names cover: `joinSplit2_rom_numeric_…` and its four
siblings hold for *every* `T : StepSites` with the stated counts, in any order and with any
assignment of sites to the three transcripts; `StepSites.Sized` does not ask `streamsOk`, which
the `2^15` table has (`closedSites_streams`). The table `StepSites.ofProfile p` exists for
every profile (`RecoverySites.lean:534`) and `ofProfile_samples` proves its first field, so for
a concrete production profile `hT` would be a `decide`; no theorem instantiates it. The
instances use the old table (356 and 40 searches) under the `≤` forms; no instance has the
exact counts of a production key (`hcb : cbits.length = 357` and so on). The per-key theorems
are specializations of the `≤` forms, so this limits what they tell, not whether they hold.

### (c) Model-versus-Rust differences not already in the notes

- N2 above (9 bits against the rule's 11).
- None other found. Checked against the working tree: the family rule
  (`placement_s.rs:105-123`: `cube = ⌈(q₀ + pins + Σ deep₀) / 8⌉`, `home = region / 128 − cube`,
  `lane_end = min(final, 80)`) gives `(8, 8, 80)`, `(8, 12, 80)` and `(10, 6, 64)`, the three
  Lean members; the data sit on the last `active` words (`placement_s.rs:267`), as
  `KeyOpening.dataOf`; the rule (R1c) (`placement_s.rs:150-161`) is `RoomH` term for term
  (204, 107, 59 at the key switch); the circuit search has 10 bits (`sumcheck.rs:14`), as
  `circuitWorkOk`.

## 2. Checked and found sound

**A. The generic ROM theorem is the headline's theorem.**
`keyRealGame` and `keySimGame` (`KeyOpeningRom.lean:166`, `:189`) are `fsOpenSeededGame` and
`fsOpenRunGame` at the parameters of `recovery_model_rom_full_work_plain_rust_run_…`
(`RecoveryRomWorkPlain.lean:227`) with the layout `keyWorkChains`. `finalRealGame_eq_keyRealGame`
and `finalSimGame_eq_keySimGame` (`:1322`, `:1336`) are `rfl`. The real game is the designed
prover: `Decoder.good` is `checkOf` (the pruned check `Prune.goodCheckPruned`) and no `zeroBad`
(`GoodProbRom.lean:53`), generic in the geometry. The simulated game takes neither `w`, `Sat`,
`Cm`, `M₀` nor `Src`. The view, the oracle set and the query budgets have the same shape as at
`2^15`. Per size the games use the intended geometry, layout, pivots, bits, heights and caps
(`64 18 17 64 64`; `64 19 18 64 64`; `128 13 13 128 128`; path types `Fin (2^18 + 2^17)`,
`Fin (2^19 + 2^18)`, `Fin (2^13 + 2^13)`). The numerals `M` and `A` hold by hand
(`786432 ≤ 2^20`, `3538962 ≤ 2^22`; `1572864 ≤ 2^21`, `7077906 ≤ 2^23`; `2^15`, `147474 ≤ 2^18`).
Differences from the headline, all disclosed: in Phase B `TF` is a hypothesis (Phase C derives
it again); `hT` is a hypothesis (N8).

**B. Numbers.** Recomputed, all equal to the Lean:

- `policyBits` at `15/16/17` and at the key switch give the four literal lists; `johnson`
  gives the list sizes `5736/456`, `6373/469`, `769/355` of `rust-drift.md`; the arguments
  `16 4 6 14 3 8 10 18` are the ladder `6-8~14-10` with 18 bits, and `13 4 4 12 3 7 11 13` is
  `4-7~12-11` with 13. The formulas are those of the Rust at HEAD (N3).
- Blocks of the 18 searches of the opening: `257163282`, `441712658`, `10354706`. `keyBlocks`
  per key minus `3n`: `285803789`, `286721308`, `287048995`, `473302346`, `34473580`.
- ε for `n ≤ 2^16`, `c = 2^10`, `2^64` queries: `2^-149.90` (`2^16`, `Tt = 287245603`),
  `2^-149.18` (`2^17`), `2^-152.95` (key switch); per key `2^-149.91`, `2^-149.90`,
  `2^-149.90`, `2^-149.18`, `2^-152.95`. The claimed `1/2^149`, `1/2^149`, `1/2^152` hold,
  and `1/2^150` would not at `2^16` or `2^17`.
- Search counts `357/40`, `369/41`, `370/43`, `394/44`, `300/34` plus 18 add to the totals
  `415`, `428`, `431`, `456`, `352` of `rust-drift.md` (N4 for the one cell).
- Squeezes `57, 66, 141` and `59, 66, 143` agree with the sample list of `rust-drift.md`
  (`264 − 128 + 66 = 202`, `206`). `51, 130, 225` at the key switch are consistent with them
  by differences (three DEEP points fewer at level 0: `57 − 6`; cap 128: `2 + 128`; 20 more
  positions of level 0: `77 + 20 + 128`); no Rust measurement of that list was found.
- Tree heights 18/17, 19/18, 13/13 follow from `positions = 2^(message_log − lanes_log +
  log_inv_rate)` (`pcs/commitment.rs:41-43`).
- The cap 128 with a 19-bit search: `2^19 · 128 = 2^26` nonces, inside `hbb : bb i < 2^32`;
  `recovery17Bits_le` gives 19.
- `h0ExtraCount`: 87, 89, 104 (and 85 at `2^15`). `goodCount`: 311473, 671923.
  `goodCountH` at the key switch: `14415 + 12336 + 12321 + 4 = 39076`. `RoomH`: 204, 107, 59;
  `RoomL` at the second round: 136 > 128.
- `capBound`: `2^-295.9` and `2^-417.8` at `2^16` (stated `2^-280`, `2^-380`), `2^-322.9` and
  `2^-454.8` at `2^17` (same statements), `2^-431.2` and `2^-725.8` at the key switch with the
  cap 128 (stated `2^-430`, `2^-725`), and `2^+27.5` at level 0 with the cap 64, as §9.4 (a)
  says.
- "Where each number is read from" (`KeyOpeningRom.lean:512`, `:841`, `:1074`): each bullet
  names the revision its number has.

**C. Completeness (statement 2).** The event of the `_rom_exhaustion_` theorems is
`{some false}` of `o.isSome`; the real game returns `none` only when programming fails, which
the lifted computations never do, so the event is "no proof was published". The sum of one
attempt has every way the designed prover's attempt fails: the pin solve (`1/2^128`),
`HeaderBad` (`(5 + 2^19)/2^128`, `(5 + 2^20)/2^128`), the pruned check (positions plus
`75`, `59·2^16`, `311473` over `2^128`; `75`, `60·2^17`, `671923`), the zero-coin rule
(`87`, `89`), the two position loops at their caps, the stops of the step list
(`stepStopBound p`, proved for every profile), and the searches at their caps. Nothing is
missing. `rest ≤ 1/10^30` holds: the values are about `2^-105.8`, `2^-104.8` and `2^-108.8`
(key switch). The hypotheses are reasonable for production keys (`hsp`, `hsf ≤ 2^16`, against
1 and 18 at Recovery; `hcbits`, see N2). The two forms are kept apart and labelled:
`_tier2_` has no hypothesis on the positions; `_indep_` says CONDITIONAL in bold, says
`hindep` is not proved, that no evidence was collected at the size, that the count 5 is taken
over from `2^15` without a check, and "If `hindep` is false this theorem says nothing".
`CoinFreeIndepPruned Novel.beta128 recovery16S (2^18) (2^17) 5` has the trees of the size, and
5 is the natural value since `m₁ = 80` at all three sizes; whether it is true is open, as
stated. The `2^16` and `2^17` sections of `KeyOpeningRomComplete.lean` differ only in the
intended numerals.

**D. The circuit-fact form.** `KeyNumbers` has 16 fields, all equations or inequalities of
naturals, parametric in the profile (`KeyOpeningRomPallas.lean:101-138`); the only literals are
128 lanes, 64 and 256 bits. None is tied to `2^15`. `recovery_keyNumbers` proves 15 of them by
`rfl` or `norm_num` for the old profile and takes `fits` from `Ft`, which the headline also
assumes. The hypotheses of `recovery_key_tableFacts_of_data` (`:400`) are the headline's
(`RecoveryFinal.lean:479-502`) word for word, with the types of the header and the binding
points generic. `pallas_tableFacts_of_data` (`:305`) has `hread`, `hcirc`, `hrel` in the same
form and strength, with `p.logBits`, `p.groups`, `p.gateRounds`, `limbBits` and `Ad.firstBit`
in place of the numerals. The three per-size sections (`:566-1120`, `:1124-1566`, `:1570-1859`)
differ only in the numerals `63488 / 128512 / 6144`, the path types, `266 / 270 / 408`,
`2^237 / 2^236 / 2^242`, the counts, ε, and the sentences on the region and on the key
switch; each endpoint is the Phase B endpoint applied to `pallas_tableFacts_of_data`.

**E. The instances.** `exists_recovery16_instance` and `exists_recovery17_instance`
(`KeyOpeningInstance.lean:612`, `:889`) have no hypothesis. Every hypothesis of the two
endpoints is discharged in the proofs: `hwords` (`30720 ≤ 63488`), `KeyNumbers`, the limbs,
`hshape`, `hread`, `hcirc`, `hrel` (empty circuit, zero gate), the header (`pointsReading`),
the encodings, `hT` (`recoverySteps_sized_profile`), `356 ≤ 370` and `40 ≤ 43`
(`≤ 394`, `≤ 44`), `hcbits`, `hsp`, `hsf`, and the base field (`PALLAS_BASE_CARD` between
`2^128` and `2^256` by `decide +kernel`). The docstrings say what is of the opening, what is a
miniature (the relation: the old profile, its sites, its pad addresses) and what is artificial,
and that it is a consistency check with one witness. "The simulator returns a view for some
randomness" is about the simulator the game runs: `recovery16InstanceSim_eq_run` (`:437`,
`rfl`) says the simulated game is `fsOpenRunGame` on `recovery16InstanceSimView`. The two
sections differ only in the intended numerals.

**F. The key switch.**

- `good_fail_half_prob_le` (`GoodProbLevelHalf.lean:192`) against `good_fail_prob_le`
  (`GoodProbLevelBound.lean:126`): the two statements are equal token for token except
  `CarryLe Sfix nf` for `Sfix.ncard ≤ nf`, `RoomH` for `RoomL`, `goodCountH` for `goodCount`,
  and `nf` moved after the binder of `L`. The event is the same. `CarryLe` is the stronger
  hypothesis and is discharged at the one use from `shiftPoint_snd_ne_zero`
  (`KeyOpeningSwitch.lean:308-313`); `RoomH.of_roomL` and `goodCountH_le` show that nothing is
  lost at the other sizes. No unintended weakening or strengthening.
- `CheckRoomHalf` (`KeyOpeningSwitch.lean:71`) is `CheckRoom` without `low`, `low_le`,
  `queries_low`, `queries₀`, `queries₁`, `size₁`, with `final_pos` added and `RoomH` at
  `room₁`. `keySwitch_checkRoomHalf` proves it. It is the room rule of the Rust (section 1, c).
- `keySwitch_not_queries_low`, `keySwitch_not_linearIndependent_final`: true and trivial, as
  their docstrings say; for what they do not show see S1.
- `keySwitch_attempt_fail_struct_prob_le` and `keySwitch_rom_exhaustion_prob_le_of`
  (`KeyOpeningSwitchRom.lean:126`, `:189`) are labelled CONDITIONAL in bold, name the
  hypotheses, and say "this theorem bounds nothing until one is" proved and "says nothing for
  `pS ≥ 1`". The term `104/2^128` of the zero-coin rule is there.
- The claim that no unconditional completeness exists at the key switch is right, and it is a
  fact about the geometry: `finalWords = 64` and `laneEnd = 64`, so `lowFinal` is everything
  and no member of the family changes it.
- The mathematical account in `generic-geometry.md` §9.4 (d) is right apart from the sentence
  of S1. At the first round of level 1 the condition is that the 58 tensors `w_y ⊗ c(t_y)` are
  independent modulo `F⁴ ⊗ span a(R)`, a quotient of dimension `4 · 31 = 124`, while the
  `c(t_y)` alone live in dimension 31. The arithmetic of the candidates was rechecked:
  `33 · 124 / 8160 = 0.50`, `58 · 382 / 8135 = 2.7`, `58 · 33 / 8160 = 0.235`,
  `0.205 · 0.117 = 0.024`, `0.235^64 = 2^-134`.
- A way through that the author missed: I found none. The three cheap routes are closed for
  the stated reasons (the room, `coinFree_of_indep`, `coinFree_of_simple`), and the usual
  criterion from the ranks of the two factors does not apply either (58 rank-one tensors with
  factors in dimensions 4 and 31; it would need `4 + 31 ≥ 59`). Two remarks, on paper only,
  not checked. (i) In dual form the condition of the first round is
  `E + u·E + w·E + uw·E = F^58`, with `E` the space of the vectors `(c(t_y)(f))_y` for `f` in
  the annihilator of the 33 rows (dimension at most 31), and `u`, `w` the two directions. Two
  lanes already have room (`62 ≥ 58`), so it would suffice to count the draws at which
  `E + u·E` is not everything, a statement about one direction. (ii) Completeness needs only
  `pS` bounded away from 1: candidate 5 with rounds 1 and 2 would give about `0.53` per
  attempt, enough for a cap of 128 attempts (`2^-117`). The missing step is exactly that one
  `4 × 4` minor is not the zero polynomial; for that it would be enough to evaluate it at one
  point of any extension field, not at a position. Neither remark is a proof.

**G. Review 7.** All fixed in the snapshot.

| Item | Where it is fixed |
| --- | --- |
| S1 | `RecoveryPolicyBits.lean` (seven declarations restored, three new theorems); pins `TrustBoundary.lean:4120-4137`. The working plan not updated (S2.1). |
| S2 | `Game.lean:142`, pin `TrustBoundary.lean:4011` |
| S3 | `RecoveryFinal.lean:454-465`, `Blake2s.lean:73-83`, `hash-blake2s.md:342-346`, `TrustBoundary.lean:3652-3653` |
| S4 | `RecoveryFinal.lean:330-336`, `TrustBoundary.lean:3646-3651` |
| N1 | `KeyOpeningComplete.lean:19-24`, `KeyOpeningHiding.lean:32-33`, `CoinFreeCantor.lean:442`, `CoinFreeCantorExists.lean:270`, `TrustBoundary.lean:3828-3831`; and the bounds with the term are `KeyOpeningRomComplete.lean`. `cantor.md:24` not edited (N7). |
| N2 | `RecoveryAtInstancePublish.lean:111-112` (`193989912 * 1549822144`; consistent with `T = 6 + 193465618`) |
| N3 | `RecoveryAtWorkBound.lean:35-37` (`2^27.5`, `1/2^150`) |
| N4 | `LayoutSFamily.lean:14` |
| N5 | `KeyOpening.lean:29-37` |
| N6 | `RecoveryFinal.lean:402-410` |
| N7 | `RecoveryRomSqueeze.lean:37-40` |
| N8 | `GoodProbScalarBound.lean:9-16` |
| N9 | `RecoverySites.lean:42-46` |

Prose otherwise: the comments of the Phase A, B and C blocks of `TrustBoundary.lean`
(`:3826-3836`, `:3980-4008`, `:4178-4214`) say what the Lean has, apart from S2.3 and N1. They
keep the three statements apart, say that the profile is a parameter, that the schedule is
sizes, that the region at `2^17` is not decided, and that there is no unconditional
completeness at the key switch. The working plan, lines 862-881, is accurate apart from S2.1; its sentence
"The end-to-end statement now exists at the production sizes" is qualified in the same
paragraph by what stays a parameter and a hypothesis. The entries of the progress log of
2026-12-26 agree with the Lean apart from S1 and N3; the earlier wrong claim on the loop of
level 0 is corrected there in so many words. Every declaration of the eleven new or extended
files is named in `TrustBoundary.lean` (by script; 157 lines in the Phase B block, 98 in the
Phase C block, as the draft says), and `PQZcash.lean` imports the nine new files.

## 3. Not checked, and why

- **Proof bodies**, by the method. In particular the copied proof of
  `good_fail_half_prob_le` (`GoodProbLevelHalf.lean:215-634`) was not read; its statement was
  compared with the original. The generator scripts (scratch files, not in this PR) were not
  read; their outputs were compared between sizes instead.
- **The build, `#print axioms`, the four scripts and the census number 322.** Nothing was
  built or run, as instructed. The counts of pins above are by `grep`.
- **The Rust at `aebabca8`.** Not checked out. Line numbers of that revision in the Lean
  docstrings were not verified. At HEAD only the policy, the family rule, the room rule, the
  compact work bits and the circuit work bits were read.
- **Measured sizes.** The data lengths and search counts of the five keys are those of
  `rust-drift.md` §2; no Rust was run. Their sums were checked, not their values.
- **Notes read in part only**: `rust-drift.md` after line 290, `coverage-general.md` except
  §4.6 (the 0 of 60,000 is there, `:454`, `:471`), `hash-blake2s.md` except the correction of
  S3, `rust-placement-s.md`.
- **The numerals of the conditional forms** (`106/10^12`, `14/10^12`) and of `extraWide`:
  theorems, not recomputed.
- **The paper arguments of §9.4** (candidates 4 and 5, the floor of 0.23, the estimate for
  rounds 1 and 2): the arithmetic was redone, the arguments were read and look right, none was
  verified.
- **Whether `KeyNumbers`, `TF` or `hT` hold for a production relation.** No profile of one is
  defined; out of scope by the owner's decision.

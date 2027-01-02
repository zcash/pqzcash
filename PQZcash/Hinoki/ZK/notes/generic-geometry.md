# Generic geometry: design of the per-key statements

Working note, started 2026-12-25. Companions: [`rust-drift.md`](rust-drift.md)
§0, §2, §3 (the production geometries), [`coverage-general.md`](coverage-general.md) §1, §2, §6
(the family of placements and the cost estimate). State log: `generic.draft`. Census
lines for the new declarations: `generic-census.draft`. Both are working drafts, not in this PR.

Marks: **DONE** (in a file that builds), **PLAN** (decided, not written), **OPEN** (a choice
that is not mine or not yet made). Numbers marked *computed* come from a script, not from Lean.

**State: Phases A, B and C are DONE** (§9). Completeness at the key switch was proved up to a
bound on the positions in Phase C (§9.4); streams S94 and S97 proved that bound, with a weak
constant (`7/25`; §9.5, 2026-12-26).

**Openings at `9e958c4c`.** The four Recovery keys have one opening each, with the placement S′
on the occupied prefix of the zero-suffix layout (`KeyOpening.lean`,
[`s-trailing-zero.md`](s-trailing-zero.md)); the statements at a key carry its name
(`joinSplit2_`, `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_`) and take
`hblocks : (dataWords p words + 127) / 128 = 242` (270, 406, 542) in place of (Fit). The
openings `Geometry.recovery16`, `recovery17` of the full-message layout and their statements
are deleted; `KeyOpeningFull.lean` keeps the key switch's full-message opening. The tables
below give the values at the per-key openings; where a section says what a phase did, the
names it gives are those of the tree now.

**The per-key results are about the prefix model.** At the four Recovery keys the openings
model the occupied prefix of the message, not the Rust's message of `2^n` words.
`ZeroSuffix.lean` proves that the message and the final message are the zero extensions of the
model's. `ZeroSuffixRows.lean` proves that the pins and the later disclosures of the message,
opened with the geometry `G.withFinal (2^(n-7))` and read on the model's words extended by zeros,
are the model's at the restricted coins, with zero final rows after the model's
(`laterRows_comp_extendMsg`); so coverage in the message is coverage in the model
(`covers_extendMsg_iff`). `ZeroSuffixHiding.lean` proves hiding of one attempt on the message
(`placementS_message_late_checked_hvzk_capstone`). The per-key statements are not restated on
the message, and that the Rust's prover commits to the zero extension of the model's words is a
reading of `compact_mask.rs`. No published Rust revision implements S′; a local branch does
(`rust-placement-s-tz.md`). The key switch stays at the full-message opening of `8fd5d966`,
with the bits of that revision.

**The numerals of this note are older than the present geometries.** All five keys now use the
fixed placement with 3,072 pad words and the DKT26 schedule
([`fixed-placement.md`](fixed-placement.md)). Only the table "Numbers per key" of section 6 was
brought up to date (2027-01-01). The other tables keep the values of the revision they were
written for.

## 0. Scope and the three statements

The owner's scope is zero knowledge of the Hinoki proof system, not of one circuit. Circuit
facts stay hypotheses (`hread`, `hcirc`, `hrel`, `hshape`, the limbs, the profile split).

Three statements are kept apart, in names and in docstrings, at every geometry.

1. **Hiding given the check.** Exact and algebraic: if the public check passes, the view has
   the law of the simulator. No probability of passing. Names carry `_hvzk_`.
2. **Completeness of the retry policy.** How often the check rejects an honest attempt. Names
   carry `_fail_…_prob_le` or `_exhaustion_`.
3. **End-to-end zero knowledge in the random-oracle model.** Names carry `_rom_…_finite_security`.

Phase A (now, new files only) does 1 and the part of 2 below the hash layer at `2^16` and
`2^17`. Phase B (after the hash agent finishes) generalizes the statement layer for 3 and the
rest of 2 in place.

## 1. What is a parameter, what is a hypothesis, what is proved once

### 1.1 Parameters

| Parameter | Lean | Per | Notes |
| --- | --- | --- | --- |
| geometry | `G : Disclosures.Geometry` | size | lanes, `finalWords`, DEEP counts, queries, pins |
| placement | `S : LayoutS.Placement G` | size | any value; the family below builds the production ones |
| the opening of a key | `O : LayoutS.KeyOpening` (`G`, `S`, `words`, `region`, `tail`) | size | `words = 128 · finalWords` for the family, `region = 128 (C + H)` |
| data layout | `O.layout p words hfit : DataLayout O.S (DataIdx p words)` | relation | the data are the last words; from `O.tail` |
| tree heights | `h₁ h₂ : ℕ` (positions `2 ^ h₁`, `2 ^ h₂`) | size | Phase B; `17/16`, `18/17`, `19/18`, `13/13` |
| search widths of the opening | `bits : ℕ → ℕ` (18 searches) | size | Phase B; a parameter already (`bb`) |
| loop caps, challenge width | `K₀ K₁ k` | size | Phase B; `64, 64, 64` at Recovery |
| search schedule of the step list | compact searches, circuit searches | relation | Phase B; §5.3 |
| committed words | `dataWords p words` | relation | the only number of a relation that Phase A reads |
| profile, compiled relation, circuit facts | `p`, `P`, `T`, `M`, `C`, `H : StepFacts …` | relation | hypotheses, unchanged |

### 1.2 Hypotheses that key validation checks (integers only)

Hiding (statement 1) needs exactly one: the data fit after the pad region,

```text
(Fit)    dataWords p words + O.region ≤ O.words
```

Everything else of (G2) in `coverage-general.md` §2.1 (`C + H ≤ m₁ ≤ F`, copied pads ≤ home
slots) is a field of `LayoutS.Family G`, discharged by `decide` per instance, so a placement
built from a `Family` satisfies them by construction.

Completeness (statement 2) needs the room conditions and sizes, bundled as one `Prop`
structure `GoodProb.CheckRoom G S N₀ N₁ d` (**DONE**, `KeyOpeningRoom.lean`): at least three
rounds at level 0 and exactly three at level 1, `2 ^ (lanes₀ + lanes₁) · finalWords ≤ 2 ^ 128`,
`Room` at level 0, `RoomL` at level 1, `queries₀ + pins ≤ 8 C`, a DEEP point at the first round
and two at the round before the last, the cube blocks first, the first `d` coordinates in
`lowFinal`, `queries₀ + queries₁ ≤ d ≤ finalWords`, `2 ≤ queries ≤ N ≤ 2 ^ 128`. All but
"cube first" and "low" are closed integer facts per size; those two are proved once for the
family with `d = m₁`.

The random-oracle layer (statement 3) adds sizes: `queries₀ ≤ 2 ^ h₁`, `queries₁ ≤ 2 ^ h₂`,
group widths `≤ k`, `bits i ≤ 64`, caps, `X ≤ 2 ^ 238`.

### 1.3 Proved once / per size / per relation

| What | Proved | Where |
| --- | --- | --- |
| coverage from the predicate (`coversSPruned`), soundness of the check | once, any `G`, `S`, `D` | exists (`PruneGood`, `PruneCheck`) |
| interactive hiding capstones | once, any `G`, `S`, `D` | exists (`recovery_compact_*_pruned_hvzk_capstone`); with the check fixed and for a `KeyOpening` with (Fit): `KeyOpeningHiding.lean` |
| the placement family and its layout facts | once in `(C, H, m₁)` for 16 × 8 lanes | Phase A, `LayoutSFamily.lean` |
| geometry, placement, pad and view counts, region | per key, by `decide` | `KeyOpening.lean`; the key switch in `KeyOpeningFull.lean` |
| completeness for one header, closed form in the counts | once, any `G`, `S` with `CheckRoom` | Phase A, `KeyOpeningComplete.lean` |
| the numerals of that closed form | per size | Phase A, `KeyOpeningRoom.lean`, `KeyOpeningComplete.lean` |
| the basis facts (a column equals a value only at positions `0`, `1`) | once for `lanes₁ = 3`, any `finalWords ≥ 3` | Phase A, `PruneStructAny.lean` |
| `CoinFreeIndepPruned` | never; a hypothesis per size | — |
| ROM endpoint with closed-form ε | once, any opening and schedule | Phase B |
| ε numerals, search schedule sizes | per relation | Phase B |

## 2. The family of placements (A2)

Decision (**DONE**, `LayoutSFamily.lean`): **the placement is a function of `(C, H, m₁)`**,
`Family.placement` of a `LayoutS.Family G`, not three literal instances.

- `Family G` has fields `lanes₀ : G.lanes₀ = 4`, `lanes₁ : G.lanes₁ = 3`, `cube`, `home`,
  `laneEnd` and `cube + home ≤ laneEnd`, `laneEnd ≤ G.finalWords`,
  `8 (laneEnd - (cube + home)) + (G.finalWords - laneEnd) ≤ 120 home`. Blocks: `C` cube, `H`
  home, `m₁ - (C + H)` lane-pad, `G.finalWords - m₁` block-pad.
- Home slot of copied pad `σ`: lane `σ mod 15`, lane `(σ / 15) mod 8`, home block `σ / 120`,
  with `σ = j' + 8 i` for a lane pad and `8 (m₁ - (C + H)) + i` for a block pad. This is the
  table of `coverage-general.md` §1.2 and the harness's `Structured { cube, home, lane_end }`.
- `Family.data`: the words `n ≥ start` for `128 (C + H) ≤ start ≤ 128 · finalWords`.
- Proved once: `Family.cube_first`, `Family.lowFinal_of_low` (`d = m₁`), `Family.card_padIdx_eq`
  (`15 · 8 C + 7 m₁ + finalWords` pads), `Family.card_padIdx_le_region`.

Why a function. One proof of injectivity, of the cube-first fact and of the data layout serves
the four Recovery keys and the key switch, and a later change of `(C, H, m₁)` (the region of
IronwoodJoinSplit with five inputs is OPEN) costs one line. Why only 16 × 8 lanes: every production key has them, and with literal
`16`, `8`, `15`, `120`, `128` every side condition is linear arithmetic for `omega`. A family in
the lane logarithms would need division by `2 ^ lanes₀ - 1` with a variable modulus; nothing
asks for it. The geometry itself stays a literal structure per key, like `Geometry.recovery`,
so that it can be compared with the Rust's test by eye.

The designed `recoveryS` is **not** redefined through the family. The generic theorems take any
`S`, so the `2^15` statements keep `recoveryS` and `recoveryData` as they are. (The family at
`(8, 8, 80)` on `Geometry.recovery` has the same block counts and the same home slots; an
equation between the two is not needed by any theorem and is not a goal.)

Instances:

| | geometry | `(C, H, m₁)` | blocks | pads | region | words | data |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| IronwoodJoinSplit, two inputs | `Geometry.joinSplit2`: 258 final words, 32/25, `[6,6,6,5]`/`[5,5,5]` | (8, 8, 80) | 8 / 8 / 64 / 178 | 1,778 | 2,048 | 33,024 | 242 blocks |
| OrchardRecovery | `Geometry.orchardRecovery`: 286 final words, 33/26, `[6,6,6,5]`/`[5,5,5]` | (8, 8, 80) | 8 / 8 / 64 / 206 | 1,806 | 2,048 | 36,608 | 270 blocks |
| SaplingRecovery | `Geometry.saplingRecovery`: 422 final words, 36/27, `[6,6,6,5]`/`[5,5,5]` | (8, 8, 80) | 8 / 8 / 64 / 342 | 1,942 | 2,048 | 54,016 | 406 blocks |
| IronwoodJoinSplit, five inputs | `Geometry.joinSplit5`: 559 final words, 33/26, `[6,6,6,6]`/`[6,5,5]` | (8, 9, 80) | 8 / 9 / 63 / 479 | 2,079 | 2,176 | 71,552 | 542 blocks |
| key switch (`2^13`) | `Geometry.keySwitch`: 64 final words, 58/33, `[5,5,5,5]`/`[5,5,5]` | (10, 6, 64) | 10 / 6 / 48 / 0 | 1,712 | 2,048 | 8,192 | at most 6,144 words |

**OPEN (designers): the pad region of IronwoodJoinSplit with five inputs.** With 16 blocks the
placement S′ does not fit there (990 copied pads for 960 home slots; `KeyOpening.lean`). The
instance is built with a region of 17 blocks (2,176 words) and says so in its docstring. If the
designers choose another `(H, m₁)` the instance changes in one line and the numerals of §4 are
re-evaluated.

Per instance (**DONE**, `KeyOpening.lean`, `KeyOpeningFull.lean`): the values after the two
pins (`Geometry.joinSplit2_laterCount` …: 1,037 / 1,088 / 1,279 / 1,365;
`Geometry.keySwitch_laterCount`: 1,309), the number of pads (`KeyOpening.joinSplit2_card_padIdx`
…: 1,778 / 1,806 / 1,942 / 2,079; `KeyOpening.keySwitch_card_padIdx`: 1,712), and the data
that an opening serves: at a Recovery key exactly the data that fill its blocks
(`KeyOpening.joinSplit2_occupied` …: 30,849 to 30,976, 34,433 to 34,560, 51,841 to 51,968,
69,249 to 69,376 words), at the key switch (Fit) as a bound (`KeyOpening.keySwitch_fit`:
6,144; 30,720 at `2^15`). The production data lengths at `9e958c4c` (30,916, 34,525, 51,931,
69,332; 3,692 at the key switch) are in these ranges; the per-key statements of the
random-oracle layer take them as `hdata`, and `KeyProfiles.lean` proves them of the measured
profiles (`joinSplit2_dataWords` …).

## 3. Hiding given the check (A3) — DONE, `KeyOpeningHiding.lean`

```lean
structure KeyOpening where          -- LayoutS.KeyOpening, in KeyOpening.lean
  G : Geometry
  S : Placement G
  words : ℕ
  region : ℕ
  tail : ∀ start, region ≤ start → start ≤ words → DataLayout S (Fin (words - start))

def KeyOpening.layout (O : KeyOpening) (p : Profile) (words : ℕ)
    (h : dataWords p words + O.region ≤ O.words) : DataLayout O.S (DataIdx p words)
```

The name is `KeyOpening`, not `Opening`: `Opening` is taken twice (`ClaimChain.lean`,
`Blake2sMerkle.lean`) and the first is in scope wherever `Recovery` is open.

Three layers, all in the namespace `Recovery`:

- any `G`, `S`, `D`, with the check fixed to `checkOf D F R.query` (the test
  `Prune.goodCheckPruned` at the coins of the frame): `recovery_compact_lateChecked_checked_hvzk_capstone`,
  `recovery_compact_successOnly_checked_hvzk_capstone`,
  `recovery_compact_sampled_successOnly_checked_hvzk_error_bound`. `hgood` is discharged by
  `goodSPruned_of_goodCheckPruned`. These are the statements whose names say "given the check".
- any `O : KeyOpening` and `hfit`: `opening_successOnly_pruned_hvzk_capstone` (the check a
  parameter with `hgood`, the form of `PruneCompact.lean`) and
  `opening_successOnly_checked_hvzk_capstone`.
- per key, with `hblocks : (dataWords p P.witnessWords + 127) / 128 = 242` (resp. `270`,
  `406`, `542`) and the names `joinSplit2S`, `joinSplit2Layout` (resp. `orchardRecovery`,
  `saplingRecovery`, `joinSplit5`): `joinSplit2_successOnly_pruned_hvzk_capstone`,
  `joinSplit2_successOnly_checked_hvzk_capstone`,
  `joinSplit2_sampled_successOnly_checked_hvzk_error_bound`, and the same with the other three
  keys; at the key switch, with `hwords : dataWords p P.witnessWords ≤ 6144`, the same with
  `keySwitch_`.

The sampled statements keep the profile a parameter and the distance
`c * (pallasPadCount p * pallasError)`. The numeral `c * 2 ^ -253` of
`recovery_placementS_sampled_successOnly_pruned_hvzk_prob_le` is for the old profile
`[2, 3, 4, 5, 3]` and is not restated at the new sizes.

The general form reproduces the `2^15` statement: `recovery15_layout` says
`KeyOpening.recovery15.layout p w _ = recoveryLayout p w h` by `rfl`, and an `example` proves
the statement of `recovery_placementS_successOnly_pruned_hvzk_capstone`, copied word for word,
by one application of `opening_successOnly_pruned_hvzk_capstone KeyOpening.recovery15`.

What these statements do not say is unchanged from `PruneCompact.lean`: no hash layer, no
probability that an attempt passes, no view with a failed attempt of an interleaved prover.
The key switch gets hiding only (§4).

## 4. Completeness of the check (A4) — DONE

All of the per-header chain was already parametric: `level₁CheckPruned_fail_prob_le`,
`rankCheckPruned_fail_posOf_pins_prob_le`, `goodCheckPruned_fail_pins_prob_le`
(`PruneComplete`), `coinFreeBad_prob_le` (`CoinFreeBound`), `coinFreeBadPruned_tier2_prob_le`
(`PruneStruct`), `h2Check_fail_pins_prob_le` (`GoodProbFinal`). The `recovery_*` theorems above
them are instantiations with `decide`. `KeyOpeningComplete.lean` states the composition once,
for the basis `beta128` and any `G`, `S` with `R : CheckRoom G S N₀ N₁ d`:

```text
checkRoom_goodCheckPruned_fail_pins_struct_prob_le:
Pr[goodCheckPruned fails | z ∉ HeaderBad]
  ≤ Pr[Struct] + scalarCount G / 2^128 + h2Count G.deep₀ 0 · 2^(l₀+l₁) · F / 2^128
      + (4 + goodCount …) / 2^128                    for Struct ⊇ coinFreeBadPruned
checkRoom_coinFreeBadPruned_prob_le:        Pr[coinFreeBadPruned] ≤ q₀ q₁ / (N₁ + 1 − q₁)
checkRoom_coinFreeBadPruned_tier2_prob_le:  the pairBad bound + Pr[crowded] · the bound above
checkRoom_exists_pruned_iff, checkRoom_structLow_exists_pruned
```

Numerals, all proved in Lean (`KeyOpeningRoom.lean`, `KeyOpeningComplete.lean`; the `2^15`
column is the existing one):

| | `2^15` | `joinSplit2` | `orchardRecovery` | `saplingRecovery` | `joinSplit5` | key switch |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `scalarCount` | 74 | 75 | 75 | 75 | 75 | 69 |
| `h2Count deep₀ 0` | 57 | 59 | 59 | 59 | 60 | 50 |
| level-1 count (`4 + goodCount`) | 155,822 | 157,023 | 174,050 | 256,747 | 366,868 | `RoomL` false |
| `h0Count`, `h0ExtraCount` | 94, 85 | 90, 81 | 91, 82 | 94, 85 | 93, 84 | 113, 104 |
| `Room` at the last round of level 0 | 61 ≤ 64 | 57 ≤ 64 | 58 ≤ 64 | 61 ≤ 64 | 59 ≤ 64 | 80 ≤ 80 |
| no hypothesis: `q₀ q₁ / (N₁ + 1 − q₁)` | 1036/65509 | 800/131048 | 858/131047 | 972/131046 | 858/262119 | — |
| tier 2 | ≤ 687/10^6 | ≤ 100/10^6 | ≤ 114/10^6 | ≤ 153/10^6 | ≤ 29/10^6 | — |

(`KeyOpeningRoom.lean`, `KeyOpeningComplete.lean`; the row `RoomL` and the header count are
in `KeyOpeningRoom.lean` per key.)

Per key the theorems carry the names of the `2^15` ones with the prefix changed:
`joinSplit2_goodCheckPruned_fail_pins_{struct,free,tier2}_prob_le`,
`joinSplit2_coinFreeBadPruned_{,tier2_split_,tier2_}prob_le`, and the same with
`orchardRecovery_`, `saplingRecovery_`, `joinSplit5_`.
Two `example`s prove the statements of `recovery_goodCheckPruned_fail_pins_struct_prob_le` and
`recovery_coinFreeBadPruned_prob_le` word for word from the general theorems at
`recovery15_checkRoom`.

**The key switch does not get Lean completeness numbers.** `RoomL` in Lean counts the
`queries₀` level-0 singles as fixed at every round of level 1; at the second round
`33 · 2 + 58 + 12 = 136 > 2 · 64`. `keySwitch_not_roomL` and `keySwitch_not_checkRoom` prove
that the conditions fail there for every size of trees and every `d`. `coinFreeBad_prob_le`
also needs `queries₀ + queries₁ ≤ m₁` (91 > 64). The measured rejection rate
(`coverage-general.md` §4.6) is the only evidence there. Hiding holds regardless.
§9.4 has what Phase C proved there: the room condition is repaired, the positions are not.

**Margins.** At the four Recovery keys `Room` at the last round of level 0 has a slack of at
least 3 (SaplingRecovery, 61 of 64, as at `2^15`).

Basis lemmas with `finalWords` a parameter: **all generalize** (`PruneStructAny.lean`). For any
`G` and `S` whose `lowFinal` contains the vectors supported on the first `d ≥ 3` coordinates,
with literal twist 3: `CoinFreeBound.beta128_row_eq_value`,
`CoinFreeBound.beta128_low_of_value_eq_row` (positions below `2 ^ 128`); with
`hl : G.lanes₁ = 3`: `Prune.beta128_value_eq_row_full`, `beta128_value_eq_row_iff`,
`beta128_mem_prune_iff`, `beta128_exists_pruned_iff`, `beta128_structLow_exists_pruned`.
`linearIndependent_twist3_beta128` and `recovery_value_eq_row_of_low` have no geometry and are
used as they are. The proofs read the unit vectors `1` and `2` only; nothing reads 256. Three
rounds at level 1 stay a hypothesis: `coincide_ne_beta128` is one kernel-checked inequality
for the basis twisted three times.

`CoinFreeIndepPruned` stays a hypothesis per size. No evidence exists at `2^16` or `2^17`
(the C model is of `2^15`); the conditional numbers `825 / 10 ^ 12` are not carried over.

Import caveat. `PruneComplete`, `PruneStruct` and the `CoinFree*` files import the hash layer
transitively (`GoodProbLevelRecovery → GoodProbAssembled → GoodProbHeader → GoodProbRom →
RecoveryRom`). `PruneStructAny` and `KeyOpeningComplete` import them and so depend,
transitively, on files the hash agent is renaming. They import no hash file directly, and they
build whenever that chain builds. `KeyOpeningRoom` (the conditions and all counts) is below
the hash layer.

## 5. Every geometry-specific declaration on the chain, with its fate

Fates: **G** generic as is (already takes `G`, `S`); **P** parameter added (Phase B edit in
place); **I** per-instance numeral, restated per size beside the `2^15` one; **R** redo
(different arithmetic). "Kept" means the `2^15` declaration keeps its name and text and becomes
a corollary or stays as it is.

### 5.1 Interactive layer (no hash)

| Declaration | File | Fate |
| --- | --- | --- |
| `Geometry.recovery` | `Disclosures` | kept; I: `Geometry.joinSplit2`, `.orchardRecovery`, `.saplingRecovery`, `.joinSplit5`, `.keySwitch` (**DONE**) |
| `lane16`, `lane8`, `recoveryBlk`, `padNum`, `recoveryHome`, `recoveryS`, `recoveryPos`, `recoveryCopy`, `recoveryData` | `RecoveryS` | kept; `Family.placement`, `Family.data` are the generic form (**DONE**) |
| `coversSPruned`, `goodCheckPruned`, `goodSPruned_of_goodCheckPruned` | `PruneGood`, `PruneCheck` | G |
| `dataStart`, `physIdx`, `recoveryLayout` | `RecoveryCompact` | kept; generic `KeyOpening.layout` (**DONE**) |
| `recovery_dataWords` (`words + 867`) | `RecoveryCompact` | kept; a fact of the old profile, not of the opening |
| `recovery_compact_lateChecked_pruned_hvzk_capstone`, `recovery_compact_successOnly_pruned_hvzk_capstone`, `recovery_compact_sampled_successOnly_pruned_hvzk_error_bound` | `PruneCompact` | G |
| `recovery_placementS_successOnly_pruned_hvzk_capstone`, `recovery_placementS_sampled_successOnly_pruned_hvzk_prob_le` | `PruneCompact` | kept; I per size from `KeyOpening` (**DONE**, without the numeral of the old profile) |

### 5.2 Completeness below the statement layer

| Declaration | File | Fate |
| --- | --- | --- |
| `recovery_h0Count`, `recovery_h0ExtraCount` | `GoodProbScalarBound` | kept; I |
| `recovery_wideBoundReal_sum_le`, `recovery_extraWide_prob_le` | `GoodProbExtra` | kept; not carried over (only feed the conditional number) |
| `recovery_h2Count_zero`, `recovery_room_pins`, `recoveryS_cube_first` | `GoodProbFinal` | kept; I (`cube_first` once for the family) |
| `rankCheck_fail_*`, `h2Check_fail_pins_prob_le` | `GoodProbFinal`, `GoodProbH2Novel` | G |
| `recovery_headerCount` | `GoodProbHeader` | kept; I (Phase B: it sits above `GoodProbRom`) |
| `coinFreeBad_prob_le`, `posLaw_exists_closed_le` | `CoinFreeBound` | G |
| `recovery_lowFinal_of_low`, `recovery_coinFreeBad_prob_le` | `CoinFreeBound` | kept; I (`lowFinal_of_low` once for the family) |
| `coincide_ne_beta128`, `row_eq_value_beta128`, `typeVal_eq_of_shatVal_beta128` | `CoinFreeCoincide` | G (no geometry) |
| `recovery_row_eq_value` | `CoinFreeCoincide` | kept; generic form in the new file, any `finalWords ≥ 3` |
| `linearIndependent_twist3_beta128`, `recovery_value_eq_row_of_low` | `CoinFreeTier2Bound` | G (already any `m`) |
| `recovery_low_of_value_eq_row` | `CoinFreeTier2Bound` | kept; generic form in the new file |
| `pairBad_prob_le`, `coinFreeBad_snd_prob_le`, `exists_rowValue_or_pairBad` | `CoinFreeTier2Bound` | G |
| `level₁CheckPruned_fail_prob_le`, `rankCheckPruned_fail_*`, `goodCheckPruned_fail_pins_prob_le` | `PruneComplete` | G |
| `recovery_level₁CheckPruned_fail_prob_le`, `recovery_value_eq_row_iff`, `recovery_coinFreeBadPruned_prob_le`, `recovery_goodCheckPruned_fail_pins_{struct,free}_prob_le` | `PruneComplete` | kept; generic closed form + I |
| `recovery_goodCheckPruned_fail_pins_indep_prob_le`, `recovery_rom_check_fail_indep_prob_le` | `PruneComplete` | kept; not carried over (conditional on the conjecture at `2^15`) |
| `recovery_checkOf_fail_struct_prob_le`, `recovery_rom_check_fail_struct_prob_le` | `PruneComplete` | P (Phase B: `G`, `S`, `N₀`, `N₁`, the counts as arguments) |
| `coinFreeBadPruned_subset_tier2`, `coinFreeBadPruned_tier2_prob_le` | `PruneStruct` | G |
| `recovery_mem_prune_iff`, `recovery_exists_pruned_iff`, `recovery_structLow_exists_pruned`, `recovery_value_eq_row_full`, `recovery_coinFreeBadPruned_subset_tier2` | `PruneStruct` | kept; generic form in the new file |
| `recovery_coinFreeBadPruned_tier2_{split_,}prob_le`, `recovery_goodCheckPruned_fail_pins_tier2_prob_le` | `PruneStruct` | kept; I |
| `recovery_*` of `CoinFreeCantor`, `exists_basis_recovery_pruned_complete` | `CoinFreeCantor*` | kept; out of scope (a Cantor basis, not the Rust's) |

### 5.3 Statement layer (Phase B, in place)

| Declaration | File | Fate |
| --- | --- | --- |
| `recovery_queries₀_le`, `recovery_queries₁_le`, `recoveryRustDecoder`, `recovery_rustDecoder_hdec`, `recovery_rustDecoder_hzlaw` | `RustDecoderLaw` | P: `G`, `h₁`, `h₂`, caps; kept as the `2^15` abbreviations |
| `capBound_recovery₀`, `capBound_recovery₁` (`2^-280`, `2^-380`) | `LoopCap` | I: `capBound (2^18) 38 64`, … |
| `recovery_squeezes` (`n + 55`, `66`, `140`) | `RecoveryRomRust` | I: `n + 57`, `66`, `135` / `136` / `139` at the three keys of `2^16` words; `n + 59`, `66`, `138` at IronwoodJoinSplit with five inputs (`KeyOpeningRust.lean`) |
| `recoveryPiv`, `recovery_pairCount`, `recovery_cubePiv_pinFail_prob_le` | `RecoveryPins` | P: pivots in the cube of any `S` with `1 ≤ cubeBlocks` |
| `recovery_at_groupWidth_le`, `recovery_at_stage_sums`, `recovery_at_dataWords_le` | `RecoveryAt` | I; `dataWords_le` becomes (Fit) |
| `headerSites`, `stage₁Sites`, `recoveryWorkChains` and its lemmas | `RecoverySites` | P: `G`, caps, and the compact and circuit site lists as parameters with size hypotheses; `recoveryWorkChains` kept as the `2^15` instance of the 414-site table |
| `hinokiSites`, `hinokiCompactBits`, `hinoki_compact_sum_le` | `SearchTapeOverflow`, `Blake2sOpenWork` | P: the number of 2-bit compact searches (351 / 352 / 364 / 365 / 389) and of circuit searches (40 / 40 / 41 / 43 / 44) |
| `recoveryBitsList`, `recoveryBits`, `recoveryBits_le` | `RecoveryPolicyBits` | kept; I: `recovery16Bits` (≤ 18), `recovery17Bits` (≤ 19) |
| `recovery_at_np`, `recovery_at_work_stage_sums`, `recovery_at_pallas_rom_…` | `RecoveryAtWork` | P |
| `workBound_*`, `recovery_work_error_bound_le` (`17 16`, `2^19`, `2^21`) | `RecoveryAtWorkBound` | R: closed form in `h₁`, `h₂` (`2 ^ (h₁ + 2)`, …), then I |
| `recoverySearchBlocks`, `recoveryWorkChains_size`, `recovery_sites_*` | `RecoveryAtWorkComplete{,Tier2}` | P |
| `recoveryAttemptBoundOf`, `recoveryAttemptBound`, `recovery_attempt_fail_*`, `recovery_rust_check_fail_*` | `RecoveryComplete{,Tier2}` | P + I (per-attempt numerals of §4) |
| `recoverySearchBlocks_final` (193,462,686), `recoveryBlocks_final`, `finalRealGame`, `finalSimGame`, `recovery_final_*` | `RecoveryFinal*` | P: `finalRealGame O K …`; kept as the `2^15` corollaries with the same numerals |
| `recovery_final_instance_*` | `RecoveryAtInstance*` | kept at `2^15`; one more instance at `2^16` if cheap |

Search blocks of an attempt at cap 128 (*computed*; `compact · (1 + 2^16) + Σ (1 + 2^bits · 128)
+ circuit · (1 + 2^10 · 128)`): `2^15` 193,462,686 (proved); N=2 285,802,911; OrchardRecovery
286,720,428; SaplingRecovery 287,048,111; N=5 473,301,448. The counts 415 / 428 / 431 / 456 are
measurements of one honest proof per key (`rust-drift.md` §2). What is a reading and what is
not modelled site by site must be said in the docstrings: at `2^16` and `2^17` the schedule is
**sizes only** (how many searches of each width in each chain), not a table of sites with Rust
locations; only the 414-site table of `2^15` is a site-by-site reading.

## 6. How pinned names survive

- No existing declaration is renamed or restated in Phase A (new files only).
- In Phase B every `recovery_*` endpoint keeps its name, binder names and statement text. Its
  proof becomes one application of the generic theorem at `KeyOpening.recovery15` (and the
  `2^15` schedule). Where the statement mentions `recoveryLayout`, `recoveryPiv`, `2 ^ 17`,
  the generic instance must reduce to them by `rfl`; Phase A tests this for the layout.
- New names: theorems for a `KeyOpening` carry `opening_`; theorems under `CheckRoom` carry
  `checkRoom_`; facts of the basis for any final length carry `beta128_`; instances carry
  the name of the key (`joinSplit2_`, `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_`,
  `keySwitch_`). `recovery_compact_…` keeps its meaning: the
  Recovery step list with any geometry. Endpoint markers (`_capstone`, `_error_bound`,
  `_prob_le`, `_finite_security`) only on endpoints; each is listed in the census draft.
- If a `2^15` statement cannot be reproduced verbatim (a numeral that the generic closed form
  bounds less tightly, for instance `2 ^ 21 + 8 T`), the old proof stays and the generic
  theorem is added beside it. The pinned text wins over uniformity.

### 5.4 What Phase B did with these (DONE)

The plan of §5.3 was to thread parameters through the existing files. Phase B instead left
every existing `2^15` declaration and its statement text as it was, and put the generic
statements beside them, in four new files and as additions to five existing ones. The reason
is the stop condition "no change to the meaning of an existing `2^15` endpoint": an addition
cannot change one.

| What | Where | How |
| --- | --- | --- |
| squeezes, cap bounds, `hdec` from a cap bound, cube block is zero | `KeyOpeningRust.lean` (new) | per size, I |
| schedule for any `G`: `StepSites`, `StepSites.Sized`, `OpenSized`, `keyWorkChains`, `keySearchBlocks` and their lemmas | `RecoverySites.lean` (added) | P; `recoveryWorkChains_eq` says the `2^15` table is the instance at `recoverySteps` |
| `searchSites`, `search_overflow_prob_le` | `SearchTapeOverflow.lean` (added) | P in the counts |
| `policyBits` and the three lists as its values | `RecoveryPolicyBits.lean` (restored and added) | `policyBits_joinSplit2`, `_orchardRecovery`, `_saplingRecovery`, `_joinSplit5`, `_keySwitch` by `decide +kernel` |
| `work_error_bound_le` (closed form in `H`, `M`, `A`, `T`) | `RecoveryAtWorkBound.lean` (added) | R; `recovery_work_error_bound_le` is now its value at `2^15` (body changed, statement not) |
| sizes of the openings, `keyBlocks` and its values | `KeyOpeningSites.lean` (new) | I |
| statement 3: `keyRealGame`, `keySimGame`, `key_rom_successOnly_finite_security`, per size, per key | `KeyOpeningRom.lean` (new) | P, then I |
| statement 2 for the designed check: attempt, simulator with searches, exhaustion | `KeyOpeningRomComplete.lean` (new) | P, then I at `2^16`, `2^17` |

The `2^15` headline is tied to the generic games by `finalRealGame_eq_keyRealGame` and
`finalSimGame_eq_keySimGame`, both `rfl`. Its theorem is not re-derived from the generic one:
`keyBlocks` at `2^15` gives `3 n + 193465700` (`recovery15_keyBlocks`), 82 blocks more than
the `3 n + 193465618` of the site-by-site table, because the generic count bounds the lead
blocks by sizes. The headline keeps its own proof and its numerals.

Numbers per key (all proved; `n` = squeezes of the header reading and the step list):

| | `joinSplit2` | `orchardRecovery` | `saplingRecovery` | `joinSplit5` | key switch `2^13` |
| --- | --- | --- | --- | --- | --- |
| heights, caps, `k` | 18, 17; 64, 64; 64 | 18, 17; 64, 64; 64 | 18, 17; 64, 64; 64 | 19, 18; 64, 64; 64 | 13, 13; 128, 128; 128 |
| squeezes of the opening | 35, 66, 119 | 35, 66, 124 | 35, 66, 127 | 35, 66, 124 | 35, 130, 203 |
| blocks of an attempt, `keyBlocks` at `n + s` squeezes | `3 n + 130614409`, `s = 222` | `3 n + 111346855`, `s = 227` | `3 n + 111674551`, `s = 230` | `3 n + 113378505`, `s = 227` | `3 n + 32900602`, `s = 370` |
| ε of statement 3 (`c ≤ 2^10`, `2^64` queries, `n ≤ 2^16`) | `1/2^149` | `1/2^149` | `1/2^149` | `1/2^149` | `1/2^152` |
| one attempt, no hypothesis | `100/10^6 + rest` | `114/10^6 + rest` | `159/10^6 + rest` | `29/10^6 + rest` | `13/50 + rest` |
| one attempt, under `CoinFreeIndepPruned` | `72/10^12 + rest` | `80/10^12 + rest` | `94/10^12 + rest` | `10/10^12 + rest` | none |
| no proof after `c` attempts | `(101/10^6)^c + 1/2^149` | `(115/10^6)^c + 1/2^149` | `(160/10^6)^c + 1/2^149` | `(30/10^6)^c + 1/2^149` | `(2601/10^4)^c + 1/2^152` |

`rest ≤ 10^-30` under at most `2^16` sacrifices of each kind in the step list.

## 7. Phase B, file by file

Order follows imports. Each step builds before the next.

1. `RustDecoderLaw`, `LoopCap`: instances of the decoder and the cap bounds per size
   (`capBound` numerals by `norm_num`, as today). Small.
2. `RecoveryRomRust`: `joinSplit2_squeezes` and its siblings (`KeyOpeningRust.lean`). `decide` on `groupWidth`
   over 12 groups; small.
3. `RecoveryPins`: `cubePiv` for any `S` with a cube block. The proof reads the cube only.
4. `RecoveryAt`: the side conditions as lemmas of `KeyOpening` and `CheckRoom`.
5. `SearchTapeOverflow`, `Blake2sOpenWork`: `hinokiCompactBits` as `replicate n 2 ++ tail`;
   the overflow sum in closed form in `n`.
6. `RecoverySites`: split the table into the `2^15` instance and a schedule structure
   (`compact : List ℕ`, `circuit : ℕ`, the opening sites at `G`) with the validity and count
   lemmas stated for it. This is the largest step: 638 lines, and `labelSites_samples` is tied
   to the old profile's step list. The per-relation schedules are sizes only (§5.3).
7. `RecoveryPolicyBits`: two more lists and their bounds.
8. `RecoveryAtWork`, `RecoveryAtWorkBound`: the closed form of ε in `(h₁, h₂, T, c, Q)`;
   re-derive `2 ^ 21 + 8 T` and `2 ^ 19` as `2^15` values.
9. `RecoveryAtWorkComplete{,Tier2}`, `RecoveryComplete{,Tier2}`: parameters threaded.
10. `RecoveryFinal*`: `finalRealGame`, `finalSimGame` and the theorem for an opening and a
    schedule; corollaries at `2^15` (names and numerals kept), `2^16` × 3 data lengths, `2^17`.
11. `RecoveryAtInstance*`: unchanged, or one instance at `2^16`.

Estimate: steps 1–5, 7 a day; 6 and 8 two days each; 9–11 two days. The risk is step 6 and the
length of the statements in 10, not mathematics.

Outcome (see §5.4 and §9): steps 1–4 are `KeyOpeningRust.lean` and the generic lemmas that
already existed (`cubePiv_pinFail_prob_le`, `rustDecoder_hzlaw`); 5–7 are additions to
`SearchTapeOverflow`, `RecoverySites`, `RecoveryPolicyBits`; 8 is `work_error_bound_le`; 9 is
`KeyOpeningRomComplete.lean`; 10 is `KeyOpeningRom.lean`; 11 is unchanged (no instance at
`2^16`: an instance needs a profile and a circuit, and no profile of a production relation is
formalized).

One thing Phase B must decide before step 6: the profile. `Profile.recovery [2, 3, 4, 5, 3]`
and `columnBits = 58` were read off the old single relation and were not re-derived for any
production relation (`rust-drift.md` §4). The generic endpoint should take the profile `p` as a
parameter with the facts it uses as hypotheses, and say so; the `2^16` corollaries then cannot
fix a profile honestly. DECIDED (coordinator, at the Phase B go-ahead): the generic endpoint
takes the profile as a parameter with the facts it uses as hypotheses (`TF`, `hT`); the
corollaries per key fix only `dataWords` and the search counts.

## 8. Elaboration risks and how they are avoided

- **`decide` on `Fin G.finalWords` with 512 or 1,024 elements.** Never decide a statement
  quantified over blocks or words. Block facts go through `Nat` casts and `omega`
  (`familyBlk_lane : (blk (inr (inr (inl i))) : ℕ) = C + H + i`), as `RecoveryS.lean` does.
- **`decide` on counts.** `h2Count`, `goodCount`, `scalarCount`, `laterCount`, `Room`, `RoomL`
  are sums over `Fin 4`, `Fin 3` of small numerals: `decide` works at `2^15` and the sizes of
  the numerals grow by a factor 4 at most. Where the kernel would multiply large literals
  (`2 ^ 131072`-like terms never occur; the largest is `16 · 1024`), fine. If a `decide`
  fails on `Nat.decEq` depth, switch to `simp only [defs, Fin.sum_univ_four]; norm_num`.
- **`rfl` between `KeyOpening.recovery15.layout` and `recoveryLayout`.** Feared slow; it is
  instant (`recovery15_layout`). The whole of Phase A elaborates in under two seconds a file.
- **`omega` with `%` and `/` by literals** is fine; no variable modulus occurs (§2).
- **Memory.** One module at a time, watched; stop past 10 GB or 10 minutes and change approach.
- **`interval_cases` on a 19-bit width** (`recovery17Bits_le`): 18 cases, as today.
- **Large `ENNReal` numerals** (`1064 / 131045`, tier 2 at `2^16`): follow
  `recovery_coinFreeBadPruned_tier2_prob_le` (`toReal`, `norm_num`, `exponentiation.threshold`).

## 9. Status

Phase A, six new files under `PQZcash/Hinoki/ZK/`, each built singly with `--wfail`; no
`sorry`, no axiom, no `native_decide`; no existing file edited. 136 census lines pass
(`generic-census.draft`).

| File | Lines | Imports | Hash layer below? |
| --- | ---: | --- | --- |
| `LayoutSFamily.lean` | 303 | `LayoutS` | no |
| `KeyOpening.lean` | 248 | `LayoutSFamily`, `RecoveryS`, `CompactS` | no |
| `KeyOpeningHiding.lean` | 635 | `PruneCompact`, `GoodCheckCompact`, `KeyOpening` | no |
| `KeyOpeningRoom.lean` | 376 | `GoodProbFinal`, `GoodProbLevelNovel`, `GoodProbScalarBound`, `KeyOpening` | no |
| `PruneStructAny.lean` | 234 | `PruneStruct` | yes, transitively |
| `KeyOpeningComplete.lean` | 466 | `PruneStructAny`, `KeyOpeningRoom` | yes, transitively |

To integrate: add `KeyOpeningHiding` and `KeyOpeningComplete` to `PQZcash.lean` (they import
the other four) and the census lines to `PQZcash/TrustBoundary.lean`.

Not done in Phase A, by design: anything of the statement layer (§5.3, §7); the conditional
bound under `CoinFreeIndepPruned` at the new sizes; an equation between the family at
`(8, 8, 80)` and `recoveryS`; a site-by-site search table for any production relation.

What resisted: nothing in the mathematics. One name clash (`Opening`), one `rw` whose motive
did not type-check (`G.lanes₁` inside `fixedSingles`; rewritten in the hypotheses instead),
one wrong hand count (`scalarCount` of the key switch is 69, not 74; `decide` refuted it).

### 9.1 Phase B (DONE)

Four new files and additions to existing ones (§5.4). No `sorry`, no axiom, no
`native_decide`. Full build `leap build PQZcash MetaCheck CensusCheck --wfail` passes (271
modules); the four scripts pass (293 endpoints, all pinned). Against the snapshot taken
before Phase B: no statement text of an existing declaration changed, one body changed
(`recovery_work_error_bound_le`), nothing is missing. The log is `generic.draft`.

| File | Lines | Imports |
| --- | ---: | --- |
| `KeyOpeningRust.lean` | 176 | `RecoveryPins`, `LoopCap`, `KeyOpeningRoom` |
| `KeyOpeningSites.lean` | 243 | `RecoveryPolicyBits`, `KeyOpeningRust` |
| `KeyOpeningRom.lean` | 1350 | `RecoveryFinal`, `KeyOpeningSites`, `KeyOpeningHiding` |
| `KeyOpeningRomComplete.lean` | 1069 | `KeyOpeningRom`, `KeyOpeningComplete`, `RecoveryComplete`, `RecoveryAtWorkComplete` |

What is hypothesis in the statements of Phase B:

- `TF : TableFacts …`, the facts on the steps of the clear prover, for the compiled relation
  `P` of the profile `p`. At `2^15` it is derived from facts on the gates
  (`Forest.tableFacts`); at the new layouts that corollary is not stated.
- `hT : T.Sized (nRounds …) cbits nc`, the sizes of the search sites of the step list, and
  the counts `cbits.length`, `nc`. The per-key theorems fix these counts and the data length.
- The header reading (`hall₀`), the encodings (`hser`, `hserO`, `hstmt`, `hhdr`, …), the
  budgets of the observer, the base field (`hK`, `hlo`, `hhi`) and, for completeness, at most
  `2^16` sacrifices of each kind (`hsp`, `hsf`) and searches of the compact proof of at most
  9 bits (`hcbits`).
- `CoinFreeIndepPruned` at the size, in the `_indep_prob_le` theorems only. Not proved at any
  size; no evidence collected at `2^16` or `2^17`; the count of blocks 5 is taken over from
  `2^15` without a check.

Not done:

- No completeness statement at the key switch (no `CheckRoom`). *Corrected in §9.4:* the
  clause that stood here, "the loop of level 0 has no useful bound even at cap 128", was
  wrong; at the cap 128 the bound is `2^-430`. The cap 64 is the one with no bound.
- No Pallas-form corollary at the new layouts (done in Phase C, §9.2), and no profile of a
  production relation.
- No site-by-site schedule at the new sizes: the schedule is sizes only.
- No instance (`RecoveryAtInstance*`) at a new size (done in Phase C at `2^16` and `2^17`,
  §9.3).
- `KeySizes` is a record of the table of sizes; the per-key statements use literal numerals
  and do not mention it.
- The caps of the model (128 on searches; 64, and 128 at the key switch, on the loops of the
  positions) are not caps of the Rust, except the cap `2^16` on the searches of the compact
  proof. The key switch at cap 128 has a group of 66 blocks, so `k = 128` there.
- The 17-block region (2,176 words) of IronwoodJoinSplit with five inputs is NOT decided by
  the designers.

### 9.2 Phase C, part 1: the circuit-fact form (DONE)

Question: at `2^15` the headline's hypotheses are facts on the compiled circuit and `TF` is
derived; at the new openings `TF : TableFacts …` was itself a hypothesis. Is the derivation
tied to the `2^15` layout?

Answer: no. `TableFacts` is a statement about the compiled relation, the source of the tables
and the prover model. The geometry enters only through the types of the header and of the
binding points. The lemmas of the derivation (`PadAddresses.pallas_built`, `pallas_packed`,
`Pallas.values_of_packed`, `Bridge.Packed.gateRel_iff`, `Forest.tableFacts`,
`Pallas.incoming_batched`, `Bridge.incoming`) all take a profile `p`. What the `2^15` key fixed
was numerals of `Profile.recovery [2, 3, 4, 5, 3]`: 44 data columns, 25 column sums of 58
bits, 143 pad words, 13 digits of 20 bits, and the six counts of `recovery_key_pallas_built`.

`KeyOpeningRomPallas.lean` (new, most of it generated statement text):

| Declaration | What |
| --- | --- |
| `KeyNumbers Ad p active limbBits digits` | the integers of a key: 16 equations and inequalities between naturals |
| `recovery_keyNumbers` | they hold for the profile and the addresses of the `2^15` key (given `Ft`) |
| `Pallas.Built.tableFacts` | `TableFacts` from `Pallas.Built`, as a theorem |
| `pallas_gateRel_of_data`, `pallas_relation_iff_data` | the two relations on the bits of the witness, any profile |
| `pallas_tableFacts_of_data` | `TableFacts` from `N`, the basis, the limbs and `hshape`, `hread`, `hcirc`, `hrel` |
| `recovery_key_tableFacts_of_data` | the headline's hypotheses, word for word, are the instance at `2^15` |
| `key_pallas_rom_successOnly_finite_security` | statement 3 at any geometry |
| `joinSplit2_`, `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_pallas_rom_successOnly_finite_security` and `_numeric_…_of_le` | statement 3 at a Recovery key (`1/2^149` at each) |
| `keySwitch_pallas_rom_successOnly_finite_security`, `keySwitch_pallas_rom_numeric_successOnly_finite_security` | statement 3 at the key switch (`1/2^152`); no `_of_le` form |
| `joinSplit2_`, `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_`, `keySwitchKey_pallas_rom_numeric_…` | statement 3 at the sizes of a key |
| `joinSplit2_`, `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_pallas_rom_exhaustion_tier2_prob_le` | statement 2, no hypothesis on positions |
| `joinSplit2_`, `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_pallas_rom_exhaustion_indep_prob_le` | statement 2, CONDITIONAL on `CoinFreeIndepPruned` |

Hypotheses of a `_pallas_` endpoint, in the shape of the headline: `N : KeyNumbers`, `D`,
`hpk`, `hpacking`, `hend`, `hm`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`; the
circuit `hshape`, `hread`, `hcirc`, `hrel`; then `hall₀`, the encodings, `hT` and the counts,
the witness and the observer. The profile is a parameter.

Not shown: `KeyNumbers` for a profile of a production relation (none is defined); that the
model of the Pallas side read at `aebabca8` is that of `8fd5d966`; `hrel` reduced further.

Build: 272 modules, the four scripts pass (309 endpoints pinned). No statement and no body of
a declaration existing before Phase C changed.

### 9.3 Phase C, part 2: non-vacuity at the four Recovery keys (DONE)

`KeyOpeningInstance.lean`. One artificial key at each of the four openings for which every
hypothesis of the zero-knowledge endpoint in the circuit-fact form
(`joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le`) and of the completeness endpoint
(`joinSplit2_pallas_rom_exhaustion_tier2_prob_le`) is proved, jointly:
`KeyInstance.exists_joinSplit2_instance`, `KeyInstance.exists_orchardRecovery_instance`,
`KeyInstance.exists_saplingRecovery_instance`, `KeyInstance.exists_joinSplit5_instance`. Each says:
there is a trace-dual basis such that (a) the two games are within `1/2^149`, (b) the real
game publishes no proof with probability at most `(b/10^6)^c + 1/2^149`, `b` = 101, 115, 154,
30, (c) the simulator returns a view for some randomness.

| | In the instance |
| --- | --- |
| the opening: geometry, placement, layout, pivots, trees, bits of the 18 searches, caps | the real one of the key |
| the relation: profile, 715 samples, sites `recoverySteps` (356 + 40 searches), pad addresses | **a miniature**: the old single relation at `aebabca8`, with witness words chosen so that its committed words are those of the key at `9e958c4c` (30,916, 34,525, 51,931, 69,332) and fill the 242, 270, 406, 542 blocks of `hblocks`. Not a production relation |
| `hT : T.Sized …` | proved with actual counts (`recoverySteps_sized_profile`), 356 ≤ 357, 369, 370, 394 and 40 ≤ 40, 41, 43, 44 |
| `KeyNumbers` | `recovery_keyNumbers` |
| statement, witness, relation, circuit, gate, limbs, header, encodings | artificial: `Unit`, `True`, empty, zero, none, binding points only, empty |

For (c), a statement for every profile, with no witness, relation or circuit fact among its
hypotheses: `joinSplit2_sim_attempt_fail_tier2_prob_le` and its siblings (one attempt of the
simulator returns no view with probability at most `101/10^6`, `115/10^6`, `154/10^6`,
`30/10^6`), and `joinSplit2_sim_view_exists` and its siblings. `keySimGame_eq_run` and `joinSplit2InstanceSim_eq_run` say that
the function in (c) is the simulator that the simulated game runs.

Not shown: an instance with a production profile or with a circuit that constrains anything;
an instance at the key switch; an instance of the `_indep_` forms.

Build: 273 modules, the four scripts pass (315 endpoints pinned); nothing existing changed.

### 9.4 Phase C, part 3: completeness at the key switch (PARTIAL: every term but the positions)

**Status, 2026-12-26 (S94, S97).** The item left open here, (d), is closed in §9.5 with a weak
constant: `pS = 7/25` is proved, and the key switch has a completeness statement with no
hypothesis on the positions (its other hypotheses, the facts on the compiled circuit among
them, stay). The text below is the state at the end of Phase C and is kept as written, but for
the marks on (d) and on candidate 5.

**Outcome (Phase C).** There was no unconditional completeness statement at the key switch.
Three things were settled, and the one that was left is stated exactly. Marks: **LEAN** (proved, in
the tree, pinned), **PAPER** (argued here, not in Lean), **MEASURED** (the harness,
`coverage-general.md` §4.6), **OPEN**.

**(a) The loops of the positions: no change of cap (LEAN).** With the cap 128 that
`keySwitchRealGame` already has, a loop stops without its distinct positions with probability
at most `2^-430` at level 0 (58 among `2^13`) and `2^-725` at level 1 (33 among `2^13`):
`RustDecoder.capBound_keySwitch₀`, `capBound_keySwitch₁`. The cap 64 gives a number above 1 at
level 0 (`2^27.5`), which is why Phase B chose 128. The squeeze counts are those of Phase B
(`keySwitch_openSized`: then 51, 130, 225, now 35, 130, 203; `k = 128`), so the distance of statement 3 is unchanged:
`1/2^152`.

**(b) The room of level 1: a sharper condition that holds (LEAN).** `RoomL` counts the 58
singles of level 0 at each of the three rounds. `Level.Good` carries a single to the next
round only together with another single of the same upper functional and another direction on
the folded bit, so the carried singles are at most half (`ncard_carryFixed_le_half`; it needs
the value functional of a single to be nonzero, `shiftPoint_snd_ne_zero`).
`GoodProb.good_fail_half_prob_le` is `good_fail_prob_le` with that count (`CarryLe`, `RoomH`,
`goodCountH`). `RoomL` implies `RoomH` and `goodCountH ≤ goodCount`, so nothing is lost at the
other sizes (`RoomH.of_roomL`, `goodCountH_le`, `CheckRoom.half`).

| round of level 1 | dimension | lanes of the 33 columns | fixed singles | with a coin | total |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 256 | 132 | 58 | 14 | 204 |
| 1 | 128 | 66 | 29 | 12 | 107 (`RoomL`: 136) |
| 2 | 64 | 33 | 14 | 12 | 59 |

These are the numbers (R1c) of `coverage-general.md` §2.1 (107, 59).

**(c) The check, up to the positions (LEAN).** `GoodProb.CheckRoomHalf` is `CheckRoom` with
`RoomH` and without `low`, `low_le`, `queries_low`, `queries₀`, `queries₁`, `size₁`; it holds
at the key switch (`keySwitch_checkRoomHalf`). For binding points outside `HeaderBad` and
every `Struct ⊇ coinFreeBadPruned`:

`Pr[goodCheckPruned fails] ≤ Pr[Struct] + 69/2^128 + 50·2^13/2^128 + 39076/2^128`

(`Prune.keySwitch_goodCheckPruned_fail_pins_struct_prob_le`; the general form is
`checkRoomHalf_goodCheckPruned_fail_pins_struct_prob_le`). Through the chain of Phase B:
`Recovery.keySwitch_attempt_fail_struct_prob_le` (one attempt of the designed prover,
`pS + keySwitchAttemptRest p`, the rest `≤ 1/10^30`) and
`Recovery.keySwitch_rom_exhaustion_prob_le_of` (`(pS + 2/10^30)^c + 1/2^152`). **Both are
conditional on a bound `pS` for the positions and say nothing until one is proved.**

**(d) What was left: the positions at the first round of level 1 (OPEN in Phase C; LEAN with
a weak constant since S94, §9.5).**
`coinFreeBadPruned beta128 keySwitchS (2^13) (2^13)` is the set of opened positions at which
`CoinFree` fails for the pruned singles. Per round it asks for the independence of:

| round | dimension | lanes of columns | upper functionals of carried values | functionals of the 64 final words under them |
| --- | ---: | ---: | ---: | --- |
| 0 | 256 | 132 | ≤ 58 | 33 + 58 = 91 > 64 |
| 1 | 128 | 66 | ≤ 29 | 33 + 29 = 62 ≤ 64 |
| 2 | 64 | 33 | ≤ 14 | 47 ≤ 64 |

Every bound on this set in the tree assumes `queries_low`,
`queries₀ + queries₁ ≤ d ≤ finalWords`, but not for one reason:

- `coinFreeBad_prob_le`, and `coinFree_prune_of_selfTwisted` for a Cantor basis, go through
  `CoinFreeBound.coinFree_of_indep`: the columns and the values are jointly independent **as
  functionals of the final words**, and then the lane weights do not matter. Here that is 91
  functionals of 64 words. `keySwitch_not_linearIndependent_final` (LEAN) covers this path only.
- The tier 2 bound goes through `coinFree_of_simple` → `coinFree_of_pairs` (and through the
  first bound when two positions of level 0 are in one block). `coinFree_of_simple` is
  applicable here: it asks `queries₀ ≤ d` and `queries₁ ≤ d` separately, `58 ≤ 64` and
  `33 ≤ 64`. Not available are its hypothesis `hpair` (no two columns closed over the other columns
  and the values) and the count that bounds how often `hpair` fails, `card_closed_le`, which
  needs `|Q| + queries₀ < d`, here `31 + 58 < 64`. When the 31 other columns and the 58 values span
  the 64 final words, both columns of the pair are closed and `hpair` is false (PAPER; the argument
  of candidate 4 below, with one column fewer). The step to replace is `round_indep_of_pairs`,
  which reads lanes 0 and 1 only; a proof here would have to read all four lanes.

*Natural candidates and the smallest counterexample to each.*

1. `CheckRoom` as it is. False: `RoomL` at round 1, 136 > 128 (`keySwitch_not_roomL`, Phase A).
2. `CheckRoom` with `RoomH`. The room holds; `queries_low` is `91 ≤ d ≤ 64`, false for every
   `d` (`Prune.keySwitch_not_queries_low`, LEAN). This is the geometry, not the placement:
   no choice of `(C, H, m₁)` changes `finalWords = 64`.
3. Independence on the final words for the positions actually opened. False by counting
   whenever the unpruned values sit in 32 or more octets, since `33 + 32 > 64`
   (`Prune.keySwitch_not_linearIndependent_final`, LEAN): that is every draw but a negligible
   set, while the check passed on 60,000 of 60,000 (MEASURED). So the condition is far from
   necessary at this geometry, and no weakening of it by a constant helps.
4. "No opened column is closed over the other columns and the values" (`Closed`,
   `card_closed_le`). The count of closed positions needs `|Q| + queries₀ < d`, here
   `32 + 58 = 90 ≥ 64`; when the 90 functionals span the 64 final words every position is
   closed, so the criterion rejects every draw (PAPER).
5. Counting bad positions by degree (PAPER in Phase C; LEAN since S94, §9.5). Fix the values
   and 32 columns; the last column `x` is bad when a `4 × 4` minor of polynomials of degree `< 32`
   in `x` vanishes, at most `4 · 31 = 124` positions **if** some minor is not the zero polynomial,
   which I could not prove; that would give `33 · 124 / 8160 = 0.50` per attempt. The missing step
   is in `keyswitch-completeness.md` §9: put the columns not yet placed at infinity, where
   they are coordinate functionals, and the minor has a leading coefficient that is a
   determinant known not to vanish. Counting by a value instead
   gives more than 1 (`58 · 382 / 8135`). And no count that ignores which singles the
   pruning drops can go below `queries₀ · queries₁ / N₁ = 0.23`: for a basis equal to its
   twist the bad columns are exactly the 58 octets of the values.

*What the statement is.* At round 0, with `w_y = (1, Ŝ₁ y) ⊗ (1, Ŝ₂ y)` the lane weights of
the value at `y`, `c(t_y)` its functional of the final words and `a(x)` that of a column: no
nonzero `λ` with `Σ_y λ_y w_y ⊗ c(t_y) ∈ F⁴ ⊗ span a(R)`. Equivalently, for
`Rel = {λ : Σ λ_y c(t_y) ∈ span a(R)}` (dimension at least `58 − 31 = 27`), no nonzero `λ`
with `λ`, `Ŝ₁·λ`, `Ŝ₂·λ`, `Ŝ₁Ŝ₂·λ` all in `Rel`. By dimension this is `27 − 3·31 < 0`, so
nothing forces a failure, and none was measured. But `Rel` compares the columns, in the basis
`β`, with the values, in the basis twisted three times, and `cantor.md` §2 found that such a
comparison is a statement about the field modulus already at `2^15`. I found no argument
that counts the positions where it fails (PAPER; this is the precise obstacle).

Rounds 1 and 2 are within reach of the existing technique (62 and 47 functionals of the
final words): with `coinFree_of_indep` applied to the carried singles and the count of
closed positions, about `Pr[two opened positions of level 0 differ in bit 0] · 29 · 33 / 8160
≈ 0.205 · 0.117 = 0.024` (PAPER, not done: without round 0 it bounds nothing).

**(e) What a different member, or a different geometry, would need.**

- No member of the placement family helps: (d).2.
- For the bounds that exist: `finalWords ≥ queries₀ + queries₁ = 91`, that is 128 final words
  at these query counts (one fold less; a change of the ladder `4-7~12-11`, with `lanes₁ = 3`
  kept), or at most 64 queries in all. Then `coinFreeBad_prob_le` gives
  `58 · 33 / 8160 = 0.235` per attempt at trees of `2^13` positions, and the tier 2 formula
  gives more (`0.36`), so `(0.235 + 2/10^30)^c + ε`: `2^-134` at `c = 64`. A small bound per
  attempt needs `queries₀ · queries₁ ≪ N₁`, which a `2^13` tree with 58 and 33 queries does
  not have.
- A basis equal to its twist does not help by itself: `coinFree_prune_of_selfTwisted` also
  assumes `queries₀ + queries₁ ≤ d`. For such a basis round 0 looks like a degree count
  (sketch only, not checked: `Rel` is then a Reed–Solomon dual, and `Ŝ₂² + Ŝ₂ = c·t` turns
  "`λ` and `Ŝ₂·λ` in `Rel`" into a polynomial identity of odd against even degree).
- Otherwise: the conditional statements of (c), with the measured rate as the evidence for
  `pS`, as the `_indep_` forms have `CoinFreeIndepPruned` at the other sizes.

**Files.** `GoodProbLevelHalf.lean` (new; the proof of `good_fail_prob_le` with the new
count, generated from it by scratch `gen/half.py`), `KeyOpeningSwitch.lean` (new;
`gen/switch.py`), `KeyOpeningSwitchRom.lean` (new; `gen/switch_rom.py`). Docstring-only
edits, to say "no unconditional completeness" and to point here: `KeyOpeningRoom.lean`,
`KeyOpeningComplete.lean`, `KeyOpeningRust.lean`, `KeyOpeningRom.lean`,
`KeyOpeningRomComplete.lean`, `KeyOpeningRomPallas.lean`, `KeyOpeningInstance.lean`. The
docstring of `KeyOpeningRomComplete.lean` and of `keySwitch_rom_successOnly_finite_security`
had said that the loop of level 0 has no useful bound at its cap; that was wrong and is
removed.

Not done: any bound on `coinFreeBadPruned` at the key switch, for any round; the
circuit-fact (Pallas) form and an instance of the conditional statements; an experiment
beyond the 60,000 draws of the harness.

Build: 276 modules, the four scripts pass (322 endpoints pinned). Of the 238 files that
existed before Phase C, five changed, in docstrings only (checked with comments stripped).

### 9.5 S94, S97: a degree count for the positions, and completeness at the key switch (DONE, weak constant)

**Outcome (2026-12-26; constants revised in S97 after review 12).** The paper proof of
`keyswitch-completeness.md` §9 is formalized, with the differences listed below. The key switch
has completeness of the retry policy, statement 2 of three, **with no hypothesis on the
positions**: one attempt fails with probability at most `2801/10^4`, `c` attempts with
`(2801/10^4)^c + 1/2^152`, below `1/2^128` from `c = 70`. The other hypotheses of the endpoints
stay (the facts on the compiled circuit, the caps of the model). The constant is weak: the
measured rate of the positions is about `1.9·10^-6` (MEASURED, the note), and the sharp form,
`68/10^6` per attempt, is conditional on `CoinFreeIndepPruned` (LEAN, conditional). No statement
older than S94 changed.

**The generic theorem (LEAN, `CoinFreeDegree.lean`).** For a field `B` of characteristic 2,
`β : ℕ → B`, every geometry `G` and placement `S`:

```
theorem coinFreeBadPruned_degree_prob_le (S : Placement G) {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL : G.lanes₁ < n)
    (h1n : 1 < n) (hdn : d * 2 ^ G.lanes₁ ≤ 2 ^ n) (hdq : d + G.queries₁ ≤ 2 ^ n)
    (hdm : d + G.queries₁ ≤ G.finalWords)
    (hN : ∀ u : Final B G,
      (∀ i : Fin G.finalWords, d + G.queries₁ ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (h₀ : G.queries₀ ≤ N₀) (h₁ : G.queries₁ ≤ N₁) (hN₀ : N₀ ≤ 2 ^ n)
    (hN₁ : N₁ ≤ 2 ^ n) (hq₀ : 0 < G.queries₀) (hroom : G.queries₀ * 2 ≤ d * 2 ^ G.lanes₁) :
    (patternLaw N₀ N₁ h₀ h₁).toOuterMeasure (Prune.coinFreeBadPruned β S N₀ N₁) ≤
      (G.queries₁ * (d * 2 ^ (G.lanes₁ - 1))) / (N₁ + 1 - G.queries₁) +
        (G.queries₀ * (G.queries₀ - 1) / 2) / (N₀ + 1 - G.queries₀) *
          ((G.queries₁ * (d * (2 ^ (G.lanes₁ - 1) - 1))) / (N₁ + 1 - G.queries₁))
```

(the numerators and denominators are natural numbers cast to `ℝ≥0∞`, with truncated
subtraction and division as written). `coinFreeBad_degree_prob_le` is the same bound for the
unpruned set `coinFreeBad`; the pruned form follows by `Prune.coinFreeBadPruned_subset`.

**`d` is a free parameter, and the least `d` is the best (S97; review 12, S1).** The right-hand
side grows with `d`. The hypotheses on `d` are `hdm`, `hN`, the sizes, and the room condition
`hroom`. With `d < finalWords − queries₁` the columns at infinity are the coordinates
`d, …, d + queries₁ − 1`, the count runs on the vectors supported on the first `d + queries₁`
coordinates (`lowSub`), and independence on a subspace gives independence on the space
(`linearIndependent_domRestrict_mono`). Each column then costs `2^L · d` positions. So the paper's
choice `d = m_1 − q_1` is the worst admissible one, and the best is
`d = ⌈queries₀ · 2 / 2^lanes₁⌉`:

| size | least `d` | bound of this theorem | the Lean already has |
| --- | ---: | ---: | --- |
| key switch | 15 (14 fails `hroom`: `116 ≤ 112`) | `0.2796 ≤ 7/25` | nothing else |
| `2^15` | 10 | `0.0172` | smaller (tier 2) |
| `2^16` | 10 | `0.0086` | `101/10^6` to `154/10^6` at the three keys of `2^16` words |
| `2^17` | 10 | `0.0043` | `30/10^6` at IronwoodJoinSplit with five inputs |

(*computed*, exact rationals, for the last three rows, at the full-message geometries of
`2^16` and `2^17` words; the per-key openings were not computed again.) So the re-choice of `d` improves nothing
at `2^15`, `2^16`, `2^17`. At the key switch `d = 31` gave `0.5779 ≤ 289/500` and a cap of 162;
those were the constants of S94 and are gone from the tree. No count that ignores the basis
goes far below this: the theorem bounds the unpruned set for every independent basis, and for
a basis equal to its twist that set has probability about `q_0 q_1 / N_1 = 0.23` (PAPER, §9.4
(d) 5). `4 · 15 = 60` is just above `q_0 = 58`.

**What is hypothesis.** On the basis: linear independence of `β 0, …, β (n-1)` over `ZMod 2`,
and sizes (`N₀, N₁ ≤ 2^n`, `d · 2^lanes₁ ≤ 2^n`, `d + queries₁ ≤ 2^n`, `1 < n`, `lanes₁ < n`).
The field modulus is not used. On the geometry: `d + queries₁ ≤ finalWords`, the first
`d + queries₁` final words are outside the block pads (`hN`; at the key switch there is no
block pad and `hN` holds for every `d`), `0 < queries₀` (used, not needed mathematically), and
one room condition, `queries₀ · 2 ≤ d · 2^lanes₁` (the note's three, `q_0`'s classes `≤ 4d`,
quads `≤ 2d`, octets `≤ d`, follow from it by halving). At the key switch all of them are
closed terms (`decide`), with `linearIndependent_beta128`. Edge cases: at `lanes₁ = 0` the
event is empty and the bound is `E`, sound and not sharp; at `lanes₁ = 1` the second term is 0.

**The proof in Lean and the paper proof.** Same mathematics as §9.1–§9.3 of the note. This is
the one list of the differences; the pin comment, the dated lines of the note and the log
refer to it.

1. *The positions are sets.* `patternLaw` draws two uniform sets of distinct positions
   (`posLaw`, uniform on `PosSet P q`), not sequences. The note's step "the `s`-th column is
   uniform on `N_1 − s + 1` positions given the earlier ones" is replaced by a double count
   over sets: if every good set `Q` of size `s` has at most `D s` positions `y ∉ Q` with
   `Q ∪ {y}` bad, then the bad sets of size `q` are at most
   `(Σ_{t<q} D t) · C(P, q) / (P + 1 − q)` (`card_not_good_le`, `posLaw_not_good_le`, by
   `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`). No law of sequences and no
   conditioning appear. Independence of the two levels is the product law
   (`prodLaw_prob_le_mix`).
2. *The excluded points.* The note passes from a nonzero leading coefficient to "at most
   `4d` roots" after dividing the determinant by `Z = Π (X − x_j)` over the columns already
   placed. In Lean there is no division: the determinant (`2^L × 2^L`, entries of degree
   `≤ d + s`, so degree `≤ 2^L (d + s)`) vanishes to order `2^L` at each earlier column, and
   `card_roots_sdiff_add_le` counts the other roots, `≤ 2^L (d + s) − 2^L s = 2^L d`
   (`stage_step`). The leading coefficient is the determinant of the identity times the
   leading coefficient of the novel polynomial of index `d + s` (`coeff_det_of_natDegree_le`,
   `natDegree_Xpoly`), never zero.
3. *"`G_(s−1)` says `L^(d)` is injective"* is realized as: an independent family has dual
   vectors (`exists_dual_vector`), and replacing `2^L` members of an independent family keeps
   it independent when the `2^L × 2^L` matrix of the new members on the dual vectors of the
   old ones is invertible (`linearIndependent_replace`). The columns "at infinity" are the
   coordinate functionals `d + k` (`stageFam`, `slotRow`).
4. *The base case* (§9.1, all columns at infinity) is an interpolation in the twisted basis
   (`stage_zero`, through `evalPt_shiftPoint_eq_tabEv` and `linearIndependent_twistBasis`),
   not a Vandermonde determinant.
5. *`d` is free* (above): the note fixes `d = m_1 − q_1`.
6. *The pruning is not used*, and *one room condition* implies the note's three.
7. *"For every basis"* needs `β 0, …, β (n − 1)` linearly independent over `ZMod 2`.
8. *The mix of the rounds.* The note's `q_1 · d · (4 + 2·P_2 + P_4)/(N_1 − q_1 + 1)` separates
   the second and third rounds. The Lean charges both to one event, "two opened positions of
   level 0 have the same value of `Shat β 1`" (`posLaw_not_coinFree_le_of_no_pair`: without
   it the later rounds carry no single), with the bound
   `P₂ ≤ (q_0 (q_0 − 1)/2)/(N_0 + 1 − q_0)` from the same double count. So the bound is
   `q_1 d (2^(L−1) + P₂ (2^(L−1) − 1))/(N_1 + 1 − q_1)`: at the key switch and `d = 15`,
   `1980/8160 + (1653/8135)(1485/8160) = 0.27963`. The note's mix (its quad event `P_4` and its
   `P_2 = 0.2018`) is NOT formalized; at `d = 15` it would give `0.267`, and the cap would stay
   near 70.

**The five points of the S94 brief.** (i) The Lean predicate: `coinFreeBadPruned ⊆ coinFreeBad`
is a theorem, and the bound is proved for the unpruned `coinFreeBad` with its actual columns
(`rows₁ = typeVal β 0 finalWords`) and singles (`fixedSingles = shiftPoint β 0 lanes₁
finalWords`), through `CoinFree` round by round (`posLaw_not_round_le`,
`posLaw_not_coinFree_le`). (ii) Degrees: `natDegree_Xpoly` for every basis independent over
`ZMod 2`; the relations `v = Q(u)`, `t = T(u)` are not needed as polynomial identities, only
`xVal_two_pow_mul` (the value at a twisted position is a novel polynomial of the twisted basis
in `Shat β k`). (iii) and (iv): items 2, 3 and 1 above. (v) The constants: items 5 and 8.

**The key switch (LEAN).** "Nothing" in the last column means no hypothesis at all; the
exhaustion forms have no hypothesis *on the positions*.

| Statement | Bound | Conditional on |
| --- | --- | --- |
| `Prune.keySwitch_coinFreeBadPruned_degree_prob_le` | `7/25` (`d = 15`) | nothing |
| `Recovery.keySwitch_attempt_fail_degree_prob_le` | `7/25 + keySwitchAttemptRest p` | `hz`, base field |
| `Recovery.keySwitch_rom_exhaustion_degree_prob_le` | `(2801/10^4)^c + 1/2^152`, `c ≤ 2^10` | as `keySwitch_rom_exhaustion_prob_le_of` without `hatt` (`TF`, `hT`, `hcb`, `hnc`, `hcbits`, `hsp`, `hsf`, header, encodings); base field |
| `Recovery.keySwitch_rom_exhaustion_degree_cap_prob_le` | `1/2^128`, `70 ≤ c ≤ 2^10` | the same |
| `Recovery.keySwitch_pallas_rom_exhaustion_degree_prob_le` | `(2801/10^4)^c + 1/2^152` | facts on the compiled circuit (assumed) in place of `TF`; still `hT`, `hcb`, `hnc`, `hcbits`, `hsp`, `hsf` and the base field (the profile is a parameter) |
| `Recovery.keySwitchKey_profile_exhaustion_prob_le` | `(2801/10^4)^c + 1/2^152` | at `Profile.keySwitchKey`; circuit facts assumed, trace-dual basis, header, encodings |
| `Recovery.keySwitchKey_profile_exhaustion_cap_prob_le` | `1/2^128`, `70 ≤ c ≤ 2^10` | the same |
| `Recovery.keySwitch_sim_attempt_fail_degree_prob_le`, `keySwitch_sim_view_exists` | `2801/10^4`; a view for some randomness | `hT`, `hcb`, `hnc`, `hcbits`, `hsp`, `hsf`, base field |
| `Recovery.keySwitchKey_profile_sim_view_exists` | a view for some randomness | nothing |
| `Recovery.keySwitchKey_instance_exhaustion_prob_le`, `exists_keySwitchKey_profile_instance_complete` | both statements at the profile, empty circuit | a trace-dual basis (exists) |
| `Prune.keySwitch_extraWide_prob_le` | `67/10^6` (the sum of `wideBound` is `6.69·10^-5`) | nothing |
| `Recovery.keySwitch_attempt_fail_indep_prob_le` | `67/10^6 + keySwitchAttemptRest p` | `CoinFreeIndepPruned beta128 keySwitchS (2^13) (2^13) 5` |
| `Recovery.keySwitch_rom_exhaustion_indep_prob_le`, `keySwitch_pallas_rom_exhaustion_indep_prob_le` | `(68/10^6)^c + 1/2^152` | the same hypothesis |

With the view of the simulator and the instance (S97; review 12, S3) the key switch has the
statements of kind (2) that the four other production keys have in `KeyProfilesRom.lean`. All
are for the designed prover with the caps of the model, the pruned check and the reject of a
zero coin.

**Not done.** The note's sharper mix (item 8). A proof of `CoinFreeIndepPruned` at any size.
Forms for every order of the pad words or the order of the Rust (`KeyProfilesOrder.lean` has
them for the batched keys only; this key has one product). A profile form of the `_indep_`
statement (the other keys have none either).

**Files.** New in S94: `DegreeCount.lean` (linear algebra, determinants of polynomials, the
double count), `CoinFreeDegreeStep.lean` (the stage families, one column back from infinity, the
base case), `CoinFreeDegree.lean` (rounds, the two levels, the generic theorem),
`KeyOpeningSwitchDegree.lean` (the key switch; scratch `degree15/gen/switch_degree.py`),
`KeyProfilesSwitchDegree.lean` (the prover at pad addresses, the profile, the simulator, the
instance; `degree15/gen/profile_degree.py`). Docstring-only edits in S94 and S97, to replace
"no unconditional completeness at the key switch" by a pointer and to fix what review 12
lists: `KeyOpeningSwitch.lean`, `KeyOpeningSwitchRom.lean`, `KeyOpeningRom.lean`,
`KeyOpeningRomComplete.lean`, `KeyOpeningComplete.lean`, `KeyOpeningRomPallas.lean`,
`KeyOpeningInstance.lean`, `KeyProfilesRom.lean`, `KeyProfilesOrder.lean` (three docstrings on
`rustArity`); comments of `TrustBoundary.lean`. The scratch generators of Phases B and C were
not regenerated and are stale for those sentences.

Build (S97): `leap build PQZcash MetaCheck CensusCheck --wfail` passes, 286 modules; the four
scripts pass (286 modules covered, 0 csimp, 372 endpoints pinned, no umbrella import). 58 pins
in the S94 block. S97 changed statement texts of S94's own declarations only (the constants
`7/25`, `2801/10^4`, 70); every other file that changed did so in docstrings only (checked with
comments stripped). No `sorry`, `native_decide` or axiom.

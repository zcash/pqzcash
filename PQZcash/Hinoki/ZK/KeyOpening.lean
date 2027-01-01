module

public import PQZcash.Hinoki.ZK.LayoutSFamily
public import PQZcash.Hinoki.ZK.RecoveryS
public import PQZcash.Hinoki.ZK.CompactS

@[expose] public section

/-!
# The opening of a key: a geometry, a placement and where the data sit

The statements about the compact opening take a geometry `G`, a placement `S` and a data
layout `D`. `RecoveryS.lean` gives them at one size, `2 ^ 15` words. A `KeyOpening` holds what
a key fixes: the geometry, the placement, the number of words of the model, the number of
words before the data, and the data layout of every tail of the words. `KeyOpening.dataOf`
places `n` committed words on the last `n` words of the model, under one inequality:
`n + region ≤ words`.

## The zero-suffix layout and the prefix model

The Rust lays the message of `2 ^ n` words out in three parts (`notes/s-trailing-zero.md`,
section 1): a region of `PAD_WORDS` pads, 3072 words, then the data rounded up to whole blocks
of 128 words, then a zero suffix. The first two parts are the *occupied prefix*, of `E` words;
`E / 128` is the number of occupied blocks. The prover refuses a message that is not zero after
`E`, sends the first `E / 128` words of the final message, and the verifier pads them with
zeros.

The openings below model the occupied prefix only (the *prefix model*,
`notes/s-trailing-zero.md`, section 5.1):

* `finalWords` is `E / 128`. It is both the length of the final message of the model and the
  number of final words the Rust sends. It is not the domain `2 ^ (n - 7)` of the Rust's final
  polynomial.
* `Words B G`, the words of the model, are the `128 * finalWords = E` occupied words. The
  zero words after them are public and outside the model. `ZeroSuffix.lean` shows that they need
  no cover: coverage on the message extended by zeros is coverage on the prefix for the
  observations read on extended words. `ZeroSuffixRows.lean` shows that these are the
  observations of the model, with zero final rows after the model's.
* `region` is the pad region, 3072 words, and `words` is `E`, so `dataOf` puts the data on the
  last words of the prefix, at the Rust's `data_start = message_end - data_words`.

So every result at these openings is about the prefix model. `ZeroSuffix.lean` proves that the
message and the final message are the zero extensions of the model's, `ZeroSuffixRows.lean` that
the disclosures of the message, read on extended words, are the model's, and
`ZeroSuffixHiding.lean` hiding of one attempt on the message. That the Rust's prover commits to the
zero extension of the model's words is a reading of `compact_mask.rs`.

An opening therefore serves one key: `E` depends on the data words through `⌈n / 128⌉`, and the
queries depend on `E` through the code dimension (`RecoveryPolicyBits.lean`). The occupancy
theorems say exactly which data lengths an opening serves.

## The fixed placement

Every opening below except `recovery15` is a member of the family of `LayoutSFamily.lean` with
one rule (`notes/fixed-placement.md`): the region is the Rust's 3072 pad words, 24 blocks; the
cube is its first 1280 words, the 10 blocks that hold fresh pads only; the 14 blocks after it
are home blocks; the lane-pad blocks run up to block 88, and every later block is a block-pad
block. In common `a71b2fe4`, `pcs/beep/fixed_mask.rs` derives the width from
the folds. Both audited keys use blocks of 128 words. The key switch has 53 occupied blocks, fewer than 88, so all its blocks after the home
blocks are lane-pad blocks.

## The openings

| Opening | Words `E` | Final | Queries | DEEP counts | `C, H, m₁` | Region | Pads | Later |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `recovery15` | 32768 | 256 | 37, 28 | `6,6,5,5`; `5,5,5` | 8, 8, 80 | 2048 | | |
| `joinSplit2` | 34048 | 266 | 32, 25 | `3,3,3,3`; `3,2,2` | 10, 14, 88 | 3072 | 2082 | 1007 |
| `orchardRecovery` | 37632 | 294 | 33, 26 | `3,3,3,3`; `3,3,3` | 10, 14, 88 | 3072 | 2110 | 1062 |
| `saplingRecovery` | 55040 | 430 | 36, 28 | `3,3,3,3`; `3,3,3` | 10, 14, 88 | 3072 | 2246 | 1260 |
| `joinSplit5` | 72448 | 566 | 33, 26 | `3,3,3,3`; `3,3,3` | 10, 14, 88 | 3072 | 2382 | 1334 |
| `keySwitch` | 6784 | 53 | 54, 32 | `3,3,3,3`; `2,2,2` | 10, 14, 53 | 3072 | 1624 | 1193 |

`KeyOpening.recovery15` is the designed `recoveryS` with `recoveryData`, unchanged; every word
of its message is occupied.

A sixth production key with 8 lanes at level 1, the Orchard key switch, has its opening in
`KeySwitchOrchard/Opening.lean`, with the same member `10, 14, 88` of the family; the files of
`KeySwitchOrchard/` state at it what the files after this one state at the openings above.

**The keys in "How Hinoki Works".** IronwoodJoinSplit with two and with five inputs are the signed
Recovery 2×2 and 5×5 keys of the key table of "How Hinoki Works" (`crates/hinoki/docs/writeup.typ`
of zakura-core/common, at `133038b9`): 30916 and 69332 data words, 266 and 566 final words, and
32 + 25 and 33 + 26 queries in the two trees, as here. OrchardRecovery and SaplingRecovery are not
in that table. The key switch here is the key switch authorization key, not the writeup's key
switch validity key, which folds its second level by `s = 16`. The writeup's Bonsai payment keys
are not covered.

**Where the numbers come from.** The data words of the keys, 30916, 34525, 51932, 69332 and
3692, were measured by the key probe of `notes/key-profiles-tz.md` at `9e958c4c`, and are the
same at `9193b6fe` (`notes/key-profiles-3072.md`), except SaplingRecovery's, which is 51931 there
and 51932 at upstream `18b3a519` (one more witness word, from the public withdrawal limit of
upstream `dfe5dda7`); its blocks are the same.

* At the four Recovery keys `E` is the Rust's `message_end` with 3072 pad words. Measured: JS2's
  numbers come from the trace capture at common `a71b2fe4` (`TraceRefinement/STATUS.md`). The
  other three keys have no trace capture; a key probe of common `a71b2fe4` built each production
  key and printed its policy (`notes/fixed-placement.md`, section 3): 34525, 51932 and 69332 data
  words, the final words, queries and DEEP counts of the table, and `view_count` 1064, 1262 and
  1336. Proved: the counts in this file follow from the literals of the geometries by `decide`,
  and the DKT26 policy at these data words gives the geometries of the three openings
  (`TraceRefinement.Internal.orchard_geometry`, `sapling_geometry`, `js5_geometry`). That the
  Lean policy is the Rust's is a reading.
* The key switch uses the fixed layout at common `a71b2fe4`. The 3692 data words fill
  29 blocks after the 24 reserved blocks. The DKT26 schedule leaves room for all three
  grouped checks at this size (`KeyOpeningSwitch.lean`). The accepted trace comparison
  is in `TraceRefinement/Internal/ZK.lean`.

## What is proved

* `KeyOpening.dataOf`; `KeyOpening.fit_of_occupied` and `KeyOpening.dataStart_of_occupied`:
  under the occupancy equation the data fit, and they start in the block after the region.
  Both are the case of 128 words of `fit_of_occupied_block` and `dataStart_of_occupied_block`,
  which take the number of words of a block.
* Per opening: the occupancy (`joinSplit2_occupied`, …, `keySwitch_occupied` for the
  data lengths it serves), the numbers of pads and of disclosed values.

This file says nothing about hiding or about how often the public check passes.
-/

namespace PQZcash.Hinoki.ZK

open Disclosures

namespace Disclosures.Geometry

/-- The geometry of IronwoodJoinSplit with two inputs, `2 ^ 16` words: 16 and 8 lanes, 266
final words (the occupied blocks), DEEP counts `3, 3, 3, 3` and `3, 2, 2`, 32 and 25 queries. -/
def joinSplit2 : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 266
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 2, 2]
  queries₀ := 32
  queries₁ := 25
  pins := 2
  switchPins := 2

/-- The geometry of OrchardRecovery, `2 ^ 16` words: 294 final words (the occupied blocks), DEEP
counts `3, 3, 3, 3` and `3, 3, 3` (the DKT26 schedule), 33 and 26 queries. Measured, with no trace
capture: the key probe of common `a71b2fe4` printed these numbers for the production key at
34525 data words. Proved: the DKT26 policy at these data words gives them
(`TraceRefinement.Internal.orchard_geometry`). -/
def orchardRecovery : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 294
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 3, 3]
  queries₀ := 33
  queries₁ := 26
  pins := 2
  switchPins := 2

/-- The geometry of SaplingRecovery, `2 ^ 16` words: 430 final words (the occupied blocks), DEEP
counts `3, 3, 3, 3` and `3, 3, 3` (the DKT26 schedule), 36 and 28 queries. Measured, with no trace
capture: the key probe of common `a71b2fe4` printed these numbers for the production key at
51932 data words. Proved: the DKT26 policy at these data words gives them
(`TraceRefinement.Internal.sapling_geometry`). -/
def saplingRecovery : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 430
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 3, 3]
  queries₀ := 36
  queries₁ := 28
  pins := 2
  switchPins := 2

/-- The geometry of IronwoodJoinSplit with five inputs, `2 ^ 17` words: 566 final words (the
occupied blocks), DEEP counts `3, 3, 3, 3` and `3, 3, 3` (the DKT26 schedule), 33 and 26
queries. Measured, with no trace capture: the key probe of common `a71b2fe4` printed these
numbers for the production key at 69332 data words. Proved: the DKT26 policy at these data words
gives them (`TraceRefinement.Internal.js5_geometry`). -/
def joinSplit5 : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 566
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![3, 3, 3]
  queries₀ := 33
  queries₁ := 26
  pins := 2
  switchPins := 2

/-- The measured key switch. Both trees have 8192 positions. The two DEEP
vectors specify the number of samples before each fold. -/
def keySwitch : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 53
  deep₀ := ![3, 3, 3, 3]
  deep₁ := ![2, 2, 2]
  queries₀ := 54
  queries₁ := 32
  pins := 2
  switchPins := 2

/-- An opening of IronwoodJoinSplit with two inputs discloses `1007` values after the two pins:
the Rust's `view_count` 1009 less the two binding evaluations. -/
theorem joinSplit2_laterCount : joinSplit2.laterCount = 1007 := by decide

/-- An opening of OrchardRecovery discloses `1062` values after the two pins (`view_count`
1064). -/
theorem orchardRecovery_laterCount : orchardRecovery.laterCount = 1062 := by decide

/-- An opening of SaplingRecovery discloses `1260` values after the two pins (`view_count`
1262). -/
theorem saplingRecovery_laterCount : saplingRecovery.laterCount = 1260 := by decide

/-- An opening of IronwoodJoinSplit with five inputs discloses `1334` values after the two pins
(`view_count` 1336). -/
theorem joinSplit5_laterCount : joinSplit5.laterCount = 1334 := by decide

/-- An opening of the key switch discloses `1193` values after the two pins (`view_count`
1195). -/
theorem keySwitch_laterCount : keySwitch.laterCount = 1193 := by decide

end Disclosures.Geometry

namespace LayoutS

/-- The opening of a key: a geometry, a placement, the number `words` of words of the model, the
number `region` of words before the data, and for each `start` between them the layout of the
words from `start` on as data. -/
structure KeyOpening where
  /-- The geometry. -/
  G : Geometry
  /-- The placement of the pads. -/
  S : Placement G
  /-- The number of words of the model: the occupied prefix of the message, after which every
  word of the message is zero. For `recovery15` it is the whole message. -/
  words : ℕ
  /-- The number of words before the first word that may hold data. -/
  region : ℕ
  /-- The words from `start` on, as data. -/
  tail : ∀ start, region ≤ start → start ≤ words → DataLayout S (Fin (words - start))

namespace KeyOpening

variable {ι : Type*}

/-- The layout of `n` committed words on the last `n` words of the model: the word that `e`
numbers `i` is at the word `words - n + i`. It needs `n + region ≤ words`. When the words of the
opening are the occupied prefix of the `n` data words (`fit_of_occupied`), the first data word
is the Rust's `data_start = message_end - data_words`. -/
def dataOf (O : KeyOpening) {n : ℕ} (e : ι ≃ Fin n) (h : n + O.region ≤ O.words) :
    DataLayout O.S ι :=
  (O.tail (O.words - n) (by omega) (by omega)).comap (fun d => (e d).cast (by omega))
    fun _ _ h => e.injective (Fin.cast_injective _ h)

/-- **The data fit under the occupancy equation, for blocks of any size.** If the region and
the `n` data words rounded up to blocks of `b` words make the words of an opening, the data fit.
The block of an opening has `16 * 2 ^ lanes₁` words: 128 at 8 lanes of level 1
(`fit_of_occupied`) and 256 at 16 lanes. The hypothesis is the occupancy equation of the
zero-suffix layout, `message_end = words`; the conclusion is the hypothesis of `dataOf`. -/
theorem fit_of_occupied_block (O : KeyOpening) {b n : ℕ} (hb : 0 < b)
    (h : O.region + b * ((n + (b - 1)) / b) = O.words) : n + O.region ≤ O.words := by
  have h₁ := Nat.div_add_mod (n + (b - 1)) b
  have h₂ := Nat.mod_lt (n + (b - 1)) hb
  omega

/-- **The data start in the first block after the region, for blocks of any size.** Under the
occupancy equation with blocks of `b` words, fewer than `b` words of the model lie between the
region and the data. -/
theorem dataStart_of_occupied_block (O : KeyOpening) {b n : ℕ} (hb : 0 < b)
    (h : O.region + b * ((n + (b - 1)) / b) = O.words) :
    O.region ≤ O.words - n ∧ O.words - n < O.region + b := by
  have h₁ := Nat.div_add_mod (n + (b - 1)) b
  have h₂ := Nat.mod_lt (n + (b - 1)) hb
  omega

/-- If the region and the `n` data words rounded up to blocks of 128 make the words of an
opening, the data fit. The hypothesis is the occupancy equation of the zero-suffix layout,
`message_end = words`; the conclusion is the hypothesis of `dataOf`. It is
`fit_of_occupied_block` at blocks of 128 words. -/
theorem fit_of_occupied (O : KeyOpening) {n : ℕ}
    (h : O.region + 128 * ((n + 127) / 128) = O.words) : n + O.region ≤ O.words :=
  O.fit_of_occupied_block (b := 128) (by norm_num) h

/-- Under the occupancy equation the data start in the first block after the region: at most
127 words of the model lie between the region and the data, as in the Rust, where those words
are mask-only. It is `dataStart_of_occupied_block` at blocks of 128 words. -/
theorem dataStart_of_occupied (O : KeyOpening) {n : ℕ}
    (h : O.region + 128 * ((n + 127) / 128) = O.words) :
    O.region ≤ O.words - n ∧ O.words - n < O.region + 128 :=
  O.dataStart_of_occupied_block (b := 128) (by norm_num) h

/-- The opening at `2 ^ 15` words: the placement `recoveryS` and the layout `recoveryData`. -/
def recovery15 : KeyOpening where
  G := Geometry.recovery
  S := recoveryS
  words := 32768
  region := 2048
  tail := recoveryData

/-- At `2 ^ 15` words the data fit if and only if there are at most `30720` committed words. -/
theorem recovery15_fit (n : ℕ) : n + recovery15.region ≤ recovery15.words ↔ n ≤ 30720 := by
  change n + 2048 ≤ 32768 ↔ _
  omega

end KeyOpening

/-- The opening of a member of the family: its placement, `128` words for each final word, and
the cube and home blocks before the data. -/
def Family.opening {G : Geometry} (A : Family G) : KeyOpening where
  G := G
  S := A.placement
  words := A.words
  region := A.region
  tail := A.data

/-! ## The members of the fixed placement -/

/-- The member of the fixed placement at IronwoodJoinSplit with two inputs: 10 cube blocks, 14
home blocks, lane-pad blocks up to block 88, block-pad blocks up to the last occupied block
265. -/
def Family.joinSplit2 : Family Geometry.joinSplit2 where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 14
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the fixed placement at OrchardRecovery: 10 cube blocks, 14 home blocks,
lane-pad blocks up to block 88. -/
def Family.orchardRecovery : Family Geometry.orchardRecovery where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 14
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the fixed placement at SaplingRecovery: 10 cube blocks, 14 home blocks,
lane-pad blocks up to block 88. -/
def Family.saplingRecovery : Family Geometry.saplingRecovery where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 14
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the fixed placement at IronwoodJoinSplit with five inputs: 10 cube blocks, 14
home blocks, lane-pad blocks up to block 88. -/
def Family.joinSplit5 : Family Geometry.joinSplit5 where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 14
  laneEnd := 88
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the fixed placement at the key switch: 10 cube blocks, 14 home blocks, and
lane-pad blocks up to the 53 occupied blocks (the last is block 52). No block has a block pad. -/
def Family.keySwitch : Family Geometry.keySwitch where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 14
  laneEnd := 53
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The fixed placement at IronwoodJoinSplit with two inputs: blocks `0..9` cube, `10..23`
home, `24..87` lane-pad, `88..265` block-pad. -/
def joinSplit2S : Placement Geometry.joinSplit2 := Family.joinSplit2.placement

/-- The fixed placement at OrchardRecovery: blocks `0..9` cube, `10..23` home, `24..87`
lane-pad, `88..293` block-pad. -/
def orchardRecoveryS : Placement Geometry.orchardRecovery := Family.orchardRecovery.placement

/-- The fixed placement at SaplingRecovery: blocks `0..9` cube, `10..23` home, `24..87`
lane-pad, `88..429` block-pad. -/
def saplingRecoveryS : Placement Geometry.saplingRecovery := Family.saplingRecovery.placement

/-- The fixed placement at IronwoodJoinSplit with five inputs: blocks `0..9` cube, `10..23`
home, `24..87` lane-pad, `88..565` block-pad. -/
def joinSplit5S : Placement Geometry.joinSplit5 := Family.joinSplit5.placement

/-- The fixed placement at the key switch: blocks `0..9` cube, `10..23` home, `24..52`
lane-pad. -/
def keySwitchS : Placement Geometry.keySwitch := Family.keySwitch.placement

namespace KeyOpening

/-- The opening of IronwoodJoinSplit with two inputs: 34048 occupied words, region 3072. -/
def joinSplit2 : KeyOpening := Family.joinSplit2.opening

/-- The opening of OrchardRecovery: 37632 occupied words, region 3072. -/
def orchardRecovery : KeyOpening := Family.orchardRecovery.opening

/-- The opening of SaplingRecovery: 55040 occupied words, region 3072. -/
def saplingRecovery : KeyOpening := Family.saplingRecovery.opening

/-- The opening of IronwoodJoinSplit with five inputs: 72448 occupied words, region 3072. -/
def joinSplit5 : KeyOpening := Family.joinSplit5.opening

/-- The opening of the key switch: 6784 occupied words, region 3072. -/
def keySwitch : KeyOpening := Family.keySwitch.opening

/-- **The opening of IronwoodJoinSplit with two inputs serves exactly the data of 30849 to 30976
words**: for these, and only these, the region and the data rounded up to blocks of 128 occupy
its 266 blocks. The measured 30916 data words are in this range. -/
theorem joinSplit2_occupied (n : ℕ) :
    joinSplit2.region + 128 * ((n + 127) / 128) = joinSplit2.words ↔ 30848 < n ∧ n ≤ 30976 := by
  change 128 * (10 + 14) + 128 * ((n + 127) / 128) = 128 * 266 ↔ _
  omega

/-- **The opening of OrchardRecovery serves exactly the data of 34433 to 34560 words**, which
occupy its 294 blocks. The measured 34525 data words are in this range. -/
theorem orchardRecovery_occupied (n : ℕ) :
    orchardRecovery.region + 128 * ((n + 127) / 128) = orchardRecovery.words ↔
      34432 < n ∧ n ≤ 34560 := by
  change 128 * (10 + 14) + 128 * ((n + 127) / 128) = 128 * 294 ↔ _
  omega

/-- **The opening of SaplingRecovery serves exactly the data of 51841 to 51968 words**, which
occupy its 430 blocks. The measured data words, 51931 at `9e958c4c` and 51932 at upstream
`18b3a519`, are in this range. -/
theorem saplingRecovery_occupied (n : ℕ) :
    saplingRecovery.region + 128 * ((n + 127) / 128) = saplingRecovery.words ↔
      51840 < n ∧ n ≤ 51968 := by
  change 128 * (10 + 14) + 128 * ((n + 127) / 128) = 128 * 430 ↔ _
  omega

/-- **The opening of IronwoodJoinSplit with five inputs serves exactly the data of 69249 to
69376 words**, which occupy its 566 blocks. The measured 69332 data words are in this range. -/
theorem joinSplit5_occupied (n : ℕ) :
    joinSplit5.region + 128 * ((n + 127) / 128) = joinSplit5.words ↔ 69248 < n ∧ n ≤ 69376 := by
  change 128 * (10 + 14) + 128 * ((n + 127) / 128) = 128 * 566 ↔ _
  omega

/-- Rounding the payload to 29 blocks gives exactly this opening. -/
theorem keySwitch_occupied (n : ℕ) :
    keySwitch.region + 128 * ((n + 127) / 128) = keySwitch.words ↔
      3584 < n ∧ n ≤ 3712 := by
  change 128 * (10 + 14) + 128 * ((n + 127) / 128) = 128 * 53 ↔ _
  omega

/-- A shorter payload also fits this fixed placement. For 3692 words the
first word is at 3092, leaving 20 filler words after the reserve. -/
theorem keySwitch_fit (n : ℕ) : n + keySwitch.region ≤ keySwitch.words ↔ n ≤ 3712 := by
  change n + 128 * (10 + 14) ≤ 128 * 53 ↔ _
  omega

/-- The fixed placement at IronwoodJoinSplit with two inputs has `2082` pads. -/
theorem joinSplit2_card_padIdx : Fintype.card joinSplit2S.PadIdx = 2082 :=
  Family.joinSplit2.card_padIdx_eq

/-- The fixed placement at OrchardRecovery has `2110` pads. -/
theorem orchardRecovery_card_padIdx : Fintype.card orchardRecoveryS.PadIdx = 2110 :=
  Family.orchardRecovery.card_padIdx_eq

/-- The fixed placement at SaplingRecovery has `2246` pads. -/
theorem saplingRecovery_card_padIdx : Fintype.card saplingRecoveryS.PadIdx = 2246 :=
  Family.saplingRecovery.card_padIdx_eq

/-- The fixed placement at IronwoodJoinSplit with five inputs has `2382` pads. -/
theorem joinSplit5_card_padIdx : Fintype.card joinSplit5S.PadIdx = 2382 :=
  Family.joinSplit5.card_padIdx_eq

/-- The fixed placement at the key switch has `1624` pads. -/
theorem keySwitch_card_padIdx : Fintype.card keySwitchS.PadIdx = 1624 :=
  Family.keySwitch.card_padIdx_eq

end KeyOpening

end LayoutS

end PQZcash.Hinoki.ZK

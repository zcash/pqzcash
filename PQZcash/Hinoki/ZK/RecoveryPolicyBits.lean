module

public import PQZcash.Hinoki.Spec.Keygen.BeepPolicy

public import PQZcash.Hinoki.ZK.RecoverySites

@[expose] public section

/-!
# The bits of the 18 searches of the opening of Recovery

The schedule `recoveryWorkChains` (`RecoverySites.lean`) takes the number of bits of search
`i` of the opening as a parameter `bb i`. In the Rust these numbers are computed by the policy
of the opening. This file transcribes the formulas of the policy, evaluates them at the policy
of each key, and names the results.

## What was read from the Rust

Paths are under `zakura-core/common/crates`, at `9e958c4c` unless another revision is named.

* The four Recovery keys use the ladder `6-8~14-10` with 18 bits of query grinding
  (`orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs:45-51`): rates `2 ^ -6`
  and `2 ^ -8`, slacks `2 ^ -14` and `2 ^ -10`, 16 and 8 lanes. The key switch uses `4-7~12-10`
  with 13 bits (`orchard/src/circuit/halo2/recovery/key_switch/authorization.rs:54-60`, the same
  at `9193b6fe`).
* The message has `2 ^ packedLog` words, but only a prefix of it is occupied: the `PAD_WORDS` pad
  words, then the data rounded up to whole blocks of 128 words (`message_end`,
  `hinoki/src/pcs/beep/compact_mask.rs:46-48`). `PAD_WORDS` is 3072 at `9193b6fe`
  (`compact_mask.rs:18`; 2048 at `9e958c4c`). The words after the prefix are zero. The code
  dimension of a level is the occupied prefix divided by the lanes folded so far
  (`code_dimension`, `hinoki/src/pcs/beep/mod.rs:211-216`).
* `Policy::security` (`pcs/beep/mod.rs:327-365`) sets
  `fold_work = ceil_log2(bad_positions + 1 + 2 * list)` (`:361`) and
  `batch_work = ceil_log2(list)` (`:362`), where `bad_positions` and `list` are the two values
  of `johnson(positions, code_dimension, slack)` (`:333`, `:430-443`) when the policy has
  slacks. For the four Recovery keys and KS this file uses the DKT26 levels from
  `Spec.KeyPolicy.level` at `a71b2fe4`. Only the `2 ^ 15` design `policyBits_recovery` and the
  Rust test of `policyBits_recovery_occupied` use the earlier formula above.
* `prove_or_verify` passes these to its 18 searches in this order: the batch work of level 0
  (`:851`); for each of the 4 folds of level 0 its fold work (`:941`) and its batch work
  (`:960`); the query work (`:1030`); the batch work of level 1 (`:1075`); for each of the 3
  folds of level 1 its fold work and its batch work; and the query work. This is the order of
  the indices of `Site.beep` in `openSites₁`, `openSites₂`, `openSites₃`.

## Results

* `johnson_recovery_occupied`, `policyBits_recovery_occupied`: at the policy of the Rust's own
  test `smaller_compact_profile_counts_distinct_queries_and_mask_views`
  (`pcs/beep/mod.rs:1265-1300`, 30100 data words at `2 ^ 15`), the formulas give the lists
  4581 and 430 and the fold and batch works `(17, 16)` and `(13, 9)` that the test pins.
* `policyBits_recovery`: the `2 ^ 15` design of `Geometry.recovery`, whose final message is the
  whole message, gets `recoveryBitsList`; `recoveryBits` is its function of the index.
* `policyBits_joinSplit2`: the DKT26 levels at 30916 data words give `joinSplit2BitsList`.
* `policyBits_orchardRecovery`, `policyBits_saplingRecovery`, `policyBits_joinSplit5`: the DKT26
  levels at 34525, 51932 and 69332 data words, with 3072 pad words, give `recovery16BitsList`
  (the first two) and `recovery17BitsList`. The two lists are equal: 14 bits of fold work at
  level 0 and 11 at level 1. The key probe of common `a71b2fe4` measured the same fold, batch and
  query works at each of the three keys (`notes/fixed-placement.md`, section 3).
* `policyBits_keySwitch`: at the occupied words of the key switch, 3072 pad words and 3692 data
  words rounded to 29 blocks (`KeyOpening.keySwitch_occupied`), and the ladder
  `4-7~12-10`, the formulas give `keySwitchBitsList`.

## What is not shown

That the formulas below are those of the Rust is by reading, not a proof. The data words of the
keys (30916, 34525, 51932, 69332, 3692) are measured inputs here: the key probe of
`notes/key-profiles-tz.md` first measured them, and the key probe of common `a71b2fe4`
(`notes/fixed-placement.md`, section 3) measured the same values for OrchardRecovery,
SaplingRecovery and JS5. The floor of the key switch is not in the Rust. The number of opened columns of
a level is not computed here: the geometries of `KeyOpening.lean` carry them as literals.
-/

namespace PQZcash.Hinoki.ZK

namespace Recovery

/-! ## The formulas of the policy -/

/-- `ceil_log2` of the Rust (`pcs/beep/mod.rs:74-76`): the number of bits of `x - 1`. -/
def ceilLog2 (x : ℕ) : ℕ := if x ≤ 1 then 0 else Nat.log2 (x - 1) + 1

/-- `johnson` of the Rust (`pcs/beep/mod.rs:430-443`) for a code with `2 ^ posLog` columns,
code dimension `dimension` and slack `2 ^ -slackLog`: the number of columns outside the
agreement threshold, and the bound on the list. -/
def johnson (posLog dimension slackLog : ℕ) : ℕ × ℕ :=
  let positions := 2 ^ posLog
  let square := positions * dimension
  let root := Nat.sqrt square
  let agreement := root + (if root * root = square then 0 else 1) +
    (positions + 2 ^ slackLog - 1) / 2 ^ slackLog
  let overlap := dimension - 1
  (positions - agreement,
    positions * (agreement - overlap) / (agreement * agreement - positions * overlap))

/-- `fold_work` of a level (`pcs/beep/mod.rs:361`). -/
def foldWork (posLog dimension slackLog : ℕ) : ℕ :=
  ceilLog2 ((johnson posLog dimension slackLog).1 + 1 + 2 * (johnson posLog dimension slackLog).2)

/-- `batch_work` of a level (`pcs/beep/mod.rs:362`). -/
def batchWork (posLog dimension slackLog : ℕ) : ℕ :=
  ceilLog2 (johnson posLog dimension slackLog).2

/-- `message_end` of the Rust (`compact_mask.rs:46-48`), for 128 final lanes and a pad region of
`region` words: the region, then `dataWords` rounded up to whole blocks of 128 words. The Rust's
region is `PAD_WORDS`, 3072 words at `9193b6fe` (2048 at `9e958c4c`), and the fixed placement
takes the same region (`KeyOpening.lean`). -/
def occupiedWords (region dataWords : ℕ) : ℕ := region + 128 * ((dataWords + 127) / 128)

/-- The bits of the searches of an opening, in the order of `prove_or_verify`, for a policy
with slacks: packed length `2 ^ packedLog` of which `occupied` words are occupied, `2 ^ l₀` and
`2 ^ l₁` lanes, rates `2 ^ -r₀` and `2 ^ -r₁`, slacks `2 ^ -s₀` and `2 ^ -s₁`, and `qw` bits
before the positions. The code of level 0 has `2 ^ (packedLog - l₀ + r₀)` columns and dimension
`occupied / 2 ^ l₀`, that of level 1 `2 ^ (packedLog - l₀ - l₁ + r₁)` columns and dimension
`occupied / 2 ^ (l₀ + l₁)` (`pcs/commitment.rs:84-86`, `pcs/beep/mod.rs:211-216`). -/
def policyBits (packedLog occupied l₀ r₀ s₀ l₁ r₁ s₁ qw : ℕ) : List ℕ :=
  let p₀ := packedLog - l₀ + r₀
  let p₁ := packedLog - l₀ - l₁ + r₁
  let d₀ := occupied / 2 ^ l₀
  let d₁ := occupied / 2 ^ (l₀ + l₁)
  batchWork p₀ d₀ s₀ :: (List.replicate l₀ [foldWork p₀ d₀ s₀, batchWork p₀ d₀ s₀]).flatten ++
    qw :: batchWork p₁ d₁ s₁ ::
      (List.replicate l₁ [foldWork p₁ d₁ s₁, batchWork p₁ d₁ s₁]).flatten ++ [qw]

/-- **The transcription agrees with the Rust's test.** At the policy of
`smaller_compact_profile_counts_distinct_queries_and_mask_views` (`pcs/beep/mod.rs:1265-1300`),
30100 data words at `2 ^ 15` with the ladder `6-8~14-10`, the occupied words are 32256 and
`johnson` gives the lists 4581 and 430 that the test pins (`:1293`). -/
theorem johnson_recovery_occupied :
    occupiedWords 2048 30100 = 32256 ∧
      johnson 17 (32256 / 2 ^ 4) 14 = (114808, 4581) ∧
      johnson 16 (32256 / 2 ^ 7) 10 = (61408, 430) := by
  decide +kernel

/-- `johnson` at the two levels of the `2 ^ 15` design `Geometry.recovery`, whose final message
is the whole message of 32768 words: dimensions 2048 and 256, 114680 columns outside the
threshold and a list of at most 4780 at level 0, and 61376 and 430 at level 1. -/
theorem johnson_recovery :
    johnson 17 2048 14 = (114680, 4780) ∧ johnson 16 256 10 = (61376, 430) := by
  decide +kernel

/-! ## The bits of Recovery -/

/-- The bits of the 18 searches of the opening of a Recovery proof, as a list. -/
def recoveryBitsList : List ℕ :=
  [13, 17, 13, 17, 13, 17, 13, 17, 13, 18, 9, 16, 9, 16, 9, 16, 9, 18]

/-- **The `2 ^ 15` design gives the bits `recoveryBitsList`.** The formulas of
`Policy::security` at `Policy::new(15, [6, 8], 18, 3, _, Some([14, 10]))` with every word
occupied give 13 bits for the batch work and 17 for the fold work of level 0, 9 and 16 at
level 1, and the query work is 18. -/
theorem policyBits_recovery : policyBits 15 32768 4 6 14 3 8 10 18 = recoveryBitsList := by
  decide +kernel

/-- **The Rust's test gives the bits `recoveryBitsList` too.** At the occupied words of
`johnson_recovery_occupied` the fold and batch works are `(17, 16)` and `(13, 9)`, the values
that the Rust's test pins (`pcs/beep/mod.rs:1294-1295`). -/
theorem policyBits_recovery_occupied :
    policyBits 15 (occupiedWords 2048 30100) 4 6 14 3 8 10 18 = recoveryBitsList := by
  decide +kernel

/-- The number of bits of search `i` of the opening of a Recovery proof, and `0` from index 18
on. This is the parameter `bb` of `recoveryWorkChains` for the policy of Recovery. -/
def recoveryBits (i : ℕ) : ℕ := recoveryBitsList.getD i 0

/-- A search of the opening of Recovery has at most 18 bits. -/
theorem recoveryBits_le (i : ℕ) : recoveryBits i ≤ 18 := by
  rcases Nat.lt_or_ge i 18 with h | h
  · interval_cases i <;> decide
  · rw [recoveryBits, recoveryBitsList, List.getD_eq_default _ _ (by simpa using h)]
    exact Nat.zero_le _

/-! ## The bits at the production keys -/

/-- A function of the index from a list of at most `B`: it is at most `B` at every index. -/
theorem getD_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ b ∈ l, b ≤ B) (i : ℕ) :
    l.getD i 0 ≤ B := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    exact Nat.zero_le _

/-- The DKT26 widths of IronwoodJoinSplit with two inputs, in transcript order.
Both levels use 15 bits of fold work, and the two position searches use 18 bits. -/
def joinSplit2BitsList : List ℕ :=
  [13, 15, 13, 15, 13, 15, 13, 15, 13, 18, 9, 15, 9, 15, 9, 15, 9, 18]

/-- At 30916 data words the two levels of the checked JS2 policy give these 18 widths. -/
theorem policyBits_joinSplit2 :
    let stop := occupiedWords 3072 30916
    let a := Spec.KeyPolicy.level 16 4 6 14 (stop / 16) 18
    let b := Spec.KeyPolicy.level 12 3 8 10 (stop / 128) 18
    [a.batchWork] ++ (List.replicate 4 [a.foldWork, a.batchWork]).flatten ++
      [18, b.batchWork] ++ (List.replicate 3 [b.foldWork, b.batchWork]).flatten ++ [18] =
      joinSplit2BitsList := by decide +kernel

/-- The width of opening search `i` of JS2, with zero after the last search. -/
def joinSplit2Bits (i : ℕ) : ℕ := joinSplit2BitsList.getD i 0

/-- Each JS2 opening search uses at most 18 bits. -/
theorem joinSplit2Bits_le (i : ℕ) : joinSplit2Bits i ≤ 18 :=
  getD_le_of_forall (by decide) i

/-- The DKT26 opening widths of OrchardRecovery and SaplingRecovery at `2 ^ 16` words, in
transcript order: 14 bits of fold work at level 0 and 11 at level 1, and 18 for the two position
searches. The key probe of common `a71b2fe4` measured these works (`notes/fixed-placement.md`,
section 3). -/
def recovery16BitsList : List ℕ :=
  [13, 14, 13, 14, 13, 14, 13, 14, 13, 18, 9, 11, 9, 11, 9, 11, 9, 18]

/-- **OrchardRecovery gives the bits `recovery16BitsList`.** Its 34525 data words occupy 37632
of the `2 ^ 16` words (code dimensions 2352 and 294); the DKT26 levels give these 18 widths. -/
theorem policyBits_orchardRecovery :
    let stop := occupiedWords 3072 34525
    let a := Spec.KeyPolicy.level 16 4 6 14 (stop / 16) 18
    let b := Spec.KeyPolicy.level 12 3 8 10 (stop / 128) 18
    [a.batchWork] ++ (List.replicate 4 [a.foldWork, a.batchWork]).flatten ++
      [18, b.batchWork] ++ (List.replicate 3 [b.foldWork, b.batchWork]).flatten ++ [18] =
      recovery16BitsList := by decide +kernel

/-- **SaplingRecovery gives the bits `recovery16BitsList`.** Its 51932 data words occupy 55040
of the `2 ^ 16` words (code dimensions 3440 and 430); the DKT26 levels give these 18 widths. -/
theorem policyBits_saplingRecovery :
    let stop := occupiedWords 3072 51932
    let a := Spec.KeyPolicy.level 16 4 6 14 (stop / 16) 18
    let b := Spec.KeyPolicy.level 12 3 8 10 (stop / 128) 18
    [a.batchWork] ++ (List.replicate 4 [a.foldWork, a.batchWork]).flatten ++
      [18, b.batchWork] ++ (List.replicate 3 [b.foldWork, b.batchWork]).flatten ++ [18] =
      recovery16BitsList := by decide +kernel

/-- The width of opening search `i` for OrchardRecovery and SaplingRecovery, and `0` from
index 18 on. -/
def recovery16Bits (i : ℕ) : ℕ := recovery16BitsList.getD i 0

/-- A search of the OrchardRecovery or SaplingRecovery opening has at most 18 bits. -/
theorem recovery16Bits_le (i : ℕ) : recovery16Bits i ≤ 18 :=
  getD_le_of_forall (by decide) i

/-- The DKT26 widths of the 18 searches of the opening of IronwoodJoinSplit with five inputs,
`2 ^ 17` words, in transcript order (`policyBits_joinSplit5`). They equal `recovery16BitsList`:
14 bits of fold work at level 0 and 11 at level 1. The key probe measured these works at common
`a71b2fe4` (`notes/fixed-placement.md`, section 3). -/
def recovery17BitsList : List ℕ :=
  [13, 14, 13, 14, 13, 14, 13, 14, 13, 18, 9, 11, 9, 11, 9, 11, 9, 18]

/-- **IronwoodJoinSplit with five inputs gives the bits `recovery17BitsList`.** Its 69332 data
words occupy 72448 of the `2 ^ 17` words (code dimensions 4528 and 566); the DKT26 levels give 13
bits for the batch work and 14 for the fold work of level 0, 9 and 11 at level 1. -/
theorem policyBits_joinSplit5 :
    let stop := occupiedWords 3072 69332
    let a := Spec.KeyPolicy.level 17 4 6 14 (stop / 16) 18
    let b := Spec.KeyPolicy.level 13 3 8 10 (stop / 128) 18
    [a.batchWork] ++ (List.replicate 4 [a.foldWork, a.batchWork]).flatten ++
      [18, b.batchWork] ++ (List.replicate 3 [b.foldWork, b.batchWork]).flatten ++ [18] =
      recovery17BitsList := by decide +kernel

/-- The number of bits of search `i` of the opening at `2 ^ 17` words, and `0` from index 18
on. -/
def recovery17Bits (i : ℕ) : ℕ := recovery17BitsList.getD i 0

/-- A search of the opening at `2 ^ 17` words has at most 18 bits. -/
theorem recovery17Bits_le (i : ℕ) : recovery17Bits i ≤ 18 :=
  getD_le_of_forall (by decide) i

/-- KS uses the DKT26 schedule. In particular its three second-level fold
searches now take 12 bits. Query work remains at 13 bits. -/
def keySwitchBitsList : List ℕ :=
  [10, 13, 10, 13, 10, 13, 10, 13, 10, 13, 9, 12, 9, 12, 9, 12, 9, 13]

/-- Derive the widths from the same integer policy used by the key checker. -/
theorem policyBits_keySwitch :
    let stop := occupiedWords 3072 3692
    let a := Spec.KeyPolicy.level 13 4 4 12 (stop / 16) 13
    let b := Spec.KeyPolicy.level 9 3 7 10 (stop / 128) 13
    [a.batchWork] ++ (List.replicate 4 [a.foldWork, a.batchWork]).flatten ++
      [13, b.batchWork] ++ (List.replicate 3 [b.foldWork, b.batchWork]).flatten ++ [13] =
      keySwitchBitsList := by decide +kernel

/-- The number of bits of search `i` of the opening of the key switch, and `0` from index 18
on. -/
def keySwitchBits (i : ℕ) : ℕ := keySwitchBitsList.getD i 0

/-- A search of the opening of the key switch has at most 13 bits. -/
theorem keySwitchBits_le (i : ℕ) : keySwitchBits i ≤ 13 :=
  getD_le_of_forall (by decide) i

end Recovery

end PQZcash.Hinoki.ZK

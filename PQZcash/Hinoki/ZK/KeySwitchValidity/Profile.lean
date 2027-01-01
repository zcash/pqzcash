module

public import PQZcash.Hinoki.ZK.KeyProfiles
public import PQZcash.Hinoki.ZK.KeySwitchValidity.RomComplete

@[expose] public section

/-!
# The profile of the key switch validity

`KeyProfiles.lean` defines the profile and the pad addresses of five production keys and checks
the integer facts `KeyNumbers` for them, and `KeySwitchOrchard/Profile.lean` does so for the
Orchard key switch. This file does the same for the production key `KeySwitchValidityKey`, the
statement that a JoinSplit of a key switch spends notes under the keys of a key commitment. Its
opening is `KeySwitchValidity/Opening.lean`.

## Result

* `Profile.keySwitchValidity`, `keySwitchValidityAddresses`: the profile and the pad addresses.
* `keySwitchValidity_keyNumbers`: **the key has `KeyNumbers`**, with 126 data columns and 13
  digits of 20 bits. No hypothesis is left.
* The key is batched (`keySwitchValidity_batched`): its gate has 12 terminal products, in the
  four groups of 2, 3, 4 and 5 factors and one lookup selection, as those of IronwoodJoinSplit,
  OrchardRecovery and the Orchard key switch have.

So `pallas_tableFacts_of_data` and the endpoints with `pallas_` in their names apply to this
profile; `KeySwitchValidity/ProfileRom.lean` states them.

**The profile does not know the number of lanes of the opening.** `Profile` describes the
reductions before the opening: the Pallas gate, the bridge, the binary gates and the trace
packing. Its field `lanes` is the 128 coordinates of a word of `F128`, not a number of lanes of
BEEP. So nothing here differs in kind from a key with 8 lanes at level 1. Against the profile of
the Orchard key switch the literals that differ are the witness bits, the 126 data columns and
the 252 folds.

## Where the numbers come from

Revision `a71b2fe4` of `zakura-core/common`; paths under `crates/hinoki/src`. **Measured** means:
printed by a probe at key generation in a scratch copy of that revision, when the test
`key_matches_the_pinned_digest` of the key builds it and checks it against its pinned digest.
The fields and their source lines are those of the table of `KeyProfiles.lean`. The probe is a
local patch that only prints; it is not part of this repository.

| | measured |
| --- | --- |
| Relation | `14567633` bits, `2 ^ 15` rows, `70012` equations (`eq_log` 17) |
| Gate | degree 5, 17 rounds, groups of 2, 3, 4, 5 factors, one selection, 12 products |
| Pallas reduction | 103 messages, 4 batch rounds, 153 pad words |
| Binary side | `gate_log` 23, `product_log` 23, no temporary products |
| Opening of the circuit side | `2 ^ 16` rows, `2 ^ 8` columns, 126 data columns |
| Column sums, folds | 60 bits; 252 folds of 80 bits; quotients of 24 bits |
| Starts | `14567680`, `14599936`, `14601600`, `14607744`, `14646912`, end word `114432` |
| Words | 114432 witness, 767 + 48 mask, 130 of trace packing, 115377 committed |

The relation is an IronwoodJoinSplit with 10 inputs and 2 outputs and the opening of a key
commitment (`crates/orchard/src/circuit/halo2/pq_shielded/key_switch/validity.rs`), compiled
with `WIDE_FOLD_PROFILE`: `2 ^ 16` rows and four folds at level 1. The Rust function that
verifies a key switch checks a proof of this key beside a proof of the key switch authorization
and proofs of the Orchard key switch. That is a function of the verifier, not a part of this
relation: the relation verifies no proof, and it has no temporary products and no fold raise.

## What the model computes from the profile, against the measurement

* `keySwitchValidity_dataWords`: `dataWords` at the measured 114432 witness words is 115377, the
  measured `data_words` of the opening policy.
* `keySwitchValidityAddresses_starts`: the starts of the pad regions are the measured
  `first_bit`, `column_start`, `round_start`, `pallas_start`, `quotient_start` and `end_word`.
* `keySwitchValidity_padTotal`: `padTotal` is the measured `Layout::words`, 153.

## What is not shown

* That the production relation has these numbers: they are measurements of one build, entered
  here as literals. No theorem ties them to the Rust.
* Any fact on the compiled circuit. The scope is zero knowledge of the proof system and not of
  one circuit.
* `slackBits`, the number of committed bits that no message reads, is an argument of the
  profile. It was not measured, and no statement depends on it.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The profile -/

namespace Profile

/-- The profile of the key of the key switch validity at common `a71b2fe4`, measured: 17
coordinates, 17 gate rounds of degree 5, the groups `[2, 3, 4, 5, 3]`, 24 rounds with `2 ^ 16`
rows and 126 data columns, column sums of 60 bits, `2 ^ 23` binary gates and products.
`slackBits` is an argument and was not measured. -/
def keySwitchValidity (slackBits : ℕ) : Profile where
  eqLog := 17
  degree := 5
  gateRounds := 17
  groups := [2, 3, 4, 5, 3]
  batchRounds := 4
  columns := 25
  columnBits := 60
  logBits := 24
  folds := 252
  foldBits := 80
  quotientBits := 24
  columnsLog := 8
  rowsLog := 16
  gateLog := 23
  productLog := 23
  lanes := 128
  slackBits := slackBits

end Profile

/-! ## The pad addresses -/

/-- The pad addresses of the key switch validity: `14567633` witness bits and 153
Pallas pad words, both measured. -/
def keySwitchValidityAddresses : PadAddresses where
  witnessBits := 14567633
  pallasWords := 153
  folds := 252
  columns := 25
  logBits := 24

/-- The starts of the pad regions of the key switch validity are the measured ones,
and the pads end at word `114432`, the measured `end_word`. -/
theorem keySwitchValidityAddresses_starts :
    keySwitchValidityAddresses.firstBit = 14567680 ∧
      keySwitchValidityAddresses.columnStart = 14599936 ∧
      keySwitchValidityAddresses.roundStart = 14601600 ∧
      keySwitchValidityAddresses.pallasStart = 14607744 ∧
      keySwitchValidityAddresses.quotientStart = 14646912 ∧
      keySwitchValidityAddresses.endBit = 114432 * 128 := by
  simp only [PadAddresses.endBit, PadAddresses.quotientStart, PadAddresses.pallasStart,
    PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    keySwitchValidityAddresses, and_self]

/-! ## The regions of the pads fit the tables -/

/-- **The pad addresses of the key switch validity fit its profile with 138 data
columns.** The data columns end at bit `126 * 2 ^ 16 = 8257536`, before the first pad at
`14567680`, and the pads end at bit `14647296`, inside the `2 ^ 24` bits of the table. -/
theorem keySwitchValidity_fits (slackBits : ℕ) :
    keySwitchValidityAddresses.Fits (Profile.keySwitchValidity slackBits) 126 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := (by norm_num : 80 ≤ 128)
  columnBits_le := (by norm_num : 60 ≤ 64)
  quotientBits_le := (by norm_num : 24 ≤ 64)
  data_le := by
    change 126 * 2 ^ 16 ≤ keySwitchValidityAddresses.firstBit
    rw [keySwitchValidityAddresses_starts.1]
    norm_num
  end_le := by
    change keySwitchValidityAddresses.endBit ≤ 2 ^ 24
    rw [keySwitchValidityAddresses_starts.2.2.2.2.2]
    norm_num

/-! ## The committed words -/

/-- **The key switch validity commits `115377` words**: its `114432` witness words,
815 mask words of the profile and 130 words of trace packing. `115377` is the measured
`data_words` of its opening policy. -/
theorem keySwitchValidity_dataWords (slackBits : ℕ) :
    dataWords (Profile.keySwitchValidity slackBits) 114432 = 115377 := by
  have h0 : (Profile.keySwitchValidity 0).maskWords = 815 := by decide +kernel
  have h : (Profile.keySwitchValidity slackBits).maskWords = (Profile.keySwitchValidity 0).maskWords
      := rfl
  rw [dataWords, h, h0]
  rfl

/-! ## The product sumcheck and the integers -/

/-- The profile of the key switch validity is batched: it has 12 products. -/
theorem keySwitchValidity_batched (slackBits : ℕ) : (Profile.keySwitchValidity slackBits).Batched :=
  ⟨rfl, (by decide : ∀ d ∈ [2, 3, 4, 5, 3], 0 < d), (by decide : 12 ≤ 2 ^ 4)⟩

/-- The Pallas reduction of the key switch validity has 153 pad words, the measured
`Layout::words`: 103 of the messages, 36 of the 12 products, 8 of the rounds and 6 of the last
sacrifice. -/
theorem keySwitchValidity_padTotal (slackBits : ℕ) : padTotal (Profile.keySwitchValidity slackBits)
    =
    153 :=
  (by decide : padTotal (Profile.keySwitchValidity 0) = 153)

/-- **The integers of the key of the key switch validity**: `KeyNumbers` for its
profile at its pad addresses, with 126 data columns and 13 digits of 20 bits. No hypothesis is
left. The numbers are measurements at common `a71b2fe4` (module docstring). -/
theorem keySwitchValidity_keyNumbers (slackBits : ℕ) :
    KeyNumbers keySwitchValidityAddresses (Profile.keySwitchValidity slackBits) 126 20 13 where
  lanes := rfl
  fits := keySwitchValidity_fits slackBits
  pad := le_of_eq (keySwitchValidity_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 126 ≤ 2 ^ 8)
  log := rfl
  pallas_count := (by norm_num : 25 * 60 + 153 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 16 ≤ 80)
  count := (by norm_num : 252 * 80 + 256 * 24 + 25 * 60 < 2 ^ 24)
  fold_le := (by norm_num : 80 ≤ 2 ^ 16)
  fingerprint := (by norm_num : 1 + (25 * 60 + 153 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  coordinate := (by norm_num : 1 + (252 * 80 + 256 * 24 + 25 * 60) + 24 ≤ 2 * 2 ^ 16)
  shaped := (keySwitchValidity_batched slackBits).shaped
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [2, 3, 4, 5, 3], k ≤ 5 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

end PQZcash.Hinoki.ZK.Recovery

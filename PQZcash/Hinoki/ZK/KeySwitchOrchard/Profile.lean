module

public import PQZcash.Hinoki.ZK.KeyProfiles
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.RomComplete

@[expose] public section

/-!
# The profile of the Orchard key switch

`KeyProfiles.lean` defines the profile and the pad addresses of five production keys and checks
the integer facts `KeyNumbers` for them. This file does the same for the production key
`KeySwitchOrchardKey`, the statement with which a key switch spends notes of the closed Orchard
pool. Its opening is `KeySwitchOrchard/Opening.lean`.

## Result

* `Profile.keySwitchOrchard`, `keySwitchOrchardAddresses`: the profile and the pad addresses.
* `keySwitchOrchard_keyNumbers`: **the key has `KeyNumbers`**, with 138 data columns and 13
  digits of 20 bits. No hypothesis is left.
* The key is batched (`keySwitchOrchard_batched`): its gate has 12 terminal products, in the
  four groups of 2, 3, 4 and 5 factors and one lookup selection, as those of IronwoodJoinSplit
  and OrchardRecovery have.

So `pallas_tableFacts_of_data` and the endpoints with `pallas_` in their names apply to this
profile; `KeySwitchOrchard/ProfileRom.lean` states them.

## Where the numbers come from

Revision `a71b2fe4` of `zakura-core/common`; paths under `crates/hinoki/src`. **Measured** means:
printed by a probe at key generation in a scratch copy of that revision, when the test
`key_matches_the_pinned_digest` of the key builds it and checks it against its pinned digest.
The fields and their source lines are those of the table of `KeyProfiles.lean`. The probe is a
local patch that only prints; it is not part of this repository.

| | measured |
| --- | --- |
| Relation | `15822039` bits, `2 ^ 15` rows, `82540` equations (`eq_log` 17) |
| Gate | degree 5, 17 rounds, groups of 2, 3, 4, 5 factors, one selection, 12 products |
| Pallas reduction | 103 messages, 4 batch rounds, 153 pad words |
| Binary side | `gate_log` 23, `product_log` 23, no temporary products |
| Opening of the circuit side | `2 ^ 16` rows, `2 ^ 8` columns, 138 data columns |
| Column sums, folds | 60 bits; 276 folds of 80 bits; quotients of 24 bits |
| Starts | `15822080`, `15857408`, `15859072`, `15865216`, `15904384`, end word `124256` |
| Words | 124256 witness, 767 + 48 mask, 130 of trace packing, 125201 committed |

The circuit is that of OrchardRecovery with gates in place of its word additions
(`crates/orchard/src/circuit/halo2/pq_shielded/key_switch/orchard/`), with the profile of the
Recovery keys (`2 ^ 16` rows, three folds at level 1). It is not the key switch authorization
(`Profile.keySwitchKey`, 3692 committed words, one product) and not the key switch validity,
which has 16 lanes at level 1 (`KeyOpeningWide.lean`, `KeySwitchValidity/Profile.lean`). The Rust
function that verifies a key switch checks a proof of this key beside a proof of that one; the
relation of neither key verifies a proof.

## What the model computes from the profile, against the measurement

* `keySwitchOrchard_dataWords`: `dataWords` at the measured 124256 witness words is 125201, the
  measured `data_words` of the opening policy.
* `keySwitchOrchardAddresses_starts`: the starts of the pad regions are the measured
  `first_bit`, `column_start`, `round_start`, `pallas_start`, `quotient_start` and `end_word`.
* `keySwitchOrchard_padTotal`: `padTotal` is the measured `Layout::words`, 153.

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

/-- The profile of the key of the Orchard key switch at common `a71b2fe4`, measured: 17
coordinates, 17 gate rounds of degree 5, the groups `[2, 3, 4, 5, 3]`, 24 rounds with `2 ^ 16`
rows and 138 data columns, column sums of 60 bits, `2 ^ 23` binary gates and products.
`slackBits` is an argument and was not measured. -/
def keySwitchOrchard (slackBits : ℕ) : Profile where
  eqLog := 17
  degree := 5
  gateRounds := 17
  groups := [2, 3, 4, 5, 3]
  batchRounds := 4
  columns := 25
  columnBits := 60
  logBits := 24
  folds := 276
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

/-- The pad addresses of the Orchard key switch: `15822039` witness bits and 153
Pallas pad words, both measured. -/
def keySwitchOrchardAddresses : PadAddresses where
  witnessBits := 15822039
  pallasWords := 153
  folds := 276
  columns := 25
  logBits := 24

/-- The starts of the pad regions of the Orchard key switch are the measured ones,
and the pads end at word `124256`, the measured `end_word`. -/
theorem keySwitchOrchardAddresses_starts :
    keySwitchOrchardAddresses.firstBit = 15822080 ∧
      keySwitchOrchardAddresses.columnStart = 15857408 ∧
      keySwitchOrchardAddresses.roundStart = 15859072 ∧
      keySwitchOrchardAddresses.pallasStart = 15865216 ∧
      keySwitchOrchardAddresses.quotientStart = 15904384 ∧
      keySwitchOrchardAddresses.endBit = 124256 * 128 := by
  simp only [PadAddresses.endBit, PadAddresses.quotientStart, PadAddresses.pallasStart,
    PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    keySwitchOrchardAddresses, and_self]

/-! ## The regions of the pads fit the tables -/

/-- **The pad addresses of the Orchard key switch fit its profile with 138 data
columns.** The data columns end at bit `138 * 2 ^ 16 = 9043968`, before the first pad at
`15822080`, and the pads end at bit `15904768`, inside the `2 ^ 24` bits of the table. -/
theorem keySwitchOrchard_fits (slackBits : ℕ) :
    keySwitchOrchardAddresses.Fits (Profile.keySwitchOrchard slackBits) 138 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := (by norm_num : 80 ≤ 128)
  columnBits_le := (by norm_num : 60 ≤ 64)
  quotientBits_le := (by norm_num : 24 ≤ 64)
  data_le := by
    change 138 * 2 ^ 16 ≤ keySwitchOrchardAddresses.firstBit
    rw [keySwitchOrchardAddresses_starts.1]
    norm_num
  end_le := by
    change keySwitchOrchardAddresses.endBit ≤ 2 ^ 24
    rw [keySwitchOrchardAddresses_starts.2.2.2.2.2]
    norm_num

/-! ## The committed words -/

/-- **The Orchard key switch commits `125201` words**: its `124256` witness words,
815 mask words of the profile and 130 words of trace packing. `125201` is the measured
`data_words` of its opening policy. -/
theorem keySwitchOrchard_dataWords (slackBits : ℕ) :
    dataWords (Profile.keySwitchOrchard slackBits) 124256 = 125201 := by
  have h0 : (Profile.keySwitchOrchard 0).maskWords = 815 := by decide +kernel
  have h : (Profile.keySwitchOrchard slackBits).maskWords = (Profile.keySwitchOrchard 0).maskWords
      := rfl
  rw [dataWords, h, h0]
  rfl

/-! ## The product sumcheck and the integers -/

/-- The profile of the Orchard key switch is batched: it has 12 products. -/
theorem keySwitchOrchard_batched (slackBits : ℕ) : (Profile.keySwitchOrchard slackBits).Batched :=
  ⟨rfl, (by decide : ∀ d ∈ [2, 3, 4, 5, 3], 0 < d), (by decide : 12 ≤ 2 ^ 4)⟩

/-- The Pallas reduction of the Orchard key switch has 153 pad words, the measured
`Layout::words`: 103 of the messages, 36 of the 12 products, 8 of the rounds and 6 of the last
sacrifice. -/
theorem keySwitchOrchard_padTotal (slackBits : ℕ) : padTotal (Profile.keySwitchOrchard slackBits) =
    153 :=
  (by decide : padTotal (Profile.keySwitchOrchard 0) = 153)

/-- **The integers of the key of the Orchard key switch**: `KeyNumbers` for its
profile at its pad addresses, with 138 data columns and 13 digits of 20 bits. No hypothesis is
left. The numbers are measurements at common `a71b2fe4` (module docstring). -/
theorem keySwitchOrchard_keyNumbers (slackBits : ℕ) :
    KeyNumbers keySwitchOrchardAddresses (Profile.keySwitchOrchard slackBits) 138 20 13 where
  lanes := rfl
  fits := keySwitchOrchard_fits slackBits
  pad := le_of_eq (keySwitchOrchard_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 138 ≤ 2 ^ 8)
  log := rfl
  pallas_count := (by norm_num : 25 * 60 + 153 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 16 ≤ 80)
  count := (by norm_num : 276 * 80 + 256 * 24 + 25 * 60 < 2 ^ 24)
  fold_le := (by norm_num : 80 ≤ 2 ^ 16)
  fingerprint := (by norm_num : 1 + (25 * 60 + 153 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  coordinate := (by norm_num : 1 + (276 * 80 + 256 * 24 + 25 * 60) + 24 ≤ 2 * 2 ^ 16)
  shaped := (keySwitchOrchard_batched slackBits).shaped
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [2, 3, 4, 5, 3], k ≤ 5 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

end PQZcash.Hinoki.ZK.Recovery

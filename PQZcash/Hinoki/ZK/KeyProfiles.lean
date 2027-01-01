module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPallas

@[expose] public section

/-!
# The profiles of the five production keys

The statements of `KeyOpeningRomPallas.lean` take the profile `p` of a relation as a parameter
and its integer facts `KeyNumbers` as a hypothesis. This file defines the profile and the pad
addresses of each of the five production keys and checks `KeyNumbers` for them. The profiles
of the four Recovery keys are measured at `9e958c4c`. That of the key switch was measured at
`8fd5d966`, the revision its statements are at, and the probe at `9e958c4c` gave the same
numbers (`notes/key-profiles-tz.md`). The probe at `9193b6fe`, with two local commits that move no
count, gives the same profiles at all five keys (`notes/key-profiles-3072.md`, section 2).

## Result

* **All five keys have `KeyNumbers`**: IronwoodJoinSplit with two inputs
  (`joinSplit2_keyNumbers`), IronwoodJoinSplit with five inputs (`joinSplit5_keyNumbers`),
  OrchardRecovery (`orchardRecovery_keyNumbers`), SaplingRecovery
  (`saplingRecovery_keyNumbers`) and the key switch authorization (`keySwitchKey_keyNumbers`).
* **Three keys are batched and two are not.** The relations of SaplingRecovery and of the key
  switch authorization have one group of products of two factors and no lookup selection, so
  one terminal product (`saplingRecovery_products`, `keySwitchKey_products`), and the Rust
  then runs one sacrifice for the product and no product sumcheck (`batch_products`,
  `masked_pallas.rs:44-48`: `products >= 4`; `saplingRecovery_unbatched`,
  `keySwitchKey_unbatched`). The model of the Pallas side has both branches
  (`PallasRows.lean`, "The two branches of the products"), and `KeyNumbers` asks for
  `Profile.Shaped`, which holds in both.

So `pallas_tableFacts_of_data` and the endpoints with `pallas_` in their names apply to the profiles
of all five keys; `KeyProfilesRom.lean` states them at each profile.

The five profiles, their pad addresses and their facts are written out in full, one per key, and
maintained by hand. The profile of a sixth key, the Orchard key switch, measured at common
`a71b2fe4`, is in `KeySwitchOrchard/Profile.lean` with the same facts.

"How Hinoki Works" (`crates/hinoki/docs/writeup.typ` of zakura-core/common#1420, at `133038b9`)
calls IronwoodJoinSplit with two and with five inputs the signed Recovery 2×2 and 5×5 keys, and its
data words for them, 30916 and 69332, are those of `joinSplit2_dataWords` and
`joinSplit5_dataWords`. Its key switch is the key switch validity key, not the key switch
authorization key profiled here, and its Bonsai payment keys are not profiled here
(`KeyOpening.lean`).

## Where the numbers come from

Revision `9e958c4c` of `zakura-core/common`, and `8fd5d966` for the key switch; paths under
`crates/hinoki/src`. **Measured** means: printed by a probe at key generation in a scratch copy
of that revision, when the test of the key builds it. `notes/key-profiles-tz.md` has the probe,
the commands and the output at `9e958c4c`, `notes/key-profiles.md` at `8fd5d966`; the key
switch has the same numbers at both. The
keys of IronwoodJoinSplit and of the key switch are checked against their pinned digests by the
code that builds them; those of OrchardRecovery and SaplingRecovery are built by
`from_circuit`, as a verifier builds them.

The source lines in the table are those of `notes/key-profiles.md`, read at `8fd5d966`; section 5
of `notes/key-profiles-tz.md` has them at `9e958c4c`, where the constants are the same.

| Field | Rust | Kind |
| --- | --- | --- |
| `eqLog` | `arity(relation.equations.len())`, `proof/mod.rs:222` | measured |
| `degree`, `gateRounds`, `groups` | `Layout::new`, `degrees` (see below) | measured |
| `batchRounds` | `arity(products)`, `proof/reductions/masked_pallas.rs:79` | measured |
| `columns`, 20 bits, 13 digits | `COLUMNS`, `LIMB_BITS`, `LIMBS`, `pcs/bitz/mod.rs:35-37` | read |
| `columnBits` | `proof/reductions/fp64_bit_sumcheck.rs:115-116` | measured |
| `rowsLog` | `row_log` of the `OpeningProfile` of the key | read, and measured |
| `columnsLog`, `logBits` | the shape after `Layout::new`, `pcs/bitz/mod.rs:62-98` | measured |
| `folds`, the data columns | `active_columns * 2`, `pcs/bitz/mod.rs:74`, `:100-102` | measured |
| `foldBits` | `64 + rowsLog`, `pcs/bitz/mod.rs:121-123` | measured |
| `quotientBits` | `QUOTIENT_BITS`, `pcs/bitz/mod.rs:44` | read |
| `gateLog`, `productLog` | `proof/reductions/binary_sumcheck.rs:40-41`, `:102` | measured |
| `lanes` | `LANES`, `pcs/ring_switch/trace_packing.rs:14` | read |
| witness bits, Pallas pad words | `relation.bits`, `Layout::words` (`:76-83`) | measured |

`Layout::new` and `degrees` of the gate are
`proof/reductions/pallas_gate_sumcheck/mod.rs:93-145` and `:294-299`: a group for each number
of factors of a product, and a group of degree 3 for the lookup selections if there is one.

`slackBits`, the number of committed bits that no message reads, is an argument of each
profile, as at `Profile.recovery`. It was not measured, and no statement depends on it.

## What the model computes from a profile, against the measurement

For each key the definitions of this development, evaluated at the profile, give the numbers
that the probe printed and that a proof of the key showed.

* The committed words: `dataWords` at the measured number of witness words is the measured
  `data_words` of the opening policy (`joinSplit2_dataWords` and its four siblings).
* The starts of the pad regions (`joinSplit2Addresses_starts` and its siblings) are the
  measured `first_bit`, `column_start`, `round_start`, `pallas_start`, `quotient_start` and
  `end_word`.
* The pad words of the Pallas reduction: `padTotal` is the measured `Layout::words`, in both
  branches (`joinSplit2_padTotal`, `joinSplit5_padTotal`, `orchardRecovery_padTotal`: 143, 153,
  143; `saplingRecovery_padTotal`, `keySwitchKey_padTotal`: 43 and 31, the six words of the one
  sacrifice included).

## What is not shown

* That a production relation has these numbers: they are measurements of one build, entered
  here as literals. No theorem ties them to the Rust.
* Any fact on a compiled circuit. The owner's scope is zero knowledge of the proof system and
  not of one circuit.
* That the numbers of OrchardRecovery and SaplingRecovery are final. Nothing pins the digest of
  these two keys (`orchard_recovery/proof.rs:31`, `sapling_recovery/proof.rs:31` under
  `crates/orchard/src/circuit/halo2/recovery`, read at `9e958c4c`). Their numbers can still
  move, and the statements at their profiles then are about the relation as built at
  `9e958c4c`.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The profiles -/

namespace Profile

/-- The profile of the IronwoodJoinSplit key with two inputs at `9e958c4c`, measured: 15
coordinates, 15 gate rounds of degree 5, the groups `[2, 3, 4, 5, 3]` (four groups of products
and one lookup selection), 22 rounds with `2 ^ 16` rows and 37 data columns, column sums of 58
bits, `2 ^ 21` binary gates and products. `slackBits` is an argument and was not measured. -/
def joinSplit2 (slackBits : ℕ) : Profile where
  eqLog := 15
  degree := 5
  gateRounds := 15
  groups := [2, 3, 4, 5, 3]
  batchRounds := 4
  columns := 25
  columnBits := 58
  logBits := 22
  folds := 74
  foldBits := 80
  quotientBits := 24
  columnsLog := 6
  rowsLog := 16
  gateLog := 21
  productLog := 21
  lanes := 128
  slackBits := slackBits

/-- The profile of the IronwoodJoinSplit key with five inputs at `9e958c4c`, measured: 16
coordinates, 17 gate rounds of degree 5, the groups `[2, 3, 4, 5, 3]`, 24 rounds with `2 ^ 16`
rows and 79 data columns, column sums of 59 bits, `2 ^ 22` binary gates and products.
`slackBits` is an argument and was not measured. -/
def joinSplit5 (slackBits : ℕ) : Profile where
  eqLog := 16
  degree := 5
  gateRounds := 17
  groups := [2, 3, 4, 5, 3]
  batchRounds := 4
  columns := 25
  columnBits := 59
  logBits := 24
  folds := 158
  foldBits := 80
  quotientBits := 24
  columnsLog := 8
  rowsLog := 16
  gateLog := 22
  productLog := 22
  lanes := 128
  slackBits := slackBits

/-- The profile of the OrchardRecovery key at `9e958c4c`, measured: 16 coordinates, 15 gate
rounds of degree 5, the groups `[2, 3, 4, 5, 3]`, 23 rounds with `2 ^ 16` rows and 64 data
columns, column sums of 59 bits, `2 ^ 21` binary gates and `2 ^ 15` products. `slackBits` is an
argument and was not measured.

Nothing pins the digest of this key (`orchard_recovery/proof.rs:31`, read at `9e958c4c`). The
numbers are those of the relation as built at `9e958c4c` and can still move. -/
def orchardRecovery (slackBits : ℕ) : Profile where
  eqLog := 16
  degree := 5
  gateRounds := 15
  groups := [2, 3, 4, 5, 3]
  batchRounds := 4
  columns := 25
  columnBits := 59
  logBits := 23
  folds := 128
  foldBits := 80
  quotientBits := 24
  columnsLog := 7
  rowsLog := 16
  gateLog := 21
  productLog := 15
  lanes := 128
  slackBits := slackBits

/-- The profile of the SaplingRecovery key at `9e958c4c`, measured: 16 coordinates, 17 gate
rounds of degree 2, **one group of two factors and no lookup selection**, 23 rounds with
`2 ^ 16` rows and 98 data columns, column sums of 59 bits, `2 ^ 20` binary gates and `2 ^ 16`
products. It has one product, so the Rust runs no product sumcheck and `batchRounds` is unused.
`slackBits` is an argument and was not measured.

Nothing pins the digest of this key (`sapling_recovery/proof.rs:31`, read at `9e958c4c`). The
numbers are those of the relation as built at `9e958c4c` and can still move. -/
def saplingRecovery (slackBits : ℕ) : Profile where
  eqLog := 16
  degree := 2
  gateRounds := 17
  groups := [2]
  batchRounds := 0
  columns := 25
  columnBits := 59
  logBits := 23
  folds := 196
  foldBits := 80
  quotientBits := 24
  columnsLog := 7
  rowsLog := 16
  gateLog := 20
  productLog := 16
  lanes := 128
  slackBits := slackBits

/-- The profile of the key switch authorization key at `8fd5d966`, measured: 11 coordinates, 11
gate rounds of degree 2, **one group of two factors and no lookup selection**, 20 rounds with
`2 ^ 14` rows and 16 data columns, column sums of 55 bits, column folds of 78 bits, `2 ^ 18`
binary gates and `2 ^ 17` products. It has one product, so the Rust runs no product sumcheck
and `batchRounds` is unused. `slackBits` is an argument and was not measured. The probe at
`9e958c4c` measured the same numbers. -/
def keySwitchKey (slackBits : ℕ) : Profile where
  eqLog := 11
  degree := 2
  gateRounds := 11
  groups := [2]
  batchRounds := 0
  columns := 25
  columnBits := 55
  logBits := 20
  folds := 32
  foldBits := 78
  quotientBits := 24
  columnsLog := 6
  rowsLog := 14
  gateLog := 18
  productLog := 17
  lanes := 128
  slackBits := slackBits

end Profile

/-! ## The pad addresses -/

/-- The pad addresses of IronwoodJoinSplit with two inputs: `3792238` witness bits and 143
Pallas pad words, both measured. -/
def joinSplit2Addresses : PadAddresses where
  witnessBits := 3792238
  pallasWords := 143
  folds := 74
  columns := 25
  logBits := 22

/-- The pad addresses of IronwoodJoinSplit with five inputs: `8686201` witness bits and 153
Pallas pad words, both measured. -/
def joinSplit5Addresses : PadAddresses where
  witnessBits := 8686201
  pallasWords := 153
  folds := 158
  columns := 25
  logBits := 24

/-- The pad addresses of OrchardRecovery: `4243856` witness bits and 143 Pallas pad words, both
measured. -/
def orchardRecoveryAddresses : PadAddresses where
  witnessBits := 4243856
  pallasWords := 143
  folds := 128
  columns := 25
  logBits := 23

/-- The pad addresses of SaplingRecovery: `6488678` witness bits and 43 Pallas pad words, both
measured, the witness bits at upstream `18b3a519` (`6488484` before the public withdrawal limit
of 63 bits, upstream `dfe5dda7`, which adds 194 witness bits). The 43 words are 37 of the
messages and six of the one sacrifice. -/
def saplingRecoveryAddresses : PadAddresses where
  witnessBits := 6488678
  pallasWords := 43
  folds := 196
  columns := 25
  logBits := 23

/-- The pad addresses of the key switch authorization: `357139` witness bits and 31 Pallas pad
words, both measured. The 31 words are 25 of the messages and six of the one sacrifice. -/
def keySwitchKeyAddresses : PadAddresses where
  witnessBits := 357139
  pallasWords := 31
  folds := 32
  columns := 25
  logBits := 20

/-- The starts of the pad regions of IronwoodJoinSplit with two inputs are the measured ones,
and the pads end at word `30047`, the measured `end_word`. -/
theorem joinSplit2Addresses_starts :
    joinSplit2Addresses.firstBit = 3792256 ∧ joinSplit2Addresses.columnStart = 3801728 ∧
      joinSplit2Addresses.roundStart = 3803392 ∧ joinSplit2Addresses.pallasStart = 3809024 ∧
      joinSplit2Addresses.quotientStart = 3845632 ∧
      joinSplit2Addresses.endBit = 30047 * 128 := by
  simp only [PadAddresses.endBit, PadAddresses.quotientStart, PadAddresses.pallasStart,
    PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    joinSplit2Addresses, and_self]

/-- The starts of the pad regions of IronwoodJoinSplit with five inputs are the measured ones,
and the pads end at word `68389`, the measured `end_word`. -/
theorem joinSplit5Addresses_starts :
    joinSplit5Addresses.firstBit = 8686208 ∧ joinSplit5Addresses.columnStart = 8706432 ∧
      joinSplit5Addresses.roundStart = 8708096 ∧ joinSplit5Addresses.pallasStart = 8714240 ∧
      joinSplit5Addresses.quotientStart = 8753408 ∧
      joinSplit5Addresses.endBit = 68389 * 128 := by
  simp only [PadAddresses.endBit, PadAddresses.quotientStart, PadAddresses.pallasStart,
    PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    joinSplit5Addresses, and_self]

/-- The starts of the pad regions of OrchardRecovery are the measured ones, and the pads end at
word `33632`, the measured `end_word`. -/
theorem orchardRecoveryAddresses_starts :
    orchardRecoveryAddresses.firstBit = 4243968 ∧
      orchardRecoveryAddresses.columnStart = 4260352 ∧
      orchardRecoveryAddresses.roundStart = 4262016 ∧
      orchardRecoveryAddresses.pallasStart = 4267904 ∧
      orchardRecoveryAddresses.quotientStart = 4304512 ∧
      orchardRecoveryAddresses.endBit = 33632 * 128 := by
  simp only [PadAddresses.endBit, PadAddresses.quotientStart, PadAddresses.pallasStart,
    PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    orchardRecoveryAddresses, and_self]

/-- The starts of the pad regions of SaplingRecovery are the measured ones at upstream
`18b3a519`, and the pads end at word `51037`, the measured `end_word`. -/
theorem saplingRecoveryAddresses_starts :
    saplingRecoveryAddresses.firstBit = 6488704 ∧
      saplingRecoveryAddresses.columnStart = 6513792 ∧
      saplingRecoveryAddresses.roundStart = 6515456 ∧
      saplingRecoveryAddresses.pallasStart = 6521344 ∧
      saplingRecoveryAddresses.quotientStart = 6532352 ∧
      saplingRecoveryAddresses.endBit = 51037 * 128 := by
  simp only [PadAddresses.endBit, PadAddresses.quotientStart, PadAddresses.pallasStart,
    PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    saplingRecoveryAddresses, and_self]

/-- The starts of the pad regions of the key switch authorization are the measured ones, and
the pads end at word `2941`, the measured `end_word`. -/
theorem keySwitchKeyAddresses_starts :
    keySwitchKeyAddresses.firstBit = 357248 ∧ keySwitchKeyAddresses.columnStart = 361344 ∧
      keySwitchKeyAddresses.roundStart = 363008 ∧ keySwitchKeyAddresses.pallasStart = 368128 ∧
      keySwitchKeyAddresses.quotientStart = 376064 ∧
      keySwitchKeyAddresses.endBit = 2941 * 128 := by
  simp only [PadAddresses.endBit, PadAddresses.quotientStart, PadAddresses.pallasStart,
    PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    keySwitchKeyAddresses, and_self]

/-! ## The regions of the pads fit the tables -/

/-- **The pad addresses of IronwoodJoinSplit with two inputs fit its profile with 37 data
columns.** The data columns end at bit `37 * 2 ^ 16 = 2424832`, before the first pad at
`3792256`, and the pads end at bit `3846016`, inside the `2 ^ 22` bits of the table. -/
theorem joinSplit2_fits (slackBits : ℕ) :
    joinSplit2Addresses.Fits (Profile.joinSplit2 slackBits) 37 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := (by norm_num : 80 ≤ 128)
  columnBits_le := (by norm_num : 58 ≤ 64)
  quotientBits_le := (by norm_num : 24 ≤ 64)
  data_le := by
    change 37 * 2 ^ 16 ≤ joinSplit2Addresses.firstBit
    rw [joinSplit2Addresses_starts.1]
    norm_num
  end_le := by
    change joinSplit2Addresses.endBit ≤ 2 ^ 22
    rw [joinSplit2Addresses_starts.2.2.2.2.2]
    norm_num

/-- **The pad addresses of IronwoodJoinSplit with five inputs fit its profile with 79 data
columns.** The data columns end at bit `79 * 2 ^ 16 = 5177344`, before the first pad at
`8686208`, and the pads end at bit `8753792`, inside the `2 ^ 24` bits of the table. -/
theorem joinSplit5_fits (slackBits : ℕ) :
    joinSplit5Addresses.Fits (Profile.joinSplit5 slackBits) 79 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := (by norm_num : 80 ≤ 128)
  columnBits_le := (by norm_num : 59 ≤ 64)
  quotientBits_le := (by norm_num : 24 ≤ 64)
  data_le := by
    change 79 * 2 ^ 16 ≤ joinSplit5Addresses.firstBit
    rw [joinSplit5Addresses_starts.1]
    norm_num
  end_le := by
    change joinSplit5Addresses.endBit ≤ 2 ^ 24
    rw [joinSplit5Addresses_starts.2.2.2.2.2]
    norm_num

/-- **The pad addresses of OrchardRecovery fit its profile with 64 data columns.** The data
columns end at bit `64 * 2 ^ 16 = 4194304`, before the first pad at `4243968`, and the pads end
at bit `4304896`, inside the `2 ^ 23` bits of the table. -/
theorem orchardRecovery_fits (slackBits : ℕ) :
    orchardRecoveryAddresses.Fits (Profile.orchardRecovery slackBits) 64 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := (by norm_num : 80 ≤ 128)
  columnBits_le := (by norm_num : 59 ≤ 64)
  quotientBits_le := (by norm_num : 24 ≤ 64)
  data_le := by
    change 64 * 2 ^ 16 ≤ orchardRecoveryAddresses.firstBit
    rw [orchardRecoveryAddresses_starts.1]
    norm_num
  end_le := by
    change orchardRecoveryAddresses.endBit ≤ 2 ^ 23
    rw [orchardRecoveryAddresses_starts.2.2.2.2.2]
    norm_num

/-- **The pad addresses of SaplingRecovery fit its profile with 98 data columns.** The data
columns end at bit `98 * 2 ^ 16 = 6422528`, before the first pad at `6488704`, and the pads end
at bit `6532736`, inside the `2 ^ 23` bits of the table. -/
theorem saplingRecovery_fits (slackBits : ℕ) :
    saplingRecoveryAddresses.Fits (Profile.saplingRecovery slackBits) 98 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := (by norm_num : 80 ≤ 128)
  columnBits_le := (by norm_num : 59 ≤ 64)
  quotientBits_le := (by norm_num : 24 ≤ 64)
  data_le := by
    change 98 * 2 ^ 16 ≤ saplingRecoveryAddresses.firstBit
    rw [saplingRecoveryAddresses_starts.1]
    norm_num
  end_le := by
    change saplingRecoveryAddresses.endBit ≤ 2 ^ 23
    rw [saplingRecoveryAddresses_starts.2.2.2.2.2]
    norm_num

/-- **The pad addresses of the key switch authorization fit its profile with 16 data
columns.** The data columns end at bit `16 * 2 ^ 14 = 262144`, before the first pad at `357248`,
and the pads end at bit `376448`, inside the `2 ^ 20` bits of the table. -/
theorem keySwitchKey_fits (slackBits : ℕ) :
    keySwitchKeyAddresses.Fits (Profile.keySwitchKey slackBits) 16 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := (by norm_num : 78 ≤ 128)
  columnBits_le := (by norm_num : 55 ≤ 64)
  quotientBits_le := (by norm_num : 24 ≤ 64)
  data_le := by
    change 16 * 2 ^ 14 ≤ keySwitchKeyAddresses.firstBit
    rw [keySwitchKeyAddresses_starts.1]
    norm_num
  end_le := by
    change keySwitchKeyAddresses.endBit ≤ 2 ^ 20
    rw [keySwitchKeyAddresses_starts.2.2.2.2.2]
    norm_num

/-! ## The committed words -/

/-- **IronwoodJoinSplit with two inputs commits `30916` words**: its `30047` witness words, 739
mask words of the profile and 130 words of trace packing. `30916` is the measured `data_words`
of its opening policy. -/
theorem joinSplit2_dataWords (slackBits : ℕ) :
    dataWords (Profile.joinSplit2 slackBits) 30047 = 30916 := by
  have h0 : (Profile.joinSplit2 0).maskWords = 739 := by decide +kernel
  have h : (Profile.joinSplit2 slackBits).maskWords = (Profile.joinSplit2 0).maskWords := rfl
  rw [dataWords, h, h0]
  rfl

/-- **IronwoodJoinSplit with five inputs commits `69332` words**: its `68389` witness words,
813 mask words of the profile and 130 words of trace packing. `69332` is the measured
`data_words` of its opening policy. -/
theorem joinSplit5_dataWords (slackBits : ℕ) :
    dataWords (Profile.joinSplit5 slackBits) 68389 = 69332 := by
  have h0 : (Profile.joinSplit5 0).maskWords = 813 := by decide +kernel
  have h : (Profile.joinSplit5 slackBits).maskWords = (Profile.joinSplit5 0).maskWords := rfl
  rw [dataWords, h, h0]
  rfl

/-- **OrchardRecovery commits `34525` words**: its `33632` witness words, 763 mask words of the
profile and 130 words of trace packing. `34525` is the measured `data_words` of its opening
policy. -/
theorem orchardRecovery_dataWords (slackBits : ℕ) :
    dataWords (Profile.orchardRecovery slackBits) 33632 = 34525 := by
  have h0 : (Profile.orchardRecovery 0).maskWords = 763 := by decide +kernel
  have h : (Profile.orchardRecovery slackBits).maskWords =
      (Profile.orchardRecovery 0).maskWords := rfl
  rw [dataWords, h, h0]
  rfl

/-- **SaplingRecovery commits `51932` words**: its `51037` witness words, 765 mask words of the
profile and 130 words of trace packing. `51932` is the measured `data_words` of its opening
policy at upstream `18b3a519`; the witness word that it adds to `51931` comes from the public
withdrawal limit (upstream `dfe5dda7`). -/
theorem saplingRecovery_dataWords (slackBits : ℕ) :
    dataWords (Profile.saplingRecovery slackBits) 51037 = 51932 := by
  have h0 : (Profile.saplingRecovery 0).maskWords = 765 := by decide +kernel
  have h : (Profile.saplingRecovery slackBits).maskWords =
      (Profile.saplingRecovery 0).maskWords := rfl
  rw [dataWords, h, h0]
  rfl

/-- **The key switch authorization commits `3692` words**: its `2941` witness words, 621 mask
words of the profile and 130 words of trace packing. `3692` is the measured `data_words` of
its opening policy. -/
theorem keySwitchKey_dataWords (slackBits : ℕ) :
    dataWords (Profile.keySwitchKey slackBits) 2941 = 3692 := by
  have h0 : (Profile.keySwitchKey 0).maskWords = 621 := by decide +kernel
  have h : (Profile.keySwitchKey slackBits).maskWords = (Profile.keySwitchKey 0).maskWords :=
    rfl
  rw [dataWords, h, h0]
  rfl

/-! ## The three keys with a product sumcheck -/

/-- The profile of IronwoodJoinSplit with two inputs is batched: it has 12 products. -/
theorem joinSplit2_batched (slackBits : ℕ) : (Profile.joinSplit2 slackBits).Batched :=
  ⟨rfl, (by decide : ∀ d ∈ [2, 3, 4, 5, 3], 0 < d), (by decide : 12 ≤ 2 ^ 4)⟩

/-- The profile of IronwoodJoinSplit with five inputs is batched: it has 12 products. -/
theorem joinSplit5_batched (slackBits : ℕ) : (Profile.joinSplit5 slackBits).Batched :=
  ⟨rfl, (by decide : ∀ d ∈ [2, 3, 4, 5, 3], 0 < d), (by decide : 12 ≤ 2 ^ 4)⟩

/-- The profile of OrchardRecovery is batched: it has 12 products. -/
theorem orchardRecovery_batched (slackBits : ℕ) : (Profile.orchardRecovery slackBits).Batched :=
  ⟨rfl, (by decide : ∀ d ∈ [2, 3, 4, 5, 3], 0 < d), (by decide : 12 ≤ 2 ^ 4)⟩

/-- The Pallas reduction of IronwoodJoinSplit with two inputs has 143 pad words, the measured
`Layout::words`: 93 of the messages, 36 of the 12 products, 8 of the rounds and 6 of the last
sacrifice. -/
theorem joinSplit2_padTotal (slackBits : ℕ) : padTotal (Profile.joinSplit2 slackBits) = 143 :=
  (by decide : padTotal (Profile.joinSplit2 0) = 143)

/-- The Pallas reduction of IronwoodJoinSplit with five inputs has 153 pad words, the measured
`Layout::words`: 103 of the messages, 36 of the 12 products, 8 of the rounds and 6 of the last
sacrifice. -/
theorem joinSplit5_padTotal (slackBits : ℕ) : padTotal (Profile.joinSplit5 slackBits) = 153 :=
  (by decide : padTotal (Profile.joinSplit5 0) = 153)

/-- The Pallas reduction of OrchardRecovery has 143 pad words, the measured `Layout::words`. -/
theorem orchardRecovery_padTotal (slackBits : ℕ) :
    padTotal (Profile.orchardRecovery slackBits) = 143 :=
  (by decide : padTotal (Profile.orchardRecovery 0) = 143)

/-- **The integers of the IronwoodJoinSplit key with two inputs**: `KeyNumbers` for its
profile at its pad addresses, with 37 data columns and 13 digits of 20 bits. No hypothesis is
left. The numbers are measurements at `9e958c4c` (module docstring). -/
theorem joinSplit2_keyNumbers (slackBits : ℕ) :
    KeyNumbers joinSplit2Addresses (Profile.joinSplit2 slackBits) 37 20 13 where
  lanes := rfl
  fits := joinSplit2_fits slackBits
  pad := le_of_eq (joinSplit2_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 37 ≤ 2 ^ 6)
  log := rfl
  pallas_count := (by norm_num : 25 * 58 + 143 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 16 ≤ 80)
  count := (by norm_num : 74 * 80 + 256 * 22 + 25 * 58 < 2 ^ 24)
  fold_le := (by norm_num : 80 ≤ 2 ^ 16)
  fingerprint := (by norm_num : 1 + (25 * 58 + 143 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  coordinate := (by norm_num : 1 + (74 * 80 + 256 * 22 + 25 * 58) + 24 ≤ 2 * 2 ^ 16)
  shaped := (joinSplit2_batched slackBits).shaped
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [2, 3, 4, 5, 3], k ≤ 5 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

/-- **The integers of the IronwoodJoinSplit key with five inputs**: `KeyNumbers` for its
profile at its pad addresses, with 79 data columns and 13 digits of 20 bits. No hypothesis is
left. The numbers are measurements at `9e958c4c` (module docstring). -/
theorem joinSplit5_keyNumbers (slackBits : ℕ) :
    KeyNumbers joinSplit5Addresses (Profile.joinSplit5 slackBits) 79 20 13 where
  lanes := rfl
  fits := joinSplit5_fits slackBits
  pad := le_of_eq (joinSplit5_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 79 ≤ 2 ^ 8)
  log := rfl
  pallas_count := (by norm_num : 25 * 59 + 153 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 16 ≤ 80)
  count := (by norm_num : 158 * 80 + 256 * 24 + 25 * 59 < 2 ^ 24)
  fold_le := (by norm_num : 80 ≤ 2 ^ 16)
  fingerprint := (by norm_num : 1 + (25 * 59 + 153 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  coordinate := (by norm_num : 1 + (158 * 80 + 256 * 24 + 25 * 59) + 24 ≤ 2 * 2 ^ 16)
  shaped := (joinSplit5_batched slackBits).shaped
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [2, 3, 4, 5, 3], k ≤ 5 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

/-- **The integers of the OrchardRecovery key**: `KeyNumbers` for its profile at its pad
addresses, with 64 data columns and 13 digits of 20 bits. No hypothesis is left. The numbers
are measurements at `9e958c4c` (module docstring). -/
theorem orchardRecovery_keyNumbers (slackBits : ℕ) :
    KeyNumbers orchardRecoveryAddresses (Profile.orchardRecovery slackBits) 64 20 13 where
  lanes := rfl
  fits := orchardRecovery_fits slackBits
  pad := le_of_eq (orchardRecovery_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 64 ≤ 2 ^ 7)
  log := rfl
  pallas_count := (by norm_num : 25 * 59 + 143 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 16 ≤ 80)
  count := (by norm_num : 128 * 80 + 256 * 23 + 25 * 59 < 2 ^ 24)
  fold_le := (by norm_num : 80 ≤ 2 ^ 16)
  fingerprint := (by norm_num : 1 + (25 * 59 + 143 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  coordinate := (by norm_num : 1 + (128 * 80 + 256 * 23 + 25 * 59) + 24 ≤ 2 * 2 ^ 16)
  shaped := (orchardRecovery_batched slackBits).shaped
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [2, 3, 4, 5, 3], k ≤ 5 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

/-! ## The two keys with one product -/

/-- The profile of SaplingRecovery has one product: one group of two factors. -/
theorem saplingRecovery_products (slackBits : ℕ) :
    (Profile.saplingRecovery slackBits).products = 1 :=
  rfl

/-- The profile of the key switch authorization has one product: one group of two factors. -/
theorem keySwitchKey_products (slackBits : ℕ) :
    (Profile.keySwitchKey slackBits).products = 1 :=
  rfl

/-- The profile of SaplingRecovery is below four products: the Rust runs one sacrifice for its
product and no product sumcheck (`batch_products`, `masked_pallas.rs:44-48`). -/
theorem saplingRecovery_unbatched (slackBits : ℕ) :
    (Profile.saplingRecovery slackBits).batched = false :=
  rfl

/-- The profile of the key switch authorization is below four products: the Rust runs one
sacrifice for its product and no product sumcheck (`batch_products`,
`masked_pallas.rs:44-48`). -/
theorem keySwitchKey_unbatched (slackBits : ℕ) :
    (Profile.keySwitchKey slackBits).batched = false :=
  rfl

/-- The profile of SaplingRecovery has `Profile.Shaped`: its one group has a factor, and below
four products nothing more is asked. -/
theorem saplingRecovery_shaped (slackBits : ℕ) : (Profile.saplingRecovery slackBits).Shaped :=
  Profile.shaped_of_unbatched rfl (by decide : ∀ d ∈ [2], 0 < d)

/-- The profile of the key switch authorization has `Profile.Shaped`: its one group has a
factor, and below four products nothing more is asked. -/
theorem keySwitchKey_shaped (slackBits : ℕ) : (Profile.keySwitchKey slackBits).Shaped :=
  Profile.shaped_of_unbatched rfl (by decide : ∀ d ∈ [2], 0 < d)

/-- The Pallas reduction of SaplingRecovery has 43 pad words, the measured `Layout::words`: 37
of the messages and 6 of the one product with its sacrifice. -/
theorem saplingRecovery_padTotal (slackBits : ℕ) :
    padTotal (Profile.saplingRecovery slackBits) = 43 :=
  (by decide : padTotal (Profile.saplingRecovery 0) = 43)

/-- The Pallas reduction of the key switch authorization has 31 pad words, the measured
`Layout::words`: 25 of the messages and 6 of the one product with its sacrifice. -/
theorem keySwitchKey_padTotal (slackBits : ℕ) :
    padTotal (Profile.keySwitchKey slackBits) = 31 :=
  (by decide : padTotal (Profile.keySwitchKey 0) = 31)

/-- **The integers of the SaplingRecovery key**: `KeyNumbers` for its profile at its pad
addresses, with 98 data columns and 13 digits of 20 bits. No hypothesis is left. The profile
is below four products, and the field `shaped` is `saplingRecovery_shaped`. The numbers are
measurements at `9e958c4c` (module docstring), of a key whose digest nothing pins. -/
theorem saplingRecovery_keyNumbers (slackBits : ℕ) :
    KeyNumbers saplingRecoveryAddresses (Profile.saplingRecovery slackBits) 98 20 13 where
  lanes := rfl
  fits := saplingRecovery_fits slackBits
  pad := le_of_eq (saplingRecovery_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 98 ≤ 2 ^ 7)
  log := rfl
  pallas_count := (by norm_num : 25 * 59 + 43 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 16 ≤ 80)
  count := (by norm_num : 196 * 80 + 256 * 23 + 25 * 59 < 2 ^ 24)
  fold_le := (by norm_num : 80 ≤ 2 ^ 16)
  fingerprint := (by norm_num : 1 + (25 * 59 + 43 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  coordinate := (by norm_num : 1 + (196 * 80 + 256 * 23 + 25 * 59) + 24 ≤ 2 * 2 ^ 16)
  shaped := saplingRecovery_shaped slackBits
  degree_pos := show 0 < 2 from by decide
  group_le := show ∀ k ∈ [2], k ≤ 2 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

/-- **The integers of the key switch authorization key**: `KeyNumbers` for its profile at its
pad addresses, with 16 data columns and 13 digits of 20 bits. No hypothesis is left. The
profile is below four products, and the field `shaped` is `keySwitchKey_shaped`. The numbers
are measurements at `8fd5d966`, and the same at `9e958c4c` (module docstring). -/
theorem keySwitchKey_keyNumbers (slackBits : ℕ) :
    KeyNumbers keySwitchKeyAddresses (Profile.keySwitchKey slackBits) 16 20 13 where
  lanes := rfl
  fits := keySwitchKey_fits slackBits
  pad := le_of_eq (keySwitchKey_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 16 ≤ 2 ^ 6)
  log := rfl
  pallas_count := (by norm_num : 25 * 55 + 31 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 14 ≤ 78)
  count := (by norm_num : 32 * 78 + 256 * 20 + 25 * 55 < 2 ^ 24)
  fold_le := (by norm_num : 78 ≤ 2 ^ 14)
  fingerprint := (by norm_num : 1 + (25 * 55 + 31 * 256 + 24) + 24 ≤ 2 * 2 ^ 14)
  coordinate := (by norm_num : 1 + (32 * 78 + 256 * 20 + 25 * 55) + 24 ≤ 2 * 2 ^ 14)
  shaped := keySwitchKey_shaped slackBits
  degree_pos := show 0 < 2 from by decide
  group_le := show ∀ k ∈ [2], k ≤ 2 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

end PQZcash.Hinoki.ZK.Recovery

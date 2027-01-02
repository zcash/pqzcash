module

public import PQZcash.Hinoki.ZK.BridgeRunLayout

@[expose] public section

/-!
# The addresses of the pads at the Recovery key

`BridgeRunLayout` proves `Bridge.Layout`, `QuotientLayout`, `Forest.Layout` and `Forest.Sized`
for every bridge whose committed bits follow `PadAddresses`. This file checks the numbers of
`Profile.recovery` that they need. The source is `zakura-core/common` at `aebabca8`.

## Numerals taken by reading

None of these is computed from the key in this development.

* 25 column sums: `COLUMNS = 2 * ⌈255 / 20⌉ - 1`, `pcs/bitz/mod.rs:29-31`. It is `columns` of
  `Profile.recovery`.
* 143 Pallas pad words: `masked_pallas::Layout::words`,
  `proof/reductions/masked_pallas.rs:72-79`, at the counts `93 + 3 * 12 + 2 * 4 + 6` of
  `notes/schedule.md`.
* 44 data columns: the honest fixture absorbs 88 folds, and `folds = active_columns * 2`,
  `pcs/bitz/mod.rs:91-93`.
* The first pad at bit `3703040`: the fixture commits to `30231` words, of which `867` are mask
  words, so `end_word = 29364` (`notes/schedule.md`), and the pads take `55552` bits
  (`recoveryAddresses_endBit`). It is `first_bit` of `pcs/bitz/mod.rs:68`. The number of witness
  bits is known only up to the rounding to 128.
* At most `38058 = 25 * 58 + 143 * 256` terms of the Pallas congruence: the capacity of
  `pallas_bridge`, `pcs/bitz/mod.rs:317`, with the inferred `columnBits = 58`. With the 24 pad
  bits of the quotient a fingerprint has at most `38082` terms (`pallas_terms`, `:78`). A
  coordinate congruence has at most `14122 = 88 * 80 + 22 * 256 + 25 * 58` terms (`fp64_terms`,
  `:79-81`), which is proved here from the profile.

## Results

* `recoveryAddresses W`: `PadAddresses` of Recovery for `W` witness bits, with the starts of its
  regions.
* `recovery_fits`: `PadAddresses.Fits` for 44 data columns, when the data columns end before the
  first pad and the last pad is a bit of the table. `recovery_fits_fixture`: both hold at the
  first pad of the fixture.

## Scope

`Bridge.Layout.data` asks that no pad bit is in a data column, which is `Fits.data_le`:
`active * 2 ^ rowsLog ≤ firstBit`. It holds at the first pad of the fixture, `44 * 2 ^ 16 =
2883584 ≤ 3703040`. It excludes two cases of the Rust. A relation without `arithmetic_bits` has
every column as a data column (`pcs/bitz/mod.rs:64-65`), so its pads are in data columns. A
separated relation without binary-only bits has its arithmetic bits not rounded to the rows
(`circuit/relation/separated_binary.rs:290-296`), so its pads can start in the last data column.
In both the Rust corrects the weights of the opening at the pad addresses
(`pcs/bitz/mod.rs:698-704`), which this model does not have.
No theorem here says that the Rust prover has these committed bits.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-- The addresses of Recovery for `W` witness bits: 143 Pallas pad words, 88 folds, 25 column
sums and 22 rounds. The numbers 143 and 88 are by reading. -/
def recoveryAddresses (W : ℕ) : PadAddresses where
  witnessBits := W
  pallasWords := 143
  folds := 88
  columns := 25
  logBits := 22

section Addresses

variable (W : ℕ)

/-- The pads of the rounds start 101 words after the first pad. -/
theorem recoveryAddresses_roundStart :
    (recoveryAddresses W).roundStart = (recoveryAddresses W).firstBit + 12928 := by
  simp only [PadAddresses.roundStart, PadAddresses.columnStart, PadAddresses.firstBit,
    recoveryAddresses]
  omega

/-- The Pallas pads start 145 words after the first pad. -/
theorem recoveryAddresses_pallasStart :
    (recoveryAddresses W).pallasStart = (recoveryAddresses W).firstBit + 18560 := by
  rw [PadAddresses.pallasStart, recoveryAddresses_roundStart]
  -- `omega`, not `simp`: the kernel checks the closing `rfl` one successor at a time.
  have h : (recoveryAddresses W).logBits = 22 := rfl
  omega

/-- The pads of the quotients start 431 words after the first pad. -/
theorem recoveryAddresses_quotientStart :
    (recoveryAddresses W).quotientStart = (recoveryAddresses W).firstBit + 55168 := by
  rw [PadAddresses.quotientStart, recoveryAddresses_pallasStart]
  have h : (recoveryAddresses W).pallasWords = 143 := rfl
  omega

/-- The pads end 434 words after the first pad. -/
theorem recoveryAddresses_endBit :
    (recoveryAddresses W).endBit = (recoveryAddresses W).firstBit + 55552 := by
  rw [PadAddresses.endBit, recoveryAddresses_quotientStart]

/-- The first pad of the fixture: every number of witness bits from `3702913` to `3703040` has
its first pad at `3703040`. -/
theorem recoveryAddresses_firstBit (h₁ : 3702912 < W) (h₂ : W ≤ 3703040) :
    (recoveryAddresses W).firstBit = 3703040 := by
  simp only [PadAddresses.firstBit, recoveryAddresses]
  omega

/-- At the first pad of the fixture the pads end at word `29364`. -/
theorem recoveryAddresses_endWord (h₁ : 3702912 < W) (h₂ : W ≤ 3703040) :
    (recoveryAddresses W).endBit = 29364 * 128 := by
  rw [recoveryAddresses_endBit, recoveryAddresses_firstBit W h₁ h₂]

end Addresses

section Fits

variable {groups : List ℕ} {slackBits W : ℕ}

/-- **The addresses of Recovery fit `Profile.recovery` with 44 data columns.** A fold pad of 80
bits fits 128, a column pad of 58 bits and a quotient pad of 24 bits fit 64.

Conditional on `hdata`: the 44 data columns end before the first pad. On `hend`: the last pad
is one of the `2 ^ 22` bits of the table. -/
theorem recovery_fits (hdata : 44 * 2 ^ 16 ≤ (recoveryAddresses W).firstBit)
    (hend : (recoveryAddresses W).endBit ≤ 2 ^ 22) :
    (recoveryAddresses W).Fits (Profile.recovery groups slackBits) 44 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := by change 80 ≤ 128; norm_num
  columnBits_le := by change 58 ≤ 64; norm_num
  quotientBits_le := by change 24 ≤ 64; norm_num
  data_le := hdata
  end_le := hend

/-- **Both conditions hold at the first pad of the fixture**: `44 * 2 ^ 16 = 2883584 ≤ 3703040`,
and the pads end at bit `3758592 ≤ 2 ^ 22`. -/
theorem recovery_fits_fixture (h₁ : 3702912 < W) (h₂ : W ≤ 3703040) :
    (recoveryAddresses W).Fits (Profile.recovery groups slackBits) 44 :=
  recovery_fits
    (by rw [recoveryAddresses_firstBit W h₁ h₂]; norm_num)
    (by rw [recoveryAddresses_endWord W h₁ h₂]; norm_num)

end Fits

end PQZcash.Hinoki.ZK.Recovery

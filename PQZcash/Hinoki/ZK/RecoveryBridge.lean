module

public import PQZcash.Hinoki.ZK.Fp64Rows

@[expose] public section

/-!
# The bridge at the numbers of the Recovery key

`Fp64Rows` derives the congruences of row 17 for a `Bridge`, conditional on `Bridge.Public`, and
the bounds `Rows.Shape` from numbers of the key. This file gives what can be stated for the
Recovery profile without the circuit: the coordinates of the field of the 64-bit sumcheck, the
numbers, and the addresses of the pad bits as `Layout::new` fixes them. The source is
`zakura-core/common` at `aebabca8`.

## Objects

* `fq2Quadratic` are the two coordinates of `Fp64.Fq2 = Fq[u] / (u ^ 2 - 2)` over the integers
  below `Fp64.modulus`: `Checks.Quadratic` for the field of rows 11 to 13.
* `PadAddresses` holds the starts of the pad regions from the number of witness bits and of
  Pallas pad words, as `Layout::new` computes them (`pcs/bitz/mod.rs:53-89`).

## Results

* `modulus_le`: a coordinate fits 64 bits.

## What remains by reading

* That the Rust has 44 data columns, 143 Pallas pad words and at most `38058` Pallas terms at this
  key is a reading of the Rust. No theorem derives a number from the circuit.
* That the witness words of the Rust keep each pad at these addresses is read, not proved.
  For a bridge whose committed bits follow `PadAddresses`, `BridgeRunLayout.lean` proves
  `Bridge.Layout`, `QuotientLayout`, `Forest.Layout` and `Forest.Sized`, with the trees placed
  by `PadAddresses.forest` as `bitz::reduce` does; `PadAddresses.pallas_built`
  (`PallasLayout.lean`) gives them for the bridge of the Pallas model. No theorem compares those
  committed bits with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Fields Schedule Checks

/-! ## The coordinates of the field of the 64-bit sumcheck -/

section Field

open CompPoly.Extension

/-- The index of a coordinate of the extension. -/
def fq2Index (k : Fin 2) : Fin Fp64.extensionParams.toExtensionParams.d := k

/-- The integers `a` and `b` represent `a + b u`. -/
theorem fq2_repr (a b : ℕ) :
    ((a : Fp64.Fq2)) + Ext.gen * (b : Fp64.Fq2) = Fp64.ofCoordinates (a : Fp64.Fq) b := by
  rw [Fp64.ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase, ← Ext.algebraMap_eq_ofBase, map_natCast,
    map_natCast, mul_comm]

/-- The coordinates of `a + b u`. -/
theorem coeff_ofCoordinates (a b : Fp64.Fq) (k : Fin 2) :
    Ext.coeff (Fp64.ofCoordinates a b) (fq2Index k) = if k = 0 then a else b := by
  rw [Fp64.ofCoordinates, Ext.coeff_ofFn]
  fin_cases k <;> rfl

/-- An element is its two coordinates. -/
theorem fq2_eq_ofCoordinates (x : Fp64.Fq2) :
    x = Fp64.ofCoordinates (Ext.coeff x (fq2Index 0)) (Ext.coeff x (fq2Index 1)) := by
  refine Ext.ext fun i => ?_
  rw [Fp64.ofCoordinates, Ext.coeff_ofFn]
  have hi : (i : ℕ) < 2 := i.isLt
  obtain h | h : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  · simp only [h, ↓reduceIte]
    exact congrArg _ (Fin.ext h)
  · simp only [h, Nat.one_ne_zero, ↓reduceIte]
    exact congrArg _ (Fin.ext h)

/-- The two coordinates of `Fp64.Fq2` over the integers below `Fp64.modulus`, on the basis
`1, u` with `u ^ 2 = 2` (`fp64_field.rs:91-97`). -/
def fq2Quadratic : Quadratic Fp64.Fq2 Fp64.modulus where
  u := Ext.gen
  coord x k := (Ext.coeff x (fq2Index k)).val
  coord_lt x k := ZMod.val_lt _
  eq_coord x := by
    rw [fq2_repr, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact fq2_eq_ofCoordinates x
  unique a b x h := by
    rw [fq2_repr] at h
    subst h
    rw [coeff_ofCoordinates, coeff_ofCoordinates]
    exact ⟨(ZMod.val_natCast ..).symm, (ZMod.val_natCast ..).symm⟩

/-- A coordinate of `Fp64.Fq2` fits 64 bits. -/
theorem modulus_le : Fp64.modulus ≤ 2 ^ 64 := by
  unfold Fp64.modulus
  omega

end Field

/-! ## The addresses of the pads -/

/-- The starts of the pad regions of the witness, from the number of witness bits and the number
of Pallas pad words, as `Layout::new` computes them (`pcs/bitz/mod.rs:53-89`) for `folds` folds,
`columns` column sums and `logBits` rounds. -/
structure PadAddresses where
  /-- The number of witness bits before the pads. -/
  witnessBits : ℕ
  /-- The number of Pallas pad words. -/
  pallasWords : ℕ
  /-- The number of column folds. -/
  folds : ℕ
  /-- The number of column sums. -/
  columns : ℕ
  /-- The number of rounds of the 64-bit sumcheck. -/
  logBits : ℕ

namespace PadAddresses

variable (A : PadAddresses)

/-- The first pad bit: the witness bits rounded up to a word of 128 bits. -/
def firstBit : ℕ := (A.witnessBits + 127) / 128 * 128

/-- The start of the pads of the column sums, after one word for each fold. -/
def columnStart : ℕ := A.firstBit + A.folds * 128

/-- The start of the pads of the rounds, after 64 bits for each column, rounded up to a word. -/
def roundStart : ℕ := (A.columnStart + A.columns * 64 + 127) / 128 * 128

/-- The start of the Pallas pads, after two words for each of the two pads of a round. -/
def pallasStart : ℕ := A.roundStart + A.logBits * 256

/-- The start of the pads of the six quotients, after two words for each Pallas pad. -/
def quotientStart : ℕ := A.pallasStart + A.pallasWords * 256

/-- The address of the first pad bit of fold `i` (`pcs/bitz/mod.rs:438-448`). -/
def foldPad (i : ℕ) : ℕ := A.firstBit + 128 * i

/-- The address of the first pad bit of column sum `k` (`pcs/bitz/mod.rs:454-466`). -/
def columnPad (k : ℕ) : ℕ := A.columnStart + 64 * k

/-- The address of the first bit of pad `n` of the rounds, with `n = 2 * t + k` for pad `k` of
round `t` (`pcs/bitz/mod.rs:449-453`). -/
def roundPad (n : ℕ) : ℕ := A.roundStart + 128 * n

/-- The address of the first pad bit of quotient `i`: the Pallas quotient is `0`, the
fingerprints are `1` to `3` and the coordinates `4` and `5` (`pcs/bitz/mod.rs:370-373`,
`548-553`). -/
def quotientPad (i : ℕ) : ℕ := A.quotientStart + 64 * i

/-- **The pad regions are in order and do not overlap**, when a fold has at most 128 pad bits and
a column sum at most 64: the folds end before the columns, the columns before the rounds, the
rounds before the Pallas pads, and the Pallas pads before the quotients. -/
theorem regions (foldBits columnBits : ℕ) (hf : foldBits ≤ 128) (hc : columnBits ≤ 64) :
    (∀ i < A.folds, A.witnessBits ≤ A.foldPad i ∧ A.foldPad i + foldBits ≤ A.columnStart) ∧
      (∀ k < A.columns, A.columnPad k + columnBits ≤ A.roundStart) ∧
      (∀ n < 2 * A.logBits, A.roundPad n + 128 ≤ A.pallasStart) ∧
      A.pallasStart ≤ A.quotientStart := by
  refine ⟨fun i hi => ?_, fun k hk => ?_, fun n hn => ?_, ?_⟩
  · simp only [foldPad, columnStart, firstBit]
    have := Nat.succ_le_of_lt hi
    have := Nat.mul_le_mul_left 128 this
    omega
  · simp only [columnPad, roundStart]
    have := Nat.mul_le_mul_left 64 (Nat.succ_le_of_lt hk)
    omega
  · simp only [roundPad, pallasStart]
    omega
  · simp only [quotientStart]
    omega

end PadAddresses

end PQZcash.Hinoki.ZK.Recovery

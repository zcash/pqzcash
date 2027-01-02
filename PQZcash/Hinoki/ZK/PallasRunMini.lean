module

public import PQZcash.Hinoki.ZK.BridgeRunLayout
public import PQZcash.Hinoki.ZK.RecoveryBridge
public import PQZcash.Hinoki.ZK.RecoveryRomPass
public import PQZcash.Hinoki.ZK.PallasRowsMini
public import PQZcash.Hinoki.ZK.PallasLayout

@[expose] public section

/-!
# An instance of the model of the Pallas side

The endpoints with the Pallas side modelled are conditional on public facts, on the layouts of
the witness words, on numbers of the key and on the relation. This file gives an instance in
which every one of them is proved. `RecoveryRomWorkPlainMini.lean` applies an endpoint at it. It
is a consistency check of the hypotheses. The sizes are not those of Recovery.

## The instance

* The field of the Pallas side is `ZMod 7`, with the gate, the limbs and the canonical
  representatives of `PallasRowsMini`: one group of five factors with tables of two entries,
  so four products and the batched product sumcheck, one round of the gate sumcheck, two rounds
  of the product sumcheck, and two slots of three bits. The reduction draws 33 pad words.
* The profile has `2 ^ 15` committed bits in `2 ^ 2` columns of `2 ^ 13` rows, one data
  column, one column sum of eight bits, fifteen rounds of the 64-bit sumcheck over `Fp64.Fq2`,
  two folds of 80 bits, quotients of 14 bits and no binary gate.
* The addresses are `PadAddresses` for 8192 witness bits and 33 Pallas pad words: the pads of
  the folds are at `8192`, that of the column sum at `8448`, the 30 pads of the rounds at
  `8576`, the 33 pad words at `12416` and the six quotients at `20864`. The witness has 166
  words of 128 bits, which `PadAddresses.pallas` packs. The bits of pad word `i` are the
  canonical representative of the word, at `12416 + 256 * i`.
* The witness is two numbers below 8, the values of the two slots, at the addresses `0` to `5`. The
  relation `Sat` is that the gate of `PallasRowsMini` sums to minus its constant minus its linear
  part on the two slots. `sat_two_three` names a witness that satisfies it.

## Results

* `built`: `Pallas.Built` for the instance, for every trace-dual basis.
* `relation`: `Pallas.Relation` for `Sat`; `pallas_public`, `batched`, `padTotal_eq`.

## What it does not show

* The gates of the binary circuit are empty.
* The basis is that of `Checks.exists_dualBasis`, so it is not computed. The
  basis of the Rust, for which `RustBasis.dualBasis` proves the same facts, is not used here.
* The committed vector has 711 words: 166 witness words, 415 mask words, 128 trace seeds, the
  blind and its square. No opening is in this file.
* The pad words are placed in the order of the draws, which is one choice of
  `Pallas.pallasPad`. The model is of the designed prover with placement S.
-/

namespace PQZcash.Hinoki.ZK.Recovery.PallasRunMini

open PQZcash.Oracle PQZcash.Fields Schedule Checks

attribute [local instance] PallasMini.fact_prime

/-- The field of the Pallas side. -/
abbrev F : Type := PallasMini.F

/-- The profile: a Pallas side with one group of five factors, one round of the gate sumcheck and
two rounds of the product sumcheck, and `2 ^ 2` columns of `2 ^ 13` rows, one column sum of eight
bits, fifteen rounds, two folds of 80 bits and quotients of 14 bits. -/
abbrev profile : Profile where
  eqLog := 0
  degree := 5
  gateRounds := 1
  groups := [5]
  batchRounds := 2
  columns := 1
  columnBits := 8
  logBits := 15
  folds := 2
  foldBits := 80
  quotientBits := 14
  columnsLog := 2
  rowsLog := 13
  gateLog := 0
  productLog := 0
  lanes := 128
  slackBits := 0

/-- The addresses: 8192 witness bits, 33 Pallas pad words, two folds, one column sum and
fifteen rounds. -/
def addresses : PadAddresses where
  witnessBits := 8192
  pallasWords := 33
  folds := 2
  columns := 1
  logBits := 15

/-- The addresses fit the profile with one data column. -/
theorem fits : addresses.Fits profile 1 where
  folds_eq := rfl
  columns_eq := rfl
  logBits_eq := rfl
  foldBits_le := by decide
  columnBits_le := by decide
  quotientBits_le := by decide
  data_le := by decide
  end_le := by decide

/-- **The profile is batched**: four products, which fit the cube of two rounds. -/
theorem batched : profile.Batched :=
  ⟨rfl, by decide, by decide⟩

/-- **The reduction draws 33 pad words**: one for row 2, five for the round of row 3, five and
twelve for the factors and the products, four for the two rounds of row 8 and six for row 9. -/
theorem padTotal_eq : padTotal profile = 33 := by decide

/-! ## The relation and the witness -/

/-- The bits of the witness: the three bits of each of its two numbers, at the addresses `0` to
`2` and `3` to `5`. -/
def data (_ : Unit) (w : Fin 8 × Fin 8) (a : ℕ) : Bool :=
  if a < 3 then w.1.val.testBit a else if a < 6 then w.2.val.testBit (a - 3) else false

/-- The values of the two slots of a witness in the field. -/
def vals (w : Fin 8 × Fin 8) (s : ℕ) : F := (slotVal 3 (data () w) PallasMini.limbs s : F)

/-- The relation of the instance: the gate of `PallasRowsMini` sums to minus its constant minus
its linear part on the slots of the witness. -/
def Sat (_ : Unit) (w : Fin 8 × Fin 8) : Prop :=
  gateSum [5] 1 (PallasMini.gateData.table 2 (vals w)) =
    -PallasMini.gateData.constant - PallasMini.gateData.linear 2 (vals w)

instance (x : Unit) (w : Fin 8 × Fin 8) : Decidable (Sat x w) :=
  inferInstanceAs (Decidable (_ = _))

/-- The witness `(2, 3)` of `PallasRowsMini` is a pair of the relation. -/
theorem sat_two_three : Sat () (2, 3) := by decide

section Defs

variable {HC Hd Pins Why : Type}

variable (basis : Fin 128 → F128)

/-- The data of the model at the instance: `PadAddresses.pallas` at `addresses`, with 166
witness words of 128 bits, one data column, and the gate, the limbs and the representatives of
`PallasRowsMini`. -/
def pallas : Pallas profile 166 Fp64.modulus 7 F Fp64.Fq2 Unit (Fin 8 × Fin 8) Hd Pins :=
  addresses.pallas profile 166 7 basis fq2Quadratic 1 data PallasMini.canon 3 1 2
    (fun _ => PallasMini.limbs) (fun _ _ => PallasMini.gateData)

local notation "𝔄" =>
  (pallas basis : Pallas profile 166 Fp64.modulus 7 F Fp64.Fq2 Unit (Fin 8 × Fin 8) Hd Pins)

variable (g : F128ˣ)

/-- The trees of the instance: `PadAddresses.forest` for one data column. -/
def forest : Forest profile :=
  addresses.forest profile 1 g

/-- The public data of the tables: the leaves of the trees and the circuit without gates. -/
def source : Source profile F Fp64.Fq2 Unit Hd Pins :=
  addresses.pallasSource 166 7 basis g fq2Quadratic 1 data PallasMini.canon 3 1 2
    (fun _ => PallasMini.limbs) (fun _ _ => PallasMini.gateData) (fun _ => RowsMini.noCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0)

variable (dual : Fin 128 → F128) (rho : F128)

/-- The replay data: 166 witness words of 128 committed bits each, and the public root of the
trees. -/
@[reducible] def compiled : Compiled profile F Fp64.Fq2 Unit Hd Pins :=
  addresses.pallasCompiled 166 7 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho g
    fq2Quadratic 1 data PallasMini.canon 3 1 2 (fun _ => PallasMini.limbs)
    (fun _ _ => PallasMini.gateData) (fun _ => RowsMini.noCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0)

local notation "𝒫" =>
  (compiled basis g dual rho : Compiled profile F Fp64.Fq2 Unit Hd Pins)

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 : Bridge profile 166 Fp64.modulus F Fp64.Fq2 Unit (Fin 8 × Fin 8) Hd Pins)

local notation "ℋ" =>
  (Bridge.rows 𝒫 𝔅 : Rows profile 166 F Fp64.Fq2 Unit (Fin 8 × Fin 8) Hd Pins)

/-- **The numbers of the Pallas side of the instance.** -/
theorem pallas_public : (𝔄).Public where
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [5], k ≤ 5 from by decide
  modulus_le := show 7 ≤ 2 ^ 256 from by decide
  digits_le := show 7 ≤ 2 ^ (3 * 1) from by decide
  slot_lt := fun _ => show ∀ l ∈ PallasMini.limbs, l.slot < 2 from by decide
  limb_pos := fun _ => show ∀ l ∈ PallasMini.limbs, l.pos + 1 ≤ 1 from by decide

/-- The two limbs are in the first six bits. -/
theorem limbs_address : ∀ l ∈ PallasMini.limbs, l.address + l.width ≤ 6 := by decide

variable (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho)

include D

/-- **The committed bits of the instance follow the addresses**, with the bits of the pad
words between the pads. -/
theorem packed : (𝔅).Packed 𝒫 addresses data (fun _ _ => addresses.padGap PallasMini.canon) :=
  addresses.pallas_packed 𝒫 D rfl (show 2 ^ 7 ≤ 128 from by decide)
    (show addresses.endBit ≤ 166 * 2 ^ 7 from by decide) fq2Quadratic 1 data PallasMini.canon
    3 1 2 (fun _ => PallasMini.limbs) (fun _ _ => PallasMini.gateData)

/-- **The public data, the trees and the packing of the instance**: `Pallas.Built`, for a
trace-dual basis. Every number of `PadAddresses.pallas_built` is checked. -/
theorem built : Pallas.Built 𝒫 (source basis g) 𝔄 (forest g) := by
  refine addresses.pallas_built (p := profile) 166 7 (fun x i => Trace.tr 128 (dual i * x))
    basis dual rho g fq2Quadratic 1 data PallasMini.canon 3 1 2 (fun _ => PallasMini.limbs)
    (fun _ _ => PallasMini.gateData) (fun _ => RowsMini.noCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) D rfl ?_ ?_ ?_ fits ?_ modulus_le rfl ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (by decide : 2 ^ 7 ≤ 128)
  · exact (by decide : 7 ≤ 15)
  · exact (by decide : addresses.endBit ≤ 166 * 2 ^ 7)
  · exact (by decide : padTotal profile ≤ 33)
  · exact (by decide : 1 ≤ 2 ^ 2)
  · exact fun _ l hl => (limbs_address l hl).trans (by decide : 6 ≤ 1 * 2 ^ 13)
  · exact fun _ => (by decide : ∀ k : Fin 1, colBound 3 1 PallasMini.limbs k < 2 ^ 8)
  · exact (by decide : 1 * 8 + 33 * 256 + 14 < 2 ^ 14)
  · exact (by decide : 64 + 13 ≤ 80)
  · exact (by decide : 2 * 80 + 256 * 15 + 1 * 8 < 2 ^ 14)
  · exact (by decide : 80 ≤ 2 ^ 13)
  · exact (by decide : 1 + (1 * 8 + 33 * 256 + 14) + 14 ≤ 2 * 2 ^ 13)
  · exact (by decide : 1 + (2 * 80 + 256 * 15 + 1 * 8) + 14 ≤ 2 * 2 ^ 13)
  · exact fun _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), Nat.zero_le _⟩

/-- The slot values of the model are those of the witness. -/
theorem values_eq (ctx : Ctx Unit Hd Pins) (w : Fin 8 × Fin 8) :
    (𝔄).values 𝒫 ctx w = vals w :=
  funext fun s =>
    Pallas.values_of_packed (P := 𝒫) (A := 𝔄) (Ad := addresses) (data := data)
      (packed basis g dual rho D)
      (fun _ l hl => (limbs_address l hl).trans (by decide : 6 ≤ addresses.firstBit)) ctx w s

/-- **`Pallas.Relation` of the instance**: for a pair of `Sat` the gate sums to minus its
constant minus its linear part on the slot values in the committed bits. -/
theorem relation : Pallas.Relation 𝒫 𝔄 Sat := fun ctx w hw _ => by
  rw [values_eq basis g dual rho D ctx w]
  exact hw

omit D in
/-- The circuit without gates holds for all bits. -/
theorem gateRel (x : Unit) (w : Fin 8 × Fin 8) :
    (source basis g : Source profile F Fp64.Fq2 Unit Hd Pins).GateRel 𝒫 (ℋ).base x w :=
  fun _ _ _ =>
    ⟨fun _ hg => absurd hg (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

end Defs

end PQZcash.Hinoki.ZK.Recovery.PallasRunMini

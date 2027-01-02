module

public import PQZcash.Hinoki.ZK.BridgeRunRecovery
public import PQZcash.Hinoki.ZK.PallasLayout
public import PQZcash.Hinoki.ZK.RecoveryRomOpen
public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.Fp64Rows
public import PQZcash.Hinoki.ZK.PallasBridge
public import PQZcash.Hinoki.ZK.PallasFinal

@[expose] public section

/-!
# The model of the Pallas side at the Recovery key

`PallasLayout` builds the data `Pallas`, the public data and the replay data at pad addresses,
and proves the layouts and bounds of the endpoints from numbers. This file checks the numbers
of `Profile.recovery` with the groups `[2, 3, 4, 5, 3]` at `recoveryAddresses`. The source is
`zakura-core/common` at `aebabca8`.

## Numerals taken by reading

Those of `BridgeRunRecovery`: 25 column sums, 143 Pallas pad words, 44 data columns, and the
first pad of the fixture. And two of the Pallas side: a limb and a digit have 20 bits
(`LIMB_BITS`, `pcs/bitz/mod.rs:29`) and a weight has 13 digits (`LIMBS`, `:30`). The groups
`[2, 3, 4, 5, 3]` are a guess of the split of the 17 factors, as in `Prefix`.

## Results

* `recoveryPallas`, `recoveryPallasSource`, `recoveryPallasCompiled`: the data, the public
  data and the replay data of the model at `recoveryAddresses W` with 44 data columns.
* `recovery_key_pallas_public`: `Pallas.Public`, from the modulus and two facts on the limbs.
* `recovery_key_colBound`: `hcol` at the key, from the test of `with_opening` on the number of
  limbs.
* `recovery_key_pallas_built`: `Pallas.Built` at the key. Every numeral of the profile is
  checked.

## What stays a hypothesis at the key, and why

* The limbs. `hslot`, `hpos`, `hwidth`, `hlimb` and `hlen` are public facts about the list
  `limbs` of the relation: the limbs name the slots, a limb with the 13 digits stays in the 25
  columns, a limb has at most 20 bits and is in the 44 data columns, and their number times
  `(2 ^ 20 - 1) ^ 2` is below `2 ^ 58`. The Rust derives the limbs from the slots of the
  compiled relation (`fp64_bit_sumcheck.rs:93-109`) and sets `column_bits` from the last bound
  (`:110-112`). This development has no definition of the compiled Recovery relation, so the
  list is an argument.
* The relation. `hrel : Pallas.Relation` says, for the gate `gate ctx e` at each equation point
  `e` and the slot values `v` of a satisfying witness,
  `gateSum groups gateRounds (table slots v) = -constant - linear slots v`. For Hinoki the gate
  at `e` is the batch of `Hinoki::batch` (`proof/mod.rs:214-235`): `words` and `constant` are
  the linear parts and the constants of the equations with the weights of `e`, and the tables
  are the factors of the products with these weights. The statement then follows from each
  equation of the relation holding on `v`. To prove it one needs a definition of the compiled
  Recovery relation (its equations, products, bit products, selections and slots,
  `circuit/relation/mod.rs:427-450`), the gate built from it, and the proof that a satisfying
  witness makes each equation zero. None of the three is in this development: `RecoverySource`
  says that no `Source` or `Base` of Hinoki is defined. `hgates` is the same question for the
  binary gates.
* The basis, the packing and the fixture: `D`, `hpk`, `hpacking`, `hend`, `Ft`.

No theorem here says that the Rust prover has these committed bits. The pad words are placed
in the order of the draws, one choice of `Pallas.pallasPad`. The model is of the designed
prover with placement S.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The numbers of the key -/

section Numbers

variable {slackBits : ℕ}

/-- **`hcol` at the Recovery key.** When a limb has at most 20 bits and the number of limbs
times `(2 ^ 20 - 1) ^ 2` is below `2 ^ 58`, the test from which the Rust sets `column_bits`
(`fp64_bit_sumcheck.rs:110-112`), `colBound` is below `2 ^ 58` at every column. -/
theorem recovery_key_colBound (limbs : List Limb) (hwidth : ∀ l ∈ limbs, l.width ≤ 20)
    (hlen : limbs.length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58) (k : ℕ) :
    colBound 20 13 limbs k < 2 ^ 58 :=
  (colBound_le_length 20 13 k limbs hwidth).trans_lt hlen

end Numbers

/-! ## The data at the key -/

section Defs

variable {Fp : Type} [Field Fp] [DecidableEq Fp] {Stmt Wit Hd Pins : Type} {slackBits m : ℕ}

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt Hd Pins → List Limb)
  (gate : Ctx Stmt Hd Pins →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)

/-- The data of the model at the Recovery key: `PadAddresses.pallas` at `recoveryAddresses W`
with 44 data columns over `Fp64.Fq2`, limbs and digits of 20 bits and 13 digits. The bits of
the witness, the representatives, the limbs and the gate are arguments. -/
def recoveryPallas :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit Hd Pins :=
  (recoveryAddresses W).pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words packingLog
    basis fq2Quadratic 44 data C 20 13 slots limbs gate

/-- The public data of the tables at the Recovery key, for a circuit given as an argument. -/
def recoveryPallasSource :
    Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd Pins :=
  (recoveryAddresses W).pallasSource words packingLog basis g fq2Quadratic 44 data C 20 13
    slots limbs gate circuit gateWeight bindWeight

/-- The replay data at the Recovery key, whose public root is that of the trees. -/
@[reducible] def recoveryPallasCompiled :
    Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd Pins :=
  (recoveryAddresses W).pallasCompiled words packingLog coord basis dual rho g fq2Quadratic 44
    data C 20 13 slots limbs gate circuit gateWeight bindWeight

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit Hd Pins)

local notation "𝔉" =>
  (PadAddresses.forest (recoveryAddresses W) (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44 g :
    Forest (Profile.recovery [2, 3, 4, 5, 3] slackBits))

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight : Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd Pins)

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd Pins)

/-- **`Pallas.Public` at the Recovery key.** A round of row 3 has five messages and no group
has more than five factors; a representative below `2 ^ 256` has 13 digits of 20 bits.

Conditional on `hm`: the modulus is at most `2 ^ 256`. On `hslot` and `hpos`: the limbs name
the first `slots` slots, and a limb with the 13 digits stays in the 25 columns. -/
theorem recovery_key_pallas_public (hm : m ≤ 2 ^ 256)
    (hslot : ∀ ctx, ∀ l ∈ limbs ctx, l.slot < slots)
    (hpos : ∀ ctx, ∀ l ∈ limbs ctx, l.pos + 13 ≤ 25) : (𝔄).Public where
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [2, 3, 4, 5, 3], k ≤ 5 from by decide
  modulus_le := hm
  digits_le := hm.trans (Nat.pow_le_pow_right (by decide) (by decide : 256 ≤ 20 * 13))
  slot_lt := hslot
  limb_pos := hpos

/-- **The public data, the trees and the packing at the Recovery key**: `Pallas.Built` for the
prover built at `recoveryAddresses W`. Every numeral of `Profile.recovery` that
`PadAddresses.pallas_built` asks is checked: 143 pad words, 88 folds for 44 data columns, the
22 rounds, and the counts of the trees and of the congruences.

Named assumptions. The basis and the packing: `D`, `hpk`, `hpacking`, `hend`. Numbers by
reading: `Ft` (see `recovery_fits_fixture`). The limbs of the relation: `hwidth`, `hlen`,
`hlimb`. The shape of the circuit: `hshape`. -/
theorem recovery_key_pallas_built
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ 128)
    (hpacking : packingLog ≤ 22)
    (hend : (recoveryAddresses W).endBit ≤ words * 2 ^ packingLog)
    (Ft : (recoveryAddresses W).Fits (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44)
    (hwidth : ∀ ctx, ∀ l ∈ limbs ctx, l.width ≤ 20)
    (hlen : ∀ ctx, (limbs ctx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ ctx, ∀ l ∈ limbs ctx, l.address + l.width ≤ 44 * 2 ^ 16)
    (hshape : ∀ ctx, (circuit ctx).WellFormed 20) :
    Pallas.Built 𝒫 𝒮 𝔄 𝔉 := by
  refine (recoveryAddresses W).pallas_built (p := Profile.recovery [2, 3, 4, 5, 3] slackBits)
    words packingLog coord basis dual rho g fq2Quadratic 44 data C 20 13 slots limbs gate
    circuit gateWeight bindWeight D rfl hpk hpacking hend Ft
    (le_of_eq (recovery_padTotal slackBits)) modulus_le rfl ?_ rfl hlimb
    (fun ctx k => recovery_key_colBound (limbs ctx) (hwidth ctx) (hlen ctx) k) ?_ ?_ ?_ ?_ ?_
    ?_ hshape
  · exact (by norm_num : 44 ≤ 2 ^ 6)
  · exact (by norm_num : 25 * 58 + 143 * 256 + 24 < 2 ^ 24)
  · exact (by norm_num : 64 + 16 ≤ 80)
  · exact (by norm_num : 88 * 80 + 256 * 22 + 25 * 58 < 2 ^ 24)
  · exact (by norm_num : 80 ≤ 2 ^ 16)
  · exact (by norm_num : 1 + (25 * 58 + 143 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  · exact (by norm_num : 1 + (88 * 80 + 256 * 22 + 25 * 58) + 24 ≤ 2 * 2 ^ 16)

end Defs

end PQZcash.Hinoki.ZK.Recovery

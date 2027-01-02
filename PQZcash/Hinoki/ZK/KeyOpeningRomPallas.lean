module

public import PQZcash.Hinoki.ZK.KeyOpeningRomComplete

@[expose] public section

/-!
# The statements at a key opening, from facts on the compiled circuit

The theorems of `KeyOpeningRomPlain.lean` and `KeyOpeningRomComplete.lean` take
`TF : TableFacts …`, the facts on the steps of the clear prover with tables, as a hypothesis.
The headline of `2 ^ 15` words (`recovery_final_rom_successOnly_finite_security`) does not: its
hypotheses are numbers of the key and facts on the compiled circuit, and `TableFacts` is
proved from them. This file does the same at every opening and for every profile. Every
statement here holds for every head `head`, so in both orders of the transcript ("Both orders of
the transcript", `KeyOpeningRom.lean`).

## The derivation does not depend on the opening

`TableFacts` is a statement about the compiled relation, the source of the tables and the
prover model. The geometry of the opening enters only as the types of the header and of the
binding points. So one theorem serves every opening:

* `Pallas.Built.tableFacts`: `TableFacts` for a bridge of the model with `Pallas.Built`. It is
  the step that the endpoints with the Pallas side modelled make inside their proofs.
* `pallas_gateRel_of_data`, `pallas_relation_iff_data`: the two relations of the model, as
  statements on the bits of the witness, for every profile.
* `pallas_tableFacts_of_data`: `TableFacts` for the prover built at pad addresses
  (`PadAddresses.pallas`), from integers of the key (`KeyNumbers` and four more), facts on
  the limbs, and four facts on the compiled circuit: `hshape`, `hread`, `hcirc`, `hrel`.
* `recovery_keyNumbers`, `recovery_key_tableFacts_of_data`: at the profile and the addresses
  of the Recovery key of `2 ^ 15` words the hypotheses are, word for word, those of the
  headline on the key and on the circuit.

In the derivation of the headline, what is tied to the key of `2 ^ 15` words is numerals of the
profile `Profile.recovery [2, 3, 4, 5, 3]` only (44 data columns, 25 column sums of 58
bits, 143 pad words, 13 digits of 20 bits, and the counts of `recovery_key_pallas_built`).
Here they are the fields of `KeyNumbers` for a profile `p`. No lemma of the derivation
mentions the geometry of `2 ^ 15` words or the placement `recoveryS`.

## The statements

Three kinds of statement are kept apart; this file has kinds 3 and 2.

* Statement 3, zero knowledge in the random-oracle model.
  `key_pallas_rom_successOnly_finite_security` for every geometry, placement and data layout.
  At each Recovery key of `KeyOpening.lean`, with the fixed placement and committed words that fill
  the blocks of its opening (`hblocks`): the closed form
  `joinSplit2_pallas_rom_successOnly_finite_security`, the number for a step list with at most
  the searches of the key `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le`
  (`1 / 2 ^ 149`), and the number at the sizes of the key (`KeySizes`, `9e958c4c`)
  `joinSplit2_pallas_rom_numeric_successOnly_finite_security`; the same with
  `orchardRecovery_`, `saplingRecovery_` and `joinSplit5_`. At the key switch:
  `keySwitch_pallas_rom_successOnly_finite_security`,
  `keySwitch_pallas_rom_numeric_successOnly_finite_security` (`1 / 2 ^ 152`) and, at the sizes
  of the key, `keySwitchKey_pallas_rom_numeric_successOnly_finite_security`.
* Statement 2, completeness of the retry policy, at the four Recovery keys:
  `joinSplit2_pallas_rom_exhaustion_tier2_prob_le` (`(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`), and
  `115`, `160`, `30` over `10 ^ 6` with `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_`,
  with no hypothesis on the positions; and the forms `_indep_prob_le` (`73`, `81`, `102`, `11`
  over `10 ^ 12`), **conditional** on `Prune.CoinFreeIndepPruned` at that key, which is not
  proved. None at the key switch in this file: they are in `KeyProfilesSwitchDegree.lean`.

Each is the theorem of the same name without `pallas_`, applied to
`pallas_tableFacts_of_data`. The games `joinSplit2PallasRealGame`, `joinSplit2PallasSimGame`
and the others are the games of `KeyOpeningRomPlain.lean` for the prover built at pad addresses.
The sections of the openings are written out in full, one per opening.

## What is hypothesis

* **The profile `p` is a parameter.** `N : KeyNumbers Ad p active limbBits digits` is a list of
  equations and inequalities between natural numbers. It is proved for the profile of the key of `2
  ^ 15` words (`recovery_keyNumbers`) and, in `KeyProfiles.lean`, for the measured profiles of the
  five production keys at `9e958c4c`. `KeyProfilesRom.lean` has the statements of this file at
  those profiles.
* The facts on the compiled circuit, `hshape`, `hread`, `hcirc`, `hrel`, and on its limbs.
  They are assumed of the arguments `circuit`, `gate`, `limbs` and `data`, and proved for no
  circuit of Hinoki. `hrel` is reduced no further than at the headline.
* `hT : T.Sized …`, the sizes of the sites of the step list, and the counts of the searches. The
  sites are not a site-by-site reading of the Rust at these sizes. `KeyProfilesRom.lean` proves `hT`
  for the sites `StepSites.ofProfile` of each production profile, whose counts are those of one
  measured proof. Review 9 (`notes/review9.md`) compared their order with one measured honest
  proof of the Rust at `8fd5d966` for each key. They agree after two listed differences, by a
  script outside the Lean and not by a theorem (`KeyProfilesRom.lean`, "What is fixed, and where
  it comes from").
* The header reading, the encodings, the budgets of the observer, and for completeness the
  base field and the bounds `hsp`, `hsf`, `hcbits`. The 9 bits of `hcbits` are a property of the
  five measured production keys, not of the key validation of the Rust, which admits 11
  (`KeyOpeningRomComplete.lean`, "The 9 bits of a search").

## What is not shown

* That a production relation has the profile that `KeyProfiles.lean` gives for its key: the numbers
  there are literals measured on one build, and `KeyNumbers` is proved for them.
* That the model of the Pallas side at pad addresses (`PadAddresses.pallas`, read at
  `aebabca8`) is the Pallas side of the Rust at `8fd5d966`.
* Everything that the theorems without `pallas_` do not show.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune
open scoped ENNReal

/-! ## The integers of a key -/

/-- **The integers that the model of the Pallas side asks of a key**: of the profile `p`, of
the pad addresses `Ad`, of the number `active` of data columns, and of the width `limbBits`
and the number `digits` of the digits of a weight. Every field is an equation or an
inequality between natural numbers, with no field element, no circuit and no witness. For the
profile and the addresses of the Recovery key they are `recovery_keyNumbers`. -/
structure KeyNumbers (Ad : PadAddresses) (p : Profile) (active limbBits digits : ℕ) : Prop where
  /-- Trace packing has 128 lanes. -/
  lanes : p.lanes = 128
  /-- The regions of the pads fit the table of the profile. -/
  fits : Ad.Fits p active
  /-- The pad words of the Pallas reduction have their slots. -/
  pad : padTotal p ≤ Ad.pallasWords
  /-- Two column folds for each data column. -/
  folds : p.folds = 2 * active
  /-- The data columns are columns of the bit matrix. -/
  active_le : active ≤ 2 ^ p.columnsLog
  /-- The bit matrix has `2 ^ rowsLog` rows and `2 ^ columnsLog` columns. -/
  log : p.logBits = p.rowsLog + p.columnsLog
  /-- The bits of the fingerprint fit a quotient. -/
  pallas_count : p.columns * p.columnBits + Ad.pallasWords * 256 + p.quotientBits <
    2 ^ p.quotientBits
  /-- A column fold has room for a word of 64 bits over the rows. -/
  fold : 64 + p.rowsLog ≤ p.foldBits
  /-- The bits of the coordinate fit a quotient. -/
  count : p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits <
    2 ^ p.quotientBits
  /-- The bits of a column fold are rows. -/
  fold_le : p.foldBits ≤ 2 ^ p.rowsLog
  /-- The leaves of the fingerprint tree. -/
  fingerprint : 1 + (p.columns * p.columnBits + Ad.pallasWords * 256 + p.quotientBits) +
    p.quotientBits ≤ 2 * 2 ^ p.rowsLog
  /-- The leaves of the coordinate tree. -/
  coordinate : 1 + (p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits) +
    p.quotientBits ≤ 2 * 2 ^ p.rowsLog
  /-- Every group has a factor, and with four products or more the products fit the cube of
  the product sumcheck (`Profile.Shaped`). Below four products each has its own sacrifice, and
  nothing more is asked. -/
  shaped : p.Shaped
  /-- A round of row 3 has a message. -/
  degree_pos : 0 < p.degree
  /-- No group has more factors than a round has messages. -/
  group_le : ∀ k ∈ p.groups, k ≤ p.degree
  /-- A representative of 256 bits has `digits` digits of `limbBits` bits. -/
  digits : 256 ≤ limbBits * digits

/-- **The integers of the Recovery key of `2 ^ 15` words**: the profile with the groups
`[2, 3, 4, 5, 3]` at `recoveryAddresses W`, with 44 data columns and 13 digits of 20 bits.
Conditional on `Ft`, the regions of the pads fit; every other number is checked. -/
theorem recovery_keyNumbers (W slackBits : ℕ)
    (Ft : (recoveryAddresses W).Fits (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44) :
    KeyNumbers (recoveryAddresses W) (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44 20 13 where
  lanes := rfl
  fits := Ft
  pad := le_of_eq (recovery_padTotal slackBits)
  folds := rfl
  active_le := (by norm_num : 44 ≤ 2 ^ 6)
  log := rfl
  pallas_count := (by norm_num : 25 * 58 + 143 * 256 + 24 < 2 ^ 24)
  fold := (by norm_num : 64 + 16 ≤ 80)
  count := (by norm_num : 88 * 80 + 256 * 22 + 25 * 58 < 2 ^ 24)
  fold_le := (by norm_num : 80 ≤ 2 ^ 16)
  fingerprint := (by norm_num : 1 + (25 * 58 + 143 * 256 + 24) + 24 ≤ 2 * 2 ^ 16)
  coordinate := (by norm_num : 1 + (88 * 80 + 256 * 22 + 25 * 58) + 24 ≤ 2 * 2 ^ 16)
  shaped := (recovery_batched slackBits).shaped
  degree_pos := show 0 < 5 from by decide
  group_le := show ∀ k ∈ [2, 3, 4, 5, 3], k ≤ 5 from by decide
  digits := (by decide : 256 ≤ 20 * 13)

/-! ## The facts on the tables, from facts on the circuit -/

section Built

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins : Type} {p : Profile} {q m : ℕ}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {Src : Source p Fp Fq2 Stmt Hd Pins}
  {A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins} {F : Forest p}
  {header : Stmt → HC → Hd} {Why : Type} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop}

/-- **`TableFacts` for a bridge of the model with `Pallas.Built`.** The step that the
endpoints with the Pallas side modelled make inside their proofs
(`recovery_pallas_rom_full_work_run_successOnly_finite_security`), as a theorem: for every
header and every laws of the challenges, the committed rows and the prover model of the
bridge `A.bridge P` have `TableFacts`, in either branch of the products. Conditional on
`T : Pallas.Built`, on `hS`, `hpad` and `KA`, numbers of the profile and of the field, on
`hgates`, every satisfying pair has `Source.GateRel`, and on `hrel : Pallas.Relation`. -/
theorem Pallas.Built.tableFacts (T : Pallas.Built P Src A F) (hS : p.Shaped)
    (hpad : padTotal p ≤ A.padWords) (KA : A.Public)
    (hgates : ∀ x w, Satisfies x w → Src.GateRel P ((A.bridge P).rows P).base x w)
    (hrel : A.Relation P Satisfies) :
    TableFacts P ((A.bridge P).rows P).committed Src (((A.bridge P).rows P).model P)
      (replay (Why := Why) P header) ν Satisfies :=
  F.tableFacts T.facts T.leaves T.root T.shape T.sized T.forest hgates
    ((A.bridge P).incoming T.bridge_public T.shape T.bridge T.quotient
      (A.incoming_shaped hS hpad KA T.bridge_public hrel T.bridge T.pallas))

end Built

section Facts

variable {Fp : Type} [Field Fp] [DecidableEq Fp] {Stmt Wit Hd Pins : Type} {p : Profile}
  {m : ℕ}

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt Hd Pins → List Limb)
  (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate : Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit Hd Pins)

local notation "𝔉" => (PadAddresses.forest Ad p active g : Forest p)

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt Hd Pins)

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt Hd Pins)

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 : Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit Hd Pins)

/-- **`Source.GateRel` for the prover built at pad addresses, from the circuit on the bits of
the witness**, for every profile. When the circuit of every context reads no bit from the
first pad on (`hread`) and holds on the bits `data x w` of a satisfying pair (`hcirc`), every
satisfying pair has `Source.GateRel`. It is `recovery_key_gateRel_of_data` without the
numerals of the Recovery key. -/
theorem pallas_gateRel_of_data {Satisfies : Stmt → Wit → Prop}
    (D : DualBasis 128 coord basis dual rho) (hl : p.lanes = 128)
    (hpk : 2 ^ packingLog ≤ p.lanes) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w → ∀ cx : Ctx Stmt Hd Pins, cx.stmt = x →
      (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (x : Stmt) (w : Wit) (hw : Satisfies x w) :
    (𝒮).GateRel 𝒫 (Bridge.rows 𝒫 𝔅).base x w :=
  (Bridge.Packed.gateRel_iff (P := 𝒫) (B := 𝔅)
    (Ad.pallas_packed 𝒫 D hl hpk hend fq2Quadratic active data C limbBits digits slots limbs
      gate) D 𝒮 fun cx _ => hread cx).mpr (hcirc x w hw)

/-- **`Pallas.Relation` for the prover built at pad addresses is a statement about the bits of
the witness**, for every profile. For limbs in the data columns (`hlimb`) before the first
pad (`N.fits`), the slot values of the model are those read from the bits `data x w`. So the
relation says: for a satisfying pair and every equation point `e`, the gate at `e`, summed
over the cube of its rounds on these slot values, is minus its constant minus its linear
part. The right side mentions no committed word, no pad and no draw. It is
`recovery_key_relation_iff_data` without the numerals of the Recovery key. -/
theorem pallas_relation_iff_data {Satisfies : Stmt → Wit → Prop}
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog) :
    Pallas.Relation 𝒫 𝔄 Satisfies ↔
      ∀ (cx : Ctx Stmt Hd Pins) (w : Wit), Satisfies cx.stmt w →
        ∀ e : Fin p.eqLog → Fp,
          gateSum p.groups p.gateRounds
              ((gate cx e).table slots fun s =>
                (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
            -(gate cx e).constant -
              (gate cx e).linear slots fun s =>
                (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp) := by
  have hv : ∀ cx w, (𝔄).values 𝒫 cx w =
      fun s => (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp) := fun cx w =>
    funext fun s => Pallas.values_of_packed (P := 𝒫) (A := 𝔄) (Ad := Ad) (data := data)
      (Ad.pallas_packed 𝒫 D N.lanes hpk hend fq2Quadratic active data C limbBits digits slots
        limbs gate) (fun cx l hl => (hlimb cx l hl).trans N.fits.data_le) cx w s
  refine forall_congr' fun cx => forall_congr' fun w => imp_congr_right fun _ =>
    forall_congr' fun e => ?_
  rw [hv cx w]
  rfl

variable [Fintype Fp] {HC : Type} {header : Stmt → HC → Hd} (Why : Type)

/-- **The facts on the steps of the clear prover with tables, from facts on the circuit, for
every profile.** For the prover built at the pad addresses `Ad` (`PadAddresses.pallas`,
`pallasSource`, `pallasCompiled`), the committed rows and the prover model of its bridge have
`TableFacts`, for every header and every laws `ν` of the challenges. So the hypothesis `TF` of
the theorems of `KeyOpeningRomPlain.lean` and `KeyOpeningRomComplete.lean` holds for this prover.

The hypotheses are of three kinds.

* Integers of the key: `N : KeyNumbers`; `hpk`, a word packs `2 ^ packingLog` bits, at most
  the lanes; `hpacking`, `packingLog ≤ p.logBits`; `hend`, the pads end inside the committed
  words; `hm`, the modulus of the base field is at most `2 ^ 256`. And the basis of the
  packing is trace-dual (`D`).
* Facts on the limbs of the relation: `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. Every limb
  names a slot, stays inside the column sums with its digits, has at most `limbBits` bits and
  lies in the data columns, and the number of limbs times `(2 ^ limbBits - 1) ^ 2` is below
  `2 ^ p.columnBits`.
* Facts on the compiled circuit, assumed of the arguments `circuit`, `gate` and `data` and
  proved for no circuit of Hinoki: `hshape`, the binary circuit of every context is well
  formed; `hread`, no form of the binary circuit reads a bit from the first pad on; `hcirc`,
  for a satisfying pair the binary circuit of every context of `x` holds on the bits
  `data x w`; `hrel`, for a satisfying pair and every equation point `e`, the gate of the
  Pallas side at `e`, summed over its cube on the slot values of the witness, is minus its
  constant minus its linear part.

No hypothesis mentions a draw, a pad, a committed word or a reachable state of the prover. At the
Recovery key of `2 ^ 15` words these are the hypotheses of
`recovery_final_rom_successOnly_finite_security`, whose numerals are `recovery_keyNumbers`. The
profile is a parameter: `KeyProfiles.lean` proves `N` for the measured profiles of the five
production keys. -/
theorem pallas_tableFacts_of_data {Satisfies : Stmt → Wit → Prop}
    {ν : Laws (sorts Fp Fp64.Fq2) HC}
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w → ∀ cx : Ctx Stmt Hd Pins, cx.stmt = x →
      (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt Hd Pins) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) :
    TableFacts 𝒫 (Bridge.rows 𝒫 𝔅).committed 𝒮 ((Bridge.rows 𝒫 𝔅).model 𝒫)
      (replay (Why := Why) 𝒫 header) ν Satisfies := by
  have B : Pallas.Built 𝒫 𝒮 𝔄 𝔉 :=
    Ad.pallas_built (p := p) words packingLog coord basis dual rho g fq2Quadratic active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight D N.lanes hpk hpacking hend
      N.fits N.pad modulus_le N.folds N.active_le N.log hlimb
      (fun cx k => (colBound_le_length limbBits digits k (limbs cx) (hwidth cx)).trans_lt
        (hlen cx))
      N.pallas_count N.fold N.count N.fold_le N.fingerprint N.coordinate hshape
  have KA : (𝔄).Public :=
    { degree_pos := N.degree_pos
      group_le := N.group_le
      modulus_le := hm
      digits_le := hm.trans (Nat.pow_le_pow_right (by decide) N.digits)
      slot_lt := hslot
      limb_pos := hpos }
  exact Pallas.Built.tableFacts (P := 𝒫) (Src := 𝒮) (A := 𝔄) (F := 𝔉) B N.shaped N.pad KA
    (pallas_gateRel_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight D N.lanes hpk hend hread hcirc)
    ((pallas_relation_iff_data Ad words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight N D hpk hend hlimb).mpr
        hrel)

end Facts

/-! ## The hypotheses of the headline of `2 ^ 15` words are an instance -/

section RecoveryKey

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd Pins : Type}
  {slackBits m : ℕ}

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
  {header : Stmt → HC → Hd} (Why : Type)

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit Hd Pins)

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight : Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd Pins)

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd Pins)

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus Fp Fp64.Fq2 Stmt Wit
      Hd Pins)

/-- **The facts on the tables at the Recovery key of `2 ^ 15` words, from the hypotheses of
the headline.** `pallas_tableFacts_of_data` at the profile with the groups `[2, 3, 4, 5, 3]`,
`recoveryAddresses W`, 44 data columns and 13 digits of 20 bits, where `KeyNumbers` is
`recovery_keyNumbers`. The hypotheses are, word for word, those of
`recovery_final_rom_successOnly_finite_security` on the key and on the circuit; so the
hypotheses of the theorems of this file are of the shape of the headline's, with the numerals
of the Recovery key replaced by those of `p` and the facts that were checked for them replaced
by `N`. The prover is that of the headline, for any types of the header and of the binding
points. -/
theorem recovery_key_tableFacts_of_data {Satisfies : Stmt → Wit → Prop}
    {ν : Laws (sorts Fp Fp64.Fq2) HC}
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ 128)
    (hpacking : packingLog ≤ 22)
    (hend : (recoveryAddresses W).endBit ≤ words * 2 ^ packingLog)
    (Ft : (recoveryAddresses W).Fits (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 44 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 20)
    (hread : ∀ cx, (circuit cx).Below (recoveryAddresses W).firstBit)
    (hcirc : ∀ x w, Satisfies x w → ∀ cx : Ctx Stmt Hd Pins, cx.stmt = x →
      (circuit cx).Holds (2 ^ (Profile.recovery [2, 3, 4, 5, 3] slackBits).logBits)
        (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt Hd Pins) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp)) :
    TableFacts 𝒫 (Bridge.rows 𝒫 𝔅).committed 𝒮 ((Bridge.rows 𝒫 𝔅).model 𝒫)
      (replay (Why := Why) 𝒫 header) ν Satisfies :=
  pallas_tableFacts_of_data (recoveryAddresses W) words packingLog coord basis dual rho g 44
    data C 20 13 slots limbs gate circuit gateWeight bindWeight Why
    (recovery_keyNumbers W slackBits Ft) D hpk hpacking hend hm hslot hpos hwidth hlen hlimb
    hshape hread hcirc hrel

end RecoveryKey

/-! ## The statement for every geometry, from facts on the compiled circuit -/

section Generic

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {G : Geometry} {S : Placement G} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fp64.Fq2) (k : ℕ) [NeZero k]
  (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin G.pins → F128))
        (Fin G.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128))

variable (DL : LayoutS.DataLayout S (DataIdx p words)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **Zero knowledge of the designed prover in the random-oracle model, for every geometry,
placement and data layout, from facts on the compiled circuit.**
`key_rom_successOnly_finite_security` for the prover built at the pad addresses `Ad`, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`). The games are `keyPlainRealGame` and
`keyPlainSimGame`, in which the first tree has no salts, for the compiled relation
`PadAddresses.pallasCompiled`, the source `pallasSource`, and the committed rows and the prover
model of `Pallas.bridge`; the distance is `c * X * (A + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + M)`.

This is statement 3 of three. It is not hiding given the check and not completeness.

The hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers
`N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`,
which are proved for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean`
has the measured profiles of the five production keys and proves `N` for each. `hO` and `hT`, the
sizes of the opening and of the sites of the step list, the conditions `L`, `h128`, `k₀`, `hk₀`,
`hkw`, `hg` of the first tree without salts, and the other hypotheses, the scope and what is not
shown are those of `key_rom_successOnly_finite_security`.
-/
theorem key_pallas_rom_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (L : LeafRank.LeafRoom G S) (h128 : h₁ ≤ 128)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0) (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)) (w : Wit),
      Satisfies cx.stmt w → ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainRealGame (P := 𝒫) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why DL piv paths₁ paths₂ ser serO 𝒮 T
        cap bb stmt head hdr hdrO₁ hdrO₂ frame (Bridge.rows 𝒫 𝔅).committed
        ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post)
      (keyPlainSimGame (P := 𝒫) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why DL piv paths₁ paths₂ ser serO T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  key_rom_successOnly_finite_security (P := 𝒫) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why DL piv paths₁
    paths₂ ser serO 𝒮 T cap bb stmt head hdr hdrO₁ hdrO₂ frame L h128 k₀ hk₀ hkw hg _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hq hser hserO hO hT hbb hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hh₁ hh₂ hM hA hw c
    Q₁ Q₃ hpre hpost hQ₁ hQ₃ hX

end Generic

/-! ## The statements at the sizes, from facts on the compiled circuit -/

section Sizes

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {header : Stmt → HC → Hd}

/-! ## At IronwoodJoinSplit with two inputs -/

section JoinSplit2

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins →
        F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2PallasRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2PallasRealGame` is the case `PublicCheck.pruned`
(`joinSplit2PallasRealGameChk_pruned`). -/
noncomputable def joinSplit2PallasRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2RealGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
      𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The real game at IronwoodJoinSplit with two inputs, for the prover built at pad addresses.**
`joinSplit2RealGame` (`KeyOpeningRomPlain.lean`) for the compiled relation, the source of the
tables, the committed rows and the prover model of the model of the Pallas side at the addresses
`Ad` (`PadAddresses.pallasCompiled`, `pallasSource`, and the rows of `Pallas.bridge`). The profile
`p`, the addresses, the limbs, the gate and the circuit are parameters. -/
noncomputable def joinSplit2PallasRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2RealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO 𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- At the pruned check, `joinSplit2PallasRealGameChk` is `joinSplit2PallasRealGame`. -/
theorem joinSplit2PallasRealGameChk_pruned (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasRealGameChk (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad words
        packingLog coord basis dual rho g active data C limbBits digits slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies
        hblocks x w c pre post =
      joinSplit2PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2PallasSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2PallasSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def joinSplit2PallasSimGameChk (hblocks : (dataWords p words + 127) / 128 = 242) (x :
    Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2SimGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hblocks x
    c pre post

/-- **The simulated game at IronwoodJoinSplit with two inputs, for the prover built at pad
addresses.** `joinSplit2SimGame` for the compiled relation `PadAddresses.pallasCompiled`. Neither a
witness nor the relation `Satisfies` is an argument. -/
noncomputable def joinSplit2PallasSimGame (hblocks : (dataWords p words + 127) / 128 = 242) (x :
    Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2PallasSimGameChk (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad words packingLog
    coord basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at IronwoodJoinSplit with two
inputs, from facts on the compiled circuit.** `joinSplit2_rom_successOnly_finite_security` for the
prover built at pad addresses, with its hypothesis `TF` proved (`pallas_tableFacts_of_data`): the
games `joinSplit2PallasRealGame` and `joinSplit2PallasSimGame` give every event probabilities that
differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with `X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`, for
any bound `Tt` on the blocks of one attempt (`hTt`).

This is statement 3 of three. It is not hiding given the check and not completeness.

The hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers
`N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`,
which are proved for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean`
has the measured profiles of the five production keys and proves `N` for each. `hT`, the sizes of
the sites of the step list, is a hypothesis, and the sites are not a site-by-site reading of the
Rust. The other hypotheses, the scope, the revisions of the numbers and what is not shown are those
of `joinSplit2_rom_successOnly_finite_security`. -/
theorem joinSplit2_pallas_rom_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 242)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 joinSplit2Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (joinSplit2PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit2PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  joinSplit2_rom_successOnly_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁
    hQ₃ hX

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` for the check of a
`PublicCheck`: the same statement with `Decoder.goodChk` in place of `Decoder.good`.
`joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` is the case
`PublicCheck.pruned`. -/
theorem joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le_chk
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 242)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2PallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit2PallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk (P := 𝒫) fq2 Why T stmt head hdr
      hdrO₁
    hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **The number at IronwoodJoinSplit with two inputs, from facts on the compiled circuit: the
distance is at most `1 / 2 ^ 149`** for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle
before and after the proof, at most `357` searches of the compact proof and `40` of the circuit
transcript, and at most `2 ^ 16` samples of the header reading and the step list.
`joinSplit2_rom_numeric_successOnly_finite_security_of_le` for the prover built at pad addresses,
with its hypothesis `TF` proved.

This is statement 3 of three. The hypotheses on the key and on the circuit are those of
`pallas_tableFacts_of_data`: the integers `N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual
basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`; and the facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved for no circuit of Hinoki. **The profile
`p` is a parameter**: `KeyProfiles.lean` has the measured profiles of the five production keys and
proves `N` for each. `hT` is a hypothesis. The scope, the revisions of the numbers and what is not
shown are those of `joinSplit2_rom_numeric_successOnly_finite_security_of_le`. -/
theorem joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 242)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit2PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le_chk
    (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad words packingLog coord basis dual rho g
    active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks N D hpk hpacking hend hm hslot hpos hwidth hlen
    hlimb hshape hread hcirc hrel hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hw hc hpre hpost hQ₁ hQ₃

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_pallas_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`:
the same statement with `Decoder.goodChk` in place of `Decoder.good`.
`joinSplit2_pallas_rom_numeric_successOnly_finite_security` is the case `PublicCheck.pruned`. -/
theorem joinSplit2_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 30916)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 40)
    (hcb : cbits.length = 357)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2PallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (congrArg (fun n => (n + 127) / 128) hdata) x w c pre
          post)
      (joinSplit2PallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le_chk R₀ fq2 Why Ad words packingLog
    coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128)
      hdata) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    hcb.le le_rfl hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost
    hQ₁ hQ₃

/-- **IronwoodJoinSplit with two inputs, from facts on the compiled circuit: at most
`1 / 2 ^ 149`.** `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` for `30916`
committed words, which fill the `242` blocks of the opening, `357` searches of the compact proof and
`40` of the circuit transcript: the sizes of this key at `9e958c4c` (`KeySizes.joinSplit2`). The
statement fixes these sizes and **not a profile or a circuit**: `p`, `N` and the facts `hshape`,
`hread`, `hcirc`, `hrel` on the compiled circuit are parameters and hypotheses, as in
`pallas_tableFacts_of_data`. The measured profile of this key in `KeyProfiles.lean`, at
`9e958c4c`, has these sizes, and `KeyProfilesRom.lean` states this theorem at it. -/
theorem joinSplit2_pallas_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 30916)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 40)
    (hcb : cbits.length = 357)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (congrArg (fun n => (n + 127) / 128) hdata) x w c pre
          post)
      (joinSplit2PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_pallas_rom_numeric_successOnly_chk_finite_security
    (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad words packingLog coord basis dual rho g
    active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO T stmt head hdr hdrO₁ hdrO₂ frame hdata N D hpk hpacking hend hm hslot hpos hwidth hlen
    hlimb hshape hread hcirc hrel hall₀ hser hserO hT hcb hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with two inputs,
from facts on the compiled circuit, with no hypothesis on the positions.**
`joinSplit2_rom_exhaustion_tier2_prob_le` for the prover built at pad addresses, with its hypothesis
`TF` proved (`pallas_tableFacts_of_data`): in the real game `joinSplit2PallasRealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `joinSplit2_rom_exhaustion_tier2_prob_le`. For
the 9 bits of `hcbits` see the module docstring. -/
theorem joinSplit2_pallas_rom_exhaustion_tier2_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 242)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with
two inputs, from facts on the compiled circuit, under `CoinFreeIndepPruned`.**
`joinSplit2_rom_exhaustion_indep_prob_le` for the prover built at pad addresses, with its hypothesis
`TF` proved (`pallas_tableFacts_of_data`): in the real game `joinSplit2PallasRealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(73 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.

`hindep` is a hypothesis. It is not proved at any size, no numerical evidence was collected at this
size, and the count of blocks `5` is taken over from `2 ^ 15` words without a check. If `hindep` is
false this theorem says nothing.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `joinSplit2_rom_exhaustion_indep_prob_le`. For
the 9 bits of `hcbits` see the module docstring. -/
theorem joinSplit2_pallas_rom_exhaustion_indep_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 242)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 joinSplit2S (2 ^ 18) (2 ^ 17) 5)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (73 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_rom_exhaustion_indep_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hindep q
      hK hlo hhi hc hpre hQ₁

end JoinSplit2

/-! ## At OrchardRecovery -/

section OrchardRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.orchardRecovery.pins →
        F128))
        (Fin Geometry.orchardRecovery.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.orchardRecovery.pins →
      F128))
      (Fin Geometry.orchardRecovery.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game at OrchardRecovery, for the prover built at pad addresses.**
`orchardRecoveryRealGame` (`KeyOpeningRomPlain.lean`) for the compiled relation, the source of the
tables, the committed rows and the prover model of the model of the Pallas side at the addresses
`Ad` (`PadAddresses.pallasCompiled`, `pallasSource`, and the rows of `Pallas.bridge`). The profile
`p`, the addresses, the limbs, the gate and the circuit are parameters. -/
noncomputable def orchardRecoveryPallasRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 270) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  orchardRecoveryRealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO 𝒮 hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at OrchardRecovery, for the prover built at pad addresses.**
`orchardRecoverySimGame` for the compiled relation `PadAddresses.pallasCompiled`. Neither a witness
nor the relation `Satisfies` is an argument. -/
noncomputable def orchardRecoveryPallasSimGame (hblocks : (dataWords p words + 127) / 128 = 270) (x
    : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  orchardRecoverySimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO hblocks x
    c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at OrchardRecovery, from
facts on the compiled circuit.** `orchardRecovery_rom_successOnly_finite_security` for the prover
built at pad addresses, with its hypothesis `TF` proved (`pallas_tableFacts_of_data`): the games
`orchardRecoveryPallasRealGame` and `orchardRecoveryPallasSimGame` give every event probabilities
that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`, for any bound `Tt` on the blocks of one attempt (`hTt`).

This is statement 3 of three. It is not hiding given the check and not completeness.

The hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers
`N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`,
which are proved for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean`
has the measured profiles of the five production keys and proves `N` for each. `hT`, the sizes of
the sites of the step list, is a hypothesis, and the sites are not a site-by-site reading of the
Rust. The other hypotheses, the scope, the revisions of the numbers and what is not shown are those
of `orchardRecovery_rom_successOnly_finite_security`. -/
theorem orchardRecovery_pallas_rom_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 270)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (orchardRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (orchardRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  orchardRecovery_rom_successOnly_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁
    hQ₃ hX

/-- **The number at OrchardRecovery, from facts on the compiled circuit: the distance is at most
`1 / 2 ^ 149`** for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle before and after the
proof, at most `369` searches of the compact proof and `41` of the circuit transcript, and at most
`2 ^ 16` samples of the header reading and the step list.
`orchardRecovery_rom_numeric_successOnly_finite_security_of_le` for the prover built at pad
addresses, with its hypothesis `TF` proved.

This is statement 3 of three. The hypotheses on the key and on the circuit are those of
`pallas_tableFacts_of_data`: the integers `N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual
basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`; and the facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved for no circuit of Hinoki. **The profile
`p` is a parameter**: `KeyProfiles.lean` has the measured profiles of the five production keys and
proves `N` for each. `hT` is a hypothesis. The scope, the revisions of the numbers and what is not
shown are those of `orchardRecovery_rom_numeric_successOnly_finite_security_of_le`. -/
theorem orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 270)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (orchardRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (orchardRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  orchardRecovery_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr
    hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **OrchardRecovery, from facts on the compiled circuit: at most `1 / 2 ^ 149`.**
`orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` for `34525` committed words,
which fill the `270` blocks of the opening, `369` searches of the compact proof and `41` of the
circuit transcript: the sizes of this key at `9e958c4c` (`KeySizes.orchardRecovery`). The statement
fixes these sizes and **not a profile or a circuit**: `p`, `N` and the facts `hshape`, `hread`,
`hcirc`, `hrel` on the compiled circuit are parameters and hypotheses, as in
`pallas_tableFacts_of_data`. The measured profile of this key in `KeyProfiles.lean`, at
`9e958c4c`, has these sizes, and `KeyProfilesRom.lean` states this theorem at it. -/
theorem orchardRecovery_pallas_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 34525)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 41)
    (hcb : cbits.length = 369)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (orchardRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (congrArg (fun n => (n + 127) / 128) hdata) x w c pre
          post)
      (orchardRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le R₀ fq2 Why Ad words
    packingLog coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128)
      hdata) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    hcb.le le_rfl hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost
    hQ₁ hQ₃

/-- **Completeness of the retry policy of the hashed prover at OrchardRecovery, from facts on the
compiled circuit, with no hypothesis on the positions.**
`orchardRecovery_rom_exhaustion_tier2_prob_le` for the prover built at pad addresses, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`): in the real game
`orchardRecoveryPallasRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `orchardRecovery_rom_exhaustion_tier2_prob_le`.
For the 9 bits of `hcbits` see the module docstring. -/
theorem orchardRecovery_pallas_rom_exhaustion_tier2_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 270)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
      C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  orchardRecovery_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at OrchardRecovery, from
facts on the compiled circuit, under `CoinFreeIndepPruned`.**
`orchardRecovery_rom_exhaustion_indep_prob_le` for the prover built at pad addresses, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`): in the real game
`orchardRecoveryPallasRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(81 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.

`hindep` is a hypothesis. It is not proved at any size, no numerical evidence was collected at this
size, and the count of blocks `5` is taken over from `2 ^ 15` words without a check. If `hindep` is
false this theorem says nothing.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `orchardRecovery_rom_exhaustion_indep_prob_le`.
For the 9 bits of `hcbits` see the module docstring. -/
theorem orchardRecovery_pallas_rom_exhaustion_indep_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 270)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17) 5)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
      C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (81 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  orchardRecovery_rom_exhaustion_indep_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hindep q
      hK hlo hhi hc hpre hQ₁

end OrchardRecovery

/-! ## At SaplingRecovery -/

section SaplingRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.saplingRecovery.pins →
        F128))
        (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.saplingRecovery.pins →
      F128))
      (Fin Geometry.saplingRecovery.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game at SaplingRecovery, for the prover built at pad addresses.**
`saplingRecoveryRealGame` (`KeyOpeningRomPlain.lean`) for the compiled relation, the source of the
tables, the committed rows and the prover model of the model of the Pallas side at the addresses
`Ad` (`PadAddresses.pallasCompiled`, `pallasSource`, and the rows of `Pallas.bridge`). The profile
`p`, the addresses, the limbs, the gate and the circuit are parameters. -/
noncomputable def saplingRecoveryPallasRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 406) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  saplingRecoveryRealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO 𝒮 hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at SaplingRecovery, for the prover built at pad addresses.**
`saplingRecoverySimGame` for the compiled relation `PadAddresses.pallasCompiled`. Neither a witness
nor the relation `Satisfies` is an argument. -/
noncomputable def saplingRecoveryPallasSimGame (hblocks : (dataWords p words + 127) / 128 = 406) (x
    : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  saplingRecoverySimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO hblocks x
    c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at SaplingRecovery, from
facts on the compiled circuit.** `saplingRecovery_rom_successOnly_finite_security` for the prover
built at pad addresses, with its hypothesis `TF` proved (`pallas_tableFacts_of_data`): the games
`saplingRecoveryPallasRealGame` and `saplingRecoveryPallasSimGame` give every event probabilities
that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`, for any bound `Tt` on the blocks of one attempt (`hTt`).

This is statement 3 of three. It is not hiding given the check and not completeness.

The hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers
`N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`,
which are proved for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean`
has the measured profiles of the five production keys and proves `N` for each. `hT`, the sizes of
the sites of the step list, is a hypothesis, and the sites are not a site-by-site reading of the
Rust. The other hypotheses, the scope, the revisions of the numbers and what is not shown are those
of `saplingRecovery_rom_successOnly_finite_security`. -/
theorem saplingRecovery_pallas_rom_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 406)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 230) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (saplingRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (saplingRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  saplingRecovery_rom_successOnly_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁
    hQ₃ hX

/-- **The number at SaplingRecovery, from facts on the compiled circuit: the distance is at most
`1 / 2 ^ 149`** for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle before and after the
proof, at most `370` searches of the compact proof and `43` of the circuit transcript, and at most
`2 ^ 16` samples of the header reading and the step list.
`saplingRecovery_rom_numeric_successOnly_finite_security_of_le` for the prover built at pad
addresses, with its hypothesis `TF` proved.

This is statement 3 of three. The hypotheses on the key and on the circuit are those of
`pallas_tableFacts_of_data`: the integers `N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual
basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`; and the facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved for no circuit of Hinoki. **The profile
`p` is a parameter**: `KeyProfiles.lean` has the measured profiles of the five production keys and
proves `N` for each. `hT` is a hypothesis. The scope, the revisions of the numbers and what is not
shown are those of `saplingRecovery_rom_numeric_successOnly_finite_security_of_le`. -/
theorem saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 406)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (saplingRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (saplingRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  saplingRecovery_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr
    hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **SaplingRecovery, from facts on the compiled circuit: at most `1 / 2 ^ 149`.**
`saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` for `51932` committed words,
which fill the `406` blocks of the opening, `370` searches of the compact proof and `43` of the
circuit transcript: the sizes of this key (`KeySizes.saplingRecovery`; the searches at
`9e958c4c`, the data words at upstream `18b3a519`). The statement fixes these sizes and **not a
profile or a circuit**: `p`, `N` and the facts `hshape`, `hread`, `hcirc`, `hrel` on the compiled
circuit are parameters and hypotheses, as in `pallas_tableFacts_of_data`. The measured profile of
this key in `KeyProfiles.lean`, with its witness bits at upstream `18b3a519`, has these sizes,
and `KeyProfilesRom.lean` states this theorem at it. -/
theorem saplingRecovery_pallas_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 51932)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 43)
    (hcb : cbits.length = 370)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (saplingRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (congrArg (fun n => (n + 127) / 128) hdata) x w c pre
          post)
      (saplingRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le R₀ fq2 Why Ad words
    packingLog coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128)
      hdata) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    hcb.le le_rfl hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost
    hQ₁ hQ₃

/-- **Completeness of the retry policy of the hashed prover at SaplingRecovery, from facts on the
compiled circuit, with no hypothesis on the positions.**
`saplingRecovery_rom_exhaustion_tier2_prob_le` for the prover built at pad addresses, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`): in the real game
`saplingRecoveryPallasRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `saplingRecovery_rom_exhaustion_tier2_prob_le`.
For the 9 bits of `hcbits` see the module docstring. -/
theorem saplingRecovery_pallas_rom_exhaustion_tier2_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 406)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
      C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  saplingRecovery_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at SaplingRecovery, from
facts on the compiled circuit, under `CoinFreeIndepPruned`.**
`saplingRecovery_rom_exhaustion_indep_prob_le` for the prover built at pad addresses, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`): in the real game
`saplingRecoveryPallasRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(102 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.

`hindep` is a hypothesis. It is not proved at any size, no numerical evidence was collected at this
size, and the count of blocks `5` is taken over from `2 ^ 15` words without a check. If `hindep` is
false this theorem says nothing.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `saplingRecovery_rom_exhaustion_indep_prob_le`.
For the 9 bits of `hcbits` see the module docstring. -/
theorem saplingRecovery_pallas_rom_exhaustion_indep_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 406)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17) 5)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
      C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (102 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  saplingRecovery_rom_exhaustion_indep_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hindep q
      hK hlo hhi hc hpre hQ₁

end SaplingRecovery

/-! ## At IronwoodJoinSplit with five inputs -/

section JoinSplit5

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit5.pins →
        F128))
        (Fin Geometry.joinSplit5.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit5.pins → F128))
      (Fin Geometry.joinSplit5.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game at IronwoodJoinSplit with five inputs, for the prover built at pad addresses.**
`joinSplit5RealGame` (`KeyOpeningRomPlain.lean`) for the compiled relation, the source of the
tables, the committed rows and the prover model of the model of the Pallas side at the addresses
`Ad` (`PadAddresses.pallasCompiled`, `pallasSource`, and the rows of `Pallas.bridge`). The profile
`p`, the addresses, the limbs, the gate and the circuit are parameters. -/
noncomputable def joinSplit5PallasRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 542) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit5RealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO 𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at IronwoodJoinSplit with five inputs, for the prover built at pad
addresses.** `joinSplit5SimGame` for the compiled relation `PadAddresses.pallasCompiled`. Neither a
witness nor the relation `Satisfies` is an argument. -/
noncomputable def joinSplit5PallasSimGame (hblocks : (dataWords p words + 127) / 128 = 542) (x :
    Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit5SimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hblocks x
    c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at IronwoodJoinSplit with
five inputs, from facts on the compiled circuit.** `joinSplit5_rom_successOnly_finite_security` for
the prover built at pad addresses, with its hypothesis `TF` proved (`pallas_tableFacts_of_data`):
the games `joinSplit5PallasRealGame` and `joinSplit5PallasSimGame` give every event probabilities
that differ by at most `c * X * (2 ^ 23 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 21)`, for any bound `Tt` on the blocks of one attempt (`hTt`).

This is statement 3 of three. It is not hiding given the check and not completeness.

The hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers
`N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`,
which are proved for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean`
has the measured profiles of the five production keys and proves `N` for each. `hT`, the sizes of
the sites of the step list, is a hypothesis, and the sites are not a site-by-site reading of the
Rust. The other hypotheses, the scope, the revisions of the numbers and what is not shown are those
of `joinSplit5_rom_successOnly_finite_security`. -/
theorem joinSplit5_pallas_rom_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 542)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery17Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 21) ≤ 2 ^ 236) :
    EventClose
      (joinSplit5PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit5PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 21)) * (2 ^ 23 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  joinSplit5_rom_successOnly_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁
    hQ₃ hX

/-- **The number at IronwoodJoinSplit with five inputs, from facts on the compiled circuit: the
distance is at most `1 / 2 ^ 149`** for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle
before and after the proof, at most `394` searches of the compact proof and `44` of the circuit
transcript, and at most `2 ^ 16` samples of the header reading and the step list.
`joinSplit5_rom_numeric_successOnly_finite_security_of_le` for the prover built at pad addresses,
with its hypothesis `TF` proved.

This is statement 3 of three. The hypotheses on the key and on the circuit are those of
`pallas_tableFacts_of_data`: the integers `N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual
basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`; and the facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved for no circuit of Hinoki. **The profile
`p` is a parameter**: `KeyProfiles.lean` has the measured profiles of the five production keys and
proves `N` for each. `hT` is a hypothesis. The scope, the revisions of the numbers and what is not
shown are those of `joinSplit5_rom_numeric_successOnly_finite_security_of_le`. -/
theorem joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 542)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit5PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit5PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit5_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁
    hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **IronwoodJoinSplit with five inputs, from facts on the compiled circuit: at most
`1 / 2 ^ 149`.** `joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le` for `69332`
committed words, which fill the `542` blocks of the opening, `394` searches of the compact proof and
`44` of the circuit transcript: the sizes of this key at `9e958c4c` (`KeySizes.joinSplit5`). The
statement fixes these sizes and **not a profile or a circuit**: `p`, `N` and the facts `hshape`,
`hread`, `hcirc`, `hrel` on the compiled circuit are parameters and hypotheses, as in
`pallas_tableFacts_of_data`. The measured profile of this key in `KeyProfiles.lean`, at
`9e958c4c`, has these sizes, and `KeyProfilesRom.lean` states this theorem at it. -/
theorem joinSplit5_pallas_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 69332)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 44)
    (hcb : cbits.length = 394)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit5PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (congrArg (fun n => (n + 127) / 128) hdata) x w c pre
          post)
      (joinSplit5PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le R₀ fq2 Why Ad words packingLog
    coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128)
      hdata) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    hcb.le le_rfl hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost
    hQ₁ hQ₃

/-- **Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with five inputs,
from facts on the compiled circuit, with no hypothesis on the positions.**
`joinSplit5_rom_exhaustion_tier2_prob_le` for the prover built at pad addresses, with its hypothesis
`TF` proved (`pallas_tableFacts_of_data`): in the real game `joinSplit5PallasRealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `joinSplit5_rom_exhaustion_tier2_prob_le`. For
the 9 bits of `hcbits` see the module docstring. -/
theorem joinSplit5_pallas_rom_exhaustion_tier2_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 542)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit5_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with
five inputs, from facts on the compiled circuit, under `CoinFreeIndepPruned`.**
`joinSplit5_rom_exhaustion_indep_prob_le` for the prover built at pad addresses, with its hypothesis
`TF` proved (`pallas_tableFacts_of_data`): in the real game `joinSplit5PallasRealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(11 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.

`hindep` is a hypothesis. It is not proved at any size, no numerical evidence was collected at this
size, and the count of blocks `5` is taken over from `2 ^ 15` words without a check. If `hindep` is
false this theorem says nothing.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean` has the measured
profiles of the five production keys and proves `N` for each. `hT`, `hsp`, `hsf`, `hcbits` and the
base field (`hK`, `hlo`, `hhi`) are hypotheses as in `joinSplit5_rom_exhaustion_indep_prob_le`. For
the 9 bits of `hcbits` see the module docstring. -/
theorem joinSplit5_pallas_rom_exhaustion_indep_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 542)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 joinSplit5S (2 ^ 19) (2 ^ 18) 5)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (11 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  joinSplit5_rom_exhaustion_indep_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hindep q
      hK hlo hhi hc hpre hQ₁

end JoinSplit5

/-! ## At the key switch (`2 ^ 13` words) -/

section KeySwitch

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchPallasRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keySwitchPallasRealGame` is the case `PublicCheck.pruned`
(`keySwitchPallasRealGameChk_pruned`). -/
noncomputable def keySwitchPallasRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hwords : dataWords p words ≤ 3712) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchRealGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
      𝒮
    hwords (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The real game at the key switch (`2 ^ 13` words), for the prover built at pad addresses.**
`keySwitchRealGame` (`KeyOpeningRomPlain.lean`) for the compiled relation, the source of the tables,
the committed rows and the prover model of the model of the Pallas side at the addresses `Ad`
(`PadAddresses.pallasCompiled`, `pallasSource`, and the rows of `Pallas.bridge`). The profile
`p`, the addresses, the limbs, the gate and the circuit are parameters. -/
noncomputable def keySwitchPallasRealGame (Satisfies : Stmt → Wit → Prop)
    (hwords : dataWords p words ≤ 3712) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchRealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO 𝒮
    hwords (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- At the pruned check, `keySwitchPallasRealGameChk` is `keySwitchPallasRealGame`. -/
theorem keySwitchPallasRealGameChk_pruned (Satisfies : Stmt → Wit → Prop)
    (hwords : dataWords p words ≤ 3712) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchPallasRealGameChk (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why Ad words packingLog
        coord basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight
        bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c
        pre post =
      keySwitchPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c pre post :=
  rfl

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchPallasSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keySwitchPallasSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def keySwitchPallasSimGameChk (hwords : dataWords p words ≤ 3712) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchSimGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hwords x c pre post

/-- **The simulated game at the key switch (`2 ^ 13` words), for the prover built at pad
addresses.** `keySwitchSimGame` for the compiled relation `PadAddresses.pallasCompiled`. Neither
a witness nor the relation `Satisfies` is an argument. -/
noncomputable def keySwitchPallasSimGame (hwords : dataWords p words ≤ 3712) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchPallasSimGameChk (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why Ad words packingLog
    coord basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hwords x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at the key switch (`2 ^
13` words), from facts on the compiled circuit.** `keySwitch_rom_successOnly_finite_security`
for the prover built at pad addresses, with its hypothesis `TF` proved
(`pallas_tableFacts_of_data`): the games `keySwitchPallasRealGame` and `keySwitchPallasSimGame`
give every event probabilities that differ by at most `c * X * (2 ^ 18 + 8 * Tt) / 2 ^ 256`,
with `X = Q₁ + Q₃ + c * (Tt + 2 ^ 15)`, for any bound `Tt` on the blocks of one attempt (`hTt`).

This is statement 3 of three. It is not hiding given the check and not completeness.

The hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers
`N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`,
which are proved for no circuit of Hinoki. **The profile `p` is a parameter**: `KeyProfiles.lean`
has the measured profiles of the five production keys and proves `N` for each. `hT`, the sizes of
the sites of the step list, is a hypothesis, and the sites are not a site-by-site reading of the
Rust. The other hypotheses, the scope, the revisions of the numbers and what is not shown are those
of `keySwitch_rom_successOnly_finite_security`.

This theorem says nothing on completeness. Completeness of the retry policy at this opening is
`keySwitch_pallas_rom_exhaustion_degree_prob_le` (`KeyProfilesSwitchDegree.lean`): no hypothesis
on the positions, and a weak constant. -/
theorem keySwitch_pallas_rom_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hwords : dataWords p words ≤ 3712)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 15) ≤ 2 ^ 242) :
    EventClose
      (keySwitchPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c pre post)
      (keySwitchPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hwords x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 15)) * (2 ^ 18 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  keySwitch_rom_successOnly_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁
    hQ₃ hX

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitch_pallas_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`: the
same statement with `Decoder.goodChk` in place of `Decoder.good`.
`keySwitch_pallas_rom_numeric_successOnly_finite_security` is the case `PublicCheck.pruned`. -/
theorem keySwitch_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hwords : dataWords p words ≤ 3712)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchPallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c pre post)
      (keySwitchPallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hwords x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_rom_numeric_successOnly_chk_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO 𝒮 hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **The number at the key switch (`2 ^ 13` words), from facts on the compiled circuit: the
distance is at most `1 / 2 ^ 152`** for at most `2 ^ 10` attempts, `2 ^ 64` queries to each
oracle before and after the proof, at most `300` searches of the compact proof and `34` of the
circuit transcript, and at most `2 ^ 16` samples of the header reading and the step list.
`keySwitch_rom_numeric_successOnly_finite_security` for the prover built at pad addresses, with
its hypothesis `TF` proved.

This is statement 3 of three. The hypotheses on the key and on the circuit are those of
`pallas_tableFacts_of_data`: the integers `N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual
basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`; and the facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved for no circuit of Hinoki. **The profile
`p` is a parameter**: `KeyProfiles.lean` has the measured profiles of the five production keys and
proves `N` for each. `hT` is a hypothesis. The scope, the revisions of the numbers and what is not
shown are those of `keySwitch_rom_numeric_successOnly_finite_security`.

This theorem says nothing on completeness. Completeness of the retry policy at this opening is
`keySwitch_pallas_rom_exhaustion_degree_prob_le` (`KeyProfilesSwitchDegree.lean`): no hypothesis
on the positions, and a weak constant. -/
theorem keySwitch_pallas_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hwords : dataWords p words ≤ 3712)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c pre post)
      (keySwitchPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hwords x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_pallas_rom_numeric_successOnly_chk_finite_security
    (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why Ad words packingLog coord basis dual rho g
    active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO T stmt head hdr hdrO₁ hdrO₂ frame hwords N D hpk hpacking hend hm hslot hpos hwidth hlen
    hlimb hshape hread hcirc hrel hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hw hc hpre hpost hQ₁ hQ₃

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchKey_pallas_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`:
the same statement with `Decoder.goodChk` in place of `Decoder.good`.
`keySwitchKey_pallas_rom_numeric_successOnly_finite_security` is the case `PublicCheck.pruned`. -/
theorem keySwitchKey_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 3692)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 34)
    (hcb : cbits.length = 300)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchPallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (hdata.trans_le (by norm_num)) x w c pre post)
      (keySwitchPallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (hdata.trans_le (by norm_num)) x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_pallas_rom_numeric_successOnly_chk_finite_security R₀ fq2 Why Ad words packingLog coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (hdata.trans_le (by norm_num)) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    (hcb.trans_le (by norm_num)) (by norm_num) hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre
    hpost hQ₁ hQ₃

/-- **The number at the sizes of the key-switch key, from facts on the compiled circuit: at most `1
/ 2 ^ 152`.** `keySwitch_pallas_rom_numeric_successOnly_finite_security` for `3692` committed words,
`300` searches of the compact proof and `34` of the circuit transcript, the sizes of this key at
`8fd5d966`. The statement fixes these sizes and **not a profile or a circuit**: `p`, `N` and the
facts `hshape`, `hread`, `hcirc`, `hrel` on the compiled circuit are parameters and hypotheses, as
in `pallas_tableFacts_of_data`. `keySwitchKey_profile_rom_finite_security` (`KeyProfilesRom.lean`)
is this statement at the measured profile of the key.

This theorem says nothing on completeness. Completeness of the retry policy at this opening is
`keySwitch_pallas_rom_exhaustion_degree_prob_le` (`KeyProfilesSwitchDegree.lean`): no hypothesis
on the positions, and a weak constant. -/
theorem keySwitchKey_pallas_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 3692)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 34)
    (hcb : cbits.length = 300)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (hdata.trans_le (by norm_num)) x w c pre post)
      (keySwitchPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (hdata.trans_le (by norm_num)) x c pre post)
      (1 / 2 ^ 152) :=
  keySwitchKey_pallas_rom_numeric_successOnly_chk_finite_security
    (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why Ad words packingLog coord basis dual rho g
    active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO T stmt head hdr hdrO₁ hdrO₂ frame hdata N D hpk hpacking hend hm hslot hpos hwidth hlen
    hlimb hshape hread hcirc hrel hall₀ hser hserO hT hcb hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    hw hc hpre hpost hQ₁ hQ₃

end KeySwitch

end Sizes

end Recovery

end PQZcash.Hinoki.ZK

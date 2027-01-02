module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPallas
public import PQZcash.Hinoki.ZK.PallasOrder

@[expose] public section

/-!
# The statements at a key opening for any order of the Pallas pad words

`KeyOpeningRomPallas.lean` proves `TableFacts` and the statements at the sizes for the prover
built at pad addresses with the pad words of the Pallas reduction in the order of the draws
(`PadAddresses.pallas`). This file proves them for every order `O : PadOrder Ad.pallasWords`
(`PadAddresses.pallasAt`, `PallasOrder.lean`), with the same hypotheses and the same numbers.
Every statement here holds for every head `head`, so in both orders of the transcript ("Both
orders of the transcript", `KeyOpeningRom.lean`).

## Results

* `pallasAt_gateRel_of_data`, `pallasAt_relation_iff_data`, `pallasAt_tableFacts_of_data`:
  the two relations of the model and `TableFacts`, for every order. The hypotheses are those
  of `pallas_tableFacts_of_data`, word for word.
* `joinSplit2PallasOrderRealGame`, `joinSplit2PallasOrderSimGame` and the same with
  `orchardRecovery`, `saplingRecovery` and `joinSplit5`: the games of `KeyOpeningRomPlain.lean` at
  the opening of the key, for the prover built at pad addresses with the order `O`. At
  `PadOrder.draws` they are the games of `KeyOpeningRomPallas.lean`
  (`joinSplit2PallasOrderRealGame_draws` and the seven others).
* Statement 3, zero knowledge in the random-oracle model:
  `joinSplit2_order_rom_numeric_successOnly_finite_security` and the same at the three other
  keys, all `1 / 2 ^ 149`.
* Statement 2, completeness of the retry policy:
  `joinSplit2_order_rom_exhaustion_tier2_prob_le` (`(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`), and
  `115`, `160`, `30` over `10 ^ 6` with `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_`.

The sections of the four keys are written out in full and differ only in the numerals of each
key. `KeyProfilesOrder.lean` states them at the measured profiles of the three keys with batched
products.

## Why the order does not matter

Every statement of `KeyOpeningRomPallas.lean` is a theorem of `KeyOpeningRomPlain.lean` or
`KeyOpeningRomComplete.lean` for any compiled relation with `TableFacts`, applied to
`pallas_tableFacts_of_data`. The order of the pad words enters `TableFacts` through
`Pallas.Built` and through the packing (`PadAddresses.pallasAt_packed`, which the two relations
`pallasAt_gateRel_of_data` and `pallasAt_relation_iff_data` take as well).
`PadAddresses.pallasAt_built` proves `Pallas.Built` for every order from the hypotheses of
`PadAddresses.pallas_built`. No hypothesis is added, none mentions the order, and no number
changes: the pads are drawn by the steps, each step hides by its own draw, and an order says
at which of the `Ad.pallasWords` slots of the pad region a drawn word is written and at which
place of the Pallas congruence its terms are listed. The data layout of the opening (`hblocks`)
and the end of the pads (`hend`) are about the region and not about a slot.

## What sees the order of the terms

The terms of the Pallas congruence are leaves of the trees of its three fingerprints, in the
order of the terms (`Cong.fingerprint`, `Cong.leaves`); the congruence has no tree of its own.
So the order `O` is in the public leaves (`Source.leaves`), in the public root, and in the rows
of the prover.
At an order, the three are built from one list, by definition:

* the real game takes the compiled relation `pallasCompiledAt O`, the source `pallasSourceAt O`
  and the rows of `Pallas.bridge` of `pallasAt O`;
* the simulated game takes the compiled relation `pallasCompiledAt O` and nothing else of the
  model;
* `pallasSourceAt O` is `Forest.source` and `pallasCompiledAt O` is `Forest.compiled` of the
  one bridge `pallasBridge₀At O`, whose congruence is `(pallasAt O).pallasCong`; the leaves
  and the root of the prover's rows are these by `rfl` (`Pallas.Built.leaves`, `.root`, in
  `pallasAt_built`).

So the simulator's leaves are in the order of the real game's, for every order. The numbers of
the statements read the count of the terms and a bound on their addresses
(`Pallas.pallas_length`, `Pallas.pallas_address`) and the sizes `KeyNumbers` and `T.Sized`,
none of which reads the order: the statements below are those of `KeyOpeningRomPallas.lean`
with `O` as a parameter and the same numerals.

The other statements of `KeyOpeningRomPallas.lean` (the closed forms, the forms
`_indep_prob_le`, the key switch, and the forms at the sizes of one key) are not repeated
here. Each follows from `pallasAt_tableFacts_of_data` as its form with `pallas_` follows from
`pallas_tableFacts_of_data`.

## What is hypothesis, and what is not shown

As in `KeyOpeningRomPallas.lean`: the profile, `KeyNumbers`, the facts on the compiled circuit
`hshape`, `hread`, `hcirc`, `hrel` (proved for no circuit of Hinoki), the limbs, the sizes of
the step sites `hT`, the header reading, the encodings and the budgets. The statements are for
every order, so they say nothing on which order the Rust has: that is
`rustOrder` in `PallasOrder.lean`, a reading.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder

open scoped ENNReal

/-! ## `TableFacts` for any order -/
section Facts

variable {Fp : Type} [Field Fp] [DecidableEq Fp] {Stmt Wit Hd Pins : Type} {p : Profile}
  {m : ℕ}

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
  (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt Hd Pins → List Limb)
  (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallasAt Ad O p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate : Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit Hd Pins)

local notation "𝔉" => (PadAddresses.forest Ad p active g : Forest p)

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt Hd Pins)

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt Hd Pins)

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 : Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit Hd Pins)

/-- `Source.GateRel` for the prover built at pad addresses with the order `O` of the pad words,
from the circuit on the bits of the witness. `pallas_gateRel_of_data` for any order, with its
hypotheses. -/
theorem pallasAt_gateRel_of_data {Satisfies : Stmt → Wit → Prop}
    (D : DualBasis 128 coord basis dual rho) (hl : p.lanes = 128)
    (hpk : 2 ^ packingLog ≤ p.lanes) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w → ∀ cx : Ctx Stmt Hd Pins, cx.stmt = x →
      (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (x : Stmt) (w : Wit) (hw : Satisfies x w) :
    (𝒮).GateRel 𝒫 (Bridge.rows 𝒫 𝔅).base x w :=
  (Bridge.Packed.gateRel_iff (P := 𝒫) (B := 𝔅)
    (Ad.pallasAt_packed O 𝒫 D hl hpk hend fq2Quadratic active data C limbBits digits slots limbs
      gate) D 𝒮 fun cx _ => hread cx).mpr (hcirc x w hw)

/-- `Pallas.Relation` for the prover built at pad addresses with the order `O` is the statement
of `pallas_relation_iff_data` about the bits of the witness. The right side does not mention
the order. -/
theorem pallasAt_relation_iff_data {Satisfies : Stmt → Wit → Prop}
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
      (Ad.pallasAt_packed O 𝒫 D N.lanes hpk hend fq2Quadratic active data C limbBits digits slots
        limbs gate) (fun cx l hl => (hlimb cx l hl).trans N.fits.data_le) cx w s
  refine forall_congr' fun cx => forall_congr' fun w => imp_congr_right fun _ =>
    forall_congr' fun e => ?_
  rw [hv cx w]
  rfl

variable [Fintype Fp] {HC : Type} {header : Stmt → HC → Hd} (Why : Type)

/-- **The facts on the steps of the clear prover with tables, for every order of the pad
words.** For the prover built at the pad addresses `Ad` with the order `O`
(`PadAddresses.pallasAt`, `pallasSourceAt`, `pallasCompiledAt`), the committed rows and the
prover model of its bridge have `TableFacts`, for every header and every laws `ν` of the
challenges.

The hypotheses are those of `pallas_tableFacts_of_data`, word for word: the integers `N`,
`hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`,
`hrel`, proved for no circuit of Hinoki. None mentions the order. -/
theorem pallasAt_tableFacts_of_data {Satisfies : Stmt → Wit → Prop}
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
    Ad.pallasAt_built (p := p) O words packingLog coord basis dual rho g fq2Quadratic active data C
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
    (pallasAt_gateRel_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight D N.lanes hpk hend hread hcirc)
    ((pallasAt_relation_iff_data Ad O words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight N D hpk hend hlimb).mpr
        hrel)

end Facts

/-! ## The statements at the sizes, for any order -/
section Sizes

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {header : Stmt → HC → Hd}

/-! ## At IronwoodJoinSplit with two inputs -/

section JoinSplit2

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
  (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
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
  (PadAddresses.pallasAt Ad O p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins →
        F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g fq2Quadratic active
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
/-- `joinSplit2PallasOrderRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place
of `Decoder.good`. `joinSplit2PallasOrderRealGame` is the case `PublicCheck.pruned`
(`joinSplit2PallasOrderRealGameChk_pruned`). -/
noncomputable def joinSplit2PallasOrderRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2RealGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    𝒮 hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The real game at IronwoodJoinSplit with two inputs for the order `O` of the pad words.**
`joinSplit2RealGame` for the prover built at pad addresses with the order `O`
(`PadAddresses.pallasCompiledAt`, `pallasSourceAt`, and the rows of `Pallas.bridge`).
`joinSplit2PallasRealGame` is the case `PadOrder.draws`. -/
noncomputable def joinSplit2PallasOrderRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2RealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO 𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- At the pruned check, `joinSplit2PallasOrderRealGameChk` is `joinSplit2PallasOrderRealGame`. -/
theorem joinSplit2PallasOrderRealGameChk_pruned (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasOrderRealGameChk (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad O words
        packingLog coord basis dual rho g active data C limbBits digits slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies
        hblocks x w c pre post =
      joinSplit2PallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO
        T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2PallasOrderSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2PallasOrderSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def joinSplit2PallasOrderSimGameChk
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2SimGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hblocks x c pre post

/-- **The simulated game at IronwoodJoinSplit with two inputs for the order `O` of the pad words.**
`joinSplit2SimGame` for the compiled relation `PadAddresses.pallasCompiledAt`. Neither a
witness nor the relation `Satisfies` is an argument. The order is public: it is in the
addresses and in the order of the terms of the Pallas congruence, so in the order of their
leaves in the trees of its three fingerprints. The real game `joinSplit2PallasOrderRealGame` has the
same compiled relation, so the same leaves in the same order. -/
noncomputable def joinSplit2PallasOrderSimGame (hblocks : (dataWords p words + 127) / 128 = 242) (x
    : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2PallasOrderSimGameChk (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad O words
    packingLog coord basis dual rho g active data C limbBits digits slots limbs gate circuit
    gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre
    post

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_order_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`: the
same statement with `Decoder.goodChk` in place of `Decoder.good`.
`joinSplit2_order_rom_numeric_successOnly_finite_security` is the case `PublicCheck.pruned`. -/
theorem joinSplit2_order_rom_numeric_successOnly_chk_finite_security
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
      (joinSplit2PallasOrderRealGameChk R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit2PallasOrderSimGameChk R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk (P := 𝒫) fq2 Why T stmt head hdr
    hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Zero knowledge at IronwoodJoinSplit with two inputs for every order of the pad words: the real
and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts, `2 ^ 64` queries
to each oracle before and after the proof, at most `357` searches of the compact proof and `40` of
the circuit transcript, and at most `2 ^ 16` samples of the header reading and the step list.

This is statement 3 of three. It is
`joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` with the order `O` as a parameter:
the hypotheses are the same, word for word, and the number is the same. The facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki, and `hT` is a
hypothesis. -/
theorem joinSplit2_order_rom_numeric_successOnly_finite_security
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
      (joinSplit2PallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit2PallasOrderSimGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_order_rom_numeric_successOnly_chk_finite_security
    (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad O words packingLog coord basis dual rho g
    active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks N D hpk hpacking hend hm hslot hpos hwidth hlen
    hlimb hshape hread hcirc hrel hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at IronwoodJoinSplit with two inputs for every order of the
pad words**: in the real game `joinSplit2PallasOrderRealGame` the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`,
with no hypothesis on the positions.

This is statement 2 of three; it is not hiding. It is
`joinSplit2_pallas_rom_exhaustion_tier2_prob_le` with the order `O` as a parameter and the same
hypotheses. -/
theorem joinSplit2_order_rom_exhaustion_tier2_prob_le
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
    (joinSplit2PallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g active
      data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2PallasOrderRealGame_draws` for the check of a `PublicCheck`: at the order of the
draws the real game is `joinSplit2PallasRealGameChk`. `joinSplit2PallasOrderRealGame_draws` is the
case `PublicCheck.pruned`. -/
theorem joinSplit2PallasOrderRealGameChk_draws (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasOrderRealGameChk R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
        dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post =
      joinSplit2PallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

/-- At the order of the draws the real game is `joinSplit2PallasRealGame`. -/
theorem joinSplit2PallasOrderRealGame_draws (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasOrderRealGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post =
      joinSplit2PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  joinSplit2PallasOrderRealGameChk_draws (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad words
    packingLog coord basis dual rho g active data C limbBits digits slots limbs gate circuit
    gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks
    x w c pre post

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2PallasOrderSimGame_draws` for the check of a `PublicCheck`: at the order of the draws
the simulated game is `joinSplit2PallasSimGameChk`. `joinSplit2PallasOrderSimGame_draws` is the case
`PublicCheck.pruned`. -/
theorem joinSplit2PallasOrderSimGameChk_draws (hblocks : (dataWords p words + 127) / 128 = 242)
    (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasOrderSimGameChk R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
        dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post =
      joinSplit2PallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post :=
  rfl

/-- At the order of the draws the simulated game is `joinSplit2PallasSimGame`. -/
theorem joinSplit2PallasOrderSimGame_draws (hblocks : (dataWords p words + 127) / 128 = 242) (x :
    Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasOrderSimGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post =
      joinSplit2PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post :=
  joinSplit2PallasOrderSimGameChk_draws (chk := PublicCheck.pruned joinSplit2S) R₀ fq2 Why Ad words
    packingLog coord basis dual rho g active data C limbBits digits slots limbs gate circuit
    gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre
    post

end JoinSplit2

/-! ## At OrchardRecovery -/

section OrchardRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
  (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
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
  (PadAddresses.pallasAt Ad O p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.orchardRecovery.pins →
        F128))
        (Fin Geometry.orchardRecovery.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g fq2Quadratic active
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

/-- **The real game at OrchardRecovery for the order `O` of the pad words.**
`orchardRecoveryRealGame` for the prover built at pad addresses with the order `O`
(`PadAddresses.pallasCompiledAt`, `pallasSourceAt`, and the rows of `Pallas.bridge`).
`orchardRecoveryPallasRealGame` is the case `PadOrder.draws`. -/
noncomputable def orchardRecoveryPallasOrderRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 270) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  orchardRecoveryRealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO 𝒮 hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at OrchardRecovery for the order `O` of the pad words.**
`orchardRecoverySimGame` for the compiled relation `PadAddresses.pallasCompiledAt`. Neither a
witness nor the relation `Satisfies` is an argument. The order is public: it is in the addresses and
in the order of the terms of the Pallas congruence, so in the order of their leaves in the trees of
its three fingerprints. The real game `orchardRecoveryPallasOrderRealGame` has the same compiled
relation, so the same leaves in the same order. -/
noncomputable def orchardRecoveryPallasOrderSimGame (hblocks : (dataWords p words + 127) / 128 =
    270) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  orchardRecoverySimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO hblocks x
    c pre post

/-- **Zero knowledge at OrchardRecovery for every order of the pad words: the real and the simulated
game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle
before and after the proof, at most `369` searches of the compact proof and `41` of the circuit
transcript, and at most `2 ^ 16` samples of the header reading and the step list.

This is statement 3 of three. It is
`orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` with the order `O` as a
parameter: the hypotheses are the same, word for word, and the number is the same. The facts on the
compiled circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki, and `hT` is
a hypothesis. -/
theorem orchardRecovery_order_rom_numeric_successOnly_finite_security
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
      (orchardRecoveryPallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (orchardRecoveryPallasOrderSimGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  orchardRecovery_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr
    hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at OrchardRecovery for every order of the pad words**: in the
real game `orchardRecoveryPallasOrderRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives
the observer no proof with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, with no
hypothesis on the positions.

This is statement 2 of three; it is not hiding. It is
`orchardRecovery_pallas_rom_exhaustion_tier2_prob_le` with the order `O` as a parameter and the same
hypotheses. -/
theorem orchardRecovery_order_rom_exhaustion_tier2_prob_le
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
    (orchardRecoveryPallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
      active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  orchardRecovery_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- At the order of the draws the real game is `orchardRecoveryPallasRealGame`. -/
theorem orchardRecoveryPallasOrderRealGame_draws (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 270) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    orchardRecoveryPallasOrderRealGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
      dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post =
      orchardRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

/-- At the order of the draws the simulated game is `orchardRecoveryPallasSimGame`. -/
theorem orchardRecoveryPallasOrderSimGame_draws (hblocks : (dataWords p words + 127) / 128 = 270) (x
    : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    orchardRecoveryPallasOrderSimGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
      dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post =
      orchardRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post :=
  rfl

end OrchardRecovery

/-! ## At SaplingRecovery -/

section SaplingRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
  (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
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
  (PadAddresses.pallasAt Ad O p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.saplingRecovery.pins →
        F128))
        (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g fq2Quadratic active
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

/-- **The real game at SaplingRecovery for the order `O` of the pad words.**
`saplingRecoveryRealGame` for the prover built at pad addresses with the order `O`
(`PadAddresses.pallasCompiledAt`, `pallasSourceAt`, and the rows of `Pallas.bridge`).
`saplingRecoveryPallasRealGame` is the case `PadOrder.draws`. -/
noncomputable def saplingRecoveryPallasOrderRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 406) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  saplingRecoveryRealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO 𝒮 hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at SaplingRecovery for the order `O` of the pad words.**
`saplingRecoverySimGame` for the compiled relation `PadAddresses.pallasCompiledAt`. Neither a
witness nor the relation `Satisfies` is an argument. The order is public: it is in the addresses and
in the order of the terms of the Pallas congruence, so in the order of their leaves in the trees of
its three fingerprints. The real game `saplingRecoveryPallasOrderRealGame` has the same compiled
relation, so the same leaves in the same order. -/
noncomputable def saplingRecoveryPallasOrderSimGame (hblocks : (dataWords p words + 127) / 128 =
    406) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  saplingRecoverySimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO hblocks x
    c pre post

/-- **Zero knowledge at SaplingRecovery for every order of the pad words: the real and the simulated
game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle
before and after the proof, at most `370` searches of the compact proof and `43` of the circuit
transcript, and at most `2 ^ 16` samples of the header reading and the step list.

This is statement 3 of three. It is
`saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` with the order `O` as a
parameter: the hypotheses are the same, word for word, and the number is the same. The facts on the
compiled circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki, and `hT` is
a hypothesis. -/
theorem saplingRecovery_order_rom_numeric_successOnly_finite_security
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
      (saplingRecoveryPallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (saplingRecoveryPallasOrderSimGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  saplingRecovery_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr
    hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at SaplingRecovery for every order of the pad words**: in the
real game `saplingRecoveryPallasOrderRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives
the observer no proof with probability at most `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, with no
hypothesis on the positions.

This is statement 2 of three; it is not hiding. It is
`saplingRecovery_pallas_rom_exhaustion_tier2_prob_le` with the order `O` as a parameter and the same
hypotheses. -/
theorem saplingRecovery_order_rom_exhaustion_tier2_prob_le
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
    (saplingRecoveryPallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
      active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  saplingRecovery_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁
    paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- At the order of the draws the real game is `saplingRecoveryPallasRealGame`. -/
theorem saplingRecoveryPallasOrderRealGame_draws (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 406) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    saplingRecoveryPallasOrderRealGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
      dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post =
      saplingRecoveryPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

/-- At the order of the draws the simulated game is `saplingRecoveryPallasSimGame`. -/
theorem saplingRecoveryPallasOrderSimGame_draws (hblocks : (dataWords p words + 127) / 128 = 406) (x
    : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    saplingRecoveryPallasOrderSimGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
      dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post =
      saplingRecoveryPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post :=
  rfl

end SaplingRecovery

/-! ## At IronwoodJoinSplit with five inputs -/

section JoinSplit5

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
  (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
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
  (PadAddresses.pallasAt Ad O p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit5.pins →
        F128))
        (Fin Geometry.joinSplit5.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g fq2Quadratic active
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

/-- **The real game at IronwoodJoinSplit with five inputs for the order `O` of the pad words.**
`joinSplit5RealGame` for the prover built at pad addresses with the order `O`
(`PadAddresses.pallasCompiledAt`, `pallasSourceAt`, and the rows of `Pallas.bridge`).
`joinSplit5PallasRealGame` is the case `PadOrder.draws`. -/
noncomputable def joinSplit5PallasOrderRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 542) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit5RealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO 𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at IronwoodJoinSplit with five inputs for the order `O` of the pad words.**
`joinSplit5SimGame` for the compiled relation `PadAddresses.pallasCompiledAt`. Neither a
witness nor the relation `Satisfies` is an argument. The order is public: it is in the
addresses and in the order of the terms of the Pallas congruence, so in the order of their
leaves in the trees of its three fingerprints. The real game `joinSplit5PallasOrderRealGame` has the
same compiled relation, so the same leaves in the same order. -/
noncomputable def joinSplit5PallasOrderSimGame (hblocks : (dataWords p words + 127) / 128 = 542) (x
    : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit5SimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hblocks x
    c pre post

/-- **Zero knowledge at IronwoodJoinSplit with five inputs for every order of the pad words: the
real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts, `2 ^ 64`
queries to each oracle before and after the proof, at most `394` searches of the compact proof and
`44` of the circuit transcript, and at most `2 ^ 16` samples of the header reading and the step
list.

This is statement 3 of three. It is
`joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le` with the order `O` as a parameter:
the hypotheses are the same, word for word, and the number is the same. The facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki, and `hT` is a
hypothesis. -/
theorem joinSplit5_order_rom_numeric_successOnly_finite_security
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
      (joinSplit5PallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit5PallasOrderSimGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit5_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁
    hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at IronwoodJoinSplit with five inputs for every order of the
pad words**: in the real game `joinSplit5PallasOrderRealGame` the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`,
with no hypothesis on the positions.

This is statement 2 of three; it is not hiding. It is
`joinSplit5_pallas_rom_exhaustion_tier2_prob_le` with the order `O` as a parameter and the same
hypotheses. -/
theorem joinSplit5_order_rom_exhaustion_tier2_prob_le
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
    (joinSplit5PallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g active
      data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit5_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- At the order of the draws the real game is `joinSplit5PallasRealGame`. -/
theorem joinSplit5PallasOrderRealGame_draws (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 542) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit5PallasOrderRealGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post =
      joinSplit5PallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

/-- At the order of the draws the simulated game is `joinSplit5PallasSimGame`. -/
theorem joinSplit5PallasOrderSimGame_draws (hblocks : (dataWords p words + 127) / 128 = 542) (x :
    Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit5PallasOrderSimGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post =
      joinSplit5PallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post :=
  rfl

end JoinSplit5

end Sizes

end Recovery

end PQZcash.Hinoki.ZK

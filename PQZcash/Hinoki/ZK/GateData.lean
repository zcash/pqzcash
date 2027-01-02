module

public import PQZcash.Hinoki.ZK.RecoveryRomFullRust

@[expose] public section

/-!
# The relation of the binary gates, without contexts and without draws

The endpoints for the rows of a bridge take `hgates`: every satisfying pair has
`Source.GateRel`, which asks that the circuit of every context holds on the committed bits
after every list of draws. This file proves that, for a bridge whose committed bits follow pad
addresses and a circuit that reads the data columns only, `Source.GateRel` says no more than
that the circuit holds on the bits of the witness. The source is `zakura-core/common` at
`aebabca8`.

## Why the two quantifiers of `Source.GateRel` are harmless here

* The draws. In a packed bridge (`Bridge.Packed`) the bits below the first pad are the bits
  `data x w` of the witness, for every list of draws (`runBits_data`). A circuit whose forms
  have no coefficient at an address from the first pad on (`Circuit.Below`) has the same value
  on the committed bits after every list of draws.
* The contexts. `Source.circuit` may read the header and the pins. In the Rust the gates and
  the bindings are those of the key (`binary_sumcheck.rs:31`, `:662-675`): the transcript
  enters through the gate weights, the challenges of the rounds, `η` and the binding seed
  (`:38-42`, `:89`, `:117`, `:649-654`), and the masks through the round messages (`:44`,
  `:83-87`). The bits that the projection reads are the binary slots and the bound cells
  (`:823-829`, `:667-669`), not a pad.

So the hypothesis is the right one for a circuit of this kind, and it is false for a circuit with a
form that reads a pad bit and is not constant in it.

## Results

* `Checks.Form.Below`, `Checks.Circuit.Below`: no coefficient at an address from `n` on.
  `Checks.Circuit.Below.holds_of_agree`: such a circuit holds on a table if it holds on a table that
  agrees with it below `n`.
* `Recovery.Bridge.Packed.gateRel_iff`: for a packed bridge and a circuit below the first pad,
  `Source.GateRel` is the circuit of every context of the statement on the bits `data x w`.

## What is not here

A definition of the binary circuit of the compiled Recovery relation. `hread` and `hcirc` are
not proved for it, and neither is `hrel` for the gate of the Pallas side.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Checks

open Finset

variable {K : Type} [CommRing K]

/-- The form has no coefficient at an address from `n` on. -/
def Form.Below (f : Form K) (n : ℕ) : Prop :=
  ∀ a, n ≤ a → f.coef a = 0

/-- A form below `n` has the same value on two tables that agree below `n`. -/
theorem Form.Below.eval_congr {f : Form K} {n : ℕ} (hf : f.Below n) (B : ℕ) {b b' : ℕ → K}
    (h : ∀ a < n, b a = b' a) : f.eval B b = f.eval B b' := by
  unfold Form.eval
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rcases Nat.lt_or_ge a n with ha | ha
  · rw [h a ha]
  · rw [hf a ha, zero_mul, zero_mul]

/-- Every form of the circuit that is read has no coefficient at an address from `n` on. -/
structure Circuit.Below (c : Circuit K) (n : ℕ) : Prop where
  /-- The output and the linear part of each gate. -/
  linear : ∀ g < c.gates, (c.linear g).Below n
  /-- The left operand of each product. -/
  left : ∀ i < c.products, (c.left i).Below n
  /-- The right operand of each product. -/
  right : ∀ i < c.products, (c.right i).Below n
  /-- Each cell binding. -/
  binding : ∀ k < c.bindings, (c.binding k).Below n

/-- A circuit below `n` that holds on a table holds on every table that agrees with it below
`n`. -/
theorem Circuit.Below.holds_of_agree {c : Circuit K} {n : ℕ} (hc : c.Below n) {B : ℕ}
    {b b' : ℕ → K} (h : ∀ a < n, b a = b' a) (hb : c.Holds B b) : c.Holds B b' where
  gate g hg := by
    rw [← (hc.linear g hg).eval_congr B h, hb.gate g hg]
    refine sum_congr rfl fun i hi => ?_
    unfold Circuit.productAt
    rw [(hc.left i (mem_range.mp hi)).eval_congr B h,
      (hc.right i (mem_range.mp hi)).eval_congr B h]
  binding k hk := by
    rw [← (hc.binding k hk).eval_congr B h]
    exact hb.binding k hk

end Checks

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
open scoped ENNReal

section Packed

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q : ℕ} {P : Compiled p Fp Fq2 Stmt Hd Pins}
  {B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins} {A : PadAddresses}
  {data : Stmt → Wit → ℕ → Bool}
  {gap : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → ℕ → Bool}

/-- The table of the committed bits of a packed bridge is the table of the bits of the witness
below the first pad, after every list of draws. -/
theorem Bridge.Packed.bitTable_data (Pk : B.Packed P A data gap)
    (hbasis : DualBasis 128 P.coord P.basis P.dual P.rho) (x : Stmt) (w : Wit)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) {a : ℕ} (ha : a < A.firstBit) :
    bitTable P (B.words x w pads) a = bitsOf (data x w) a := by
  rw [bitTable_eq_bitsOf hbasis]
  unfold bitsOf
  rw [Pk.bits x w pads a, runBits_data _ _ _ _ _ ha]

/-- **`Source.GateRel` of a packed bridge is the circuit on the bits of the witness.** Let the
committed bits of the bridge follow the addresses `A` (`Pk`), the basis be trace-dual
(`hbasis`), and the circuit of every context of the statement `x` read no bit from the first
pad on (`hread`). Then the pair `x`, `w` has `Source.GateRel` exactly when the circuit of every
such context holds on the bits `data x w`. The right side mentions no draw. -/
theorem Bridge.Packed.gateRel_iff (Pk : B.Packed P A data gap)
    (hbasis : DualBasis 128 P.coord P.basis P.dual P.rho) (Src : Source p Fp Fq2 Stmt Hd Pins)
    {x : Stmt} {w : Wit}
    (hread : ∀ ctx : Ctx Stmt Hd Pins, ctx.stmt = x → (Src.circuit ctx).Below A.firstBit) :
    Src.GateRel P (B.rows P).base x w ↔
      ∀ ctx : Ctx Stmt Hd Pins, ctx.stmt = x →
        (Src.circuit ctx).Holds (2 ^ p.logBits) (bitsOf (data x w)) := by
  constructor
  · intro h ctx hctx
    exact (hread ctx hctx).holds_of_agree (fun a ha => Pk.bitTable_data hbasis x w [] ha)
      (h ctx [] hctx)
  · intro h ctx pads hctx
    exact (hread ctx hctx).holds_of_agree
      (fun a ha => (Pk.bitTable_data hbasis x w pads ha).symm) (h ctx hctx)

end Packed

section Key

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m : ℕ} {G : Geometry} {S : Placement G} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fp64.Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (Why : Type)

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt Hd (Fin G.pins → F128) → List Limb)
  (gate : Ctx Stmt Hd (Fin G.pins → F128) →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd (Fin G.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt Hd (Fin G.pins → F128) → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd (Fin G.pins → F128) →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit Hd (Fin G.pins → F128))

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight :
      Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd
        (Fin G.pins → F128))

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd
        (Fin G.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus Fp Fp64.Fq2 Stmt Wit
      Hd (Fin G.pins → F128))

variable (DL : LayoutS.DataLayout S (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) words))
  (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO :
    RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type}

omit [Fintype Fp] in
/-- **`Source.GateRel` at the Recovery key, from the circuit on the bits of the witness.** For
the prover built at `recoveryAddresses W`: when the circuit of every context reads no bit from
the first pad on (`hread`) and holds on the bits `data x w` of a satisfying pair (`hcirc`),
every satisfying pair has `Source.GateRel`. -/
theorem recovery_key_gateRel_of_data {Satisfies : Stmt → Wit → Prop}
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ 128)
    (hend : (recoveryAddresses W).endBit ≤ words * 2 ^ packingLog)
    (hread : ∀ cx, (circuit cx).Below (recoveryAddresses W).firstBit)
    (hcirc : ∀ x w, Satisfies x w → ∀ cx : Ctx Stmt Hd (Fin G.pins → F128), cx.stmt = x →
      (circuit cx).Holds (2 ^ (Profile.recovery [2, 3, 4, 5, 3] slackBits).logBits)
        (bitsOf (data x w)))
    (x : Stmt) (w : Wit) (hw : Satisfies x w) :
    (𝒮).GateRel 𝒫 (Bridge.rows 𝒫 𝔅).base x w :=
  (Bridge.Packed.gateRel_iff (P := 𝒫) (B := 𝔅)
    ((recoveryAddresses W).pallas_packed 𝒫 D rfl hpk hend fq2Quadratic 44 data C 20 13 slots
      limbs gate) D 𝒮 fun cx _ => hread cx).mpr (hcirc x w hw)

end Key

end Recovery

end PQZcash.Hinoki.ZK

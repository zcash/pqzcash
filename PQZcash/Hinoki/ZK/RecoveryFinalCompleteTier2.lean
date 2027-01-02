module

public import PQZcash.Hinoki.ZK.RecoveryFinal
public import PQZcash.Hinoki.ZK.RecoveryAtWorkCompleteTier2

@[expose] public section

/-!
# The designed Recovery prover publishes: the bound with no hypothesis

`RecoveryFinalComplete.lean` bounds the probability that the real game `finalRealGame` of the
final corollary publishes nothing, at the cap `128` of the model and the bits `recoveryBits`,
under the hypothesis `Prune.CoinFreeIndepPruned` on the positions. This file proves
`(7 / 10 ^ 4) ^ c` plus the distance of the zero-knowledge corollary for the same game, with
no hypothesis on the positions. The prover is the designed one: its public check is
`Prune.goodCheckPruned` with the reject of zero coins. It is completeness of the retry
policy, apart from hiding and zero knowledge. Every statement here holds for every head `head`,
so in both orders of the transcript ("Both orders of the transcript", `KeyOpeningRom.lean`).

## Results

* `recovery_final_rom_exhaustion_tier2_prob_le`: `c` attempts publish nothing with probability
  at most `(69 / 10 ^ 5 + 2 / 2 ^ 184 + 58 / 2 ^ 128) ^ c` plus the distance of the
  zero-knowledge corollary. It is `recovery_sites_pallas_rom_exhaustion_tier2_prob_le`
  (`RecoveryAtWorkCompleteTier2.lean`) at these parameters, with `recoveryAttemptBoundTier2_le`.
* `recoveryFinalAttemptTier2_le`: the number for one attempt is at most `7 / 10 ^ 4`.
* `recovery_final_rom_exhaustion_tier2_numeral_prob_le`: the bound with `(7 / 10 ^ 4) ^ c`.

## The numbers

The number here, about `6.87 / 10 ^ 4` for one attempt, is proved, by
`Prune.recovery_coinFreeBadPruned_tier2_prob_le`. The sharper number of
`RecoveryFinalComplete.lean`, about `8.3 / 10 ^ 10` for one attempt, rests on
`CoinFreeIndepPruned`, which is not proved. The remaining hypotheses are those of the final
corollary.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

section KeySampled

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m : ℕ} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight :
      Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus Fp Fp64.Fq2 Stmt Wit
      (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "ℰ" => recoveryRustDecoder (Fp := Fp) R₀.withPoints fq2 64
  (Profile.recovery [2, 3, 4, 5, 3] slackBits)

local notation "𝒦" => rustCode (Hd := (Hd × (Fin Geometry.recovery.pins → F128)))
  (G := Geometry.recovery) Novel.beta128 64 17 16 64 64 recovery_queries₀_le
  recovery_queries₁_le

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 17 + 2 ^ 16)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.recovery.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type}

variable (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔏" => recoveryWorkChains 128 recoveryBits R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ Geometry.recovery 64

local notation "𝔚₃" => stage₃ Geometry.recovery 64 64

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

/-- **Completeness of the retry policy of the designed Recovery prover at the parameters of
the final corollary, with no hypothesis on the positions.** In the real game `finalRealGame`,
for an observer that asks each oracle at most `Q₁` times before the proof and reports whether
it got one, the prover with `c` attempts publishes nothing with probability at most
`(69 / 10 ^ 5 + 2 / 2 ^ 184 + 58 / 2 ^ 128) ^ c + c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`, with
`T = 3 * R₀.nh + 193465618` and `X = Q₁ + c * (T + 2 ^ 19)`.

The first term is for `c` failed attempts of the simulator: `69 / 10 ^ 5` bounds
`recoveryAttemptBoundTier2`; `2 / 2 ^ 184` and `58 / 2 ^ 128` are for the caps on the searches,
as in `recovery_final_rom_exhaustion_prob_le`. The second term is the distance of
`recovery_final_rom_successOnly_finite_security` and is not shown to be needed.

The bound has no mathematical hypothesis on the positions; the sharper number of
`RecoveryFinalComplete.lean`, about `8.3 / 10 ^ 10` per attempt, rests on
`CoinFreeIndepPruned`, which is not proved. The remaining hypotheses are those of the final
corollary, with the base field of size and characteristic `q` between `2 ^ 128` and `2 ^ 256`
(`hK`, `hlo`, `hhi`). This is completeness of the retry policy, apart from hiding and zero
knowledge, and not a statement about the Rust at the pinned revision. -/
theorem recovery_final_rom_exhaustion_tier2_prob_le
    {Satisfies : Stmt → Wit → Prop} (hwords : words ≤ 29853)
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
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ (Profile.recovery [2, 3, 4, 5, 3] slackBits).logBits)
          (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hnh : R₀.nh ≤ 2 ^ 32)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (c Q₁ : ℕ) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hX : Q₁ + 0 + c * (3 * R₀.nh + 193465618 + 2 ^ 19) ≤ 2 ^ 238) :
    (finalRealGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies hwords x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (69 / 10 ^ 5 + (2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 58 * ((2 : ℝ≥0∞) ^ 128)⁻¹)) ^ c +
        ((c * (Q₁ + 0 + c * (3 * R₀.nh + 193465618 + 2 ^ 19)) *
          (2 ^ 21 + 8 * (3 * R₀.nh + 193465618)) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have hb := recovery_sites_error_bound_of_eq stmt head hdr hdrO₁ hdrO₂ frame
    (recoveryBlocks_final R₀.nh) q₁ (fun _ => 0) hq₁ (fun _ => le_rfl) hX
  exact (recovery_sites_pallas_rom_exhaustion_tier2_prob_le R₀ fq2 Why W words packingLog coord
    basis dual rho g data C slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO
    128 recoveryBits stmt head hdr hdrO₁ hdrO₂ frame hwords D hpk hpacking hend Ft hm hslot hpos
    hwidth hlen hlimb hshape
    (recovery_key_gateRel_of_data (G := Geometry.recovery) W words packingLog coord basis dual
      rho g data C slots limbs gate circuit gateWeight bindWeight D hpk hend hread hcirc)
    ((recovery_key_relation_iff_data W words packingLog coord basis dual rho g data C slots
      limbs gate circuit gateWeight bindWeight D hpk hend Ft hlimb).mpr hrel)
    hall₀ hser hserO (fun i => (recoveryBits_le i).trans (by norm_num)) (by norm_num) hnh
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo hhi c hpre).trans
    (add_le_add (pow_le_pow_left' (add_le_add recoveryAttemptBoundTier2_le le_rfl) c) hb)

set_option exponentiation.threshold 512 in
/-- The number for one attempt in `recovery_final_rom_exhaustion_tier2_prob_le` is at most
`7 / 10 ^ 4`. -/
theorem recoveryFinalAttemptTier2_le :
    (69 / 10 ^ 5 : ℝ≥0∞) + (2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 58 * ((2 : ℝ≥0∞) ^ 128)⁻¹) ≤
      7 / 10 ^ 4 := by
  have hc : (7 : ℝ≥0∞) / 10 ^ 4 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  norm_num

/-- **The bound of `recovery_final_rom_exhaustion_tier2_prob_le` with a round number:** `c`
attempts publish nothing with probability at most `(7 / 10 ^ 4) ^ c` plus the distance of the
zero-knowledge corollary, by `recoveryFinalAttemptTier2_le`. Same hypotheses; none of them is
`CoinFreeIndepPruned`. -/
theorem recovery_final_rom_exhaustion_tier2_numeral_prob_le
    {Satisfies : Stmt → Wit → Prop} (hwords : words ≤ 29853)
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
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ (Profile.recovery [2, 3, 4, 5, 3] slackBits).logBits)
          (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hnh : R₀.nh ≤ 2 ^ 32)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (c Q₁ : ℕ) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hX : Q₁ + 0 + c * (3 * R₀.nh + 193465618 + 2 ^ 19) ≤ 2 ^ 238) :
    (finalRealGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies hwords x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (7 / 10 ^ 4) ^ c +
        ((c * (Q₁ + 0 + c * (3 * R₀.nh + 193465618 + 2 ^ 19)) *
          (2 ^ 21 + 8 * (3 * R₀.nh + 193465618)) : ℕ) : ℝ≥0∞) / 2 ^ 256 :=
  (recovery_final_rom_exhaustion_tier2_prob_le R₀ fq2 Why W words packingLog coord basis dual rho
    g data C slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
    hdrO₁ hdrO₂ frame hwords D hpk hpacking hend Ft hm hslot hpos hwidth hlen hlimb hshape hread
    hcirc hrel hall₀ hser hserO hnh hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo hhi c Q₁ hpre
    hq₁ hX).trans (add_le_add (pow_le_pow_left' recoveryFinalAttemptTier2_le c) le_rfl)

end KeySampled

end Recovery

end PQZcash.Hinoki.ZK

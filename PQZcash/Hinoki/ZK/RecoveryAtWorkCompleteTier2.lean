module

public import PQZcash.Hinoki.ZK.RecoveryAtWorkComplete
public import PQZcash.Hinoki.ZK.RecoveryCompleteTier2

@[expose] public section

/-!
# Recovery with the searches of the Rust: completeness with the sharper number

`RecoveryAtWorkComplete.lean` bounds the failure of an attempt with the 414 searches of a
Recovery proof by `recoveryAttemptBound + 2 / 2 ^ 184 + 58 / 2 ^ cap`, under the hypothesis
`Prune.CoinFreeIndepPruned` on the positions. This file states its two completeness theorems
with the number `recoveryAttemptBoundTier2 + 2 / 2 ^ 184 + 58 / 2 ^ cap`, with no hypothesis
on the positions. Every statement here holds for every head `head`, so in both orders of the
transcript ("Both orders of the transcript", `KeyOpeningRom.lean`).

* `recoveryAttemptBoundTier2 ≤ 69 / 10 ^ 5`, about `6.87 / 10 ^ 4` for one attempt, is a proved
  upper bound (`RecoveryCompleteTier2.lean`, `Prune.recovery_coinFreeBadPruned_tier2_prob_le`).
* `recoveryAttemptBound ≤ 826 / 10 ^ 12`, about `8.3 / 10 ^ 10`, rests on
  `CoinFreeIndepPruned`, which is not proved.

With either number `p` for one attempt, `c` attempts fail with probability at most `p ^ c` plus
the distance of the zero-knowledge endpoint. This is completeness of the retry policy of the
designed prover with the caps of the model on the searches. It is not hiding or zero
knowledge, and not a statement about the Rust at the pinned revision.

## Results

The names are those of `RecoveryAtWorkComplete.lean` with `_tier2` before `_prob_le`.

* `recovery_sites_sim_attempt_fail_tier2_prob_le`: the attempt of the simulator `workSimView₃`.
* `recovery_sites_pallas_rom_exhaustion_tier2_prob_le`: `c` attempts in the real game of
  `recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

/-! ## One attempt of the simulator, and of the prover on ideal coins -/

section Sampled

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} {slackBits : ℕ}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2) (Why : Type)
  {P : Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fq2 Stmt
    (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128)}
  (D : LayoutS.DataLayout recoveryS
    (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) P.witnessWords))
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 17 + 2 ^ 16)) → List Digest)
  (ser serO :
    RoundMsg (Fin Geometry.recovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Src : Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fq2 Stmt
    (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128)}
  (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" => recoveryRustDecoder (Fp := Fp) R₀.withPoints fq2 64
  (Profile.recovery [2, 3, 4, 5, 3] slackBits)

local notation "𝔏" => recoveryWorkChains cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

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

/-- **One attempt of the simulator with the searches of a Recovery proof returns no view with
probability at most `recoveryAttemptBoundTier2 + 2 / 2 ^ 184 + 58 / 2 ^ cap`, with no
hypothesis on the positions.** `recovery_sites_sim_attempt_fail_prob_le` without `hindep`. The
probability is over the uniform randomness of `workSimView₃`.
`recoveryAttemptBoundTier2 ≤ 69 / 10 ^ 5` is a proved bound on the simulator without searches
(`recovery_sampled_attempt_fail_tier2_prob_le`); `2 / 2 ^ 184` and `58 / 2 ^ cap` are for the
caps of the searches (`hinoki_overflow_prob_le`).

Conditional on the base field, `hK`, `hlo`, `hhi`, and on `hbb`, a search of the opening has
at most 64 bits. No hypothesis on a relation or on the reading `R₀`. This is completeness of an
attempt of the designed prover with the caps of the model, not hiding. -/
theorem recovery_sites_sim_attempt_fail_tier2_prob_le (x : Stmt) (hbb : ∀ i, bb i ≤ 64)
    (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
        (workSimView₃ (P := P) ℰ Why D recoveryPiv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps
          (𝔏).st₂.steps (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 64 17 16 64 64 recovery_queries₀_le
              recovery_queries₁_le (Profile.recovery [2, 3, 4, 5, 3] slackBits)))
          (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16) 𝔍₁ 𝔍₂ 𝔍₃
          x)).toOuterMeasure {none} ≤
      recoveryAttemptBoundTier2 + (2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 58 * ((2 : ℝ≥0∞) ^ cap)⁻¹) := by
  obtain ⟨s₁, s₂, s₃⟩ := recovery_at_work_stage_sums (Fp := Fp) R₀ fq2 slackBits
  obtain ⟨c₁, c₂, c₃⟩ := recoveryWorkChains_coinCount cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame
  refine (recovery_work_sim_fail_prob_le (P := P) ℰ Why D recoveryPiv ser serO 𝔚₁ 𝔚₂ 𝔚₃
    (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps _ (stop₂ Geometry.recovery 17)
    (stop₃ Geometry.recovery 64 64 16) 𝔍₁ 𝔍₂ 𝔍₃ x (c₁.trans s₁.symm) (c₂.trans s₂.symm)
    (c₃.trans s₃.symm) le_rfl le_rfl le_rfl).trans (add_le_add ?_
      ((add_assoc _ _ _).symm.trans_le (hinoki_overflow_prob_le _ _ _ cap
        ((List.range 18).map bb) (by simp) (fun b hb => ?_)
        (recoveryWorkChains_sites cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame))))
  · rw [sqSimView₃_none_prob]
    exact recovery_sampled_attempt_fail_tier2_prob_le R₀ fq2 64 Why D x le_rfl q hK hlo hhi
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact hbb i

end Sampled

/-! ## The Recovery key: completeness in the real game of the zero-knowledge endpoint -/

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

variable (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔏" => recoveryWorkChains cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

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

/-- **Completeness of the retry policy of the hashed prover with the searches of a Recovery
proof, at the Recovery key and the opening of Recovery, in the random-oracle model, with no
hypothesis on the positions.** In the real game of
`recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`, the hashed
prover `workProver₃` with `c` attempts gives the observer no proof with probability at most
`(recoveryAttemptBoundTier2 + 2 / 2 ^ 184 + 58 / 2 ^ cap) ^ c +
  (blake2sSaltSeedBound + blake2sOpenWorkBound)`.
It is `recovery_sites_pallas_rom_exhaustion_prob_le` without `hindep` and with the larger
number: `recoveryAttemptBoundTier2 ≤ 69 / 10 ^ 5` is proved, and `recoveryAttemptBound`, about
`8.3 / 10 ^ 10`, rests on `Prune.CoinFreeIndepPruned`. The second term is the distance of the
zero-knowledge endpoint and is not shown to be needed.

Conditional on the base field, `hK`, `hlo`, `hhi`, and on the hypotheses of the zero-knowledge
endpoint. So the completeness bound and the zero-knowledge endpoint hold for one and the same
parameters, and neither assumes `CoinFreeIndepPruned`. This is completeness of the retry policy of
the designed prover with the caps of the model on the searches. It is not hiding, and not a
statement about the Rust at the pinned revision. -/
theorem recovery_sites_pallas_rom_exhaustion_tier2_prob_le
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
    (hgates : ∀ x w, Satisfies x w → (𝒮).GateRel 𝒫 (Bridge.rows 𝒫 𝔅).base x w)
    (hrel : Pallas.Relation 𝒫 𝔄 Satisfies)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hbb : ∀ i, bb i ≤ 32) (hcap : cap ≤ 2 ^ 16) (hnh : R₀.nh ≤ 2 ^ 32)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (c : ℕ) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) :
    (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks 17)) (saltBlocks 17 + saltBlocks 16) (blake2sSaltExpand 17 16)
        (workProver₃ ℰ Why (P := 𝒫)
          (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
          (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies
          (𝔏).rules paths₁ paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps x w)
        (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
          (sqRules₃ ℰ Why (P := 𝒫)
            (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
            (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies 𝔚₁
            𝔚₂ 𝔚₃ x w (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16)) 𝔍₁ 𝔍₂
          𝔍₃) c
        ((prodLaw
            (tapes (ℰ).laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
            (uniform (recoveryS.PadIdx → F128))).map fun ω => ((ω, default), default, default))
        (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
          (romGood₃ 17 16)) pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (recoveryAttemptBoundTier2 + (2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 58 * ((2 : ℝ≥0∞) ^ cap)⁻¹)) ^ c +
        (blake2sSaltSeedBound 17 16 c q₁ (fun _ => 0) +
          blake2sOpenWorkBound 17 16 (R₀.nh + 772 + 𝔍₁) (66 + 𝔍₂) (140 + 𝔍₃) c q₁ (fun _ => 0)
            0) := by
  have hzk := recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security
    R₀ fq2 Why W words
    packingLog coord basis dual rho g data C slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO cap bb stmt head hdr hdrO₁ hdrO₂ frame hwords D hpk hpacking hend Ft hm
    hslot hpos hwidth hlen hlimb hshape hgates hrel hall₀ hser hserO hbb hcap hnh hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw c (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
  refine (exhaust_prob_le_of_eventClose _ c _ pre hzk).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  exact recovery_sites_sim_attempt_fail_tier2_prob_le R₀ fq2 Why _ ser serO cap bb stmt head hdr
    hdrO₁ hdrO₂ frame x (fun i => (hbb i).trans (by norm_num)) q hK hlo hhi

end KeySampled

end Recovery

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.RecoveryRomWorkPlain
public import PQZcash.Hinoki.ZK.RecoveryRomFullWorkPallasMini

@[expose] public section

/-!
# The endpoint with proofs of work and no shadow blocks is not vacuous

`Recovery.recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security` and
`Recovery.recovery_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`
(`RecoveryRomWorkPlain.lean`) are the assembled random-oracle endpoints with proofs of work
whose real game draws the state of the prover from its own randomness alone. This file gives
them at the instances of `RecoveryRomFullWorkMini.lean` and
`RecoveryRomFullWorkPallasMini.lean`, where every hypothesis but the query budgets is proved
and the simulator with searches returns a view on some randomness. It is a consistency check
of the hypotheses.

## Results

* `NovelCheckMini.NvWorkPlainStatement`,
  `NovelCheckMini.nv_rom_full_work_plain_rust_run_successOnly_finite_security`: the endpoint for a
  table model, at the miniature with the layout `miniWorkChains`.
* `PallasNvMini.PmWorkPlainStatement`,
  `PallasNvMini.pm_rom_full_work_plain_rust_run_successOnly_finite_security`: the endpoint with the
  Pallas side modelled, at the instance of `PallasRunMini.lean`.

## What is not shown

What is degenerate is listed in the two files of the instances: the sizes are not those of
Recovery, both positions of each level are opened, the binding points are constants, the
binary circuit of the second instance has no gate, and the six searches are not at sites of
the Rust. The first conjunct, `romFailProb < 1`, is about one simulated attempt of the
interactive protocol without searches. No conjunct says that the hashed real game publishes a
proof with positive probability, and no value of a passing probability is proved.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

namespace NovelCheckMini

open PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS Schedule Checks
  Recovery CompactS RustDecoder NovelCoins GoodProb GoodCheck Novel BlockField

section Instance

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why : Type}

variable (k : F128) (basis dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (TablesMini.compiled (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins) k basis dual rho)

local notation "𝒮" => (TablesMini.source (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins) k)

local notation "𝒞" => (TablesMini.committed (Fp := Fp) (Fq2 := Fq2))

local notation "ℬ" => (TablesMini.base (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins))

local notation "ℰ" => (rustDecoder (Fp := Fp) (Fq2 := Fq2) (nvReading 11) (fun _ => 0)
  Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le TablesMini.profile)

local notation "𝒦" => (rustCode (Hd := Bool) (G := nvG 11) Novel.beta128 8 1 1 4 4
  nv_queries_le nv_queries_le)

local notation "𝒟" => (nvDataLayout TablesMini.profile 1 11 nv_dataWords_le)

local notation "ℒ" =>
  (RecoveryRomMini.miniWorkChains (HeaderReading.nh (nvReading 11) + Decoder.np ℰ + 13) 5 12)

variable {Aux γ : Type}

/-- The statement of the miniature with searches and no shadow blocks in the state of the prover:
the state of `workProver₃` is drawn from the draws of the step list and the pads alone. One
simulated attempt without searches keeps nothing with probability less than `1`; the simulator with
searches `workSimView₃` returns a view on some randomness; it returns none with probability at most
that of `sqSimView₃` plus `6 / 2 ^ 8`; and the game `fsOpenSeededGame` of `workProver₃` is within
`blake2sSaltSeedBound + blake2sOpenWorkBound` of the simulated game, the conclusion of
`Recovery.recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`. -/
def NvWorkPlainStatement (Why : Type) (x w : F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    (q₁ q₃ : Blake2sOracle → ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : Prop :=
  romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) x < 1 ∧
  (∃ ρ, (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
      (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
      (stage₃ (nvG 11) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le TablesMini.profile))
      (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6) x ρ).isSome =
        true) ∧
  (((uniform (SimRand (nvS 11) ℰ × Tapes₃ Block (2 ^ 14) (2 ^ 6) (2 ^ 6))).map
      (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
        (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
        (stage₃ (nvG 11) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        (wideSlices (P := 𝒫) ℰ Why 𝒟
          (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
            nv_queries_le nv_queries_le TablesMini.profile))
        (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6)
        x)).toOuterMeasure {none} ≤
    ((uniform (SimRand (nvS 11) ℰ)).map
      (sqSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
        (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
        (stage₃ (nvG 11) 4 4)
        (wideSlices (P := 𝒫) ℰ Why 𝒟
          (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
            nv_queries_le nv_queries_le TablesMini.profile))
        (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) x)).toOuterMeasure {none} +
      6 * ((2 : ℝ≥0∞) ^ 8)⁻¹) ∧
  EventClose
    (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
      (twoSeedInput (saltBlocks 1)) (saltBlocks 1 + saltBlocks 1) (blake2sSaltExpand 1 1)
      (workProver₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) 𝒮 𝒞 ℬ (TablesMini.Sat k dual) (ℒ).rules
        paths₁ paths₂ nvSer nvSer 𝒦 (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np))
        (stage₂ (nvG 11) 4) (stage₃ (nvG 11) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        x w)
      (weaveRules (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        (sqRules₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) 𝒮 𝒞 ℬ (TablesMini.Sat k dual)
          (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
          (stage₃ (nvG 11) 4 4) x w (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1))
        (2 ^ 14) (2 ^ 6) (2 ^ 6)) c
      ((prodLaw (tapes (ℰ).laws (schedule TablesMini.profile)).prover
        (uniform ((nvS 11).PadIdx → F128))).map fun ω => ((ω, default), default, default))
      (workGood (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum (stage₂ (nvG 11) 4).sum
        (stage₃ (nvG 11) 4 4).sum (2 ^ 14) (2 ^ 6) (2 ^ 6) (romGood₃ 1 1)) pre post)
    (fsOpenRunGame (blake2sLayoutFormat₃ ((ℒ).rules.layout 1 1) paths₁ paths₂) c
      (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
        (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
        (stage₃ (nvG 11) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        (wideSlices (P := 𝒫) ℰ Why 𝒟
          (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
            nv_queries_le nv_queries_le TablesMini.profile))
        (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6) x) pre post)
    (blake2sSaltSeedBound 1 1 c q₁ q₃ +
      blake2sOpenWorkBound 1 1
        ((stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum + 2 ^ 14)
        ((stage₂ (nvG 11) 4).sum + 2 ^ 6) ((stage₃ (nvG 11) 4 4).sum + 2 ^ 6) c q₁ q₃ 0)

/-- **The endpoint with proofs of work and no shadow blocks, at a miniature on which an attempt can
pass.** `Recovery.recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security` at the
miniature of `RecoveryRomFullWorkMini.lean`, with `romFailProb < 1`, a view of the simulator with
searches on some randomness, and the bound on the probability that it returns none. Every hypothesis
is proved here but `Dl`, `hsat` and the query budgets. It is a consistency check of the hypotheses.
What is degenerate: the sizes are not those of Recovery, both positions of each level are opened,
the binding points are constants, and the six searches are not at the sites of the Rust. -/
theorem nv_rom_full_work_plain_rust_run_successOnly_finite_security
    (Dl : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {x w : F128}
    (hsat : TablesMini.Sat k dual x w)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    NvWorkPlainStatement (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x w paths₁ paths₂ c q₁ q₃
      pre post := by
  obtain ⟨c₁, c₂, c₃⟩ := nv_coinCount (Fp := Fp) (Fq2 := Fq2)
  obtain ⟨s₁, s₂, s₃⟩ :=
    RecoveryRomMini.miniWorkChains_searchBlocks ((nvReading 11).nh + (ℰ).np + 13) 5 12
      (nv_n₁_le (Fp := Fp) (Fq2 := Fq2)) (by decide) (by decide)
  obtain ⟨h₁, h₂, h₃⟩ := nv_stage_sums ((nvReading 11).nh + (ℰ).np)
  have hn : (nvReading 11).nh + (ℰ).np ≤ 2 ^ 32 := by
    simp only [Decoder.np, rustDecoder, nvReading]
    decide
  refine ⟨nv_romFailProb_lt_one k basis dual rho x,
    exists_nv_workSimView₃_isSome k basis dual rho x,
    (recovery_work_sim_fail_prob_le (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer _ _ _ (ℒ).st₁.steps
      (ℒ).st₂.steps (ℒ).st₃.steps _ (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) (2 ^ 14) (2 ^ 6)
      (2 ^ 6) x c₁ c₂ c₃ s₁ s₂ s₃).trans
      (add_le_add le_rfl (RecoveryRomMini.miniWorkChains_overflow_le _ _ _)),
    recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security (P := 𝒫)
      (nvReading 11) (fun _ => 0) Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le Why 𝒟
      (nvPiv 11) paths₁ paths₂ nvSer nvSer ℒ (RecoveryRomMini.miniWorkChains_valid _ _ _) 𝒞 ℬ
      (TablesMini.Sat k dual)
      (TablesMini.tableFacts k basis dual rho Dl RecoveryRomMini.romHeader _)
      (nvReading_hall 11) (by decide) (fun _ => (by decide : (0 : ℕ) < 2 ^ 64))
      (fun _ => (by decide : (0 : ℕ) < 2 ^ 64)) (nv_groupWidth_le 11) (2 ^ 14) (2 ^ 6) (2 ^ 6)
      ?_ ?_ ?_ hsat c hpre hpost⟩
  · rw [h₁, UInt64.size]; omega
  · rw [h₂]; decide
  · rw [h₃]; decide

end Instance

end NovelCheckMini

namespace PallasNvMini

open PQZcash.Fields Schedule Checks LayoutS Disclosures Interactive CompactS Recovery
  RustDecoder NovelCheckMini

attribute [local instance] PallasMini.fact_prime

section Instance

variable {Why : Type} (basis : Fin 128 → F128) (g : F128ˣ) (dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (PallasRunMini.compiled (Hd := Bool) (Pins := PmPins) basis g dual rho)

local notation "𝔄" => (PallasRunMini.pallas (Hd := Bool) (Pins := PmPins) basis)

local notation "𝒮" => (PallasRunMini.source (Hd := Bool) (Pins := PmPins) basis g)

local notation "ℋ" => (Bridge.rows 𝒫 (Pallas.bridge 𝒫 𝔄))

local notation "ℰ" => (rustDecoder (Fp := PallasRunMini.F) (Fq2 := Fp64.Fq2) pmReading
  (fun _ => 0) Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le PallasRunMini.profile)

local notation "𝒦" => (rustCode (Hd := Bool) (G := nvG 45) Novel.beta128 8 1 1 4 4
  nv_queries_le nv_queries_le)

local notation "𝒟" => (nvDataLayout PallasRunMini.profile 166 45 pm_dataWords_le)

local notation "ℒ" =>
  (RecoveryRomMini.miniWorkChains (HeaderReading.nh pmReading + Decoder.np ℰ + 13) 5 12)

variable {Aux γ : Type}

/-- The statement of the instance with searches and no shadow blocks in the state of the prover: the
state of `workProver₃` is drawn from the draws of the step list and the pads alone. One simulated
attempt without searches keeps nothing with probability less than `1`; the simulator with searches
`workSimView₃` returns a view on some randomness; and the game `fsOpenSeededGame` of `workProver₃`
for the rows of the bridge is within `blake2sSaltSeedBound + blake2sOpenWorkBound` of the simulated
game, the conclusion of
`Recovery.recovery_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`. -/
def PmWorkPlainStatement (Why : Type) (x : Unit) (w : Fin 8 × Fin 8)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    (q₁ q₃ : Blake2sOracle → ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : Prop :=
  romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) x < 1 ∧
  (∃ ρ, (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) pmSer pmSer
      (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4) (stage₃ (nvG 45) 4 4)
      (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads pmReading (fun _ => (0 : Fp64.Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le PallasRunMini.profile))
      (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6) x ρ).isSome =
        true) ∧
  EventClose
    (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
      (twoSeedInput (saltBlocks 1)) (saltBlocks 1 + saltBlocks 1) (blake2sSaltExpand 1 1)
      (workProver₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) 𝒮 (ℋ).committed ((ℋ).model 𝒫)
        PallasRunMini.Sat (ℒ).rules paths₁ paths₂ pmSer pmSer 𝒦
        (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4)
        (stage₃ (nvG 45) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps x w)
      (weaveRules (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        (sqRules₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) 𝒮 (ℋ).committed ((ℋ).model 𝒫)
          PallasRunMini.Sat (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4)
          (stage₃ (nvG 45) 4 4) x w (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1))
        (2 ^ 14) (2 ^ 6) (2 ^ 6)) c
      ((prodLaw (tapes (ℰ).laws (schedule PallasRunMini.profile)).prover
        (uniform ((nvS 45).PadIdx → F128))).map fun ω => ((ω, default), default, default))
      (workGood (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum (stage₂ (nvG 45) 4).sum
        (stage₃ (nvG 45) 4 4).sum (2 ^ 14) (2 ^ 6) (2 ^ 6) (romGood₃ 1 1)) pre post)
    (fsOpenRunGame (blake2sLayoutFormat₃ ((ℒ).rules.layout 1 1) paths₁ paths₂) c
      (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) pmSer pmSer
        (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4)
        (stage₃ (nvG 45) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
        (wideSlices (P := 𝒫) ℰ Why 𝒟
          (rustCode_reads pmReading (fun _ => (0 : Fp64.Fq2)) Novel.beta128 8 1 1 4 4
            nv_queries_le nv_queries_le PallasRunMini.profile))
        (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6) x) pre post)
    (blake2sSaltSeedBound 1 1 c q₁ q₃ +
      blake2sOpenWorkBound 1 1 ((stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum + 2 ^ 14)
        ((stage₂ (nvG 45) 4).sum + 2 ^ 6) ((stage₃ (nvG 45) 4 4).sum + 2 ^ 6) c q₁ q₃ 0)

set_option maxRecDepth 4096 in
/-- **The endpoint with proofs of work, the Pallas side modelled and no shadow blocks, at an
instance on which an attempt can pass.**
`Recovery.recovery_pallas_rom_full_work_plain_rust_run_successOnly_finite_security` at the instance
of `RecoveryRomFullWorkPallasMini.lean`, for a trace-dual basis `Dl` and a pair of
`PallasRunMini.Sat`, with every hypothesis proved but the query budgets of the observer. It is a
consistency check of the hypotheses. What is degenerate: the binary circuit has no gate, the basis
is not computed, the sizes are not those of Recovery, both positions of each level are opened, the
binding points do not depend on the header, and the six searches are not at the sites of the Rust.
-/
theorem pm_rom_full_work_plain_rust_run_successOnly_finite_security
    (Dl : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {x : Unit}
    {w : Fin 8 × Fin 8} (hsat : PallasRunMini.Sat x w)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    PmWorkPlainStatement basis g dual rho Why x w paths₁ paths₂ c q₁ q₃ pre post :=
  have T := PallasRunMini.built (Hd := Bool) (Pins := PmPins) basis g dual rho Dl
  ⟨pm_romFailProb_lt_one basis g dual rho x, exists_pm_workSimView₃_isSome basis g dual rho x,
    recovery_pallas_rom_full_work_plain_rust_run_successOnly_finite_security (P := 𝒫)
      (Src := 𝒮)
      (Satisfies := PallasRunMini.Sat) pmReading (fun _ => 0) Novel.beta128 8 1 1 4 4
      nv_queries_le nv_queries_le Why 𝒟 (nvPiv 45) paths₁ paths₂ pmSer pmSer 𝔄
      (PallasRunMini.forest g) ℒ PallasRunMini.batched
      (le_of_eq PallasRunMini.padTotal_eq) T.facts T.bridge_public
      (PallasRunMini.pallas_public basis) T.leaves T.root T.shape T.sized
      (RecoveryRomMini.miniWorkChains_valid _ _ _) pmReading_hall (show 0 < 2 by decide)
      (fun _ => (by decide : (0 : ℕ) < 2 ^ 64)) (fun _ => (by decide : (0 : ℕ) < 2 ^ 64))
      (nv_groupWidth_le 45) T.forest T.bridge T.pallas T.quotient
      (fun x w _ => PallasRunMini.gateRel basis g dual rho x w)
      (PallasRunMini.relation basis g dual rho Dl) (2 ^ 14) (2 ^ 6) (2 ^ 6) pm_sizes.1
      pm_sizes.2.1 pm_sizes.2.2 hsat c hpre hpost⟩

end Instance

end PallasNvMini

end PQZcash.Hinoki.ZK

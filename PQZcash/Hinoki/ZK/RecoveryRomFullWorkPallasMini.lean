module

public import PQZcash.Hinoki.ZK.RecoveryRomFullPallasMini
public import PQZcash.Hinoki.ZK.RecoveryRomFullWorkPallas
public import PQZcash.Hinoki.ZK.RecoveryRomFullWorkMini

@[expose] public section

/-!
# The assembled endpoint with proofs of work and the Pallas side modelled is not vacuous

`RecoveryRomWorkPlain.lean` has the assembled random-oracle endpoint with searches for the rows of a
bridge with the model of the Pallas side, with the decoder of the opening in the slot order of the
Rust. This file takes the instance of `RecoveryRomFullPallasMini.lean` and the layout
`miniWorkChains` with six searches, and shows that the simulator with searches returns a view on
some randomness. `RecoveryRomWorkPlainMini.lean` applies the endpoint there. It is a consistency
check of the hypotheses. The sizes are not those of Recovery.

## Results

* `pm_stage_sums`, `pm_coinCount`: the squeezes of the three stages of the instance, and the
  schedules of the layout that have them.
* `exists_pm_workSimView₃_isSome`: the simulator with searches returns a view on some
  randomness.

## What is degenerate

What `RecoveryRomFullPallasMini.lean` lists: the binary circuit has no gate; the basis is not
computed; both positions of each level are opened; the binding points do not depend on the
header; and no value of the probability that an attempt passes is proved. And for the
searches, what `RecoveryRomFullWorkMini.lean` lists: there are six, with the caps
`2 ^ bits * 8` of the model, at sites that are not those of the Rust.
-/

namespace PQZcash.Hinoki.ZK.PallasNvMini

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields Schedule Checks LayoutS
  Disclosures Interactive CompactS Recovery RustDecoder NovelCheckMini
open scoped ENNReal

attribute [local instance] PallasMini.fact_prime

/-- The numbers of squeezes of the three stages of the instance: `n + 17`, `5` and `12`. -/
theorem pm_stage_sums (n : ℕ) :
    (stage₁ (nvG 45) 4 4 n).sum = n + 17 ∧ (stage₂ (nvG 45) 4).sum = 5 ∧
      (stage₃ (nvG 45) 4 4).sum = 12 := by
  refine ⟨?_, by decide, by decide⟩
  rw [stage₁, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  exact congrArg _ (by decide)

section Instance

variable {Why : Type} (basis : Fin 128 → F128) (g : F128ˣ) (dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (PallasRunMini.compiled (Hd := Bool) (Pins := PmPins) basis g dual rho)

local notation "ℰ" => (rustDecoder (Fp := PallasRunMini.F) (Fq2 := Fp64.Fq2) pmReading
  (fun _ => 0) Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le PallasRunMini.profile)

local notation "𝒟" => (nvDataLayout PallasRunMini.profile 166 45 pm_dataWords_le)

local notation "ℒ" =>
  (RecoveryRomMini.miniWorkChains (HeaderReading.nh pmReading + Decoder.np ℰ + 13) 5 12)

variable {Aux γ : Type}

/-- The schedule of each stage of the layout of the instance has one `coin` round for each
squeeze of the stage. -/
theorem pm_coinCount :
    coinCount (ℒ).st₁.steps = (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum ∧
      coinCount (ℒ).st₂.steps = (stage₂ (nvG 45) 4).sum ∧
      coinCount (ℒ).st₃.steps = (stage₃ (nvG 45) 4 4).sum := by
  obtain ⟨h₁, h₂, h₃⟩ := pm_stage_sums (pmReading.nh + (ℰ).np)
  obtain ⟨c₁, c₂, c₃⟩ :=
    RecoveryRomMini.miniWorkChains_coinCount (pmReading.nh + (ℰ).np + 13) 5 12
  exact ⟨c₁.trans h₁.symm, c₂.trans h₂.symm, c₃.trans h₃.symm⟩

set_option maxRecDepth 8192 in
/-- The opening chain of the first stage of the instance has at most `4041` squeezes. -/
theorem pm_n₁_le : pmReading.nh + (ℰ).np + 13 ≤ 4041 := by
  simp only [Decoder.np, rustDecoder, pmReading]
  decide

set_option maxRecDepth 8192 in
/-- A stage of the instance, with the blocks of its searches, has at most `2 ^ 64` blocks. -/
theorem pm_sizes :
    (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum + 2 ^ 14 ≤ UInt64.size ∧
      (stage₂ (nvG 45) 4).sum + 2 ^ 6 ≤ UInt64.size ∧
      (stage₃ (nvG 45) 4 4).sum + 2 ^ 6 ≤ UInt64.size := by
  obtain ⟨h₁, h₂, h₃⟩ := pm_stage_sums (pmReading.nh + (ℰ).np)
  have hn : pmReading.nh + (ℰ).np ≤ 2 ^ 32 := by
    simp only [Decoder.np, rustDecoder, pmReading]
    decide
  rw [h₁, h₂, h₃]
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add_right hn 17) (2 ^ 14)).trans (by decide),
    by decide, by decide⟩

/-- **The simulator with searches of the instance returns a view on some randomness.**
`sqSimView₃` returns a view on some randomness (`exists_pm_sqSimView₃_isSome`), and for that
view the tapes of the searches leave no woven view with probability at most `6 / 2 ^ 8`.
Neither the randomness nor the tapes are exhibited. -/
theorem exists_pm_workSimView₃_isSome (x : Unit) :
    ∃ ρ, (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) pmSer pmSer
      (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4) (stage₃ (nvG 45) 4 4)
      (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads pmReading (fun _ => (0 : Fp64.Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le PallasRunMini.profile))
      (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6) x ρ).isSome =
        true := by
  obtain ⟨ρ, hρ⟩ := exists_pm_sqSimView₃_isSome (Why := Why) basis g dual rho x
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hρ
  obtain ⟨c₁, c₂, c₃⟩ := pm_coinCount
  obtain ⟨s₁, s₂, s₃⟩ :=
    RecoveryRomMini.miniWorkChains_searchBlocks (pmReading.nh + (ℰ).np + 13) 5 12 pm_n₁_le
      (by decide) (by decide)
  obtain ⟨u, hu⟩ := exists_ne_none_of_prob_lt_one _ _
    ((weaveView_none_prob_le (h₁ := 1) (h₂ := 1) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      c₁ c₂ c₃ (2 ^ 14) (2 ^ 6) (2 ^ 6) s₁ s₂ s₃ v).trans_lt
      (RecoveryRomMini.miniWorkChains_overflow_lt_one _ _ _))
  refine ⟨(ρ, u), ?_⟩
  unfold workSimView₃ workSimViewChk₃ weaveSim
  unfold sqSimView₃ at hv
  rw [hv, Option.bind_some]
  exact Option.isSome_iff_ne_none.mpr hu

end Instance

end PQZcash.Hinoki.ZK.PallasNvMini

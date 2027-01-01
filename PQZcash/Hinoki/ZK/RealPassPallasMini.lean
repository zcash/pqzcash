module

public import PQZcash.Hinoki.ZK.RealPassMini
public import PQZcash.Hinoki.ZK.GateData
public import PQZcash.Hinoki.ZK.PallasRunMini
public import PQZcash.Hinoki.ZK.TablesMini
public import PQZcash.Hinoki.ZK.RecoveryRomFullPallasMini

@[expose] public section

/-!
# An attempt passes with positive probability, at the instance with the Pallas side modelled

`RealPassWork.lean` proves that the real game with proofs of work hands a proof to the observer at
the instance with the Pallas side modelled, whose binary circuit has no gate. This file has the
bounds that it uses: how often one simulated attempt keeps something, without the searches. The
values are not those of Recovery.

## Results

* `pm_good_prob_ge`: the public check passes with probability at least `1 / 2`.
* `pm_romFailProb_add_le_one`: one simulated attempt keeps something with probability at
  least `(1 / 2) ^ 17`. The schedule has `16` products with a sacrifice.

## What is degenerate

The bound `(1 / 2) ^ 17` is not the passing probability of an attempt: the factor `1 / 2` for each
product with a sacrifice is the bound that holds for every finite field, and the base field of the
instance has seven elements, so a Pallas challenge is zero with probability about `1 / 7`. What else
is degenerate is listed at
`PallasNvMini.pm_rom_full_work_plain_rust_run_successOnly_finite_security`.
-/

namespace PQZcash.Hinoki.ZK.PallasNvMini

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields Schedule Checks LayoutS
  Disclosures Interactive CompactS Recovery RustDecoder NovelCheckMini RealPass
open MeasureTheory
open scoped ENNReal

attribute [local instance] PallasMini.fact_prime

section Instance

variable {Why : Type} (basis : Fin 128 → F128) (g : F128ˣ) (dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (PallasRunMini.compiled (Hd := Bool) (Pins := PmPins) basis g dual rho)

local notation "𝔄" => (PallasRunMini.pallas (Hd := Bool) (Pins := PmPins) basis)

local notation "ℋ" => (Bridge.rows 𝒫 (Pallas.bridge 𝒫 𝔄))

local notation "ℰ" => (rustDecoder (Fp := PallasRunMini.F) (Fq2 := Fp64.Fq2) pmReading
  (fun _ => 0) Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le PallasRunMini.profile)

local notation "𝒟" => (nvDataLayout PallasRunMini.profile 166 45 pm_dataWords_le)

variable {Aux γ : Type}

/-- **The check `Decoder.good` of the instance passes with probability at least `1 / 2`**
over uniform wide challenges, for every header, all pins and every public state of the step
list. It is `nv_rust_goodCheckPruned_fail_le` for the weights of the public state. -/
theorem pm_good_prob_ge (hd : Bool) (h : Fin (nvG 45).pins → F128)
    (pub : Pub (sorts PallasRunMini.F Fp64.Fq2) (kind PallasRunMini.profile) Unit Bool
      (Fin (nvG 45).pins → F128)) :
    1 / 2 ≤ (uniform (Fin (nvG 45).groups → Fin 8 → Block)).toOuterMeasure
      {oc | Decoder.good (Why := Why) (P := 𝒫) ℰ 𝒟 hd h (hd, pub, oc) = true} := by
  refine half_le_of_compl_le_half _ _ (le_trans (measure_mono fun oc hoc => ?_)
    (nv_rust_goodCheckPruned_fail_le (Fp := PallasRunMini.F) 45 pmReading (fun _ => (0 : Fp64.Fq2))
      (fun _ => rfl) (by decide) PallasRunMini.profile
      ((𝒟).extend ((replay (Why := Why) 𝒫 pmHeader).query pub)) hd))
  have hne : ¬ Decoder.good (Why := Why) (P := 𝒫) ℰ 𝒟 hd h (hd, pub, oc) = true := hoc
  rw [Decoder.good_eq_checkOf] at hne
  exact (not_and_or.mp hne).imp (fun hck => (Bool.not_eq_true _).mp hck) id

/-- The schedule of the instance has `16` products with a sacrifice. -/
theorem pm_sacrifice_count :
    (schedule PallasRunMini.profile).countP (sacrifice PallasRunMini.profile) = 16 := by
  decide +kernel

/-- **One simulated attempt of the instance keeps something with probability at least
`(1 / 2) ^ 17`**, for every statement: `(1 / 2) ^ 16 * (1 / 2) + romFailProb ≤ 1`. The pin
solve succeeds for every header, each of the `16` products with a sacrifice continues with
probability at least `1 / 2`, and the check passes with probability at least `1 / 2`. -/
theorem pm_romFailProb_add_le_one (x : Unit) :
    (1 / 2 : ℝ≥0∞) ^ 16 * (1 / 2) + romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) x ≤ 1 := by
  refine romFailProb_add_le_one (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) x
    (fun _ => nvSolve_isSome Novel.beta128 45 _ _ nvZ (fun i => nvZ i ^ 2 ^ (nvG 45).lanes₀)
      (fun _ _ => rfl) (fun _ => rfl) nvZ_ne) ?_
    fun _ h pub => pm_good_prob_ge basis g dual rho _ h pub
  rw [← pm_sacrifice_count]
  exact recovery_tapeContinues_prob_ge (P := 𝒫) ℰ Why rfl
    (rustDecoder_pallas_ne_zero pmReading (fun _ => 0) Novel.beta128 8 1 1 4 4
      nv_queries_le nv_queries_le PallasRunMini.profile)
    (rustDecoder_f128_ne_zero pmReading (fun _ => 0) Novel.beta128 8 1 1 4 4
      nv_queries_le nv_queries_le PallasRunMini.profile)

/-- **The simulator `sqSimView₃` of the instance returns `none` on a fraction `romFailProb`
of its randomness.** -/
theorem pm_sqSimView₃_none_prob (x : Unit) :
    ((uniform (SimRand (nvS 45) ℰ)).map
      (sqSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) pmSer pmSer
        (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4)
        (stage₃ (nvG 45) 4 4)
        (wideSlices (P := 𝒫) ℰ Why 𝒟
          (rustCode_reads pmReading (fun _ => (0 : Fp64.Fq2)) Novel.beta128 8 1 1 4 4
            nv_queries_le nv_queries_le PallasRunMini.profile))
        (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1) x)).toOuterMeasure {none} =
      romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) x :=
  (map_map_none_prob _ _ _ _).trans
    (simAttempt_none_prob (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) ((ℋ).model 𝒫) PallasRunMini.Sat x)

end Instance

end PQZcash.Hinoki.ZK.PallasNvMini

module

public import PQZcash.Hinoki.ZK.RecoveryRomFullRust
public import PQZcash.Hinoki.ZK.PallasRunMini

@[expose] public section

/-!
# A miniature with the Pallas side modelled and the decoder of the Rust

The random-oracle endpoints for the rows of a bridge with the model of the Pallas side are
conditional on public facts, on the layouts of the witness words and on the relation. This
file gives an instance in which one simulated interactive attempt keeps something with
positive probability, and in which the simulator function returns a view on some randomness.
The binary circuit of the instance has no gate. `RecoveryRomWorkPlainMini.lean` applies the
endpoint with proofs of work at this instance, and `RealPassWork.lean` proves that its real
game publishes a proof. It is a consistency check of the hypotheses. The sizes are not those
of Recovery.

## The instance

* Tables, Pallas side and relation: those of `PallasRunMini.lean`, over `ZMod 7` and
  `Fp64.Fq2`. The committed vector has 711 words.
* Geometry and placement: `NovelCheckMini.nvG 45` and `nvS 45`: three lanes at level 0 and
  one at level 1, final vectors of 57 words in eight cube blocks, four home blocks and
  forty-five block-pad blocks, two queries at each level, two pins. The 720 words of the
  block-pad blocks hold the committed vector (`pm_dataWords_le`). The geometry and the
  placement are those of `RecoveryRomRustPass.lean` with another number of block-pad blocks;
  nothing of them is copied.
* Decoder: `RustDecoder.rustDecoder` with wide challenges of eight blocks, trees of two columns,
  caps `4` of both loops of the positions, and the header reading `pmReading`: one header
  coin, a bit, and the constant binding points `nvZ`.
* Column code `RustDecoder.rustCode` and the empty encoding `pmSer`.

## Results

* `pm_romFailProb_lt_one`, `exists_pm_sqSimView₃_isSome`: one simulated interactive attempt
  keeps something with positive probability, and the simulator function returns a view on some
  randomness.

## What is degenerate

What `PallasRunMini.lean` and `RecoveryRomRustPass.lean` list: the binary circuit has no
gate; the basis is not computed; both positions of each level are opened; the binding points
do not depend on the header; the wide challenges on which the check passes are not exhibited;
and no value of the probability that an attempt passes is proved here
(`RealPassPallasMini.lean` has one).
-/

namespace PQZcash.Hinoki.ZK.PallasNvMini

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields Schedule Checks LayoutS
  Disclosures Interactive CompactS Recovery RustDecoder NovelCheckMini
open scoped ENNReal

attribute [local instance] PallasMini.fact_prime

/-- The header of the instance: the header coin, a bit. -/
def pmHeader (_ : Unit) (b : Bool) : Bool := b

/-- The header reading of the instance: one header coin, the bit of its block, and the
binding points `nvZ` for every header. -/
def pmReading : HeaderReading Unit Bool Bool pmHeader (nvG 45) where
  nh := 1
  decH f := RecoveryRomMini.bit (f 0)
  recH _ hd := hd
  recH_header _ _ := rfl
  z _ := nvZ

/-- Every header of the instance is the header of some block. -/
theorem pmReading_hall (x : Unit) (hd : Bool) :
    ∃ f : Fin pmReading.nh → Block, pmHeader x (pmReading.decH f) = hd := by
  cases hd
  · exact ⟨fun _ => RecoveryRomMini.zeroBlock, RecoveryRomMini.bit_zeroBlock⟩
  · exact ⟨fun _ => RecoveryRomMini.oneBlock, RecoveryRomMini.bit_oneBlock⟩

/-- The committed vector of the Pallas miniature fits `45` block-pad blocks: `711 ≤ 720`. -/
theorem pm_dataWords_le : dataWords PallasRunMini.profile 166 ≤ 16 * 45 := by decide

/-- The pins of the instance. -/
abbrev PmPins : Type := Fin (nvG 45).pins → F128

/-- The encoding of a message of the instance: no byte. -/
def pmSer (_ : RoundMsg PmPins (Chunk (sorts PallasRunMini.F Fp64.Fq2)) F128) : List UInt8 := []

section Instance

variable {Why : Type} (basis : Fin 128 → F128) (g : F128ˣ) (dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (PallasRunMini.compiled (Hd := Bool) (Pins := PmPins) basis g dual rho)

local notation "𝔄" => (PallasRunMini.pallas (Hd := Bool) (Pins := PmPins) basis)

local notation "ℋ" => (Bridge.rows 𝒫 (Pallas.bridge 𝒫 𝔄))

local notation "ℰ" => (rustDecoder (Fp := PallasRunMini.F) (Fq2 := Fp64.Fq2) pmReading
  (fun _ => 0) Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le PallasRunMini.profile)

local notation "𝒟" => (nvDataLayout PallasRunMini.profile 166 45 pm_dataWords_le)

variable {Aux γ : Type}

/-- **One simulated attempt of the instance keeps something with positive probability.** No
value of the probability is proved. -/
theorem pm_romFailProb_lt_one (x : Unit) :
    romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) x < 1 :=
  romFailProb_lt_one_of_ones (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) x rfl
    (rustDecoder_pallas_one _ _ _ _ _ _ _ _ _ _ _ 1) (rustDecoder_f128_one _ _ _ _ _ _ _ _ _ _ _ 1)
    (fun _ _ => RecoveryRomMini.oneBlock)
    (nvSolve_isSome Novel.beta128 45 _ _ nvZ (fun i => nvZ i ^ 2 ^ (nvG 45).lanes₀)
      (fun _ _ => rfl) (fun _ => rfl) nvZ_ne)
    fun pub => by
      obtain ⟨oc, hoc⟩ := exists_nv_goodCheckPruned_true (Fp := PallasRunMini.F) 45 pmReading
        (fun _ => (0 : Fp64.Fq2)) (fun _ => rfl) (by decide) PallasRunMini.profile
        ((𝒟).extend ((replay (Why := Why) 𝒫 pmHeader).query pub))
        _
      refine ⟨oc, ?_⟩
      rw [Decoder.good_eq_checkOf]
      exact hoc

/-- **The simulator of one attempt of the instance returns a view on some randomness.** -/
theorem exists_pm_sqSimView₃_isSome (x : Unit) :
    ∃ ρ, (sqSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) pmSer pmSer
      (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4) (stage₃ (nvG 45) 4 4)
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads pmReading (fun _ => (0 : Fp64.Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le PallasRunMini.profile))
      (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1) x ρ).isSome = true := by
  obtain ⟨ρ, hρ⟩ := exists_simAttempt_isSome_of_lt_one (P := 𝒫) ℰ Why 𝒟 (nvPiv 45)
    ((ℋ).model 𝒫) PallasRunMini.Sat x (pm_romFailProb_lt_one basis g dual rho x)
  refine ⟨ρ, ?_⟩
  unfold sqSimView₃ sqSimViewChk₃
  rw [Option.isSome_map, Option.isSome_map]
  exact hρ

end Instance

end PQZcash.Hinoki.ZK.PallasNvMini

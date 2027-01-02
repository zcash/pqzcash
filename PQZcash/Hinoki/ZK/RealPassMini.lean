module

public import PQZcash.Hinoki.ZK.RealPassAttempt
public import PQZcash.Hinoki.ZK.RecoveryRomFullRust

@[expose] public section

/-!
# An attempt of the miniature passes with positive probability

`RealPassWork.lean` proves that the real game with proofs of work hands a proof to the observer at
the miniature `nvG 11` with `TablesMini.profile`. This file has the bounds that it uses: how often
one simulated attempt keeps something, without the searches.

## Results

* `nv_good_prob_ge`: the public check `Decoder.good` of the miniature passes with probability
  at least `1 / 2` over the wide challenges, from every public state.
* `nv_romFailProb_add_le_one`: one simulated attempt keeps something with probability at
  least `(1 / 2) ^ 4`: the check passes with probability at least `1 / 2`, and each of the
  three products with a sacrifice of the schedule continues with probability at least `1 / 2`.

## What is degenerate

The bound `(1 / 2) ^ 4` is not the passing probability of an attempt. The factor `1 / 2` for a
product with a sacrifice holds for every finite field `Fp`; for a large field the true factor is
near `1`. The factor `1 / 2` for the check is `nv_rust_goodCheckPruned_fail_le`. The sizes are
not those of Recovery, and what else is degenerate is listed at
`NovelCheckMini.nv_rom_full_work_plain_rust_run_successOnly_finite_security`.
-/

namespace PQZcash.Hinoki.ZK

namespace RealPass

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

/-! ## Numbers -/

section Numbers

/-- `(1 / 2) ^ (n + 1) + (1 / 2) ^ (n + 1) = (1 / 2) ^ n` in the extended non-negative
reals. -/
theorem half_pow_add_half_pow (n : ℕ) :
    (1 / 2 : ℝ≥0∞) ^ (n + 1) + (1 / 2) ^ (n + 1) = (1 / 2) ^ n := by
  rw [pow_succ, ← mul_add, ENNReal.add_halves, mul_one]

/-- A natural number at most `2 ^ (256 - k)`, over `2 ^ 256`, is at most `(1 / 2) ^ k`. -/
theorem natCast_div_le_half_pow (n k : ℕ) (hk : k ≤ 256) (h : n ≤ 2 ^ (256 - k)) :
    (n : ℝ≥0∞) / 2 ^ 256 ≤ (1 / 2) ^ k := by
  have h2 : (2 : ℝ≥0∞) ^ 256 = 2 ^ k * 2 ^ (256 - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hk0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hkt : (2 : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [one_div, ← ENNReal.inv_pow, ENNReal.div_le_iff_le_mul
    (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    h2, ← mul_assoc, ENNReal.inv_mul_cancel hk0 hkt, one_mul]
  exact_mod_cast h

/-- **The bound of the endpoint over BLAKE2s for one attempt and an observer that asks
nothing**, with trees of height `1`: at most `(N₁ + N₂ + N₃ + 68) / 2 ^ 256`. -/
theorem blake2sOpenBound_one_le (N₁ N₂ N₃ : ℕ) :
    blake2sOpenBound 1 1 N₁ N₂ N₃ 1 (fun _ => 0) (fun _ => 0) 0 ≤
      ((N₁ + N₂ + N₃ + 68 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have hn0 : nodeGuess 1 0 = 1 / 2 ^ 512 := by simp [nodeGuess, rootGuessNum]
  have hn1 : nodeGuess 1 1 = 2 / 2 ^ 512 := by simp [nodeGuess, rootGuessNum]
  have hr0 : rootGuess 1 0 = 1 / 2 ^ 256 := by simp [rootGuess, rootGuessNum]
  have hinv : ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ (2 ^ 256)⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))
  have hch : Nat.choose 4 2 = 6 := by decide
  simp only [blake2sOpenBound, blake2sOpenFoot_node, blake2sOpenFoot_transcript,
    blake2sOpenFoot_leaf]
  generalize (2 : ℝ≥0∞) ^ 512 = E at hn0 hn1 hinv ⊢
  generalize (2 : ℝ≥0∞) ^ 256 = D at hr0 hinv ⊢
  norm_num [hn0, hn1, hr0, hch]
  simp only [div_eq_mul_inv]
  refine le_of_le_of_eq (b := 6 * D⁻¹ + 6 * D⁻¹ + (6 * D⁻¹ + 6 * D⁻¹ + (2 * D⁻¹ +
    ((N₁ : ℝ≥0∞) + N₂ + N₃) * D⁻¹ + (2 * (2 * D⁻¹) + 38 * D⁻¹)))) (by gcongr) (by ring)

/-- The bound of the derivation of the salts for one attempt and an observer that asks
nothing, with trees of height `1`: at most `2 / 2 ^ 256`. -/
theorem blake2sSaltSeedBound_one_le :
    blake2sSaltSeedBound 1 1 1 (fun _ => 0) (fun _ => 0) ≤ 2 / 2 ^ 256 := by
  simp only [blake2sSaltSeedBound]
  generalize (2 : ℝ≥0∞) ^ 256 = D
  norm_num
  rw [div_eq_mul_inv, two_mul]

/-- **From the passing probability of one simulated attempt to that of the real game.** Let
one simulated attempt keep something with probability at least `b + b` (`hpass`), let the
real game with one attempt publish with probability `P`, where `1 ≤ P + (s ^ 1 + ε)`
(`hgame`), and let `ε ≤ b`. Then `b ≤ P`. -/
theorem publish_prob_ge_of_pass {P s ε b : ℝ≥0∞} (hpass : b + b + s ≤ 1)
    (hgame : 1 ≤ P + (s ^ 1 + ε)) (hε : ε ≤ b) : b ≤ P := by
  have hs : s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hpass)
  have hb : b ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_self.trans le_self_add).trans hpass)
  have h1 : b + b + s ≤ P + b + s :=
    calc b + b + s ≤ 1 := hpass
      _ ≤ P + (s ^ 1 + ε) := hgame
      _ ≤ P + (s + b) := by rw [pow_one]; gcongr
      _ = P + b + s := by ring
  exact (ENNReal.add_le_add_iff_right hb).mp ((ENNReal.add_le_add_iff_right hs).mp h1)

end Numbers

end RealPass

namespace NovelCheckMini

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields LinearMap Module Fold Peel
  Level Disclosures LayoutS Schedule Checks Recovery CompactS RustDecoder NovelCoins GoodProb
  GoodCheck Novel NovelRows PositionsLoop BlockField RealPass
open MeasureTheory
open scoped ENNReal

/-! ## One simulated attempt of the miniature -/

section Instance

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why : Type}

variable (k : F128) (basis dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (TablesMini.compiled (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins) k basis dual rho)

local notation "ℬ" => (TablesMini.base (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins))

local notation "ℰ" => (rustDecoder (Fp := Fp) (Fq2 := Fq2) (nvReading 11) (fun _ => 0)
  Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le TablesMini.profile)

local notation "𝒟" => (nvDataLayout TablesMini.profile 1 11 nv_dataWords_le)

variable {Aux γ : Type}

omit [Fintype Fp] [Fintype Fq2] in
/-- **The check `Decoder.good` of the miniature passes with probability at least `1 / 2`**
over uniform wide challenges, for every header, all pins and every public state of the step
list. It is `nv_rust_goodCheckPruned_fail_le` for the weights of the public state. -/
theorem nv_good_prob_ge (hd : Bool) (h : Fin (nvG 11).pins → F128)
    (pub : Pub (sorts Fp Fq2) (kind TablesMini.profile) F128 Bool (Fin (nvG 11).pins → F128)) :
    1 / 2 ≤ (uniform (Fin (nvG 11).groups → Fin 8 → Block)).toOuterMeasure
      {oc | Decoder.good (Why := Why) (P := 𝒫) ℰ 𝒟 hd h (hd, pub, oc) = true} := by
  refine half_le_of_compl_le_half _ _ (le_trans (measure_mono fun oc hoc => ?_)
    (nv_rust_goodCheckPruned_fail_le (Fp := Fp) 11 (nvReading 11) (fun _ => (0 : Fq2))
      (fun _ => rfl) (by decide) TablesMini.profile
      ((𝒟).extend ((replay (Why := Why) 𝒫 RecoveryRomMini.romHeader).query pub)) hd))
  have hne : ¬ Decoder.good (Why := Why) (P := 𝒫) ℰ 𝒟 hd h (hd, pub, oc) = true := hoc
  rw [Decoder.good_eq_checkOf] at hne
  exact (not_and_or.mp hne).imp (fun hck => (Bool.not_eq_true _).mp hck) id

/-- The schedule of `TablesMini.profile` has three products with a sacrifice. -/
theorem nv_sacrifice_count :
    (schedule TablesMini.profile).countP (sacrifice TablesMini.profile) = 3 := by decide

/-- **One simulated attempt of the miniature keeps something with probability at least
`(1 / 2) ^ 4`**, for every statement: `(1 / 2) ^ 3 * (1 / 2) + romFailProb ≤ 1`. The pin
solve succeeds for every header, each of the three products with a sacrifice continues with
probability at least `1 / 2`, and the check passes with probability at least `1 / 2`. -/
theorem nv_romFailProb_add_le_one (x : F128) :
    (1 / 2 : ℝ≥0∞) ^ 3 * (1 / 2) + romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) x ≤ 1 := by
  refine romFailProb_add_le_one (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) x
    (fun _ => nvSolve_isSome Novel.beta128 11 _ _ nvZ (fun i => nvZ i ^ 2 ^ (nvG 11).lanes₀)
      (fun _ _ => rfl) (fun _ => rfl) nvZ_ne) ?_
    fun _ h pub => nv_good_prob_ge k basis dual rho _ h pub
  rw [← nv_sacrifice_count]
  exact recovery_tapeContinues_prob_ge (P := 𝒫) ℰ Why rfl
    (rustDecoder_pallas_ne_zero (nvReading 11) (fun _ => 0) Novel.beta128 8 1 1 4 4
      nv_queries_le nv_queries_le TablesMini.profile)
    (rustDecoder_f128_ne_zero (nvReading 11) (fun _ => 0) Novel.beta128 8 1 1 4 4
      nv_queries_le nv_queries_le TablesMini.profile)

/-- **The simulator `sqSimView₃` of the miniature returns `none` on a fraction `romFailProb`
of its randomness.** -/
theorem nv_sqSimView₃_none_prob (x : F128) :
    ((uniform (SimRand (nvS 11) ℰ)).map
      (sqSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
        (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
        (stage₃ (nvG 11) 4 4)
        (wideSlices (P := 𝒫) ℰ Why 𝒟
          (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
            nv_queries_le nv_queries_le TablesMini.profile))
        (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) x)).toOuterMeasure {none} =
      romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) x :=
  (map_map_none_prob _ _ _ _).trans
    (simAttempt_none_prob (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) ℬ (TablesMini.Sat k dual) x)

end Instance

end NovelCheckMini

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.Common.Check
public import PQZcash.Hinoki.Common.Fingerprints
public import PQZcash.Hinoki.Soundness.Composition.Limits.Prime

@[expose] public section

/-!
# Sampling the BitZ fingerprint moduli

Every prime passes the test. The proved count of primes in the interval
therefore bounds the chance of a retry, even if composites also pass.
Allowing for two earlier moduli, a fresh sample succeeds with probability
at least 1/50. The resulting factor 50 applies at any attempt limit.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition PQZcash.Hinoki.Composition.BitzTie
open Bitz.Fingerprint (divisorBound)
open scoped ENNReal NNRat

theorem retry_le (earlier : List ℕ) (hlen : earlier.length ≤ 2) :
    (uniform Block).toOuterMeasure (retry earlier) ≤ bound Limits.primeMiss := by
  have fin : (↑((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c =>
      c % 2 = 1 ∧ (earlier.contains c || !Bitz.isPrime c) = true) : Set ℕ).Finite :=
    Finset.finite_toSet _
  have card := (ncard_fin_le fin).trans_eq (Set.ncard_coe_finset _)
  have le := uniform_candidate_le (card.trans (Limits.card_notNew_le earlier hlen))
  rw [Limits.primeMiss, bound_div_natCast _ (by norm_num : (2 ^ 62 : ℕ) ≠ 0)]
  refine (MeasureTheory.measure_mono fun b hb => ?_).trans le
  have form := Limits.candidateOf_form (firstBytes 8 (by decide) b).toList
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ico]
  refine ⟨⟨form.1, candidateOfBlock_lt b⟩, form.2, ?_⟩
  change (earlier.contains (candidateOfBlock b) || !Bitz.isPrime (candidateOfBlock b)) = true
  simp only [retry, Set.mem_ofPred_eq] at hb
  cases e : earlier.contains (candidateOfBlock b) <;>
    cases f : Bitz.isPrime (candidateOfBlock b) <;> first | rfl | exact (hb (by rw [e, f]; rfl)).elim

theorem retry_cost (earlier : List ℕ) (hlen : earlier.length ≤ 2) :
    1 + (uniform Block).toOuterMeasure (retry earlier) * 50 ≤ 50 := by
  have num : (1 : ℚ≥0) + Limits.primeMiss * 50 ≤ 50 := by
    norm_num [Limits.primeMiss]
    rw [div_le_iff₀ (by norm_num)]
    norm_num
  have le := bound_mono num
  rw [bound_add, bound_mul] at le
  have h1 : bound 1 = 1 := by simp [bound]
  have h50 : bound 50 = 50 := by simp [bound]
  rw [h1, h50] at le
  exact (add_le_add_right (mul_le_mul_left (retry_le earlier hlen) _) _).trans le

/-- The allowed set is fixed before sampling. Its size bounds the chance
of every new sample irrespective of which candidates were taken earlier. -/
theorem samples_le (accept : ℕ → Bool) (attempts : ℕ)
    (few : {p : Fin (2 ^ 64) | accept p.val = true}.ncard ≤ divisorBound) :
    ∀ count (found : List ℕ) (t : Transcript), t.Valid → count + found.length ≤ 3 →
    chance (primesTest accept attempts count found t) [] ≤
      (50 * ((divisorBound : ℝ≥0∞) / (2 ^ 62 : ℕ))) ^ count
  | 0, _, _, _, _ => by rw [primesTest, chance_pure]; simp
  | count + 1, found, t, ht, len => by
    rw [pow_succ', mul_assoc]
    refine chance_primeTest_cost (fun _ => 50) (fun _ => retry_cost found (by omega))
      few (fun c t' y hy => ?_) (fun b t' _ valid => ?_) attempts t ht
    · by_cases hc : accept c = true
      · rw [ite_eq_left hc] at hy
        exact later_of_reaches_primesTest accept attempts count _ t' y hy
      · rw [ite_eq_right hc] at hy
        exact absurd hy (not_reaches_pure _ _)
    · by_cases hc : accept (candidateOfBlock b) = true
      · rw [ite_eq_left hc, ite_eq_left (show candidateFin b ∈
          {p : Fin (2 ^ 64) | accept p.val = true} from hc)]
        exact samples_le accept attempts few count _ t' valid (by simp; omega)
      · rw [ite_eq_right hc, chance_pure]
        simp

theorem fingerprint_error :
    (50 * ((divisorBound : ℝ≥0∞) / (2 ^ 62 : ℕ))) ^ 3 = bound fingerprintTerm.error := by
  have e : fingerprintTerm.error =
      (((50 : ℕ) : ℚ≥0) * ((divisorBound : ℚ≥0) / (2 ^ 62 : ℕ))) ^ 3 := by
    norm_num [Term.error, fingerprintTerm, mul_pow, div_pow, mul_div_assoc]
  rw [e, Limits.bound_pow, bound_mul, bound_natCast,
    bound_div_natCast _ (by norm_num : (2 ^ 62 : ℕ) ≠ 0)]
  norm_num

open Classical in
noncomputable def targets (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)
    (before : blake3.Log) (s : Transcript) (p : ℕ) : Bool :=
  decide (s.context = .fp64Reduction ∧ target (Bitz.Bridge.residual (reading before s).bit
    (Bitz.pallasBridge layout (reading before s).inputs) layout.quotientStart
    (bridgeQuotientOf s)) p)

noncomputable def fingerprintWay (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) : Way :=
  ⟨PrimesHit (targets layout reading) Bitz.primeAttempts, fingerprintTerm⟩

theorem fingerprintWay_stage (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) :
    (fingerprintWay layout reading).OfStage .fp64Reduction := by
  refine primesHit_charged_of_chance ?_
  intro before t x ht later
  by_cases ctx : t.context = .fp64Reduction
  · obtain ⟨more, -, rfl⟩ := later
    have stage := stageOf_sampleQuery (s := ⟨t.context, t.history ++ more⟩)
      (by change t.context ≠ _; rw [ctx]; decide)
      (by change t.context ≠ _; rw [ctx]; decide) before 8
    rw [stageCharge_of_stageOf (stage.trans (congrArg some ctx))]
    change _ ≤ bound fingerprintTerm.error
    rw [← fingerprint_error]
    refine samples_le _ _ ?_ 3 [] t ht (by decide)
    simp only [targets, decide_eq_true_eq, ctx, true_and]
    exact target_count _
  · refine (chance_primesTest_le _ _ 3 [] 0 _ ht ?_).trans ?_
    · simp [targets, ctx]
    · simp [primesBound]

theorem fingerprintWay_le (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)
    {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (fingerprintWay layout reading).Bad y.2} ≤
      bound ((∑ i, q i : ℕ) * fingerprintTerm.error) := by
  exact (fingerprintWay_stage layout reading).le hq

end PQZcash.Hinoki.Common

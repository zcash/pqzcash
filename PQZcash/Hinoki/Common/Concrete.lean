module

public import PQZcash.Hinoki.Common.EndToEnd
public import PQZcash.Hinoki.Soundness.Bound.Quotient

@[expose] public section

/-!
# A computable S1 soundness check for a budget of 2^64 queries

For each class count units of 2^-128, rounding up by at most one unit.
This lets short examples use their actual row-query costs. Charge each
unit for at most three queries per original query, and reserve an extra
unit per original query for all 36 digest events together.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition
open scoped NNRat ENNReal

theorem units_le (c : Class) (h : c.term.space ≠ 0) :
    (c.count : ℚ≥0) * c.term.error ≤ (units c : ℚ≥0) / 2 ^ 128 := by
  have hd := Nat.pos_of_ne_zero (Term.denominator_ne_zero h)
  have hmul : c.count * c.term.set * 2 ^ 128 ≤ units c * c.term.denominator :=
    (Nat.div_lt_iff_lt_mul hd |>.mp (Nat.lt_succ_self _)).le
  change (c.count : ℚ≥0) * ((c.term.set : ℚ≥0) / c.term.denominator) ≤ _
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hmul

theorem sum_units_le {cs : List Class} (h : Class.Proper cs) :
    Class.sumError cs ≤ ((cs.map units).sum : ℚ≥0) / 2 ^ 128 := by
  rw [Class.sumError, Class.sum_error_terms]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (units_le c (h _ List.mem_cons_self))
      (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem budget_le {cs : List Class} {n bits : ℕ}
    (hn : n ≤ 3 * 2 ^ 64) (hs : Class.Proper cs) (hb : bits ≤ 64)
    (hc : 3 * (cs.map units).sum + 1 ≤ 2 ^ (64 - bits)) :
    epsilon n (Class.terms cs) 36 ≤ 1 / 2 ^ bits := by
  let u : ℕ := (cs.map units).sum
  have hq : (n : ℚ≥0) ≤ 3 * 2 ^ 64 := by exact_mod_cast hn
  have hu : (3 : ℚ≥0) * u + 1 ≤ 2 ^ (64 - bits) := by exact_mod_cast hc
  have pair : (36 : ℚ≥0) * pairError n ≤ 2 ^ 64 / 2 ^ 128 := by
    refine (mul_le_mul_of_nonneg_left (pairError_le hn) (by positivity)).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)) (by positivity)) ?_
    norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  unfold epsilon
  rw [Nat.cast_ofNat]
  refine le_trans (add_le_add (mul_le_mul hq (sum_units_le hs) (by positivity)
    (by positivity)) pair) ?_
  calc
    _ = ((3 : ℚ≥0) * u + 1) * 2 ^ 64 / 2 ^ 128 := by unfold u; ring
    _ ≤ 2 ^ (64 - bits) * 2 ^ 64 / 2 ^ 128 := by gcongr
    _ = 1 / 2 ^ bits := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem verifier_error_bound {params : Parameters} {c : Counts} {bits : ℕ}
    {q : Blake3Oracle → ℕ} (hc : checkBudget c params.schedule bits = true)
    (hq : (∑ i, q i) ≤ 2 ^ 64) :
    verifierError c params q ≤ bound (1 / 2 ^ bits) := by
  obtain ⟨_, h⟩ := Bool.and_eq_true _ _ |>.mp hc
  obtain ⟨hs, hb, limit⟩ := of_decide_eq_true h
  let n := (∑ i, q i) + 2 * q .transcript
  have ht : q .transcript ≤ ∑ i, q i :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ _)
  have hn : n ≤ 3 * 2 ^ 64 := by unfold n; omega
  refine le_trans (le_of_eq ?_) (bound_mono (budget_le hn hs hb limit))
  rw [verifierError, openingError, ← bound_add]
  congr 1
  rw [stageError, classes, Class.terms_append]
  unfold epsilon
  rw [List.map_append, List.sum_append]
  simp only [Nat.cast_ofNat]
  unfold n
  ring

variable {key : Key} {A : Adversary} {bits : ℕ} {q : Blake3Oracle → ℕ}

theorem extract_budget_prob_le (hc : checkKey key bits = true)
    (hq : (game key A).QueryBound q)
    (budget : (∑ i, q i) ≤ 2 ^ 64) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      bound (1 / 2 ^ bits) := by
  unfold checkKey at hc
  split at hc
  · rename_i params layout setup hp hl hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hd, hk⟩, hr⟩, hc⟩ := hc
    have hw : params.schedule.workFits = true := (Bool.and_eq_true _ _ |>.mp hc).1
    exact (extract_prob_le ⟨layout, setup, _, hl, hs⟩ hp hd hk hr hw hq).trans
      (verifier_error_bound hc budget)
  · cases hc

theorem soundness_budget_prob_le (hc : checkKey key bits = true)
    (hq : (game key A).QueryBound q)
    (budget : (∑ i, q i) ≤ 2 ^ 64) :
    ((game key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ bits) := by
  refine le_trans (MeasureTheory.measure_mono ?_) (extract_budget_prob_le hc hq budget)
  rintro y ⟨yes, no⟩
  exact ⟨yes, fun ⟨msg, _, sat⟩ => no ⟨msg, sat⟩⟩

-- The axiom census cannot detect an added premise. Check that both
-- conclusions follow from the key check and the query budget alone.
example (hc : checkKey key bits = true) (hq : (game key A).QueryBound q)
    (budget : (∑ i, q i) ≤ 2 ^ 64) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      bound (1 / 2 ^ bits) ∧
    ((game key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ bits) :=
  ⟨extract_budget_prob_le hc hq budget, soundness_budget_prob_le hc hq budget⟩

/-- Check the numerical part independently of parsing an exported key.
The Rust comparison also calls `checkKey` on each loaded key. -/
def checkFixtureCounts (words equations rounds degree products factors : ℕ)
    (binary : Option BinaryCounts) (bits : ℕ) : Bool :=
  match schedule? 13 words #v[0xed, 18, 4, 0x76, 3, 0x38] with
  | none => false
  | some s =>
    checkBudget ⟨equations, rounds, degree * 2^129, products, factors, ⟨16, 4⟩, binary, s.policy⟩ s bits

theorem product_gate_error_bound : checkFixtureCounts 857 3 0 2 1 2 none 48 = true := by
  decide +kernel

theorem binary_circuit_error_bound : checkFixtureCounts 1384 257 8 2 1 2 (some ⟨8, 8, true⟩) 50 = true := by
  decide +kernel

theorem indexed_lookup_error_bound : checkFixtureCounts 1038 226 8 3 5 8 none 48 = true := by
  decide +kernel

end PQZcash.Hinoki.Common

module

public import PQZcash.Hinoki.Common.EndToEnd
public import PQZcash.Hinoki.Soundness.Bound.Quotient

@[expose] public section

/-!
# A computable S1 soundness check for any total query budget

For each class count units of 2^-128, rounding up by at most one unit.
This lets short examples use their actual row-query costs. Account for
the 36 digest events separately since they grow quadratically in the
query budget. Round to whole bits only after adding both contributions.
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

theorem budget_le {cs : List Class} {n bits queries : ℕ}
    (hn : n ≤ 3 * queries) (hs : Class.Proper cs)
    (hc : arity (budgetNumerator queries (cs.map units).sum) + bits ≤ 256) :
    epsilon n (Class.terms cs) 36 ≤ 1 / 2 ^ bits := by
  let u : ℕ := (cs.map units).sum
  let b := budgetNumerator queries u
  have pair : pairError n ≤ pairError (3 * queries) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hn)) (by positivity)
  have limit : b * 2 ^ bits ≤ 2 ^ 256 := by
    refine (Nat.mul_le_mul_right _ (le_two_pow_arity b)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hc
  calc
    _ ≤ ((3 * queries : ℕ) : ℚ≥0) * (u / 2 ^ 128) + (36 : ℕ) * pairError (3 * queries) :=
      add_le_add (mul_le_mul (Nat.cast_le.mpr hn) (sum_units_le hs) (by positivity)
        (by positivity)) (mul_le_mul_of_nonneg_left pair (by positivity))
    _ = (b : ℚ≥0) / 2 ^ 256 := by
      unfold b budgetNumerator pairError
      dsimp only
      rw [← Nat.choose_two_right]
      push_cast
      ring
    _ ≤ 1 / 2 ^ bits := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast limit

theorem checkBudget_iff {c : Counts} {s : Schedule} {bits queries : ℕ} :
    checkBudget c s bits queries = true ↔
      s.workFits = true ∧ Class.Proper (classes c s) ∧
      arity (budgetNumerator queries ((classes c s).map units).sum) + bits ≤ 256 := by
  unfold checkBudget budgetBits?
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hw, hs, hk⟩ := h
    simp only [Option.any_some, decide_eq_true_eq, hw, hs, true_and]
    omega
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Option.any_none, Bool.false_eq_true, false_iff]
    exact fun ⟨hw, hs, hlt⟩ => h ⟨hw, hs, by omega⟩

/-- A certificate at a given query limit also works at every smaller limit. -/
theorem checkKey_of_le {key : Key} {bits lo hi : ℕ} (h : lo ≤ hi)
    (hc : checkKey key bits hi = true) : checkKey key bits lo = true := by
  have ha (u) : arity (budgetNumerator lo u) ≤ arity (budgetNumerator hi u) := by
    apply Nat.size_le_size
    dsimp only [budgetNumerator]
    gcongr
  unfold checkKey keyBits? at hc ⊢
  split at hc
  · split at hc
    · rename_i valid
      simp only [valid, ↓reduceIte]
      change checkBudget _ _ bits hi = true at hc
      change checkBudget _ _ bits lo = true
      obtain ⟨hw, hs, hk⟩ := checkBudget_iff.mp hc
      exact checkBudget_iff.mpr ⟨hw, hs, (Nat.add_le_add_right (ha _) _).trans hk⟩
    · cases hc
  · cases hc

theorem verifier_error_bound {params : Parameters} {c : Counts} {bits queries : ℕ}
    {q : Blake3Oracle → ℕ} (hc : checkBudget c params.schedule bits queries = true)
    (hq : (∑ i, q i) ≤ queries) :
    verifierError c params q ≤ bound (1 / 2 ^ bits) := by
  obtain ⟨_, hs, limit⟩ := checkBudget_iff.mp hc
  let n := (∑ i, q i) + 2 * q .transcript
  have ht : q .transcript ≤ ∑ i, q i :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ _)
  have hn : n ≤ 3 * queries := by unfold n; omega
  refine le_trans (le_of_eq ?_) (bound_mono (budget_le hn hs limit))
  rw [verifierError, openingError, ← bound_add]
  congr 1
  rw [stageError, classes, Class.terms_append]
  unfold epsilon
  rw [List.map_append, List.sum_append]
  simp only [Nat.cast_ofNat]
  unfold n
  ring

variable {key : Key} {A : Adversary} {bits queries : ℕ} {q : Blake3Oracle → ℕ}

/-- The exponent returned by the numerical checker is itself certified. -/
theorem checkKey_of_keyBits (h : keyBits? key queries = some bits) :
    checkKey key bits queries = true := by
  simp [checkKey, h]

theorem extract_budget_prob_le (hc : checkKey key bits queries = true)
    (hq : (game key A).QueryBound q)
    (budget : (∑ i, q i) ≤ queries) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      bound (1 / 2 ^ bits) := by
  unfold checkKey keyBits? at hc
  split at hc
  · rename_i params layout setup hp hl hs
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hd, hk⟩, hr⟩ := h
      change checkBudget _ params.schedule bits queries = true at hc
      have hw := (checkBudget_iff.mp hc).1
      exact (extract_prob_le ⟨layout, setup, _, hl, hs⟩ hp hd hk hr hw hq).trans
        (verifier_error_bound hc budget)
    · cases hc
  · cases hc

theorem soundness_budget_prob_le (hc : checkKey key bits queries = true)
    (hq : (game key A).QueryBound q)
    (budget : (∑ i, q i) ≤ queries) :
    ((game key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ bits) := by
  refine le_trans (MeasureTheory.measure_mono ?_) (extract_budget_prob_le hc hq budget)
  rintro y ⟨yes, no⟩
  exact ⟨yes, fun ⟨msg, _, sat⟩ => no ⟨msg, sat⟩⟩

-- Keep the original statements with the default budget. The axiom
-- census alone cannot detect an added premise.
example (hc : checkKey key bits = true) (hq : (game key A).QueryBound q)
    (budget : (∑ i, q i) ≤ 2 ^ 64) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      bound (1 / 2 ^ bits) ∧
    ((game key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ bits) :=
  ⟨extract_budget_prob_le hc hq budget, soundness_budget_prob_le hc hq budget⟩

/-- Evaluate the numerical bound independently of parsing an exported key.
The Rust comparison also calls `checkKey` on each loaded key. -/
def fixtureBits? (words equations rounds degree products factors : ℕ)
    (binary : Option BinaryCounts) (queries : ℕ) : Option ℕ := do
  let s ← schedule? 13 words #v[0xed, 18, 4, 0x76, 3, 0x38]
  budgetBits? ⟨equations, rounds, degree * 2^129, products, factors, ⟨16, 4⟩, binary, s.policy⟩
    s queries

def checkFixtureCounts (words equations rounds degree products factors : ℕ)
    (binary : Option BinaryCounts) (bits : ℕ) (queries : ℕ := 2 ^ 64) : Bool :=
  (fixtureBits? words equations rounds degree products factors binary queries).any (bits ≤ ·)

theorem product_gate_error_bound : checkFixtureCounts 857 3 0 2 1 2 none 48 = true := by
  decide +kernel

theorem binary_circuit_error_bound : checkFixtureCounts 1384 257 8 2 1 2 (some ⟨8, 8, true⟩) 50 = true := by
  decide +kernel

theorem indexed_lookup_error_bound : checkFixtureCounts 1038 226 8 3 5 8 none 48 = true := by
  decide +kernel

/-- Include a non-power-of-two budget, the zero-query convention, and the
transition from the trivial probability bound to a rejected certificate. -/
theorem binary_circuit_query_bounds :
    [0, 1, 2^32, 10^12, 2^64, 2^80, 2^114, 2^115].map
      (fixtureBits? 1384 257 8 2 1 2 (some ⟨8, 8, true⟩)) =
      [some 256, some 114, some 82, some 75, some 50, some 34, some 0, none] := by
  decide +kernel

end PQZcash.Hinoki.Common

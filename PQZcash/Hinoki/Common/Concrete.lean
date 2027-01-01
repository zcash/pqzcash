module

public import PQZcash.Hinoki.Common.EndToEnd
public import PQZcash.Hinoki.Soundness.Bound.Quotient

@[expose] public section

/-!
# A computable S1 soundness check for any total query budget

For each class count units of 2^-256, rounding up by at most one unit.
This lets short examples use their actual row-query costs. Account for
the 36 digest events separately since they grow quadratically in the
query budget. Round to whole bits only after adding both contributions.
-/

namespace PQZcash.Hinoki.Common

open Beep PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition
open scoped NNRat ENNReal

theorem units_le (c : Class) (h : c.term.space ≠ 0) :
    (c.count : ℚ≥0) * c.term.error ≤ (units c : ℚ≥0) / 2 ^ 256 := by
  have hd := Nat.pos_of_ne_zero (Term.denominator_ne_zero h)
  have hmul : c.count * c.term.set * 2 ^ 256 ≤ units c * c.term.denominator := by
    have ht := (Nat.div_lt_iff_lt_mul hd).mp
      (show (c.count * c.term.set * 2 ^ 256 + c.term.denominator - 1) / c.term.denominator
        < units c + 1 from Nat.lt_succ_self _)
    rw [Nat.add_mul, one_mul] at ht
    omega
  change (c.count : ℚ≥0) * ((c.term.set : ℚ≥0) / c.term.denominator) ≤ _
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hmul

theorem sum_units_le {cs : List Class} (h : Class.Proper cs) :
    Class.sumError cs ≤ ((cs.map units).sum : ℚ≥0) / 2 ^ 256 := by
  rw [Class.sumError, Class.sum_error_terms]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (units_le c (h _ List.mem_cons_self))
      (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem openingRate_le {s : Schedule} (hs : Class.Proper (openingClasses s)) :
    s.openingRate ≤ (s.openingUnits : ℚ≥0) / 2 ^ 256 := by
  apply Schedule.maxCost_le _ (by positivity)
  intro k
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (s.slotCost_le_maxCost (fun r => units ⟨1, s.term r⟩) k)) (by positivity))
  unfold Schedule.slotCost
  have ht : ∀ r ∈ rounds s.policy, (s.term r).space ≠ 0 :=
    fun r hr => hs ⟨1, s.term r⟩ (List.mem_map_of_mem hr)
  clear hs
  generalize rounds s.policy = rs at ht ⊢
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, add_div]
    refine add_le_add ?_ (ih fun t h => ht t (List.mem_cons_of_mem _ h))
    split
    · simpa using units_le ⟨1, s.term r⟩ (ht r List.mem_cons_self)
    · simp

private theorem max_units {a b : ℚ≥0} {m n : ℕ}
    (ha : a ≤ (m : ℚ≥0) / 2 ^ 256) (hb : b ≤ (n : ℚ≥0) / 2 ^ 256) :
    max a b ≤ ((max m n : ℕ) : ℚ≥0) / 2 ^ 256 :=
  max_le (ha.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _))
    (by positivity))) (hb.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_max_right _ _)) (by positivity)))

private theorem single_units (t : Term) (h : t.space ≠ 0) :
    t.error ≤ (units ⟨1, t⟩ : ℚ≥0) / 2 ^ 256 := by
  simpa using units_le ⟨1, t⟩ h

theorem bitzRate_le (c : Counts) : bitzRate c ≤ (bitzUnits c : ℚ≥0) / 2 ^ 256 := by
  unfold bitzRate bitzUnits
  simp only [Nat.cast_add, add_div]
  refine add_le_add (add_le_add (add_le_add
    (single_units _ (by decide)) (single_units _ (by simp [Term.block, Term.bytes16])))
    (units_le _ (by simp [Term.block, Term.bytes16]))) (max_units
      (single_units _ (by decide)) (single_units _ (by simp [Term.block, Term.bytes16])))

theorem verifierUnits_le {c : Counts} {s : Schedule} (hs : Class.Proper (classes c s)) :
    sharedRate c s + 3 * enlargedRate s ≤ (verifierUnits c s : ℚ≥0) / 2 ^ 256 := by
  have proper : Class.Proper (stageClasses c) :=
    fun d hd => hs d (List.mem_append_left _ hd)
  have circuit : Class.Proper (circuitClasses c) := fun d hd =>
    proper d (List.mem_append_right _ (List.mem_append_right _ hd))
  have sixth : Class.Proper (sixthClasses c) := fun d hd =>
    proper d (List.mem_append_left _ hd)
  have opening : Class.Proper (openingClasses s) :=
    fun d hd => hs d (List.mem_append_right _ hd)
  unfold verifierUnits sharedRate enlargedRate
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
  exact add_le_add (max_units (max_units (sum_units_le circuit) (bitzRate_le c))
      (max_units (sum_units_le sixth) (openingRate_le opening)))
    (mul_le_mul_of_nonneg_left
      (single_units _ (by change (2 ^ 128 : ℕ) ^ 2 ≠ 0; positivity)) (by positivity))

theorem budget_le {c : Counts} {s : Schedule} {m n bits queries : ℕ}
    (hm : m ≤ queries) (hn : n ≤ 3 * queries) (hs : Class.Proper (classes c s))
    (hc : arity (budgetNumerator queries (verifierUnits c s)) + bits ≤ 256) :
    gameError c s m n 36 ≤ 1 / 2 ^ bits := by
  let u := verifierUnits c s
  have rate : (m : ℚ≥0) * sharedRate c s + n * enlargedRate s ≤
      (queries : ℚ≥0) * (u / 2 ^ 256) := by
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (verifierUnits_le hs) (by positivity))
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_comm 3 (queries : ℚ≥0), mul_assoc]
  let b := budgetNumerator queries u
  have pair : pairError n ≤ pairError (3 * queries) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hn)) (by positivity)
  have limit : b * 2 ^ bits ≤ 2 ^ 256 := by
    refine (Nat.mul_le_mul_right _ (le_two_pow_arity b)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hc
  calc
    _ ≤ (queries : ℚ≥0) * (u / 2 ^ 256) + (36 : ℕ) * pairError (3 * queries) :=
      add_le_add rate (mul_le_mul_of_nonneg_left pair (by positivity))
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
      arity (budgetNumerator queries (verifierUnits c s)) + bits ≤ 256 := by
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
  exact bound_mono (budget_le hq hn hs limit)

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

/-- Compare the old sum and the largest simultaneous charge at the same
precision. The last two exponents are for the separate row tests. -/
def Schedule.openingProfile (s : Schedule) : ℕ × ℕ × ℕ × ℕ :=
  let bits := fun n => 256 - arity n
  let row := fun tier => bits (units ⟨1, s.term (.queries tier)⟩)
  (bits ((openingClasses s).map units).sum, bits s.openingUnits, row .first, row .second)

private theorem opening_bound_of_schedule {logWords dataWords frame old bits first second}
    (hc : (schedule? logWords dataWords frame).any (fun s =>
      decide (Class.Proper (openingClasses s) ∧ s.workFits = true ∧
        s.openingProfile = (old, bits, first, second) ∧
        s.openingUnits * 2 ^ bits ≤ 2 ^ 256)) = true) :
    ∃ s, schedule? logWords dataWords frame = some s ∧ s.workFits = true ∧
      s.openingProfile = (old, bits, first, second) ∧
      s.openingRate ≤ 1 / 2 ^ bits := by
  cases eq : schedule? logWords dataWords frame with
  | none => simp [eq] at hc
  | some s =>
    simp only [eq, Option.any_some, decide_eq_true_eq] at hc
    obtain ⟨hs, hw, profile, h⟩ := hc
    refine ⟨s, rfl, hw, profile, (openingRate_le hs).trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h

theorem payment_two_opening_bound :
    ∃ s, schedule? 16 60599 #v[0xf0, 18, 4, 0x76, 4, 0x38] = some s ∧ s.workFits = true ∧
      s.openingProfile = (121, 124, 128, 129) ∧ s.openingRate ≤ 1 / 2 ^ 124 := by
  apply opening_bound_of_schedule
  decide +kernel

theorem payment_five_opening_bound :
    ∃ s, schedule? 17 97792 #v[0xf1, 18, 4, 0x76, 4, 0x38] = some s ∧ s.workFits = true ∧
      s.openingProfile = (119, 122, 122, 125) ∧ s.openingRate ≤ 1 / 2 ^ 122 := by
  apply opening_bound_of_schedule
  decide +kernel

/-- Counts from the two pinned Rust payment keys at common a71b2fe4.
Matching an actual relation to these counts is a premise of the payment theorem. -/
inductive PaymentSize | two | five

def PaymentSize.schedule? : PaymentSize → Option Schedule
  | .two => Common.schedule? 16 60579 #v[0xf0, 18, 4, 0x76, 4, 0x38]
  | .five => Common.schedule? 17 97561 #v[0xf1, 18, 4, 0x76, 4, 0x38]

def PaymentSize.counts (size : PaymentSize) (s : Schedule) : Counts :=
  match size with
  | .two => ⟨20503, 15, 5 * 2^129, 12, 17, ⟨16, 7⟩, some ⟨5249254, 4468175, true⟩, s.policy⟩
  | .five => ⟨47589, 17, 5 * 2^129, 12, 17, ⟨16, 8⟩, some ⟨7174777, 6287102, true⟩, s.policy⟩

/-- Logarithms of the total query limits in the concrete comparisons. -/
def checkedQueryLogs : List ℕ := [0, 32, 48, 64, 80]

/-- Each entry is checked against the full probability bound, including
the quadratic digest term. The linear rule is only used at these entries. -/
def checkRates (c : Counts) (s : Schedule) (bits : ℕ) : Bool :=
  checkedQueryLogs.all fun k => budgetBits? c s (2^k) == some (bits - k)

theorem checkBudget_of_rates {c : Counts} {s : Schedule} {k : ℕ}
    (h : checkRates c s bits = true) (hk : k ∈ checkedQueryLogs) :
    checkBudget c s (bits - k) (2^k) = true := by
  have eq : budgetBits? c s (2^k) = some (bits - k) :=
    eq_of_beq (List.all_eq_true.mp h k hk)
  rw [checkBudget, eq, Option.any_some]
  exact decide_eq_true (le_refl _)

/-- Whole bits at one query, checked against the full budget below. -/
def PaymentSize.rateBits : PaymentSize → ℕ
  | .two => 123
  | .five => 122

/-- The binary circuit and ring switch set the largest rate for 2×2,
and the BEEP opening does for 5×5. Check the resulting exponents after
including witness binding and all 36 pair events. -/
theorem payment_budget_checks (size : PaymentSize) :
    size.schedule?.any (fun s =>
      let c := size.counts s
      let largest := match size with
        | .two => ((sixthClasses c).map units).sum
        | .five => s.openingUnits
      s.permitsRaise (match size with | .two => 0 | .five => 64) &&
      decide (bitzUnits c < largest ∧
        verifierUnits c s = largest + 3 * units ⟨1, s.term .binding⟩) &&
      checkRates c s size.rateBits) = true := by
  cases size <;> decide +kernel

/-- The S1 logical oracle bound for a valid key with a matching payment
schedule and counts. The budget includes both prover and verifier calls. -/
theorem payment_soundness_prob_le (size : PaymentSize) {params : Parameters} {k : ℕ}
    (hk : k ∈ checkedQueryLogs)
    (P : StageParts key) (hp : parameters? key = some params)
    (hd : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hs : size.schedule? = some params.schedule) (hc : P.counts = size.counts params.schedule)
    (hq : (game key A).QueryBound q) (budget : (∑ i, q i) ≤ 2^k) :
    ((game key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ (size.rateBits - k)) := by
  have h := payment_budget_checks size
  rw [hs, Option.any_some, Bool.and_eq_true] at h
  have check : checkBudget P.counts params.schedule (size.rateBits - k) (2^k) = true := by
    rw [hc]
    exact checkBudget_of_rates h.2 hk
  exact (soundness_prob_le P hp hd hkey hrange (checkBudget_iff.mp check).1 hq).trans
    (verifier_error_bound check budget)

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

theorem product_gate_error_bound : checkFixtureCounts 857 3 0 2 1 2 none 50 = true := by
  decide +kernel

theorem binary_circuit_error_bound : checkFixtureCounts 1384 257 8 2 1 2 (some ⟨8, 8, true⟩) 53 = true := by
  decide +kernel

theorem indexed_lookup_error_bound : checkFixtureCounts 1038 226 8 3 5 8 none 50 = true := by
  decide +kernel

/-- Include a non-power-of-two budget, the zero-query convention, and the
transition from the trivial probability bound to a rejected certificate. -/
theorem binary_circuit_query_bounds :
    [0, 1, 2^32, 10^12, 2^64, 2^80, 2^117, 2^118].map
      (fixtureBits? 1384 257 8 2 1 2 (some ⟨8, 8, true⟩)) =
      [some 256, some 117, some 85, some 77, some 53, some 37, some 0, none] := by
  decide +kernel

end PQZcash.Hinoki.Common

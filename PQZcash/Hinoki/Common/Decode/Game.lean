module

public import PQZcash.Hinoki.Common.Concrete
public import PQZcash.Hinoki.Common.Decode.Backend
public import PQZcash.Hinoki.Common.Decode.Extraction

@[expose] public section

/-!
# The metered extractor on the original S1 game

The generic theorem takes a bound for the chosen backend. The final
theorem discharges that premise for the metered packed decoder. Including
an overrun of the arithmetic budget in the failure event leaves the
probability bound intact.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition

/-- A repeated query uses the existing entry. A fresh one adds one. -/
theorem log_length_le {α : Type} {A : MultiOracleComp blake3 α}
    {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) (O : blake3.Tables) (log : blake3.Log) :
    (A.logFrom O log).length ≤ log.length + ∑ i, q i := by
  induction hq generalizing log with
  | pure => exact Nat.le_add_right ..
  | @query i t k q _ ih =>
    rw [logFrom, sum_update_add_one]
    split
    · exact (ih (O i t) log).trans (by omega)
    · apply (ih (O i t) _).trans
      rw [List.length_cons]
      omega

def largestQuery (log : blake3.Log) : ℕ :=
  log.foldr (fun e tail => max (querySize e.1) tail) 0

theorem volume_le (log : blake3.Log) :
    volume log ≤ log.length * largestQuery log := by
  induction log with
  | nil => exact le_rfl
  | cons e log ih =>
    rw [List.length_cons, Nat.succ_mul]
    change querySize e.1 + volume log ≤ _
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (le_max_right ..))) (le_max_left ..)

/-- The global query budget and the longest address replace the whole
log volume. No fixed maximum message length is assumed. -/
def budgetSize (params : Parameters) (queries : ℕ) (log : blake3.Log) (bytes : List UInt8) : ℕ :=
  inputSize params [] bytes + queries + largestQuery log

theorem inputSize_le (params : Parameters) {queries : ℕ} {log : blake3.Log}
    (bytes : List UInt8) (h : log.length ≤ queries) :
    inputSize params log bytes ≤ (budgetSize params queries log bytes)^2 := by
  have base : 1 ≤ inputSize params [] bytes := by simp only [inputSize]; lia
  calc
    _ = inputSize params [] bytes + volume log := by
      have : volume [] = 0 := rfl
      simp only [inputSize, this]
      lia
    _ ≤ inputSize params [] bytes + queries * largestQuery log :=
      Nat.add_le_add_left ((volume_le log).trans (Nat.mul_le_mul_right _ h)) _
    _ ≤ (inputSize params [] bytes + queries) * (1 + largestQuery log) := by
      rw [mul_add, mul_one, add_mul]
      omega
    _ ≤ _ := by
      rw [pow_two]
      unfold budgetSize
      apply Nat.mul_le_mul <;> omega

noncomputable def budgetPolynomial (price : Polynomial ℕ) : Polynomial ℕ :=
  (workPolynomial price).comp (Polynomial.X ^ 2)

/-- A bound on every possible run, for the very same query budget used
in the knowledge error. -/
theorem measured_bound_of_budget {backend : BackendWork} {price : Polynomial ℕ}
    (hb : BackendBound backend price) {key : Key} {params : Parameters}
    (hp : parameters? key = some params)
    {α : Type} {A : MultiOracleComp blake3 α} {q : Blake3Oracle → ℕ} {queries : ℕ}
    (hq : A.QueryBound q) (budget : (∑ i, q i) ≤ queries)
    {a : α} {log : blake3.Log} (run : (a, log) ∈ (A.runRandom []).support) (bytes : List UInt8) :
    (measured backend params log bytes).2 ≤
      (budgetPolynomial price).eval (budgetSize params queries log bytes) := by
  obtain ⟨O, -, rfl⟩ := exists_tables_log_of_mem_support run
  have len : (A.logFrom O []).length ≤ queries := by
    simpa using (log_length_le hq O []).trans (Nat.add_le_add_left budget 0)
  rw [budgetPolynomial, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
  exact (measured_bound price backend _ bytes hb hp).trans (price_mono (inputSize_le _ _ len))

theorem measured_extract_prob_le {backend : BackendWork} {price : Polynomial ℕ}
    (hb : BackendBound backend price) {key : Key} {params : Parameters}
    {A : Adversary} {bits queries : ℕ} {q : Blake3Oracle → ℕ}
    (hp : parameters? key = some params)
    (hc : checkKey key bits queries = true)
    (hq : (game key A).QueryBound q) (budget : (∑ i, q i) ≤ queries) :
    ((game key A).runRandom []).toOuterMeasure {y |
      let out := measured backend params y.2 y.1.proof
      (budgetPolynomial price).eval (budgetSize params queries y.2 y.1.proof) < out.2 ∨
        (y.1.accepted = true ∧ ¬ ∃ msg, out.1 = some msg ∧ Satisfies key y.1.statement msg)} ≤
      bound (1 / 2 ^ bits) := by
  refine (PMF.toOuterMeasure_mono _ ?_).trans (extract_budget_prob_le hc hq budget)
  rintro y ⟨fail, run⟩
  rcases fail with over | ⟨yes, no⟩
  · have le := measured_bound_of_budget hb hp hq budget run y.1.proof
    exact (not_lt_of_ge le over).elim
  · exact ⟨yes, by rwa [measured_eq backend y.2 y.1.proof hp] at no⟩

/-- The fully instantiated extractor consumes the log produced by one
run of the game and the proof bytes, given the prepared parameters. -/
def straightLine := measured packedBackend

theorem straightLine_eq {key : Key} {params : Parameters} (hp : parameters? key = some params)
    (log : blake3.Log) (bytes : List UInt8) :
    (straightLine params log bytes).1 = extract key log bytes :=
  measured_eq packedBackend log bytes hp

/-- Uniform arithmetic work bound on all inputs, including malformed proofs. -/
theorem straightLine_bound {key : Key} {params : Parameters} (hp : parameters? key = some params)
    (log : blake3.Log) (bytes : List UInt8) :
    (straightLine params log bytes).2 ≤
      (workPolynomial backendPrice).eval (inputSize params log bytes) :=
  measured_bound backendPrice packedBackend log bytes packedBackend_bound hp

/-- Same knowledge error and query budget as the S1 extraction theorem.
All costs are those of the weighted arithmetic model with a prepared key. -/
theorem straightLine_extract_prob_le {key : Key} {params : Parameters}
    {A : Adversary} {bits queries : ℕ} {q : Blake3Oracle → ℕ}
    (hp : parameters? key = some params)
    (hc : checkKey key bits queries = true)
    (hq : (game key A).QueryBound q) (budget : (∑ i, q i) ≤ queries) :
    ((game key A).runRandom []).toOuterMeasure {y |
      let out := straightLine params y.2 y.1.proof
      (budgetPolynomial backendPrice).eval (budgetSize params queries y.2 y.1.proof) < out.2 ∨
        (y.1.accepted = true ∧ ¬ ∃ msg, out.1 = some msg ∧ Satisfies key y.1.statement msg)} ≤
      bound (1 / 2 ^ bits) :=
  measured_extract_prob_le packedBackend_bound hp hc hq budget

end PQZcash.Hinoki.Common.Decode

module

public import PQZcash.Hinoki.Beep.Limits
public import PQZcash.Oracle.Soundness

@[expose] public section

/-!
# The composition: from the lemmas of the reductions to one bound

The verifier runs four reductions and an opening. Each reduction has a soundness lemma of one
form: if the claim that it leaves holds of the committed message, then *either* the claim that
it took holds of the message, *or* a challenge is in a set that is fixed before the challenge is
sampled. This file has what the composition of those lemmas is stated with: the formula
`epsilon` for the chance that an adversary gets a false statement accepted, the game, and the
ways for a run to go wrong.

## The formula

`epsilon budget terms pairs` is a rational number:

    budget * (sum of the terms) + pairs * C(budget, 2) / 2 ^ 256

* `budget` is the number of queries of the adversary and the verifier together.
* A `Term` is a class of challenges, and its value is `set / (space * 2 ^ work)`. For a challenge
  of one element, `set` is the largest number of elements in a set of the class and `space` the
  number of values of a challenge. For a block of challenges, whose set is a set of points,
  `set / space` is the largest density of such a set. `work` is the bits of the proof of work in
  front of the challenge. `Term.bytes16` and `Term.pallas` are the terms of the challenges of
  16 bytes and of the Pallas base field that
  `PQZcash/Hinoki/Soundness/Composition/Challenges.lean` bounds.
* `pairs` counts the events of two answers that agree in 32 bytes, as two contexts do.

## The game and the ways for a run to go wrong

`game scales key A` is the game of soundness for a key: the adversary outputs public inputs and the
bytes of a proof, and the verifier of the key decides. `Accepts` says that the verifier accepts
what the adversary outputs, against fixed oracles.

* A `Way` is a way for a run to go wrong: a property of the log of the game, with its term of
  the formula.
* `Breaks classes pairs` says that a run went wrong: its log has the property of one of the
  classes, or one of the properties of two answers that agree.

`Way.ofTargets` is a way of the first kind: a challenge of one element in its set. The set is a
function of the query and of the log before it, so it is fixed before the challenge, and
`Way.ofTargets_le` proves its chance from the size of the sets. With
`hits_logFrom_of_mem_queries`, a hit of the challenge of an accepted run is that way.

## What is proved

`Way.ofTargets_le` proves the chance of a class of single challenges with no work. The chance of
the test of a block is proved in `PQZcash/Hinoki/Soundness/Composition/Blocks.lean`, of a
class of blocks behind a proof of work in `PQZcash/Hinoki/Soundness/Composition/Work.lean`, and
of a class of challenges behind a proof of work of the circuit transcript in
`PQZcash/Hinoki/Soundness/Composition/CircuitWork.lean`.

No lemma of a reduction is proved here, and no bound on the chance that the verifier accepts a false
statement: `PQZcash/Hinoki/Soundness/Composition/Verifier.lean` has both for Hinoki's verifier
(`reductions`, `verify_soundness_prob_le`). That the message which a set is about is read from the
log before the challenge is part of building a way, and is not proved here.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNReal NNRat

variable {scales : ℕ}

/-! ## The formula -/

/-- **A term of the error**: a class of challenges, with the chance `set / (space * 2 ^ work)`
that a query gives a challenge of the class in its set. -/
structure Term where
  /-- The numerator: for one element, the largest number of elements in a set of the class. -/
  set : ℕ
  /-- The denominator: for one element, the number of values of a challenge. -/
  space : ℕ
  /-- The bits of the proof of work in front of a challenge of the class, and 0 without one. -/
  work : ℕ

/-- The value of a term: `set / (space * 2 ^ work)`. -/
def Term.error (t : Term) : ℚ≥0 := (t.set : ℚ≥0) / ((t.space * 2 ^ t.work : ℕ) : ℚ≥0)

/-- The chance that two of `budget` answers agree in 32 bytes: `C(budget, 2) / 2 ^ 256`. -/
def pairError (budget : ℕ) : ℚ≥0 := (budget.choose 2 : ℚ≥0) / ((2 ^ 256 : ℕ) : ℚ≥0)

/-- **The formula for ε**: `budget` times the sum of the terms, and `C(budget, 2) / 2 ^ 256` for
each of `pairs` events of two answers that agree in 32 bytes. -/
def epsilon (budget : ℕ) (terms : List Term) (pairs : ℕ) : ℚ≥0 :=
  budget * (terms.map Term.error).sum + pairs * pairError budget

/-- The term of a challenge of 16 bytes, an element of the field with `2 ^ 128` elements or of
the extension of the fp64 field, with sets of at most `n` elements. It is also the term of a
block of such elements whose sets of points have density at most `n / 2 ^ 128`. -/
def Term.bytes16 (n : ℕ) (work : ℕ := 0) : Term := ⟨n, 2 ^ 128, work⟩

/-- The term of a Pallas challenge, 64 bytes modulo the order `p` of the field, with sets of at
most `n` elements: `n * (2 ^ 512 / p + 1) / 2 ^ 512`. -/
def Term.pallas (n : ℕ) (work : ℕ := 0) : Term :=
  ⟨n * (256 ^ 64 / PALLAS_BASE_CARD + 1), 256 ^ 64, work⟩

-- The formula evaluates. With `2 ^ 64` queries, a class of sets of 2 elements of the field with
-- `2 ^ 128` elements, a class of sets of 1024 elements behind 10 bits of work, and one event of
-- two answers that agree, it is below `2 ^ -62`.
#guard epsilon (2 ^ 64) [Term.bytes16 2, Term.bytes16 1024 10] 1 ≤ 1 / 2 ^ 62

/-! ## A rational bound as a probability -/

/-- A rational bound as a probability. -/
def bound (x : ℚ≥0) : ℝ≥0∞ := ((x : ℝ≥0) : ℝ≥0∞)

/-- The bound of a sum is the sum of the bounds. -/
theorem bound_add (x y : ℚ≥0) : bound (x + y) = bound x + bound y := by simp [bound]

/-- The bound of a product is the product of the bounds. -/
theorem bound_mul (x y : ℚ≥0) : bound (x * y) = bound x * bound y := by simp [bound]

/-- The bound of a natural number is that number. -/
theorem bound_natCast (n : ℕ) : bound n = n := by simp [bound]

/-- A larger rational is a larger probability. -/
theorem bound_mono {x y : ℚ≥0} (h : x ≤ y) : bound x ≤ bound y := by
  unfold bound
  exact_mod_cast h

/-- The bound of the larger of two is the larger of the bounds. -/
theorem bound_max (x y : ℚ≥0) : bound (max x y) = max (bound x) (bound y) :=
  Monotone.map_max fun _ _ h => bound_mono h

/-- A quotient of natural numbers is the same quotient as a probability, if it is not by 0. -/
theorem bound_div_natCast (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    bound ((a : ℚ≥0) / b) = (a : ℝ≥0∞) / b := by
  unfold bound
  rw [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    ENNReal.coe_div (by exact_mod_cast hb), ENNReal.coe_natCast, ENNReal.coe_natCast]

/-- The value of a term as a probability, if its `space` is not 0. -/
theorem bound_error (t : Term) (h : t.space ≠ 0) :
    bound t.error = (t.set : ℝ≥0∞) / ((t.space * 2 ^ t.work : ℕ) : ℝ≥0∞) :=
  bound_div_natCast t.set (Nat.mul_ne_zero h (by positivity))

/-! ## The game and the ways for a run to go wrong -/

/-- An adversary outputs the public inputs and the bytes of a proof. -/
abbrev Adversary : Type := Blake3Comp (List (List Fp) × List UInt8)

/-- **The game of soundness for a key**, with `scales` reads for a scale of the mask. The
adversary outputs public inputs and the bytes of a proof, and the verifier of the key decides,
with the model's limits on its other samples and `scales` reads for a scale
(`SamplingLimits.reading`). At the model's limit, `Beep.bounds.scales`, the verifier is
`Key.verify`. -/
def game (scales : ℕ) (key : Key) (A : Adversary) :
    Blake3Comp (Outcome (List (List Fp)) (List UInt8)) :=
  soundnessGame A (key.verifyWithin (SamplingLimits.reading scales))

/-- The verifier with `scales` reads for a scale accepts what the adversary outputs, against
fixed oracles. -/
def Accepts (scales : ℕ) (key : Key) (A : Adversary) (O : blake3.Tables) : Prop :=
  (key.verifyWithin (SamplingLimits.reading scales) (A.runTables O).1
    (A.runTables O).2).runTables O = true

/-- **A way for a run to go wrong**: a property of the log of the game, with its term of the
error. -/
structure Way where
  /-- The property of the log. -/
  Bad : blake3.Log → Prop
  /-- The term: `budget` times its value bounds the chance of the property. -/
  term : Term

/-- A run went wrong: its log has the property of one of the classes, or one of the properties
of two answers that agree. -/
def Breaks (classes : List Way) (pairs : List (blake3.Log → Prop)) (log : blake3.Log) : Prop :=
  (∃ w ∈ classes, w.Bad log) ∨ ∃ B ∈ pairs, B log

/-- The chance that an outcome is in one of the events of a list is at most the sum of their
chances. -/
theorem toOuterMeasure_exists_mem_le {β κ : Type*} (p : PMF β) (l : List κ) (E : κ → Set β)
    (δ : κ → ℝ≥0∞) (h : ∀ k ∈ l, p.toOuterMeasure (E k) ≤ δ k) :
    p.toOuterMeasure {b | ∃ k ∈ l, b ∈ E k} ≤ (l.map δ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsub : {b | ∃ k ∈ a :: l, b ∈ E k} ⊆ E a ∪ {b | ∃ k ∈ l, b ∈ E k} := by
      rintro b ⟨k, hk, hb⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl hb
      · exact Or.inr ⟨k, hk, hb⟩
    calc p.toOuterMeasure {b | ∃ k ∈ a :: l, b ∈ E k}
        ≤ p.toOuterMeasure (E a ∪ {b | ∃ k ∈ l, b ∈ E k}) := p.toOuterMeasure.mono hsub
      _ ≤ p.toOuterMeasure (E a) + p.toOuterMeasure {b | ∃ k ∈ l, b ∈ E k} :=
        MeasureTheory.measure_union_le _ _
      _ ≤ δ a + (l.map δ).sum :=
        add_le_add (h a List.mem_cons_self) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
      _ = ((a :: l).map δ).sum := by rw [List.map_cons, List.sum_cons]

/-! ## A class of single challenges -/

/-- **A class of single challenges.** The set of bad answers of a query is a function of the
query and of the log before it, so it is fixed before the answer. The run goes wrong when an
answer is in the set of its query. -/
def Way.ofTargets (bad : blake3.Log → (x : blake3.Query) → Set (blake3.range x.1))
    (term : Term) : Way :=
  ⟨fun log => log.Hits bad, term⟩

/-- **The chance of a class of single challenges.** If an answer is in the set of its query with
probability at most the value of the term, a computation with `q i` queries to each oracle `i`
goes wrong that way with probability at most the number of its queries times the term. -/
theorem Way.ofTargets_le {α : Type} {bad : blake3.Log → (x : blake3.Query) → Set (blake3.range x.1)}
    {term : Term}
    (hbad : ∀ log x, (uniform (blake3.range x.1)).toOuterMeasure (bad log x) ≤ bound term.error)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (Way.ofTargets bad term).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * term.error) := by
  refine (hits_prob_le_of_const (ε := fun _ => bound term.error) hbad hq).trans_eq ?_
  rw [bound_mul, bound_natCast, Nat.cast_sum, Finset.sum_mul]

/-- The answers of the transcript oracle that `targets` gives, and no answer of another oracle:
the challenges of the verifier are all read from answers of the transcript oracle. -/
def onTranscript (targets : blake3.Log → Context × List UInt8 → Set Block) (log : blake3.Log) :
    (x : blake3.Query) → Set (blake3.range x.1)
  | ⟨.transcript, input⟩ => targets log input
  | _ => ∅

/-- Sets of answers of the transcript oracle are as unlikely for a query to any oracle. -/
theorem uniform_onTranscript_le {targets : blake3.Log → Context × List UInt8 → Set Block}
    {ε : ℝ≥0∞} (h : ∀ log input, (uniform Block).toOuterMeasure (targets log input) ≤ ε)
    (log : blake3.Log) (x : blake3.Query) :
    (uniform (blake3.range x.1)).toOuterMeasure (onTranscript targets log x) ≤ ε := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript => exact h log input
  all_goals
    show (uniform _).toOuterMeasure (∅ : Set _) ≤ ε
    rw [MeasureTheory.measure_empty]
    exact zero_le

end PQZcash.Hinoki.Composition

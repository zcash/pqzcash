module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms

@[expose] public section

/-!
# The sum of the terms as a quotient of natural numbers

The formula of the composition sums the errors of the terms, which are rational numbers
(`Term.error`). To compare such a sum with a number at given counts, this file writes it as one
quotient of two natural numbers, so that a comparison is an inequality of natural numbers, which
the kernel checks by arithmetic.

* `Class.quotient` adds the fractions of a list of classes one at a time, reducing none, and
  `Class.sum_error_eq_quotient` says that the quotient is the sum, if no term has the space 0.
* `Class.sumError` is the sum of the errors of the terms of a list of classes.
  `Class.sumError_le`, `Class.sumError_lt`, `Class.lt_sumError` and `Class.sumError_eq` compare
  it with a fraction `a / 2 ^ k` from the cross-multiplied inequality.
* `Counts.sum_error_terms`: the sum over the terms of some counts is the sum of the sums of the
  stages.
* `Term.error_le` is the same for one term, and `Class.mem_terms` says which terms a list of
  classes has.
* `Term.error_pallas_le`: a Pallas challenge with sets of `n` elements has `n / 2 ^ 254` at most.
* `pairError_le`: with at most `bound` queries, an event of two queries has
  `budget * bound / (2 * 2 ^ 256)` at most.

Nothing here is about a key, and nothing is a probability.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open scoped NNRat

/-! ## The terms of classes -/

/-- The terms of a list of classes are the terms of its classes that count a challenge. -/
theorem Class.mem_terms {classes : List Class} {t : Term} :
    t ∈ Class.terms classes ↔ ∃ c ∈ classes, c.count ≠ 0 ∧ c.term = t := by
  rw [Class.terms, List.mem_flatMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [List.mem_replicate, eq_comm]

/-! ## One term -/

/-- The denominator of a term's error: `space * 2 ^ work`. -/
def Term.denominator (t : Term) : ℕ := t.space * 2 ^ t.work

/-- The denominator of a term is not 0 if its space is not. -/
theorem Term.denominator_ne_zero {t : Term} (h : t.space ≠ 0) : t.denominator ≠ 0 :=
  Nat.mul_ne_zero h (by positivity)

/-- **A term against a fraction.** The error of a term is at most `a / 2 ^ k` if
`set * 2 ^ k ≤ a * (space * 2 ^ work)`. -/
theorem Term.error_le {t : Term} {a k : ℕ} (ht : t.space ≠ 0)
    (h : t.set * 2 ^ k ≤ a * t.denominator) : t.error ≤ (a : ℚ≥0) / 2 ^ k := by
  have hden : (0 : ℚ≥0) < (t.denominator : ℚ≥0) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Term.denominator_ne_zero ht))
  show (t.set : ℚ≥0) / (t.denominator : ℚ≥0) ≤ _
  rw [div_le_div_iff₀ hden (by positivity)]
  exact_mod_cast h

/-- The error of a term is `a / 2 ^ k` if `set * 2 ^ k = a * (space * 2 ^ work)`. -/
theorem Term.error_eq {t : Term} {a k : ℕ} (ht : t.space ≠ 0)
    (h : t.set * 2 ^ k = a * t.denominator) : t.error = (a : ℚ≥0) / 2 ^ k := by
  have hden : (t.denominator : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Term.denominator_ne_zero ht)
  show (t.set : ℚ≥0) / (t.denominator : ℚ≥0) = _
  rw [div_eq_div_iff hden (by positivity)]
  exact_mod_cast h

/-- **A Pallas challenge**: with sets of at most `n` elements, its term is `n / 2 ^ 254` at
most. The order of the field is above `2 ^ 254`, so a residue has at most `2 ^ 258` of the
strings of 64 bytes. -/
theorem Term.error_pallas_le (n : ℕ) : (Term.pallas n).error ≤ (n : ℚ≥0) / 2 ^ 254 := by
  have hcount : 256 ^ 64 / PALLAS_BASE_CARD + 1 ≤ 2 ^ 258 := by decide +kernel
  have hpow : 2 ^ 258 * 2 ^ 254 = 256 ^ 64 * 2 ^ 0 := by decide +kernel
  refine Term.error_le (t := Term.pallas n) (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) ?_
  show n * (256 ^ 64 / PALLAS_BASE_CARD + 1) * 2 ^ 254 ≤ n * (256 ^ 64 * 2 ^ 0)
  calc n * (256 ^ 64 / PALLAS_BASE_CARD + 1) * 2 ^ 254
      ≤ n * 2 ^ 258 * 2 ^ 254 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount)
    _ = n * (256 ^ 64 * 2 ^ 0) := by rw [Nat.mul_assoc, hpow]

/-! ## A list of classes -/

/-- **The sum of the errors of classes as one quotient**: the numerator and the denominator of
the sum, over the classes, of the count times `set / (space * 2 ^ work)`. The fractions are
added one at a time, and none is reduced. -/
def Class.quotient : List Class → ℕ × ℕ
  | [] => (0, 1)
  | c :: classes =>
    (c.count * c.term.set * (Class.quotient classes).2
        + c.term.denominator * (Class.quotient classes).1,
      c.term.denominator * (Class.quotient classes).2)

/-- No term of the classes has the space 0, so every error is a quotient by a number that is
not 0. -/
def Class.Proper (classes : List Class) : Prop := ∀ c ∈ classes, c.term.space ≠ 0

/-- Whether the classes are proper is decidable: it is a condition on each term of a list. -/
instance (classes : List Class) : Decidable (Class.Proper classes) :=
  inferInstanceAs (Decidable (∀ c ∈ classes, c.term.space ≠ 0))

/-- The denominator of the quotient is not 0. -/
theorem Class.quotient_ne_zero {classes : List Class} (h : Class.Proper classes) :
    (Class.quotient classes).2 ≠ 0 := by
  induction classes with
  | nil => exact Nat.one_ne_zero
  | cons c classes ih =>
    exact Nat.mul_ne_zero (Term.denominator_ne_zero (h c List.mem_cons_self))
      (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- **The quotient is the sum**: each class's count times the error of its term, summed. -/
theorem Class.sum_error_eq_quotient {classes : List Class} (h : Class.Proper classes) :
    (classes.map fun c => (c.count : ℚ≥0) * c.term.error).sum
      = ((Class.quotient classes).1 : ℚ≥0) / ((Class.quotient classes).2 : ℚ≥0) := by
  induction classes with
  | nil => simp [Class.quotient]
  | cons c classes ih =>
    have hrest : Class.Proper classes := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hden : (c.term.denominator : ℚ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Term.denominator_ne_zero (h c List.mem_cons_self))
    have hquotient : ((Class.quotient classes).2 : ℚ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Class.quotient_ne_zero hrest)
    rw [List.map_cons, List.sum_cons, ih hrest]
    show (c.count : ℚ≥0) * ((c.term.set : ℚ≥0) / (c.term.denominator : ℚ≥0)) + _ = _
    rw [← mul_div_assoc, div_add_div _ _ hden hquotient, Class.quotient]
    push_cast
    rfl

/-- **The sum of the errors of the terms of a list of classes.** -/
def Class.sumError (classes : List Class) : ℚ≥0 := ((Class.terms classes).map Term.error).sum

/-- The sum of two lists of classes is the sum of the sums. -/
theorem Class.sumError_append (l l' : List Class) :
    Class.sumError (l ++ l') = Class.sumError l + Class.sumError l' := by
  rw [Class.sumError, Class.terms_append, List.map_append, List.sum_append]
  rfl

/-- The sum is the quotient, as a rational number. -/
theorem Class.sumError_eq_quotient {classes : List Class} (h : Class.Proper classes) :
    Class.sumError classes
      = ((Class.quotient classes).1 : ℚ≥0) / ((Class.quotient classes).2 : ℚ≥0) := by
  rw [Class.sumError, Class.sum_error_terms, Class.sum_error_eq_quotient h]

/-- The denominator of the quotient is positive, as a rational number. -/
theorem Class.quotient_pos {classes : List Class} (h : Class.Proper classes) :
    (0 : ℚ≥0) < ((Class.quotient classes).2 : ℚ≥0) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Class.quotient_ne_zero h))

/-- **The sum against a fraction, from above.** The errors of the terms of classes sum to
`a / 2 ^ k` at most if the numerator of their quotient, times `2 ^ k`, is at most `a` times its
denominator. -/
theorem Class.sumError_le {classes : List Class} {a k : ℕ} (hproper : Class.Proper classes)
    (h : (Class.quotient classes).1 * 2 ^ k ≤ a * (Class.quotient classes).2) :
    Class.sumError classes ≤ (a : ℚ≥0) / 2 ^ k := by
  rw [Class.sumError_eq_quotient hproper,
    div_le_div_iff₀ (Class.quotient_pos hproper) (by positivity)]
  exact_mod_cast h

/-- The sum is less than `a / 2 ^ k` if the cross-multiplied inequality is strict. -/
theorem Class.sumError_lt {classes : List Class} {a k : ℕ} (hproper : Class.Proper classes)
    (h : (Class.quotient classes).1 * 2 ^ k < a * (Class.quotient classes).2) :
    Class.sumError classes < (a : ℚ≥0) / 2 ^ k := by
  rw [Class.sumError_eq_quotient hproper,
    div_lt_div_iff₀ (Class.quotient_pos hproper) (by positivity)]
  exact_mod_cast h

/-- **The sum against a fraction, from below.** The errors sum to more than `a / 2 ^ k` if `a`
times the denominator of the quotient is less than its numerator times `2 ^ k`. -/
theorem Class.lt_sumError {classes : List Class} {a k : ℕ} (hproper : Class.Proper classes)
    (h : a * (Class.quotient classes).2 < (Class.quotient classes).1 * 2 ^ k) :
    (a : ℚ≥0) / 2 ^ k < Class.sumError classes := by
  rw [Class.sumError_eq_quotient hproper,
    div_lt_div_iff₀ (by positivity) (Class.quotient_pos hproper)]
  exact_mod_cast h

/-- **The sum as a fraction.** The errors sum to `a / 2 ^ k` if the numerator of the quotient,
times `2 ^ k`, is `a` times its denominator. -/
theorem Class.sumError_eq {classes : List Class} {a k : ℕ} (hproper : Class.Proper classes)
    (h : (Class.quotient classes).1 * 2 ^ k = a * (Class.quotient classes).2) :
    Class.sumError classes = (a : ℚ≥0) / 2 ^ k := by
  rw [Class.sumError_eq_quotient hproper,
    div_eq_div_iff (Class.quotient_pos hproper).ne' (by positivity)]
  exact_mod_cast h

/-! ## Powers of two -/

/-- `a / 2 ^ (k + j)` is at most `1 / 2 ^ k` if `a` is at most `2 ^ j`. -/
theorem div_two_pow_add_le {a : ℚ≥0} {j : ℕ} (k : ℕ) (h : a ≤ 2 ^ j) :
    a / 2 ^ (k + j) ≤ 1 / 2 ^ k := by
  rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `1 / 2 ^ k` is at most `a / 2 ^ (k + j)` if `a` is at least `2 ^ j`. -/
theorem le_div_two_pow_add {a : ℚ≥0} {j : ℕ} (k : ℕ) (h : 2 ^ j ≤ a) :
    1 / 2 ^ k ≤ a / 2 ^ (k + j) := by
  rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-! ## The stages -/

/-- The classes of the binary circuit of some counts, and none without a binary circuit. -/
def Counts.binaryClasses (c : Counts) : List Class := (c.binary.map BinaryCounts.classes).getD []

/-- **The sum of the terms, stage by stage**: the errors of the terms of some counts sum to the
sums of the third stage, the fourth, the fifth, the binary circuit, the ring switch and the
opening. -/
theorem Counts.sum_error_terms (c : Counts) :
    (c.terms.map Term.error).sum
      = Class.sumError c.pallas + Class.sumError c.bitSumcheck + Class.sumError c.bitz
        + Class.sumError c.binaryClasses + Class.sumError c.ringSwitch
        + Class.sumError c.opening := by
  show Class.sumError c.classes = _
  rw [Counts.classes, Class.sumError_append, Class.sumError_append, Class.sumError_append,
    Class.sumError_append, Class.sumError_append]
  rfl

/-! ## The pair events -/

/-- **An event of two queries, with at most `bound` queries**: its chance in the formula,
`C(budget, 2) / 2 ^ 256`, is `budget * bound / (2 * 2 ^ 256)` at most. -/
theorem pairError_le {budget bound : ℕ} (h : budget ≤ bound) :
    pairError budget ≤ (budget : ℚ≥0) * bound / (2 * 2 ^ 256) := by
  have hchoose : budget.choose 2 * 2 ≤ budget * bound := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans h))
  rw [pairError, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : ((budget.choose 2 * 2 : ℕ) : ℚ≥0) ≤ ((budget * bound : ℕ) : ℚ≥0) :=
    Nat.cast_le.mpr hchoose
  push_cast at hcast ⊢
  calc (budget.choose 2 : ℚ≥0) * (2 * 2 ^ 256) = (budget.choose 2 : ℚ≥0) * 2 * 2 ^ 256 :=
        (mul_assoc _ _ _).symm
    _ ≤ budget * bound * 2 ^ 256 := mul_le_mul_of_nonneg_right hcast (by positivity)

end PQZcash.Hinoki.Composition

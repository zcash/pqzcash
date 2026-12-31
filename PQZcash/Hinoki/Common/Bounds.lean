module

public import PQZcash.Hinoki.Common.Game

@[expose] public section

/-!
# Round sizes for the compact opening

Use the actual work bits and number of challenges of each S1 round.
The list bounds still cover the full padded message space. The ratios
here concern individual rounds. Applying them to a random oracle game
also requires identifying the set fixed before each challenge.
-/

namespace PQZcash.Hinoki.Common

open Beep Beep.Analysis
open PQZcash.Hinoki.Composition (Term)

theorem binding_term (s : Schedule) :
    (bindingWay s.policy).term = s.term .binding := rfl

def Schedule.checkRounds (s : Schedule) (bits : ℕ) : Bool :=
  decide (∀ r ∈ rounds s.policy, s.work r ≤ 64 ∧ 0 < s.space r ∧
    (s.term r).set * 2 ^ bits ≤ s.space r * 2 ^ s.work r)

open scoped ENNReal NNRat
open PQZcash.Hinoki.Composition (bound_mul bound_natCast bound_error)

/-- For the binding challenge and the digest events the denominator is
the same, so the check can use natural numbers throughout. -/
def Schedule.bindingAndTreeNumerator (s : Schedule) (q : ℕ) : ℕ :=
  q * (s.term .binding).set + 6 * (q * (q - 1) / 2)

theorem bindingAndTreeError_eq (s : Schedule) (q : ℕ) :
    bindingAndTreeError s.policy q =
      (s.bindingAndTreeNumerator q : ℝ≥0∞) / 2 ^ 256 := by
  rw [bindingAndTreeError, binding_term s, bound_mul, bound_natCast, bound_error _
    (show (s.term .binding).space ≠ 0 from by change (2 ^ 128 : ℕ) ^ 2 ≠ 0; positivity)]
  have eq : (s.term .binding).space * 2 ^ (s.term .binding).work = 2 ^ 256 := by
    change (2 ^ 128 : ℕ) ^ 2 * 2 ^ 0 = _
    decide
  rw [eq, Schedule.bindingAndTreeNumerator, ← Nat.choose_two_right, Nat.cast_add,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  simp only [div_eq_mul_inv, add_mul, mul_assoc]

/-- Check the actual row counts, all per-round ratios including work, and
the binding and tree contribution at a budget of 2^64 queries. -/
def Schedule.profile (bits : ℕ) (s : Schedule) : ℕ × ℕ × ℕ × Bool × Bool :=
  (s.first.queries, s.second.queries, (rounds s.policy).length, s.checkRounds bits,
    decide (s.bindingAndTreeNumerator (2 ^ 64) ≤ 2 ^ 130))

theorem compact_error_bound :
    (schedule? 15 29076 #v[0xef, 18, 4, 0x76, 3, 0x38]).map (Schedule.profile 125) =
      some (37, 28, 27, true, true) := by
  decide +kernel

theorem default_error_bound :
    (schedule? 16 33427 #v[0xf0, 18, 4, 6, 4, 7]).map (Schedule.profile 128) =
      some (39, 34, 30, true, true) := by
  decide +kernel

end PQZcash.Hinoki.Common

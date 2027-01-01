module

public import PQZcash.Polynomial.AgreeTest

@[expose] public section

/-!
# A computed test of the set of a round of the sumcheck of a polynomial in several variables

`Sumcheck.ofMvPolynomial P` is the honest side of the sumcheck of a polynomial of Mathlib, and
the set of a round (`Sumcheck.roundSet`) is `agreeSet` of the round's polynomial and the honest
one. Neither is computed. For rounds that send two coefficients (`quadraticRound`) and a
polynomial of degree at most 2 in each variable, this file tests the set through values
(`agreeTest`).

* `cubeSum`, `partialSum_eq_cubeSum`: the true claim after some challenges, from a function
  that gives the polynomial's values: the sum over the cube of the variables that are left.
* `quadraticAt`, `quadraticClaimAfter`: the value of a round's polynomial and the claim after
  some rounds, computed.
* `quadraticRoundTest`, `quadraticRoundTest_iff`: the test of the set of a round, for three
  distinct points or more.
-/

namespace PQZcash.Polynomial

open MvPolynomial Finset

variable {F : Type*} [Field F] {n : ℕ}

/-! ## The true claim, from the values of the polynomial -/

/-- **The sum over the cube of the variables that are left**, for a function of the point: the
first variables are set to the challenges, and the others run over the vertices. Challenges
past the variables are left out. It is a sum of `2 ^ m` values for `m` variables left, taken
as the sum of their list. -/
def cubeSum : (n : ℕ) → ((Fin n → F) → F) → List F → F
  | 0, g, _ => (List.ofFn fun i : Fin (2 ^ 0) => g (vertex i)).sum
  | n + 1, g, [] => (List.ofFn fun i : Fin (2 ^ (n + 1)) => g (vertex i)).sum
  | n + 1, g, x :: rs => cubeSum n (fun s => g (Fin.cons x s)) rs

/-- **The true claim after the challenges is the computed sum**, for the function that gives
the polynomial's values. -/
theorem partialSum_eq_cubeSum (P : MvPolynomial (Fin n) F) (rs : List F) :
    partialSum n P rs = cubeSum n (fun s => eval s P) rs := by
  induction n generalizing rs with
  | zero =>
    show ∑ i : Fin (2 ^ 0), eval (vertex i) P = _
    exact (List.sum_ofFn (f := fun i : Fin (2 ^ 0) => eval (vertex i) P)).symm
  | succ n ih =>
    cases rs with
    | nil =>
      show ∑ i : Fin (2 ^ (n + 1)), eval (vertex i) P = _
      exact (List.sum_ofFn (f := fun i : Fin (2 ^ (n + 1)) => eval (vertex i) P)).symm
    | cons x rs =>
      rw [partialSum, cubeSum, ih]
      exact congrArg (fun g => cubeSum n g rs) (funext fun s => eval_fixFirst x P s)

/-- The honest polynomial of a round past the variables is zero. -/
theorem roundPolynomial_of_le (P : MvPolynomial (Fin n) F) (rs : List F) (h : n ≤ rs.length) :
    roundPolynomial n P rs = 0 := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    cases rs with
    | nil => exact absurd h (by simp)
    | cons x rs => exact ih (fixFirst x P) rs (by simpa using h)

/-! ## The rounds that send two coefficients -/

/-- The value at `x` of the polynomial of a round that sends two coefficients
(`quadraticRound`). -/
def quadraticAt (c : F) (m : QuadraticMessage F) (x : F) : F :=
  c * x + m.constant * (1 - 2 * x) + m.quadratic * (x * (x - 1))

/-- The claim after the rounds that send two coefficients, from the first claim, the
coefficients and the challenges (`claimAfter quadraticRound`). -/
def quadraticClaimAfter (c : F) : List (QuadraticMessage F) → List F → F
  | [], _ => c
  | _ :: _, [] => c
  | m :: ms, x :: xs => quadraticClaimAfter (quadraticAt c m x) ms xs

/-- The claim after the rounds is the computed one. -/
theorem claimAfter_quadraticRound (c : F) (ms : List (QuadraticMessage F)) (xs : List F) :
    claimAfter quadraticRound c ms xs = quadraticClaimAfter c ms xs := by
  induction ms generalizing c xs with
  | nil => rfl
  | cons m ms ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [claimAfter, quadraticClaimAfter, eval_quadraticRound, ih]
      rfl

variable [DecidableEq F]

/-- **The test of the set of a round** of a sumcheck whose rounds send two coefficients, through
values: `claimAt` gives the true claim after some challenges, and the honest polynomial of the
round after `rs` has at `t` the true claim after `rs` and `t`, or zero past the `rounds`
rounds. The round's polynomial is the one of its message with the claim after the rounds
before. There is no set without a message for the round. -/
def quadraticRoundTest (points : List F) (claimAt : List F → F) (rounds : ℕ) (c : F)
    (ms : List (QuadraticMessage F)) (rs : List F) (x : F) : Bool :=
  match ms[rs.length]? with
  | some m =>
    agreeTest points (quadraticAt (quadraticClaimAfter c ms rs) m)
      (fun t => if rs.length < rounds then claimAt (rs ++ [t]) else 0) x
  | none => false

/-- **The test decides the set of a round of the sumcheck of a polynomial** of degree at most 2
in each variable, for three distinct points or more and a function that gives the
polynomial's values. -/
theorem quadraticRoundTest_iff {P : MvPolynomial (Fin n) F} (hdegree : ∀ j, P.degreeOf j ≤ 2)
    {points : List F} (hnodup : points.Nodup) (hlength : 2 < points.length)
    {g : (Fin n → F) → F} (hg : ∀ s, g s = eval s P) (c : F)
    (ms : List (QuadraticMessage F)) (rs : List F) (x : F) :
    quadraticRoundTest points (cubeSum n g) n c ms rs x = true
      ↔ x ∈ (Sumcheck.ofMvPolynomial P hdegree).roundSet quadraticRound c ms rs := by
  have hgP : g = fun s => eval s P := funext hg
  unfold quadraticRoundTest Sumcheck.roundSet
  cases ms[rs.length]? with
  | none => simp
  | some m =>
    have hq : (roundPolynomial n P rs).natDegree ≤ 2 := by
      by_cases h : rs.length < n
      · exact natDegree_roundPolynomial_le P hdegree rs h
      · rw [roundPolynomial_of_le P rs (not_lt.mp h), _root_.Polynomial.natDegree_zero]
        exact Nat.zero_le 2
    refine agreeTest_iff (natDegree_quadraticRound_le _ _) hq hnodup hlength (fun t => ?_)
      (fun t => ?_) x
    · rw [eval_quadraticRound, claimAfter_quadraticRound]
      rfl
    · show (if rs.length < n then cubeSum n g (rs ++ [t]) else 0)
        = (roundPolynomial n P rs).eval t
      split
      · next h => rw [eval_roundPolynomial P rs t h, partialSum_eq_cubeSum, hgP]
      · next h =>
        rw [roundPolynomial_of_le P rs (not_lt.mp h), _root_.Polynomial.eval_zero]

end PQZcash.Polynomial

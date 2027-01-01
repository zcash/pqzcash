module

public import PQZcash.Hinoki.Soundness.Pallas.Gate

@[expose] public section

/-!
# The polynomials of the third stage's sumchecks, by their lists of coefficients

The set of a round of a sumcheck is `agreeSet` of the polynomial that the round sent and the
honest polynomial of the round. Both are polynomials of Mathlib, whose equality and values are
not computed. This file computes with the lists of their coefficients, from the constant one
up (`ofCoefficients`), and so decides the set with no condition on the degree: the degree of
the gate sumcheck is a number of the relation, with no bound below the size of the field, so a
test through the values at as many points as the degree has no points to take for an arbitrary
key.

* `evalCoefficients`, `sameCoefficients`, `addCoefficients`, `mulCoefficients`,
  `sumCoefficients`, `prodCoefficients`: the value, the equality as polynomials, and the sums
  and products of lists of coefficients, each with the lemma that `ofCoefficients` takes it to
  the same of the polynomials.
* `agreeCoefficientsTest`, `agreeCoefficientsTest_iff`: the test of `agreeSet` of two lists'
  polynomials.
* `sentCoefficients`, `quadraticCoefficients`: the coefficients of the polynomial that a round
  of the gate sumcheck sent (`sentPolynomial`), and of a round that sends two coefficients
  (`quadraticRound`).
* `tablesRound`, `productRound`: the coefficients of the honest polynomials of
  `tablesSumcheck` and `productSumcheck`.
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial

local notation "Fp" => PallasBaseField

/-! ## Lists of coefficients -/

/-- The value at `x` of the polynomial with the given coefficients, from the last coefficient
down. -/
def evalCoefficients (coefficients : List Fp) (x : Fp) : Fp :=
  coefficients.foldr (fun c value => c + x * value) 0

/-- The value of the polynomial of a list of coefficients is the computed one. -/
theorem eval_ofCoefficients (coefficients : List Fp) (x : Fp) :
    (ofCoefficients coefficients).eval x = evalCoefficients coefficients x := by
  induction coefficients with
  | nil => simp [ofCoefficients, evalCoefficients]
  | cons c coefficients ih =>
    rw [ofCoefficients, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih]
    rfl

/-- Whether every coefficient of a list is zero. -/
def zeroCoefficients (coefficients : List Fp) : Bool :=
  coefficients.all fun c => c == 0

/-- The polynomial of a list of coefficients is zero exactly if every coefficient is. -/
theorem ofCoefficients_eq_zero_iff (coefficients : List Fp) :
    ofCoefficients coefficients = 0 ↔ zeroCoefficients coefficients = true := by
  rw [zeroCoefficients, List.all_eq_true]
  constructor
  · intro h c hc
    exact beq_iff_eq.mpr (eq_zero_of_ofCoefficients_eq_zero h c hc)
  · intro h
    induction coefficients with
    | nil => rfl
    | cons c coefficients ih =>
      rw [ofCoefficients, beq_iff_eq.mp (h c (List.mem_cons_self ..)),
        ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'), map_zero, mul_zero, add_zero]

/-- Whether two lists are the coefficients of the same polynomial: they are the same as far as
both go, and the rest of the longer one is zero. -/
def sameCoefficients : List Fp → List Fp → Bool
  | [], right => zeroCoefficients right
  | a :: left, [] => zeroCoefficients (a :: left)
  | a :: left, b :: right => a == b && sameCoefficients left right

/-- **Two lists have the same polynomial exactly if the computed comparison holds.** -/
theorem ofCoefficients_eq_iff : ∀ left right : List Fp,
    ofCoefficients left = ofCoefficients right ↔ sameCoefficients left right = true
  | [], right => by
    rw [sameCoefficients, ← ofCoefficients_eq_zero_iff, eq_comm]
    rfl
  | a :: left, [] => by
    rw [sameCoefficients, ← ofCoefficients_eq_zero_iff]
    rfl
  | a :: left, b :: right => by
    rw [sameCoefficients, Bool.and_eq_true, beq_iff_eq, ← ofCoefficients_eq_iff left right,
      ofCoefficients, ofCoefficients]
    constructor
    · intro h
      have hconstant : a = b := by
        have := congrArg (fun p => p.coeff 0) h
        simpa using this
      rw [hconstant, add_right_inj] at h
      exact ⟨hconstant, mul_left_cancel₀ Polynomial.X_ne_zero h⟩
    · rintro ⟨rfl, h⟩
      rw [h]

/-- The coefficients of the sum of two polynomials. -/
def addCoefficients : List Fp → List Fp → List Fp
  | [], right => right
  | a :: left, [] => a :: left
  | a :: left, b :: right => (a + b) :: addCoefficients left right

/-- The polynomial of the sum of two lists is the sum of their polynomials. -/
theorem ofCoefficients_add : ∀ left right : List Fp,
    ofCoefficients (addCoefficients left right) = ofCoefficients left + ofCoefficients right
  | [], right => by
    rw [addCoefficients]
    exact (zero_add _).symm
  | a :: left, [] => by
    rw [addCoefficients]
    exact (add_zero _).symm
  | a :: left, b :: right => by
    rw [addCoefficients, ofCoefficients, ofCoefficients_add left right, ofCoefficients,
      ofCoefficients, map_add]
    ring

/-- The coefficients of a polynomial times a constant. -/
def scaleCoefficients (c : Fp) (coefficients : List Fp) : List Fp :=
  coefficients.map fun a => c * a

/-- The polynomial of a scaled list is the constant times the list's polynomial. -/
theorem ofCoefficients_scale (c : Fp) (coefficients : List Fp) :
    ofCoefficients (scaleCoefficients c coefficients)
      = Polynomial.C c * ofCoefficients coefficients := by
  induction coefficients with
  | nil => simp [scaleCoefficients, ofCoefficients]
  | cons a coefficients ih =>
    rw [scaleCoefficients] at ih ⊢
    rw [List.map_cons, ofCoefficients, ih, ofCoefficients, map_mul]
    ring

/-- The coefficients of the product of two polynomials. -/
def mulCoefficients : List Fp → List Fp → List Fp
  | [], _ => []
  | a :: left, right =>
    addCoefficients (scaleCoefficients a right) (0 :: mulCoefficients left right)

/-- The polynomial of the product of two lists is the product of their polynomials. -/
theorem ofCoefficients_mul : ∀ left right : List Fp,
    ofCoefficients (mulCoefficients left right) = ofCoefficients left * ofCoefficients right
  | [], right => by
    rw [mulCoefficients]
    exact (zero_mul _).symm
  | a :: left, right => by
    rw [mulCoefficients, ofCoefficients_add, ofCoefficients_scale, ofCoefficients,
      ofCoefficients_mul left right, map_zero, zero_add, ofCoefficients]
    ring

/-- The coefficients of the sum of the polynomials of a list of lists. -/
def sumCoefficients (polynomials : List (List Fp)) : List Fp :=
  polynomials.foldr addCoefficients []

/-- The polynomial of the sum of lists is the sum of their polynomials. -/
theorem ofCoefficients_sum (polynomials : List (List Fp)) :
    ofCoefficients (sumCoefficients polynomials) = (polynomials.map ofCoefficients).sum := by
  induction polynomials with
  | nil => rfl
  | cons p polynomials ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← ofCoefficients_add]
    rfl

/-- The coefficients of the product of the polynomials of a list of lists. -/
def prodCoefficients (polynomials : List (List Fp)) : List Fp :=
  polynomials.foldr mulCoefficients [1]

/-- The polynomial of the product of lists is the product of their polynomials. -/
theorem ofCoefficients_prod (polynomials : List (List Fp)) :
    ofCoefficients (prodCoefficients polynomials) = (polynomials.map ofCoefficients).prod := by
  induction polynomials with
  | nil => simp [prodCoefficients, ofCoefficients]
  | cons p polynomials ih =>
    rw [List.map_cons, List.prod_cons, ← ih, ← ofCoefficients_mul]
    rfl

/-! ## The test of `agreeSet` -/

/-- **The test of `agreeSet` for the polynomials of two lists of coefficients**: the lists are
not the coefficients of the same polynomial, and the two values at `x` are the same. -/
def agreeCoefficientsTest (left right : List Fp) (x : Fp) : Bool :=
  !sameCoefficients left right && evalCoefficients left x == evalCoefficients right x

/-- **The test decides `agreeSet`**, for any two lists of coefficients: no bound on a degree
and no points are needed. -/
theorem agreeCoefficientsTest_iff (left right : List Fp) (x : Fp) :
    agreeCoefficientsTest left right x = true
      ↔ x ∈ agreeSet (ofCoefficients left) (ofCoefficients right) := by
  rw [mem_agreeSet, ne_eq, ofCoefficients_eq_iff, eval_ofCoefficients, eval_ofCoefficients,
    agreeCoefficientsTest, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.not_eq_true]

/-! ## The polynomials that the rounds sent -/

/-- The higher terms of a round's polynomial, from their coefficients: the coefficients from
the given power on, less their sum times the variable. -/
theorem higherTerms_eq (coefficients : List Fp) (power : ℕ) :
    higherTerms coefficients power
      = Polynomial.X ^ power * ofCoefficients coefficients
        - Polynomial.C coefficients.sum * Polynomial.X := by
  induction coefficients generalizing power with
  | nil => simp [higherTerms, ofCoefficients]
  | cons c coefficients ih =>
    rw [higherTerms, ih, ofCoefficients, List.sum_cons, map_add]
    ring

/-- **The coefficients of the polynomial that a round of the gate sumcheck sent**
(`sentPolynomial`), for the claim before the round and the round's coefficients: the constant
one, the linear one that the claim gives, and those of the powers from 2 on. -/
def sentCoefficients (claim : Fp) (coefficients : List Fp) : List Fp :=
  coefficients.headD 0
    :: (claim - 2 * coefficients.headD 0 - (coefficients.drop 1).sum)
    :: coefficients.drop 1

/-- The polynomial of the computed coefficients is the polynomial that the round sent. -/
theorem ofCoefficients_sent (claim : Fp) (coefficients : List Fp) :
    ofCoefficients (sentCoefficients claim coefficients) = sentPolynomial claim coefficients := by
  rw [sentCoefficients, sentPolynomial, higherTerms_eq, ofCoefficients, ofCoefficients, map_sub,
    map_sub, map_mul]
  simp only [map_ofNat]
  ring

/-- **The coefficients of the polynomial of a round that sends two coefficients**
(`quadraticRound`): the constant one, the linear one that the claim gives, and the quadratic
one. -/
def quadraticCoefficients (claim : Fp) (m : QuadraticMessage Fp) : List Fp :=
  [m.constant, claim - 2 * m.constant - m.quadratic, m.quadratic]

/-- The polynomial of the computed coefficients is the round's polynomial. -/
theorem ofCoefficients_quadratic (claim : Fp) (m : QuadraticMessage Fp) :
    ofCoefficients (quadraticCoefficients claim m) = quadraticRound claim m := by
  simp only [quadraticCoefficients, quadraticRound, ofCoefficients, mul_zero, add_zero]
  ring

/-! ## The honest polynomials -/

/-- A sum over the numbers below a bound is the sum of the list of its terms. -/
theorem sum_range_eq_sum_map {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range m, f j = ((List.range m).map f).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]

/-- The coefficients of the entry of a folded table, as a polynomial in the challenge
(`foldPolynomial`). -/
def foldCoefficients (table : ℕ → Fp) (j : ℕ) : List Fp :=
  [table (2 * j), table (2 * j + 1) - table (2 * j)]

/-- The polynomial of the computed coefficients is the entry of the folded table. -/
theorem ofCoefficients_fold (table : ℕ → Fp) (j : ℕ) :
    ofCoefficients (foldCoefficients table j) = foldPolynomial table j := by
  simp only [foldCoefficients, foldPolynomial, ofCoefficients, mul_zero, add_zero, map_sub]
  ring

/-- **The coefficients of the honest polynomial of a round of the sumcheck of a sum of
products of tables** (`tablesSumcheck`), after the challenges `rs`: every table that the
challenges leave is folded at the variable, the folds of a group are multiplied, and the
products are added over the groups and the entries. -/
def tablesRound (bits : ℕ) (groups : List (List (ℕ → Fp))) (rs : List Fp) : List Fp :=
  sumCoefficients ((List.range (2 ^ (bits - rs.length - 1))).map fun j =>
    sumCoefficients (groups.map fun group =>
      prodCoefficients (group.map fun table => foldCoefficients (tableAt rs table) j)))

/-- **The polynomial of the computed coefficients is the honest polynomial of the round.** -/
theorem ofCoefficients_tablesRound (bits d : ℕ) (groups : List (List (ℕ → Fp)))
    (hd : ∀ group ∈ groups, group.length ≤ d) (rs : List Fp) :
    ofCoefficients (tablesRound bits groups rs) = (tablesSumcheck bits d groups hd).poly rs := by
  show _ = ∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
    (groups.map fun group =>
      (group.map fun table => foldPolynomial (tableAt rs table) j).prod).sum
  rw [tablesRound, ofCoefficients_sum, sum_range_eq_sum_map, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, ofCoefficients_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun group _ => ?_
  rw [Function.comp_apply, ofCoefficients_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun table _ => ?_
  rw [Function.comp_apply, ofCoefficients_fold]

/-- **The coefficients of the honest polynomial of a round of the sumcheck of the products of
two tables** (`productSumcheck`), after the challenges `rs`: both tables that the challenges
leave are folded at the variable, and the products of the folds are added over the entries. -/
def productRound (bits : ℕ) (a b : ℕ → Fp) (rs : List Fp) : List Fp :=
  sumCoefficients ((List.range (2 ^ (bits - rs.length - 1))).map fun j =>
    mulCoefficients (foldCoefficients (tableAt rs a) j) (foldCoefficients (tableAt rs b) j))

/-- **The polynomial of the computed coefficients is the honest polynomial of the round.** -/
theorem ofCoefficients_productRound (bits : ℕ) (a b : ℕ → Fp) (rs : List Fp) :
    ofCoefficients (productRound bits a b rs) = (productSumcheck bits a b).poly rs := by
  show _ = ∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
    foldPolynomial (tableAt rs a) j * foldPolynomial (tableAt rs b) j
  rw [productRound, ofCoefficients_sum, sum_range_eq_sum_map, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, ofCoefficients_mul, ofCoefficients_fold, ofCoefficients_fold]

end PQZcash.Hinoki.Pallas

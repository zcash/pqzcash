module

public import PQZcash.Hinoki.ZK.PallasSum

@[expose] public section

/-!
# The round polynomial of the gate sumcheck, as computed coefficients

`roundPoly` of `PallasSum` is a `Polynomial`, whose operations do not compute. The prover of
the model sends its coefficients, so through `roundPoly` alone the clear values of a round of
row 3 would not be computable. This file computes the same coefficients on lists, as the Rust does
(`add_coefficients`, `pallas_gate_sumcheck/mod.rs:304-330`, zakura-core at `aebabca8`).

* `mulLine`: the coefficients of a polynomial times a line `a + X * b`, in one pass.
* `lineCoeffs`: the coefficients of a product of lines.
* `roundCoeff`: coefficient `k` of the round polynomial, and `roundCoeff_eq`: it is
  `(roundPoly ds m T).coeff k`. Its sums are sums of lists, so the definition reads no proof
  of Mathlib's finite sums.
* `sentRound`: the coefficients that a round sends, and `sentRound_eq`: they are
  `sentCoeffs d (roundPoly ds m T)`.

`PallasBridge.clearOf` uses `sentRound`, and the invariant of the replay is proved through
`sentRound_eq` and the lemmas about `roundPoly`.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset Polynomial

section Coeffs

variable {K : Type} [CommRing K]

/-- The coefficients of `c * (a + X * b)` for the coefficients `c`, with `r` added to the
constant one. Coefficient `k` is `c k * a + c (k - 1) * b`, and `r` carries the second term to
the next position (`pallas_gate_sumcheck/mod.rs:319-322`). -/
def mulLine (a b : K) : K → List K → List K
  | r, [] => [r]
  | r, c :: cs => (c * a + r) :: mulLine a b (c * b) cs

/-- The coefficients of the product of the first `n` lines `a j + X * b j`. -/
def lineCoeffs (a b : ℕ → K) : ℕ → List K
  | 0 => [1]
  | n + 1 => mulLine (a n) (b n) 0 (lineCoeffs a b n)

/-- Coefficient `k` of `mulLine a b r c` is `c (k - 1) * b + c k * a`, with the carry `r` in place
of the first term at `k = 0`. Matched with `coeff_mul_line` in the induction step of
`getD_lineCoeffs`. -/
theorem getD_mulLine (a b : K) : ∀ (c : List K) (r : K) (k : ℕ),
    (mulLine a b r c).getD k 0 =
      (if k = 0 then r else c.getD (k - 1) 0 * b) + c.getD k 0 * a
  | [], r, k => by
    cases k <;> simp [mulLine]
  | c :: cs, r, 0 => by
    simp [mulLine, add_comm]
  | c :: cs, r, k + 1 => by
    rw [mulLine, List.getD_cons_succ, getD_mulLine a b cs (c * b) k]
    cases k <;> simp

/-- Coefficient `k` of a polynomial times a line. -/
theorem coeff_mul_line (P : K[X]) (a b : K) (k : ℕ) :
    (P * (C a + X * C b)).coeff k =
      (if k = 0 then 0 else P.coeff (k - 1) * b) + P.coeff k * a := by
  rw [mul_add, coeff_add, coeff_mul_C, add_comm, ← mul_assoc, mul_comm P X, mul_assoc,
    ← mul_assoc X]
  congr 1
  cases k with
  | zero => simp
  | succ k => simp [mul_assoc, coeff_X_mul, coeff_mul_C]

/-- The list `lineCoeffs` has the coefficients of the product of the lines. -/
theorem getD_lineCoeffs (a b : ℕ → K) : ∀ (n k : ℕ),
    (lineCoeffs a b n).getD k 0 = (∏ j ∈ range n, (C (a j) + X * C (b j))).coeff k
  | 0, k => by
    cases k <;> simp [lineCoeffs, coeff_one]
  | n + 1, k => by
    rw [lineCoeffs, getD_mulLine, prod_range_succ, coeff_mul_line, getD_lineCoeffs a b n,
      getD_lineCoeffs a b n]

/-- Coefficient `k` of the round polynomial on tables of `2 ^ (m + 1)` entries, computed from
the coefficients of the products of lines (`add_coefficients`,
`pallas_gate_sumcheck/mod.rs:304-330`). -/
def roundCoeff (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) (k : ℕ) : K :=
  ((List.range ds.length).map fun g => ((List.range (2 ^ m)).map fun i =>
    (lineCoeffs (fun j => T g j (2 * i)) (fun j => T g j (2 * i + 1) - T g j (2 * i))
      (ds.getD g 0)).getD k 0).sum).sum

/-- **The computed coefficients are those of `roundPoly`.** -/
theorem roundCoeff_eq (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) (k : ℕ) :
    roundCoeff ds m T k = (roundPoly ds m T).coeff k := by
  simp only [roundCoeff, roundPoly, finsetSum_coeff, getD_lineCoeffs, sum_map_range']

/-- The coefficients that a round with `d` messages sends, computed: the constant one, then
those of `X ^ 2` up to `X ^ d` (`pallas_gate_sumcheck/mod.rs:197-211`). -/
def sentRound (d : ℕ) (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) : Fin d → K :=
  fun k => if (k : ℕ) = 0 then roundCoeff ds m T 0 else roundCoeff ds m T (k + 1)

/-- **The computed messages of a round are the sent coefficients of `roundPoly`.** -/
theorem sentRound_eq (d : ℕ) (ds : List ℕ) (m : ℕ) (T : ℕ → ℕ → ℕ → K) :
    sentRound d ds m T = sentCoeffs d (roundPoly ds m T) := by
  funext k
  simp only [sentRound, sentCoeffs, roundCoeff_eq]

end Coeffs

end PQZcash.Hinoki.ZK.Checks

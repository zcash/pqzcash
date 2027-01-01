module

public import PQZcash.Hinoki.Common.Decode.Size
public import PQZcash.Hinoki.Common.Decode.Select

@[expose] public section

/-!
# Work of a first-level decode in a weighted arithmetic model

The model charges for dense interpolation by the actual matrix
dimensions, for basis conversion and row checks, and for joining and
deduplication. The remaining work of the packed decoder is parameterized
by a polynomial here. `Decode.Backend` supplies a concrete meter for the
root searches and proves the bound for that meter.

The number of calls depends on the data. The instrumented program below
uses the lengths of the decoded lists and the actual products at joins.
Its first projection is exactly the program used by the extractor.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields PQZcash.Coding Beep Beep.Analysis

section Prices

variable {R : Type} [CommSemiring R]

/-- Construction of the interpolation monomials, constraints and matrix.
The multiplicity and degree are those of the executable selector. -/
def matrixPrice (n m d r c : R) : R :=
  (d + 1)^2 + n * (m + 1)^2 + r * c * (d + m + 1)^2

def gsPrice (n m d r c extra : R) : R :=
  matrixPrice n m d r c + (r + c + 1)^3 + extra

/-- Testing a batch of messages with at most w lanes each. Include
the coefficient dot products at every position and pairwise comparisons
of messages for the list deduplication. -/
def batchPrice (n k w count : R) : R :=
  count * (n * (w + 1) * (k + 128)^2 + (count + 1) * (k * w + 1))

/-- One new lane. The single-lane call and conversion are shared by
every prefix. -/
def stepPrice (n k w decoded pairs backend : R) : R :=
  backend + (k + 1)^3 + decoded * (k + 1)^2 +
    batchPrice n k 1 decoded + pairs * (k * w + 1) + batchPrice n k w pairs

/-- A common polynomial upper envelope for all lanes. -/
def backendLimit (x : R) : R :=
  let m := x^2 + 2
  128 + x + x + m + m * x + x * (x^2 + 3)^2 + (m * x + 1)^2

def perLane (x extra : R) : R :=
  let m := x^2 + 2
  let d := m * x
  let l := x^2 + 65536
  stepPrice x x x l ((l + 1) * l)
    (gsPrice x m d (x * (x^2 + 3)^2) ((d + 1)^2) extra)

end Prices

def backendSize (s : Setting) : ℕ :=
  128 + s.code.positions + 2 ^ s.rank + m s + degree s + rows s + cols s

/-- A packed decoder with a work counter. Keeping the results together
lets the meter consume the actual candidates from the timed run. -/
structure BackendWork where
  run : (s : Setting) → (Fin s.code.positions → F128) → List Poly × ℕ
  correct : ∀ s u, (run s u).1 = decode s u

/-- The cost bound must hold uniformly over every received lane, including
lanes with no nearby polynomial. -/
def BackendBound (work : BackendWork) (price : Polynomial ℕ) : Prop :=
  ∀ (s : Setting), s.Valid → 1 < 2 ^ s.rank → ∀ u,
    (work.run s u).2 ≤ gsPrice s.code.positions (m s) (degree s) (rows s) (cols s)
      (price.eval (backendSize s))

variable (work : BackendWork) (s : Setting) (u : s.Word)

/-- Return the surviving prefixes and their work charge. -/
def meter : ℕ → List Message × ℕ
  | 0 => ([[]], 0)
  | l + 1 =>
    let (left, cost) := meter l
    let (ps, laneCost) := work.run s (fun i => u i l)
    let bs := basis s
    let right := keep s 1 (fun i _ => u i l)
      (ps.map (coefficients bs (2 ^ s.rank)))
    let pairs := left.flatMap fun w => right.map (join s l w)
    (keep s (l+1) u pairs, cost + stepPrice s.code.positions (2 ^ s.rank)
      (l+1) ps.length pairs.length laneCost)

theorem meter_eq (K : ℕ) : (meter work s u K).1 = prefixes s u K := by
  induction K with
  | zero => rfl
  | succ l ih =>
    simp only [meter, prefixes, column, ih, work.correct]

theorem length_column (h : s.Valid) (l : ℕ) :
    (column s u l).length ≤ s.bound := length_keep s h _ _ _

theorem join_count (h : s.Valid) (l : ℕ) :
    ((prefixes s u l).flatMap fun w => (column s u l).map (join s l w)).length ≤
      (s.bound + 1) * s.bound := by
  rw [List.length_flatMap]
  simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul (length_prefixes s h u l) (length_column s u h l)

variable {price : Polynomial ℕ}

theorem price_mono {a b : ℕ} (le : a ≤ b) : price.eval a ≤ price.eval b := by
  induction price using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem meter_bound (hb : BackendBound work price) (h : s.Valid) (hk : 1 < 2 ^ s.rank)
    {x : ℕ} (hn : s.code.positions ≤ x) (K : ℕ) (hw : K ≤ x) :
    (meter work s u K).2 ≤ K * perLane x (price.eval (backendLimit x)) := by
  have k := (dimension_le s).trans hn
  have sl : s.bound ≤ x^2 + 65536 := (list_le s h).trans (by gcongr)
  have hm : m s ≤ x^2 + 2 := (m_le s).trans (by gcongr)
  have hd : degree s ≤ (x^2 + 2) * x := (degree_le s).trans (by gcongr)
  have hr : rows s ≤ x * (x^2 + 3)^2 := (rows_le s).trans (by gcongr)
  have hc : cols s ≤ ((x^2 + 2) * x + 1)^2 := (cols_le s hk).trans (by gcongr)
  have extra : price.eval (backendSize s) ≤ price.eval (backendLimit x) := by
    apply price_mono
    unfold backendSize backendLimit
    dsimp only
    gcongr
  induction K with
  | zero => simp [meter]
  | succ l ih =>
    have dc := (length_decode h hk (fun i => u i l)).trans sl
    have jc : ((prefixes s u l).flatMap fun w => (column s u l).map (join s l w)).length ≤
        (x^2 + 65536 + 1) * (x^2 + 65536) := (join_count s u h l).trans (by gcongr)
    rw [Nat.succ_mul]
    simp only [meter, meter_eq, work.correct]
    refine Nat.add_le_add (ih (by omega)) ?_
    unfold column at jc
    have backend : (work.run s (fun i => u i l)).2 ≤
        gsPrice x (x^2 + 2) ((x^2 + 2) * x) (x * (x^2 + 3)^2)
          (((x^2 + 2) * x + 1)^2) (price.eval (backendLimit x)) := by
      apply (hb s h hk _).trans
      unfold gsPrice matrixPrice
      gcongr
    unfold perLane stepPrice batchPrice
    dsimp only
    gcongr

end PQZcash.Hinoki.Common.Decode

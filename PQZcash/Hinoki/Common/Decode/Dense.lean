module

public import PQZcash.Hinoki.Common.Decode.Size

@[expose] public section

/-!
# Dense interpolation work

Use the in-place Gauss–Jordan reduction from CompPoly. Charge pivot
searches by the matrix area, row updates by the actual number of pivots
and basis reconstruction by the number of free columns.
-/

namespace PQZcash.Hinoki.Common.Decode.Dense

open PQZcash.Fields Beep.Analysis CompPoly CompPoly.DenseMatrix CompPoly.GuruswamiSudan

def elimination (r c pivots free : ℕ) : ℕ :=
  r * c + pivots * (r + 2) * c + (free + 1) * c * (pivots + 1)

theorem elimination_le {r c p f : ℕ} (hp : p ≤ r) (hf : f ≤ c) :
    elimination r c p f ≤ (r + c + 1)^3 := by
  calc
    _ ≤ elimination r c r c := by unfold elimination; gcongr
    _ ≤ _ := by
      unfold elimination
      nlinarith [Nat.zero_le (r^3), Nat.zero_le (c^3), Nat.zero_le (r^2*c), Nat.zero_le (r*c^2),
        Nat.zero_le (r*c)]

def witness (M : DenseMatrix F128) : Option (Array F128) × ℕ :=
  let R := rrefInPlace M
  let free := freeColumns R.matrix.cols R.pivots
  let basis := free.map (basisVectorForFreeColumn R.matrix R.pivots)
  (if basis.size = 0 then none else some (basis.getD 0 #[]),
    elimination M.rows M.cols R.pivots.size free.size)

theorem witness_eq (M : DenseMatrix F128) :
    (witness M).1 = homogeneousWitnessInPlace M := rfl

theorem witness_bound (M : DenseMatrix F128) :
    (witness M).2 ≤ (M.rows + M.cols + 1)^3 := by
  simp only [witness, rrefInPlace_eq, rref_cols]
  apply elimination_le (rref_pivots_size_le_rows M)
  unfold freeColumns
  simp only [List.size_toArray]
  exact (List.length_filter_le _ _).trans List.length_range.le

variable (s : Setting) (u : Fin s.code.positions → F128)

def solve : Option (CBivariate F128) × ℕ :=
  let ps := (received s u).points
  let params := interpolation s
  if params.messageDegree ≤ 1 then
    (some (lowMessageDegreeInterpolation ps params.multiplicity), 0)
  else
    let bs := CompPoly.GuruswamiSudan.interpolationMonomials params
    let kernel := witness (interpolationMatrixOnBasis bs ps params)
    (kernel.1.bind (normalizeInterpolationPolynomialOnBasis? bs), kernel.2)

theorem solve_eq :
    (solve s u).1 = (denseInterpContext F128).interpolate (received s u).points (interpolation s) := by
  unfold solve denseInterpContext denseInterpolate denseInterpolateWithKernel
  dsimp only
  split <;> rfl

theorem solve_bound (hk : 1 < 2 ^ s.rank) :
    (solve s u).2 ≤ (rows s + cols s + 1)^3 := by
  unfold solve
  dsimp only
  split
  · rename_i low
    exact (not_le_of_gt hk low).elim
  · rw [← rows_eq s u, ← cols_eq s hk]
    exact witness_bound (interpolationMatrixOnBasis _ _ _)

end PQZcash.Hinoki.Common.Decode.Dense

module

public import PQZcash.Hinoki.Common.Decode.Lane

@[expose] public section

/-!
# Input sizes of the Guruswami–Sudan calls

These counts can be evaluated on large policies without allocating the
interpolation matrix. The two equalities connect them to CompPoly's
actual arrays. Even with only one unit of integer Johnson gap the
matrix dimensions are bounded by polynomials in the block length.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields PQZcash.Coding Beep Beep.Analysis

open GuruswamiSudan

variable (s : Setting)

def m : ℕ := multiplicity s.code.positions (2 ^ s.rank) s.agreement

def degree : ℕ := m s * s.agreement - 1

def rows : ℕ := s.code.positions * (m s * (m s + 1) / 2)

def cols : ℕ :=
  let k := 2 ^ s.rank
  let l := degree s / (k - 1)
  (l + 1) * (2 * degree s + 2 - (k - 1) * l) / 2

def interpolation :=
  (params s.code.positions (2 ^ s.rank) s.outside).interp

theorem rows_eq (u : Fin s.code.positions → F128) :
    (CompPoly.GuruswamiSudan.interpolationConstraints
      (received s u).points (interpolation s).multiplicity).size = rows s := by
  rw [interpolationConstraints_size, numConstraints, card_constraintIndices]
  simp only [received, Array.size_ofFn]
  rfl

theorem cols_eq (hk : 1 < 2 ^ s.rank) :
    (CompPoly.GuruswamiSudan.interpolationMonomials (interpolation s)).size = cols s := by
  rw [interpolationMonomials_size]
  exact numVars_eq_of_gt_one (D := degree s) hk

theorem dimension_le : 2 ^ s.rank ≤ s.code.positions := by
  unfold Code.positions Setting.rank
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)

theorem m_le : m s ≤ s.code.positions ^ 2 + 2 := by
  simp only [m, multiplicity, pow_two]
  exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _
    ((Nat.sub_le ..).trans (dimension_le s)))) _

theorem degree_le : degree s ≤ (s.code.positions ^ 2 + 2) * s.code.positions :=
  (Nat.sub_le ..).trans (Nat.mul_le_mul (m_le s) (Nat.sub_le ..))

theorem rows_le : rows s ≤ s.code.positions * (s.code.positions ^ 2 + 3) ^ 2 := by
  refine Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans ?_)
  have h := m_le s
  rw [pow_two (s.code.positions ^ 2 + 3)]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem cols_le (hk : 1 < 2 ^ s.rank) :
    cols s ≤ ((s.code.positions ^ 2 + 2) * s.code.positions + 1) ^ 2 := by
  rw [← cols_eq s hk, interpolationMonomials_size]
  change numVars (2 ^ s.rank) (degree s) ≤ _
  apply le_trans (Finset.card_filter_le _ _)
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, pow_two]
  exact Nat.mul_le_mul (Nat.add_le_add_right (degree_le s) 1)
    (Nat.add_le_add_right (degree_le s) 1)

theorem list_le (h : s.Valid) : s.bound ≤ s.code.positions ^ 2 + 65536 := by
  unfold Setting.bound Johnson.threshold
  cases he : s.slack with
  | none =>
    have tab : ∀ r : Fin 17, (defaultJohnson 0 r).list ≤ 65536 := by decide +kernel
    exact (tab ⟨_, Nat.lt_succ_of_le h.range.rate_le⟩).trans (Nat.le_add_left ..)
  | some i =>
    have a := Johnson.agreementAt_le_positions h.range.two_le_rate (h.range.one_le_slack i he)
    simp only [Option.map_some, Option.getD_some, Johnson.johnson_eq, pow_two]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left _
      ((Nat.sub_le ..).trans a)).trans (Nat.le_add_right ..))

end PQZcash.Hinoki.Common.Decode

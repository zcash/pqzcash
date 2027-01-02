module

public import PQZcash.Hinoki.ZK.Disclosures
public import PQZcash.Hinoki.ZK.Novel

@[expose] public section

/-!
# The rows of an opening for the novel basis

`Disclosures` takes every evaluation vector as an abstract tensor point. This file gives the
tensor points of the novel basis and proves that the rows at them are evaluations of lane
polynomials (notes/coverage.md, section 1.2).

## Objects

* `laneWeight a lam` is the coefficient of lane `lam` in the tensor point with directions `a`,
  and `laneVal lam` is the number of the lane. `tens_apply` writes `Level.tens` as a sum over
  the lanes.
* `typeFun β k m y` reads a vector of `m` coefficients against `i ↦ X_(2^k i)(y)`. For `k = 0` it is
  `Novel.evalFun`.
-/

namespace PQZcash.Hinoki.ZK.NovelRows

open LinearMap Module Polynomial Fold Peel Level Disclosures Novel

/-! ## Tensor points in coordinates -/

section Tensor

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- The coefficient of lane `lam` in the tensor point with directions `a`: the product of `a b`
over the set bits `b` of the lane. -/
def laneWeight {L : ℕ} (a : Fin L → B) (lam : Fin L → Fin 2) : B :=
  ∏ b, if lam b = 1 then a b else 1

/-- The number of a lane: bit `b` has weight `2 ^ b`. -/
def laneVal {L : ℕ} (lam : Fin L → Fin 2) : ℕ := ∑ b, (lam b).val * 2 ^ b.val

/-- The weight of the lane `c :: mu` splits off its lowest bit: the factor `a 0` if `c = 1`,
times the weight of `mu` under the other directions. -/
theorem laneWeight_cons {L : ℕ} (a : Fin (L + 1) → B) (c : Fin 2) (mu : Fin L → Fin 2) :
    laneWeight a (Fin.cons c mu) = (if c = 1 then a 0 else 1) * laneWeight (Fin.tail a) mu := by
  simp only [laneWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

/-- A tensor point as a sum over the lanes: lane `lam` has the coefficient `laneWeight a lam`. -/
theorem tens_apply : ∀ {L : ℕ} (a : Fin L → B) (ψ : Dual B M) (v : Tab L M),
    tens a ψ v = ∑ lam, laneWeight a lam * ψ (v lam)
  | 0, a, ψ, v => by
    rw [Fintype.sum_unique]
    simp [tens, laneWeight, tab0]
  | L + 1, a, ψ, v => by
    rw [tens, bracket_apply, tens_apply, tens_apply,
      ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (L + 1) => Fin 2)
        (fun p => laneWeight a (Fin.cons p.1 p.2) * ψ (v (Fin.cons p.1 p.2))) _ fun _ => rfl,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [laneWeight_cons, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Finset.mul_sum, LinearEquiv.coe_coe, unconsTable_apply, mul_assoc]
    simp

/-- With the directions `z ^ 2 ^ b`, lane `lam` has the coefficient `z ^ laneVal lam`. -/
theorem laneWeight_pow {L : ℕ} (z : B) (lam : Fin L → Fin 2) :
    laneWeight (fun b => z ^ 2 ^ (b : ℕ)) lam = z ^ laneVal lam := by
  rw [laneVal, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun b _ => ?_
  generalize lam b = c
  fin_cases c <;> simp

end Tensor

/-! ## The novel basis -/

section Basis

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The basis polynomial of `j + 2^k i` with `j < 2^k` is the product of those of `j` and of
`2^k i`: the index bits of the two are disjoint. -/
theorem Xpoly_add_two_pow_mul {j k : ℕ} (hj : j < 2 ^ k) (i : ℕ) :
    Xpoly β (j + 2 ^ k * i) = Xpoly β j * Xpoly β (2 ^ k * i) := by
  have hi : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
  have h1 : 2 ^ k * i < 2 ^ (k + i) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos k)
  have h2 : j + 2 ^ k * i < 2 ^ (k + i) := by
    calc j + 2 ^ k * i < 2 ^ k * (i + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 2 ^ k * 2 ^ i := Nat.mul_le_mul_left _ hi
      _ = 2 ^ (k + i) := (pow_add 2 k i).symm
  have h3 : j < 2 ^ (k + i) := hj.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right k i))
  rw [Xpoly_eq_prod_range β h2, Xpoly_eq_prod_range β h3, Xpoly_eq_prod_range β h1,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [add_comm j, Nat.testBit_two_pow_mul_add i hj, Nat.testBit_two_pow_mul]
  by_cases hb : b < k
  · simp [hb, not_le.mpr hb]
  · have hjb : j.testBit b = false :=
      Nat.testBit_eq_false_of_lt (hj.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hb)))
    simp [hb, not_lt.mp hb, hjb]

/-- The values functional of a point seen through `k` lane bits: `u ↦ Σ_i u i X_(2^k i)(y)`.
The note calls it a functional of type `k`. -/
noncomputable def typeFun (k m : ℕ) (y : B) : Dual B (Fin m → B) where
  toFun u := ∑ i, u i * (Xpoly β (2 ^ k * i)).eval y
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.mul_sum, mul_assoc]

/-- `typeFun` unfolded: the sum `Σ_i u i X_(2^k i)(y)`. -/
@[simp] theorem typeFun_apply (k m : ℕ) (y : B) (u : Fin m → B) :
    typeFun β k m y u = ∑ i, u i * (Xpoly β (2 ^ k * i)).eval y := rfl

/-- A functional of type `0` is the evaluation functional of the basis. -/
theorem typeFun_zero (m : ℕ) (y : B) : typeFun β 0 m y = evalFun β m y := by
  refine LinearMap.ext fun u => ?_
  simp

end Basis

end PQZcash.Hinoki.ZK.NovelRows

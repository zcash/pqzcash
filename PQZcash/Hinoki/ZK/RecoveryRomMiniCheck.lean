module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.ZK.CompactS
public import PQZcash.Hinoki.ZK.RankCheckComplete

@[expose] public section

/-!
# The tensor weights of one coordinate

`unconsTable_single` and `tens_single` evaluate the tensor weights at a basis vector. The miniatures
of the opening use them to compute the matrix of the pins.
-/

namespace PQZcash.Hinoki.ZK.RecoveryRomMini

open LinearMap Module Submodule Fold Peel Level Disclosures LayoutS GoodCheck RankCheck

/-! ## Values of tensor points on unit tables -/

section Units

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- The pair of half tables of a table with one nonzero lane. -/
theorem unconsTable_single (L : ℕ) (lam : Fin (L + 1) → Fin 2) (u : M) (b : Fin 2) :
    unconsTable (B := B) L (Pi.single lam u : Tab (L + 1) M) b =
      if lam 0 = b then Pi.single (Fin.tail lam) u else 0 := by
  funext mu
  rw [unconsTable_apply]
  by_cases hb : lam 0 = b
  · subst hb
    rw [ite_eq_left rfl]
    by_cases hm : mu = Fin.tail lam
    · subst hm
      rw [Fin.cons_self_tail, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne]
      intro e
      exact hm (by rw [← e, Fin.tail_cons])
  · rw [ite_eq_right hb, Pi.single_eq_of_ne]
    · rfl
    · intro e
      exact hb (by rw [← e, Fin.cons_zero])

/-- **A tensor point on a table with one nonzero lane.** The value is the product of the
directions of the point on the bits of the lane that are `1`, times the value of its
functional. -/
theorem tens_single : ∀ {L : ℕ} (a : Fin L → B) (ψ : Dual B M) (lam : Fin L → Fin 2) (u : M),
    tens a ψ (Pi.single lam u : Tab L M) = (∏ k, if lam k = 0 then 1 else a k) * ψ u
  | 0, _, ψ, lam, u => by
      change ψ (tab0 (B := B) (Pi.single lam u : Tab 0 M)) = _
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1
      change (Pi.single lam u : Tab 0 M) _ = u
      rw [Pi.single_apply, ite_eq_left (Subsingleton.elim _ _)]
  | L + 1, a, ψ, lam, u => by
      change bracket (unconsTable L).toLinearMap ![1, a 0] (tens (Fin.tail a) ψ) _ = _
      rw [bracket_apply, LinearEquiv.coe_coe, unconsTable_single, unconsTable_single,
        Fin.prod_univ_succ]
      obtain h0 | h0 : lam 0 = 0 ∨ lam 0 = 1 := by
        generalize lam 0 = c
        fin_cases c <;> simp
      · simp only [h0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
          Fin.reduceEq, map_zero, mul_zero, add_zero, tens_single]
        rfl
      · simp only [h0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
          map_zero, mul_zero, zero_add, tens_single, mul_assoc]
        rfl

end Units

end PQZcash.Hinoki.ZK.RecoveryRomMini

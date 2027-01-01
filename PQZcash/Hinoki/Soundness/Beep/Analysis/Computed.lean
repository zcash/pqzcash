module

public import Mathlib.Data.List.GetD
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Encoder

@[expose] public section

/-!
# The codeword of a level, computed, and the test of a near message

`Setting.lane` and `Setting.enc` (`PQZcash/Hinoki/Soundness/Beep/Analysis/Encoder.lean`) are
defined through Mathlib's polynomials, so they are not computed. This file gives the same words
by the sum of the coefficients with the weights of the basis at the position's point, as the
verifier computes them, and a test of `Setting.Near` that counts the positions that agree.

* `Setting.laneOf`, `Setting.encOf`: the word of a lane and the codeword in rows of `K` lanes,
  computed (`laneOf_eq`, `encOf_eq`).
* `Setting.nearTest K u w`: the message is near the word (`nearTest_iff`). It counts the
  positions at which the first `K` lanes agree.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding
open _root_.Polynomial

namespace Setting

variable (s : Setting)

/-- **The word of a lane, computed**: at a position, the sum of the first `2 ^ rank` entries of
`c` with the weights of the basis at the position's point. -/
def laneOf (c : ℕ → F128) (x : Fin s.code.positions) : F128 :=
  dot (· * ·) ((List.range (2 ^ s.rank)).map c)
    (s.basis.weights (· * ·) s.rank (fieldOfNat x))

/-- The computed word of a lane is `lane`. -/
theorem laneOf_eq (c : ℕ → F128) (x : Fin s.code.positions) : s.laneOf c x = s.lane c x := by
  rw [lane_apply, laneOf, Johnson.weights_eq_map_eval,
    Johnson.dot_eq_sum_range _ _ (2 ^ s.rank) (by simp), Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hword : ((List.range (2 ^ s.rank)).map c).getD j 0 = c j := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hvalue : ((Johnson.polynomials s.basis s.rank).map (·.eval (fieldOfNat x))).getD j 0
      = (Johnson.basisPolynomial s.basis s.rank j).eval (fieldOfNat x) := by
    have hzero : (0 : F128) = (fun p : F128[X] => p.eval (fieldOfNat x)) 0 :=
      Polynomial.eval_zero.symm
    conv_lhs => rw [hzero]
    exact List.getD_map ..
  rw [hword, hvalue]

/-- **The codeword of a message in rows of `K` lanes, computed.** -/
def encOf (K : ℕ) (w : List F128) : s.Word :=
  fun x l => if l < K then s.laneOf (fun j => w.getD (j * K + l) 0) x else 0

/-- The computed codeword is `enc`. -/
theorem encOf_eq (K : ℕ) (w : List F128) : s.encOf K w = s.enc K w := by
  funext x l
  simp only [encOf, enc, encFn, laneOf_eq]

/-- **Whether a message is near a word**, computed: it has `2 ^ rank * K` words, and the first
`K` lanes of its codeword agree with the word at as many positions as the threshold asks for,
counted along the positions. -/
def nearTest (K : ℕ) (u : s.Word) (w : List F128) : Bool :=
  decide (w.length = 2 ^ s.rank * K)
    && decide (s.agreement ≤ (List.finRange s.code.positions).countP fun x =>
      (List.range K).all fun l => decide (s.encOf K w x l = u x l))

/-- **The computed test of a near message is `Near`.** -/
theorem nearTest_iff (K : ℕ) (u : s.Word) (w : List F128) :
    s.nearTest K u w = true ↔ s.Near K u w := by
  classical
  have hpred : (fun x : Fin s.code.positions =>
      (List.range K).all fun l => decide (s.encOf K w x l = u x l))
      = fun x => decide (∀ l < K, s.enc K w x l = u x l) := by
    funext x
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    simp only [List.mem_range, decide_eq_true_eq, encOf_eq]
  have hcount : (List.finRange s.code.positions).countP (fun x =>
      (List.range K).all fun l => decide (s.encOf K w x l = u x l))
      = (Finset.univ.filter fun x : Fin s.code.positions =>
          ∀ l < K, s.enc K w x l = u x l).card := by
    rw [hpred]
    simp [Fin.univ_def, Finset.card, List.countP_eq_length_filter]
  rw [nearTest, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hcount, Near]
  refine and_congr_right fun _ => ⟨fun h => ⟨_, h, fun x hx => (Finset.mem_filter.mp hx).2⟩, ?_⟩
  rintro ⟨S, hS, hagree⟩
  exact hS.trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, hagree x hx⟩)

end Setting

end PQZcash.Hinoki.Beep.Analysis

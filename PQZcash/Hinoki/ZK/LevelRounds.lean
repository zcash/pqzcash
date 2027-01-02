module

public import PQZcash.Hinoki.ZK.Level

@[expose] public section

/-!
# The rows of a level, round by round

`Level.foldRows` lists what the rounds of a level disclose, as a function of all coins of the
level. The prover sends the rows of round `k` before the verifier draws the fold challenge of
that round. This file splits the list by round and proves that the rows of round `k` read only
the coins that the verifier has drawn by then.

## Results

* `foldRows_eq_flatMap`: `foldRows c h` is the concatenation of `roundRowsAt c h k` over the
  rounds `k`.
* `roundRowsAt_congr`: `roundRowsAt c h k` is the same for two coin records that agree on the
  DEEP points of the rounds up to `k` and on the fold challenges and scalars of the rounds
  before `k` (`Coins.AgreeAt`). This is the order of `prove_or_verify`: the DEEP points of a
  round (`pcs/beep/mod.rs:790`), its rows (`:809-831`), its fold challenge (`:833`), its
  scalars (`:852`).
-/

namespace PQZcash.Hinoki.ZK.Level

open LinearMap Module Fold Peel

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- The rows of round `k` of a level, as functionals of the table before the level. A round
past the last has no rows. -/
def roundRowsAt : {L : ℕ} → {deep : Fin L → ℕ} → Coins B M L deep → Dual B (Tab L M) → ℕ →
    List (Dual B (Tab L M))
  | 0, _, _, _, _ => []
  | _ + 1, _, c, h, 0 => roundRows c h
  | _ + 1, _, c, h, k + 1 =>
      (roundRowsAt c.tail (stepWeight c h) k).map (· ∘ₗ fold1 (c.x 0))

/-- The rows of a level are the rows of its rounds, in order. -/
theorem foldRows_eq_flatMap : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Dual B (Tab L M)), foldRows c h = (List.range L).flatMap (roundRowsAt c h)
  | 0, _, _, _ => rfl
  | L + 1, _, c, h => by
      rw [foldRows, foldRows_eq_flatMap c.tail, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map, List.map_flatMap]
      rfl

/-- Two coin records of a level agree on what the verifier has drawn before the prover sends
the rows of round `k`: the DEEP points of the rounds up to `k`, and the fold challenges and
scalars of the rounds before `k`. -/
def Coins.AgreeAt {L : ℕ} {deep : Fin L → ℕ} (c c' : Coins B M L deep) (k : ℕ) : Prop :=
  (∀ j : Fin L, (j : ℕ) ≤ k → c.dir j = c'.dir j ∧ c.base j = c'.base j) ∧
    ∀ j : Fin L, (j : ℕ) < k → c.x j = c'.x j ∧ c.scale j = c'.scale j ∧ c.coeff j = c'.coeff j

/-- Records that agree up to round `k + 1` have tails, without the first round, that agree up
to round `k`. The induction step of `roundRowsAt_congr`. -/
theorem Coins.AgreeAt.tail {L : ℕ} {deep : Fin (L + 1) → ℕ} {c c' : Coins B M (L + 1) deep}
    {k : ℕ} (h : c.AgreeAt c' (k + 1)) : c.tail.AgreeAt c'.tail k := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨hd, hb⟩ := h.1 j.succ (by simpa using hj)
    exact ⟨by simp only [Coins.tail, hd], by simp only [Coins.tail, hb]⟩
  · obtain ⟨hx, hs, hc⟩ := h.2 j.succ (by simpa using hj)
    exact ⟨by simp only [Coins.tail, Fin.tail, hx], by simp only [Coins.tail, Fin.tail, hs],
      by simp only [Coins.tail, hc]⟩

/-- **The rows of round `k` read only the coins drawn before them.** -/
theorem roundRowsAt_congr : ∀ {L : ℕ} {deep : Fin L → ℕ} {c c' : Coins B M L deep} {k : ℕ}
    (_ : c.AgreeAt c' k) (h : Dual B (Tab L M)), roundRowsAt c h k = roundRowsAt c' h k
  | 0, _, _, _, _, _, _ => rfl
  | L + 1, _, c, c', 0, hc, h => by
      obtain ⟨hd, hb⟩ := hc.1 0 (le_refl _)
      simp only [roundRowsAt, roundRows, deepRow, deepPt, hd, hb]
  | L + 1, _, c, c', k + 1, hc, h => by
      obtain ⟨hd, hb⟩ := hc.1 0 (Nat.zero_le _)
      obtain ⟨hx, hs, hco⟩ := hc.2 0 (Nat.succ_pos _)
      have hstep : stepWeight c h = stepWeight c' h := by
        simp only [stepWeight, deepPt, hd, hb, hx, hs, hco]
      rw [roundRowsAt, roundRowsAt, hstep, hx, roundRowsAt_congr hc.tail]

end PQZcash.Hinoki.ZK.Level

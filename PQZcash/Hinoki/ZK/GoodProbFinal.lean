module

public import PQZcash.Hinoki.ZK.GoodProbH2Novel
public import PQZcash.Hinoki.ZK.GoodProbRecovery
public import PQZcash.Hinoki.ZK.RecoveryS

@[expose] public section

/-!
# Completeness of the public check, with the rank condition of level 0 proved

The statements of `GoodProbRank` bound how often the check without pruning,
`GoodCheck.goodCheck`, rejects an honest attempt, given a bound `hrank` on its rank part
`rankCheck`. This file proves the half of `hrank` that is the test of `H2` at level 0, and gives
that half as a number. The other half, the test `level₁Check` of `Level.Good` at level 1, is a
hypothesis `h₁` here. The test of `H2` is also a factor of the public check
`Prune.goodCheckPruned`, and `PruneComplete.lean` uses the bound for it. These are statements of
completeness of the retry policy. They say nothing about hiding.

## What is left open, and why

* `h₁` is a hypothesis here. At level 1 the `37` opened columns of level 0 carry no field coin, so
  their independence from the opened lanes of level 1 depends on the basis and the positions
  only (`GoodProb.CoinFree`). Given that part, `GoodProbLevelNovel.lean` bounds how often
  `level₁Check` fails, and `PruneComplete.lean` does the same for the pruned test of the public
  check. `CoinFree` fails for some positions; the patterns found and the numerical evidence
  for them are not in Lean.
* For given binding points `z` the test of `H2` fails for all coins when a point
  `z i ^ 2 ^ lanes₀` is an opened position. So the statements for given binding points take
  `hzp`: no such point is the field element of a position index.

## Results

* `rankCheck_fail_pins_prob_le`: for given binding points, `rankCheck` fails with probability at
  most the bound for `H2` plus a bound for `level₁Check`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS GoodCheck
  NovelCoins Novel
open scoped ENNReal

/-! ## The rank part of the check -/

section Rank

variable {B : Type*} [Field B] [CharP B 2] (β : ℕ → B) {G : Geometry} (S : Placement G)

variable [Module (ZMod 2) B] {n : ℕ}

/-- The opened positions of a level and the points `z i ^ 2 ^ L` are all different, when the
`z i` are different and no `z i ^ 2 ^ L` is the field element of a position index. -/
theorem injective_elim_posOf (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {P q : ℕ}
    (hP : P ≤ 2 ^ n) (s : PosSet P q) {k : ℕ} (z : Fin k → B) (hz : Function.Injective z)
    (L : ℕ) (hzp : ∀ i j, j < P → z i ^ 2 ^ L ≠ bitsPoint β j) :
    Function.Injective (Sum.elim (posOf β s) fun i => z i ^ 2 ^ L) :=
  Function.Injective.sumElim (posOf_injective β hβ hP s)
    (fun _ _ h => hz (pow_two_pow_injective L h))
    fun a i h => hzp i _ (s.1.orderEmbOfFin s.2 a).isLt h.symm

variable [Fintype B] [DecidableEq B]

/-- **The rank part of the check without pruning, for given binding points `z`, fails with
probability at most the bound for `H2` plus a bound for the test of level 1**, over the other
field coins. Conditional on `h₁`, the bound for level 1, and on `hz`: the points
`z i ^ 2 ^ lanes₀` are different from each other and from the opened positions of level 0. -/
theorem rankCheck_fail_pins_prob_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₀ ≤ n) (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks) (ℓ' : Dual B (Words B G))
    (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) (z : Fin G.pins → B)
    (hz : Function.Injective (Sum.elim p₀ fun i => z i ^ 2 ^ G.lanes₀)) {ε₁ : ℝ≥0∞}
    (h₁ : (uniform (FieldIdx G → B)).toOuterMeasure
      {f | level₁Check S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ≤ ε₁) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | rankCheck S (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' = false} ≤
      ((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) *
        (Fintype.card B : ℝ≥0∞)⁻¹ + ε₁ := by
  refine (prob_mono _ ?_).trans
    (prob_union_le_add _ (h2Check_fail_pins_prob_le β S hβ hl hn hS hroom hq p₀ p₁ z hz) h₁)
  intro f (hf : rankCheck S _ ℓ' = false)
  rw [rankCheck_eq_and, Bool.and_eq_false_iff] at hf
  exact hf

/-- **The rank part of the check at the positions of a pattern, for given binding points.**
`rankCheck_fail_pins_prob_le` at the field elements of the positions `s`, in the form of the
hypothesis `hrank` of `goodCheck_fail_pins_prob_le`. Conditional on `h₁`, on `hz`: the binding
points are different, and on `hzp`: no `z i ^ 2 ^ lanes₀` is the field element of one of the
`P₀ ≤ 2 ^ n` position indices of level 0. -/
theorem rankCheck_fail_posOf_pins_prob_le
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    (hl : G.lanes₀ ≤ n) (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks) {P₀ P₁ : ℕ} (hP₀ : P₀ ≤ 2 ^ n)
    (ℓ' : Dual B (Words B G)) (z : Fin G.pins → B) (hz : Function.Injective z)
    (hzp : ∀ i j, j < P₀ → z i ^ 2 ^ G.lanes₀ ≠ bitsPoint β j)
    (s : PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁) {ε₁ : ℝ≥0∞}
    (h₁ : (uniform (FieldIdx G → B)).toOuterMeasure
      {f | level₁Check S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) ℓ' =
        false} ≤ ε₁) :
    (uniform (FieldIdx G → B)).toOuterMeasure
        {f | rankCheck S (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) ℓ' =
          false} ≤
      ((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) *
        (Fintype.card B : ℝ≥0∞)⁻¹ + ε₁ :=
  rankCheck_fail_pins_prob_le β S hβ hl hn hS hroom hq ℓ' _ _ z
    (injective_elim_posOf β hβ hP₀ s.1 z hz _ hzp) h₁

end Rank

/-! ## The Recovery geometry -/

section Recovery

attribute [local instance] zmodModule128

/-- At the Recovery geometry the rounds of level 0 have `6 + 12 + 17 + 22 = 57` functionals
with a coin, when the binding points are given. -/
theorem recovery_h2Count_zero : h2Count Geometry.recovery.deep₀ 0 = 57 := by
  decide

/-- The same count with the binding points among the fixed vectors. -/
theorem recovery_room_pins :
    Room Geometry.recovery.queries₀ 64 Geometry.recovery.deep₀ Geometry.recovery.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `recoveryS` the cube blocks are the first blocks of the final index. -/
theorem recoveryS_cube_first (s : Fin 8 ⊕ Fin 64 ⊕ Fin 176) :
    recoveryS.cubeBlocks ≤ (recoveryS.blk (.inr s) : ℕ) := by
  rcases s with i | i | i
  · change 8 ≤ 8 + (i : ℕ)
    omega
  · have h := recoveryBlk_lane i
    change 8 ≤ (recoveryBlk (.inr (.inr (.inl i))) : ℕ)
    omega
  · have h := recoveryBlk_block i
    change 8 ≤ (recoveryBlk (.inr (.inr (.inr i))) : ℕ)
    omega

end Recovery

/-- A multiple of `1 / |F128|` is that multiple of `1 / 2 ^ 128`. -/
theorem mul_inv_card_F128 (x : ℝ≥0∞) :
    x * (Fintype.card F128 : ℝ≥0∞)⁻¹ = x / 2 ^ 128 := by
  rw [F128.card, div_eq_mul_inv]
  norm_num

end PQZcash.Hinoki.ZK.GoodProb

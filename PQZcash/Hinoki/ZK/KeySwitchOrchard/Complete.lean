module

public import PQZcash.Hinoki.ZK.KeyOpeningComplete
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.Opening

@[expose] public section

/-!
# Completeness of the pruned check for one header, at the Orchard key switch

`KeyOpeningComplete.lean` composes the bounds on how often the public check
`Prune.goodCheckPruned` rejects an honest attempt, under the conditions `GoodProb.CheckRoom`, and
evaluates them at the four Recovery keys. This file evaluates the same general theorems at the
opening of the Orchard key switch (`KeySwitchOrchard/Opening.lean`), with the fixed placement.
No proof of a general theorem is repeated.

**The check here is the pruned check without the zero-coin rule.** Every event of this file is
`{raw | goodCheckPruned … = false}`. The designed prover also rejects an attempt in which a fold
challenge or a batching scalar is zero; that adds `h0ExtraCount G / 2 ^ 128`, which is
`69 / 2 ^ 128` at this key (`GoodProb.keySwitchOrchard_h0ExtraCount`).

## At the key

| | `keySwitchOrchard` |
| --- | --- |
| trees | `2 ^ 19`, `2 ^ 18` |
| level 0, over `2 ^ 128` | `30 · 128384` |
| level 1, over `2 ^ 128` | `417416` |
| first bound | `1036 / 262117` |
| second bound | `43 / 10 ^ 6` |
| `extraWide` | `13 / 10 ^ 12` |

The scalar term is `57 / 2 ^ 128`. The rows are those of the table of `KeyOpeningComplete.lean`.
The first and second bounds are on `coinFreeBadPruned`, the positions at which the part of level
1 without a coin fails, under uniform patterns of opened positions.

## What is not covered

These are proved upper bounds, not the rate of the check, and the Rust prover at common
`a71b2fe4` runs no such check. They bound how often a sufficient test fails. They do not
measure how often coverage fails, and they are not hiding statements. `CoinFreeIndepPruned` is
not proved at this key and not used here. The geometry is a literal copied from a key probe
(`KeySwitchOrchard/Opening.lean`).
-/

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb GoodCheck CoinFreeBound

open scoped ENNReal

attribute [local instance] zmodModule128

section KeySwitchOrchard

/-- **Completeness of the pruned check at the Orchard key switch for one header.** For
binding points `z` outside `HeaderBad` and a set `Struct` of positions that contains
`coinFreeBadPruned`, under `coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 128384 / 2 ^ 128 + 417416 / 2 ^ 128`. The trees have `2 ^ 19` and
`2 ^ 18` positions, and `128384` is the number of words of the model, the occupied prefix. -/
theorem keySwitchOrchard_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitchOrchard))
    (z : Fin Geometry.keySwitchOrchard.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.keySwitchOrchard.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 19) Geometry.keySwitchOrchard.queries₀ ×
      PosSet (2 ^ 18) Geometry.keySwitchOrchard.queries₁))
    (hcf : coinFreeBadPruned beta128 keySwitchOrchardS (2 ^ 19) (2 ^ 18) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned keySwitchOrchardS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 19) (2 ^ 18) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 128384 / 2 ^ 128 + 417416 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le keySwitchOrchard_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.keySwitchOrchard.deep₀ 0 *
      (2 ^ Geometry.keySwitchOrchard.lanes₀ * (2 ^ Geometry.keySwitchOrchard.lanes₁ *
        Geometry.keySwitchOrchard.finalWords)) = 30 * 128384 := by
    rw [keySwitchOrchard_h2Count_zero]
    rfl
  rw [keySwitchOrchard_scalarCount, e₃, keySwitchOrchard_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At the Orchard key switch the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `1036 / 262117`** (about `3.95 / 10 ^ 3`) over the
opened positions: `37 · 28` over `2 ^ 18 - 27`. No hypothesis on the positions. -/
theorem keySwitchOrchard_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.keySwitchOrchard) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 keySwitchOrchardS (2 ^ 19) (2 ^ 18)) ≤
      1036 / 262117 := by
  refine (checkRoom_coinFreeBadPruned_prob_le keySwitchOrchard_checkRoom).trans_eq ?_
  have e1 : Geometry.keySwitchOrchard.queries₀ * Geometry.keySwitchOrchard.queries₁ = 1036 := by
      decide
  have e2 : 2 ^ 18 + 1 - Geometry.keySwitchOrchard.queries₁ = 262117 := by decide
  rw [e1, e2]
  norm_num

/-- **At the Orchard key switch the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `503496 / 68705583806 + 37 · (756 / 68705583806)`
for two columns closed together or a value that needs two columns, plus
`2444230656 / 274840683756 · (1036 / 262117)` for two positions of level 0 in one block of eight.**
It is `checkRoom_coinFreeBadPruned_tier2_prob_le` with `2 ^ 16` blocks. No hypothesis:
`CoinFreeIndepPruned` is not assumed. -/
theorem keySwitchOrchard_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.keySwitchOrchard) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 keySwitchOrchardS (2 ^ 19) (2 ^ 18)) ≤
      (503496 / 68705583806 + 37 * (756 / 68705583806)) +
        2444230656 / 274840683756 * (1036 / 262117) := by
  have h := checkRoom_coinFreeBadPruned_tier2_prob_le keySwitchOrchard_checkRoom (nb := 2 ^ 16)
    (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.keySwitchOrchard.queries₀ = 37 := by decide
  have e₁ : Geometry.keySwitchOrchard.queries₁ = 28 := by decide
  have n1 : Nat.choose 37 2 * (28 * (28 - 1)) = 503496 := by decide
  have n2 : 1 * (28 * (28 - 1)) = 756 := by decide
  have n3 : (2 ^ 18 + 1 - 28) * (2 ^ 18 + 2 - 28) = 68705583806 := by decide
  have n4 : 2 ^ 16 * 28 * (37 * (37 - 1)) = 2444230656 := by decide
  have n5 : (2 ^ 19 + 1 - 37) * (2 ^ 19 + 2 - 37) = 274840683756 := by decide
  have n6 : 37 * 28 = 1036 := by decide
  have n7 : 2 ^ 18 + 1 - 28 = 262117 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At the Orchard key switch the part of `Level.Good` at level 1 without a coin fails for the
pruned singles with probability at most `43 / 10 ^ 6`** over the opened positions. No hypothesis.
The value of the bound of `keySwitchOrchard_coinFreeBadPruned_tier2_split_prob_le` is about
`4.289 / 10 ^ 5`. -/
theorem keySwitchOrchard_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.keySwitchOrchard) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 keySwitchOrchardS (2 ^ 19) (2 ^ 18)) ≤
      43 / 10 ^ 6 := by
  refine keySwitchOrchard_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (43 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at the Orchard key switch fails with probability at most
`1036 / 262117 + 57 / 2 ^ 128 + 30 · 128384 / 2 ^ 128 + 417416 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check. -/
theorem keySwitchOrchard_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitchOrchard))
    (z : Fin Geometry.keySwitchOrchard.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.keySwitchOrchard.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned keySwitchOrchardS (novelCoins beta128 raw) ℓ' = false} ≤
      1036 / 262117 + (57 / 2 ^ 128 + (30 * 128384 / 2 ^ 128 + 417416 / 2 ^ 128)) :=
  (keySwitchOrchard_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left keySwitchOrchard_coinFreeBadPruned_prob_le _)

/-- **The pruned check at the Orchard key switch fails with probability at most
`43 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 128384 / 2 ^ 128 + 417416 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This
is a proved upper bound, not the rate of the check; no measurement and no conditional bound is
carried over from `2 ^ 15` words. -/
theorem keySwitchOrchard_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitchOrchard))
    (z : Fin Geometry.keySwitchOrchard.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.keySwitchOrchard.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned keySwitchOrchardS (novelCoins beta128 raw) ℓ' = false} ≤
      43 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 128384 / 2 ^ 128 + 417416 / 2 ^ 128)) :=
  (keySwitchOrchard_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left keySwitchOrchard_coinFreeBadPruned_tier2_prob_le _)

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at the Orchard key switch. -/
theorem keySwitchOrchard_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (37 / 2 ^ 19) (28 / 2 ^ 18) (k + 1) ≤
      13 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At the Orchard key switch the patterns `extraWide` of the blocks `1, …, 5` have
probability at most `13 / 10 ^ 12`** (about `12.88 / 10 ^ 12`), under `patternLaw` with `2 ^ 19` and
`2 ^ 18` positions. This is the number that `CoinFreeIndepPruned` would give; that hypothesis is not
proved at this key. -/
theorem keySwitchOrchard_extraWide_prob_le :
    (patternLaw (G := Geometry.keySwitchOrchard) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure (extraWide Geometry.keySwitchOrchard (2 ^ 19) (2 ^ 18) 5) ≤
      13 / 10 ^ 12 := by
  refine (extraWide_prob_le Geometry.keySwitchOrchard (2 ^ 19) (2 ^ 18) (by decide) (by decide)
    5).trans ?_
  have e₀ : ((Geometry.keySwitchOrchard.queries₀ : ℝ≥0∞) / ((2 ^ 19 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (37 / 2 ^ 19) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.keySwitchOrchard]
  have e₁ : ((Geometry.keySwitchOrchard.queries₁ : ℝ≥0∞) / ((2 ^ 18 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (28 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.keySwitchOrchard]
  have e₂ : ((13 / 10 ^ 12 : ℝ≥0∞)) = ENNReal.ofReal (13 / 10 ^ 12) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e₀, e₁, e₂]
  simp only [wideBound_ofReal _ (by positivity : (0 : ℝ) ≤ 37 / 2 ^ 19)
    (by positivity : (0 : ℝ) ≤ 28 / 2 ^ 18)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    wideBoundReal_nonneg _ (by positivity) (by positivity) _]
  exact ENNReal.ofReal_le_ofReal keySwitchOrchard_wideBoundReal_sum_le

end KeySwitchOrchard

end PQZcash.Hinoki.ZK.Prune

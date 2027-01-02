module

public import PQZcash.Hinoki.ZK.GoodProbRecovery
public import PQZcash.Hinoki.ZK.RecoveryRom

@[expose] public section

/-!
# The check of the hashed Recovery prover is `goodCheckPruned` and `H0`

The check at the end of an attempt of the hashed Recovery prover is `Decoder.good`: the pruned
check `Prune.goodCheckPruned` at the coins of the opening, and no challenge of the opening
rejected by `zeroBad`. This file says what the second test adds, and bounds how often. The
bounds on how often the check fails use it. It is completeness of the retry policy. It says
nothing about hiding.

## What the second test adds

`zeroBad` rejects a zero among all the coins of `LayoutS.H0`: every fold challenge and every
batching scalar of the opening, `h0Count G` coins. `goodCheckPruned` already fails on a zero
among the coins of `LayoutS.H0'`: the fold challenges of level 0, the scalars of its weights
and the scalar of the weights at the switch. The bound here counts the other `h0ExtraCount G`
coins, `85` of `94` at Recovery. That is more than the second test adds: `goodCheckPruned` also
fails on a zero fold challenge or weight scalar of level 1 (`Level.Good`), and these are counted
again. The bound is an upper bound either way.

## Results

* `Decoder.good_eq_checkOf`: `Decoder.good` passes exactly when `goodCheckPruned` passes at the
  coins of the frame and those coins satisfy `H0`.
* `Prune.goodCheckPruned_h0_fail_pins_prob_le`: under the model law `coinLawPins`, the event that
  `goodCheckPruned` fails or `H0` fails has at most `h0ExtraCount G / |B|` more probability
  than the event that `goodCheckPruned` fails.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS GoodCheck
  NovelCoins GoodProb
open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- **`Decoder.good` is `goodCheckPruned` and `H0`.** The check `Decoder.good` passes exactly
when `goodCheckPruned` passes at the coins that the frame reads and those coins satisfy `H0`:
no group of the opening is rejected by `zeroBad` exactly when `H0` holds
(`zeroBad_any_eq_false_iff`). The name is from the equality `Decoder.good = checkOf`, which
held while `zeroBad` tested the coins of `H0'` only. -/
theorem Decoder.good_eq_checkOf {hd hd' : Hd} {h : Fin G.pins → F128}
    {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)} {oc : Fin G.groups → C} :
    E.good (Why := Why) D hd h (hd', pub, oc) = true ↔
      checkOf D E.frame (replay (Why := Why) P header).query hd h (hd', pub, oc) = true ∧
        H0 (E.frame.coins hd oc) := by
  change (checkOf D E.frame (replay (Why := Why) P header).query hd h (hd', pub, oc) &&
    !(List.finRange G.groups).any fun i => zeroBad E.rd hd i (oc i)) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', zeroBad_any_eq_false_iff E.pinDir E.pinMid]
  rfl

end PQZcash.Hinoki.ZK.Recovery

/-! ## The test of `H0` under the model law -/

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle Module Disclosures LayoutS GoodCheck NovelCoins GoodProb
open scoped ENNReal

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] {G : Geometry} (β : ℕ → B)
  (P₀ P₁ : ℕ) (h₀ : G.queries₀ ≤ P₀) (h₁ : G.queries₁ ≤ P₁)

/-- **Under the model law the test of `H0` adds at most `h0ExtraCount G / |B|` to the failure
of the pruned check.** For given binding points `z`, under `coinLawPins`, the event that
`goodCheckPruned` fails or `H0` fails has at most the probability that `goodCheckPruned` fails
plus `h0ExtraCount G / |B|`. When `goodCheckPruned` passes, `H0'` holds, and a coin of `H0`
outside `H0'` is zero with at most that probability (`h0_fail_pins_prob_le`). -/
theorem goodCheckPruned_h0_fail_pins_prob_le (S : Placement G) (ℓ' : Dual B (Words B G))
    (z : Fin G.pins → B) :
    (coinLawPins β P₀ P₁ h₀ h₁ z).toOuterMeasure
        {raw | goodCheckPruned S (novelCoins β raw) ℓ' = false ∨
          ¬ H0 (novelCoins β raw)} ≤
      (coinLawPins β P₀ P₁ h₀ h₁ z).toOuterMeasure
          {raw | goodCheckPruned S (novelCoins β raw) ℓ' = false} +
        (h0ExtraCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have hsub : {raw : Raw B G | goodCheckPruned S (novelCoins β raw) ℓ' = false ∨
        ¬ H0 (novelCoins β raw)} ⊆
      {raw | goodCheckPruned S (novelCoins β raw) ℓ' = false} ∪
        {raw | H0' (novelCoins β raw) ∧ ¬ H0 (novelCoins β raw)} := by
    intro raw hraw
    cases hck : goodCheckPruned S (novelCoins β raw) ℓ' with
    | false => exact Or.inl hck
    | true =>
      refine Or.inr ⟨(goodSPruned_of_goodCheckPruned S _ ℓ' hck).1, ?_⟩
      rcases hraw with hraw | hraw
      · exact absurd (hraw.symm.trans hck) Bool.false_ne_true
      · exact hraw
  refine (prob_mono _ hsub).trans (prob_union_le_add _ le_rfl ?_)
  have h := coinLawPins_prob_le β P₀ P₁ h₀ h₁ z
    {raw | H0' (novelCoins β raw) ∧ ¬ H0 (novelCoins β raw)} ∅
    fun s _ => h0_fail_pins_prob_le β z (posOf β s.1) (posOf β s.2)
  rwa [MeasureTheory.measure_empty, zero_add] at h

end PQZcash.Hinoki.ZK.Prune

module

public import PQZcash.Hinoki.TraceRefinement.Internal.ZK
public import PQZcash.Hinoki.ZK.KeyOpeningWide

@[expose] public section

/-!
# The key policy at the openings with 16 lanes at level 1

`Spec.policy` transcribes the key policy for three folds at level 1: blocks of 128 words and 7
disclosed words for each query of level 1. `TraceRefinement.Internal.ZK` evaluates it at the keys
of `KeyOpening.lean` and obtains their geometries. Three production keys fold four variables at
level 1 (`ZK/KeyOpeningWide.lean`). This file writes the same policy with the number of folds of
level 1 as an argument and evaluates it at the data words of those keys.

## Results

* `policyLanes`: the policy record for `foldLog₁` folds at level 1, blocks of `16 * 2 ^ foldLog₁`
  words. `policyLanes_three`: at three folds it is `Spec.policy`, by definition. The level
  schedule `Spec.KeyPolicy.level`, `Spec.messageEnd` and `Spec.pads` already take the folds and
  the block as arguments and are used unchanged.
* `policy_payment2`, `policy_payment5`, `policy_key_switch_validity`: the record at the three
  keys, evaluated by the kernel.
* `payment2_geometry`, `payment5_geometry`, `keySwitchValidity_geometry`: the record gives the
  geometry literals of `KeyOpening.payment2`, `payment5` and `keySwitchValidity`: occupied
  words, final words, queries, binding samples, views and DEEP counts.
* `payment2_pad_count` and its two siblings: `Spec.pads` at blocks of 256 words is the number of
  pads of the placement.
* `traceWorkWidthsLanes`: the grind widths of a record in the order of the opening, for
  `foldLog₁` folds at level 1. `traceWorkWidthsLanes_three`: at three folds it is
  `traceWorkWidths`, by definition. `ZKKeySwitchValidity.lean` evaluates it at four folds.

## What is not proved

That the Rust computes this record at these keys is not a theorem. The data words 60579, 97561
and 115377 are measured by the key probe of common `a71b2fe4`, and the probe printed the same
queries, DEEP counts, pads and `view_count`; there is no trace capture of these keys, and no
theorem here reads a Rust record. The form of `policyLanes` at four folds (blocks of 256, and
`15` disclosed words for each query of level 1) is a reading of `view_count` in
`pcs/beep/mod.rs`, which counts `lanes - 1` words for each query of the last level. The key of the
payment of 5 notes is made with a raise of the agreement of the folds of level 0, which is not
an argument of `Spec.KeyPolicy.level`; the Rust accepts a raise only if the queries are
unchanged, and the fields compared here agree with the probe.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Hinoki.Spec
open PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Disclosures
open PQZcash.Hinoki.ZK.LayoutS

/-- `Spec.policy` with the number `foldLog₁` of folds of level 1 as an argument: blocks of
`16 * 2 ^ foldLog₁` words, and `2 ^ foldLog₁ - 1` disclosed words for each query of level 1.
The record has `20 + foldLog₁` values. -/
def policyLanes (foldLog₁ active packedLog rate0 rate1 slack0 slack1 queryWork : Nat) :
    List Nat :=
  let block := 16 * 2 ^ foldLog₁
  let stop := messageEnd active block
  let l0 := KeyPolicy.level packedLog 4 rate0 slack0 (stop / 16) queryWork
  let l1 := KeyPolicy.level (packedLog - 4) foldLog₁ rate1 slack1 (stop / block) queryWork
  let views := 2 + l0.foldViews + 16 * l0.queries + l1.bindingSamples +
    l1.foldViews + (2 ^ foldLog₁ - 1) * l1.queries + stop / block
  [active, 2 ^ packedLog, block, stop, pads active block, views] ++ l0.fields ++ l1.fields

/-- At three folds `policyLanes` is `Spec.policy`, by definition. -/
theorem policyLanes_three (active packedLog rate0 rate1 slack0 slack1 queryWork : Nat) :
    policyLanes 3 active packedLog rate0 rate1 slack0 slack1 queryWork =
      policy active packedLog rate0 rate1 slack0 slack1 queryWork := rfl

/-- The payment of 2 notes at 60579 data words, the number the key probe of common `a71b2fe4`
printed for the production key. -/
theorem policy_payment2 :
    policyLanes 4 60579 16 6 8 14 10 18 =
      [60579, 65536, 256, 63744, 2769, 1325, 262144, 37, 14, 13, 2, 3, 3, 3, 3,
        65536, 28, 13, 9, 2, 3, 3, 2, 2] := by decide +kernel

/-- The payment of 5 notes at 97561 data words, as the key probe printed. -/
theorem policy_payment5 :
    policyLanes 4 97561 17 6 8 14 10 18 =
      [97561, 131072, 256, 100864, 2914, 1427, 524288, 35, 14, 13, 2, 3, 3, 3, 3,
        131072, 27, 12, 9, 2, 3, 3, 3, 3] := by decide +kernel

/-- The key switch validity at 115377 data words, as the key probe printed. -/
theorem policy_key_switch_validity :
    policyLanes 4 115377 17 6 8 14 10 18 =
      [115377, 131072, 256, 118528, 2983, 1543, 524288, 37, 14, 13, 2, 3, 3, 3, 3,
        131072, 28, 11, 9, 2, 3, 3, 3, 3] := by decide +kernel

/-- `traceGeometry` for a record with four folds at level 1: occupied words, final words,
per-level queries, binding samples, all disclosed values, and the four DEEP counts of each
level. -/
def traceGeometryWide (p : List Nat) : List Nat :=
  [p.getD 3 0, p.getD 3 0 / p.getD 2 0, p.getD 7 0, p.getD 16 0, p.getD 10 0, p.getD 19 0,
    p.getD 5 0] ++ (p.drop 11).take 4 ++ (p.drop 20).take 4

/-- The policy at the 60579 data words of the payment of 2 notes gives the geometry of
`KeyOpening.payment2`: words, queries, binding samples, views and DEEP counts. The data words
come from the key probe of common `a71b2fe4`; there is no trace capture of this key. -/
theorem payment2_geometry :
    traceGeometryWide (policyLanes 4 60579 16 6 8 14 10 18) =
      openingGeometry KeyOpening.payment2 := by
  rw [policy_payment2]
  decide +kernel

/-- The policy at the 97561 data words of the payment of 5 notes gives the geometry of
`KeyOpening.payment5`. The data words come from the key probe; there is no trace capture. The
raise of the folds of level 0 of this key is not an argument of the policy. -/
theorem payment5_geometry :
    traceGeometryWide (policyLanes 4 97561 17 6 8 14 10 18) =
      openingGeometry KeyOpening.payment5 := by
  rw [policy_payment5]
  decide +kernel

/-- The policy at the 115377 data words of the key switch validity gives the geometry of
`KeyOpening.keySwitchValidity`. The data words come from the key probe; there is no trace
capture. -/
theorem keySwitchValidity_geometry :
    traceGeometryWide (policyLanes 4 115377 17 6 8 14 10 18) =
      openingGeometry KeyOpening.keySwitchValidity := by
  rw [policy_key_switch_validity]
  decide +kernel

/-- `traceWorkWidths` for a record with `foldLog₁` folds at level 1: the grind widths in the
order of the opening. Level 0 has its batch search, a commit search and a batch search for each
of its four folds, and the query search; level 1 has the same with `foldLog₁` folds. The list has
`12 + 2 * foldLog₁` widths. -/
def traceWorkWidthsLanes (foldLog₁ : Nat) (p : List Nat) (queryWork : Nat) : List Nat :=
  [p.getD 9 0] ++ (List.replicate 4 [p.getD 8 0, p.getD 9 0]).flatten ++
    [queryWork, p.getD 18 0] ++ (List.replicate foldLog₁ [p.getD 17 0, p.getD 18 0]).flatten ++
    [queryWork]

/-- At three folds `traceWorkWidthsLanes` is `traceWorkWidths`, by definition. -/
theorem traceWorkWidthsLanes_three (p : List Nat) (queryWork : Nat) :
    traceWorkWidthsLanes 3 p queryWork = traceWorkWidths p queryWork := rfl

/-- `traceWorkWidthsLanes` has `12 + 2 * foldLog₁` widths: 18 at three folds and 20 at four. -/
theorem traceWorkWidthsLanes_length (foldLog₁ : Nat) (p : List Nat) (queryWork : Nat) :
    (traceWorkWidthsLanes foldLog₁ p queryWork).length = 12 + 2 * foldLog₁ := by
  simp [traceWorkWidthsLanes]
  omega

/-- `Spec.pads` at blocks of 256 words is the number of pads of the placement of the payment of
2 notes. -/
theorem payment2_pad_count : pads 60579 256 = Fintype.card payment2S.PadIdx := by
  rw [KeyOpening.payment2_card_padIdx]
  decide +kernel

/-- `Spec.pads` at blocks of 256 words is the number of pads of the placement of the payment of
5 notes. -/
theorem payment5_pad_count : pads 97561 256 = Fintype.card payment5S.PadIdx := by
  rw [KeyOpening.payment5_card_padIdx]
  decide +kernel

/-- `Spec.pads` at blocks of 256 words is the number of pads of the placement of the key switch
validity. -/
theorem keySwitchValidity_pad_count :
    pads 115377 256 = Fintype.card keySwitchValidityS.PadIdx := by
  rw [KeyOpening.keySwitchValidity_card_padIdx]
  decide +kernel

end PQZcash.Hinoki.TraceRefinement.Internal

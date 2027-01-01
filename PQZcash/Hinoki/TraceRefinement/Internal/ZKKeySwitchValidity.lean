module

public import PQZcash.Hinoki.TraceRefinement.Internal.ZKWide
public import PQZcash.Hinoki.ZK.KeySwitchValidity.Sites

@[expose] public section

/-!
# The key policy at the opening of the key switch validity

`TraceRefinement.Internal.ZKWide` writes the DKT26 policy with the number of folds of level 1 as
an argument (`policyLanes`) and evaluates it at the three keys with four folds at level 1. It
obtains the geometry and the number of pads of the key switch validity
(`keySwitchValidity_geometry`, `keySwitchValidity_pad_count`). This file adds, for that key, the
two comparisons that `ZKKeySwitchOrchard.lean` has at the Orchard key switch.

## Results

* `keySwitchValidity_work_widths`: the 20 grind widths of the policy record at the 115377 data
  words of the key, in the order of the opening, are `Recovery.keySwitchValidityBitsList`. The
  function is `traceWorkWidthsLanes` at four folds; at three folds it is `traceWorkWidths`.
* `keySwitchValidity_fixedMask`: the occupied words, the first block-pad block, the data start
  and the 1591 copied pads of `Spec/Keygen/FixedMask.lean` at these data words and blocks of 256
  words, against the model and the printed numbers. The functions of that file already take the
  block as an argument and are used unchanged.

## What is not proved

That the Rust computes this record at this key is not a theorem. The data words 115377 are
measured by a key probe of common `a71b2fe4`, and the probe printed the same occupied words,
queries, work, DEEP counts, pads and `view_count`. There is no trace capture of this key, and no
theorem here reads a Rust record. The statements compare one Lean function with the literals of
another Lean definition. The form of the policy at four folds is a reading
(`ZKWide.lean`, "What is not proved").
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Hinoki.Spec
open PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Disclosures
open PQZcash.Hinoki.ZK.LayoutS

/-- The 20 grind widths of the policy record at the key switch validity, in the order of the
opening, are the bits of the searches of the model, `Recovery.keySwitchValidityBitsList`. The
probe of one honest proof printed the same 20 widths. -/
theorem keySwitchValidity_work_widths :
    traceWorkWidthsLanes 4 (policyLanes 4 115377 17 6 8 14 10 18) 18 =
      Recovery.keySwitchValidityBitsList := by
  rw [policy_key_switch_validity]
  decide +kernel

/-- **The fixed placement of the specification at the key switch validity, against the
measurement and the model.** At 115377 data words and blocks of 256 words, `Spec.messageEnd` is
the 118528 occupied words of `KeyOpening.keySwitchValidity`, `Spec.laneEnd` is block 88, the
first block-pad block of the family member, the data start at word 3151, and `Spec.copiedPads` is
1591: a pad in each of the 16 lanes of the 76 lane-pad blocks and one in each of the 375
block-pad blocks of the placement. The probe printed the same `message_end`, `lane_end`,
`data_start` and `copied_pads`. 1591 is at most the 1680 home slots, and the guard `Spec.fits`,
a transcription of `Layout::fits`, holds in the `2 ^ 17` packed words, as the probe printed. -/
theorem keySwitchValidity_fixedMask :
    messageEnd 115377 256 = KeyOpening.keySwitchValidity.words ∧
      laneEnd 115377 256 = 256 * 88 ∧ messageEnd 115377 256 - 115377 = 3151 ∧
      copiedPads 115377 256 = 16 * 76 + keySwitchValidityS.blockBlocks ∧
      copiedPads 115377 256 = 1591 ∧ copiedPads 115377 256 ≤ 1680 ∧
      fits 115377 256 (2 ^ 17) = true := by
  rw [keySwitchValidityS_blockBlocks]
  decide +kernel

end PQZcash.Hinoki.TraceRefinement.Internal

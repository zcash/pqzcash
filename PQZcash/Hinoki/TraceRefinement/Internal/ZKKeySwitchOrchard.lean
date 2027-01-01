module

public import PQZcash.Hinoki.TraceRefinement.Internal.ZK
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.Sites

@[expose] public section

/-!
# The key policy at the opening of the Orchard key switch

`TraceRefinement.Internal.ZK` evaluates the DKT26 policy `Spec.policy` at the keys of
`KeyOpening.lean` and obtains their geometries. This file does the same at the opening of the
Orchard key switch (`ZK/KeySwitchOrchard/Opening.lean`), the production key
`KeySwitchOrchardKey`, which folds three variables at level 1 as those keys do.

## Results

* `keySwitchOrchard_geometry`: the policy record at the 125201 data words of the key
  (`Spec.policy_key_switch_orchard`) gives the geometry literals of
  `KeyOpening.keySwitchOrchard`: occupied words, final words, queries, binding samples, views
  and DEEP counts.
* `keySwitchOrchard_pad_count`: `Spec.pads` at these data words is the number of pads of the
  placement, 2819.
* `keySwitchOrchard_work_widths`: the 18 grind widths of the record, in the order of the
  opening, are `Recovery.keySwitchOrchardBitsList`.
* `keySwitchOrchard_fixedMask`: the occupied words, the first block-pad block, the data start
  and the 1427 copied pads of `Spec/Keygen/FixedMask.lean` at these data words, against the
  model and the printed numbers.

## What is not proved

That the Rust computes this record at this key is not a theorem. The data words 125201 are
measured by a key probe of common `a71b2fe4`, and the probe printed the same occupied words,
queries, work, DEEP counts, pads and `view_count`. There is no trace capture of this key, and no
theorem here reads a Rust record. The statements compare one Lean function with the literals of
another Lean definition.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Hinoki.Spec
open PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Disclosures
open PQZcash.Hinoki.ZK.LayoutS

/-- The DKT26 policy at the 125201 data words of the Orchard key switch gives the geometry of
`KeyOpening.keySwitchOrchard`: words, final words, queries, binding samples, views and DEEP
counts. The data words come from a key probe of common `a71b2fe4`; there is no trace capture of
this key. -/
theorem keySwitchOrchard_geometry :
    traceGeometry (policy 125201 17 6 8 14 10 18) =
      openingGeometry KeyOpening.keySwitchOrchard := by
  rw [policy_key_switch_orchard]
  decide +kernel

/-- `Spec.pads` at the data words of the Orchard key switch is the number of pads of its
placement, 2819. The probe printed the same number of live pads. -/
theorem keySwitchOrchard_pad_count :
    pads 125201 128 = Fintype.card keySwitchOrchardS.PadIdx := by
  rw [KeyOpening.keySwitchOrchard_card_padIdx]
  decide +kernel

/-- The 18 grind widths of the policy record at the Orchard key switch, in the order of the
opening, are the bits of the searches of the model, `Recovery.keySwitchOrchardBitsList`. The
probe of one honest proof printed the same 18 widths. -/
theorem keySwitchOrchard_work_widths :
    traceWorkWidths (policy 125201 17 6 8 14 10 18) 18 = Recovery.keySwitchOrchardBitsList := by
  rw [policy_key_switch_orchard]
  decide +kernel

/-- **The fixed placement of the specification at the Orchard key switch, against the
measurement and the model.** At 125201 data words and blocks of 128 words, `Spec.messageEnd` is
the 128384 occupied words of `KeyOpening.keySwitchOrchard`, `Spec.laneEnd` is block 88, the first
block-pad block of the family member, the data start at word 3183, and `Spec.copiedPads` is
1427: a pad in each of the 8 lanes of the 64 lane-pad blocks and one in each of the 915
block-pad blocks of the placement. The probe printed the same `message_end`, `lane_end`,
`data_start` and `copied_pads`. 1427 is at most the 1680 home slots, and the guard `Spec.fits`,
a transcription of `Layout::fits`, holds in the `2 ^ 17` packed words, as the probe printed. -/
theorem keySwitchOrchard_fixedMask :
    messageEnd 125201 128 = KeyOpening.keySwitchOrchard.words ∧
      laneEnd 125201 128 = 128 * 88 ∧ messageEnd 125201 128 - 125201 = 3183 ∧
      copiedPads 125201 128 = 8 * 64 + keySwitchOrchardS.blockBlocks ∧
      copiedPads 125201 128 = 1427 ∧ copiedPads 125201 128 ≤ 1680 ∧
      fits 125201 128 (2 ^ 17) = true := by
  rw [keySwitchOrchardS_blockBlocks]
  decide +kernel

end PQZcash.Hinoki.TraceRefinement.Internal

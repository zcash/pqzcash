module

public import PQZcash.Hinoki.ZK.KeyOpeningRom
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.Hiding

@[expose] public section

/-!
# The sizes of the opening of the Orchard key switch

The statements in the random-oracle model take sizes of the opening of a key as hypotheses: the
bits of its 18 searches, the squeezes of its three stages (`OpenSized`), the caps of the two
loops of the positions and a bound on the blocks that an attempt reads. `RecoveryPolicyBits.lean`,
`KeyOpeningRust.lean`, `KeyOpeningSites.lean` and `KeyOpeningRom.lean` prove them at the five
keys of `KeyOpening.lean`. This file proves them at the opening of the Orchard key switch
(`KeySwitchOrchard/Opening.lean`).

| | `keySwitchOrchard` |
| --- | --- |
| Bits of the 18 searches | `[13, 14] × 4, 13, 18, [9, 12] × 3, 9, 18` |
| Squeezes of the three stages, caps `64` | 35, 66, 128 |
| Searches of one proof | 395 compact, 18 opening, 44 circuit |
| Blocks of the 18 searches at the cap `128` | 82575378 |
| Blocks of an attempt | `3 * n + 114230486` |

## Where the numbers come from

The bits follow from the DKT26 policy at 125201 data words (`policyBits_keySwitchOrchard`). The
squeezes follow from the geometry. The counts of searches, 395 and 44, are those of one honest
proof of the production key at common `a71b2fe4`, printed by a local probe that also printed the
widths of the 18 searches of the opening. They are literals here. That the Lean policy is the
Rust's is a reading. The caps `64` and `128` and the pivots are choices of the model.
-/

namespace PQZcash.Hinoki.ZK

namespace Recovery

/-! ## The bits of the searches -/

/-- The DKT26 widths of the 18 searches of the opening of the Orchard key switch, `2 ^ 17` words,
in transcript order (`policyBits_keySwitchOrchard`): 13 bits of batch work and 14 of fold work at
level 0, 9 and 12 at level 1, and 18 for the two position searches. They differ from
`recovery17BitsList` in the fold work of level 1, 12 in place of 11. The key probe of common
`a71b2fe4` printed these works, and one honest proof of the key ran its 18 searches at these
widths (`KeySwitchOrchard/Opening.lean`, "Where the numbers come from"). -/
def keySwitchOrchardBitsList : List ℕ :=
  [13, 14, 13, 14, 13, 14, 13, 14, 13, 18, 9, 12, 9, 12, 9, 12, 9, 18]

/-- **The Orchard key switch gives the bits `keySwitchOrchardBitsList`.** Its 125201 data words
occupy 128384 of the `2 ^ 17` words (code dimensions 8024 and 1003); the DKT26 levels give 13
bits for the batch work and 14 for the fold work of level 0, 9 and 12 at level 1. -/
theorem policyBits_keySwitchOrchard :
    let stop := occupiedWords 3072 125201
    let a := Spec.KeyPolicy.level 17 4 6 14 (stop / 16) 18
    let b := Spec.KeyPolicy.level 13 3 8 10 (stop / 128) 18
    [a.batchWork] ++ (List.replicate 4 [a.foldWork, a.batchWork]).flatten ++
      [18, b.batchWork] ++ (List.replicate 3 [b.foldWork, b.batchWork]).flatten ++ [18] =
      keySwitchOrchardBitsList := by decide +kernel

/-- The number of bits of search `i` of the opening of the Orchard key switch, and `0` from index
18 on. -/
def keySwitchOrchardBits (i : ℕ) : ℕ := keySwitchOrchardBitsList.getD i 0

/-- A search of the opening of the Orchard key switch has at most 18 bits. -/
theorem keySwitchOrchardBits_le (i : ℕ) : keySwitchOrchardBits i ≤ 18 :=
  getD_le_of_forall (by decide) i

end Recovery

namespace RustDecoder

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS NovelCoins GoodProb PositionsLoop BlockField

open scoped ENNReal

/-! ## The squeezes and the caps of the loops of the positions -/

/-- **The squeezes of the opening of the Orchard key switch.** With the caps `64`, the
groups of the opening have `35` squeezes in the first stage, `66` in the second and `128` in the
third, and no group has more than `64`. -/
theorem keySwitchOrchard_squeezes (n : ℕ) :
    (stage₁ Geometry.keySwitchOrchard 64 64 n).sum = n + 35 ∧
      (stage₂ Geometry.keySwitchOrchard 64).sum = 66 ∧
      (stage₃ Geometry.keySwitchOrchard 64 64).sum = 128 ∧
      ∀ g, groupWidth Geometry.keySwitchOrchard 64 64 g ≤ 64 := by
  refine ⟨?_, by decide, by decide, groupWidth_le_of le_rfl (by decide)⟩
  rw [stage₁_sum]
  exact congrArg (n + ·) (by decide)

/-- The cap of the positions of level 0 at the Orchard key switch: `37` positions among
`2 ^ 19` and a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_keySwitchOrchard₀ : capBound (2 ^ 19) 37 64 ≤ ((2 : ℝ≥0∞) ^ 280)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-- The cap of the positions of level 1 at the Orchard key switch: `28` positions among
`2 ^ 18` and a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_keySwitchOrchard₁ : capBound (2 ^ 18) 28 64 ≤ ((2 : ℝ≥0∞) ^ 380)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb

/-! ## The sizes of the opening and of the key -/

/-- **The sizes of the opening of the Orchard key switch**, with the caps `64` and a
wide challenge of `64` blocks: `35`, `66` and `128` squeezes in the three stages, and 18 searches.
-/
theorem keySwitchOrchard_openSized : OpenSized Geometry.keySwitchOrchard 64 64 64 35 66 128 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (keySwitchOrchard_squeezes n).1
  sum₂ := (keySwitchOrchard_squeezes 0).2.1
  sum₃ := (keySwitchOrchard_squeezes 0).2.2.1
  width := (keySwitchOrchard_squeezes 0).2.2.2

namespace KeySizes

/-- The Orchard key switch, `2 ^ 17` words: `125201` data words and `457` searches, `395` of the
compact proof, 18 of the opening and `44` of the circuit transcript. Measured on the production
key and one honest proof of it at common `a71b2fe4`, by a local probe. -/
def keySwitchOrchard : KeySizes := ⟨125201, 395, 44⟩

end KeySizes

/-! ## The blocks of an attempt -/

/-- The 18 searches of the opening of the Orchard key switch consume `82575378` blocks at the cap
`128` and the bits `keySwitchOrchardBits`. -/
theorem keySwitchOrchard_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ keySwitchOrchardBits i * 128).sum = 82575378 := by
  decide +kernel

/-- **An attempt at the sizes of the Orchard key switch reads at most
`3 * n + 114230486` blocks**, for `n` squeezes of the header reading and the step list (the two
binding points and the `229` squeezes of the opening are the `231`); `114229705` are blocks of the
457 searches at the cap `128`. -/
theorem keySwitchOrchard_keyBlocks (n : ℕ) :
    keyBlocks 395 44 18 128 keySwitchOrchardBits (n + 231) = 3 * n + 114230486 := by
  have h := keySwitchOrchard_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ keySwitchOrchardBits i * 128).sum = S at h ⊢
  subst h
  ring

/-! ## The trees and the pivots -/

/-- An opening of the Orchard key switch reads its `37` positions of level 0 in a tree
of `2 ^ 19` columns. -/
theorem keySwitchOrchard_queries₀_le : Geometry.keySwitchOrchard.queries₀ ≤ 2 ^ 19 := by decide

/-- An opening of the Orchard key switch reads its `28` positions of level 1 in a tree
of `2 ^ 18` columns. -/
theorem keySwitchOrchard_queries₁_le : Geometry.keySwitchOrchard.queries₁ ≤ 2 ^ 18 := by decide

/-- The pivots at the Orchard key switch: the cube pads of cube block `0`, as
`recoveryPiv` at `2 ^ 15` words. A choice of the model. -/
def keySwitchOrchardPiv : Fin Geometry.keySwitchOrchard.pins → keySwitchOrchardS.PadIdx :=
  cubePiv keySwitchOrchardS ⟨0, by decide⟩

end Recovery

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.KeyOpeningRom
public import PQZcash.Hinoki.ZK.KeySwitchValidity.Hiding

@[expose] public section

/-!
# The sizes of the opening of the key switch validity

The statements in the random-oracle model take sizes of the opening of a key as hypotheses: the
bits of its searches, the squeezes of its three stages (`OpenSized`), the caps of the two loops
of the positions and a bound on the blocks that an attempt reads. `RecoveryPolicyBits.lean`,
`KeyOpeningRust.lean`, `KeyOpeningSites.lean` and `KeyOpeningRom.lean` prove them at the five
keys of `KeyOpening.lean`, and `KeySwitchOrchard/Sites.lean` at the Orchard key switch. This file
proves them at the opening of the key switch validity (`KeyOpeningWide.lean`), which has 16
lanes at level 1.

**An opening with four folds at each level has 20 searches, not 18**: one for the batch work of
a level, two for each of its folds and one before its positions, `2 · 4 + 2 · 4 + 4`. The
general statements count `2 * G.lanes₀ + 2 * G.lanes₁ + 4` searches (`OpenSized.searches`), so
nothing had to be generalized for this.

| | `keySwitchValidity` |
| --- | --- |
| Bits of the 20 searches | `[13, 14] × 4, 13, 18, [9, 11] × 4, 9, 18` |
| Squeezes of the three stages, caps `64` | 35, 66, 136 |
| Searches of one proof | 395 compact, 20 opening, 44 circuit |
| Blocks of the 20 searches at the cap `128` | 82116628 |
| Blocks of an attempt | `3 * n + 113771760` |

## Where the numbers come from

The bits follow from the Lean policy with four folds at level 1 at 115377 data words
(`policyBits_keySwitchValidity`). The squeezes follow from the geometry. The counts of searches,
395 and 44, are those of one honest proof of the production key at common `a71b2fe4`, printed by
a local probe that also printed the widths of the 20 searches of the opening. They are literals
here. That the Lean policy is the Rust's is a reading. The caps `64` and `128` and the pivots
are choices of the model.
-/

namespace PQZcash.Hinoki.ZK

namespace Recovery

/-! ## The bits of the searches -/

/-- The DKT26 widths of the 20 searches of the opening of the key switch validity, `2 ^ 17` words,
in transcript order (`policyBits_keySwitchValidity`): 13 bits of batch work and 14 of fold work at
level 0, 9 and 11 at level 1, and 18 for the two position searches. Level 1 has four folds, so
the list has two entries more than `recovery17BitsList`, and the same widths. The key probe of
common `a71b2fe4` printed these works, and one honest proof of the key ran its 20 searches at
these widths (`KeySwitchValidity/Opening.lean`, "Where the numbers come from"). -/
def keySwitchValidityBitsList : List ℕ :=
  [13, 14, 13, 14, 13, 14, 13, 14, 13, 18, 9, 11, 9, 11, 9, 11, 9, 11, 9, 18]

/-- **The key switch validity gives the bits `keySwitchValidityBitsList`.** Its 115377 data words
occupy 118528 of the `2 ^ 17` words (`Spec.messageEnd` with blocks of 256 words; code dimensions
7408 and 463). The DKT26 levels, with four folds at each, give 13 bits for the batch work and 14
for the fold work of level 0, 9 and 11 at level 1. -/
theorem policyBits_keySwitchValidity :
    let stop := Spec.messageEnd 115377 256
    let a := Spec.KeyPolicy.level 17 4 6 14 (stop / 16) 18
    let b := Spec.KeyPolicy.level 13 4 8 10 (stop / 256) 18
    [a.batchWork] ++ (List.replicate 4 [a.foldWork, a.batchWork]).flatten ++
      [18, b.batchWork] ++ (List.replicate 4 [b.foldWork, b.batchWork]).flatten ++ [18] =
      keySwitchValidityBitsList := by decide +kernel

/-- The number of bits of search `i` of the opening of the key switch validity, and `0` from index
20 on. -/
def keySwitchValidityBits (i : ℕ) : ℕ := keySwitchValidityBitsList.getD i 0

/-- A search of the opening of the key switch validity has at most 18 bits. -/
theorem keySwitchValidityBits_le (i : ℕ) : keySwitchValidityBits i ≤ 18 :=
  getD_le_of_forall (by decide +kernel) i

end Recovery

namespace RustDecoder

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS NovelCoins GoodProb PositionsLoop BlockField

open scoped ENNReal

/-! ## The squeezes and the caps of the loops of the positions -/

/-- **The squeezes of the opening of the key switch validity.** With the caps `64`, the
groups of the opening have `35` squeezes in the first stage, `66` in the second and `136` in the
third, and no group has more than `64`. -/
theorem keySwitchValidity_squeezes (n : ℕ) :
    (stage₁ Geometry.keySwitchValidity 64 64 n).sum = n + 35 ∧
      (stage₂ Geometry.keySwitchValidity 64).sum = 66 ∧
      (stage₃ Geometry.keySwitchValidity 64 64).sum = 136 ∧
      ∀ g, groupWidth Geometry.keySwitchValidity 64 64 g ≤ 64 := by
  refine ⟨?_, by decide +kernel, by decide +kernel,
    groupWidth_le_of le_rfl (by decide +kernel)⟩
  rw [stage₁_sum]
  exact congrArg (n + ·) (by decide +kernel)

/-- The cap of the positions of level 0 at the key switch validity: `37` positions among
`2 ^ 19` and a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_keySwitchValidity₀ : capBound (2 ^ 19) 37 64 ≤ ((2 : ℝ≥0∞) ^ 280)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-- The cap of the positions of level 1 at the key switch validity: `28` positions among
`2 ^ 17` and a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_keySwitchValidity₁ : capBound (2 ^ 17) 28 64 ≤ ((2 : ℝ≥0∞) ^ 380)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb

/-! ## The sizes of the opening and of the key -/

/-- **The sizes of the opening of the key switch validity**, with the caps `64` and a
wide challenge of `64` blocks: `35`, `66` and `136` squeezes in the three stages, and 20
searches, `2 · 4 + 2 · 4 + 4`. -/
theorem keySwitchValidity_openSized : OpenSized Geometry.keySwitchValidity 64 64 64 35 66 136 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (keySwitchValidity_squeezes n).1
  sum₂ := (keySwitchValidity_squeezes 0).2.1
  sum₃ := (keySwitchValidity_squeezes 0).2.2.1
  width := (keySwitchValidity_squeezes 0).2.2.2

namespace KeySizes

/-- The key switch validity, `2 ^ 17` words: `115377` data words and `459` searches, `395` of the
compact proof, 20 of the opening and `44` of the circuit transcript. Measured on the production
key and one honest proof of it at common `a71b2fe4`, by a local probe. -/
def keySwitchValidity : KeySizes := ⟨115377, 395, 44⟩

end KeySizes

/-! ## The blocks of an attempt -/

/-- The 20 searches of the opening of the key switch validity consume `82116628` blocks at the cap
`128` and the bits `keySwitchValidityBits`. -/
theorem keySwitchValidity_beepBlocks :
    ((List.range 20).map fun i => 1 + 2 ^ keySwitchValidityBits i * 128).sum = 82116628 := by
  decide +kernel

/-- **An attempt at the sizes of the key switch validity reads at most
`3 * n + 113771760` blocks**, for `n` squeezes of the header reading and the step list (the two
binding points and the `237` squeezes of the opening are the `239`); `113770955` are blocks of the
459 searches at the cap `128`. -/
theorem keySwitchValidity_keyBlocks (n : ℕ) :
    keyBlocks 395 44 20 128 keySwitchValidityBits (n + 239) = 3 * n + 113771760 := by
  have h := keySwitchValidity_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 20).map fun i => 1 + 2 ^ keySwitchValidityBits i * 128).sum = S at h ⊢
  subst h
  ring

/-! ## The trees and the pivots -/

/-- An opening of the key switch validity reads its `37` positions of level 0 in a tree
of `2 ^ 19` columns. -/
theorem keySwitchValidity_queries₀_le : Geometry.keySwitchValidity.queries₀ ≤ 2 ^ 19 := by decide

/-- An opening of the key switch validity reads its `28` positions of level 1 in a tree
of `2 ^ 17` columns. -/
theorem keySwitchValidity_queries₁_le : Geometry.keySwitchValidity.queries₁ ≤ 2 ^ 17 := by decide

/-- The pivots at the key switch validity: the cube pads of cube block `0`, as
`recoveryPiv` at `2 ^ 15` words. A choice of the model. -/
def keySwitchValidityPiv : Fin Geometry.keySwitchValidity.pins → keySwitchValidityS.PadIdx :=
  cubePiv keySwitchValidityS ⟨0, by decide⟩

end Recovery

end PQZcash.Hinoki.ZK

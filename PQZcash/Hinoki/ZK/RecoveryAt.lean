module

public import PQZcash.Hinoki.ZK.RecoveryRomFullRust
public import PQZcash.Hinoki.ZK.RustDecoderLaw

@[expose] public section

/-!
# The numbers of the opening of Recovery

The random-oracle endpoints take the geometry, the placement, the data layout, the heights of the
two trees, the caps of the loops and the width of a challenge as parameters. This file evaluates
their side conditions at the opening of Recovery. `RecoveryAtWork.lean` and
`RecoveryAtWorkComplete.lean` state the endpoints there.

## What is fixed here

* The geometry `Geometry.recovery`: 16 and 8 lanes, 256 final words, 37 and 28 queries, two
  binding points before the opening and two at the switch.
* The placement `recoveryS` and the data layout `recoveryLayout`, the last committed words of
  the `32768` physical words.
* The basis `Novel.beta128`, trees of `2 ^ 17` and `2 ^ 16` columns, the caps `64` of the two
  loops of the positions, and wide challenges of `64` blocks.

## Results

* `recovery_at_stage_sums`: the three stages squeeze `nh + np + 55`, `66` and `140` blocks.

## What is left

The header reading `R` with `hall`, the pivots `piv`, the reading `fq2`, the chains `L`, the
circuit and packing facts of the key form, the pair and the budgets. This is zero knowledge
in the random-oracle model for the designed prover. It says nothing about how often an
attempt passes: `RecoveryComplete.lean` has that.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
open scoped ENNReal

/-- No group of the opening of Recovery has more squeezes than a challenge of `64` blocks. -/
theorem recovery_at_groupWidth_le (g : ℕ) : groupWidth Geometry.recovery 64 64 g ≤ 64 :=
  (recovery_squeezes 0).2.2.2 g

/-- Recovery opens a position of level 1. -/
theorem recovery_at_queries₁_pos : 0 < Geometry.recovery.queries₁ := by decide

/-- **The squeezes of the three stages at Recovery.** With `n` samples for the header and the
step list, the first stage squeezes `n + 55` blocks, the second `66` and the third `140`. -/
theorem recovery_at_stage_sums (n : ℕ) :
    (stage₁ Geometry.recovery 64 64 n).sum = n + 55 ∧
      (stage₂ Geometry.recovery 64).sum = 66 ∧ (stage₃ Geometry.recovery 64 64).sum = 140 :=
  ⟨(recovery_squeezes n).1, (recovery_squeezes n).2.1, (recovery_squeezes n).2.2.1⟩

section Key

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m : ℕ} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt Hd (Fin Geometry.recovery.pins → F128) → List Limb)
  (gate : Ctx Stmt Hd (Fin Geometry.recovery.pins → F128) →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd (Fin Geometry.recovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt Hd (Fin Geometry.recovery.pins → F128) → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd (Fin Geometry.recovery.pins → F128) →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)

variable (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 17 + 2 ^ 16)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.recovery.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type}

/-- The committed words of the Recovery key fit the placement `recoveryS` when there are at
most `29853` witness words: with the `867` other committed words they are at most `30720`. -/
theorem recovery_at_dataWords_le {words : ℕ} (hwords : words ≤ 29853) (slackBits : ℕ) :
    dataWords (Profile.recovery [2, 3, 4, 5, 3] slackBits) words ≤ 30720 := by
  rw [recovery_dataWords]
  omega

end Key

end Recovery

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.PruneStruct
public import PQZcash.Hinoki.ZK.RecoveryComplete

@[expose] public section

/-!
# Completeness of the retry policy at Recovery: the number with no hypothesis

`RecoveryComplete.lean` bounds the failure of one attempt of the designed prover at the
parameters of Recovery by `recoveryAttemptBoundOf pS`, for every set of positions of
probability at most `pS` that contains `Prune.coinFreeBadPruned`: the positions at which the
part of level 1 without a coin fails for the singles that the public check keeps. This file
takes the set `coinFreeBadPruned` itself, whose probability is at most `687 / 10 ^ 6`
(`Prune.recovery_coinFreeBadPruned_tier2_prob_le`). The result is `recoveryAttemptBoundTier2`,
at most `69 / 10 ^ 5`, with no hypothesis on the positions. With `c` attempts the prover gives
no proof with probability at most `recoveryAttemptBoundTier2 ^ c` plus the distance of the
zero-knowledge endpoint.

Two numbers are kept apart.

* `recoveryAttemptBoundTier2 ≤ 69 / 10 ^ 5`, about `6.87 / 10 ^ 4` for one attempt, is a proved
  upper bound, with no hypothesis on the positions. It is not claimed to be the rate of the
  prover.
* `recoveryAttemptBound ≤ 826 / 10 ^ 12`, about `8.3 / 10 ^ 10`, rests on
  `Prune.CoinFreeIndepPruned`, which is not proved (`RecoveryComplete.lean`).

This is completeness of the retry policy of the designed prover, whose public check is
`Prune.goodCheckPruned` with the reject of zero coins. It is not a statement about hiding or
zero knowledge, and not about the Rust at the pinned revision.

## Results

The names carry `tier2` for the count in two tiers of `PruneStruct.lean`.

* `recoveryAttemptBoundTier2`, `recoveryAttemptBoundTier2_le`: `recoveryAttemptBoundOf` at
  `687 / 10 ^ 6`, at most `69 / 10 ^ 5`.
* One attempt: `Recovery.recovery_attempt_fail_tier2_prob_le`,
  `recovery_sampled_attempt_fail_tier2_prob_le`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb

/-! ## The number -/

/-- The bound on the failure of one attempt at Recovery with no hypothesis on the positions:
`recoveryAttemptBoundOf` at `687 / 10 ^ 6`. -/
noncomputable def recoveryAttemptBoundTier2 : ℝ≥0∞ := recoveryAttemptBoundOf (687 / 10 ^ 6)

/-- The bound with no hypothesis on the positions is finite. -/
theorem recoveryAttemptBoundTier2_ne_top : recoveryAttemptBoundTier2 ≠ ⊤ := by
  unfold recoveryAttemptBoundTier2 recoveryAttemptBoundOf
  finiteness

set_option exponentiation.threshold 512 in
/-- **The bound on the failure of one attempt at Recovery with no hypothesis on the positions
is at most `69 / 10 ^ 5`.** Its value is about `6.87 / 10 ^ 4`. -/
theorem recoveryAttemptBoundTier2_le : recoveryAttemptBoundTier2 ≤ 69 / 10 ^ 5 := by
  have hc : (69 : ℝ≥0∞) / 10 ^ 5 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal recoveryAttemptBoundTier2_ne_top hc).mp ?_
  unfold recoveryAttemptBoundTier2 recoveryAttemptBoundOf
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [one_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-! ## One simulated attempt -/

section Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2) (k : ℕ)
  [NeZero k] (Why : Type) {slackBits : ℕ}
  {P : Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fq2 Stmt Hd
    (Fin Geometry.recovery.pins → F128)}
  (D : LayoutS.DataLayout recoveryS
    (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) P.witnessWords))

/-- **One attempt of the designed prover fails with probability at most
`recoveryAttemptBoundTier2 ≤ 69 / 10 ^ 5`, at the parameters of Recovery, with no hypothesis
on the positions.** `recovery_attempt_fail_struct_prob_le` at the set
`Prune.coinFreeBadPruned` itself, whose probability is at most `687 / 10 ^ 6`
(`Prune.recovery_coinFreeBadPruned_tier2_prob_le`). `CoinFreeIndepPruned` is not assumed.

It is at `Geometry.recovery`, the placement `recoveryS`, the basis `beta128`, trees of
`2 ^ 17` and `2 ^ 16` columns, the caps `64`, the profile of Recovery with the gate groups
`[2, 3, 4, 5, 3]`, the pivots `recoveryPiv`, and any data layout and statement.

Conditions.

* `hz`: the binding points of the header of uniform blocks are uniform.
* `hk`: a wide challenge has at least `64` blocks.
* `hK`, `hlo`, `hhi`: the base field has `q` elements, characteristic `q`, and
  `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is completeness of the retry policy of the designed prover. It is not a statement about
hiding, and not about the Rust at the pinned revision. -/
theorem recovery_attempt_fail_tier2_prob_le (x : Stmt) (hk : 64 ≤ k)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery.pins → F128))
    (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (recoveryRustDecoder (Fp := Fp) R fq2 k (Profile.recovery [2, 3, 4, 5, 3] slackBits))
        Why D recoveryPiv x ≤ recoveryAttemptBoundTier2 :=
  recovery_attempt_fail_struct_prob_le R fq2 k Why D x hk hz _
    Prune.recovery_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

end Attempt

section Sampled

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2) (k : ℕ)
  [NeZero k] (Why : Type) {slackBits : ℕ}
  {P : Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fq2 Stmt
    (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128)}
  (D : LayoutS.DataLayout recoveryS
    (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) P.witnessWords))

/-- **The same bound for a header reading with sampled binding points.**
`recovery_attempt_fail_tier2_prob_le` at `R₀.withPoints`, for which `hz` is proved
(`withPoints_hz`). Conditional on `hk` and on the base field: `hK`, `hlo`, `hhi`. No
hypothesis on the reading `R₀` or on the positions. -/
theorem recovery_sampled_attempt_fail_tier2_prob_le (x : Stmt) (hk : 64 ≤ k)
    (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (recoveryRustDecoder (Fp := Fp) R₀.withPoints fq2 k
          (Profile.recovery [2, 3, 4, 5, 3] slackBits))
        Why D recoveryPiv x ≤ recoveryAttemptBoundTier2 :=
  recovery_attempt_fail_tier2_prob_le R₀.withPoints fq2 k Why D x hk (withPoints_hz R₀ x) q hK
    hlo hhi

end Sampled

end Recovery

end PQZcash.Hinoki.ZK

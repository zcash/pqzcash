module

public import Mathlib.Tactic.Finiteness
public import PQZcash.Hinoki.ZK.RecoveryAt
public import PQZcash.Hinoki.ZK.HeaderSampled
public import PQZcash.Hinoki.ZK.RecoveryPins
public import PQZcash.Hinoki.ZK.RecoveryStops
public import PQZcash.Hinoki.ZK.RecoveryRomWorkComplete
public import PQZcash.Hinoki.ZK.PruneComplete

@[expose] public section

/-!
# Completeness of the retry policy at the parameters of Recovery

The random-oracle zero-knowledge theorems compare two games that both publish nothing when
every attempt fails. This file bounds how often an attempt of the designed prover fails at the
parameters of Recovery, so that those theorems are not empty there. It is about completeness
of the retry policy. It says nothing about hiding.

## The three failures of one attempt

`romFailProb` is the probability that one simulated attempt keeps nothing. By
`doneFailProb_eq_split` it is the sum of three probabilities.

* The pin solve fails. On the pivots `RustDecoder.recoveryPiv` this is the event that the two
  binding points are equal: at most `1 / 2 ^ 128` (`RecoveryPins.lean`).
* The step list stops in public: a zero challenge of one of the 19 sacrificed products. At
  most `19 / 2 ^ 128 + 1 / 2 ^ 258` (`RecoveryStops.lean`).
* The public check fails after a completed step list. The check is `Decoder.good`: the pruned
  check `Prune.goodCheckPruned` and the reject of a zero among the `94` fold challenges and
  batching scalars of the opening. For a set `Struct` of positions of probability at most
  `pS` that contains `Prune.coinFreeBadPruned` this is at most
  `pS + (5 + 2 ^ 18 + 159 + 57 · 2 ^ 15 + 155822) / 2 ^ 128 + 2 ^ -280 + 2 ^ -380`
  (`RustDecoder.recovery_rust_check_fail_struct_prob_le`). Of the `159`, `74` are for the
  scalar tests of the pruned check and `85` for the coins that only the reject tests.

## Results

* `RustDecoder.recovery_rust_check_fail_struct_prob_le`,
  `RustDecoder.recovery_rust_check_fail_indep_prob_le`: the bounds
  `recovery_rom_check_fail_struct_prob_le` and `recovery_rom_check_fail_indep_prob_le`
  (`PruneComplete.lean`) for the decoder of the Rust, with `hdec` proved and its distance a
  number.
* `recoveryAttemptBoundOf pS`: the sum of the three bounds, for a bound `pS` on the positions.
  `recovery_attempt_fail_struct_prob_le`: `romFailProb ≤ recoveryAttemptBoundOf pS` at
  Recovery, for a header reading with uniform binding points (`hz`). No hypothesis on the
  positions other than `Struct ⊇ coinFreeBadPruned`. `RecoveryCompleteTier2.lean` has its
  value with no hypothesis.
* `recoveryAttemptBound`: the sum at `pS = 825 / 10 ^ 12`. `recoveryAttemptBound_le`: it is at
  most `826 / 10 ^ 12`.
* `recovery_attempt_fail_prob_le`: `romFailProb ≤ recoveryAttemptBound` at Recovery, under
  `CoinFreeIndepPruned`.
* `recovery_sampled_attempt_fail_prob_le`: the same for the reading
  `HeaderReading.withPoints`, for which `hz` is proved.

## The hypothesis that is not proved

`hindep : Prune.CoinFreeIndepPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) 5` is the one
mathematical hypothesis of the theorems that are not named `_struct_`. It says
`coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ extraWide 5`: the part of
`Level.Good` at level 1 that reads no field coin, for the singles that the check keeps, fails
only at opened positions in one family that is counted, of probability at most
`825 / 10 ^ 12`. It is a statement about the basis, the placement and the positions. It is
open. Numerical evidence, which is not a proof: of `200000` patterns drawn with a pair of the
family `structLow`, which the check without pruning rejects, none had a dependent round after
pruning.

## The other conditions

* `hz`: the binding points of the header of uniform blocks are uniform. Proved for
  `HeaderReading.withPoints` and `pointsReading` (`HeaderSampled.lean`).
* The base field has `q` elements and characteristic `q`, with `2 ^ 128 ≤ q ≤ 2 ^ 256`, as the
  Pallas base field has.

## Scope

The prover is the designed one, with the placement S, the pruned public check and the retry;
it is not the Rust at the pinned revision. The pivots are a choice of this file. The bound is
not tight: the stops are a union bound.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## Exhaustion of the simulated game that runs a function -/

section Exhaust

universe uι ud

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  (F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂)
  [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux : Type}

/-- **Completeness of the retry policy, for the simulated game that runs a function.** An
observer who reports whether it got a proof reports exhaustion with probability at most
`p ^ c`, where `p` is the probability that `sim` gives `none` on uniform randomness. -/
theorem fsOpenRunGame_exhaust_prob_le (c : ℕ) {R : Type} [Fintype R] [Nonempty R]
    (sim : R → Option V) (pre : MultiOracleComp spec Aux) :
    (fsOpenRunGame F c sim pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤ ((uniform R).map sim).toOuterMeasure {none} ^ c := by
  rw [← fsOpenSimGame_map_uniform]
  exact fsOpenSimGame_exhaust_prob_le c _ pre

/-- A game within `ε` of the simulated game reports exhaustion with probability at most
`p ^ c + ε`. -/
theorem exhaust_prob_le_of_eventClose (c : ℕ) {R : Type} [Fintype R] [Nonempty R]
    (sim : R → Option V) (pre : MultiOracleComp spec Aux) {real : PMF (Option Bool)}
    {ε : ℝ≥0∞}
    (h : EventClose real
      (fsOpenRunGame F c sim pre fun o _ => MultiOracleComp.pure o.isSome) ε) :
    real.toOuterMeasure {some false} ≤ ((uniform R).map sim).toOuterMeasure {none} ^ c + ε :=
  (h {some false}).1.trans (add_le_add (fsOpenRunGame_exhaust_prob_le F c sim pre) le_rfl)

end Exhaust

namespace RustDecoder

open PQZcash.Fields LinearMap Module Level Disclosures LayoutS Schedule Checks Recovery CompactS
  NovelCoins GoodProb Prune

/-! ## The public check, for the decoder of the Rust -/

section CheckFail

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2) (k : ℕ)
  [NeZero k] {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
  (D : LayoutS.DataLayout recoveryS (DataIdx p P.witnessWords))

/-- **The check of the hashed Recovery prover with the coins of the Rust fails with
probability at most `(5 + 2 ^ 18) / 2 ^ 128 + pS + 159 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 +
155822 / 2 ^ 128 + (2 ^ -280 + 2 ^ -380)`**, for a set `Struct` of positions of probability at
most `pS` that contains `coinFreeBadPruned`. The check is `Decoder.good`: the pruned check and
the reject of zero coins. It is `recovery_rom_check_fail_struct_prob_le` for
`recoveryRustDecoder`, with `hdec` proved and its distance a number. Conditional on `hz`, the
binding points of the header of uniform blocks are uniform; on a wide challenge of at least
`64` blocks; and on `hstruct`, `hcf`. This is completeness of the retry policy of the designed
prover, not zero knowledge. -/
theorem recovery_rust_check_fail_struct_prob_le
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (x : Stmt) (hk : 64 ≤ k)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hstruct : (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct ≤
      pS)
    (hcf : coinFreeBadPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) :
    checkFailProb (replay (Why := Why) P header)
        (recoveryRustDecoder (Fp := Fp) R fq2 k p).laws D
        (recoveryRustDecoder (Fp := Fp) R fq2 k p).frame piv
        (uniform (Fin Geometry.recovery.groups → Fin k → Block))
        ((recoveryRustDecoder (Fp := Fp) R fq2 k p).good (Why := Why) D) x ≤
      (5 + 2 ^ 18) / 2 ^ 128 +
        (pS + (159 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128))) +
          (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹) :=
  recovery_rom_check_fail_struct_prob_le (P := P) (recoveryRustDecoder (Fp := Fp) R fq2 k p) D
    piv x R.z (recovery_rustDecoder_hzlaw R fq2 k p x hz)
    (recovery_rustDecoder_hdec R fq2 k p hk) Struct hstruct hcf

/-- **The check of the hashed Recovery prover with the coins of the Rust fails with
probability at most `(5 + 2 ^ 18) / 2 ^ 128 + 825 / 10 ^ 12 + 159 / 2 ^ 128 +
57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128 + (2 ^ -280 + 2 ^ -380)`, under
`CoinFreeIndepPruned`.** The number is about `8.25 / 10 ^ 10`. It is
`recovery_rom_check_fail_indep_prob_le` for `recoveryRustDecoder`, with `hdec` proved.
Conditional on `hindep`, which is not proved, on `hz` and on a wide challenge of at least `64`
blocks. This is completeness of the retry policy of the designed prover, not zero
knowledge. -/
theorem recovery_rust_check_fail_indep_prob_le
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (x : Stmt) (hk : 64 ≤ k)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) 5) :
    checkFailProb (replay (Why := Why) P header)
        (recoveryRustDecoder (Fp := Fp) R fq2 k p).laws D
        (recoveryRustDecoder (Fp := Fp) R fq2 k p).frame piv
        (uniform (Fin Geometry.recovery.groups → Fin k → Block))
        ((recoveryRustDecoder (Fp := Fp) R fq2 k p).good (Why := Why) D) x ≤
      (5 + 2 ^ 18) / 2 ^ 128 + (825 / 10 ^ 12 +
        (159 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128))) +
          (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹) :=
  recovery_rom_check_fail_indep_prob_le (P := P) (recoveryRustDecoder (Fp := Fp) R fq2 k p) D
    piv x R.z (recovery_rustDecoder_hzlaw R fq2 k p x hz)
    (recovery_rustDecoder_hdec R fq2 k p hk) hindep

end CheckFail

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune

/-! ## The simulator of one attempt returns nothing with probability `romFailProb` -/

section SimFail

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ}
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ)
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))
  (d₂ d₃ : List Block → Bool)

variable [chk : PublicCheck S] in
/-- `sqSimView₃_none_prob` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `sqSimView₃_none_prob` is the case
`PublicCheck.pruned`. -/
theorem sqSimView₃_none_prob_chk (x : Stmt) :
    ((uniform (SimRand S E)).map
        (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)).toOuterMeasure {none} =
      romFailProbChk E Why D piv x := by
  let M : ProverModel (sorts Fp Fq2) (kind p) Stmt Unit Hd (Fin G.pins → F128)
      (Data p P.witnessWords) := ⟨fun _ _ _ => none, fun _ _ _ => 0⟩
  rw [← romLayout_simLaw_none_chk E Why D piv M (fun _ _ => True) x,
    romLayout_simLaw_eq_simAttempt_chk E D piv M (fun _ _ => True) x,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  congr 1
  ext ρ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sqSimViewChk₃, Option.map_eq_none_iff]

/-- **The simulator `sqSimView₃` returns no view with probability `romFailProb`**, on uniform
randomness: it is a function of `simAttempt` that keeps a view exactly when `simAttempt`
does. -/
theorem sqSimView₃_none_prob (x : Stmt) :
    ((uniform (SimRand S E)).map
        (sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)).toOuterMeasure {none} =
      romFailProb E Why D piv x :=
  sqSimView₃_none_prob_chk (chk := PublicCheck.pruned S) E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x

end SimFail

/-! ## The number -/

/-- The bound on the failure of one attempt at Recovery, for a bound `pS` on the probability
of a set of positions that contains `coinFreeBadPruned`: `1 / 2 ^ 128` for the pin solve, the
bound of `recovery_rust_check_fail_struct_prob_le` for the public check, and
`19 / 2 ^ 128 + 1 / 2 ^ 258` for the stops of the step list. -/
noncomputable def recoveryAttemptBoundOf (pS : ℝ≥0∞) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 18) / 2 ^ 128 +
    (pS + (159 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128))) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + (19 / 2 ^ 128 + 1 / 2 ^ 258)

/-- The bound on the failure of one attempt at Recovery under `CoinFreeIndepPruned`:
`1 / 2 ^ 128` for the pin solve, the bound of `recovery_rust_check_fail_indep_prob_le` for the
public check, and `19 / 2 ^ 128 + 1 / 2 ^ 258` for the stops of the step list. It is
`recoveryAttemptBoundOf (825 / 10 ^ 12)`. -/
noncomputable def recoveryAttemptBound : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 18) / 2 ^ 128 + (825 / 10 ^ 12 +
    (159 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128))) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + (19 / 2 ^ 128 + 1 / 2 ^ 258)

/-- The bound on the failure of one attempt at Recovery is finite. -/
theorem recoveryAttemptBound_ne_top : recoveryAttemptBound ≠ ⊤ := by
  unfold recoveryAttemptBound
  finiteness

set_option exponentiation.threshold 512 in
/-- **The bound on the failure of one attempt at Recovery is at most `826 / 10 ^ 12`.** Its
value is `825 / 10 ^ 12` and less than `10 ^ -32` more. -/
theorem recoveryAttemptBound_le : recoveryAttemptBound ≤ 826 / 10 ^ 12 := by
  have hc : (826 : ℝ≥0∞) / 10 ^ 12 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal recoveryAttemptBound_ne_top hc).mp ?_
  unfold recoveryAttemptBound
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
`recoveryAttemptBoundOf pS`, at the parameters of Recovery**, for a set `Struct` of positions
of probability at most `pS` that contains `coinFreeBadPruned`. `romFailProb`, the probability
that one simulated attempt keeps nothing, is the sum of the probabilities of a failed pin
solve, a failed public check and a public stop of the step list. They are at most
`1 / 2 ^ 128`, the bound of `recovery_rust_check_fail_struct_prob_le`, and
`19 / 2 ^ 128 + 1 / 2 ^ 258`.

Conditional on `hstruct` and `hcf`; on `hz`, the binding points of the header of uniform
blocks are uniform; on `hk`, a wide challenge has at least `64` blocks; and on the base field,
`hK`, `hlo`, `hhi`. This is completeness of the retry policy of the designed prover, not
hiding. -/
theorem recovery_attempt_fail_struct_prob_le (x : Stmt) (hk : 64 ≤ k)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hstruct : (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct ≤
      pS)
    (hcf : coinFreeBadPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (recoveryRustDecoder (Fp := Fp) R fq2 k (Profile.recovery [2, 3, 4, 5, 3] slackBits))
        Why D recoveryPiv x ≤ recoveryAttemptBoundOf pS := by
  rw [romFailProb, romFailProbChk, doneFailProb_eq_split]
  unfold recoveryAttemptBoundOf
  exact add_le_add
    (add_le_add (recovery_cubePiv_pinFail_prob_le (P := P) (Why := Why) R fq2 k D x hz)
      (recovery_rust_check_fail_struct_prob_le (P := P) (Why := Why) R fq2 k D recoveryPiv x hk
        hz Struct hstruct hcf))
    (recovery_stepStop_card_prob_le (P := P) (Why := Why) R fq2 Novel.beta128 k 17 16 64 64
      recovery_queries₀_le recovery_queries₁_le D recoveryPiv q hK hlo hhi x)

/-- **One attempt of the designed prover fails with probability at most
`recoveryAttemptBound ≤ 826 / 10 ^ 12`, at the parameters of Recovery, under
`CoinFreeIndepPruned`.** `romFailProb`, the probability that one simulated attempt keeps
nothing, is the sum of the probabilities of a failed pin solve, a failed public check and a
public stop of the step list. They are at most `1 / 2 ^ 128`, the bound of
`recovery_rust_check_fail_indep_prob_le`, and `19 / 2 ^ 128 + 1 / 2 ^ 258`.

It is at `Geometry.recovery`, the placement `recoveryS`, the basis `beta128`, trees of
`2 ^ 17` and `2 ^ 16` columns, the caps `64`, the profile of Recovery with the gate groups
`[2, 3, 4, 5, 3]`, the pivots `recoveryPiv`, and any data layout and statement.

Conditions.

* `hindep`: `CoinFreeIndepPruned`. It is not proved, and it is open mathematics. The module
  docstring has its statement and the numerical evidence, which is not a proof.
* `hz`: the binding points of the header of uniform blocks are uniform.
* `hk`: a wide challenge has at least `64` blocks.
* `hK`, `hlo`, `hhi`: the base field has `q` elements, characteristic `q`, and
  `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is completeness of the retry policy of the designed prover. It is not a statement about
hiding, and not about the Rust at the pinned revision. -/
theorem recovery_attempt_fail_prob_le (x : Stmt) (hk : 64 ≤ k)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) 5) (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (recoveryRustDecoder (Fp := Fp) R fq2 k (Profile.recovery [2, 3, 4, 5, 3] slackBits))
        Why D recoveryPiv x ≤ recoveryAttemptBound := by
  rw [romFailProb, romFailProbChk, doneFailProb_eq_split]
  unfold recoveryAttemptBound
  exact add_le_add
    (add_le_add (recovery_cubePiv_pinFail_prob_le (P := P) (Why := Why) R fq2 k D x hz)
      (recovery_rust_check_fail_indep_prob_le (P := P) (Why := Why) R fq2 k D recoveryPiv x hk
        hz hindep))
    (recovery_stepStop_card_prob_le (P := P) (Why := Why) R fq2 Novel.beta128 k 17 16 64 64
      recovery_queries₀_le recovery_queries₁_le D recoveryPiv q hK hlo hhi x)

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
`recovery_attempt_fail_prob_le` at `R₀.withPoints`, for which `hz` is proved
(`withPoints_hz`). Conditional on `hindep`, which is not proved, on `hk`, and on the base
field: `hK`, `hlo`, `hhi`. No hypothesis on the reading `R₀`. -/
theorem recovery_sampled_attempt_fail_prob_le (x : Stmt) (hk : 64 ≤ k)
    (hindep : CoinFreeIndepPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) 5) (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (recoveryRustDecoder (Fp := Fp) R₀.withPoints fq2 k
          (Profile.recovery [2, 3, 4, 5, 3] slackBits))
        Why D recoveryPiv x ≤ recoveryAttemptBound :=
  recovery_attempt_fail_prob_le R₀.withPoints fq2 k Why D x hk (withPoints_hz R₀ x) hindep q
    hK hlo hhi

end Sampled

end Recovery

end PQZcash.Hinoki.ZK

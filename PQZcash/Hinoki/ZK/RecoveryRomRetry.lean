module

public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.RecoveryRetry

@[expose] public section

/-!
# How often one attempt of the Recovery prover fails

This file splits the probability that one attempt of the prover in rounds keeps nothing. It is
about completeness of the retry policy, which is a separate statement from zero knowledge. It
proves no hiding statement and no bound on the failure of one attempt.

## One attempt

An attempt of the prover in rounds keeps a view when no public stop ended the run and the check
at the end passed. It keeps nothing when

* the pin solve fails,
* the check `Decoder.good` is false after a completed step list: `Prune.goodCheckPruned` is
  false, or a challenge of the opening is rejected by `zeroBad`, the test of a zero fold
  challenge or batching scalar,
* a rule of the step list stops the run.

`doneFailProb` is the probability that one simulated attempt keeps nothing. It is a function of
the statement and of public data, and it has no witness among its arguments. The first two
events are `Recovery.attemptFailProb` of `RecoveryRetry.lean`, and the third is `stepStopProb`.
`attemptFailProb` alone is not the failure rate of this game: in `RecoveryRetry.lean` an attempt
whose step list stops is published, and here it is a failed attempt.

## Results

* `Rounds.resample_none_prob`: laying a kept view out in rounds does not change the probability
  that nothing is kept.
* `Interactive.doneView_eq_none_iff`, `doneFailProb_eq`: `doneFailProb` is `attemptFailProb`
  plus `stepStopProb`, exactly. `doneFailProb_eq_split` splits it further into `pinFailProb`,
  `checkFailProb` and `stepStopProb`.

## What is not proved

* No bound on `doneFailProb` is proved here. `checkFailProb` here is for
  the check `Decoder.good`, which is `Prune.goodCheckPruned` together with `zeroBad`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## Nothing is kept -/

namespace Rounds

variable {C M Z K W₀ : Type*} [Fintype C] [Nonempty C]

/-- Laying out in rounds what is kept of an attempt does not change the probability that
nothing is kept: `resample` gives `none` exactly on `none`. -/
theorem resample_none_prob {n : ℕ} (dec : (Fin n → C) → K) (coinsOf : W₀ → K)
    (lift : W₀ → (Fin n → C) → View M C Z) (μ : PMF (Option W₀)) :
    (μ.bind (resample dec coinsOf lift)).toOuterMeasure {none} = μ.toOuterMeasure {none} := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply_singleton,
    tsum_eq_single none fun o ho => ?_]
  · change μ none * (PMF.pure none).toOuterMeasure {none} = μ none
    rw [PMF.toOuterMeasure_apply_singleton, PMF.pure_apply_self, mul_one]
  · obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp ho
    change μ (some v) * ((fibreLaw dec (coinsOf v)).map fun cs => some (lift v cs)).toOuterMeasure
      {none} = 0
    rw [PMF.toOuterMeasure_map_apply]
    have he : (fun cs : Fin n → C => some (lift v cs)) ⁻¹' {none} = ∅ := by
      ext cs
      simp
    rw [he, MeasureTheory.measure_empty, mul_zero]

end Rounds

namespace Interactive

universe uPub uRest

section Views

variable {Hd Pins Ab : Type*} {Pub : Type uPub} {Rest : Pub → Type uRest}

/-- The prefix stopped in public: the attempt has pins and its prefix ended with an abort. -/
def prefixStopped : View Hd Pins Ab (fun pub : Pub => Option (Rest pub)) → Bool
  | (_, some (_, .abort _)) => true
  | _ => false

/-- `doneView` keeps nothing of a view exactly when the attempt failed in the sense of
`lateFailed` or its prefix stopped in public, and not both. -/
theorem doneView_eq_none_iff (v : View Hd Pins Ab (fun pub : Pub => Option (Rest pub))) :
    (doneView v = none ↔ (lateFailed v || prefixStopped v) = true) ∧
      ¬ (lateFailed v = true ∧ prefixStopped v = true) := by
  obtain ⟨hd, _ | ⟨h, r⟩⟩ := v
  · simp [doneView, lateFailed, prefixStopped]
  · cases r with
    | abort a => simp [doneView, lateFailed, prefixStopped]
    | done s =>
      obtain ⟨pub, _ | u⟩ := s <;> simp [doneView, lateFailed, prefixStopped]

end Views

end Interactive

/-! ## One simulated attempt -/

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

section Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {OC : Type*} {p : Profile} {words : ℕ}
  {G : Geometry} {S : Placement G}
  (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
  (ν : Laws (sorts Fp Fq2) HC) (D : LayoutS.DataLayout S (DataIdx p words))
  (F : Frame F128 G Hd OC) (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
  (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool)

/-- The probability that the step list of one simulated attempt stops in public, after a pin
solve that succeeded. It is a function of the statement and of public data. -/
noncomputable def stepStopProb (x : Stmt) : ℝ≥0∞ :=
  ((attemptSimulator R ν D F piv ν' good).law x).toOuterMeasure {v | prefixStopped v = true}

/-- The probability that one simulated attempt keeps nothing when every public stop is a
failure: its pin solve returns nothing, or its step list stops in public, or its step list
completes and `good` is false. It is a function of the statement, the replay, the laws of the
public coins, the layout, the frame, the pivots and the check, and of no witness. -/
noncomputable def doneFailProb (x : Stmt) : ℝ≥0∞ :=
  ((attemptSimulator R ν D F piv ν' good).law x).toOuterMeasure {v | doneView v = none}

/-- **The failure of one attempt, split.** One simulated attempt keeps nothing with the
probability `attemptFailProb` of a failed pin solve or a failed check, plus the probability
`stepStopProb` of a public stop of the step list. The events are disjoint, so this is an
equality. -/
theorem doneFailProb_eq (x : Stmt) :
    doneFailProb R ν D F piv ν' good x =
      attemptFailProb R ν D F piv ν' good x + stepStopProb R ν D F piv ν' good x := by
  rw [doneFailProb, attemptFailProb, stepStopProb, PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  refine tsum_congr fun v => ?_
  obtain ⟨hl, hd⟩ := doneView_eq_none_iff v
  by_cases h1 : lateFailed v = true <;> by_cases h2 : prefixStopped v = true <;>
    simp_all [Set.indicator]

/-- One simulated attempt keeps nothing with the probability of a failed pin solve, plus that
of a failed check after a completed step list, plus that of a public stop of the step list. -/
theorem doneFailProb_eq_split (x : Stmt) :
    doneFailProb R ν D F piv ν' good x =
      pinFailProb R ν D F piv ν' x + checkFailProb R ν D F piv ν' good x +
        stepStopProb R ν D F piv ν' good x := by
  rw [doneFailProb_eq, attemptFailProb_eq]

end Sim

/-! ## The game in rounds -/

section Rounds

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (B : Base p P.witnessWords Fp Fq2 Stmt Wit Hd (Fin G.pins → F128))

variable [chk : PublicCheck S] in
/-- `romFailProb` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`romFailProb` is the case `PublicCheck.pruned`. -/
noncomputable abbrev romFailProbChk (x : Stmt) : ℝ≥0∞ :=
  doneFailProb (replay (Why := Why) P header) E.laws D E.frame piv
    (uniform (Fin G.groups → C)) (E.goodChk (Why := Why) D) x

/-- The probability that one simulated attempt of the Recovery proof in rounds keeps nothing:
`doneFailProb` for the laws of the decoded challenges, uniform challenges as the coins of the
opening, and the check `Decoder.good`. It has no witness and no prover model among its
arguments. -/
noncomputable abbrev romFailProb (x : Stmt) : ℝ≥0∞ :=
  romFailProbChk (chk := PublicCheck.pruned S) E Why D piv x

end Rounds

end Recovery

end PQZcash.Hinoki.ZK

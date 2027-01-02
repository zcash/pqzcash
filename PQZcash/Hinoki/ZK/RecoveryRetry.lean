module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import PQZcash.Hinoki.ZK.RecoveryCompact

@[expose] public section

/-!
# How often the retrying prover of the assembled game gives up

`RecoveryCompact` proves that what the retrying prover publishes has the law of the retrying
simulator. That is a statement of hiding. This file is about completeness of the retry policy,
which is a separate statement: the probability that all `c` attempts fail and nothing is
published. An attempt fails when its pin solve returns nothing, or when its step list completes
and the check `good` is false. A public stop of the step list is not a failure: that attempt is
published.

## Results

* `Interactive.attemptFail_eq`: under the simulator of one attempt with a late check, the
  probability of a failure is `pinFailure` plus the probability `checkFailure` that the check
  fails after a completed prefix. The two events are disjoint, so this is an equality.
* `attemptFailProb` is the probability that one attempt of the retrying simulator of the assembled
  game fails. It is a function of the statement and of public data.
* `recovery_pinFailure_eq`: the pin solve of the assembled game fails with the probability, over
  the header coins, that the matrix of the pins on the pivots has determinant zero.
* `recovery_pinFailure_prob_le`: that probability is at most `d / 2 ^ 128` when the determinant is
  a nonzero polynomial of total degree at most `d` in uniform binding points
  (`uniform_vanishing_prob_le`, the Schwartz–Zippel lemma of Mathlib for a uniform point).

## What is not proved

No bound on `attemptFailProb` is proved here.

* **The pin solve.** `recovery_pinFailure_eq` is exact. `recovery_pinFailure_prob_le` is
  conditional on three things: the determinant as a
  polynomial in the binding points with a bound on its degree, a proof that it is not the zero
  polynomial for the chosen pivots, and binding points that are uniform in the field. The frame of
  `CompactS` gives the binding points as an arbitrary function of the header, and the binding
  points of the Rust are a hash of the root. `RecoveryPins.lean` has pivots for Recovery.
* **The check.** How often `good` fails is not bounded here.
* **Sampled pads.** The equality is for uniform pads. With the Pallas pads of the Rust the
  probability of exhaustion moves by the distance of the sampled pads from uniform ones.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

/-! ## A polynomial at a uniform point -/

/-- **Schwartz–Zippel for a uniform point.** A nonzero polynomial `Q` in `n` variables over a
finite field `K` vanishes at a uniform point of `K ^ n` with probability at most its total
degree over `|K|`. -/
theorem uniform_vanishing_prob_le {K : Type*} [Field K] [Fintype K] {n : ℕ}
    {Q : MvPolynomial (Fin n) K} (hQ : Q ≠ 0) :
    (uniform (Fin n → K)).toOuterMeasure {b | MvPolynomial.eval b Q = 0} ≤
      (Q.totalDegree : ℝ≥0∞) / Fintype.card K := by
  classical
  rw [uniform_apply_set]
  have h := MvPolynomial.schwartz_zippel_totalDegree hQ (Finset.univ : Finset K)
  simp only [Fintype.piFinset_univ, Finset.card_univ] at h
  have hn : ({b | MvPolynomial.eval b Q = 0} : Set (Fin n → K)).ncard =
      (Finset.univ.filter fun b : Fin n → K => MvPolynomial.eval b Q = 0).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext b
    simp
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have h' : (Finset.univ.filter fun b : Fin n → K => MvPolynomial.eval b Q = 0).card *
      Fintype.card K ≤ Q.totalDegree * Fintype.card K ^ n := by
    have h2 := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
    exact_mod_cast h2
  have hk0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hkt : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hn, Fintype.card_pi_const]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt),
    mul_comm _ (Q.totalDegree : ℝ≥0∞)]
  exact_mod_cast h'

/-! ## One attempt with a late check -/

namespace Interactive

universe uPub uRest

section Views

variable {Hd Pins Ab : Type*} {Pub : Type uPub} {Rest : Pub → Type uRest}

/-- The late check failed: the attempt has pins, its prefix completed, and the later rows are
withheld. -/
def checkFailed : View Hd Pins Ab (fun pub : Pub => Option (Rest pub)) → Bool
  | (_, some (_, .done ⟨_, none⟩)) => true
  | _ => false

/-- An attempt failed when it has no pins or when its check failed, and not both. -/
theorem lateFailed_eq (v : View Hd Pins Ab (fun pub : Pub => Option (Rest pub))) :
    lateFailed v = (noPins v || checkFailed v) ∧ ¬ (noPins v = true ∧ checkFailed v = true) := by
  obtain ⟨hd, _ | ⟨h, r⟩⟩ := v
  · simp [lateFailed, noPins, checkFailed]
  · cases r with
    | abort a => simp [lateFailed, noPins, checkFailed]
    | done s =>
      obtain ⟨pub, _ | u⟩ := s <;> simp [lateFailed, noPins, checkFailed]

end Views

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]

variable [Fintype Pads] [Fintype Pins]
  (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)
  (good : Hd → Pins → Pub → Bool)

/-- The probability, under the simulator of one attempt, that the late check fails after a
completed prefix. It is a function of the statement and of public data. -/
noncomputable def checkFailure (x : Stmt) : ℝ≥0∞ :=
  ((simulator G O τ (lateCheck good)).law x).toOuterMeasure {v | checkFailed v = true}

/-- The simulator of one attempt shows no pins with probability `pinFailure`. -/
theorem simulator_noPins (x : Stmt) :
    ((simulator G O τ (lateCheck good)).law x).toOuterMeasure {v | noPins v = true} =
      pinFailure G O τ x := by
  have hfst : (prodLaw τ.header (prodLaw (uniform Pins) (prodLaw τ.sim (uniform Pads)))).map
      Prod.fst = τ.header := by
    rw [prodLaw_map]
    exact (congrArg τ.header.bind (funext fun a => PMF.map_const _ a)).trans τ.header.bind_pure
  rw [pinFailure, PMF.toOuterMeasure_map_apply, ← hfst, PMF.toOuterMeasure_map_apply,
    Simulator.law, PMF.toOuterMeasure_map_apply]
  congr 1
  ext c
  simp [simulator, simRun, noPins]

/-- **The failure of one attempt, split.** Under the simulator of one attempt with a late check,
the probability that the attempt fails is `pinFailure` plus `checkFailure`. -/
theorem attemptFail_eq (x : Stmt) :
    ((simulator G O τ (lateCheck good)).law x).toOuterMeasure {v | lateFailed v = true} =
      pinFailure G O τ x + checkFailure G O τ good x := by
  rw [← simulator_noPins G O τ good x, checkFailure, PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  refine tsum_congr fun v => ?_
  obtain ⟨hl, hd⟩ := lateFailed_eq v
  by_cases h1 : noPins v = true <;> by_cases h2 : checkFailed v = true <;>
    simp_all [Set.indicator]

end Interactive

/-! ## The assembled game -/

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

/-- The probability that one simulated attempt of the assembled game fails: its pin solve
returns nothing, or its step list completes and `good` is false. It is a function of the
statement, the replay, the laws of the public coins, the layout, the frame, the pivots and the
check, and of no witness. -/
noncomputable def attemptFailProb (x : Stmt) : ℝ≥0∞ :=
  ((attemptSimulator R ν D F piv ν' good).law x).toOuterMeasure {v | lateFailed v = true}

/-- The probability that the pin solve of the assembled game fails: the probability, over the
header coins, that the layout returns no right inverse. -/
noncomputable def pinFailProb (x : Stmt) : ℝ≥0∞ :=
  pinFailure ((publicGame R (schedule p)).withCoins OC) (opening R D F piv)
    ((tapes ν (schedule p)).withCoins ν') x

/-- The probability that the check `good` of the assembled game fails after a completed step
list, under the simulator of one attempt. -/
noncomputable def checkFailProb (x : Stmt) : ℝ≥0∞ :=
  checkFailure ((publicGame R (schedule p)).withCoins OC) (opening R D F piv)
    ((tapes ν (schedule p)).withCoins ν') good x

/-- One attempt fails with the probability of a failed pin solve plus that of a failed
check. -/
theorem attemptFailProb_eq (x : Stmt) :
    attemptFailProb R ν D F piv ν' good x =
      pinFailProb R ν D F piv ν' x + checkFailProb R ν D F piv ν' good x :=
  attemptFail_eq _ _ _ good x

/-- **The pin solve fails exactly when the pivot determinant is zero.** The probability that the
pin solve of the assembled game fails is the probability, over the header coins `ν.header`, that
the matrix of the pin map of the header's binding points on the pivots `piv` has determinant
zero. The opening coins, the pins and the step list do not enter. -/
theorem recovery_pinFailure_eq (x : Stmt) :
    pinFailProb R ν D F piv ν' x =
      ν.header.toOuterMeasure
        {hc | (pivotMatrix (F.J (R.header x hc) ∘ₗ P S) piv).det = 0} := by
  rw [pinFailProb, pinFailure, PMF.toOuterMeasure_map_apply]
  congr 1
  ext hc
  exact pivotSolve_eq_none_iff _ _

/-- **The pin solve fails with probability at most `d / 2 ^ 128`, when the determinant is a
nonzero polynomial in uniform binding points.** Let `pts` read `n` field elements from the header
coins, and let them be uniform (`hpts`). Let the determinant of the pin map on the pivots be the
value at these points of a polynomial `Q` (`hdet`) that is not zero (`hQ`) and has total degree
at most `d` (`hdeg`). Then the pin solve fails with probability at most `d / 2 ^ 128`.

No frame, pivots or polynomial of Recovery are given here, so the three hypotheses are open for
Hinoki. The binding points of the Rust are a hash of the root, the frame and the word count, and
`hpts` models them as uniform. -/
theorem recovery_pinFailure_prob_le {n d : ℕ} (x : Stmt) (pts : HC → Fin n → F128)
    (hpts : ν.header.map pts = uniform (Fin n → F128)) (Q : MvPolynomial (Fin n) F128)
    (hQ : Q ≠ 0) (hdeg : Q.totalDegree ≤ d)
    (hdet : ∀ hc, (pivotMatrix (F.J (R.header x hc) ∘ₗ P S) piv).det =
      MvPolynomial.eval (pts hc) Q) :
    pinFailProb R ν D F piv ν' x ≤ (d : ℝ≥0∞) / 2 ^ 128 := by
  have hset : {hc | (pivotMatrix (F.J (R.header x hc) ∘ₗ P S) piv).det = 0} =
      pts ⁻¹' {b | MvPolynomial.eval b Q = 0} := by
    ext hc
    simp [hdet]
  rw [recovery_pinFailure_eq, hset, ← PMF.toOuterMeasure_map_apply, hpts]
  refine (uniform_vanishing_prob_le hQ).trans ?_
  rw [F128.card, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hdeg) _

end Sim

end Recovery

end PQZcash.Hinoki.ZK

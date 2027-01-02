module

public import PQZcash.Hinoki.ZK.GoodProbRank
public import PQZcash.Hinoki.ZK.RecoveryRetry

@[expose] public section

/-!
# A simulated attempt whose late check fails

`Interactive.checkFailed_simRun_withCoins`: when the late check fails in a simulated attempt, the
prefix completed with a public state at which the check is false for the coins of the opening. The
bounds on the retry policy use it to pass from a failed attempt to the public check. It says nothing
about hiding.
-/

/-! ## The late check of a game with the coins of the opening -/

namespace PQZcash.Hinoki.ZK.Interactive

open PQZcash.Oracle GoodProb
open scoped ENNReal

universe uRest

variable {B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data Pads Words OC : Type*}
  {Rest : Hd × Pub × OC → Type uRest} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]
  (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd (Hd × Pub × OC) Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)
  (ν' : PMF OC) (good : Hd → Pins → Hd × Pub × OC → Bool)

/-- When the late check fails in a simulated attempt, the prefix completed with a public state
`pub` at which the check is false for the coins `oc` of the opening. -/
theorem checkFailed_simRun_withCoins (x : Stmt) (hc : HC) (pins : Pins) (cs : CS) (oc : OC)
    (z : Pads)
    (h : checkFailed (simRun (G.withCoins OC) O (lateCheck good) x (hc, pins, (cs, oc), z)) =
      true) :
    ∃ pub, G.sim x (G.header x hc) pins cs = .done pub ∧
      good (G.header x hc) pins (G.header x hc, pub, oc) = false := by
  cases hC : O.C (G.header x hc) with
  | none => simp [simRun, PrefixGame.withCoins, hC, checkFailed] at h
  | some ci =>
    cases hsim : G.sim x (G.header x hc) pins cs with
    | abort a => simp [simRun, simFinish, PrefixGame.withCoins, hC, hsim, checkFailed] at h
    | done pub =>
      refine ⟨pub, rfl, ?_⟩
      by_contra hg
      rw [Bool.not_eq_false] at hg
      simp [simRun, simFinish, PrefixGame.withCoins, hC, hsim, checkFailed, lateCheck, hg] at h

end PQZcash.Hinoki.ZK.Interactive

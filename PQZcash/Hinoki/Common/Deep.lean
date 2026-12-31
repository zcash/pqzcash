module

public import PQZcash.Hinoki.Common.Check

@[expose] public section

/-!
# DEEP sampling in the S1 payment schedules

Compare the upstream parameter inequality with the probability terms
used by the end-to-end Lean proof. The former uses the occupied dimension
and the lossless increase in required agreement. The latter uses the full
padded code and its original agreement throughout.
-/

namespace PQZcash.Hinoki.Common

open Beep Beep.Analysis

/-- Integer check of the sampling inequality in the DKT26 branch of
`Policy::security`. This checks the arithmetic of the target. The
exceptional-set proof in `ExceptionalSupport.points` uses `pointCount`. -/
def Schedule.deepTarget (s : Schedule) (tier : Tier) : Bool :=
  let st := setting s.policy tier
  let code := st.code
  let dim := match tier with
    | .first => occupied s.policy / 2 ^ code.lanesLog
    | .second => s.finalWords
  let sec := s.security tier
  match st.slack with
  | none => false
  | some slack =>
    let th := johnsonAt code dim slack
    let a := code.positions - th.outside
    let d := lossless code th.outside (129 - s.policy.queryWork) sec.queries
    let n := max 2 (1 + divCeil th.outside (d + 1))
    let t := 2 ^ sec.foldWork - 2 * th.list + 1
    match dkt26Count code.positions dim a with
    | none => false
    | some count =>
      decide (dim ≤ a ∧ n < t ∧ t - 1 + 2 * th.list ≤ 2 ^ sec.foldWork ∧
        ∀ i ∈ List.range code.lanesLog, st.logAt i < 128 ∧
          2 ^ 128 * (count * th.list)^3 ≤
            t * (t - 1) * (t - n) * 2 ^ (s.coordinates (.fold tier i .points) * (128 - st.logAt i)))

/-- Per fold, check both inequalities bracketing the exact ratio used
by the Lean proof. A count of zero would have no finite exponent here. -/
def Schedule.deepProfile (s : Schedule) (tier : Tier) (bits : List ℕ) :
    ℕ × List ℕ × Bool × Bool :=
  let indices := List.range (setting s.policy tier).code.lanesLog
  let checked := bits.length = indices.length ∧
    ∀ pair ∈ indices.zip bits, let r := Round.fold tier pair.1 .points
      (s.term r).set * 2 ^ pair.2 ≤ s.space r ∧ s.space r < (s.term r).set * 2 ^ (pair.2 + 1)
  ((s.security tier).foldWork, indices.map fun i => s.coordinates (.fold tier i .points),
    s.deepTarget tier, decide checked)

theorem payment_two_deep :
    (schedule? 16 60599 #v[0xf0, 18, 4, 0x76, 4, 0x38]).map (fun s =>
      (s.deepProfile .first [173, 176, 179, 182], s.deepProfile .second [236, 239, 123, 125])) =
      some ((14, [3, 3, 3, 3], true, true), (13, [3, 3, 2, 2], true, true)) := by
  decide +kernel

theorem payment_five_deep :
    (schedule? 17 97792 #v[0xf1, 18, 4, 0x76, 4, 0x38]).map (fun s =>
      (s.deepProfile .first [167, 170, 173, 176], s.deepProfile .second [231, 234, 237, 240])) =
      some ((14, [3, 3, 3, 3], true, true), (12, [3, 3, 3, 3], true, true)) := by
  decide +kernel

end PQZcash.Hinoki.Common

module

public import PQZcash.Hinoki.Common.Check
public import PQZcash.Hinoki.Common.Extraction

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
      (s.deepProfile .first [190, 193, 196, 199], s.deepProfile .second [251, 254, 138, 140])) =
      some ((14, [3, 3, 3, 3], true, true), (13, [3, 3, 2, 2], true, true)) := by
  decide +kernel

theorem payment_five_deep :
    (schedule? 17 97792 #v[0xf1, 18, 4, 0x76, 4, 0x38]).map (fun s =>
      (s.deepProfile .first [185, 188, 191, 194], s.deepProfile .second [247, 250, 253, 256])) =
      some ((14, [3, 3, 3, 3], true, true), (12, [3, 3, 3, 3], true, true)) := by
  decide +kernel

open PQZcash.Fields PQZcash.Oracle
open scoped ENNReal

/-- A fresh uniform tuple of DEEP points leaves too many consistent
challenges with probability at most 2^(-bits), for every state before
every fold of both levels. The prover may choose evaluations afterwards. -/
def Schedule.DeepBound (s : Schedule) (bits : ℕ) : Prop :=
  ∀ tier : Tier, let level := setting s.policy tier
    ∀ i < level.code.lanesLog, ∀ st : State level,
      let m := samplesFor s.policy s.security tier i
      (uniform (Fin m → F128)).toOuterMeasure
        {z | List.ofFn z ∈ level.foldPoints (interleavedOf s.policy tier) i st m} ≤
          1 / 2 ^ bits

def Schedule.checkDeep (s : Schedule) (bits : ℕ) : Bool :=
  decide (∀ tier ∈ [Tier.first, Tier.second],
    ∀ i ∈ List.range (setting s.policy tier).code.lanesLog,
      let r := Round.fold tier i .points
      (s.term r).set * 2 ^ bits ≤ s.space r)

theorem Schedule.deepBound_of_check {s : Schedule} {bits : ℕ}
    (hr : Ranges s.policy) (hc : s.checkDeep bits = true) : s.DeepBound bits := by
  intro tier level i hi st m
  have bound := of_decide_eq_true hc tier (by cases tier <;> simp) i (List.mem_range.mpr hi)
  have card := (support_of_ranges hr).foldPoints hr tier i m hi st
  obtain ⟨finite, size⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp card
  have count : {z : Fin m → F128 |
      List.ofFn z ∈ level.foldPoints (interleavedOf s.policy tier) i st m}.ncard
      ≤ pointCount level m i :=
    (Set.ncard_le_ncard_of_injOn (fun z : Fin m → F128 => List.ofFn z)
      (fun _ hz => hz) List.ofFn_injective.injOn finite).trans size
  have ratio := (Nat.mul_le_mul_right (2^bits) count).trans bound
  rw [uniform_apply_set, Fintype.card_fun, Fintype.card_fin, F128.card,
    ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top),
    ← ENNReal.mul_div_right_comm, ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _), one_mul]
  exact_mod_cast ratio

private theorem deepBound_of_schedule {logWords dataWords frame bits}
    (hc : (schedule? logWords dataWords frame).map (fun s => s.checkDeep bits) = some true) :
    ∃ s, schedule? logWords dataWords frame = some s ∧ s.DeepBound bits := by
  obtain ⟨s, hs, check⟩ := Option.map_eq_some_iff.mp hc
  exact ⟨s, hs, Schedule.deepBound_of_check (ranges_of_schedule hs).1 check⟩

theorem payment_two_deep_bound :
    ∃ s, schedule? 16 60599 #v[0xf0, 18, 4, 0x76, 4, 0x38] = some s ∧ s.DeepBound 138 := by
  apply deepBound_of_schedule
  decide +kernel

theorem payment_five_deep_bound :
    ∃ s, schedule? 17 97792 #v[0xf1, 18, 4, 0x76, 4, 0x38] = some s ∧ s.DeepBound 185 := by
  apply deepBound_of_schedule
  decide +kernel

end PQZcash.Hinoki.Common

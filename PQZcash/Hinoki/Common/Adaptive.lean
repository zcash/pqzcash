module

public import PQZcash.Hinoki.Common.Dispatch

@[expose] public section

/-!
# One budget for adaptively selected BEEP rounds

The largest sum of rates at a single slot bounds the increase in the
potential at a fresh query. The slot may depend on the entire log so far.
No independence between rounds or fixed allocation of queries is needed.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep PQZcash.Hinoki.Composition
open scoped NNRat ENNReal

/-- A batch and the DEEP samples that follow it must be charged together. -/
theorem Schedule.slot_points (s : Schedule) (tier : Tier) (i : ℕ) :
    s.slot (.fold tier i .points) = s.slot (Opening.batchBefore tier i) := by
  cases tier <;> cases i <;>
    simp [slot, nonceCount, Opening.batchBefore] <;> omega

/-- Each row test has a slot to itself, including in schedules with
different numbers of folds on the two levels. -/
theorem Schedule.slot_queries (s : Schedule) (tier : Tier) {r : Round}
    (hr : r ∈ rounds s.policy) (eq : s.slot r = s.slot (.queries tier)) :
    r = .queries tier := by
  cases r with
  | fold t i part =>
    have hi := Opening.index_lt_of_mem_rounds hr
    cases tier <;> cases t <;> cases part <;>
      simp only [slot, nonceCount, Slot.worked.injEq, Tier.folds] at eq hi <;> omega
  | queries t =>
    cases tier <;> cases t <;> simp_all only [slot, nonceCount, Slot.worked.injEq] <;> omega
  | binding | batch | join | pin =>
    cases tier <;> simp [slot, nonceCount] at eq <;> omega

def Schedule.openingRate (s : Schedule) : ℚ≥0 :=
  s.maxCost fun r => (s.term r).error

theorem Schedule.slotCost_le_maxCost {α : Type} [AddMonoid α] [LinearOrder α]
    (s : Schedule) (cost : Round → α) (k : Slot) : s.slotCost cost k ≤ s.maxCost cost := by
  unfold maxCost
  by_cases h : ∃ r ∈ rounds s.policy, s.slot r = k
  · obtain ⟨r, hr, rfl⟩ := h
    have mem := List.mem_map_of_mem (f := fun t => s.slotCost cost (s.slot t)) hr
    generalize List.map _ _ = xs at mem ⊢
    induction xs with
    | nil => cases mem
    | cons a xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp mem with eq | mem
      · exact eq.le.trans (le_max_left _ _)
      · exact (ih mem).trans (le_max_right _ _)
  · push Not at h
    have zero : s.slotCost cost k = 0 := by
      unfold slotCost
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact ite_eq_right (h r hr)
    rw [zero]
    induction List.map _ (rounds s.policy) with
    | nil => exact le_rfl
    | cons _ _ ih => exact ih.trans (le_max_right _ _)

theorem Schedule.maxCost_le {α : Type} [AddMonoid α] [LinearOrder α]
    (s : Schedule) {cost : Round → α} {d : α} (hd : 0 ≤ d)
    (h : ∀ k, s.slotCost cost k ≤ d) : s.maxCost cost ≤ d := by
  unfold maxCost
  induction rounds s.policy with
  | nil => exact hd
  | cons r rs ih => exact max_le (h _) ih

/-- At the same precision, the shared rate never exceeds the old sum of
opening terms. This compares the two bounds before rounding to bits. -/
theorem Schedule.openingRate_le_sum (s : Schedule) :
    s.openingRate ≤ Class.sumError (openingClasses s) := by
  apply Schedule.maxCost_le _ (by positivity)
  intro k
  rw [Class.sumError, Class.sum_error_terms, openingClasses, List.map_map]
  unfold slotCost
  induction rounds s.policy with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    refine add_le_add ?_ ih
    split <;> simp

theorem charge_sum_le (key : Key) (s : Schedule) (log : blake3.Log) (x : blake3.Query) :
    ((rounds s.policy).map fun r => charge key s r log x).sum ≤ bound s.openingRate := by
  cases hs : querySlot key log x with
  | none => simp [charge, hs]
  | some k =>
    refine le_trans ?_ (bound_mono (s.slotCost_le_maxCost _ k))
    unfold Schedule.slotCost
    induction rounds s.policy with
    | nil => simp [bound]
    | cons r rs ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, bound_add]
      refine add_le_add ?_ ih
      by_cases h : s.slot r = k
      · unfold charge; split <;> simp
      · simp [charge, hs, Ne.symm h]

/-- A per-query certificate for the joint event, prior to applying a budget. -/
theorem routed_charged {key : Key} {params : Parameters}
    (hp : parameters? key = some params) (read : ReadBefore)
    (hc : params.schedule.workFits = true) :
    Charged (RoutedHit key params read)
      (fun log x => ((rounds params.schedule.policy).map fun r =>
        charge key params.schedule r log x).sum) :=
  Charged.exists_mem _ (Bad := fun r => (routedWay key params read r).Bad)
    (c := charge key params.schedule)
    fun r hr => routedWay_charged hp read r (of_decide_eq_true hc r hr)

/-- One global query budget for the entire opening, including both row tests. -/
theorem routed_prob_le {key : Key} {params : Parameters} {α : Type} {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hp : parameters? key = some params) (read : ReadBefore)
    (hc : params.schedule.workFits = true) (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | RoutedHit key params read y.2} ≤
      bound ((∑ j, q j : ℕ) * params.schedule.openingRate) := by
  rw [bound_mul, bound_natCast]
  exact (routed_charged hp read hc).queries_prob_le (charge_sum_le _ _) hq

/-- All opening rounds except binding. Binding is sampled on a separate
transcript that is also used for the extra queries of the ordered game. -/
def BodyHit (key : Key) (params : Parameters) (read : ReadBefore) (log : blake3.Log) : Prop :=
  ∃ r ∈ rounds params.schedule.policy, r ≠ .binding ∧ (routedWay key params read r).Bad log

theorem body_charged {key : Key} {params : Parameters}
    (hp : parameters? key = some params) (read : ReadBefore)
    (hc : params.schedule.workFits = true) :
    Charged (BodyHit key params read)
      (stageCharge .opening (bound params.schedule.openingRate)) := by
  let s := params.schedule
  let rs := (rounds s.policy).filter (· != .binding)
  refine (Charged.exists_mem rs (Bad := fun r => (routedWay key params read r).Bad)
    (c := charge key s) (fun r hr => routedWay_charged hp read r
      (of_decide_eq_true hc r (List.mem_filter.mp hr).1))).mono ?_ ?_
  · rintro log ⟨r, hr, ne, bad⟩
    exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [ne]⟩, bad⟩
  intro log x _ _
  unfold stageCharge
  split
  · exact le_trans (List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist)
      (fun _ _ => zero_le)) (charge_sum_le key s log x)
  · rename_i other
    refine le_of_eq (List.sum_eq_zero ?_)
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have ne : r ≠ .binding := by simpa using (List.mem_filter.mp hr).2
    simp [charge, ne, other]

end PQZcash.Hinoki.Common

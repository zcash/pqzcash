module

public import PQZcash.Hinoki.Common.Challenges

@[expose] public section

/-!
# Random oracle bounds for the opening rounds

Bound the probability of a hit in the set read at a query, for any function
of the transcript history that reads the earlier messages. The fold points
share a block with the preceding batch. Row positions are sampled without
replacement, subject to the verifier's retry limit.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep Beep.Analysis
open PQZcash.Hinoki.Composition (Way Term bound toOuterMeasure_exists_mem_le)
open PQZcash.Hinoki.Composition.Opening (sampledWith batchBefore ncard_suffix_le)
open scoped NNRat ENNReal

variable {key : Key} {params : Parameters} {α : Type} {G : Blake3Comp α}
  {q : Blake3Oracle → ℕ}

noncomputable def suffix (key : Key) (params : Parameters) (read : ReadBefore)
    (r : Round) (head : ℕ) (log : blake3.Log) (t : Transcript) (block : List F128) : Bool :=
  acceptsFields key params read r log (sampledWith t (block.take head)) (block.drop head)

noncomputable def roundWay (key : Key) (params : Parameters) (read : ReadBefore) (r : Round) :
    Way :=
  let s := params.schedule
  let p := s.policy
  match r with
  | .binding => bindingWay p
  | .queries tier => Way.ofWorkPositions (acceptsPositions key params read tier)
      p.queryWork (tier.positions p) (s.security tier).queries bounds.samples (tier.agreement p)
  | .pin => Composition.Opening.Way.ofBlockSets (acceptsFields key params read r)
      (s.coordinates r) (s.term r).set
  | .fold tier i .points =>
    let head := s.coordinates (batchBefore tier i)
    ⟨Composition.BlockHit (suffix key params read r head) (head + s.coordinates r), s.term r⟩
  | _ => Composition.Opening.Way.ofWorkSets (acceptsFields key params read r)
      (s.work r) (s.coordinates r) (s.term r).set

private theorem suffix_le (hp : parameters? key = some params) (read : ReadBefore)
    (tier : Tier) (i : ℕ) (hq : G.QueryBound q) :
    let r := Round.fold tier i .points
    (G.runRandom []).toOuterMeasure {y | (roundWay key params read r).Bad y.2}
      ≤ bound ((∑ j, q j : ℕ) * (params.schedule.term r).error) := by
  let s := params.schedule
  let r := Round.fold tier i .points
  let head := s.coordinates (batchBefore tier i)
  let count := s.coordinates r
  let size := (s.term r).set
  have hc (log : blake3.Log) (t : Transcript) :
      {x : Fin (head + count) → F128 |
        suffix key params read r head log t (List.ofFn x) = true}.ncard ≤ (2 ^ 128) ^ head * size :=
    ncard_suffix_le (acceptsFields key params read r) head count size log t
      (ncard_fields_le hp read r count log)
  refine (Composition.Opening.Way.ofBlockSets_le hc hq).trans_eq ?_
  congr 2
  change (⟨(2 ^ 128) ^ head * size, (2 ^ 128) ^ (head + count), 0⟩ : Term).error =
    (⟨size, (2 ^ 128) ^ count, 0⟩ : Term).error
  simp only [Term.error, pow_zero, mul_one, pow_add, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

private theorem worked_le (hp : parameters? key = some params) (read : ReadBefore) (r : Round)
    (bits n m : ℕ) (hw : bits ≤ 64) (hlen : params.schedule.coordinates r = n + 1)
    (hspace : params.schedule.space r = (2 ^ 128) ^ params.schedule.coordinates r)
    (hbits : params.schedule.work r = bits)
    (hsize : (params.schedule.term r).set = m * (2 ^ 128) ^ n)
    (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y |
      (Composition.Opening.Way.ofWorkSets (acceptsFields key params read r)
        bits (params.schedule.coordinates r) (params.schedule.term r).set).Bad y.2}
      ≤ bound ((∑ j, q j : ℕ) * (params.schedule.term r).error) := by
  have h := Composition.Opening.Way.ofWorkSets_le (accept := acceptsFields key params read r)
    (count := n) (m := m) hw (fun log t => by
      rw [← hsize]
      exact ncard_fields_le hp read r _ log t) hq
  have term : params.schedule.term r = ⟨m * (2 ^ 128) ^ n, (2 ^ 128) ^ (n + 1), bits⟩ := by
    rw [← hsize, ← hlen, ← hspace, ← hbits]
    rfl
  rw [hlen, hsize, term]
  exact h

theorem roundWay_le (hp : parameters? key = some params) (read : ReadBefore) (r : Round)
    (hw : params.schedule.work r ≤ 64) (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (roundWay key params read r).Bad y.2}
      ≤ bound ((∑ j, q j : ℕ) * (params.schedule.term r).error) := by
  let s := params.schedule
  let p := s.policy
  cases r with
  | binding => exact bindingWay_le (ranges_of_parameters hp) hq
  | batch => exact worked_le hp read .batch _ 2 (Tier.first.list p) hw rfl rfl rfl rfl hq
  | join =>
    exact worked_le hp read .join _ (s.second.bindingSamples p.secondLog + s.first.queries)
      (Tier.second.list p) hw (by change 1 + _ + _ = _; rw [Nat.add_assoc, Nat.add_comm 1])
      rfl rfl rfl hq
  | pin =>
    exact Composition.Opening.Way.ofBlockSets_le
      (ncard_fields_le hp read .pin (s.coordinates .pin)) hq
  | fold tier i part =>
    cases part with
    | points => exact suffix_le hp read tier i hq
    | challenge =>
      exact worked_le hp read (.fold tier i .challenge) _ 0
        (s.term (.fold tier i .challenge)).set hw rfl rfl rfl (by rw [pow_zero, mul_one]) hq
    | batch =>
      exact worked_le hp read (.fold tier i .batch) _ (samplesFor p s.security tier i)
        (tier.list p) hw rfl rfl rfl rfl hq
  | queries tier =>
    have hdvd : tier.positions p ∣ 2 ^ 128 := by
      have h : tier.positions p ≤ 2 ^ 128 :=
        ((ranges_of_parameters hp).valid tier).range.positions_le
      unfold Tier.positions Code.positions at h ⊢
      exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)
    exact Way.ofWorkPositions_le (accept := acceptsPositions key params read tier)
      (attempts := bounds.samples) (count := (s.security tier).queries)
      (a := tier.agreement p) hw hdvd (fun log t =>
        ⟨_, (challengesAt_bounded hp log t).2 tier
          (previous s read (.queries tier) log t), fun found h => by
            simpa only [acceptsPositions, decide_eq_true_eq] using h⟩) hq

theorem error_le_of_round {s : Schedule} {r : Round} {bits : ℕ}
    (hc : s.checkRounds bits = true) (hr : r ∈ rounds s.policy) :
    (s.term r).error ≤ (1 / 2 ^ bits : ℚ≥0) := by
  obtain ⟨_, hpos, hsize⟩ := of_decide_eq_true hc r hr
  unfold Composition.Term.error
  have pos : 0 < (s.term r).space := hpos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hsize

/-- A hit in any of the opening tests evaluated on the query log. -/
def RoundHit (key : Key) (params : Parameters) (read : ReadBefore) (log : blake3.Log) : Prop :=
  ∃ r ∈ rounds params.schedule.policy, (roundWay key params read r).Bad log

open PQZcash.Hinoki.Composition (Class bound_add)

theorem rounds_prob_le (hp : parameters? key = some params) (read : ReadBefore)
    (hc : params.schedule.workFits = true) (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | RoundHit key params read y.2} ≤
      bound ((∑ j, q j : ℕ) *
        ((Class.terms (openingClasses params.schedule)).map Term.error).sum) := by
  let n := ∑ j, q j
  refine (toOuterMeasure_exists_mem_le (G.runRandom []) (rounds params.schedule.policy)
    (fun r => {y | (roundWay key params read r).Bad y.2})
    (fun r => bound (n * (params.schedule.term r).error))
    (fun r hr => roundWay_le hp read r (of_decide_eq_true hc r hr) hq)).trans_eq ?_
  rw [Class.sum_error_terms, openingClasses, List.map_map]
  induction rounds params.schedule.policy with
  | nil => simp [bound]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.cast_one, one_mul,
      mul_add, bound_add]
    rw [ih]

/-- The reduction with a concrete cap on the binding and Merkle contribution.
The remaining events refer to the prover and verifier in this same game. -/
theorem reduction_budget_prob_le {A : Composition.Adversary}
    (hp : parameters? key = some params) (hkey : key.soundnessConditions = true)
    (hrange : key.relation.inRange = true)
    (hq : (game key A).QueryBound q) (budget : (∑ i, q i) ≤ 2 ^ 64)
    (hc : params.schedule.bindingAndTreeNumerator (2 ^ 64) ≤ 2 ^ 130) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      ((game key A).runRandom []).toOuterMeasure {y | Remaining key A params y} +
        1 / 2 ^ 126 := by
  refine (reduction_prob_le hp hkey hrange hq).trans (add_le_add le_rfl ?_)
  rw [bindingAndTreeError_eq params.schedule]
  have hnum : params.schedule.bindingAndTreeNumerator (∑ i, q i) ≤ 2 ^ 130 := by
    apply le_trans _ hc
    unfold Schedule.bindingAndTreeNumerator
    gcongr
  refine (ENNReal.div_le_div_right (show (params.schedule.bindingAndTreeNumerator (∑ i, q i) :
    ℝ≥0∞) ≤ 2 ^ 130 by exact_mod_cast hnum) _).trans_eq ?_
  rw [show (256 : ℕ) = 130 + 126 by decide, pow_add, div_eq_mul_inv, ENNReal.mul_inv
    (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), div_eq_mul_inv]

end PQZcash.Hinoki.Common

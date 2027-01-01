module

public import PQZcash.Hinoki.Common.Slots

@[expose] public section

/-!
# Charging each opening test at its first query

A sample query identifies the start of its block. A work query identifies
that same start using its nonce and the digest already in the log, outside
the digest exceptions. This assignment is made before seeing the answer.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep Beep.Analysis PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Composition.Opening (batchBefore ncard_suffix_le)
open scoped NNRat ENNReal

inductive Touch (log : blake3.Log) (x : blake3.Query) : Transcript → Prop
  | block {t count} : t.Valid → t.context ≠ .openingWork → StartsBlock t →
      InBlock count t x → Touch log x t
  | work {t : Transcript} {nonce bits count} : t.Valid → t.context ≠ .openingWork →
      TouchesWork bits count log (t, nonce) x →
      ¬log.HasProjCollision .transcript Transcript.half → Touch log x (afterWork t nonce)

private theorem block_work {t u : Transcript} {log x n nonce bits count}
    (ht : t.Valid) (ctx : t.context ≠ .openingWork) (start : StartsBlock t)
    (hx : InBlock n t x) (hu : u.Valid) (hw : TouchesWork bits count log (u, nonce) x) :
    t = afterWork u nonce := by
  rcases hw with sample | ⟨digest, -, rfl⟩
  · exact eq_of_inBlock ht (valid_afterWork hu _) start (startsBlock_afterWork _ _) hx sample
  · exact absurd hx (not_inBlock_workQuery ctx _ _ _)

theorem Touch.unique {log x t u} (h : Touch log x t) (k : Touch log x u) : t = u := by
  cases h with
  | block ht ctx start hx =>
    cases k with
    | block hu _ start' hx' => exact eq_of_inBlock ht hu start start' hx hx'
    | work hu _ hw _ => exact block_work ht ctx start hx hu hw
  | work ht ctx hx safe =>
    cases k with
    | block hu ctx' start hx' => exact (block_work hu ctx' start hx' ht hx).symm
    | work hu ctx' hw _ =>
      exact congrArg (fun p => afterWork p.1 p.2)
        (eq_of_touchesWork ht ctx hu ctx' hx hw safe)

def indexOfBlock (key : Key) (t : Transcript) : Slot :=
  if t.context = .witnessBinding then .binding
  else if t.history.getLast?.any History.isNonce then .worked (bodyNonces key t)
  else .pin

theorem index_afterWork (key : Key) {t : Transcript} (ctx : t.context = .opening)
    (nonce : UInt64) :
    indexOfBlock key (afterWork t nonce) = .worked (bodyNonces key (afterWork t nonce)) := by
  simp [indexOfBlock, afterWork, Transcript.absorb, ctx, History.isNonce,
    CompPoly.DelimitedCodec.length_encodeU64]

open Classical in
noncomputable def querySlot (key : Key) (log : blake3.Log) (x : blake3.Query) : Option Slot :=
  if h : ∃ t, Touch log x t then some (indexOfBlock key h.choose) else none

theorem Touch.slot {log x t} (h : Touch log x t) (key : Key) :
    querySlot key log x = some (indexOfBlock key t) := by
  unfold querySlot
  rw [dite_eq_left (show ∃ u, Touch log x u from ⟨_, h⟩)]
  congr 2
  exact Touch.unique (Classical.choose_spec _) h

def select (key : Key) (s : Schedule) (r : Round) (t : Transcript) : Prop :=
  t.context = .opening ∧ indexOfBlock key t = s.slot r

instance (key : Key) (s : Schedule) (r : Round) (t : Transcript) :
    Decidable (select key s r t) := by unfold select; infer_instance

theorem Touch.stage {log x t} (touch : Touch log x t) (ctx : t.context = .opening) :
    stageOf log x = some .opening := by
  cases touch with
  | @block t count _ _ _ sample =>
    obtain ⟨blocks, -, rfl⟩ := sample
    have eq := (context_afterSamples t blocks).trans ctx
    exact (stageOf_sampleQuery (by rw [eq]; decide) (by rw [eq]; decide) _ _).trans
      (congrArg some eq)
  | @work u nonce bits count _ hw hx safe =>
    change u.context = .opening at ctx
    exact (stageOf_of_touchesWork hx hw (by rw [ctx]; decide) safe).trans (congrArg some ctx)

noncomputable def charge (key : Key) (s : Schedule) (r : Round)
    (log : blake3.Log) (x : blake3.Query) : ℝ≥0∞ :=
  if querySlot key log x = some (s.slot r) ∧ (r = .binding ∨ stageOf log x = some .opening)
  then bound (s.term r).error else 0

theorem charge_of_select {key : Key} {s : Schedule} {r t log x}
    (sel : select key s r t) (touch : Touch log x t) :
    charge key s r log x = bound (s.term r).error := by
  simp [charge, touch.slot, sel.2, touch.stage sel.1]

noncomputable def selected (key : Key) (s : Schedule) (r : Round)
    (accept : blake3.Log → Transcript → List F128 → Bool)
    (log : blake3.Log) (t : Transcript) (block : List F128) : Bool :=
  decide (select key s r t) && accept log t block

noncomputable def rowTest (key : Key) (params : Parameters) (read : ReadBefore)
    (tier : Tier) (before : blake3.Log) (t : Transcript) : Blake3Comp Bool :=
  let s := params.schedule
  if select key s (.queries tier) t then
    positionsTest (acceptsPositions key params read tier before t)
      (tier.positions s.policy) (s.security tier).queries bounds.samples [] t
  else .pure false

noncomputable def routedWay (key : Key) (params : Parameters) (read : ReadBefore) (r : Round) :
    Way :=
  let s := params.schedule
  let fields := selected key s r (acceptsFields key params read r)
  match r with
  | .binding => bindingWay s.policy
  | .queries tier =>
    ⟨fun log => WorkTestHit (rowTest key params read tier) s.policy.queryWork bounds.samples log ∧
      ¬log.HasProjCollision .transcript Transcript.half, s.term r⟩
  | .pin => Opening.Way.ofBlockSets fields (s.coordinates r) (s.term r).set
  | .fold tier i .points =>
    let head := s.coordinates (batchBefore tier i)
    ⟨BlockHit (selected key s r (suffix key params read r head))
      (head + s.coordinates r), s.term r⟩
  | _ => Opening.Way.ofWorkSets fields (s.work r) (s.coordinates r) (s.term r).set

def RoutedHit (key : Key) (params : Parameters) (read : ReadBefore) (log : blake3.Log) : Prop :=
  ∃ r ∈ rounds params.schedule.policy, (routedWay key params read r).Bad log

variable {key : Key} {params : Parameters}

private theorem free_charged {s : Schedule} {r : Round}
    {accept : blake3.Log → Transcript → List F128 → Bool} {count n : ℕ}
    (hcard : ∀ before t,
      {p : Fin count → F128 | accept before t (List.ofFn p) = true}.ncard ≤ n)
    (hr : ∀ before t block, accept before t block = true →
      t.context ≠ .openingWork ∧ indexOfBlock key t = s.slot r ∧
        (r = .binding ∨ t.context = .opening))
    (he : (⟨n, (2 ^ 128) ^ count, 0⟩ : Term).error = (s.term r).error) :
    Charged (BlockHit accept count) (charge key s r) := by
  apply Opening.blockHit_charged_of_card
  intro before t x ht start hx
  by_cases h : ∃ p : Fin count → F128, accept before t (List.ofFn p) = true
  · obtain ⟨p, hp⟩ := h
    obtain ⟨ctx, slot, stage⟩ := hr _ _ _ hp
    have touch : Touch before x t := .block ht ctx start hx
    rw [charge, touch.slot, slot, ite_eq_left ⟨rfl, stage.imp_right touch.stage⟩, ← he, bound_error _ (by simp)]
    change _ ≤ (n : ℝ≥0∞) / (((2 ^ 128) ^ count * 2 ^ 0 : ℕ) : ℝ≥0∞)
    rw [pow_zero, mul_one, div_eq_mul_inv, Nat.cast_pow ((2 : ℕ) ^ 128), ENNReal.inv_pow]
    gcongr
    exact_mod_cast hcard before t
  · push Not at h
    simp [h]

private theorem selected_charged {s : Schedule} {r : Round}
    {accept : blake3.Log → Transcript → List F128 → Bool} {count n : ℕ}
    (hcard : ∀ before t,
      {p : Fin count → F128 | accept before t (List.ofFn p) = true}.ncard ≤ n)
    (he : (⟨n, (2 ^ 128) ^ count, 0⟩ : Term).error = (s.term r).error) :
    Charged (BlockHit (selected key s r accept) count) (charge key s r) := by
  refine free_charged (n := n) ?_ ?_ he
  · intro before t
    refine le_trans (Set.ncard_le_ncard ?_) (hcard before t)
    exact fun _ hp => (Bool.and_eq_true _ _ |>.mp hp).2
  · intro before t block h
    have sel := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
    simp [sel.1, sel.2]

private theorem worked_charged (hp : parameters? key = some params) (read : ReadBefore)
    (r : Round) (bits n m : ℕ) (hw : bits ≤ 64) (hlen : params.schedule.coordinates r = n + 1)
    (hspace : params.schedule.space r = (2 ^ 128) ^ params.schedule.coordinates r)
    (hbits : params.schedule.work r = bits)
    (hsize : (params.schedule.term r).set = m * (2 ^ 128) ^ n) :
    Charged (Opening.Way.ofWorkSets
      (selected key params.schedule r (acceptsFields key params read r))
      bits (params.schedule.coordinates r) (params.schedule.term r).set).Bad
      (charge key params.schedule r) := by
  refine workHit_charged (m := m) hw ?_ ?_
  · intro before t
    rw [hlen, pow_succ ((2 : ℕ) ^ 128) n, ← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [← hsize]
    refine le_trans (Set.ncard_le_ncard ?_) (ncard_fields_le hp read r _ before t)
    exact fun _ hx => (Bool.and_eq_true _ _ |>.mp hx).2
  · rintro before t nonce x ht ctx touch safe ⟨block, accept⟩
    have sel := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp accept).1
    have term : params.schedule.term r = ⟨m * (2 ^ 128) ^ n, (2 ^ 128) ^ (n + 1), bits⟩ := by
      rw [← hsize, ← hlen, ← hspace, ← hbits]
      rfl
    rw [charge_of_select sel (.work ht ctx touch safe), term, ← Opening.error_bytes16_eq,
      bound_bytes16_error]

private theorem rows_charged (hp : parameters? key = some params) (read : ReadBefore)
    (tier : Tier) (hw : params.schedule.policy.queryWork ≤ 64) :
    Charged (routedWay key params read (.queries tier)).Bad
      (charge key params.schedule (.queries tier)) := by
  let s := params.schedule
  let p := s.policy
  let count := (s.security tier).queries
  let modulus := tier.positions p
  have hdvd : modulus ∣ 2 ^ 128 := by
    have h : tier.positions p ≤ 2 ^ 128 :=
      ((ranges_of_parameters hp).valid tier).range.positions_le
    unfold modulus Tier.positions Code.positions at ⊢
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)
  change Charged (fun log => WorkTestHit (rowTest key params read tier)
      p.queryWork bounds.samples log ∧ ¬log.HasProjCollision .transcript Transcript.half) _
  by_cases hcount : count ≤ modulus
  · refine workTestHit_charged hw ?_ ?_
    · intro before t x hx
      dsimp only [rowTest] at hx
      split at hx
      · exact inBlock_of_reaches_positionsTest hx
      · exact absurd hx (not_reaches_pure _ _)
    intro before t nonce x ht ctx touch safe
    dsimp only [rowTest]
    split
    · rename_i sel
      have hspace : modulus.descFactorial count ≠ 0 := fun hzero =>
        absurd (Nat.descFactorial_eq_zero_iff_lt.mp hzero) (by omega)
      have hs := (challengesAt_bounded hp before (afterWork t nonce)).2 tier
        (previous s read (.queries tier) before (afterWork t nonce))
      rw [charge_of_select sel (.work ht ctx touch safe), bound_error _ hspace]
      refine (mul_le_mul_of_nonneg_left (chance_positionsTest_le hdvd hcount
        (fun found h => by simpa only [acceptsPositions, decide_eq_true_eq] using h)
        hs bounds.samples (valid_afterWork ht nonce)) zero_le).trans_eq ?_
      change _ = ((tier.agreement p).descFactorial count : ℝ≥0∞)
        / ((modulus.descFactorial count * 2 ^ p.queryWork : ℕ) : ℝ≥0∞)
      have hne : ((modulus.descFactorial count : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hspace
      rw [Nat.cast_mul, Nat.cast_pow 2 p.queryWork, Nat.cast_ofNat, div_eq_mul_inv,
        div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    · simp [chance_pure]
  · refine ⟨fun _ => 0, rfl, fun _ _ _ _ => by simp, ?_⟩
    rintro log ⟨⟨t, nonce, O, after, e, before, -, -, -, -, -, -, -, -, -, -, -, hpass⟩, -⟩
    dsimp only [rowTest] at hpass
    split at hpass
    · have hmod : 0 < modulus := Nat.pos_of_dvd_of_pos hdvd (by positivity)
      rw [runTables_positionsTest_of_lt hmod (Nat.lt_of_not_ge hcount) O bounds.samples [] _
        List.Pairwise.nil fun x hx => by cases hx] at hpass
      cases hpass
    · cases hpass

/-- The rate for one round applies only to queries assigned to its slot. -/
theorem routedWay_charged (hp : parameters? key = some params) (read : ReadBefore) (r : Round)
    (hw : params.schedule.work r ≤ 64) :
    Charged (routedWay key params read r).Bad (charge key params.schedule r) := by
  let s := params.schedule
  let p := s.policy
  cases r with
  | binding =>
    refine free_charged (ncard_bindingAccept_le (ranges_of_parameters hp)) ?_ rfl
    intro before t block accept
    obtain ⟨_, _, rfl, -⟩ := (bindingAccept_iff _ _ _ _).mp accept
    exact ⟨by simp [bindingState, Transcript.absorbAll, Transcript.new],
      by simp [indexOfBlock, bindingState, Transcript.absorbAll, Transcript.new, Schedule.slot], .inl rfl⟩
  | batch => exact worked_charged hp read .batch _ 2 (Tier.first.list p) hw rfl rfl rfl rfl
  | join =>
    exact worked_charged hp read .join _ (s.second.bindingSamples p.secondLog + s.first.queries)
      (Tier.second.list p) hw (by change 1 + _ + _ = _; rw [Nat.add_assoc, Nat.add_comm 1])
      rfl rfl rfl
  | queries tier => exact rows_charged hp read tier hw
  | pin => exact selected_charged (ncard_fields_le hp read .pin (s.coordinates .pin)) rfl
  | fold tier i part =>
    cases part with
    | points =>
      let r := Round.fold tier i .points
      let head := s.coordinates (batchBefore tier i)
      let count := s.coordinates r
      let size := (s.term r).set
      have hc (log : blake3.Log) (t : Transcript) :
          {x : Fin (head + count) → F128 |
            suffix key params read r head log t (List.ofFn x) = true}.ncard ≤
            (2 ^ 128) ^ head * size :=
        ncard_suffix_le (acceptsFields key params read r) head count size log t
          (ncard_fields_le hp read r count log)
      refine selected_charged hc ?_
      change (⟨(2 ^ 128) ^ head * size, (2 ^ 128) ^ (head + count), 0⟩ : Term).error =
        (⟨size, (2 ^ 128) ^ count, 0⟩ : Term).error
      simp only [Term.error, pow_zero, mul_one, pow_add, Nat.cast_mul]
      exact mul_div_mul_left _ _ (by positivity)
    | challenge =>
      exact worked_charged hp read (.fold tier i .challenge) _ 0
        (s.term (.fold tier i .challenge)).set hw rfl rfl rfl (by rw [pow_zero, mul_one])
    | batch =>
      exact worked_charged hp read (.fold tier i .batch) _ (samplesFor p s.security tier i)
        (tier.list p) hw rfl rfl rfl rfl

end PQZcash.Hinoki.Common

module

public import PQZcash.Hinoki.Common.Shared

@[expose] public section

/-!
# S1 soundness and extraction in the random oracle model

Combine the arithmetic stage proofs using the S1 reader, decoder and
game. The adversary can choose the statement and proof adaptively.
The budget includes the queries made by the verifier. Only the analysis
uses an enlarged log in which binding queries come first.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition
open scoped ENNReal NNRat

variable {key : Key} {A : Adversary} {params : Parameters}

noncomputable def stages (params : Parameters) (A : Adversary) (P : StageParts key)
    (hd : key.header.domain.length < 2 ^ 64) :
    StageWays (stageModel params) key A (stageClasses P.counts)
      (fun O s => challengeEvent key (A.runTables O).1 O P.layout P.setup s
        ((stageModel params).message key A O)) :=
  (RingSwitchTie.sixthWays P hd).append ((bitzWays P hd).append
    ((bitSumcheckWays P hd).append (pallasStageWays P hd)))

theorem stages_extra (params : Parameters) (A : Adversary) (P : StageParts key)
    (hd : key.header.domain.length < 2 ^ 64) :
    (stages params A P hd).extra.length = 2 := rfl

theorem stage_cases (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64)
    {y : Result × blake3.Log} (h : StageEvent key (orderedGame key A params) params y) :
    let T := stages params A P hd
    Breaks T.ways (pairEvents ++ T.extra) y.2 ∨ TreeEvent rootOf y.2 := by
  intro T
  obtain ⟨O, layout, setup, s, msg, result, log, hl, hs, accept, extracted, event⟩ := h
  cases Option.some.inj (P.layout_eq.symm.trans hl)
  cases Option.some.inj (P.setup_eq.symm.trans hs)
  have eq : (game key A).runTables O = y.1 := (runTables_intercept _ _ _).symm.trans result
  rw [← eq, game, runTables_soundnessGame] at accept extracted event
  rw [← log] at extracted ⊢
  refine or_iff_not_imp_right.mpr fun safe => ?_
  refine T.bad O s (accept.checked safe) ?_
  have same : (stageModel params).message key A O = msg := by
    change (extract key ((orderedGame key A params).logFrom O []) (A.runTables O).2).getD [] = _
    rw [extracted]
    rfl
  rw [same]
  exact event

/-- The two query budgets and the digest events. Only the ordered log
contains binding prefetches. -/
def gameError (c : Counts) (s : Schedule) (queries enlarged pairs : ℕ) : ℚ≥0 :=
  queries * sharedRate c s + enlarged * enlargedRate c s + pairs * pairError enlarged

/-- Combine the challenge events before applying the budget. There are
eight original pair events, a context guess for each of BitZ and ring
switch, and six bounds for reading the first tree. -/
theorem stage_prob_le (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64)
    (hp : parameters? key = some params) (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    let G := orderedGame key A params
    let m := ∑ i, q i
    (G.runRandom []).toOuterMeasure {y | StageEvent key G params y ∨
      RoutedHit key params (reader key params) y.2} ≤
      bound (gameError P.counts params.schedule m (m + 2 * q .transcript) 16) := by
  intro G m
  let T := stages params A P hd
  let q' := fun j => if j = Blake3Oracle.transcript then 3 * q .transcript else q j
  have ho : G.QueryBound q' := ordered_bound _ hq
  let n := ∑ i, q' i
  let pallas := pallasStageWays (M := stageModel params) (A := A) P hd
  have hw : (G.runRandom []).toOuterMeasure {y | wayHit pallas.ways y.2} ≤
      bound (n * Class.sumError P.counts.pallas) := by
    refine (toOuterMeasure_exists_mem_le (G.runRandom []) pallas.ways
      (fun w => {y | w.Bad y.2}) (fun w => bound (n * w.term.error))
      (fun w hw => pallas.le w hw ho)).trans_eq ?_
    rw [sum_bound_ways, pallas.terms_eq, Class.sumError]
  have binding := bindingWay_le (ranges_of_parameters hp) ho
  have shared := shared_prob_le P hd hp hc hq
  have events : (G.runRandom []).toOuterMeasure {y | ∃ B ∈ pairEvents ++ T.extra, B y.2} ≤
      10 * bound (pairError n) := by
    refine (toOuterMeasure_exists_mem_le (G.runRandom []) (pairEvents ++ T.extra)
      (fun B => {y | B y.2}) (fun _ => bound (pairError n)) ?_).trans_eq ?_
    · intro B hB
      rcases List.mem_append.mp hB with hb | hb
      · exact pairEvents_le ho le_rfl B hb
      · exact T.extra_le B hb ho
    · rw [List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_append,
        length_pairEvents, show T.extra.length = 2 from stages_extra _ _ _ _]
      norm_num
  have tree : (G.runRandom []).toOuterMeasure {y | TreeEvent rootOf y.2} ≤
      6 * bound (pairError n) := by
    refine (treeEvent_le rootOf ho).trans_eq ?_
    rw [pairError, bound_div_natCast _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  refine (MeasureTheory.measure_mono ?_).trans
    ((or_le (or_le shared (or_le hw binding)) (or_le events tree)).trans_eq ?_)
  · intro y hy
    rcases hy with stage | ⟨r, hr, bad⟩
    · rcases stage_cases P hd stage with (⟨w, mem, bad⟩ | event) | broken
      · change w ∈ (RingSwitchTie.sixthWays (M := stageModel params) (A := A) P hd).ways ++
          ((bitzWays (M := stageModel params) (A := A) P hd).ways ++
          ((bitSumcheckWays (M := stageModel params) (A := A) P hd).ways ++ pallas.ways)) at mem
        simp only [List.mem_append] at mem
        rcases mem with h | h | h | h
        · exact .inl (.inl (.inr (.inl ⟨w, h, bad⟩)))
        · exact .inl (.inl (.inl (.inr ⟨w, h, bad⟩)))
        · exact .inl (.inl (.inl (.inl ⟨w, h, bad⟩)))
        · exact .inl (.inr (.inl ⟨w, h, bad⟩))
      · exact .inr (.inl event)
      · exact .inr (.inr broken)
    · by_cases eq : r = .binding
      · subst r
        exact .inl (.inr (.inr bad))
      · exact .inl (.inl (.inr (.inr ⟨r, hr, eq, bad⟩)))
  have budget : n = m + 2 * q .transcript := sum_pointsFirst_budget q
  rw [gameError, enlargedRate, ← budget, binding_term params.schedule, mul_add,
    bound_add, bound_add, bound_add, bound_mul (16 : ℕ), ← add_mul]
  norm_num [bound, n, m]

noncomputable def verifierError (c : Counts) (params : Parameters)
    (q : Blake3Oracle → ℕ) : ℝ≥0∞ :=
  let m := ∑ i, q i
  bound (gameError c params.schedule m (m + 2 * q .transcript) 36)

/-- The extractor reads the proof and the original log. The bound covers
all challenges of all five stages and all Merkle and digest events. -/
theorem extract_prob_le (P : StageParts key) (hp : parameters? key = some params)
    (hd : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      verifierError P.counts params q := by
  refine (extract_ordered_le key A params).trans ((ordered_events_le hp hkey hrange hq).trans
    ((add_le_add (stage_prob_le P hd hp hc hq) le_rfl).trans_eq ?_))
  rw [verifierError, ← bound_add]
  simp only [gameError, Nat.cast_ofNat]
  congr 1
  ring

/-- A false statement has no satisfying extracted message. -/
theorem soundness_prob_le (P : StageParts key) (hp : parameters? key = some params)
    (hd : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      verifierError P.counts params q := by
  refine le_trans (MeasureTheory.measure_mono ?_) (extract_prob_le P hp hd hkey hrange hc hq)
  rintro y ⟨yes, no⟩
  exact ⟨yes, fun ⟨msg, _, sat⟩ => no ⟨msg, sat⟩⟩

end PQZcash.Hinoki.Common

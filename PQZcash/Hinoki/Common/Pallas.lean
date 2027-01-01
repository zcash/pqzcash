module

public import PQZcash.Hinoki.Common.Check
public import PQZcash.Hinoki.Common.PallasWork

@[expose] public section

/-!
# Charging the Pallas checks to the circuit transcript

The point, sacrifices and product checks use plain field samples. Gate
rounds, the projection and the batch of forms use the work test. All
eight classes charge only queries of the circuit proof.
-/

namespace PQZcash.Hinoki.Common

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition

variable {key : Key} {M : StageModel} {A : Adversary}

theorem pallasStates_stage {sets : blake3.Log → Transcript → Set Fp} {n : ℕ}
    (hsets : ∀ log s, (sets log s).ncard ≤ n)
    (hstage : ∀ log s c, c ∈ sets log s → s.context = .circuitProof) :
    (Way.ofPallasStates sets n).OfStage .circuitProof := by
  refine Way.ofStates_stage (by norm_num) (fun log s => ?_) (by decide) (by decide)
    fun log s b hb => hstage log s (pallasOfBlock b) hb
  rw [bound_error _ (by norm_num [Term.pallas])]
  simpa [Term.pallas] using uniform_pallasOfBlock_le (hsets log s)

theorem pallasWay_stage {α : Type} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ}
    {S : (ℕ → Bool) → PallasData α → Set Fp} {n : ℕ}
    (hcard : ∀ bits s d, PallasAt key step k s d → (S bits d).ncard ≤ n)
    (bits : blake3.Log → Transcript → ℕ → Bool) :
    (pallasWay key step k S bits n).OfStage .circuitProof :=
  pallasStates_stage (ncard_pallasSets_le hstep hcard bits)
    fun _ _ _ ⟨_, hd, _⟩ => pallasAt_context hstep hd

noncomputable def workedGate (M : StageModel) (P : StageParts key) (i : ℕ) : Way :=
  workedWay key (gatePrefix key.relation i) (gateSets key P.layout) (bitsAt M key P)
    P.counts.gateDegree

noncomputable def workedProjection (M : StageModel) (P : StageParts key) : Way :=
  workedWay key (projectionPrefix key.relation) (projectionSets key P.layout)
    (bitsAt M key P) P.counts.factors

noncomputable def workedForms (M : StageModel) (P : StageParts key) : Way :=
  workedWay key (formsPrefix key.relation) (formsSets key P.layout) (bitsAt M key P)
    P.counts.forms

noncomputable def pallasList (M : StageModel) (P : StageParts key) : List Way :=
  [ (List.range (arity P.counts.equations)).map (pointWay key (equationsAt M key P)),
    (List.range P.counts.gateRounds).map (workedGate M P),
    (List.range P.counts.ownSacrifices).map (ownWay M key P),
    [workedProjection M P],
    (List.range P.counts.batchRounds).map (batchMixWay M key P),
    (List.range P.counts.batchRounds).map (batchRoundWay M key P),
    (List.range (if P.counts.batched then 1 else 0)).map (fun _ => batchSacrificeWay M key P),
    [workedForms M P] ].flatten

theorem pallasList_stage (P : StageParts key) :
    ∀ w ∈ pallasList M P, w.OfStage .circuitProof := by
  intro w hw
  simp only [pallasList, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_singleton] at hw
  rcases hw with point | gate | own | rfl | mix | round | sacrifice | rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp point
    refine pallasStates_stage (ncard_pointSets_le key (equationsAt M key P) i) ?_
    rintro _ _ _ ⟨d, ⟨_, rfl⟩, _⟩
    exact context_afterChallenges _ _
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp gate
    exact workedWay_stage (recorded_gatePrefix key.relation i)
      (fun bits _ d _ => ncard_gateSets_le key P.layout bits d) (bitsAt M key P)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp own
    exact pallasStates_stage (ncard_circuitPallas_le
      (fun _ _ => (ncard_ownSets key P.layout j _).le)) fun _ _ _ h => h.1
  · exact workedWay_stage (recorded_projectionPrefix key.relation)
      (fun bits _ d _ => ncard_projectionSets_le key P.layout bits d) (bitsAt M key P)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp mix
    exact pallasWay_stage
      (fun batch => recorded_batchPrefix key.relation (recorded_batchMix i) batch)
      (fun bits _ d _ => ncard_batchMixSets_le key P.layout bits d) (bitsAt M key P)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp round
    exact pallasWay_stage
      (fun batch => recorded_batchPrefix key.relation
        (recorded_batchRoundPart key.relation.pallasLayout i) batch)
      (fun bits _ d _ => ncard_batchRoundSets_le key P.layout bits d) (bitsAt M key P)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp sacrifice
    exact pallasStates_stage (ncard_circuitPallas_le
      (fun _ _ => (ncard_batchSacrificeSets key P.layout _).le)) fun _ _ _ h => h.1
  · refine workedWay_stage (recorded_formsPrefix key.relation) (fun bits _ d _ => ?_)
      (bitsAt M key P)
    rw [P.forms]
    exact ncard_formsSets_le key P.layout bits d

/-- Check the multiplicities and work factors against the executable checker. -/
theorem pallasList_terms (P : StageParts key) :
    (pallasList M P).map Way.term = Class.terms (pallasClasses P.counts) := by
  simp [pallasList, Class.terms, pallasClasses, Function.comp_def, pointWay, ownWay,
    batchMixWay, batchRoundWay, batchSacrificeWay, pallasWay, Way.ofPallasStates,
    Way.ofStates, Way.ofTargets, workedGate, workedProjection, workedForms, workedWay,
    workedPallas, List.map_const']

private theorem mem_round {f : ℕ → Way} {i n : ℕ} (hi : i < n) :
    f i ∈ (List.range n).map f :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

noncomputable def pallasWays (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (pallasClasses P.counts) (M.pallasWrongOf key A P) where
  ways := pallasList M P
  terms_eq := pallasList_terms P
  le w hw _ hq := (pallasList_stage P w hw).le hq
  extra := []
  extra_le _ h := by cases h
  bad O s run wrong := by
    rw [List.append_nil]
    simp only [Breaks, pallasList, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append, List.mem_singleton]
    refine or_iff_not_imp_right.mpr fun safe => ?_
    rcases wrong with point | gate | own | projection | (mix | round | sacrifice) | forms
    · obtain ⟨i, hi, bad⟩ := (point_breaks P hd run point).resolve_right safe
      exact ⟨_, .inl (mem_round hi), bad⟩
    · obtain ⟨_, ran, i, hi, state, masked, x,
        ⟨mid, after, prefixRun, grind, toGate, asked, size, degree⟩, mem⟩ := gate
      have bad := worked_breaks P hd run (recorded_gatePrefix key.relation i)
        (ran.result_gatePrefix prefixRun) grind (toGate.trans ran.prefix_afterGate)
        (fun q hq => ran.mem_asked_gate (asked q hq)) (S := gateSets key P.layout)
        P.counts.gateDegree ⟨by rw [size]; exact hi, degree.le, mem⟩
      exact ⟨_, .inr (.inl (mem_round hi)), bad.resolve_right safe⟩
    · obtain ⟨j, hj, bad⟩ := (own_breaks P hd run own).resolve_right safe
      exact ⟨_, .inr (.inr (.inl (mem_round hj))), bad⟩
    · obtain ⟨_, ran, mem⟩ := projection
      have bad := worked_breaks P hd run (recorded_projectionPrefix key.relation)
        ran.result_projectionPrefix ran.projection ran.prefix_afterProjection
        (fun _ hq => ran.mem_asked_projection hq) (S := projectionSets key P.layout)
        P.counts.factors (Finset.mem_coe.mpr mem)
      exact ⟨_, .inr (.inr (.inr (.inl rfl))), bad.resolve_right safe⟩
    · obtain ⟨i, hi, bad⟩ := (batchMix_breaks P hd run mix).resolve_right safe
      exact ⟨_, .inr (.inr (.inr (.inr (.inl (mem_round hi))))), bad⟩
    · obtain ⟨i, hi, bad⟩ := (batchRound_breaks P hd run round).resolve_right safe
      exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inl (mem_round hi)))))), bad⟩
    · obtain ⟨batched, bad⟩ := (batchSacrifice_breaks P hd run sacrifice).resolve_right safe
      have hi : 0 < (if P.counts.batched then 1 else 0) := by rw [batched]; decide
      exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl (mem_round hi))))))), bad⟩
    · obtain ⟨_, ran, mem⟩ := forms
      have bad := worked_breaks P hd run (recorded_formsPrefix key.relation)
        ran.result_formsPrefix ran.final (by rw [ran.transcript])
        (fun _ hq => ran.mem_asked_forms hq) (S := formsSets key P.layout)
        P.counts.forms (by
          refine ⟨ran.forms, ?_⟩
          dsimp only
          rw [← ran.batch]
          exact mem)
      exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))), bad.resolve_right safe⟩

/-- Keep the two sumchecks in one list so that the charge for a circuit
query covers both sets of events without assuming independence. -/
noncomputable def circuitWays (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (circuitClasses P.counts)
      (fun O s => M.bitSumcheckWrongOf key A P O s ∨ M.pallasWrongOf key A P O s) :=
  (bitSumcheckWays P hd).append (pallasWays P hd)

theorem circuitWays_stage (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64) :
    ∀ w ∈ (circuitWays (M := M) (A := A) P hd).ways, w.OfStage .circuitProof := by
  intro w hw
  rcases List.mem_append.mp hw with bits | pallas
  · exact bitSumcheckWays_stage (M := M) (A := A) P hd w bits
  · exact pallasList_stage (M := M) P w pallas

end PQZcash.Hinoki.Common

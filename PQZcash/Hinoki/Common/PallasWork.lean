module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasTies

@[expose] public section

/-!
# Pallas challenges after circuit work

The work hash and the following challenge form a single test. The first
query that touches either one fixes the log used to read the message.
A guessed seed or a digest collision uses the existing pair events.
-/

namespace PQZcash.Hinoki.Common

open CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Step (asked)
open scoped ENNReal

variable {key : Key} {M : StageModel} {A : Adversary}

open Classical in
noncomputable def pallasTest (sets : blake3.Log → Transcript → Set Fp)
    (before : blake3.Log) (t : Transcript) : Blake3Comp Bool :=
  .query .transcript (t.sampleQuery 64) fun b =>
    .pure (decide (pallasOfBlock b ∈ sets before t))

theorem chance_pallasTest (sets : blake3.Log → Transcript → Set Fp)
    (before : blake3.Log) (t : Transcript) :
    chance (pallasTest sets before t) [] =
      (uniform Block).toOuterMeasure {b | pallasOfBlock b ∈ sets before t} := by
  classical
  refine (chance_query (spec := blake3) .transcript (t.sampleQuery 64)
    (fun b => .pure (decide (pallasOfBlock b ∈ sets before t))) []).trans ?_
  rw [PMF.toOuterMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  change Block at b
  by_cases h : pallasOfBlock b ∈ sets before t
  · rw [Set.indicator_of_mem (show b ∈ {b | pallasOfBlock b ∈ sets before t} from h)]
    simp [chance_pure, h]
    rfl
  · rw [Set.indicator_of_notMem (show b ∉ {b | pallasOfBlock b ∈ sets before t} from h)]
    simp [chance_pure, h]

theorem bound_pallas_work (n : ℕ) :
    bound (Term.pallas n 10).error =
      (2 ^ 10 : ℝ≥0∞)⁻¹ * bound (Term.pallas n).error := by
  rw [bound_error _ (by norm_num [Term.pallas]), bound_error _ (by norm_num [Term.pallas])]
  have hne : ((256 ^ 64 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have htop : ((256 ^ 64 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [Term.pallas, pow_zero, mul_one, Nat.cast_mul _ (2 ^ 10), Nat.cast_pow 2 10,
    Nat.cast_ofNat, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl htop)]
  ring

noncomputable def workedPallas (sets : blake3.Log → Transcript → Set Fp) (n : ℕ) : Way :=
  ⟨fun log => CircuitWorkHit (pallasTest sets) log ∧
    ¬log.HasProjCollision .transcript Transcript.half, Term.pallas n 10⟩

/-- Charge the joint test once, at its first touch. A sample before the work
hash still fixes a unique test outside the collision event. -/
theorem workedPallas_stage {sets : blake3.Log → Transcript → Set Fp} {n : ℕ}
    (hsets : ∀ log s, (sets log s).ncard ≤ n)
    (hstage : ∀ log s c, c ∈ sets log s → s.context = .circuitProof) :
    (workedPallas sets n).OfStage .circuitProof := by
  refine circuitWorkHit_charged ?_ fun before t nonce x _ hcontext htouch _ => ?_
  · intro before s x hx
    rcases reaches_query_iff.mp hx with rfl | ⟨b, h⟩
    · exact ⟨[], 64, by simp, by norm_num, by rw [List.map_nil, List.append_nil]⟩
    · exact absurd h (not_reaches_pure _ _)
  by_cases hk : t.context = .circuitProof
  · refine ⟨bound (Term.pallas n).error, fun seed => ?_, ?_⟩
    · rw [chance_pallasTest, bound_error _ (by norm_num [Term.pallas])]
      simpa [Term.pallas] using uniform_pallasOfBlock_le
        (hsets before (afterCircuitWork t seed nonce))
    · have hstageOf : stageOf before x = some .circuitProof := by
        rcases htouch with ⟨seed, outputs, len, -, -, rfl⟩ | ⟨answer, -, rfl⟩
        · exact (stageOf_sampleQuery
            (s := ⟨t.context, (afterCircuitWork t seed nonce).history ++ outputs.map .sampled⟩)
            (by change t.context ≠ _; rw [hk]; decide) hcontext before len).trans
              (congrArg some hk)
        · exact stageOf_circuitWorkQuery before _ nonce
      rw [stageCharge_of_stageOf hstageOf]
      exact (bound_pallas_work n).ge
  · refine ⟨0, fun seed => ?_, by simp⟩
    rw [chance_pallasTest]
    have empty : {b | pallasOfBlock b ∈ sets before (afterCircuitWork t seed nonce)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun b hb =>
        hk (hstage before (afterCircuitWork t seed nonce) (pallasOfBlock b) hb)
    rw [empty, MeasureTheory.measure_empty]

theorem pallasAt_context {α : Type} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ}
    {s : Transcript} {d : PallasData α} (h : PallasAt key step k s d) :
    s.context = .circuitProof := by
  obtain ⟨O, inputs, proof, start, mid, entries, hs, hp, -, rfl, -, -⟩ := h
  obtain ⟨_, hc, -, -⟩ := Verifier.history_of_start hs
  exact ((hstep _).grows O _ _ _ hp).1.trans
    ((grows_startOf key O inputs proof start).1.trans hc)

/-- The replay datum ends before the seed and nonce. Its target set is
read at the state immediately after those two entries. -/
noncomputable def workedWay {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α)
    (S : (ℕ → Bool) → PallasData α → Set Fp) (bits : blake3.Log → Transcript → ℕ → Bool)
    (n : ℕ) : Way :=
  workedPallas (pallasSets key step 2 S bits) n

theorem workedWay_stage {α : Type} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch))
    {S : (ℕ → Bool) → PallasData α → Set Fp} {n : ℕ}
    (hcard : ∀ bits s d, PallasAt key step 2 s d → (S bits d).ncard ≤ n)
    (bits : blake3.Log → Transcript → ℕ → Bool) :
    (workedWay key step S bits n).OfStage .circuitProof :=
  workedPallas_stage (ncard_pallasSets_le hstep hcard bits)
    fun _ _ _ ⟨_, hd, _⟩ => pallasAt_context hstep hd

/-- An accepted grind with a bad challenge gives the joint event or one
of the existing pair events. The read uses the log before the first touch,
even when the prover queried the challenge before the work hash. -/
theorem worked_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {α : Type}
    {step : Pallas.Batch → Pallas.Step α} (hstep : ∀ batch, pallasFrame.Recorded (step batch))
    {a : α} {mid last : Pallas.Exchange} {x : Fp}
    (hprefix : (step ((key.relation.batch (A.runTables O).1 s.start).runTables O).1).result O
        (Pallas.startOf key s.proof
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).2)
      = .ok (a, mid))
    (hgrind : Pallas.grind.result O mid = .ok (x, last))
    (hto : last.transcript.history <+: s.pallas.transcript.history)
    (hasked : ∀ q ∈ asked Pallas.grind O mid,
      q ∈ asked (Pallas.reduce key.relation
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).1) O
        (Pallas.startOf key s.proof
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).2))
    {S : (ℕ → Bool) → PallasData α → Set Fp} (n : ℕ)
    (hmem : x ∈ S (P.bits (M.message key A O))
        ⟨((key.relation.batch (A.runTables O).1 s.start).runTables O).1, a, mid.checks⟩) :
    (workedWay key step S (bitsAt M key P) n).Bad (M.log key A O)
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  classical
  by_cases pair : ∃ B ∈ pairEvents, B (M.log key A O)
  · exact .inr pair
  obtain ⟨nonce, t, check, queries, hx, _, sample⟩ := pallasGrind_work hgrind
  obtain ⟨ht, -, pass⟩ := Transcript.of_checkCircuitWork check
  have eq : t = afterCircuitWork mid.transcript (circuitSeed O mid.transcript) nonce := by
    rw [ht]
    change (⟨_, _ ++ [_] ++ [_]⟩ : Transcript) = _
    rw [List.append_assoc]
    rfl
  clear ht
  subst t
  obtain ⟨ctx, grows⟩ := (hstep _).grows O _ _ mid hprefix
  obtain ⟨ctx', grows'⟩ := grows_startOf key O (A.runTables O).1 s.proof s.start
  dsimp only [pallasFrame] at ctx grows
  have fromStart : s.start.history <+: mid.transcript.history := grows'.trans grows
  have toEnd := (recorded_pallasGrind.grows O _ _ _ hgrind).2.trans hto
  have valid := (state_of_pallas hdomain hrun (ctx.trans ctx') fromStart toEnd).1
  obtain ⟨_, hcircuit, -, -⟩ := Verifier.history_of_start hrun.starts
  have later : ∀ more : List Transcript.Entry,
      HoldsProof s.proof ⟨mid.transcript.context, mid.transcript.history ++ more⟩ := by
    intro more
    obtain ⟨rest, hr⟩ := fromStart
    rw [ctx, ctx', hcircuit, ← hr, List.append_assoc]
    exact holdsProof_circuit hrun.starts _
  have hgame : ∀ q ∈ asked Pallas.grind O mid, q ∈ (M.ordered key A).queries O :=
    fun q hq => M.mem_ordered key A O (mem_queries_game_of_reduce hrun (hasked q hq))
  rw [Transcript.queries_checkCircuitWork] at queries
  refine .inl ⟨?_, fun hc => pair ⟨_, List.mem_cons_self, hc⟩⟩
  refine (circuitWorkHit_logFrom (C := pallasTest (pallasSets key step 2 S (bitsAt M key P)))
    (M.ordered key A) O valid (by rw [ctx, ctx', hcircuit]; decide)
    (hgame _ (queries _ List.mem_cons_self))
    (hgame _ (queries _ (List.mem_cons_of_mem _ List.mem_cons_self))) pass ?_ ?_).resolve_right
      (fun hg => pair ⟨WorkGuess, List.mem_cons_of_mem _ List.mem_cons_self, hg⟩)
  · intro before q hq
    rw [List.mem_singleton.mp hq]
    exact hgame _ sample
  · intro after e before hlog touch
    let entries : List Transcript.Entry :=
      [.sampled (circuitSeed O mid.transcript).toList, .absorbed (encodeU64 nonce.toNat)]
    have read := (message_or_pair_of_touchesCircuitWork hrun.stable valid later
      hlog touch (later entries)).resolve_right pair
    apply decide_eq_true
    refine ⟨⟨((key.relation.batch (A.runTables O).1 s.start).runTables O).1, a, mid.checks⟩,
      ⟨O, (A.runTables O).1, s.proof, s.start, mid, entries, hrun.starts, hprefix, rfl, rfl,
        rfl, rfl⟩, ?_⟩
    rw [hx] at hmem
    rw [← read] at hmem
    exact hmem

end PQZcash.Hinoki.Common

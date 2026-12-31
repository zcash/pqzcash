module

public import PQZcash.Hinoki.Common.Adaptive
public import PQZcash.Hinoki.Common.Ties

@[expose] public section

/-!
# The S1 verifier game after the opening

For a false statement the extractor cannot provide a witness. In the
ordered game charge the opening challenges and the work and Merkle
exceptions to the query budget. The remaining events concern stages 3–6.
The end-to-end theorem bounds them using the arithmetic stage proofs.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep Beep.Analysis
open PQZcash.Hinoki.Composition (Stages Adversary bound sum_pointsFirst_budget)
open PQZcash.Hinoki.Composition.Opening (ownRootOf)
open scoped ENNReal

variable {key : Key} {params : Parameters} {A : Adversary}

def orderedGame (key : Key) (A : Adversary) (params : Parameters) : Blake3Comp Result :=
  ordered params.schedule.policy (game key A)

def StageEvent (key : Key) (G : Blake3Comp Result) (params : Parameters)
    (y : Result × blake3.Log) : Prop :=
  ∃ O layout setup s message,
    G.runTables O = y.1 ∧ G.logFrom O [] = y.2 ∧
    key.bitz? = some layout ∧ key.ringSwitchSetup? = some setup ∧
    Accepted O key y.1.statement y.1.proof params s ∧ extract key y.2 y.1.proof = some message ∧
    challengeEvent key y.1.statement O layout setup s message

theorem ordered_cases (hp : parameters? key = some params)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (O : blake3.Tables) :
    let G := orderedGame key A params
    let y := (G.runTables O, G.logFrom O [])
    ExtractionFailure key y → StageEvent key G params y ∨
      RoutedHit key params (reader key params) y.2 ∨
      Exceptions key params y.2 ∨ TreeEvent (ownRootOf 0) y.2 := by
  intro G y failed
  have out : G.runTables O = (game key A).runTables O := runTables_intercept _ _ _
  rcases failure_cases hp hkey hrange O out (ordered_queries _ _ _) failed with rem | bad
  swap
  · rcases bad with binding | tree
    · exact .inr (.inl ⟨.binding, by simp [rounds], binding⟩)
    · exact .inr (.inr (.inr tree))
  obtain ⟨tables, layout, setup, s, msg, result, log, hl, hs, accept, extracted, event⟩ := rem
  rcases event with stage | exchange
  · exact .inl ⟨tables, layout, setup, s, msg, result, log, hl, hs, accept, extracted, stage⟩
  have hr : (game key A).runTables tables = y.1 := (runTables_intercept _ _ _).symm.trans result
  have asked : (opening params s.switched).queries tables ⊆ (game key A).queries tables := by
    apply List.Subset.trans accept.queries
    rw [← hr, game, runTables_soundnessGame, queries_soundnessGame]
    simp only [decision, queries_bind, queries_pure, List.append_nil]
    exact fun _ hx => List.mem_append_right _ hx
  refine .inr ?_
  change G.logFrom tables [] = y.2 at log
  rw [← log] at exchange ⊢
  exact (accept.exchange_hit hs asked exchange).imp_right Or.inl

/-- The extra reads are charged only on transcript queries. -/
noncomputable def openingError (s : Schedule) (q : Blake3Oracle → ℕ) : ℝ≥0∞ :=
  let n := (∑ i, q i) + 2 * q .transcript
  bound (n * s.openingRate + (20 : ℕ) * Composition.pairError n)

open PQZcash.Hinoki.Composition (rootOf workGuess_prob_le halfCollision_prob_le)

/-- Separate the digest and tree exceptions, keeping the challenge events
together so the end-to-end proof can share the query budget. -/
theorem ordered_events_le (hp : parameters? key = some params)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    let G := orderedGame key A params
    let n := (∑ i, q i) + 2 * q .transcript
    (G.runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      (G.runRandom []).toOuterMeasure {y | StageEvent key G params y ∨
        RoutedHit key params (reader key params) y.2} +
        bound ((20 : ℕ) * Composition.pairError n) := by
  intro G n
  have h := ordered_bound params.schedule.policy hq
  have ex := or_le (treeEvent_le rootOf h)
    (or_le (treeEvent_le (ownRootOf (offset key params)) h)
      (or_le (workGuess_prob_le h) (halfCollision_prob_le h)))
  have pair := or_le ex (treeEvent_le (ownRootOf 0) h)
  rw [sum_pointsFirst_budget, ite_eq_left rfl] at pair
  refine le_trans (PMF.toOuterMeasure_mono _ ?_)
    (or_le (le_refl _) (le_trans pair ?_))
  swap
  · have ht : q .transcript ≤ ∑ i, q i :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ _)
    have d := Composition.choose_div_le_pairError (show 3 * q .transcript ≤ n by unfold n; omega)
    have t := Composition.choose_div_le_pairError (le_refl n)
    have t6 := mul_le_mul_of_nonneg_left t (by norm_num : (0 : ℝ≥0∞) ≤ 6)
    rw [Composition.bound_mul (20 : ℕ), Composition.bound_natCast]
    refine le_trans (add_le_add (add_le_add t6 (add_le_add t6 (add_le_add d d))) t6) ?_
    apply le_of_eq
    norm_num
    ring
  rintro ⟨out, log⟩ ⟨failed, support⟩
  obtain ⟨O, rfl, rfl⟩ := exists_tables_log_of_mem_support support
  exact or_assoc.mpr (ordered_cases hp hkey hrange O failed)

theorem ordered_reduction_prob_le (hp : parameters? key = some params)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    let G := orderedGame key A params
    (G.runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      (G.runRandom []).toOuterMeasure {y | StageEvent key G params y} +
        openingError params.schedule q := by
  intro G
  have rounds := routed_prob_le hp (reader key params) hc (ordered_bound params.schedule.policy hq)
  rw [sum_pointsFirst_budget] at rounds
  rw [openingError, Composition.bound_add, ← add_assoc]
  exact (ordered_events_le hp hkey hrange hq).trans
    (add_le_add (or_le (le_refl _) rounds) le_rfl)

/-- Soundness for the original game. Only the residual on the right uses
the enlarged log. No premise assumes the prover asked queries in order. -/
theorem soundness_reduction_prob_le (hp : parameters? key = some params)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    let G := orderedGame key A params
    ((game key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      (G.runRandom []).toOuterMeasure {y | StageEvent key G params y} +
        openingError params.schedule q := by
  let E : Set Result := {o | o.accepted = true ∧ ¬ ∃ msg, Satisfies key o.statement msg}
  refine le_trans (ordered_outcome params.schedule.policy (game key A) E).symm.le ?_
  refine le_trans (MeasureTheory.measure_mono ?_)
    (ordered_reduction_prob_le hp hkey hrange hc hq)
  rintro y ⟨yes, no⟩
  exact ⟨yes, fun ⟨msg, _, sat⟩ => no ⟨msg, sat⟩⟩

end PQZcash.Hinoki.Common

module

public import PQZcash.Hinoki.Common.Stability

@[expose] public section

/-!
# Soundness reduction in the random oracle model for S1

The prover selects the public inputs and proof. Count its queries together
with the verifier's. Charge binding and Merkle exceptions to this budget.
Keep the remaining challenges as explicit events of the same run, since
their distributions can depend on earlier queries.
-/

namespace PQZcash.Hinoki.Common

open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep Beep.Analysis
open PQZcash.Hinoki.Composition (Adversary Stages bound)
open PQZcash.Hinoki.Composition.Opening (ownRootOf)
open scoped ENNReal

abbrev Result := Outcome (List (List Fp)) (List UInt8)

def decision (key : Key) (inputs : List (List Fp)) (bytes : List UInt8) : Blake3Comp Bool := do
  return (← run key inputs bytes).isOk

def game (key : Key) (A : Adversary) : Blake3Comp Result :=
  soundnessGame A (decision key)

def ExtractionFailure (key : Key) (y : Result × blake3.Log) : Prop :=
  y.1.accepted = true ∧ ¬ ∃ message, extract key y.2 y.1.proof = some message ∧
    Satisfies key y.1.statement message

def ExchangeHit (params : Parameters) (s : Stages) (log : blake3.Log) : Prop :=
  let p := params.schedule.policy
  let claim := s.switched.packed
  let word := firstWord log claim.root (Johnson.firstCode p)
  ∃ extended, extend p claim = .ok extended ∧
    let sets := setsFor p word claim extended s.opened.binding.points params.schedule.security
    BoundedFor p params.schedule.security sets ∧
      sets.Hit (committedWord log s.opened.messages.folded.root (Johnson.secondCode p))
        s.opened.messages

/-- Only the exchange and the stage challenges remain here. The witnesses
refer to one run producing this proof, statement, decision and log. -/
def Residual (key : Key) (G : Blake3Comp Result) (params : Parameters)
    (hit : Stages → blake3.Log → Prop) (y : Result × blake3.Log) : Prop :=
  ∃ O layout setup s message,
    G.runTables O = y.1 ∧ G.logFrom O [] = y.2 ∧
    key.bitz? = some layout ∧ key.ringSwitchSetup? = some setup ∧
    Accepted O key y.1.statement y.1.proof params s ∧ extract key y.2 y.1.proof = some message ∧
    (challengeEvent key y.1.statement O layout setup s message ∨ hit s y.2)

def Remaining (key : Key) (A : Adversary) (params : Parameters) : Result × blake3.Log → Prop :=
  Residual key (game key A) params (ExchangeHit params)

variable {key : Key} {A : Adversary} {params : Parameters}

theorem failure_cases {G : Blake3Comp Result} (hp : parameters? key = some params)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (O : blake3.Tables)
    (result : G.runTables O = (game key A).runTables O)
    (queries : (game key A).queries O ⊆ G.queries O)
    (failed : ExtractionFailure key (G.runTables O, G.logFrom O [])) :
    Residual key G params (ExchangeHit params) (G.runTables O, G.logFrom O []) ∨
      (bindingWay params.schedule.policy).Bad (G.logFrom O []) ∨
      TreeEvent (ownRootOf 0) (G.logFrom O []) := by
  have out := result.trans (runTables_soundnessGame O A (decision key))
  obtain ⟨yes, no⟩ := failed
  simp only [out, decision, runTables_bind, runTables_pure] at yes no
  have hrun : (run key (A.runTables O).1 (A.runTables O).2).runTables O = .ok () := by
    cases h : (run key (A.runTables O).1 (A.runTables O).2).runTables O with
    | error err => rw [h] at yes; cases yes
    | ok value => rfl
  have asked : (run key (A.runTables O).1 (A.runTables O).2).queries O ⊆
      G.queries O := by
    apply List.Subset.trans _ queries
    simp only [game, queries_soundnessGame, decision, queries_bind, queries_pure,
      List.append_nil]
    exact fun _ hx => List.mem_append_right _ hx
  obtain ⟨_, mem, valid⟩ := G.logFrom_spec O (log := []) (by simp)
  obtain ⟨layout, setup, params', s, msg, ext, hl, hs, accepted, extracted, he, cases⟩ :=
    extract_or_event hrun valid (fun _ hx => List.mem_keys_of_mem (mem _ (asked hx)))
      hkey hrange
  have eq := Option.some.inj (accepted.parameters.symm.trans hp)
  subst params'
  have rem : challengeEvent key (A.runTables O).1 O layout setup s msg ∨
      ExchangeHit params s (G.logFrom O []) →
      Residual key G params (ExchangeHit params) (G.runTables O, G.logFrom O []) := by
    intro event
    rw [out]
    exact ⟨O, layout, setup, s, msg, out, rfl, hl, hs, accepted, extracted, event⟩
  rcases cases with holds | stage | (binds | exchange) | collision
  · exact False.elim (no ⟨msg, extracted, accepted.takes, layout, setup, hl, hs, holds⟩)
  · exact .inl (rem (.inl stage))
  · obtain ⟨_, _, hb, _⟩ := of_opening accepted.opened
    rw [hb] at binds
    have hqs := (queries_of_opening accepted.opened
      (fun _ hx => asked (accepted.queries hx))).1
    exact .inr (binding_or_tree G O s.switched.packed hqs binds)
  · have hn : s.opened.binding.points.length = 2 := by
      obtain ⟨_, _, hb, _⟩ := of_opening accepted.opened
      rw [hb, Beep.Join.length_points_samplePoints]
    exact .inl (rem (.inr ⟨ext, he, (opening_bounds hp _ _ he hn).2, exchange⟩))
  · exact .inr (.inr (.inl collision))

/-- The two binding samples cost one block per query. Each of the six
Merkle exceptions costs at most one digest guess per pair of queries. -/
noncomputable def bindingAndTreeError (p : Policy) (budget : ℕ) : ℝ≥0∞ :=
  bound (budget * (bindingWay p).term.error) + 6 * ((budget.choose 2 : ℝ≥0∞) / 2 ^ 256)

theorem reduction_prob_le (hp : parameters? key = some params)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      ((game key A).runRandom []).toOuterMeasure {y | Remaining key A params y} +
        bindingAndTreeError params.schedule.policy (∑ i, q i) := by
  refine le_trans (PMF.toOuterMeasure_mono _ ?_)
    (or_le (le_refl _) (or_le (bindingWay_le (ranges_of_parameters hp) hq)
      (treeEvent_le (ownRootOf 0) hq)))
  rintro ⟨out, log⟩ ⟨h, support⟩
  obtain ⟨O, rfl, rfl⟩ := exists_tables_log_of_mem_support support
  exact failure_cases (A := A) hp hkey hrange O rfl (List.Subset.refl _) h

end PQZcash.Hinoki.Common

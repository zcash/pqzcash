module

public import PQZcash.Hinoki.Common.Composition
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Extract
public import PQZcash.Oracle.Logged

@[expose] public section

/-!
# Extraction on the original S1 game

On an accepted run the verifier already asks the binding queries needed
by the extractor. Prefetching changes their order and can add transcript
entries for other commitments. The two logs yield exactly the same message.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Oracle.OracleSpec.Log (entriesOf)
open Beep
open PQZcash.Hinoki.Composition (Adversary bound entriesOf_intercept digestAt_congr)

variable {key : Key} {A : Adversary} {params : Parameters} {O : blake3.Tables}

theorem firstWord_ordered {α : Type} (p : Policy) (G : Blake3Comp α) (O : blake3.Tables)
    (root : Digest) (code : Code) :
    firstWord ((ordered p G).logFrom O []) root code = firstWord (G.logFrom O []) root code := by
  have extra : ∀ x z, z ∈ (prefetch p x).queries O → z.1 = .transcript := by
    intro x z hz
    obtain ⟨_, rfl, _⟩ := prefetch_queries p O x hz
    rfl
  have nodes := entriesOf_intercept (prefetch p) G O extra (i := .merkleNode) (by decide)
  have leaves := entriesOf_intercept (prefetch p) G O extra (i := .merkleLeaf) (by decide)
  funext i
  simp only [ordered, firstWord, digestAt_congr nodes root, preimage, leaves]

theorem pointsOf_log {α : Type} {G : Blake3Comp α} {p : Policy} {root seed : Digest}
    (hq : (binding p root seed).queries O ⊆ G.queries O) :
    pointsOf p (G.logFrom O []) root seed = ((binding p root seed).runTables O).points := by
  obtain ⟨_, mem, valid⟩ := G.logFrom_spec O (log := []) (by simp)
  rw [pointsOf, Beep.Join.runTables_answersFrom _ O Beep.Join.zeroTables valid
    (fun x hx => List.mem_keys_of_mem (mem x (hq hx)))]

theorem extract_ordered (p : Policy)
    (yes : ((game key A).runTables O).accepted = true) :
    extract key ((ordered p (game key A)).logFrom O []) (A.runTables O).2 =
      extract key ((game key A).logFrom O []) (A.runTables O).2 := by
  simp only [game, runTables_soundnessGame, decision, runTables_bind, runTables_pure] at yes
  have hrun : (run key (A.runTables O).1 (A.runTables O).2).runTables O = .ok () := by
    cases h : (run key (A.runTables O).1 (A.runTables O).2).runTables O with
    | error err => rw [h] at yes; cases yes
    | ok value => rfl
  obtain ⟨params, s, h⟩ := stages_of_run hrun
  have asked : (opening params s.switched).queries O ⊆ (game key A).queries O := by
    apply List.Subset.trans h.queries
    simp only [game, queries_soundnessGame, decision, queries_bind, queries_pure, List.append_nil]
    exact fun _ hx => List.mem_append_right _ hx
  have hb := (queries_of_opening h.opened asked).1
  obtain ⟨root, seed, _⟩ := h.openingChecks
  rw [root, seed] at hb
  have ho := List.Subset.trans hb (ordered_queries p (game key A) O)
  simp only [extract, h.parameters, Bind.bind, Option.bind, h.decoded, pointsOf_log hb,
    pointsOf_log ho, messageOf, firstWord_ordered]

theorem extract_ordered_le (key : Key) (A : Adversary) (params : Parameters) :
    let G := orderedGame key A params
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      (G.runRandom []).toOuterMeasure {y | ExtractionFailure key y} := by
  intro G
  refine event_prob_le_of_tables_log G (game key A) (fun O failed => ?_)
  have hr : G.runTables O = (game key A).runTables O := runTables_intercept _ _ _
  have eq := extract_ordered (key := key) (A := A) (O := O) params.schedule.policy failed.1
  rw [hr]
  simp only [Set.mem_ofPred, ExtractionFailure, game, runTables_soundnessGame] at failed ⊢
  rw [show G = ordered params.schedule.policy (game key A) from rfl, eq]
  exact failed

/-- For the original log the same bound applies to failure to extract a
satisfying message, even if some other satisfying message exists. -/
theorem extract_reduction_prob_le (hp : parameters? key = some params)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    let G := orderedGame key A params
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      (G.runRandom []).toOuterMeasure {y | StageEvent key G params y} +
        openingError params.schedule q := by
  exact (extract_ordered_le key A params).trans
    (ordered_reduction_prob_le hp hkey hrange hc hq)

end PQZcash.Hinoki.Common

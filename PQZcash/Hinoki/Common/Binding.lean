module

public import PQZcash.Hinoki.Common.Soundness
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Binding
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Merkle

@[expose] public section

/-!
# The S1 witness binding transcript

The compact frame is absorbed immediately after the first root. Bound the
binding event at a cut in the query log, before the prover learns the block.
-/

namespace PQZcash.Hinoki.Common

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Composition.Opening
  (ownRootOf ownRootOf_binding queries_samplePoints points_samplePoints)
open RingSwitch (PackedClaim)
open Beep (Policy Round bindingSet samplePoints)
open Beep.Join (seededClaim)
open Beep.Analysis

def bindingState (p : Policy) (root seed : Digest) : Transcript :=
  (Transcript.new .witnessBinding).absorbAll (policyHeader p (seededClaim root seed))

/-- The state of the binding points is valid. -/
theorem valid_bindingState (p : Policy) (root seed : Digest) :
    (bindingState p root seed).Valid := by
  intro e he
  simp only [bindingState, Transcript.absorbAll, Transcript.new, policyHeader, List.nil_append,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [Transcript.Entry.payload]

/-- The state of the binding points ends with a message. -/
theorem startsBlock_bindingState (p : Policy) (root seed : Digest) :
    StartsBlock (bindingState p root seed) := by
  intro output h
  simp [bindingState, Transcript.absorbAll, Transcript.new, policyHeader] at h

/-- **The state of the binding points fixes the root.** -/
theorem root_eq_of_bindingState {p : Policy} {root seed root' seed' : Digest}
    (h : bindingState p root seed = bindingState p root' seed') : root = root' := by
  have hhistory := congrArg Transcript.history h
  simp only [bindingState, Transcript.absorbAll, Transcript.new, policyHeader, seededClaim,
    List.nil_append, List.map_cons, List.map_nil, List.cons.injEq,
    Transcript.Entry.absorbed.injEq] at hhistory
  exact Vector.toList_inj.mp hhistory.1

open Classical in
/-- **Whether two points are in the binding set of the state that they are sampled from**, for
the log before them: the state is that of the binding points of some root, and the points are
in the binding set of the word that the log gives the root. -/
noncomputable def bindingAccept (p : Policy) (log : blake3.Log)
    (s : Transcript) (block : List F128) : Bool :=
  decide (∃ root seed, s = bindingState p root seed
    ∧ block ∈ bindingSet p (firstWord log root (Beep.Johnson.firstCode p)))

open Classical in
/-- Two points are accepted exactly if their state is that of the binding points of a root in
whose binding set they are. -/
theorem bindingAccept_iff (p : Policy) (log : blake3.Log) (s : Transcript)
    (block : List F128) :
    bindingAccept p log s block = true
      ↔ ∃ root seed, s = bindingState p root seed
        ∧ block ∈ bindingSet p (firstWord log root (Beep.Johnson.firstCode p)) := by
  unfold bindingAccept
  exact decide_eq_true_iff

/-- **The set of a state has at most `Round.setSize` pairs of points**, since the state
fixes the root and the list bound holds for every word. -/
theorem ncard_bindingAccept_le {p : Policy} (hr : Ranges p) (log : blake3.Log) (s : Transcript) :
    {q : Fin 2 → F128 | bindingAccept p log s (List.ofFn q) = true}.ncard
      ≤ Round.setSize p .binding := by
  by_cases hstate : ∃ root seed, s = bindingState p root seed
  · obtain ⟨root, seed, rfl⟩ := hstate
    obtain ⟨hfinite, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp
      (Beep.encard_bindingSet_le_of_list (evader_of_basis hr.first.size_le hr.first.lanes_le)
        (firstWord log root (Beep.Johnson.firstCode p)) (hr.encard_listOf_le _))
    refine (Set.ncard_le_ncard_of_injOn (fun q : Fin 2 → F128 => List.ofFn q) ?_
      List.ofFn_injective.injOn hfinite).trans hcard
    intro q hq
    obtain ⟨root', seed', hstate, hmem⟩ := (bindingAccept_iff p log _ _).mp hq
    rwa [← root_eq_of_bindingState hstate] at hmem
  · have hempty : {q : Fin 2 → F128 | bindingAccept p log s (List.ofFn q) = true} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun q hq => hstate ?_
      obtain ⟨root, seed, hs, -⟩ := (bindingAccept_iff p log _ _).mp hq
      exact ⟨root, seed, hs⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

/-- The two challenges have no work test. The log before the block
determines the set of bad pairs. -/
noncomputable def bindingWay (p : Policy) : Way :=
  Composition.Opening.Way.ofBlockSets (bindingAccept p) 2 (Round.setSize p .binding)

/-- The number of oracle queries times the single-block error bounds the
probability of a bad pair. -/
theorem bindingWay_le {α : Type} {p : Policy} (hr : Ranges p) {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (bindingWay p).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (bindingWay p).term.error) :=
  Composition.Opening.Way.ofBlockSets_le (ncard_bindingAccept_le hr) hq

/-! ## The tie -/

/-- **Binding points in their set make the log bad.** Suppose that a run against the functions
`O` asks the two queries of the binding points of a claim, and that the points are in the
binding set of the word that the first tree gives the claim's root, at the log before each query of
their block. Then the log of the run is bad in the class of the binding points. -/
theorem binding_bad {α : Type} {p : Policy} (G : Blake3Comp α)
    (O : blake3.Tables) (claim : PackedClaim)
    (hqueries : ∀ x ∈ (binding p claim.root claim.mixerSeed).queries O, x ∈ G.queries O)
    (hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
      InBlock 2 (bindingState p claim.root claim.mixerSeed) entry.1 →
      ((binding p claim.root claim.mixerSeed).runTables O).points
        ∈ bindingSet p (firstWord before claim.root (Beep.Johnson.firstCode p))) :
    (bindingWay p).Bad (G.logFrom O []) := by
  have hpoints : ((binding p claim.root claim.mixerSeed).runTables O).points
      = blockOf O (bindingState p claim.root claim.mixerSeed) 2 :=
    points_samplePoints O 2 _
  refine blockHit_logFrom (accept := bindingAccept p) G O
    (valid_bindingState p claim.root claim.mixerSeed)
    (startsBlock_bindingState p claim.root claim.mixerSeed) (by norm_num) (fun x hx => ?_)
    fun after entry before hlog hin => ?_
  · refine hqueries x ?_
    rw [binding, queries_samplePoints]
    exact hx
  · refine (bindingAccept_iff p _ _ _).mpr ⟨claim.root, claim.mixerSeed, rfl, ?_⟩
    rw [← hpoints]
    exact hset after entry before hlog hin

/-- A query of the block of the binding points is a query to the transcript oracle that holds
the root. -/
theorem holds_of_inBlock_binding (offset : ℕ) {p : Policy} {root seed : Digest} {count : ℕ}
    {x : blake3.Query} (h : InBlock count (bindingState p root seed) x) :
    x.1 = .transcript ∧ ownRootOf offset x = some root := by
  obtain ⟨blocks, -, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  have hhistory : (afterSamples (bindingState p root seed) blocks).history
      = Transcript.Entry.absorbed root.toList
        :: ((bindingState p root seed).history.tail ++ blocks.map fun block =>
          Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList) := by
    rw [history_afterSamples]
    rfl
  exact ownRootOf_binding offset (by rw [context_afterSamples]; rfl) hhistory 16

end PQZcash.Hinoki.Common

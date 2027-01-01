module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Class

@[expose] public section

/-!
# The tie of the binding points

The two binding points of the committed message are sampled before the opening's exchange, from
a transcript of their own: it absorbs the root, the frame, the number of data words and the
seed, and two field elements are sampled from it (`Beep.bindingPoints`). The opening's step
says that the points are in the set `Beep.bindingSet` of the word that the root commits to, or
the committed message is the one that the claim is about. This file ties that set to the log of
a run.

* `bindingState p root seed` is the state that the points are sampled from. It fixes the root
  (`root_eq_of_bindingState`).
* `bindingWay p read` is the class: the blocks of two elements from such a state that are in
  the binding set of the word that `read` gives the state's root, for the log before the block.
  Its term is that of the round `binding`, and `bindingWay_le` bounds its chance, for a key's
  policy with the hypothesis of the opening, whose zero evader bounds the set.
* `binding_bad` is the tie: if the points of a run are in the binding set of the word that
  `read` gives, at the log before each query of their block, the log is bad in the class.

## What is proved, and what is not

Proved: the bound, for every computation with a budget, and the tie, for every run that asks
the two queries. The bound is from `Beep.RoundByRound`, which is a hypothesis. That the word which
the log before the block gives the root is the word of the whole log, or the extraction is unstable,
is `Opening.word_eq_or_unstable` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening.lean`).
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Policy Round RoundByRound bindingSet bindingPoints samplePoints policyHeader Binding)
open Beep.Join (seededClaim encard_bindingSet_le_of_policy?)

/-! ## The state of the binding points -/

/-- **The state that the binding points of a root and a seed are sampled from**: the transcript
of the witness binding after it absorbed the root, the frame, the number of data words and the
seed. -/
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

/-- Sampling points from a transcript asks the queries of their block. -/
theorem queries_samplePoints (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    (samplePoints count t).queries O = blockQueries O t count
  | 0, _ => rfl
  | count + 1, t => by
    have hstep : (samplePoints (count + 1) t).queries O
        = ⟨.transcript, t.sampleQuery 16⟩
          :: (samplePoints count ((t.sample 16).runTables O).2 >>= fun rest =>
            (Pure.pure { rest with
              points := fieldOfBlock (O .transcript (t.sampleQuery 16)) :: rest.points } :
              Blake3Comp Binding)).queries O := rfl
    rw [hstep, queries_bind, queries_samplePoints O count, queries_pure, List.append_nil]
    rfl

/-- The points that are sampled from a transcript are the block of the answers. -/
theorem points_samplePoints (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    ((samplePoints count t).runTables O).points = blockOf O t count
  | 0, _ => rfl
  | count + 1, t => by
    have hstep : (samplePoints (count + 1) t).runTables O
        = (samplePoints count ((t.sample 16).runTables O).2 >>= fun rest =>
            (Pure.pure { rest with
              points := fieldOfBlock (O .transcript (t.sampleQuery 16)) :: rest.points } :
              Blake3Comp Binding)).runTables O := rfl
    rw [hstep, runTables_bind, runTables_pure]
    change _ :: ((samplePoints count _).runTables O).points = _
    rw [points_samplePoints O count]
    rfl

/-! ## The class -/

open Classical in
/-- **Whether two points are in the binding set of the state that they are sampled from**, for
the log before them: the state is that of the binding points of some root, and the points are
in the binding set of the word that the log gives the root. -/
noncomputable def bindingAccept (p : Policy) (read : Reading p) (log : blake3.Log)
    (s : Transcript) (block : List F128) : Bool :=
  decide (∃ root seed, s = bindingState p root seed
    ∧ block ∈ bindingSet p (read.first log root))

open Classical in
/-- Two points are accepted exactly if their state is that of the binding points of a root in
whose binding set they are. -/
theorem bindingAccept_iff (p : Policy) (read : Reading p) (log : blake3.Log) (s : Transcript)
    (block : List F128) :
    bindingAccept p read log s block = true
      ↔ ∃ root seed, s = bindingState p root seed
        ∧ block ∈ bindingSet p (read.first log root) := by
  unfold bindingAccept
  exact decide_eq_true_iff

/-- **The set of a state has at most `Round.setSize` pairs of points**, for a key's policy with
the hypothesis of the opening: the state fixes the root, and the zero evader bounds the binding
set of a word. -/
theorem ncard_bindingAccept_le {key : Key} {p : Policy} (hyp : RoundByRound p)
    (hpolicy : key.policy? = some p) (read : Reading p) (log : blake3.Log) (s : Transcript) :
    {q : Fin 2 → F128 | bindingAccept p read log s (List.ofFn q) = true}.ncard
      ≤ Round.setSize p .binding := by
  by_cases hstate : ∃ root seed, s = bindingState p root seed
  · obtain ⟨root, seed, rfl⟩ := hstate
    obtain ⟨hfinite, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp
      (encard_bindingSet_le_of_policy? hyp hpolicy (read.first log root))
    refine (Set.ncard_le_ncard_of_injOn (fun q : Fin 2 → F128 => List.ofFn q) ?_
      List.ofFn_injective.injOn hfinite).trans hcard
    intro q hq
    obtain ⟨root', seed', hstate, hmem⟩ := (bindingAccept_iff p read log _ _).mp hq
    rwa [← root_eq_of_bindingState hstate] at hmem
  · have hempty : {q : Fin 2 → F128 | bindingAccept p read log s (List.ofFn q) = true} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun q hq => hstate ?_
      obtain ⟨root, seed, hs, -⟩ := (bindingAccept_iff p read log _ _).mp hq
      exact ⟨root, seed, hs⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

/-- **The class of the binding points**: the blocks of two elements, with no proof of work,
that are in the binding set of the state that they are sampled from, for the log before the
block. -/
noncomputable def bindingWay (p : Policy) (read : Reading p) : Way :=
  Way.ofBlockSets (bindingAccept p read) 2 (Round.setSize p .binding)

/-- **The chance of the class of the binding points.** For a key's policy with the hypothesis
of the opening, a computation with `q i` queries to each oracle `i` ends with binding points in
their set with probability at most the number of its queries times the term of the round. -/
theorem bindingWay_le {α : Type} {key : Key} {p : Policy} (hyp : RoundByRound p)
    (hpolicy : key.policy? = some p) (read : Reading p) {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (bindingWay p read).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (bindingWay p read).term.error) :=
  Way.ofBlockSets_le (ncard_bindingAccept_le hyp hpolicy read) hq

/-! ## The tie -/

/-- **Binding points in their set make the log bad.** Suppose that a run against the functions
`O` asks the two queries of the binding points of a claim, and that the points are in the
binding set of the word that `read` gives the claim's root, at the log before each query of
their block. Then the log of the run is bad in the class of the binding points. -/
theorem binding_bad {α : Type} {p : Policy} (read : Reading p) (G : Blake3Comp α)
    (O : blake3.Tables) (claim : PackedClaim)
    (hqueries : ∀ x ∈ (bindingPoints p claim).queries O, x ∈ G.queries O)
    (hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
      InBlock 2 (bindingState p claim.root claim.mixerSeed) entry.1 →
      ((bindingPoints p claim).runTables O).points
        ∈ bindingSet p (read.first before claim.root)) :
    (bindingWay p read).Bad (G.logFrom O []) := by
  have hpoints : ((bindingPoints p claim).runTables O).points
      = blockOf O (bindingState p claim.root claim.mixerSeed) 2 :=
    points_samplePoints O 2 _
  refine blockHit_logFrom (accept := bindingAccept p read) G O
    (valid_bindingState p claim.root claim.mixerSeed)
    (startsBlock_bindingState p claim.root claim.mixerSeed) (by norm_num) (fun x hx => ?_)
    fun after entry before hlog hin => ?_
  · refine hqueries x ?_
    rw [bindingPoints, queries_samplePoints]
    exact hx
  · refine (bindingAccept_iff p read _ _ _).mpr ⟨claim.root, claim.mixerSeed, rfl, ?_⟩
    rw [← hpoints]
    exact hset after entry before hlog hin

end PQZcash.Hinoki.Composition.Opening

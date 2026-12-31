module

public import PQZcash.Hinoki.Common.TraceFrame
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Context

@[expose] public section

/-!
# Order of the handoff in the raw transcript log

A prover can ask a ring-switch query before asking for the BitZ digest in
its header. Read one target per prior query and charge the chance of a
later answer hitting that target, separately from the birthday bound.
-/

namespace PQZcash.Hinoki.Common.Wire

open PQZcash.Hinoki.Composition PQZcash.Hinoki.Composition.BitzTie
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-- Ignore malformed domain prefixes. Including extra targets is safe,
as at most one digest per prior query is selected for the fixed key. -/
def target (r : Relation) : blake3.Query → Option Digest
  | ⟨.transcript, x⟩ =>
    let bytes := x.2.drop (domainInput (label .ringSwitch) []).length
    let xs := (read bytes.length bytes []).1
    (xs[header r - 1]?).bind fun e => digest? e.payload
  | _ => none

theorem target_ring {r : Relation} {layout frame ctx proof tail a d}
    (h : Sized (ring r d (ringHistory r layout frame ctx proof tail))) (ha : Request a) :
    target r ⟨.transcript, raw (input .ringSwitch
      (ring r d (ringHistory r layout frame ctx proof tail)) a)⟩ = some d := by
  have drop (xs : List UInt8) :
      (domainInput (label .ringSwitch) xs).drop (domainInput (label .ringSwitch) []).length = xs := by
    unfold domainInput
    simp only [List.append_nil, List.drop_left]
  simp only [target, raw, input, drop, read_body h ha]
  rw [ring_eq]
  have len : (withoutSeed (bitzHeader r layout frame ctx proof)).length = header r - 1 := by
    simp only [withoutSeed, List.length_append, List.length_take, List.length_drop, length_prefix]
    unfold header
    split <;> decide
  rw [← len, List.getElem?_append_right le_rfl, Nat.sub_self]
  exact digest?_toList _

def EarlyHandoff (r : Relation) (log : blake3.Log) : Prop :=
  ∃ (after before : blake3.Log) (b out : Block), ∃ layout frame ctx proof tail a xs,
    log = after ++ (⟨⟨.transcript, digestInput r layout xs⟩, b⟩ :
      Σ x : blake3.Query, blake3.range x.1) :: before ∧
    let entries := ring r (Transcript.half b) (ringHistory r layout frame ctx proof tail)
    Sized entries ∧ Request a ∧
      ⟨⟨.transcript, raw (input .ringSwitch entries a)⟩, out⟩ ∈ before

theorem EarlyHandoff.guess {r : Relation} {log : blake3.Log} (h : EarlyHandoff r log) :
    HalfGuess (target r) log := by
  obtain ⟨after, before, b, out, layout, frame, ctx, proof, tail, a, xs, eq, he, ha, mem⟩ := h
  refine ⟨after, digestInput r layout xs, b, before, eq, ?_⟩
  exact List.mem_filterMap.mpr ⟨_, mem, target_ring he ha⟩

/-- Total cost of either using the BitZ digest early or reusing one
ring-switch input for two different completed reduction streams. -/
theorem handoff_risk_prob_le (r : Relation) {α : Type} {A : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | EarlyHandoff r y.2 ∨ HandoffFailure y.2} ≤
      (∑ i, q i).choose 2 / 2 ^ 256 + (q .transcript).choose 2 / 2 ^ 256 := by
  have early := halfGuess_prob_le (target r) hq
  have sub : {y : α × blake3.Log | EarlyHandoff r y.2} ⊆ {y | HalfGuess (target r) y.2} :=
    fun _ h => EarlyHandoff.guess h
  exact (MeasureTheory.measure_union_le _ _).trans
    (add_le_add ((MeasureTheory.measure_mono sub).trans early) (handoff_prob_le hq))

end PQZcash.Hinoki.Common.Wire

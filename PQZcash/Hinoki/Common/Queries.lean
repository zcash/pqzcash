module

public import PQZcash.Hinoki.Common.Extraction
public import PQZcash.Hinoki.Soundness.Join.Opening.Queries
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Walk

@[expose] public section

/-!
# Queries in the S1 verification log

The extractor reads only the log and the public proof. Both Merkle checks
and both binding samples occur among the queries of the accepting run.
-/

namespace PQZcash.Hinoki.Common

open CompPoly PQZcash.Fields Beep
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked)
open PQZcash.Hinoki.Composition (Stages)

variable {O : blake3.Tables} {qs : List blake3.Query} {e last : Exchange}

/-- Split off a successful step and retain query containment for both parts. -/
private theorem splitStep {α β : Type} {m : Beep.Step α} {f : α → Beep.Step β} {b : β}
    (h : Step.result (m >>= f) O e = .ok (b, last)) (hq : asked (m >>= f) O e ⊆ qs) :
    ∃ a mid, Step.result m O e = .ok (a, mid) ∧ asked m O e ⊆ qs ∧
      Step.result (f a) O mid = .ok (b, last) ∧ asked (f a) O mid ⊆ qs := by
  obtain ⟨a, mid, hm, hf⟩ := Step.of_result_bind h
  rw [Step.asked_bind, hm] at hq
  exact ⟨a, mid, hm, (List.append_subset.mp hq).1, hf, (List.append_subset.mp hq).2⟩

theorem leaf_queries (O : blake3.Tables) (indices : List ℕ) (rows : List (List F128)) :
    ((indices.zip rows).mapM' leaf).queries O =
      (openedRows indices rows (List.replicate indices.length (Vector.replicate 32 0))).map
        (fun r => ⟨.merkleLeaf, ByteCodec.encodeList r.row⟩) := by
  rw [queries_mapM']
  induction indices generalizing rows with
  | nil => simp [openedRows]
  | cons i indices ih =>
    cases rows with
    | nil => simp [openedRows]
    | cons row rows =>
      rw [List.zip_cons_cons, List.flatMap_cons, ih, List.length_cons, List.replicate_succ,
        openedRows, List.map_cons]
      rfl

theorem hashes_of_first {p : Policy} {sec : Security} {root : Digest} {o : Merkle.Opening}
    (h : (firstQueries p sec root).result O e = .ok (o, last))
    (hq : asked (firstQueries p sec root) O e ⊆ qs) :
    firstHashes O root sec.positions.log2 o ⊆ qs := by
  unfold firstQueries at h hq
  iterate 4 obtain ⟨_, _, -, -, h, hq⟩ := splitStep h hq
  obtain ⟨_, _, hn, leaves, h, hq⟩ := splitStep h hq
  obtain ⟨_, _, _, tree, h, _⟩ := splitStep h hq
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq, nodes_zip] at hn
  rw [Beep.Join.asked_lift, leaf_queries] at leaves
  rw [Beep.Join.asked_lift, ← hn.1] at tree
  rw [← h.1, firstHashes]
  exact List.append_subset.mpr ⟨leaves, tree⟩

theorem hashes_of_exchange {s : Schedule} {claim : RingSwitch.PackedClaim}
    {extended points : List F128} {m : Messages}
    (h : (exchange s claim extended points).result O e = .ok (m, last))
    (hq : asked (exchange s claim extended points) O e ⊆ qs) :
    firstHashes O claim.root s.first.positions.log2 m.folded.opening ⊆ qs ∧
      (m.opening.verify m.folded.root s.second.positions.log2).queries O ⊆ qs := by
  simp only [exchange] at h hq
  iterate 3 obtain ⟨_, _, -, -, h, hq⟩ := splitStep h hq
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rename_i nonzero
  simp only [nonzero] at hq
  iterate 3 obtain ⟨_, _, -, -, h, hq⟩ := splitStep h hq
  obtain ⟨_, _, hfirst, qfirst, h, hq⟩ := splitStep h hq
  iterate 4 obtain ⟨_, _, -, -, h, hq⟩ := splitStep h hq
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rename_i passed
  simp only [passed] at hq
  obtain ⟨_, _, hsecond, qsecond, h, _⟩ := splitStep h hq
  obtain ⟨_, _, _, h⟩ := Step.of_result_bind h
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact ⟨hashes_of_first hfirst qfirst, fun _ hx =>
    qsecond (Beep.Join.mem_asked_queries hsecond hx)⟩

theorem stepped_of_opening {params : Parameters} {out : RingSwitch.Output} {result : Output}
    (h : (opening params out).runTables O = .ok result)
    (hq : (opening params out).queries O ⊆ qs) :
    let s := params.schedule
    (binding s.policy out.packed.root out.packed.mixerSeed).queries O ⊆ qs ∧
      ∃ extended, extend s.policy out.packed = .ok extended ∧
        Composition.Opening.Stepped O qs (exchange s out.packed extended result.binding.points)
          { start out.rest with transcript :=
            (Transcript.new .opening).absorbAll (openingHeader params out) }
          result.messages result.exchange := by
  obtain ⟨extended, he, _, _, _⟩ := of_opening h
  simp only [opening, he, runTables_bind, runTables_pure, queries_bind,
    queries_pure, List.append_nil] at h hq
  obtain ⟨binds, rest⟩ := List.append_subset.mp hq
  rw [← Step.result] at h
  rw [← Step.asked] at rest
  cases hstep : (exchange params.schedule out.packed extended
      ((samplePoints 2 ((Transcript.new .witnessBinding).absorbAll
        (policyHeader params.schedule.policy out.packed))).runTables O).points).result O
        { start out.rest with
          transcript := (Transcript.new .opening).absorbAll (openingHeader params out) } with
  | error err => rw [hstep] at h; cases h
  | ok pair =>
    obtain ⟨m, last⟩ := pair
    rw [hstep] at h
    cases h
    exact ⟨binds, extended, he, hstep, fun _ hx => rest hx⟩

theorem queries_of_opening {params : Parameters} {out : RingSwitch.Output} {result : Output}
    (h : (opening params out).runTables O = .ok result)
    (hq : (opening params out).queries O ⊆ qs) :
    let s := params.schedule
    let m := result.messages
    (binding s.policy out.packed.root out.packed.mixerSeed).queries O ⊆ qs ∧
    firstHashes O out.packed.root s.first.positions.log2 m.folded.opening ⊆ qs ∧
    (m.opening.verify m.folded.root s.second.positions.log2).queries O ⊆ qs := by
  obtain ⟨binds, _, _, step⟩ := stepped_of_opening h hq
  exact ⟨binds, hashes_of_exchange step.result (fun x => step.queries x)⟩

theorem Accepted.queries {key : Key} {inputs : List (List CompElliptic.Fields.Pasta.Fp)}
    {bytes : List UInt8} {params : Parameters} {s : Stages}
    (h : Accepted O key inputs bytes params s) :
    (opening params s.switched).queries O ⊆ (run key inputs bytes).queries O := by
  simp only [run, h.parameters, h.decoded, check, h.takes, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, queries_bind, h.starts, h.reductions.pallas, h.reductions.bits,
    h.reductions.reduction, h.reductions.switched, h.opened, queries_pure, List.append_nil]
  intro x hx
  simp only [List.mem_append]
  exact .inr (.inr (.inr (.inr (.inr hx))))

end PQZcash.Hinoki.Common

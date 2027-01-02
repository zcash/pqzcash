module
public import PQZcash.Hinoki.TraceRefinement.Check.Bundle

/-! # From checker success to refinement

Successful sequential checks give a conjunction of stage results.
A successful decoder also supplies the decoded value to the next check.
These facts let the stage lemmas turn byte comparisons and successful replay
into the specification predicates that make up the release statement.
-/

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal
open Spec

variable {α : Type}
theorem step (x : Verdict) (f : Unit → Verdict) :
    (x >>= f) = .ok () ↔ x = .ok () ∧ f () = .ok () := by
  cases x with
  | error e => simp [Bind.bind, Except.bind]
  | ok a => cases a; simp [Bind.bind, Except.bind]

theorem valueStep (x : Except String α) (f : α → Verdict) :
    (x >>= f) = .ok () ↔ ∃ a, x = .ok a ∧ f a = .ok () := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem same (name : String) (x y : ByteArray) :
    requireEq name x y = .ok () ↔ x = y := by
  unfold requireEq
  split <;> simp_all

theorem compare_iff (k d : KeyImage) : compareKey k d = .ok () ↔ k = d := by
  cases k; cases d
  simp only [compareKey, step, same, KeyImage.mk.injEq]

theorem image_iff (t : KeyTrace) :
    checkImage t = .ok () ↔ DerivesKeyImage t.circuit t.sections t.key := by
  simp only [checkImage, DerivesKeyImage]
  split
  · rename_i bad
    constructor
    · intro h; contradiction
    · intro h; exact False.elim (bad h.1)
  · simp_all [step, same, compare_iff]

theorem dimensions_iff (t : KeyTrace) :
    checkDimensions t = .ok () ↔ Spec.measure t.circuit t.sections t.expansion =
      .ok (expectedDimensions t.circuit) := by
  unfold checkDimensions
  rw [valueStep]
  simp
  constructor
  · rintro ⟨a, ha, h⟩
    split at h
    · subst a; exact ha
    · contradiction
  · intro h
    exact ⟨_, h, by simp; rfl⟩

/-- Identifies key checker success with preprocessing of the supplied artifacts. -/
theorem key_iff (t : KeyTrace) :
    checkKey t = .ok () ↔ Preprocesses t.circuit t.sections t.expansion t.key := by
  simp only [checkKey, Preprocesses, step, image_iff, dimensions_iff]

theorem key_trace_refines (t : KeyTrace) (h : checkKey t = .ok ()) :
    Preprocesses t.circuit t.sections t.expansion t.key := (key_iff t).mp h

theorem witness_iff (t : KeyTrace) (r : Run) :
    checkWitness t r = .ok () ↔ Satisfies t.circuit t.sections t.expansion r.x r.inputs r.grid r.values := by
  simp only [checkWitness, Satisfies, step]
  rw [valueStep]

theorem packing_iff (t : KeyTrace) (r : Run) :
    checkPacking t r = .ok () ↔ Packs t.circuit t.sections r.grid r.tape r.seeds r.reads r.data r.message := by
  simp only [checkPacking, Packs, step, same]
  split <;> simp_all [same, step]

theorem extension_refines (l : Layout) (r : Run) (h : checkExtension l r = .ok ()) :
    Extends l r.weights r.physical := by
  simp only [checkExtension] at h
  split at h
  · contradiction
  · rename_i hsize
    simp only [step, same] at h
    exact ⟨_, Decidable.byContradiction hsize, h⟩

theorem extension_iff (l : Layout) (r : Run) :
    checkExtension l r = .ok () ↔ Extends l r.weights r.physical := by
  refine ⟨extension_refines l r, ?_⟩
  rintro ⟨logical, size, hw, hp⟩
  simp only [checkExtension, hw, ByteArray.extract_append_eq_left size.symm,
    size, ne_eq, not_true_eq_false, ite_false, step, same, hp, and_self]

theorem view_iff (events result : ByteArray) (w : Proof) :
    checkView events result w = .ok () ↔
    ∃ v, Public.normalize events w = .ok v ∧ Public.encode v = some result := by
  unfold checkView
  rw [valueStep]
  apply exists_congr
  intro v
  cases Public.encode v <;> simp [same]

theorem publication_iff (t : KeyTrace) (r : Run) :
    checkPublication t r = .ok () ↔ ∃ w, decodeWire r.wire = .ok w ∧
      r.wire = w.record ∧
      checkWire (profile t.circuit) (layoutFor t.circuit t.sections) t.key r.x r.events w = .ok () ∧
      publish w = r.result ∧ r.status = bytes [1] ∧
      ∃ v, Public.normalize r.events w = .ok v ∧ Public.encode v = some r.result := by
  unfold checkPublication
  rw [valueStep]
  simp only [step, same, view_iff]

theorem projection_iff (t : KeyTrace) (r : Run) :
    checkProjection t r = .ok () ↔ pallasProjection t.sections.fields t.sections.optional t.key.shape r.x r.grid r.values r.data r.events = .ok (r.pallasWeights,r.bridge) := by
  unfold checkProjection
  rw [valueStep]
  simp [step, same, Prod.exists]

theorem assignment_iff (t : KeyTrace) (r : Run) :
    checkAssignment t r = .ok () ↔
      Satisfies t.circuit t.sections t.expansion r.x r.inputs r.grid r.values ∧
      EncodesWitness t.sections t.expansion t.key r.x r.inputs t.program r.advice r.grid r.values := by
  simp only [checkAssignment, step, witness_iff, EncodesWitness]

theorem witness_trace_refines (t : KeyTrace) (r : Run) (h : checkAssignment t r = .ok ()) :
    Satisfies t.circuit t.sections t.expansion r.x r.inputs r.grid r.values ∧
    EncodesWitness t.sections t.expansion t.key r.x r.inputs t.program r.advice r.grid r.values :=
  (assignment_iff t r).mp h

theorem prover_iff (t : KeyTrace) (r : Run) :
    checkProver t r = .ok () ↔
    HonestSuccess t.circuit t.sections t.expansion t.key r.x r.grid r.values r.toEvidence := by
  simp only [checkProver, step, packing_iff, extension_iff, projection_iff, HonestSuccess]

theorem prover_trace_refines (t : KeyTrace) (r : Run) (h : checkProver t r = .ok ()) :
    HonestSuccess t.circuit t.sections t.expansion t.key r.x r.grid r.values r.toEvidence :=
  (prover_iff t r).mp h

/-- Characterizes checker success by the conjunction of the capture predicates. -/
theorem canonical_iff :
    ∀ (t : KeyTrace) (r : Run), checkCapture t r = .ok () ↔
    Preprocesses t.circuit t.sections t.expansion t.key ∧
    checkAssembly t.assembly t.sections.fields t.sections.binary = .ok () ∧
    r.keyDigest = t.key.digest ∧
    Satisfies t.circuit t.sections t.expansion r.x r.inputs r.grid r.values ∧
    EncodesWitness t.sections t.expansion t.key r.x r.inputs t.program r.advice r.grid r.values ∧
    HonestSuccess t.circuit t.sections t.expansion t.key r.x r.grid r.values r.toEvidence ∧
    ∃ w, decodeWire r.wire = .ok w ∧ r.wire = w.record ∧
      checkWire (profile t.circuit) (layoutFor t.circuit t.sections) t.key r.x r.events w = .ok () ∧
      publish w = r.result ∧ r.status = bytes [1] ∧
      ∃ v, Public.normalize r.events w = .ok v ∧ Public.encode v = some r.result := by
  intro t r
  simp only [checkCapture, step, image_iff, dimensions_iff, same, publication_iff,
    checkCompileBoundary, assignment_iff, prover_iff, Preprocesses]
  constructor
  · rintro ⟨hi, hk, hw, hd, hc, ⟨hs, ha⟩, hp⟩
    exact ⟨⟨hi, hd⟩, hc, hk, hs, ha, hp, hw⟩
  · rintro ⟨⟨hi, hd⟩, hc, hk, hs, ha, hp, hw⟩
    exact ⟨hi, hk, hw, hd, hc, ⟨hs, ha⟩, hp⟩

/-- Discharges the release statement from the forward direction of the characterization. -/
theorem bundle_refines :
    ∀ (t : KeyTrace) (r : Run), checkCapture t r = .ok () →
    Preprocesses t.circuit t.sections t.expansion t.key ∧
    checkAssembly t.assembly t.sections.fields t.sections.binary = .ok () ∧
    r.keyDigest = t.key.digest ∧
    Satisfies t.circuit t.sections t.expansion r.x r.inputs r.grid r.values ∧
    EncodesWitness t.sections t.expansion t.key r.x r.inputs t.program r.advice r.grid r.values ∧
    HonestSuccess t.circuit t.sections t.expansion t.key r.x r.grid r.values r.toEvidence ∧
    ∃ w, decodeWire r.wire = .ok w ∧ r.wire = w.record ∧
      checkWire (profile t.circuit) (layoutFor t.circuit t.sections) t.key r.x r.events w = .ok () ∧
      publish w = r.result ∧ r.status = bytes [1] ∧
      ∃ v, Public.normalize r.events w = .ok v ∧ Public.encode v = some r.result := fun t r => (canonical_iff t r).mp

end PQZcash.Hinoki.TraceRefinement.Internal

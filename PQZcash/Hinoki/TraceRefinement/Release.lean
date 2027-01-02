module
public import PQZcash.Hinoki.TraceRefinement.Check.Bundle
import PQZcash.Hinoki.TraceRefinement.Internal.Bundle

/-! # The capture refinement statement

Checker success relates supplied compilation artifacts and recorded prover
data to the Lean specification for the pinned profiles.
-/

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement
open Spec

/-- Decoded successful stock captures. Preprocessing begins at the supplied
compiled sections and expansion. The HAS1 comparison is structural. The program
and selected advice are inputs. The final byte reports a verifier outcome.
Compilation, event fidelity, failure handling and ZK transfer are outside this claim. -/
def CaptureRefinement : Prop :=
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
      ∃ v, Public.normalize r.events w = .ok v ∧ Public.encode v = some r.result

/-- Every decoded capture accepted by the checker satisfies the stated refinement predicates. -/
theorem capture_refines : CaptureRefinement := Internal.bundle_refines

end PQZcash.Hinoki.TraceRefinement

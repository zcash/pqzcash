module
public import PQZcash.Hinoki.Spec.Prover.Public
public import PQZcash.Hinoki.TraceRefinement.Format

/-! # Checking a captured run

The key digest ties the recorded run to a particular compiled relation. Rebuild
that key first, then replay assignment and check the equations on the same grid.
The prover replay uses that grid and the recorded tape to reconstruct the
commitments and opening.

The last comparison ties the transcript to what a verifier actually receives.
Both the wire record and the structured public view must encode the recorded
proof bytes. The verifier outcome itself comes from the recorder.
-/

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement
open Spec

abbrev Verdict := Except String Unit

def requireEq (stage : String) (actual expected : ByteArray) : Verdict :=
  if actual = expected then .ok () else .error <| Id.run do
    for i in [:min actual.size expected.size] do
      if actual[i]! != expected[i]! then return s!"{stage} at byte {i}"
    return s!"{stage} length at byte {min actual.size expected.size}"

def compareKey (k d : KeyImage) : Verdict := do
  requireEq "domain" k.domain d.domain
  requireEq "shape" k.shape d.shape
  requireEq "grid" k.grid d.grid
  requireEq "frame" k.frame d.frame
  requireEq "policy" k.policy d.policy
  requireEq "placement" k.groups d.groups
  requireEq "relation digest" k.relation d.relation
  requireEq "key digest" k.digest d.digest

def checkImage (t : KeyTrace) : Verdict := do
  let p := profile t.circuit
  if ¬Admissible p t.sections then throw "relation header"
  compareKey t.key (derive p t.sections)
  requireEq "Orchard pin" t.key.digest p.pin

def checkDimensions (t : KeyTrace) : Verdict := do
  let d ← measure t.circuit t.sections t.expansion
  if d ≠ expectedDimensions t.circuit then throw s!"relation dimensions {repr d}"

/-- Checks the pinned key image and the dimensions of its supplied expansion. -/
def checkKey (t : KeyTrace) : Verdict := do
  checkImage t
  checkDimensions t

def checkCompileBoundary (t : KeyTrace) : Verdict :=
  checkAssembly t.assembly t.sections.fields t.sections.binary

def checkWitness (t : KeyTrace) (r : Run) : Verdict := do
  let s := t.sections
  let p := profile t.circuit
  checkField s.fields s.optional p.shapeBytes r.x r.grid r.values
  let offset ← expansionOffset t.circuit s t.expansion
  Binary.evaluate p s t.expansion r.grid r.inputs offset

def checkPacking (t : KeyTrace) (r : Run) : Verdict := do
  let p := profile t.circuit
  let l := layoutFor t.circuit t.sections
  requireEq "entropy" r.seeds (seedTape r.tape (redraws r.seeds))
  requireEq "stream reads" r.reads (readCounts p l (redraws r.seeds))
  match dataWords p l r.grid r.tape (redraws r.seeds) with
  | none => throw "unsupported padding or tape"
  | some data =>
    requireEq "packed witness" data r.data
    requireEq "masked words" (masked l r.data r.tape (redraws r.seeds)) r.message

def checkExtension (l : Layout) (r : Run) : Verdict := do
  let logical := r.weights.extract 0 (16*l.active)
  if logical.size ≠ 16*l.active then throw "logical weight count"
  requireEq "weight replay" r.weights (logical ++ logical)
  let v := extended l logical
  requireEq "physical weights" r.physical (v ++ v)

def checkView (events result : ByteArray) (w : Proof) : Verdict := do
  let v ← Public.normalize events w
  match Public.encode v with
  | none => throw "invalid structured proof"
  | some b => requireEq "structured publication" b result

/-- Checks canonical wire framing, transcript replay, public encoding and reported status. -/
def checkPublication (t : KeyTrace) (r : Run) : Verdict := do
  let w ← decodeWire r.wire
  requireEq "wire framing" r.wire w.record
  checkWire (profile t.circuit) (layoutFor t.circuit t.sections) t.key r.x r.events w
  requireEq "published proof" (publish w) r.result
  requireEq "reported verifier status" r.status (bytes [1])
  checkView r.events r.result w

def checkProjection (t : KeyTrace) (r : Run) : Verdict := do
  let projected ← pallasProjection t.sections.fields t.sections.optional t.key.shape r.x r.grid r.values r.data r.events
  requireEq "Pallas projection" projected.1 r.pallasWeights
  requireEq "Pallas affine bridge" projected.2 r.bridge

/-- Checks relation satisfaction and replays the recorded witness assignment. -/
def checkAssignment (t : KeyTrace) (r : Run) : Verdict := do
  checkWitness t r
  checkProgramFromInputs t.sections t.expansion t.key.shape r.x r.inputs t.program r.advice r.grid r.values

/-- Checks honest prover evidence for the recorded assignment and supplied events. -/
def checkProver (t : KeyTrace) (r : Run) : Verdict := do
  checkPacking t r
  checkExtension (layoutFor t.circuit t.sections) r
  checkWork r.events
  checkProjection t r
  checkClaimBatch (profile t.circuit) (layoutFor t.circuit t.sections) t.sections t.expansion r.grid r.data r.pallasWeights r.events r.bridge r.forest r.ringMasks r.ringWeights
  checkBinarySumcheck (profile t.circuit) (layoutFor t.circuit t.sections) t.sections t.expansion r.grid r.data r.events
  checkRingSwitchWeights (layoutFor t.circuit t.sections) r.events r.data r.ringTerminal r.ringWeights
  checkRingSwitch (layoutFor t.circuit t.sections) r.events r.data r.ringTerminal r.ringMasks
  checkCommitments r.events r.message (seedAt r.tape (4+redraws r.seeds))
  checkWeights r.events r.weights r.data
  checkFoldsFromWeights r.events r.message r.physical
  checkSalts r.events (seedAt r.tape (4+redraws r.seeds))

/-- Checks a run against the key named by its recorded digest. -/
def checkCapture (t : KeyTrace) (r : Run) : Verdict := do
  checkImage t
  requireEq "run key" r.keyDigest t.key.digest
  checkPublication t r
  checkDimensions t
  checkCompileBoundary t
  checkAssignment t r
  checkProver t r

end PQZcash.Hinoki.TraceRefinement

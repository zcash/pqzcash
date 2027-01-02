module
public import PQZcash.Hinoki.Spec.Prover.Execution
public import PQZcash.Hinoki.Spec.Prover.BinarySumcheck
public import PQZcash.Hinoki.Spec.Prover.ClaimBatch
public import PQZcash.Hinoki.Spec.Prover.BitZ
public import PQZcash.Hinoki.Spec.Prover.PallasSumcheck
public import PQZcash.Hinoki.Spec.Prover.BeepCommitment
public import PQZcash.Hinoki.Spec.Prover.RingSwitch
public import PQZcash.Hinoki.Spec.Prover.WitnessProgram
public import PQZcash.Hinoki.Spec.Prover.LimbBridge
public import PQZcash.Hinoki.Spec.Prover.OpeningWork
public import PQZcash.Hinoki.Spec.Prover.BeepFolds
public import PQZcash.Hinoki.Spec.Prover.PackedWeights

/-!
# Following a successful Hinoki proof

Start with the grid produced by `EncodesWitness`. The commitment binds a masked
copy of that grid before the challenges arrive. The reductions turn the circuit
equations into a single opening on that same message. Sharing one `Evidence`
record across the checks makes each intermediate result the input to the next
check, even where the checker groups several protocol steps into one pass.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec

/-- Concrete auxiliary values for the success branch. No Rust trace format is needed. -/
structure Evidence where
  pallasWeights : ByteArray
  bridge : ByteArray
  forest : ByteArray
  ringTerminal : ByteArray
  ringMasks : ByteArray
  ringWeights : ByteArray
  tape : ByteArray
  seeds : ByteArray
  reads : ByteArray
  data : ByteArray
  message : ByteArray
  weights : ByteArray
  physical : ByteArray
  events : ByteArray

/-- Assignment starts at selected advice, the supplied slot program and binary input. -/
def EncodesWitness (s : Sections) (e : Expansion) (k : KeyImage)
    (x inputs program advice grid values : ByteArray) : Prop :=
  checkProgramFromInputs s e k.shape x inputs program advice grid values = .ok ()

/-- The concrete success relation for the two stock layouts. The supplied
intermediates are certificates. Every stage uses the same grid, event stream
and commitment. Publication is stated separately so the wire decoder stays
outside this specification. No claim about failed attempts or distributions. -/
def HonestSuccess (c : Circuit) (s : Sections) (e : Expansion) (k : KeyImage)
    (x grid values : ByteArray) (r : Evidence) : Prop :=
  let p := profile c
  let l := layoutFor c s
  Packs c s grid r.tape r.seeds r.reads r.data r.message ∧
  Extends l r.weights r.physical ∧
  checkWork r.events = .ok () ∧
  pallasProjection s.fields s.optional k.shape x grid values r.data r.events =
    .ok (r.pallasWeights,r.bridge) ∧
  checkClaimBatch p l s e grid r.data r.pallasWeights r.events r.bridge r.forest
    r.ringMasks r.ringWeights = .ok () ∧
  checkBinarySumcheck p l s e grid r.data r.events = .ok () ∧
  checkRingSwitchWeights l r.events r.data r.ringTerminal r.ringWeights = .ok () ∧
  checkRingSwitch l r.events r.data r.ringTerminal r.ringMasks = .ok () ∧
  checkCommitments r.events r.message (seedAt r.tape (4+redraws r.seeds)) = .ok () ∧
  checkWeights r.events r.weights r.data = .ok () ∧
  checkFoldsFromWeights r.events r.message r.physical = .ok () ∧
  checkSalts r.events (seedAt r.tape (4+redraws r.seeds)) = .ok ()

end PQZcash.Hinoki.Spec

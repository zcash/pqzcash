module

public import PQZcash.Hinoki.Common.Policy
public import PQZcash.Hinoki.Common.Wire
public import PQZcash.Hinoki.Beep.Opening

@[expose] public section

/-!
# The S1 verifier

The key supplies the compiled circuit and its digest. The first six stages
use the same exchanges as the Halo 2 model with the S1 oracle tables, frame and
proof shape. The seventh stage uses the compact weight description, the shorter
final message and the two different Merkle leaf hashes of zakura-core/common.
-/

namespace PQZcash.Hinoki.Common

open Beep CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

def policyHeader (p : Policy) (claim : RingSwitch.PackedClaim) : List (List UInt8) :=
  [claim.root.toList, (frame p).toList, encodeU64 p.dataWords, claim.mixerSeed.toList]

/-- `PackedWeights::absorb` sends the occupied count and three length-prefixed vectors.
The point and map come from the very same terminal and trace as the dense weights. -/
def descriptor (witnessWords : ℕ) (out : RingSwitch.Output) : List (List UInt8) :=
  let mul := F128.mulFast
  let batch := RingSwitch.BitLinear.new (out.trace.delta.toArray.map fun d => mul d d)
  let coefficients := RingSwitch.packingCoefficients mul (RingSwitch.dualBasis mul) out.terminal batch
  let masks := out.packed.weights.toList.drop witnessWords
  encodeU64 witnessWords :: [out.terminal.point.drop 7, coefficients.toList, masks].flatMap
    (fun xs => encodeU64 xs.length :: xs.map Bitz.fieldBytes)

def openingHeader (params : Parameters) (out : RingSwitch.Output) : List (List UInt8) :=
  let claim := out.packed
  policyHeader params.schedule.policy claim ++ [claim.bindingValues.toList, claim.context.toList]
    ++ descriptor params.witnessWords out ++ [Bitz.fieldBytes claim.target]

/-- The first tree commits directly to a row. The second tree uses the existing
salted opening check. -/
def leaf (row : ℕ × List F128) : Blake3Comp Merkle.Node := do
  let hash ← ask (spec := blake3) .merkleLeaf (ByteCodec.encodeList row.2)
  return ⟨row.1, hash⟩

def firstQueries (p : Policy) (s : Security) (root : Digest) : Beep.Step Merkle.Opening := do
  work p.queryWork
  let indices ← positions s.positions s.queries [] bounds.samples
  let width := 2 ^ p.first.lanesLog
  let rows := cut width s.queries (← fields (s.queries * width))
  let siblings ← hashes (siblingCount s.positions.log2 indices)
  let nodes ← ((indices.zip rows).mapM' leaf : Blake3Comp _)
  let ok ← (Merkle.verify root s.positions.log2 nodes siblings : Blake3Comp Bool)
  if !ok then refuseFor .merkle
  -- Folded uses only the positions and field elements. No salt is read or hashed here.
  return ⟨openedRows indices rows (List.replicate indices.length (Vector.replicate 32 0)), siblings⟩

/-- The final message carries just the occupied words. Restore the rest after
absorption, for both the final equation and the reconstructed lanes. -/
def exchange (s : Schedule) (claim : RingSwitch.PackedClaim)
    (extended binding : List F128) : Beep.Step Messages := do
  let p := s.policy
  let mul := F128.mulFast
  work s.first.batchWork
  let batch ← points (binding.length + 1)
  let first ← folds s.first.foldWork s.first.batchWork
    (foldSamples s.first p.packedLog p.first.lanesLog) true
  if first.any (fun f => f.challenge == 0) then refuseFor .zeroChallenge
  let roots ← hashes 1
  let pins ← points (s.second.bindingSamples p.secondLog)
  let values ← fields pins.length
  let opened ← firstQueries p s.first claim.root
  work s.second.batchWork
  let join ← points (1 + values.length + opened.rows.length)
  let second ← folds s.second.foldWork s.second.batchWork
    (foldSamples s.second p.secondLog p.second.lanesLog) false
  let sent ← fields s.finalWords
  let final := sent ++ List.replicate (2 ^ p.finalLog - s.finalWords) 0
  let folded : Folded :=
    ⟨batch, first, roots.headD (Vector.replicate 32 0), pins, values, opened, join, second, final⟩
  if !folded.opens mul p claim extended binding then refuseFor .equation
  let basis := NovelBasis.new mul p.packedLog
  let point := foldPoint second
  let secondOpening ← queries bounds.samples p.queryWork s.second folded.root point
    (folded.secondClaim mul claim.target claim.bindingValues)
    (fun indices => finalRows mul (Bitz.eqTable mul point).toList
      (indices.map fun i => dot mul final (basis.weights mul p.finalLog (fieldOfNat i))))
  if !(← get).bytes.isEmpty then refuseFor .leftover
  return ⟨folded, secondOpening⟩

/-- The occupied prefix ends in the data. Only copies at data positions
contribute to their home's weight. Unoccupied suffix weights are zero. -/
def extend (p : Policy) (claim : RingSwitch.PackedClaim) : Except Mask.Failure (List F128) :=
  if ¬ Fixed.Fits p ∨ occupied p < p.dataWords ∨ claim.weights.size < p.dataWords ∨
      (claim.weights.extract p.dataWords claim.weights.size).any (· != 0) then .error .refused
  else
    let w := Mask.spreadWeights F128.mulFast (maskLayout p)
      (claim.weights.extract 0 p.dataWords) (Fixed.copies p)
    .ok (w.toList ++ List.replicate (2 ^ p.packedLog - occupied p) 0)

def opening (params : Parameters) (out : RingSwitch.Output) : Blake3Comp (Except Exchange Output) :=
  let p := params.schedule.policy
  let initial := start out.rest
  match extend p out.packed with
  | .error reason =>
    let why : Reason := if reason = .bound then .bound else .mask
    Pure.pure (.error { initial with reason := some why })
  | .ok extended => do
    let binding ← samplePoints 2 ((Transcript.new .witnessBinding).absorbAll (policyHeader p out.packed))
    let step := exchange params.schedule out.packed extended binding.points
    let state := { initial with transcript := (Transcript.new .opening).absorbAll (openingHeader params out) }
    return (← (step.run state).run).map fun (msgs, last) => ⟨binding, msgs, last⟩

inductive Failure
  | key | encoding | instance | work | pallas | bits | reduction | ringSwitch
  | opening (reason : Option Reason) (remaining : ℕ)
  deriving DecidableEq

/-- `verify_inner`, after decoding. Keep the failing stage for differential tests. -/
def check (key : Key) (params : Parameters) (inputs : List (List CompElliptic.Fields.Pasta.Fp))
    (proof : Proof) : Blake3Comp (Except Failure Unit) := do
  if !key.relation.acceptsInstance inputs then return .error .instance
  let some t ← Verifier.start key.header inputs proof | return .error .work
  let .ok pallas ← key.pallasReduction inputs proof t | return .error .pallas
  let .ok bits ← key.bitSumcheck pallas.batch.words proof pallas.transcript | return .error .bits
  let some (.ok reduced) ← key.bitzReduction pallas.claim bits.terminal proof bits.transcript
    | return .error .reduction
  let some (.ok switched) ← key.ringSwitch reduced proof | return .error .ringSwitch
  match ← opening params switched with
  | .ok _ => return .ok ()
  | .error e => return .error (.opening e.reason e.bytes.length)

def run (key : Key) (inputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Except Failure Unit) :=
  match parameters? key with
  | none => Pure.pure (.error .key)
  | some params =>
    match decodeProof? params.shape bytes with
    | none => Pure.pure (.error .encoding)
    | some proof => check key params inputs proof

/-- The concrete verifier, with the bounds on sampling of the Lean model. -/
def verify (key : Key) (inputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8)
    (foldRaise : ℕ := 0) : Bool :=
  (parameters? key).any (·.schedule.permitsRaise foldRaise) &&
    ((run key inputs bytes).runTables (tables key inputs bytes foldRaise).get).isOk

end PQZcash.Hinoki.Common

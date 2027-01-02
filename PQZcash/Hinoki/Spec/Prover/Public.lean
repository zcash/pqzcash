module
public import PQZcash.Hinoki.Spec.Prover.Wire

@[expose] public section

/-!
# From the public prover messages to proof bytes

The public view groups the messages around the two BEEP commitments and keeps the
queried rows with their positions, Merkle siblings and second-tree salts. Transcript
replay supplies the row positions and identifies the lane recoverable from the fold
claim. Encoding uses that lane number to omit one word per final row and appends
the resulting opening to the earlier proof components.
-/

namespace PQZcash.Hinoki.Spec
namespace Public

open TranscriptReplay
abbrev Digest := Vector UInt8 32
abbrev Word := Vector UInt8 16

/-- Three groups of public messages. In this normalization the first group
contains the six wire parts before BEEP. The final group starts with the
derived lane number. That byte is metadata and is never transmitted. -/
structure View where
  first : Digest
  before : List (List UInt8)
  second : Digest
  middle : List (List UInt8)
  plain : List (Nat × List Word)
  siblings : List Digest
  after : List (List UInt8)
  salted : List (Nat × List Word × Digest)
  paths : List Digest

def digest (x : Digest) : ByteArray := ⟨x.toArray⟩
def buf (x : List UInt8) : ByteArray := ⟨x.toArray⟩

/-- Serialize the public view in wire order, omitting the derived lane of each salted row. -/
def encode (v : View) : Option ByteArray := do
  let binding :: nonce :: pallas :: bits :: reduction :: ring :: rest := v.before | none
  let [lane] :: last := v.after | none
  guard (lane < 8)
  let mut opening := buf ring ++ buf rest.flatten ++ digest v.second ++ buf v.middle.flatten
  for (_,row) in v.plain do
    guard (row.length == 16)
    for x in row do opening := opening ++ ⟨x.toArray⟩
  for d in v.siblings do opening := opening ++ digest d
  opening := opening ++ buf last.flatten
  for (_,row,_) in v.salted do
    guard (row.length == 8)
    for (x,i) in row.zipIdx do
      if i != lane.toNat then opening := opening ++ ⟨x.toArray⟩
  for d in v.paths do opening := opening ++ digest d
  for (_,_,salt) in v.salted do opening := opening ++ digest salt
  return publish ⟨digest v.first,buf binding,buf nonce,buf pallas,buf bits,buf reduction,opening⟩

def sized (n : Nat) (b : ByteArray) : Except String (Vector UInt8 n) :=
  if h : b.data.size = n then .ok ⟨b.data,h⟩ else .error s!"public element size {n}"

/-- Split the proof opening against the replayed frames and recover both queried row sets. -/
def normalize (events : ByteArray) (w : Proof) : Except String View := do
  let (frames,wire) ← checkedOpening events
  let (ring,firstPath) ← splitOpeningWire events w.opening frames wire
  let body := fun (f : Frame) => events.extract f.payload f.stop
  let part := fun a b => ((frames.extract a b).filter (·.tag == absorbTag)).toList.map
    fun f => (body f).data.toList
  let row := fun (q : QueryOpening) (i : Nat) =>
    (List.range q.rowWidth).mapM fun j =>
      sized 16 (elementBytes events frames[q.rowsIndex]! fieldBytes (i * q.rowWidth + j))
  let siblings := fun (path : ByteArray) =>
    (List.range (path.size / 32)).mapM fun i => sized 32 (path.extract (32*i) (32*(i+1)))
  let a := wire.firstQuery
  let b := wire.finalQuery
  let plain ← (List.range a.positions.size).mapM fun i => do
    return (a.positions[i]!, ← row a i)
  let salted ← (List.range b.positions.size).mapM fun i => do
    return (b.positions[i]!, ← row b i, ← sized 32 (elementBytes events frames[b.rowsIndex + 2]! 32 i))
  let pre := [w.binding,w.nonce,w.pallas,w.bits,w.reduction,ring].map (·.data.toList)
  return ⟨← sized 32 w.root, pre ++ part 0 wire.rootIndex,
    ← sized 32 (body frames[wire.rootIndex]!), part (wire.rootIndex+1) a.rowsIndex,
    plain, ← siblings firstPath, [wire.omittedLane.toUInt8] :: part a.stop b.rowsIndex,
    salted, ← siblings (body frames[b.rowsIndex+1]!)⟩

end Public
end PQZcash.Hinoki.Spec

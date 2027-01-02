module

public import PQZcash.Hinoki.Spec.Prover.BinarySumcheck
public import PQZcash.Hinoki.Spec.Prover.BeepFolds

/-!
# Step 5. From gate operands to bits and bit equalities

Follow the binary sumcheck challenges to get a weight for each logical wire.
A derived wire stands for an affine expression in earlier wires, so substituting
in reverse order moves its weight back to the inputs. Once the weights reach
physical bit addresses, add the sampled equality weights at both ends of each
binding. This gives the binary claim before multiplication by β.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec

/-- Unscaled binary contribution to the ring-switch batch. The masks start
after the GKR mask prefix. The witness weights are indexed by physical bit. -/
structure BinaryContribution where
  weights : Array Nat
  masks : Array Nat
  target : Nat
  beta : Nat

namespace BinaryProject
open FieldRelation (Read available readN failRead label)
open BlockExpansion (Aligned)
open BinarySumcheck (Step challenge field)

structure Form where
  publicValue : Nat
  coeff : Array Nat
  deriving Inhabited

def expression (n v : Nat) (terms : Array (Nat × Nat) := #[]) : Form := Id.run do
  let mut a := Array.replicate n 0
  for (i,w) in terms do a := a.modify i (· ^^^ w)
  return ⟨v,a⟩

def Form.add (a b : Form) (w : Nat := 1) : Form :=
  ⟨a.publicValue ^^^ BinarySumcheck.product b.publicValue w,
   a.coeff.zipWith (fun x y => x ^^^ BinarySumcheck.product y w) b.coeff⟩

def readMasked (n i : Nat) : Step Form := do
  return expression n (← field 0 16) #[(i,1)]

structure Batch where
  gates : Array Nat
  products : Array Nat
  eta : Nat
  affine : Form

/-- Construct the affine expression for the masked, batched binary claim directly
from the sumcheck wire, using one coordinate per committed circuit pad. -/
def readBatch (ng depth : Nat) : Step Batch := do
  let gates ← challenge (ceilLg ng)
  let t := 1+2*depth
  let n := t+6
  let initial ← readMasked n 0
  let mut claim := initial
  let mut point := #[]
  for j in [:depth] do
    let c ← readMasked n (1+2*j)
    let q ← readMasked n (2+2*j)
    let x := (← challenge 1)[0]!
    point := point.push x
    claim := (c.add claim x).add q (gfMul x (1 ^^^ x))
  let left ← readMasked n t
  let right ← readMasked n (t+1)
  let prod := (expression n (gfMul left.publicValue right.publicValue)
    #[(t,right.publicValue),(t+1,left.publicValue),(t+2,1)]).add claim
  let tau := (← challenge 1)[0]!
  if tau == 0 then throw "zero binary triple sacrifice challenge"
  let d ← field 0 16
  let e ← field 0 16
  let checks := #[prod, expression n d #[(t,1),(t+3,tau)], expression n e #[(t+1,1),(t+4,1)],
    expression n (gfMul d e) #[(t+2,1),(t+5,tau),(t+3,gfMul tau e),(t+4,d)]]
  let eta := (← challenge 1)[0]!
  let scales ← challenge 4
  let mut out := (initial.add left eta).add right (gfMul eta eta)
  for i in [:4] do out := out.add checks[i]! scales[i]!
  return ⟨gates,point,eta,out⟩

structure Weights where
  slots : Array Nat
  derived : Array Nat
  constant : Nat

/-- Add a weighted, serialized affine form. Terms may reference witness bits
and earlier derived bits. Its Boolean constant moves to the public target. -/
def scatter (weights : Weights) (w limit : Nat) (output : Option Nat := none) : Read Weights := do
  let ⟨slots, derived, constant⟩ := weights
  let mut slots := slots
  if let some i := output then slots := slots.modify i (· ^^^ w)
  let mut derived := derived
  let hd ← Binary.varint
  let count := hd/2
  available (5*count)
  let s ← get
  for i in [:count] do
    let off := s.pos+5*i
    let tag := s.bytes[off]!
    let idx := FieldRelation.le s.bytes (off+1) 4
    if tag == 0 && idx < slots.size then slots := slots.modify idx (· ^^^ w)
    else if tag == 1 && idx < limit && idx < derived.size then derived := derived.modify idx (· ^^^ w)
    else failRead s!"invalid affine term {tag}/{idx}"
  set {s with pos := s.pos+5*count}
  return ⟨slots,derived,if hd%2 == 1 then constant ^^^ w else constant⟩

/-- Project each affine gate and its two product factors in interleaved order. -/
def gates (blocks : Array Aligned) (gateEq productEq : Array Nat) (eta nslots nd : Nat) :
    Read Weights := do
  let ng := gateEq.size
  let np := productEq.size
  available (7*ng)
  let mut w : Weights := ⟨Array.replicate nslots 0,Array.replicate nd 0,0⟩
  let mut gate := 0
  let mut prod := 0
  let mut through := 0
  let mult := HonestRows.byteProducts eta
  for b in [:blocks.size] do
    let a := blocks[b]!
    let endGate := (blocks[b+1]?).elim ng (·.gate)
    unless a.gate == gate && a.product == prod && gate ≤ endGate && endGate ≤ ng && a.lane < a.width do
      failRead "invalid binary projection alignment"
    for i in [gate:endGate] do
      let idx := a.gateBase+a.lane+(i-a.gate)*a.width
      let out ← readN 4
      let stop ← Binary.varint
      unless out < nslots && idx < ng && through ≤ stop && stop ≤ nd do failRead "invalid gate projection index"
      through := stop
      let gw := gateEq[idx]!
      w ← scatter w gw stop (some out)
      let tag ← readN 1
      if tag == 1 then
        let j := a.productBase+a.lane+(prod-a.product)*a.width
        if j ≥ np then failRead "binary projection product index"
        let left := HonestRows.product mult productEq[j]!
        let right := BinarySumcheck.product (HonestRows.product mult left) gw
        w ← scatter w left stop
        w ← scatter w right stop
        prod := prod+1
      else if tag != 0 then failRead "invalid gate product tag"
    gate := endGate
  unless gate == ng && prod == np do failRead "binary gate projection is incomplete"
  return w

/-- Substitute derived definitions once in reverse order. Record the offset of
each variable-length encoding on a forward pass. -/
def substitute (w : Weights) : Read Weights := do
  let mut offsets := Array.emptyWithCapacity w.derived.size
  for _ in [:w.derived.size] do
    offsets := offsets.push (← get).pos
    let n := (← Binary.varint)/2
    available (5*n)
    modify fun s => {s with pos := s.pos+5*n}
  let finalPos := (← get).pos
  let mut w := w
  for j in [:offsets.size] do
    let i := offsets.size-j-1
    modify fun s => {s with pos := offsets[i]!}
    let weight := w.derived[i]!
    w ← scatter w weight i
  modify fun s => {s with pos := finalPos}
  return w

structure Binding where
  slot : Nat
  width : Nat
  cell : Option (Nat × Nat)
  value : Nat

/-- Map each logical slot to its packed physical address. Include equality
weights on both sides of each cell binding and on the constant target. -/
def place (addressBlocks seed : ByteArray) (slots : Array Nat) (size : Nat) :
    Read (Array Nat × Nat) := do
  label "separated binary witness v4"
  let arithmetic ← readN 8
  let projection ← readN 8
  let endBit ← readN 8
  let n ← readN 8
  unless n == slots.size && n ≤ endBit && endBit ≤ size do failRead "binary projection slot dimensions"
  let segments ← SeparatedBindings.segments n
  let count := (n+63)/64
  unless addressBlocks.size == count*16 do failRead "binary projection address block size"
  Binary.consume (chunked addressBlocks)
  let base := if n == 0 then arithmetic else FieldRelation.le addressBlocks 12 4
  unless projection ≤ base && base ≤ arithmetic && arithmetic ≤ endBit do failRead "binary projection regions"
  let mut words := base
  let mut binary := arithmetic
  let mut packed := Array.emptyWithCapacity n
  for b in [:count] do
    let mask := FieldRelation.le addressBlocks (16*b) 8
    let len := min 64 (n-64*b)
    unless mask >>> len == 0 && binary == FieldRelation.le addressBlocks (16*b+8) 4 &&
        words == FieldRelation.le addressBlocks (16*b+12) 4 do failRead "invalid binary address block"
    for j in [:len] do
      if mask.testBit j then
        if words ≥ arithmetic then failRead "word-address region overrun"
        packed := packed.push words
        words := words+1
      else
        if binary ≥ endBit then failRead "binary-address region overrun"
        packed := packed.push binary
        binary := binary+1
  unless binary == endBit do failRead "incomplete binary-address region"
  let mut logical := packed
  if !segments.isEmpty then
    logical := Array.emptyWithCapacity n
    for seg in segments do
      for i in [:seg.stop-seg.start] do
        let j := seg.first+i*seg.stride
        if packed[j]! == size then failRead "aliased physical binary address"
        logical := logical.push packed[j]!
        packed := packed.set! j size
  let mut weights := Array.replicate size 0
  for i in [:n] do weights := weights.set! logical[i]! slots[i]!
  let k ← readN 8
  available (33*k)
  let mut bindings : Array Binding := #[]
  let mut len := 0
  for _ in [:k] do
    let slot ← readN 8
    let width ← readN 8
    unless 0 < width && width ≤ 255 && slot+width ≤ n do failRead "binary binding width or offset"
    let tag ← readN 1
    if tag == 0 then
      let bit ← readN 8
      let cell ← readN 8
      unless cell ≤ width && (cell == 0 || (projection ≤ bit && bit+cell ≤ base)) do
        failRead "binary cell binding region"
      bindings := bindings.push ⟨slot,width,some (bit,cell),0⟩
    else if tag == 1 then bindings := bindings.push ⟨slot,width,none,← FieldRelation.field⟩
    else failRead "binary binding source tag"
    len := len+width
  let stream := Blake2s.xof seed "Hinoki/S1/binary-weights".toUTF8 (16*len)
  let mut index := 0
  let mut constant := 0
  for b in bindings do
    for j in [:b.width] do
      let v := word128 stream index
      weights := weights.modify logical[b.slot+j]! (· ^^^ v)
      match b.cell with
      | some (bit,width) => if j < width then weights := weights.modify (bit+j) (· ^^^ v)
      | none => if b.value.testBit j then constant := constant ^^^ v
      index := index+1
  return (weights,constant)

end BinaryProject

/-- Reconstruct the unscaled binary opening from the encoded circuit and the
transcript. Its public target must match the binary target absorbed immediately
before the arithmetic/binary batch challenge. -/
def binaryProjection (p : Profile) (l : Layout) (s : Sections) (e : Expansion)
    (events : ByteArray) : Except String BinaryContribution := do
  let (start,active,_) ← TranscriptReplay.readBinding events
  let mid := start+(events.size-start)/2
  unless active == l.active && events.extract start mid == events.extract mid events.size do
    throw "binary projection transcript copies differ"
  let fs ← TranscriptReplay.readFrames events start mid
  let tag := fun (f : TranscriptReplay.Frame) (t : UInt8) (label : String) =>
    f.tag == t && events.extract f.payload f.stop == label.toUTF8
  let root := fs.findIdx (tag · 2 "Halo2 BitZ ring switch v2")
  let first := fs.findIdx (tag · 0 "masked binary gate sumcheck v1")
  let stop := fs.findIdx (tag · 0 "Halo2 BitZ binary cell bindings v1")
  unless root < first && first < stop && stop+4 < fs.size do throw "missing binary projection interval"
  let initial ← TranscriptReplay.startDomain events fs[root]! "Halo2 BitZ ring switch v2"
  let _ ← TranscriptReplay.replay events initial (fs.extract (root+1) (stop+5))
  let seed := fs[stop+1]!
  let arithmetic := fs[stop+2]!
  let announced := fs[stop+3]!
  let beta := fs[stop+4]!
  unless seed.tag == 1 && seed.size == 32 && arithmetic.tag == 0 && arithmetic.size == 16 &&
      announced.tag == 0 && announced.size == 16 && beta.tag == 1 && beta.size == 16 do
    throw "invalid binary projection batch boundary"
  unless e.counts.size == 48 && readLE e.counts 40 8 == 0 do throw "unsupported binary projection counts"
  let n := readLE e.counts 0 8
  let nd := readLE e.counts 16 8
  let ng := readLE e.counts 24 8
  let np := readLE e.counts 32 8
  unless ng > 0 && np > 0 && np ≤ ng && 7*ng ≤ e.gates.size && nd ≤ e.derived.size &&
      n ≤ 2^l.logBits && ceilLg np == p.productLog do throw "invalid binary projection arity"
  let batch ← match BinaryProject.readBatch ng p.productLog ⟨events,fs,first+1⟩ with
    | .ok b state =>
      unless state.pos == stop do throw "trailing binary projection frames"
      pure b
    | .error msg _ => throw msg
  let blocks ← BinarySumcheck.alignment s.binary
  let w ← FieldRelation.exact "binary projection gates" e.gates (BinaryProject.gates blocks
    (BinarySumcheck.equality batch.gates ng) (BinarySumcheck.equality batch.products np) batch.eta n nd)
  let w ← FieldRelation.exact "binary projection definitions" e.derived (BinaryProject.substitute w)
  let (dense,constant) ← FieldRelation.exact "binary projection placement" s.placement
    (BinaryProject.place e.addresses (events.extract seed.payload seed.stop) w.slots (2^l.logBits))
  let target := batch.affine.publicValue ^^^ constant ^^^ w.constant
  unless target == readLE events announced.payload 16 do throw "derived binary projection target mismatch"
  return ⟨dense,batch.affine.coeff,target,readLE events beta.payload 16⟩

end PQZcash.Hinoki.Spec

module

public import PQZcash.Hinoki.Spec.Keygen.Preprocess
public import PQZcash.Hinoki.Spec.Keygen.PallasRelation

@[expose] public section

/-!
# Expanding repeated binary blocks

JS2 stores a reusable shape for repeated blocks. A placement supplies the indices
that turn local instructions into affine forms and gates on logical wires. Checking
the resulting records byte for byte lets the evaluator use the supplied expansion.
-/

namespace PQZcash.Hinoki.Spec

namespace BlockExpansion

open FieldRelation (Read failRead available readN label)

/-- Canonical unsigned LEB128, as used for both local counts and placed indices. -/
def number : Read Nat := do
  let mut value := 0
  for i in [:10] do
    let b ← readN 1
    let group := b % 128
    if i == 9 && b > 1 then failRead "block number exceeds u64"
    if i != 0 && b == 0 then failRead "noncanonical block number"
    value := value + (group <<< (7*i))
    if b < 128 then return value
  failRead "unterminated block number"

structure Shape where
  slots : Nat
  definitions : Nat
  imports : Nat
  width : Nat
  code : ByteArray

def readShapes (raw : ByteArray) (count : Nat) : Except String (Array Shape) :=
  FieldRelation.exact "block shapes" raw do
    available (5 * count)
    let mut shapes := #[]
    for i in [:count] do
      let slots ← number
      let defs ← number
      let imports ← number
      let w ← number
      let n ← number
      unless w == 2 || w == 4 do failRead s!"invalid step width in shape {i}"
      available (n*w)
      let s ← get
      shapes := shapes.push ⟨slots, defs, imports, w, s.bytes.extract s.pos (s.pos+n*w)⟩
      set {s with pos := s.pos+n*w}
    return shapes

/-- The gate and product indices of a block and their destinations in the interleaved tables. -/
structure Aligned where
  gate : Nat
  product : Nat
  gateBase : Nat
  productBase : Nat
  width : Nat
  lane : Nat
  deriving Inhabited

structure Placed where
  shapeId : Nat
  slot : Nat
  definition : Nat
  imports : Array Nat

structure Position where
  derivedByte : Nat := 0
  gateByte : Nat := 0
  slots : Nat := 0
  defs : Nat := 0
  gates : Nat := 0
  products : Nat := 0
  deriving Inhabited

@[inline] def shortLE (b : @& ByteArray) (p w : Nat) : Nat :=
  let low := b[p]!.toNat + (b[p+1]!.toNat <<< 8)
  if w == 2 then low else low + (b[p+2]!.toNat <<< 16) + (b[p+3]!.toNat <<< 24)

@[inline] def expectByte (b : @& ByteArray) (p x : Nat) : Except String Nat := do
  if h : p < b.size then
    if b[p].toNat == x then return p+1
  throw s!"expanded byte {p}: expected byte {x}"

def expectNumber (b : @& ByteArray) (p x : Nat) : Except String Nat := do
  let mut n := x
  let mut p := p
  for _ in [:10] do
    if n < 128 then return ← expectByte b p n
    p ← expectByte b p (128 + n % 128)
    n := n / 128
  throw "expanded number exceeds u64"

/-- Verify all bytes of one local affine form directly in its expanded record.
Zero in the first register contributes the constant. Wire tags select witness
or derived indices, and imported registers retain their earlier global index. -/
def form (s : Shape) (b : Placed) (src len : Nat) (out : @& ByteArray) (atByte : Nat) :
    Except String Nat := do
  unless src + len * s.width ≤ s.code.size do throw s!"shape byte {src}: truncated form"
  let one := len > 0 && shortLE s.code src s.width == 0
  let skip := one.toNat
  let mut p ← expectNumber out atByte (2*(len-skip)+skip)
  unless p + 5*(len-skip) ≤ out.size do throw s!"expanded form truncated at byte {p}"
  for i in [skip:len] do
    let reg := shortLE s.code (src + i*s.width) s.width
    if reg == 0 || reg > s.slots + s.definitions + s.imports then
      throw s!"invalid local register {reg} at shape byte {src+i*s.width}"
    let wire := if reg ≤ s.slots then 2*(b.slot+reg-1)
      else if reg ≤ s.slots + s.definitions then 2*(b.definition+reg-1-s.slots)+1
      else b.imports[reg-1-s.slots-s.definitions]!
    unless out[p]!.toNat == wire % 2 && shortLE out (p+1) 4 == wire / 2 do
      throw s!"expanded wire mismatch at byte {p}"
    p := p + 5
  return p

/-- Decode the shape instructions in evaluation order. Derived records have
one affine form, and a gate additionally has an output, a derived frontier and
zero or two product factors. This path supports the no-temporary profile. -/
def expand (s : Shape) (b : Placed) (pos : Position) (derived gates : @& ByteArray) :
    Except String Position := do
  let mut atCode := 0
  let mut through := b.definition
  let mut defsAt := pos.derivedByte
  let mut gateAt := pos.gateByte
  let mut ng := pos.gates
  let mut np := pos.products
  for _ in [:s.code.size/s.width] do
    if atCode == s.code.size then break
    let head := shortLE s.code atCode s.width
    let n := head / 4
    atCode := atCode + s.width
    if head.testBit 1 then
      if head.testBit 0 then throw s!"temporary product at shape byte {atCode-s.width}"
      defsAt ← form s b atCode n derived defsAt
      through := through+1
    else
      unless atCode+s.width ≤ s.code.size do throw "truncated gate register"
      let reg := shortLE s.code atCode s.width
      unless 0 < reg && reg ≤ s.slots do throw s!"invalid gate output register {reg}"
      unless gateAt+4 ≤ gates.size && shortLE gates gateAt 4 == b.slot+reg-1 do
        throw s!"expanded gate output mismatch at byte {gateAt}"
      gateAt ← expectNumber gates (gateAt+4) through
      atCode := atCode+s.width
      gateAt ← form s b atCode n gates gateAt
      gateAt ← expectByte gates gateAt (head%2)
      ng := ng+1
    atCode := atCode + n*s.width
    if head.testBit 0 then
      for _ in [:2] do
        unless atCode+s.width ≤ s.code.size do throw "truncated product factor"
        let len := shortLE s.code atCode s.width
        atCode := atCode+s.width
        gateAt ← form s b atCode len gates gateAt
        atCode := atCode+len*s.width
      np := np+1
  unless atCode == s.code.size && through == b.definition+s.definitions do
    throw "shape code or derived count mismatch"
  return ⟨defsAt, gateAt, b.slot+s.slots, through, ng, np⟩

structure Lane where
  a : Aligned
  shape : Nat
  gates : Nat
  products : Nat
  deriving Inhabited

/-- Wide groups are placed in descending width then first-block order, followed by
single blocks in source order. Each group interleaves identical shapes lane by lane. -/
def checkAlignment (lanes : Array Lane) : Except String Unit := do
  let mut g := 0
  let mut p := 0
  let mut seen := 0
  for width in #[64, 32, 16, 8, 1] do
    for b in lanes do
      if b.a.width == width && b.a.lane == 0 then
        unless b.a.gateBase == g && b.a.productBase == p do throw "noncontiguous aligned group"
        if width > 1 then
          if b.gates < 64 || b.products < 64 then throw "undersized aligned group"
          let mut nextLane := 0
          for other in lanes do
            if other.a.width == width && other.a.gateBase == g && other.a.productBase == p then
              unless other.a.lane == nextLane && other.shape == b.shape do
                throw "inconsistent aligned block shape or lane order"
              nextLane := nextLane+1
          unless nextLane == width do throw "incomplete aligned group"
        seen := seen+width
        g := g+width*b.gates
        p := p+width*b.products
  unless seen == lanes.size do throw "unplaced aligned block"

def check (shapes derived gates : ByteArray) : Read Nat := do
  label "hinoki-interleaved-projections-v1"
  let nb ← readN 8
  available (48*nb)
  let mut aligned : Array Aligned := #[]
  for _ in [:nb] do
    aligned := aligned.push ⟨← readN 8, ← readN 8, ← readN 8, ← readN 8, ← readN 8, ← readN 8⟩
  label "hinoki-block-shapes-v1"
  let distinct ← readN 8
  let shapeCommit := chunked shapes
  available shapeCommit.size
  let c ← get
  unless c.bytes.extract c.pos (c.pos+shapeCommit.size) == shapeCommit do
    failRead "shape bytes differ from committed chunks"
  set {c with pos := c.pos + shapeCommit.size}
  let ss ← match readShapes shapes distinct with
    | .ok v => pure v
    | .error msg => throw msg
  unless (← readN 8) == nb do failRead "alignment count differs from placed block count"
  let mut pos : Position := {}
  let mut lanes := #[]
  for i in [:nb] do
    let shapeId ← number
    let some shape := ss[shapeId]? | failRead s!"unknown shape {shapeId} in block {i}"
    let slot ← number
    let definition ← number
    let gate ← number
    let product ← number
    let hidden ← number
    let imports ← number
    let a := aligned[i]!
    unless slot == pos.slots && definition == pos.defs && gate == pos.gates && product == pos.products &&
        hidden == 0 && imports == shape.imports && a.gate == gate && a.product == product do
      failRead s!"invalid placement in block {i}"
    available (imports*5)
    let mut registers := #[]
    for _ in [:imports] do
      let tag ← readN 1
      let idx ← readN 4
      unless (tag == 0 && idx < slot) || (tag == 1 && idx < definition) do
        failRead s!"invalid wire import in block {i}"
      registers := registers.push (2*idx+tag)
    pos ← match expand shape ⟨shapeId, slot, definition, registers⟩ pos derived gates with
      | .ok result => pure result
      | .error msg => failRead s!"block {i}: {msg}"
    lanes := lanes.push ⟨a, shapeId, pos.gates-gate, pos.products-product⟩
  match checkAlignment lanes with
    | .ok () => pure ()
    | .error msg => failRead msg
  unless pos.gateByte == gates.size && pos.derivedByte == derived.size do
    failRead "trailing expanded gates or derived definitions"
  let cursor ← get
  label "bitz-binary-circuit-v8"
  -- The caller reads the count and the rest of the binary program from this label.
  return cursor.pos

end BlockExpansion

/-- Check the JS2 repeated block encoding and return the byte offset of the
following binary-circuit v8 header. Every byte of the expanded gate and derived
wire streams must agree with the placement of an authenticated local shape. -/
def checkBlocks (binary shapes derived gates : ByteArray) : Except String Nat :=
  match BlockExpansion.check shapes derived gates ⟨binary, 0, "binary block prefix"⟩ with
  | .ok offset _ => .ok offset
  | .error msg _ => .error msg

end PQZcash.Hinoki.Spec

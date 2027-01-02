module
public import PQZcash.Hinoki.Spec.Keygen.BinaryRelation

/-!
# From circuit inputs to the witness grid

The supplied program tells the prover how to fill the slots. First evaluate the
binary instructions and place their bits. Then use the selected advice, public
instance and earlier slots to compute the field values. A slot can share a word
with its neighbours, so each write preserves the bits outside its range.
`Satisfies` separately checks the equations on the resulting grid.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec
namespace Program
open FieldRelation

/-- Each entry is either a constant bit (0 or 1) or a logical slot and an
inversion bit (2 + 2*slot + inverted). -/
structure Addition where
  before : Nat
  output : Nat
  width : Nat
  carry : Nat
  inputs : Array Nat
  deriving Inhabited

def readAdds (ng n : Nat) : Read (Array Addition) := do
  let mut adds := #[]
  let mut last := 0
  let len := (← get).bytes.size
  for _ in [:len/40+1] do
    if (← get).pos == len then break
    let width ← readN 8
    let out ← readN 8
    let carry ← readN 8
    let before ← readN 8
    let count ← readN 8
    unless (width == 32 || width == 64) && count > 0 && count%width == 0 &&
        out+width+carry ≤ n && last ≤ before && before ≤ ng do failRead "invalid scheduled addition"
    available count
    let mut args := #[]
    for _ in [:count] do
      let bit ← readN 1
      if bit < 2 then args := args.push bit
      else
        let slot ← readN 4
        unless bit < 4 && slot < n do failRead "word addition input"
        args := args.push (bit+2*slot)
    adds := adds.push ⟨before,out,width,carry,args⟩
    last := before
  return adds

def runAdd (a : Addition) (bits : ByteArray) : ByteArray := Id.run do
  let mut sum := 0
  for j in [:a.inputs.size] do
    let arg := a.inputs[j]!
    let bit := arg%2 ^^^ (if arg < 2 then 0 else bits[arg/2-1]!.toNat)
    sum := sum+(bit <<< (j%a.width))
  let mut bits := bits
  for j in [:a.width+a.carry] do bits := bits.set! (a.output+j) ((sum >>> j) % 2).toUInt8
  return bits

/-- The ordinary gate schedule starts with only the explicit binary inputs,
applies additions before their designated gates, and materializes derived
forms up to each gate's frontier. Both stock circuits have no temporaries. -/
def generate (e : Expansion) (inputs : ByteArray) : Read ByteArray := do
  unless e.counts.size == 48 && FieldRelation.le e.counts 40 8 == 0 do failRead "unsupported binary counts"
  let n := FieldRelation.le e.counts 0 8
  let nd := FieldRelation.le e.counts 16 8
  let ng := FieldRelation.le e.counts 24 8
  let np := FieldRelation.le e.counts 32 8
  unless inputs.size == FieldRelation.le e.counts 8 8 && e.slots.size == 4*inputs.size &&
      nd ≤ e.derived.size && n ≤ (e.addresses.size/16)*64 do failRead "binary synthesis dimensions"
  available (7*ng)
  let mut bits := ByteArray.mk (Array.replicate n 0)
  for i in [:inputs.size] do
    let slot := FieldRelation.le e.slots (4*i) 4
    unless slot < n && inputs[i]! ≤ 1 do failRead s!"binary input {i}"
    bits := bits.set! slot inputs[i]!
  let adds ← match exact "word addition schedule" e.additions (readAdds ng n) with
    | .ok a => pure a
    | .error msg => throw msg
  let mut next := 0
  let mut d : Cursor := ⟨e.derived,0,"binary synthesis definitions"⟩
  let mut aux := ByteArray.emptyWithCapacity nd
  let mut products := 0
  for i in [:ng+1] do
    if next < adds.size && adds[next]!.before == i then
      for _ in [next:adds.size] do
        if adds[next]!.before != i then break
        bits := runAdd adds[next]! bits
        next := next+1
    if i == ng then break
    let out ← readN 4
    let stop ← Binary.varint
    unless out < n && aux.size ≤ stop && stop ≤ nd do failRead s!"binary synthesis gate {i}"
    for _ in [aux.size:stop] do
      match Binary.form bits aux aux.size d with
      | .error msg _ => throw msg
      | .ok v pos =>
        aux := aux.push v
        d := pos
    let mut value ← Binary.form bits aux stop
    match ← readN 1 with
    | 0 => pure ()
    | 1 =>
      let a ← Binary.form bits aux stop
      let b ← Binary.form bits aux stop
      value := value ^^^ (a &&& b)
      products := products+1
    | _ => failRead s!"binary synthesis gate {i} product tag"
    bits := bits.set! out value
  unless next == adds.size && products == np && d.pos == e.derived.size && aux.size == nd do
    failRead "binary synthesis schedule incomplete"
  return bits

/-- Authenticate binary placement and check its bindings on the captured grid.
Place the independently computed binary bits into an empty physical witness. -/
def initialGrid (s : Sections) (e : Expansion) (inputs grid : ByteArray) : Except String ByteArray := do
  let bits ← exact "binary witness gates" e.gates (generate e inputs)
  let claimed ← binaryGrid s.placement e.addresses grid
  unless bits == claimed do throw "evaluated binary inputs produce a different logical witness"
  let plan : Read (Nat × Nat × Array SeparatedBindings.Segment) := do
    label "separated binary witness v4"
    let arithmetic ← readN 8
    let _ ← readN 8
    let endBit ← readN 8
    let n ← readN 8
    return (arithmetic,endBit,← SeparatedBindings.segments n)
  let (arithmetic,endBit,segs) ← match plan ⟨s.placement,0,"binary placement"⟩ with
    | .ok v _ => pure v
    | .error msg _ => throw msg
  let mut ordered := bits
  if !segs.isEmpty then
    ordered := ByteArray.mk (Array.replicate bits.size 0)
    for seg in segs do
      for i in [:seg.stop-seg.start] do
        ordered := ordered.set! (seg.first+i*seg.stride) bits[seg.start+i]!
  let mut out := ByteArray.mk (Array.replicate ((endBit+63)/64*8) 0)
  for b in [:(bits.size+63)/64] do
    let mask := FieldRelation.le e.addresses (16*b) 8
    let mut bin := FieldRelation.le e.addresses (16*b+8) 4
    let mut word := FieldRelation.le e.addresses (16*b+12) 4
    for j in [:min 64 (bits.size-64*b)] do
      let takeWord := mask.testBit j
      let atBit := if takeWord then word else bin
      if ordered[64*b+j]! != 0 then
        out := out.set! (atBit/8) (out[atBit/8]! ||| (1 <<< (atBit%8).toUInt8))
      if takeWord then word := word+1 else bin := bin+1
    unless word ≤ arithmetic && bin ≤ endBit do throw "binary placement region overflow"
  return out

structure Tables where
  rows : Nat
  advice : Nat
  slots : Array Nat
  ranges : Array (Nat × Nat)
  coeff : Array Nat
  offsets : Array Nat
  products : Array (Nat × Nat)

def tables (grid values : ByteArray) : Read Tables := do
  let bits ← readN 8
  let rows ← readN 8
  let cells ← readN 8
  let n ← readN 8
  let m ← readN 8
  let np ← readN 8
  let pub ← readN 8
  let _ ← readN 8
  label "Pallas relation in short numbers v1"
  unless rows > 0 && cells%rows == 0 do failRead "invalid field witness geometry"
  let rangeStart ← get
  let slots ← readSlots n bits grid values
  let ranges := (Array.range n).map fun i =>
    (FieldRelation.le rangeStart.bytes (rangeStart.pos+8*i) 4,
     FieldRelation.le rangeStart.bytes (rangeStart.pos+8*i+4) 4)
  label "Pallas coefficients by index v1"
  let nc ← readN 8
  available (32*nc)
  let mut coeff := #[]
  for _ in [:nc] do coeff := coeff.push (← field)
  let mut offsets := #[]
  available (8*m)
  for _ in [:m] do
    offsets := offsets.push (← get).pos
    let _ ← readN 4
    let size := 8*(← readN 4)
    available size
    modify fun s => {s with pos := s.pos + size}
  let _ ← takeLabel "factored Pallas gates v1"
  let mut products := #[]
  available (12*np)
  for _ in [:np] do
    let eq ← readN 4
    let atProduct := (← get).pos
    let degree ← readN 4
    available (4*degree+4)
    for _ in [:degree] do
      let n := 8*(← readN 4)
      available n
      modify fun s => {s with pos := s.pos+n}
    let _ ← checked coeff (← readN 4) "product coefficient"
    products := products.push (eq,atProduct)
  available (12*pub)
  modify fun s => {s with pos := s.pos + 12*pub}
  return ⟨rows,cells,slots,ranges,coeff,offsets,products⟩

def solve (t : Tables) (produced : Array Nat) (slot : Nat) : Read Nat := do
  let mut x ← checked t.coeff (← readN 4) "constant"
  let n ← readN 4
  available (8*n)
  for _ in [:n] do
    let i ← readN 4
    let a ← checked t.coeff (← readN 4) "coefficient"
    if i != slot then
      if i > slot then failRead s!"future operand {i}"
      x := x + a*(← checked produced i "operand")
  return x%modulus

def selectRow (t : Tables) (produced : Array Nat) (slot : Nat) : Read (Nat × Nat) := do
  let n ← readN 8
  available n
  let mut xs := #[]
  for _ in [:n] do
    let k ← readN 1
    if k == 0 then xs := xs.push (← field)
    else
      let i ← readN 4
      unless k == 1 && i < slot do failRead "selector operand"
      xs := xs.push (← checked produced i "selector operand")
  let m ← readN 8
  available (m*(32*n+4))
  let mut found := false
  let mut chosen := slot
  for j in [:m] do
    let mut hit := !found
    for x in xs do
      let y ← field
      hit := hit && x == y
    let v ← readN 4
    unless v == slot+j && (← checked t.slots v "selector") == (if hit then 1 else 0) do
      failRead s!"selector {j} at slot {slot}"
    if hit then chosen := v
    found := found || hit
  unless found do failRead "no matching row"
  return (m,chosen)

def readRange (packed : @& ByteArray) (bit width : Nat) : Nat :=
  ((FieldRelation.le packed (bit/8) ((bit%8+width+7)/8) >>> (bit%8)) % (2^width)) % modulus

/-- Write the canonical little-endian representative, preserving adjacent slots
that share either end byte. Every destination was bounded by readSlots. -/
def writeRange (packed : ByteArray) (bit width value : Nat) : Read ByteArray := do
  if value ≥ 2^width then failRead "field witness exceeds its packed width"
  let mut packed := packed
  let shifted := value <<< (bit%8)
  for j in [bit/8:(bit+width+7)/8] do
    let lo := min 8 (bit-8*j)
    let hi := min 8 (bit+width-8*j)
    let mask := (2^hi-2^lo).toUInt8
    let byte := (shifted >>> (8*(j-bit/8))).toUInt8
    packed := packed.set! j ((packed[j]! &&& (~~~mask)) ||| (byte &&& mask))
  return packed

/-- AdviceSelection::rank determines the position of each distinct selected
cell. Scan the opcodes once before execution to construct that lookup. -/
def adviceCells (limit : Nat) : Read (Array Nat) := do
  let mut cells := #[]
  let endPos := (← get).bytes.size
  for _ in [:endPos] do
    if (← get).pos == endPos then break
    match ← readN 1 with
    | 0 =>
      let cell ← readN 4
      if cell < limit then cells := cells.push cell
    | 1 =>
      let _ ← readN 4
      let n := 4*(← readN 8)
      available n
      modify fun s => {s with pos := s.pos+n}
    | 2 =>
      let _ ← readN 8
      pure ()
    | 3 => pure ()
    | 4 =>
      let n ← readN 8
      available n
      for _ in [:n] do
        match ← readN 1 with
        | 0 => let _ ← field
               pure ()
        | 1 => let _ ← readN 4
               pure ()
        | _ => failRead "invalid selector input"
      let size := (← readN 8)*(32*n+4)
      available size
      modify fun s => {s with pos := s.pos+size}
    | t => failRead s!"unknown witness opcode {t}"
  return cells.qsort (· < ·)

def adviceMap (cells : Array Nat) (advice : ByteArray) : Except String (Std.HashMap Nat Nat) := do
  let mut values : Std.HashMap Nat Nat := {}
  let mut pos := 0
  for cell in cells do
    if !values.contains cell then
      if pos+32 > advice.size then throw s!"missing selected advice cell {cell}"
      let v := FieldRelation.le advice pos 32
      if v ≥ modulus then throw s!"noncanonical selected advice cell {cell}"
      values := values.insert cell v
      pos := pos+32
  unless pos == advice.size do throw "unused selected advice"
  return values

def productValue (coeff produced : Array Nat) : Read Nat := do
  let degree ← readN 4
  available (4*degree+4)
  let mut v := 1
  for _ in [:degree] do v := v*(← linear coeff produced)%modulus
  return v*(← checked coeff (← readN 4) "product coefficient")%modulus

/-- Run the field instructions in dependency order, tracking slot values and packed bits together. -/
def execute (fields initial : ByteArray) (advice : Std.HashMap Nat Nat)
    (t : Tables) (cols : Array (Array Nat)) : Read ByteArray := do
  let mut packed := initial
  let mut produced := Array.emptyWithCapacity t.slots.size
  for _ in [:t.slots.size] do
    let slot := produced.size
    if slot == t.slots.size then break
    let expected := t.slots[slot]!
    let (bit,width) := t.ranges[slot]!
    let tag ← readN 1
    let mut val := 0
    match tag with
    | 0 =>
      let cell ← readN 4
      if cell < t.advice then
        let some v := advice[cell]? | failRead s!"unselected advice cell {cell}"
        val := v
      else
        let i := cell-t.advice
        unless i/t.rows < cols.size do failRead s!"instance address at slot {slot}"
        val := cols[i/t.rows]!.getD (i%t.rows) 0
    | 1 =>
      let eq ← readN 4
      let pos ← checked t.offsets eq "equation"
      val ← match solve t produced slot ⟨fields,pos,"solve"⟩ with
        | .ok y _ => pure y
        | .error err _ => throw err
      let count ← readN 8
      available (4*count)
      for _ in [:count] do
        let i ← readN 4
        let some (owner,atProduct) := t.products[i]? | failRead s!"missing product {i}"
        unless owner == eq do failRead s!"product {i} does not belong to equation {eq}"
        match productValue t.coeff produced ⟨fields,atProduct,"solve product"⟩ with
        | .ok v _ => val := (val+v)%modulus
        | .error err _ => throw err
    | 2 =>
      let a ← readN 4
      let b ← readN 4
      unless a < slot && b < slot && width == 1 do failRead s!"bit product operands at slot {slot}"
      let x := SeparatedBindings.bitAt packed t.ranges[a]!.1
      let y := SeparatedBindings.bitAt packed t.ranges[b]!.1
      val := (x &&& y).toNat
    | 3 =>
      val := readRange packed bit width
    | 4 =>
      let (n,chosen) ← selectRow t produced slot
      for i in [slot:slot+n] do produced := produced.push (if i == chosen then 1 else 0)
      let (start,w) := t.ranges[chosen]!
      packed ← writeRange packed start w 1
      continue
    | _ => failRead s!"unknown witness opcode {tag}"
    unless val == expected do failRead s!"witness opcode {tag} produced a different value at slot {slot}"
    if tag != 3 then packed ← writeRange packed bit width val
    produced := produced.push val
  unless produced.size == t.slots.size do failRead "incomplete slot program"
  return packed

def check (fields shape x program advice initial grid values : ByteArray) : Except String Unit := do
  let t ← FieldRelation.exact "fields" fields (tables grid values)
  let cols ← FieldRelation.readShape shape x (FieldRelation.le fields 56 8) t.rows
  let cells ← FieldRelation.exact "witness advice selection" program (adviceCells t.advice)
  let advice ← adviceMap cells advice
  let actual ← FieldRelation.exact "witness" program (execute fields initial advice t cols)
  unless actual == grid do throw "field program generated a different packed witness"

end Program

/-- Standalone field-program replay with externally supplied packed views. -/
def checkProgram (fields shape x program advice grid values : ByteArray) : Except String Unit :=
  Program.check fields shape x program advice grid grid values

/-- Execute from explicit binary inputs, selected synthesized advice, and the
public instance. Only the two stock no-temporary separated profiles are supported. -/
def checkProgramFromInputs (s : Sections) (e : Expansion)
    (shape x inputs program advice grid values : ByteArray) : Except String Unit := do
  let initial ← Program.initialGrid s e inputs grid
  Program.check s.fields shape x program advice initial grid values

end PQZcash.Hinoki.Spec

module

public import Std

@[expose] public section

/-!
# Evaluating the compiled Pallas equations

Read the arithmetic slots from the packed witness grid and combine their values with
the public instance. Accumulate the linear terms, products and optional constraints
by equation index. A satisfying assignment makes every accumulator zero.
-/

namespace PQZcash.Hinoki.Spec

namespace FieldRelation
variable {α : Type}

def modulus : Nat :=
  0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

structure Cursor where
  bytes : ByteArray
  pos : Nat
  sectionName : String

/-- A parser for one compiled section. Failures report the section cursor. -/
abbrev Read := EStateM String Cursor

def failRead (msg : String) : Read α := do
  let s ← get
  throw s!"{s.sectionName} byte {s.pos}: {msg}"

def available (n : Nat) : Read Unit := do
  let s ← get
  if s.pos + n > s.bytes.size then failRead s!"expected {n} more bytes"

/-- Run a section parser and require it to consume the entire byte string. -/
def exact (name : String) (bytes : ByteArray) (read : Read α) : Except String α :=
  match read ⟨bytes, 0, name⟩ with
  | .ok value s =>
    if s.pos == bytes.size then .ok value
    else .error s!"{name} byte {s.pos}: trailing data"
  | .error message _ => .error message

/-- Read a bounded little-endian unsigned integer. All callers establish the byte range. -/
def le (b : ByteArray) (start count : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:count] do
    x := (x <<< 8) + b[start + (count - 1 - i)]!.toNat
  return x

def readN (n : Nat) : Read Nat := do
  available n
  let s ← get
  set {s with pos := s.pos + n}
  return le s.bytes s.pos n

def field : Read Nat := do
  let x ← readN 32
  if x ≥ modulus then failRead "noncanonical Pallas element"
  return x

def takeLabel (name : String) : Read Bool := do
  let s ← get
  let label := name.toUTF8
  if s.bytes.extract s.pos (s.pos + label.size) == label then
    set {s with pos := s.pos + label.size}
    return true
  return false

def label (name : String) : Read Unit := do
  unless ← takeLabel name do failRead s!"expected {name}"

def checked (arr : Array Nat) (i : Nat) (kind : String) : Read Nat := do
  let some value := arr[i]? | failRead s!"{kind} index {i} exceeds count {arr.size}"
  return value

/-- Decode public cells according to the instance shape, checking canonical values and row bounds. -/
def readShape (shape publicInputs : ByteArray) (nCols rows : Nat) :
    Except String (Array (Array Nat)) := exact "shape" shape do
  unless (← readN 8) == nCols do failRead "instance column count differs from relation"
  available (nCols * 8)
  let mut cols := #[]
  let mut offset := 0
  for col in [:nCols] do
    let n ← readN 8
    if n > rows then failRead s!"column {col} exceeds row count"
    available (2 * n)
    if offset + 32 * n > publicInputs.size then failRead s!"instance column {col} truncated"
    let mut cells := #[]
    for row in [:n] do
      let tag ← readN 1
      let width ← readN 1
      let x := le publicInputs offset 32
      if x ≥ modulus then failRead s!"noncanonical instance cell {col}/{row}"
      let permitted := match tag with
        | 0 => width == 0
        | 1 => x < 2 ^ width
        | 2 =>
          if width == 0 then x == 0
          else x < 2 ^ (width - 1) || modulus - 1 - x < 2 ^ (width - 1)
        | _ => false
      unless permitted do failRead s!"invalid instance cell {col}/{row} for tag {tag}, width {width}"
      cells := cells.push x
      offset := offset + 32
    cols := cols.push cells
  if offset != publicInputs.size then failRead s!"instance byte {offset}: trailing data"
  return cols

/-- Reconstruct every field slot from its bit range and compare it with the recorded value. -/
def readSlots (count bits : Nat) (grid values : ByteArray) : Read (Array Nat) := do
  unless values.size == count * 32 do failRead "slot value byte length differs from slot count"
  unless grid.size == ((bits + 63) / 64) * 8 do failRead "packed grid length differs from bit count"
  if bits % 64 != 0 then
    if le grid (grid.size - 8) 8 >>> (bits % 64) != 0 then failRead "nonzero end padding in grid"
  available (count * 8)
  let mut slots := #[]
  for i in [:count] do
    let bit ← readN 4
    let width ← readN 4
    if width > 255 || bit + width > bits then failRead s!"slot {i} exceeds grid or maximum width"
    let offset := bit % 8
    let word := le grid (bit / 8) ((offset + width + 7) / 8)
    let x := ((word >>> offset) % (2 ^ width)) % modulus
    if le values (32 * i) 32 != x then failRead s!"slot {i} value differs from packed grid"
    slots := slots.push x
  return slots

/-- Evaluate a serialized linear form against the coefficient and slot tables. -/
def linear (coeff slots : Array Nat) : Read Nat := do
  let n ← readN 4
  available (n * 8)
  let mut sum := 0
  for _ in [:n] do
    let x ← checked slots (← readN 4) "slot"
    let a ← checked coeff (← readN 4) "coefficient"
    sum := sum + a * x
  return sum % modulus

def addEquation (eqs : Array Nat) (i delta : Nat) : Read (Array Nat) := do
  if i ≥ eqs.size then failRead s!"equation index {i} exceeds count {eqs.size}"
  return eqs.modify i fun value => (value + delta) % modulus

def readFields (shape publicInputs grid values : ByteArray) :
    Read (Array Nat × Array Nat) := do
  let bits ← readN 8
  let rows ← readN 8
  let adviceLen ← readN 8
  let nSlots ← readN 8
  let nEqs ← readN 8
  let nProducts ← readN 8
  let nPublic ← readN 8
  let nCols ← readN 8
  if rows == 0 || adviceLen % rows != 0 then failRead "invalid row geometry"
  let cols ← match readShape shape publicInputs nCols rows with
    | .ok cols => pure cols
    | .error err => throw err
  label "Pallas relation in short numbers v1"
  let slots ← readSlots nSlots bits grid values
  label "Pallas coefficients by index v1"
  let nCoeff ← readN 8
  available (32 * nCoeff)
  let mut coeff := #[]
  for _ in [:nCoeff] do coeff := coeff.push (← field)
  available (8 * nEqs)
  let mut eqs := #[]
  for _ in [:nEqs] do
    let constant ← checked coeff (← readN 4) "coefficient"
    eqs := eqs.push ((constant + (← linear coeff slots)) % modulus)
  let _ ← takeLabel "factored Pallas gates v1"
  available (12 * nProducts)
  for _ in [:nProducts] do
    let i ← readN 4
    let degree ← readN 4
    available (4 * degree + 4)
    let mut product := 1
    for _ in [:degree] do product := (product * (← linear coeff slots)) % modulus
    let a ← checked coeff (← readN 4) "coefficient"
    eqs ← addEquation eqs i (product * a)
  available (12 * nPublic)
  for _ in [:nPublic] do
    let i ← readN 8
    let cell ← readN 4
    if cell < adviceLen || cell ≥ adviceLen + nCols * rows then failRead s!"invalid public cell {cell}"
    let addr := cell - adviceLen
    -- Instance columns use zero padding past their declared prefixes.
    let x := (cols[addr / rows]!).getD (addr % rows) 0
    eqs ← addEquation eqs i (modulus - x)
  return (eqs, slots)

/-- Inclusion–exclusion sends subset monomials to the indicator for each exact
assignment. The high coordinates use the same transform: moving it from the table
to the witness is the transpose of converting evaluations to monomial coefficients. -/
def indicators (bits : Nat) (subsets : Array Nat) : Array Nat := Id.run do
  let mut row := subsets
  for b in [:bits] do
    let bit := 2 ^ b
    for mask in [:row.size] do
      if mask &&& bit == 0 then
        row := row.set! mask ((row[mask]! + modulus - row[mask + bit]!) % modulus)
  return row

def readSide (bits : Nat) (slots : Array Nat) : Read (Array Nat) := do
  let mut side := #[]
  for _ in [:2 ^ bits] do
    let v ← match ← readN 1 with
      | 0 => pure 0
      | 1 => checked slots (← readN 4) "selection slot"
      | n => failRead s!"invalid selection slot tag {n}"
    side := side.push v
  return indicators bits side

def readSelection (eqs slots : Array Nat) : Read (Array Nat) := do
  let nRows ← readN 8
  -- Six low/middle bits, two output coordinates, four high bits.
  available (64 * 2 * 16 * 32 + nRows * (8 + 8 + 8 + 16))
  let mut table := #[]
  for _ in [:64 * 2 * 16] do table := table.push (← field)
  let mut result := eqs
  for _ in [:nRows] do
    let i ← readN 8
    if i % 2 != 0 || i + 1 ≥ result.size then failRead s!"invalid selection equation pair at {i}"
    let low ← readSide 3 slots
    let mid ← readSide 3 slots
    let high ← readSide 4 slots
    let mut x := 0
    let mut y := 0
    for j in [:64] do
      let w := low[j % 8]! * mid[j / 8]! % modulus
      if w != 0 then
        for h in [:16] do
          let v := w * high[h]! % modulus
          if v != 0 then
            x := x + v * table[j * 32 + h]!
            y := y + v * table[j * 32 + 16 + h]!
    result ← addEquation result i x
    result ← addEquation result (i + 1) y
  return result

def readExtra (eqs slots : Array Nat) : Read (Array Nat) := do
  let mut result := eqs
  if ← takeLabel "batched Pallas bit products v1" then
    let count ← readN 8
    if count == 0 then failRead "empty optional bit product section"
    available (count * 20)
    for _ in [:count] do
      let i ← readN 8
      let out ← checked slots (← readN 4) "bit product output"
      let l ← checked slots (← readN 4) "bit product left operand"
      let r ← checked slots (← readN 4) "bit product right operand"
      result ← addEquation result i (l * r + modulus - out)
  if ← takeLabel "shared Pallas point selection v2" then
    let count ← readN 8
    if count == 0 then failRead "empty optional selection section"
    for _ in [:count] do result ← readSelection result slots
  return result

/-- Check every supplied slot and field equation, including indexed public cells,
products of linear forms, bit products and split point selections. -/
def check (fields extra shape publicInputs grid values : ByteArray) : Except String Unit := do
  let (eqs, slots) ← exact "fields" fields (readFields shape publicInputs grid values)
  let eqs ← exact "optional" extra (readExtra eqs slots)
  for i in [:eqs.size] do
    if eqs[i]! != 0 then throw s!"Pallas equation {i} does not hold"

end FieldRelation

/-- Accept an encoded Pallas field relation on the supplied public instance and
grid when the recorded slot values and all its field equations agree. -/
def checkField (fields optional shape publicInputs grid values : ByteArray) : Except String Unit :=
  FieldRelation.check fields optional shape publicInputs grid values

end PQZcash.Hinoki.Spec

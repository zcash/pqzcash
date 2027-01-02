module
public import PQZcash.Hinoki.Spec.Keygen.BinaryBindings

@[expose] public section

/-!
# Evaluating the binary relation

Step 5 combines gate equations into one claim. Here we check each equation
directly. Read the logical wires from the packed grid and evaluate derived
affine forms in dependency order. Word additions also have an integer equality
that includes the carry bit.
-/

namespace PQZcash.Hinoki.Spec

/-- The expanded binary instructions and addresses used by assignment and gate evaluation. -/
structure Expansion where
  counts : ByteArray
  slots : ByteArray
  derived : ByteArray
  gates : ByteArray
  additions : ByteArray
  addresses : ByteArray
  shapes : ByteArray

namespace Binary
open FieldRelation (Read readN available failRead label)

def varint : Read Nat := do
  let mut value := 0
  for i in [:5] do
    let x ← readN 1
    value := value + ((x%128) <<< (7*i))
    if x < 128 then
      if i != 0 && x == 0 then failRead "nonminimal varint"
      return value
  failRead "oversized varint"

def form (grid aux : @& ByteArray) (limit : Nat) : Read UInt8 := do
  let head ← varint
  let mut v := (head%2).toUInt8
  let count := head/2
  available (5*count)
  let s ← get
  for i in [:count] do
    let off := s.pos + 5*i
    let tag := s.bytes[off]!
    let ix := FieldRelation.le s.bytes (off+1) 4
    if tag == 0 && ix < grid.size then v := v ^^^ grid[ix]!
    else if tag == 1 && ix < limit && ix < aux.size then v := v ^^^ aux[ix]!
    else failRead s!"wire {tag}/{ix} outside form domain"
  set {s with pos := s.pos + 5*count}
  return v

/-- Evaluate the derived wires in order so later forms can use earlier results. -/
def derivations (grid : ByteArray) (n : Nat) : Read ByteArray := do
  available n
  let mut aux := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let bit ← form grid aux i
    aux := aux.push bit
  return aux

def gates (grid aux : ByteArray) (n products : Nat) (evaluateValues := true) : Read Unit := do
  available (7*n)
  let mut through := 0
  let mut seen := 0
  for i in [:n] do
    let output ← readN 4
    let stop ← varint
    unless output < grid.size && through ≤ stop && stop ≤ aux.size do failRead s!"gate {i} range"
    through := stop
    let mut bit ← form grid aux stop
    let product ← readN 1
    if product == 1 then
      seen := seen + 1
      let x ← form grid aux stop
      let y ← form grid aux stop
      bit := bit ^^^ (x &&& y)
    else if product != 0 then failRead s!"gate {i} product tag"
    unless !evaluateValues || grid[output]! == bit do failRead s!"gate {i} output {output}"
  unless seen == products do failRead "product count"

/-- Integer equality including the carry, even for a wrapped output. -/
def additions (grid : ByteArray) (count gateCount : Nat) (evaluateValues := true) : Read Unit := do
  available (40*count)
  let mut last := 0
  for i in [:count] do
    let width ← readN 8
    let output ← readN 8
    let carry ← readN 8
    let before ← readN 8
    let len ← readN 8
    unless (width == 32 || width == 64) && output+width+carry ≤ grid.size &&
      last ≤ before && before ≤ gateCount && len%width == 0 && len > 0 do
      failRead s!"addition {i} layout"
    last := before
    available len
    let mut sum := 0
    for j in [:len] do
      let tag ← readN 1
      let mut bit := tag%2
      if tag ≥ 2 then
        let ix ← readN 4
        unless ix < grid.size && tag < 4 do failRead s!"addition {i} input {j}"
        bit := bit ^^^ grid[ix]!.toNat
      sum := sum + (bit <<< (j%width))
    for j in [:width+carry] do
      unless !evaluateValues || grid[output+j]!.toNat == sum%2 do failRead s!"addition {i} output {j}"
      sum := sum/2
    if evaluateValues && sum != 0 then failRead s!"addition {i} overflow"

def consume (b : ByteArray) : Read Unit := do
  available b.size
  let s ← get
  unless s.bytes.extract s.pos (s.pos+b.size) == b do failRead "section bytes differ"
  set {s with pos := s.pos + b.size}

/-- Match the expansion and binary inputs to the circuit and return the word-addition count. -/
def metadata (e : Expansion) (listed : Bool) (grid inputs : ByteArray) : Read Nat := do
  label "bitz-binary-circuit-v8"
  let nd ← readN 8
  if listed then consume (chunked e.derived)
  let n ← readN 8
  let ni ← readN 8
  unless ni == inputs.size && n == grid.size && e.slots.size == 4*ni do failRead "input shape"
  consume e.slots
  for i in [:ni] do
    let slot := FieldRelation.le e.slots (4*i) 4
    unless slot < n && grid[slot]! == inputs[i]! do failRead s!"binary input {i}"
  let ng ← readN 8
  if listed then consume (chunked e.gates)
  let np := readLE e.counts 32 8
  unless e.counts == numbers [n,ni,nd,ng,np,0] do failRead "unsupported temporary products or counts"
  label "bitz-word-additions-v1"
  let na ← readN 8
  consume e.additions
  let nb ← readN 8
  available (32*nb)
  for i in [:nb] do
    let start ← readN 8
    let width ← readN 8
    unless width > 0 && width ≤ 255 && start+width ≤ n do failRead s!"binding {i} bounds"
    let _ ← readN 16
  return na

/-- Evaluate the binary gates and word additions on the recovered grid bits. The caller
authenticates the block expansion on the projected path. -/
def evaluate (p : Profile) (s : Sections) (e : Expansion) (grid inputs : ByteArray)
    (offset : Nat) : Except String Unit := do
  let g ← binaryGrid s.placement e.addresses grid
  let na ← FieldRelation.exact "binary" (s.binary.extract offset s.binary.size)
    (metadata e (offset == 0) g inputs)
  let ng := readLE e.counts 24 8
  let np := readLE e.counts 32 8
  unless ceilLg np == p.productLog do throw "binary arity"
  let aux ← FieldRelation.exact "derived" e.derived (derivations g (readLE e.counts 16 8))
  FieldRelation.exact "gates" e.gates (gates g aux ng np)
  FieldRelation.exact "additions" e.additions (additions g na ng)
end Binary
end PQZcash.Hinoki.Spec

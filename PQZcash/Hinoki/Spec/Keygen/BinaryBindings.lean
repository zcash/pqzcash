module

public import PQZcash.Hinoki.Spec.Keygen.PallasRelation
public import PQZcash.Hinoki.Spec.Keygen.Preprocess

@[expose] public section

/-!
# From the witness grid to logical binary wires

Separated placement lets a binary wire read a bit from an arithmetic slot or from
the binary region of the grid. The address blocks locate those bits in packing order.
Undoing the packing permutation gives the logical wire order used by the gates.
-/

namespace PQZcash.Hinoki.Spec

namespace SeparatedBindings

open FieldRelation (Read failRead available readN field label)

/-- The source is a half-open run of logical binary wires. Within it,
successive destinations in packing order are `stride` bits apart. -/
structure Segment where
  start : Nat
  stop : Nat
  first : Nat
  stride : Nat

def segments (n : Nat) : Read (Array Segment) := do
  let tag ← readN 1
  if tag == 0 then return #[]
  unless tag == 1 do failRead s!"unknown binary slot order {tag}"
  let grouped ← readN 8
  let count ← readN 8
  available (32 * count)
  if grouped > n then failRead "grouped prefix exceeds binary slot count"
  let mut next := 0
  let mut tailPos := grouped
  let mut segs := #[]
  for i in [:count] do
    let start ← readN 8
    let stop ← readN 8
    let first ← readN 8
    let stride ← readN 8
    unless start == next && start < stop && stop ≤ n && stride > 0 do
      failRead s!"invalid source range or stride for segment {i}"
    let length := stop - start
    if stride == 1 then
      unless first == tailPos && first + length ≤ n do failRead s!"invalid tail segment {i}"
      tailPos := tailPos + length
    else
      unless first + (length - 1) * stride < grouped do failRead s!"invalid grouped segment {i}"
    segs := segs.push ⟨start, stop, first, stride⟩
    next := stop
  unless next == n && tailPos == n do failRead "incomplete slot order"
  return segs

@[inline] def bitAt (data : @& ByteArray) (bit : Nat) : UInt8 :=
  (data[bit / 8]! >>> (bit % 8).toUInt8) &&& 1

/-- Recover each binary bit in packing order. A one in a block's mask
consumes a word-addition bit; a zero consumes a binary-only bit. -/
def unpack (blocks grid : ByteArray) (arithmetic projection endBit n : Nat) :
    Read (ByteArray × Nat) := do
  let count := (n + 63) / 64
  unless blocks.size == 16 * count do failRead "address block byte length differs from slot count"
  let wordBase := if n == 0 then arithmetic else FieldRelation.le blocks 12 4
  unless projection ≤ wordBase && wordBase ≤ arithmetic && arithmetic ≤ endBit do
    failRead "overlapping binary placement regions"
  let mut words := wordBase
  let mut binary := arithmetic
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:count] do
    let offset := 16 * i
    let mask := FieldRelation.le blocks offset 8
    let len := min 64 (n - 64 * i)
    if mask >>> len != 0 then failRead s!"nonzero excess mask at block {i}"
    unless FieldRelation.le blocks (offset + 8) 4 == binary &&
           FieldRelation.le blocks (offset + 12) 4 == words do
      failRead s!"discontinuous region base at block {i}"
    for j in [:len] do
      if mask.testBit j then
        if words ≥ arithmetic then failRead s!"word-addition region overflow at block {i}"
        out := out.push (bitAt grid words)
        words := words + 1
      else
        if binary ≥ endBit then failRead s!"binary-only region overflow at block {i}"
        out := out.push (bitAt grid binary)
        binary := binary + 1
  unless binary == endBit do failRead "binary-only region does not reach the grid end"
  return (out, wordBase)

/-- Restore logical wire order and check that the segment destinations are disjoint. -/
def logical (packed : ByteArray) (segs : Array Segment) : Read ByteArray := do
  if segs.isEmpty then return packed
  let mut source := packed
  let mut out := ByteArray.emptyWithCapacity packed.size
  for seg in segs do
    let mut dest := seg.first
    for _ in [seg.start:seg.stop] do
      let value := source[dest]!
      if value > 1 then failRead s!"slot order repeats destination {dest}"
      source := source.set! dest (value + 2)
      out := out.push value
      dest := dest + seg.stride
  return out

def read (blocks grid : ByteArray) (evaluateValues := true) : Read ByteArray := do
  label "separated binary witness v4"
  let arithmetic ← readN 8
  let projection ← readN 8
  let endBit ← readN 8
  let n ← readN 8
  unless n ≤ endBit && grid.size == (endBit + 63) / 64 * 8 do failRead "invalid separated grid size"
  let segs ← segments n
  unless blocks.size == ((n+63)/64) * 16 do failRead "invalid address block count"
  -- Recreate each personalized address-block digest, its tag, and the exact byte length.
  let commitment := chunked blocks
  available commitment.size
  let s ← get
  unless s.bytes.extract s.pos (s.pos + commitment.size) == commitment do
    failRead "address blocks differ from the committed chunks"
  set {s with pos := s.pos + commitment.size}
  let (packed, wordBase) ← unpack blocks grid arithmetic projection endBit n
  let bits ← logical packed segs
  let count ← readN 8
  available (33 * count)
  for i in [:count] do
    let start ← readN 8
    let width ← readN 8
    unless 0 < width && width ≤ 255 && start + width ≤ n do
      failRead s!"invalid interval for binding {i}"
    let tag ← readN 1
    if tag == 0 then
      let bit ← readN 8
      let cellWidth ← readN 8
      unless cellWidth ≤ width && (cellWidth == 0 || (projection ≤ bit && bit + cellWidth ≤ wordBase)) do
        failRead s!"invalid arithmetic cell interval for binding {i}"
      for j in [:width] do
        let expected := if j < cellWidth then bitAt grid (bit + j) else 0
        unless !evaluateValues || bits[start+j]! == expected do failRead s!"binding {i} bit {j} differs from cell"
    else if tag == 1 then
      let constant ← field
      for j in [:width] do
        unless !evaluateValues || (bits[start+j]! == 1) == constant.testBit j do
          failRead s!"binding {i} bit {j} differs from constant"
    else failRead s!"unknown source tag {tag} for binding {i}"
  return bits

end SeparatedBindings

/-- Decode separated placement, authenticate the address blocks against the placement's
chunk digests, check the binding equalities and return one byte (0 or 1) per logical wire. -/
def binaryGrid (placement addressBlocks grid : ByteArray) : Except String ByteArray :=
  FieldRelation.exact "placement" placement (SeparatedBindings.read addressBlocks grid)

/-- The grid satisfies all cell and constant bindings in this separated placement. -/
def checkBindings (placement addressBlocks grid : ByteArray) : Except String Unit := do
  let _ ← binaryGrid placement addressBlocks grid
  return ()

end PQZcash.Hinoki.Spec

module
public import PQZcash.Hinoki.Spec.Keygen.BinaryRelation

@[expose] public section

/-!
# Accounting for bit ranges in the witness grid

Several arithmetic slots can view the same bits. Taking the union of their ranges
gives the extent of the arithmetic allocation. Reconciling the cell bindings then
lets preprocessing check where separated binary storage begins.
-/

namespace PQZcash.Hinoki.Spec
namespace Intervals
open FieldRelation (Read readN failRead available)

/-- Overlapping slot views are allowed. Their union has to be one gapless
prefix. Return its exclusive upper bound. -/
def cover (start : Nat) (ranges : Array (Nat × Nat)) : Read Nat := do
  let mut stop := start
  for (a,n) in ranges.qsort (fun a b => a.1 < b.1) do
    if n > 0 then
      unless start ≤ a && a ≤ stop do failRead s!"slot gap or misplaced view at {a}"
      stop := max stop (a+n)
  return stop

/-- Reconcile the two serialized binding lists in order. The source bits
for each nonconstant binding must be an actual arithmetic slot view.
The resulting union gives the size of the bound-cell region. -/
def boundCells (binary : ByteArray) (slots : Std.HashSet (Nat × Nat)) :
    Read (Array (Nat × Nat)) := do
  let count ← readN 8
  available (33*count)
  let span := 32*count
  unless span+8 ≤ binary.size && readLE binary (binary.size-span-8) 8 == count do
    failRead "binding trailer size"
  let mut bound := #[]
  for i in [:count] do
    let off := binary.size-span+32*i
    let first ← readN 8
    let width ← readN 8
    unless first == readLE binary off 8 && width == readLE binary (off+8) 8 do
      failRead s!"binary binding {i} wire interval"
    match ← readN 1 with
    | 0 =>
      let a ← readN 8
      let n ← readN 8
      if n > 0 then
        unless slots.contains (a,n) do failRead s!"binding {i} is missing slot {a}/{n}"
        bound := bound.push (a,n)
    | 1 =>
      let _ ← FieldRelation.field
    | _ => failRead s!"invalid binding tag {i}"
  return bound

/-- Check the allocation classes of separated_binary::place_slots from
the emitted views, binary intervals and the word-addition mask. Source
assignment of a slot to a particular Halo 2 cell remains a compiler obligation. -/
def placement (p : Profile) (s : Sections) (e : Expansion) : Read Unit := do
  FieldRelation.label "separated binary witness v4"
  let arithmetic ← readN 8
  let projection ← readN 8
  let endBit ← readN 8
  let n ← readN 8
  let _ ← SeparatedBindings.segments n
  unless e.addresses.size == 16*((n+63)/64) && n > 0 do failRead "address count"
  let hashBytes := 33*((e.addresses.size+65535)/65536)+9
  available hashBytes
  modify fun st => {st with pos := st.pos+hashBytes}
  let count := readLE s.fields 24 8
  let base := 64+"Pallas relation in short numbers v1".toUTF8.size
  unless base+8*count ≤ s.fields.size do failRead "field slot count"
  let mut slots : Std.HashSet (Nat × Nat) := {}
  let mut ranges := #[]
  for i in [:count] do
    let a := readLE s.fields (base+8*i) 4
    let width := readLE s.fields (base+8*i+4) 4
    ranges := ranges.push (a,width)
    slots := slots.insert (a,width)
  let live ← cover 0 ranges
  let bound ← boundCells s.binary slots
  let start ← cover projection bound
  let mut words := 0
  for i in [:e.addresses.size:16] do
    let mask := readLE e.addresses i 8
    for j in [:64] do
      if mask.testBit j then words := words+1
  unless start == s.binaryStart && readLE e.addresses 12 4 == start &&
      start+words == live && words < n do failRead "binary or addition boundary"
  let rows := 2^p.rowLog
  let columns := (live+rows-1)/rows
  unless columns == p.columns && arithmetic == columns*rows &&
      endBit == arithmetic+(n-words) && endBit == readLE s.fields 0 8 do
    failRead "arithmetic rounding or binary-only suffix"

end Intervals
end PQZcash.Hinoki.Spec

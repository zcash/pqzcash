module

public import PQZcash.Hinoki.Spec.Keygen.PallasRelation

@[expose] public section

/-!
# Checking the Halo 2 assembly against the compiled relation

After selector compression, the HAS1 stream describes the circuit before row specialization.
Check its column references, expressions, lookup arities and copy permutation. The compiled
field header supplies the expected dimensions and the binary trailer supplies the multiset
of candidate bindings. The comparison assumes the drivers reuse the candidate field compilation.
-/

namespace PQZcash.Hinoki.Spec
namespace HaloAssembly

open FieldRelation (Read failRead available readN field)

structure Dimensions where
  rows : Nat
  first : Nat
  stop : Nat
  advice : Nat
  instanceCols : Nat
  fixed : Nat

def Dimensions.inColumn (d : Dimensions) (kind col : Nat) : Bool :=
  match kind with
  | 1 => col < d.fixed
  | 2 => col < d.advice
  | 3 => col < d.instanceCols
  | _ => false

def skipBytes (n : Nat) : Read Unit := do
  available n
  modify fun c => {c with pos := c.pos + n}

def dimensions (fields : ByteArray) : Read Dimensions := do
  FieldRelation.label "HAS1"
  let d := { rows := ← readN 8, first := ← readN 8, stop := ← readN 8, advice := ← readN 8,
             instanceCols := ← readN 8, fixed := ← readN 8 : Dimensions }
  unless d.rows > 0 && d.first ≤ d.stop && d.stop ≤ d.rows do failRead "invalid usable rows"
  unless fields.size ≥ 64 && FieldRelation.le fields 8 8 == d.rows &&
    FieldRelation.le fields 16 8 == d.rows * d.advice &&
    FieldRelation.le fields 56 8 == d.instanceCols do
    failRead "assembly dimensions differ from the compiled field header"
  return d

def fixedColumns (d : Dimensions) : Read Unit := do
  available (16 * d.fixed)
  for i in [:d.fixed] do
    let n ← readN 8
    available (32 * n)
    for _ in [:n] do let _ ← field
    let len ← readN 8
    unless len ≤ d.rows do failRead s!"fixed column {i} exceeds the row count"
    available (4 * len)
    for _ in [:len] do
      unless (← readN 4) < n do failRead s!"fixed column {i} dictionary reference"

abbrev Cells := Std.HashSet Nat
abbrev Delegations := Std.HashMap Nat (Option Nat)

def columnConfig (d : Dimensions) : Read (Delegations × Cells) := do
  let n ← readN 8
  available (16 * n)
  let mut cols : Cells := {}
  for _ in [:n] do
    let col ← readN 8
    let width ← readN 8
    unless col < d.advice && !cols.contains col && width > 0 && width < 255 do
      failRead "invalid advice width or duplicate width declaration"
    cols := cols.insert col
  let count ← readN 8
  available (17 * count)
  let mut delegated : Delegations := {}
  for _ in [:count] do
    let col ← readN 8
    unless col < d.advice && !delegated.contains col do failRead "invalid delegated advice column"
    skipBytes (← readN 8)
    let width ← match ← readN 1 with
      | 0 => pure none
      | 1 => do
        let w ← readN 8
        unless 0 < w && w ≤ 255 do failRead "invalid exact binding width"
        pure (some w)
      | _ => failRead "invalid exact-width option"
    delegated := delegated.insert col width
  let nCells ← readN 8
  available (16 * nCells)
  let mut assigned : Cells := {}
  for _ in [:nCells] do
    let col ← readN 8
    let row ← readN 8
    let addr := col * d.rows + row
    unless delegated.contains col && d.first ≤ row && row < d.stop && !assigned.contains addr do
      failRead "invalid or duplicate assigned delegated cell"
    assigned := assigned.insert addr
  return (delegated, assigned)

/-- A permutation of its named cells extends by identity on the unnamed cells. -/
def copies (d : Dimensions) (delegated : Delegations) : Read Cells := do
  let count ← readN 8
  available (9 * count)
  let mut cols := #[]
  let mut distinct : Std.HashSet (Nat × Nat) := {}
  for _ in [:count] do
    let kind ← readN 1
    let col ← readN 8
    unless d.inColumn kind col && !distinct.contains (kind, col) do failRead "invalid copy column"
    distinct := distinct.insert (kind, col)
    cols := cols.push (kind, col)
  unless (← readN 8) == count && (← readN 8) == d.rows && count * d.rows ≤ 2 ^ 32 do
    failRead "permutation dimensions differ from copy layout"
  let n ← readN 8
  available (8 * n)
  let mut sources : Cells := {}
  let mut targets : Cells := {}
  let mut required : Cells := {}
  for _ in [:n] do
    let src ← readN 4
    let dst ← readN 4
    unless src < count * d.rows && dst < count * d.rows &&
      !sources.contains src && !targets.contains dst do failRead "invalid permutation edge"
    sources := sources.insert src
    targets := targets.insert dst
    if src != dst then
      let (kind, col) := cols[src / d.rows]!
      let row := src % d.rows
      unless row < d.stop do failRead "permutation cycle outside active rows"
      if kind == 2 && delegated.contains col then required := required.insert (col * d.rows + row)
  for src in sources do
    unless targets.contains src do failRead "permutation successor outside the named set"
  return required

/-- A prefix traversal needs only the number of child expressions still due. Its fuel
is the remaining byte length, since every node consumes at least one byte. -/
def expressions (d : Dimensions) (count : Nat) : Read Unit := do
  available count
  let mut pending := count
  let cursor ← get
  for _ in [:cursor.bytes.size - cursor.pos] do
    if pending == 0 then return ()
    pending := pending - 1
    match ← readN 1 with
    | 0 => let _ ← field
    | tag@1 | tag@2 | tag@3 =>
      let col ← readN 8
      unless d.inColumn tag col do failRead "query column out of range"
      skipBytes 4
    | 4 => pending := pending + 1
    | 5 | 6 => pending := pending + 2
    | 7 =>
      let _ ← field
      pending := pending + 1
    | _ => failRead "unknown expression tag or residual selector"
  unless pending == 0 do failRead "unfinished expression"

def constraints (d : Dimensions) : Read Unit := do
  expressions d (← readN 8)
  let n ← readN 8
  available (24 * n)
  for _ in [:n] do
    let arity ← readN 8
    expressions d arity
    unless (← readN 8) == arity do failRead "lookup input and table arities differ"
    expressions d arity
    let keys ← readN 8
    available (8 * keys)
    for _ in [:keys] do
      unless (← readN 8) < arity do failRead "lookup key position out of range"

def bindings (d : Dimensions) (delegated : Delegations) (assigned required : Cells)
    (binary : ByteArray) : Read Unit := do
  let count ← readN 8
  available (24 * count)
  let size := 8 + 32 * count
  if size > binary.size then failRead "truncated binary binding trailer"
  let offset := binary.size - size
  unless FieldRelation.le binary offset 8 == count do failRead "binary binding count differs"
  let mut observed : Cells := {}
  let mut multiplicity : Std.HashMap (Nat × Nat) Nat := {}
  for _ in [:count] do
    let col ← readN 8
    let row ← readN 8
    let width ← readN 8
    unless col < d.advice && row < d.stop && 0 < width && width ≤ 255 do
      failRead "invalid candidate binding"
    let addr := col * d.rows + row
    if let some (some w) := delegated[col]? then
      unless w == width && assigned.contains addr && !observed.contains addr do
        failRead "candidate violates exact delegated assignment or width"
    observed := observed.insert addr
    let k := (addr, width)
    multiplicity := multiplicity.insert k (multiplicity.getD k 0 + 1)
  for addr in assigned do
    unless observed.contains addr do failRead "assigned delegated cell has no binding"
  for addr in required do
    unless observed.contains addr do failRead "delegated copy endpoint has no binding"
  for i in [:count] do
    let off := offset + 8 + 32 * i
    -- The binary circuit checker checks the start and width against the wire domain.
    let width := FieldRelation.le binary (off + 8) 8
    let col := FieldRelation.le binary (off + 16) 8
    let row := FieldRelation.le binary (off + 24) 8
    unless col < d.advice && row < d.stop do failRead "invalid binary binding cell"
    let k := (col * d.rows + row, width)
    let n := multiplicity.getD k 0
    if n == 0 then failRead s!"binary binding {i} differs from the assembly candidates"
    multiplicity := multiplicity.insert k (n - 1)

end HaloAssembly

/-- Check HAS1 syntax, dimensions and binding candidates. The binary trailer omits
context strings, so only their syntax is checked. This comparison covers the path
that reuses the candidate compilation. Row specialization, lowering and fallback
recompilation are outside its scope. -/
def checkAssembly (assembled fields binary : ByteArray) : Except String Unit :=
  FieldRelation.exact "assembled" assembled do
    let d ← HaloAssembly.dimensions fields
    HaloAssembly.fixedColumns d
    let (delegated, assigned) ← HaloAssembly.columnConfig d
    let required ← HaloAssembly.copies d delegated
    HaloAssembly.constraints d
    HaloAssembly.bindings d delegated assigned required binary

end PQZcash.Hinoki.Spec

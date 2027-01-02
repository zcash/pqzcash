module

public import PQZcash.Hinoki.Spec.Keygen.PallasRelation

@[expose] public section

/-!
# Preparing the Pallas equations for step 2

Step 2 batches equations with equality-polynomial weights. Read each product as a row
of factor values and put its equation weight on the last factor. Grouping rows by
degree gives the tables used by the field sumcheck.
-/

namespace PQZcash.Hinoki.Spec

namespace PallasRun

open FieldRelation (Read failRead readN field available checked linear label)
abbrev q := FieldRelation.modulus
def minus (a b : Nat) := (a + q - b) % q
def mul (a b : Nat) := (a*b) % q
def interp (a b r : Nat) := (a + mul (minus b a) r) % q

/-- Index bit zero corresponds to the first batching coordinate. -/
def equality (point : Array Nat) : Array Nat := Id.run do
  let mut eq := #[1]
  for r in point do
    let half := eq.size
    for i in [:half] do
      let a := eq[i]!
      let hi := mul a r
      eq := (eq.set! i (minus a hi)).push hi
  return eq

structure Group where
  degree : Nat
  rows : Array (Array Nat)
  deriving Inhabited

/-- The linear contribution and product groups for the same weighted Pallas equations. -/
structure Batch where
  slots : Array Nat
  constant : Nat
  lin : Nat
  groups : Array Group

/-- Read the same packed slots on which the field relation is evaluated. Build one
row of factor values per product, weighting its last column by its equation weight. -/
def readGates (shape inst grid values : ByteArray) (weights : Array Nat) : Read Batch := do
  let bits ← readN 8
  let nrows ← readN 8
  let advice ← readN 8
  let nSlots ← readN 8
  let nEq ← readN 8
  let nProd ← readN 8
  let nPub ← readN 8
  let cols ← readN 8
  unless 0 < nrows && nEq ≤ weights.size do failRead "invalid batch dimensions"
  let pubIn ← match FieldRelation.readShape shape inst cols nrows with
    | .ok v => pure v
    | .error msg => throw msg
  label "Pallas relation in short numbers v1"
  let slots ← FieldRelation.readSlots nSlots bits grid values
  label "Pallas coefficients by index v1"
  let nc ← readN 8
  available (32*nc)
  let mut coeff := #[]
  for _ in [:nc] do coeff := coeff.push (← field)
  let mut constant := 0
  let mut lin := 0
  for i in [:nEq] do
    let c ← checked coeff (← readN 4) "equation coefficient"
    constant := constant + weights[i]! * c
    lin := lin + weights[i]! * (← linear coeff slots)
  let _ ← FieldRelation.takeLabel "factored Pallas gates v1"
  let mut groups := #[]
  let mut current : Group := ⟨0,#[]⟩
  for _ in [:nProd] do
    let i ← readN 4
    let d ← readN 4
    unless i < nEq && 2 ≤ d && d ≤ 5 do failRead "unsupported product index or degree"
    if current.degree != d then
      if current.degree != 0 then groups := groups.push current
      current := ⟨d,#[]⟩
    let mut row := #[]
    for _ in [:d] do row := row.push (← linear coeff slots)
    let c ← checked coeff (← readN 4) "product coefficient"
    row := row.modify (d-1) (mul (mul c weights[i]!))
    current := {current with rows := current.rows.push row}
  if current.degree != 0 then groups := groups.push current
  constant := constant % q
  for _ in [:nPub] do
    let i ← readN 8
    let a ← readN 4
    unless i < nEq && advice ≤ a && a < advice+cols*nrows do failRead "public contribution out of range"
    let x := (pubIn[(a-advice)/nrows]!).getD ((a-advice)%nrows) 0
    constant := minus constant (mul weights[i]! x)
  return ⟨slots, constant, lin % q, groups⟩

def subsetBits (slots : Array Nat) (width : Nat) : Read (Nat × Nat) := do
  let mut row := #[]
  for _ in [:2^width] do
    let v ← match ← readN 1 with
      | 0 => pure 0
      | 1 => checked slots (← readN 4) "lookup slot"
      | _ => failRead "invalid lookup slot tag"
    if v > 1 then failRead "non-Boolean lookup subset"
    row := row.push v
  let mut idx := 0
  for b in [:width] do idx := idx + row[2^b]! * 2^b
  return (row[0]!,idx)

/-- Materialize the lookup group's three dense tables. The low and middle
indicators each select one of eight indices, while the high four bits choose the
table entry. Rust stores the two indicators sparsely during the first six rounds. -/
def readExtra (bat : Batch) (weights : Array Nat) (mix : Nat) : Read Batch := do
  let mut g := bat.groups
  let mut l := bat.lin
  if ← FieldRelation.takeLabel "batched Pallas bit products v1" then
    let n ← readN 8
    available (20*n)
    unless n > 0 && g[0]?.any (·.degree == 2) do failRead "expected quadratic group"
    let mut group := g[0]!
    let mut rslot : Option Nat := none
    let mut total := 0
    for _ in [:n] do
      let w ← checked weights (← readN 8) "bit-product equation"
      let out ← checked bat.slots (← readN 4) "bit-product output"
      let left ← checked bat.slots (← readN 4) "bit-product operand"
      let right ← readN 4
      let rv ← checked bat.slots right "bit-product operand"
      unless left ≤ 1 && rv ≤ 1 && out ≤ 1 do failRead "non-Boolean product slot"
      if rslot != some right then
        if let some prev := rslot then group := { group with rows := group.rows.push #[bat.slots[prev]!,total%q] }
        rslot := some right
        total := 0
      total := total+w*left
      l := minus l (mul w out)
    if let some prev := rslot then group := {group with rows := group.rows.push #[bat.slots[prev]!,total%q]}
    g := g.set! 0 group
  if ← FieldRelation.takeLabel "shared Pallas point selection v2" then
    let count ← readN 8
    for _ in [:count] do
      let n ← readN 8
      available (64*2*16*32 + n*40)
      let mut table := #[]
      for _ in [:64] do
        let mut xs := #[]
        for _ in [:16] do xs := xs.push (← field)
        for j in [:16] do table := table.push (interp xs[j]! (← field) mix)
      let mut rows := #[]
      for _ in [:n] do
        let i ← readN 8
        unless i%2 == 0 && i+1 < weights.size do failRead "selection equation pair"
        let (lv,lo) ← subsetBits bat.slots 3
        let (mv,md) ← subsetBits bat.slots 3
        let (_,hi) ← subsetBits bat.slots 4
        let weight := (weights[i]!+weights[i+1]!) % q
        for j in [:64] do
          rows := rows.push #[if j%8 == lo then lv else 0, if j/8 == md then mv else 0,
            mul weight table[16*j+hi]!]
      g := g.push ⟨3,rows⟩
  return {bat with groups := g, lin := l}

end PallasRun
end PQZcash.Hinoki.Spec

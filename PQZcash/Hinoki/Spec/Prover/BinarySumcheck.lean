module

public import PQZcash.Hinoki.Spec.Keygen.BinaryRelation
public import PQZcash.Hinoki.Spec.Keygen.BinaryBlocks
public import PQZcash.Hinoki.Spec.Prover.WitnessPacking
public import PQZcash.Hinoki.Spec.Prover.BeepFolds

/-!
# Step 5. Reducing the binary gates

A gate adds an output bit, an affine expression and a product of two affine
expressions. Weight each gate by the equality polynomial at the sampled point.
Only the products need sumcheck. For both supported keys a single product layer
suffices. Replay its masked coefficients using the witness operands, leaving the
projection to express the terminal operands in terms of grid bits.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec
namespace BinarySumcheck
open FieldRelation (Read failRead available readN)
open BlockExpansion (Aligned)
open TranscriptReplay (Frame)

/-- Evaluate the equality polynomial on the occupied prefix in Boolean index order. -/
def equality (point : Array Nat) (occupied : Nat) : Array Nat := Id.run do
  let mut eq := #[1]
  for x in point do
    let tab := HonestRows.byteProducts x
    let n := eq.size
    for j in [:n] do
      let v := eq[j]!
      let hi := HonestRows.product tab v
      eq := eq.set! j (v ^^^ hi)
      if n+j < occupied then eq := eq.push hi
  return eq

/-- Recover the interleaving of gates and products, using the identity order for a flat circuit. -/
def alignment (binary : ByteArray) : Except String (Array Aligned) := do
  let label := "hinoki-interleaved-projections-v1".toUTF8
  if binary.extract 0 label.size != label then
    let identity := "bitz-binary-circuit-v8".toUTF8
    unless binary.extract 0 identity.size == identity do throw "unrecognized binary circuit encoding"
    return #[⟨0,0,0,0,1,0⟩]
  unless label.size+8 ≤ binary.size do throw "truncated binary alignment header"
  let n := readLE binary label.size 8
  unless n > 0 && label.size+8+48*n ≤ binary.size do throw "invalid binary alignment block count"
  let mut result := #[]
  for i in [:n] do
    let entry := fun j => readLE binary (label.size+8+48*i+8*j) 8
    result := result.push ⟨entry 0,entry 1,entry 2,entry 3,entry 4,entry 5⟩
  return result

structure ProductTable where
  left : Array Nat
  right : Array Nat
  total : Nat

/-- Evaluate the source-order Boolean gates, scattering their operands into
physical product order and weighting each right operand by its physical gate. -/
def operands (g aux : ByteArray) (blocks : Array Aligned) (eqs : Array Nat) (np : Nat) :
    Read ProductTable := do
  let ng := eqs.size
  available (7*ng)
  let mut left := Array.replicate np 0
  let mut right := Array.replicate np 0
  let mut total := 0
  let mut prod := 0
  let mut gate := 0
  let mut through := 0
  for t in [:blocks.size] do
    let a := blocks[t]!
    unless a.gate == gate && a.product == prod && a.lane < a.width do failRead "alignment origins"
    let stop := (blocks[t+1]?).elim ng (·.gate)
    unless gate ≤ stop && stop ≤ ng do failRead "alignment gate range"
    for i in [gate:stop] do
      let output ← readN 4
      let limit ← Binary.varint
      unless output < g.size && through ≤ limit && limit ≤ aux.size do failRead s!"gate {i} form range"
      through := limit
      let mut bit ← Binary.form g aux limit
      let tag ← readN 1
      if tag == 1 then
        let x ← Binary.form g aux limit
        let y ← Binary.form g aux limit
        bit := bit ^^^ (x &&& y)
        let slot := a.productBase+a.lane+(prod-a.product)*a.width
        let gi := a.gateBase+a.lane+(i-a.gate)*a.width
        unless slot < np && gi < ng do failRead s!"gate {i} interleaved index"
        let w := if y == 0 then 0 else eqs[gi]!
        left := left.set! slot x.toNat
        right := right.set! slot w
        if x != 0 then total := total ^^^ w
        prod := prod+1
      else if tag != 0 then failRead s!"gate {i} factor tag"
      unless bit == g[output]! do failRead s!"gate {i} does not match logical wire {output}"
    gate := stop
  unless gate == ng && prod == np do failRead "binary operand count"
  return ⟨left,right,total⟩

def product (a b : Nat) := if a == 0 || b == 0 then 0 else if a == 1 then b
  else if b == 1 then a else gfMul a b

/-- The polynomial along a coordinate has constant Σ a₀b₀ and quadratic
coefficient Σ (a₀+a₁)(b₀+b₁). In the early rounds the left side has few
distinct values, so collect equal left factors before field multiplication. -/
def coefficients (left right : Array Nat) (grouped : Bool) : Nat × Nat := Id.run do
  let mut c := 0
  let mut q := 0
  let mut constants : Std.HashMap Nat Nat := {}
  let mut squares : Std.HashMap Nat Nat := {}
  for j in [:left.size:2] do
    let a := left[j]!
    let b := right[j]!
    let d := a ^^^ (left.getD (j+1) 0)
    let e := b ^^^ (right.getD (j+1) 0)
    if grouped then
      constants := constants.insert a ((constants.getD a 0) ^^^ b)
      squares := squares.insert d ((squares.getD d 0) ^^^ e)
    else
      c := c ^^^ product a b
      q := q ^^^ product d e
  for (a,b) in constants do c := c ^^^ product a b
  for (a,b) in squares do q := q ^^^ product a b
  return (c,q)

def fold (values mult : Array Nat) : Array Nat := Id.run do
  let mut out := Array.emptyWithCapacity ((values.size+1)/2)
  for j in [:values.size:2] do
    let a := values[j]!
    out := out.push (a ^^^ HonestRows.product mult (a ^^^ values.getD (j+1) 0))
  return out

structure Cursor where
  events : ByteArray
  frames : Array Frame
  pos : Nat
abbrev Step := EStateM String Cursor

/-- Consume one frame with the expected tag and byte width. -/
def field (tag : UInt8) (w : Nat) : Step Nat := do
  let s ← get
  let some f := s.frames[s.pos]? | throw "truncated binary sumcheck transcript"
  unless f.tag == tag && f.size == w do throw s!"binary sumcheck unexpected frame {s.pos}"
  set {s with pos := s.pos+1}
  return readLE s.events f.payload w

/-- Read the coordinates of a sampled point in transcript order. -/
def challenge (n : Nat) : Step (Array Nat) := do
  let _ ← field 0 8
  let mut point := #[]
  for _ in [:n] do point := point.push (← field 1 16)
  return point

def send (x : Nat) : Step Unit := do
  let s ← get
  unless (← field 0 16) == x do throw s!"binary sumcheck masked message mismatch at frame {s.pos}"

def rounds (g aux gateCode : ByteArray) (blocks : Array Aligned) (ng np depth : Nat)
    (pads : Array Nat) : Step Unit := do
  let point ← challenge (ceilLg ng)
  let ws := equality point ng
  let factors ← match FieldRelation.exact "binary sumcheck factors" gateCode (operands g aux blocks ws np) with
    | .ok v => pure v
    | .error e => throw e
  let mut left := factors.left
  let mut right := factors.right
  let mut claim := factors.total
  send (claim ^^^ pads[0]!)
  for j in [:depth] do
    let (c,q) := coefficients left right (j ≤ 3 && j != 0)
    send (c ^^^ pads[1+2*j]!)
    send (q ^^^ pads[2+2*j]!)
    let x := (← challenge 1)[0]!
    claim := c ^^^ gfMul claim x ^^^ gfMul q (gfMul x (1 ^^^ x))
    let tab := HonestRows.byteProducts x
    left := fold left tab
    right := fold right tab
  unless left.size == 1 && right.size == 1 && claim == gfMul left[0]! right[0]! do
    throw "binary product-sum terminal disagrees with the folded claim"
  let t := 1+2*depth
  send (left[0]! ^^^ pads[t]!)
  send (right[0]! ^^^ pads[t+1]!)
  unless pads[t+2]! == gfMul pads[t]! pads[t+1]! && pads[t+5]! == gfMul pads[t+3]! pads[t+4]! do
    throw "binary product or sacrifice triple is inconsistent"
  let tau := (← challenge 1)[0]!
  if tau == 0 then throw "zero binary sacrifice challenge"
  send (pads[t]! ^^^ gfMul tau pads[t+3]!)
  send (pads[t+1]! ^^^ pads[t+4]!)
  let _eta ← challenge 1
  let _batch ← challenge 4

end BinarySumcheck

/-- Replay the masked binary gate sumcheck of the two no-temporary production
profiles, including its two masked children and the terminal triple sacrifice. -/
def checkBinarySumcheck (p : Profile) (l : Layout) (s : Sections) (e : Expansion)
    (grid data events : ByteArray) : Except String Unit := do
  let g ← binaryGrid s.placement e.addresses grid
  unless e.counts.size == 48 && readLE e.counts 0 8 == g.size && readLE e.counts 40 8 == 0 do
    throw "unsupported binary sumcheck counts"
  let ng := readLE e.counts 24 8
  let np := readLE e.counts 32 8
  unless ng > 0 && np > 0 && np ≤ ng && e.gates.size ≥ 7*ng && ceilLg np == p.productLog do
    throw "binary sumcheck arity mismatch"
  let aux ← FieldRelation.exact "binary sumcheck derived" e.derived (Binary.derivations g (readLE e.counts 16 8))
  let blocks ← BinarySumcheck.alignment s.binary
  let base := l.witness+l.gkrRounds+tripleWords (p.rowLog+1)
  let n := 1+2*p.productLog+6
  unless base+n ≤ l.active && data.size == 16*l.active && data.extract 0 grid.size == grid do
    throw "binary sumcheck packed data or grid mismatch"
  let mut pads := #[]
  for j in [:n] do pads := pads.push (word128 data (base+j))
  let (start,active,_) ← TranscriptReplay.readBinding events
  let mid := start+(events.size-start)/2
  unless active == l.active && events.extract start mid == events.extract mid events.size do
    throw "binary sumcheck transcript copies or active count disagree"
  let fs ← TranscriptReplay.readFrames events start mid
  let label := fun (f : TranscriptReplay.Frame) (tag : UInt8) (name : String) =>
    f.tag == tag && events.extract f.payload f.stop == name.toUTF8
  let root := fs.findIdx (label · 2 "Halo2 BitZ ring switch v2")
  let first := fs.findIdx (label · 0 "masked binary gate sumcheck v1")
  let stop := fs.findIdx (label · 0 "Halo2 BitZ binary cell bindings v1")
  unless root < first && first < stop && stop < fs.size do throw "missing binary sumcheck interval"
  let initial ← TranscriptReplay.startDomain events fs[root]! "Halo2 BitZ ring switch v2"
  let _ ← TranscriptReplay.replay events initial (fs.extract (root+1) stop)
  match BinarySumcheck.rounds g aux e.gates blocks ng np p.productLog pads ⟨events,fs,first+1⟩ with
  | .ok () state => unless state.pos == stop do throw "trailing binary sumcheck frames"
  | .error msg _ => throw msg

end PQZcash.Hinoki.Spec

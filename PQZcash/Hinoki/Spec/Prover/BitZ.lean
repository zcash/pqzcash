module
public import PQZcash.Hinoki.Spec.Prover.LimbBridge
public import PQZcash.Hinoki.Spec.Prover.BeepFolds

/-!
# Step 4. From integer folds to products over the binary field

Split each row weight into its two base-field coordinates. Each coordinate
gives one bounded integer sum per arithmetic column. For a bit b, the factor
`g^(d*b) = 1 + (g^d - 1)*b` is affine in b, so a sum in the exponent becomes
a product of affine leaves. The same trick handles the bits of the XOR pads.

The prover fixes the masked Pallas quotient before the three fingerprint primes
are sampled. The three residue checks and the two coordinates of the Step 3
claim give five more products for GKR.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec.BitZ

open Fp64
open SeparatedBindings (bitAt)
abbrev Term := Nat × Nat

def eqTable (point : Array F) : Array F := Id.run do
  let mut out := #[(1,0)]
  for x in point do
    let n := out.size
    for i in [:n] do
      let y := times out[i]! x
      out := (out.set! i (minus out[i]! y)).push y
  return out

def appendBits (terms : Array Term) (start width modulus coefficient mask : Nat)
    (skipZero := false) : Array Term := Id.run do
  let mut out := terms
  let mut c := coefficient
  for j in [:width] do
    if !skipZero || c != 0 then
      out := out.push (start+j, if mask.testBit j then (modulus-c)%modulus else c)
    c := 2*c%modulus
  return out

/-- Recombine the 25 columns in base 2²⁰ and express the remaining Pallas equation in pad bits. -/
def pallasTerms (p : Profile) (l : Layout) (t : Terminal) (bridge : ByteArray) :
    Except String (Array Term × Nat) := do
  let m := FieldRelation.modulus
  unless bridge.size == 32*(p.arith+1) && readLE bridge 0 32 < m do throw "bridge size or target"
  let mut goal := readLE bridge 0 32
  let mut terms := #[]
  for i in [:25] do
    let a := t.announced[i]!
    let w := 2^(20*i)%m
    goal := (goal + m - (w*a%m))%m
    terms := appendBits terms ((l.first+2*p.columns)*128+64*i) t.width m w a
  for i in [:p.arith] do
    let w := readLE bridge (32*(i+1)) 32
    unless w < m do throw s!"bridge coefficient {i}"
    if w != 0 then terms := appendBits terms (128*l.pallasStart+256*i) 256 m (m-w) 0
  return (terms,goal)

/-- Express one coordinate of the terminal bit claim using the column folds and round pads. -/
def fpTerms (p : Profile) (l : Layout) (t : Terminal) (folds : Array Nat) (imag : Bool) :
    Array Term × Nat := Id.run do
  let coord := fun (x : F) => if imag then x.2 else x.1
  let columns := eqTable (t.point.extract p.rowLog t.point.size)
  let mut target := t.value
  let mut terms := #[]
  for i in [:folds.size] do
    let x := times columns[i%p.columns]! t.weight
    let w := if i < p.columns then x else times (0,1) x
    target := minus target (scale w folds[i]!)
    terms := appendBits terms (128*(l.first+i)) (64+p.rowLog) q (coord w) folds[i]! true
  let mut suffix := (1,0)
  let mut rw := Array.replicate (2*l.logBits) zero
  for k in [:l.logBits] do
    let i := l.logBits-1-k
    let x := t.point[i]!
    rw := rw.set! (2*i) (times suffix (minus (1,0) (plus x x)))
    rw := rw.set! (2*i+1) (times (times suffix x) (minus x (1,0)))
    suffix := times suffix x
  for i in [:rw.size] do
    let atBit := 128*(l.pallasStart-2*l.logBits+i)
    terms := appendBits terms atBit 64 q (coord rw[i]!) 0 true
    terms := appendBits terms (atBit+64) 64 q (coord (times (0,1) rw[i]!)) 0 true
  for i in [:25] do
    let w := minus zero (times suffix t.mixes[i]!)
    terms := appendBits terms ((l.first+2*p.columns)*128+64*i) t.width q (coord w) t.announced[i]! true
  return (terms,coord target)

/-- Powers of X in the polynomial basis, in 12-bit windows. -/
def powers : Array Nat := Id.run do
  let mut base := 2
  let mut out := #[]
  for _ in [:11] do
    let table := HonestRows.byteProducts base
    let mut x := 1
    for _ in [:4096] do
      out := out.push x
      x := HonestRows.product table x
    base := x
  return out

/-- Map an integer exponent to the corresponding power of X in the binary field. -/
def image (exponent : Nat) : Nat := Id.run do
  let mut v := 1
  for i in [:11] do
    let k := (exponent >>> (12*i))%4096
    if k != 0 then v := gfMul v powers[4096*i+k]!
  return v

def negate (e : Nat) := 2^128-1-e

/-- Check the congruence and the 24-bit quotient bound before masking the quotient. -/
def quotient (data : ByteArray) (terms : Array Term) (m target pad : Nat) : Except String Nat := do
  let mut sum := 0
  for (i,a) in terms do
    if i ≥ data.size*8 then throw s!"quotient bit {i}"
    if bitAt data i == 1 then sum := sum+a
  unless sum%m == target && sum/m < 2^24 do throw s!"congruence at bit {pad}"
  return (sum/m) ^^^ readLE data (pad/8) 3

/-- `(none, c)` denotes a constant leaf. `(some i, c)` denotes `1 + c * bit[i]`. -/
abbrev Factor := Option Nat × Nat
abbrev Factors := Array (Nat × Array Factor)

def padFactors (start len masked modulus : Nat) : Array Factor := Id.run do
  let mut out := #[]
  for j in [:len] do
    let e := modulus <<< j
    out := out.push (some (start+j), image (if masked.testBit j then e else negate e) ^^^ 1)
  return out

/-- Evaluate the auxiliary leaves on the committed data in product-lane order. -/
def materialize (data : ByteArray) (trees : Factors) : ByteArray := Id.run do
  let mut out := le trees.size
  for (lane,fs) in trees do
    out := out ++ numbers [lane,fs.size] ++ fieldWords fs.size fun i =>
      match fs[i]! with
      | (none,x) => x
      | (some b,x) => if bitAt data b == 1 then x ^^^ 1 else 1
  return out

/-- Check the masked folds and quotients and return the affine leaves and row powers.
Keeping the leaves symbolic lets the final GKR projection recover their bit coefficients. -/
def factorsAndRows (p : Profile) (l : Layout) (fields grid data weights events bridge : ByteArray) :
    Except String (Factors × ByteArray) := do
  let t ← reduce p l fields grid data weights events
  let (start,_,_) ← TranscriptReplay.readBinding events
  let frames ← TranscriptReplay.readFrames events start (start+(events.size-start)/2)
  let domains := frames.filter (·.tag == 2)
  unless domains.size == 5 && data.size == 16*l.active do throw "BitZ input shape"
  let messages := frames.filter fun f => f.tag == 0 && f.offset > domains[1]!.offset && f.offset < domains[2]!.offset
  let header := if p.rowLog == 16 then 8 else 7
  let atMsg := fun i => readLE events messages[header+i]!.payload messages[header+i]!.size
  let stride := (64 + p.rowLog + 7) / 8
  unless messages.size ≥ header+10 && messages[header]!.size == stride * 2 * p.columns do
    throw "BitZ messages"
  let rows := eqTable (t.point.extract 0 p.rowLog)
  let mut raw := numbers [p.rowLog,l.logBits-p.rowLog,p.columns,2]
  let mut trees : Factors := #[]
  let mut folds := #[]
  for k in [:2] do
    let ys := rows.map fun y => if k == 0 then y.1 else y.2
    raw := raw ++ fieldWords rows.size (fun i => image ys[i]!)
    for j in [:p.columns] do
      let i := k*p.columns+j
      let mut sum := 0
      for row in [:rows.size] do
        if bitAt grid (j*rows.size+row) == 1 then sum := sum + ys[row]!
      let width := 64+p.rowLog
      let value := sum ^^^ (word128 data (l.first+i) % (2^width))
      unless readLE events (messages[header]!.payload + i * stride) stride == value do throw s!"masked integer fold {i}"
      folds := folds.push value
      trees := trees.push (256+64*k+j, padFactors (128*(l.first+i)) width value 1)
  let pad := 128*(l.pallasStart+2*p.arith)
  let (ps,goal) ← pallasTerms p l t bridge
  let m := FieldRelation.modulus
  let a ← quotient data ps m goal pad
  unless a == atMsg 1 do throw "Pallas quotient"
  for i in [:5] do
    let prime := if i < 3 then atMsg (2+i) else q
    unless prime ≥ 2^63 do throw "fingerprint prime"
    let (terms,target) := if i < 3 then
      let residues := ps.map fun (b,w) => (b,w%prime)
      (appendBits residues pad 24 prime ((prime-m%prime)%prime) a, (goal + m*a)%prime)
      else fpTerms p l t folds (i == 4)
    let addr := pad+64*(i+1)
    let z ← quotient data terms prime target addr
    unless z == atMsg (5+i) do throw s!"masked quotient {i}"
    let mut factors : Array Factor := #[(none,image (negate (target+prime*z)))]
    for (b,w) in terms do
      factors := factors.push (some b,image w ^^^ 1)
    factors := factors ++ padFactors addr 24 z prime
    if factors.size > rows.size then
      trees := trees.push (384+i,factors.extract rows.size factors.size)
    trees := trees.push (128+i,factors.extract 0 rows.size)
  return (trees, raw)

def factorTrees (p : Profile) (l : Layout) (fields grid data weights events bridge : ByteArray) :
    Except String Factors := do
  return (← factorsAndRows p l fields grid data weights events bridge).1

def check (p : Profile) (l : Layout) (fields grid data weights events bridge forest : ByteArray) :
    Except String Unit := do
  let (trees,raw) ← factorsAndRows p l fields grid data weights events bridge
  unless forest == raw ++ materialize data trees do throw "forest leaves"

end PQZcash.Hinoki.Spec.BitZ

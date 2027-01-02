module
public import PQZcash.Hinoki.Spec.Prover.Wire
public import PQZcash.Hinoki.Spec.Keygen.BinaryBindings

/-!
# Step 3. From Pallas slots to a claim on arithmetic bits

A 255-bit coefficient fits in thirteen base-2²⁰ digits. Multiplying by a slot in
the same base gives 25 columns before carrying. Bounding each column below
q = 2⁶⁴ − 59 lets us read its integer sum in the smaller field. Mix the columns
over the quadratic extension of that field and run sumcheck on the underlying
bits. BitZ takes over at the resulting evaluation point.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec
namespace Fp64

/- The dense reference sumcheck over Fq[u]/(u²-2), q = 2^64-59.
   Missing high entries in either table are zero. -/
abbrev q : Nat := 18446744073709551557
abbrev F := Nat × Nat
def zero : F := (0,0)
def plus (a b : F) : F := ((a.1+b.1)%q,(a.2+b.2)%q)
def minus (a b : F) : F := ((a.1+q-b.1)%q,(a.2+q-b.2)%q)
def scale (a : F) (x : Nat) : F := (a.1*x%q,a.2*x%q)
def times (a b : F) : F :=
  if a == zero || b == zero then zero else
    ((a.1*b.1 + 2*a.2*b.2)%q,(a.1*b.2+a.2*b.1)%q)

def getPair (b : ByteArray) (i : Nat) : F := (readLE b i 8, readLE b (i+8) 8)
def valid (a : F) : Bool := a.1 < q && a.2 < q

/-- Compute the integer column sums, a common bit bound and the mixed weight of each active bit. -/
def dense (slots grid weights : ByteArray) (active : Nat) (mix : Array F) :
    Except String (Array Nat × Nat × Array F) := do
  let n := readLE slots 24 8
  let start := 64 + "Pallas relation in short numbers v1".toUTF8.size
  unless weights.size == 32*n && start+8*n ≤ slots.size && active ≤ grid.size*8 && mix.size == 25 do
    throw "fp64 table dimensions"
  let mut sums := Array.replicate 25 0
  let mut left := Array.replicate active zero
  let mut limbs := 0
  for i in [:n] do
    let bit := readLE slots (start+8*i) 4
    let width := readLE slots (start+8*i+4) 4
    let a := readLE weights (32*i) 32
    unless width ≤ 255 && bit+width ≤ active && a < FieldRelation.modulus do
      throw s!"fp64 slot {i}"
    for j in [:(width+19)/20] do
      limbs := limbs+1
      let off := bit+20*j
      let len := min (width-20*j) 20
      let value := (readLE grid (off/8) 4 >>> (off%8)) % (2^len)
      let mut w := zero
      for k in [:13] do
        let digit := (a >>> (20*k)) % 1048576
        sums := sums.modify (j+k) (· + digit*value)
        w := plus w (scale mix[j+k]! digit)
      for k in [:len] do
        left := left.modify (off+k) (plus (scale w (2^k)))
  return (sums,(limbs * 1048575^2).log2+1,left)

/-- The final bit claim and the masked column announcements needed to reconnect it to Step 2. -/
structure Terminal where
  point : Array F
  mixes : Array F
  announced : Array Nat
  width : Nat
  value : F
  weight : F

/-- Check the XOR-masked column sums and replay the bit sumcheck through its last fold. -/
def reduce (p : Profile) (l : Layout) (fields grid data weights events : ByteArray) :
    Except String Terminal := do
  let (start,_,_) ← TranscriptReplay.readBinding events
  let all ← TranscriptReplay.readFrames events start (start+(events.size-start)/2)
  let stop := (all.extract 1 all.size).findIdx (·.tag == 2) + 1
  let circuit := all.extract 0 stop
  -- The final Pallas batching challenge is wide. Earlier 16-byte gate
  -- challenges use Montgomery limbs and are outside the fp64 sampler.
  let some tail := circuit.reverse.findIdx? (fun f =>
    f.tag == TranscriptReplay.sampleTag && f.size == CircuitWire.pallasChallengeBytes)
    | throw "missing Pallas challenge before fp64 columns"
  let frames ← CircuitWire.fp64Frames events circuit (circuit.size-tail) l.logBits
  let mut mix := #[]
  for i in [:25] do
    let f := frames[25+i]!
    let x := getPair events f.payload
    unless f.tag == 1 && f.size == 16 && valid x do throw s!"fp64 mix {i}"
    mix := mix.push x
  let active := (2^p.rowLog)*p.columns
  let (columns,width,table) ← dense fields grid weights active mix
  unless width ≤ 63 do throw "fp64 column bound"
  let mut announced := #[]
  let mut total := zero
  let mut point := #[]
  for i in [:25] do
    let f := frames[i]!
    let n := readLE events f.payload 8
    total := plus total (scale mix[i]! n)
    announced := announced.push n
    let pad := readLE data ((l.first+2*p.columns)*16+8*i) 8
    unless f.tag == 0 && f.size == 8 && readLE events f.payload 8 == columns[i]! ^^^ (pad % (2^width)) do
      throw s!"fp64 column {i}"
  let mut left := table
  let mut right := Array.ofFn (n := active) fun i =>
    ( (SeparatedBindings.bitAt grid i.val).toNat, 0 )
  for round in [:l.logBits] do
    let pos := 50+round*5
    let f := frames[pos+4]!
    let x := getPair events f.payload
    unless f.tag == 1 && f.size == 16 && valid x do throw s!"fp64 round {round} challenge"
    let mut v0 := getPair data ((l.pallasStart-2*l.logBits+2*round)*16)
    let mut v2 := getPair data ((l.pallasStart-2*l.logBits+2*round+1)*16)
    let count := (left.size+1)/2
    let mut a := Array.emptyWithCapacity count
    let mut b := Array.emptyWithCapacity count
    for i in [:count] do
      let u := left[2*i]!
      let v := right[2*i]!
      let du := minus (left.getD (2*i+1) zero) u
      let dv := minus (right.getD (2*i+1) zero) v
      v0 := plus v0 (times u v)
      v2 := plus v2 (times du dv)
      a := a.push (plus u (times du x))
      b := b.push (plus v (times dv x))
    left := a
    right := b
    for j in [:2] do
      let frame := frames[pos+j]!
      unless frame.tag == 0 && frame.size == 16 &&
        getPair events frame.payload == (if j == 0 then v0 else v2) do
          throw s!"fp64 round {round} coefficient {2*j}"
    let c := getPair events frames[pos]!.payload
    let d := getPair events frames[pos+1]!.payload
    point := point.push x
    total := plus c (times x (plus (minus total (plus c c)) (times d (minus x (1,0)))))
    let seed := frames[pos+2]!
    let nonce := frames[pos+3]!
    unless seed.tag == 1 && seed.size == 32 && nonce.tag == 0 && nonce.size == 8 do
      throw s!"fp64 nonce framing {round}"
  return ⟨point,mix,announced,width,total,left[0]!⟩

def check (p : Profile) (l : Layout) (fields grid data weights events : ByteArray) :
    Except String Unit := do
  let _ ← reduce p l fields grid data weights events
end Fp64
end PQZcash.Hinoki.Spec

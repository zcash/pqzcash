module
public import PQZcash.Hinoki.Spec.Keygen.Preprocess
public import PQZcash.Hinoki.Spec.Keygen.PallasTables

@[expose] public section

/-!
# From witness data to the Step 1 message

The packed grid supplies the witness bits. The recorded randomness tape supplies the
round pads and the pads for arithmetic and binary claims. Together they form the
logical data words. Step 1 commits to a larger physical message in which groups of
words share pads at fixed positions. Step 7 assigns each pad home the sum of the
weights on its copies so that the physical inner product equals the logical one.
-/

namespace PQZcash.Hinoki.Spec

/-- Derive draw `i` from the capture driver’s deterministic tape. -/
def seedAt (tape : ByteArray) (i : Nat) :=
  hash ("hinoki-trace/v1".toUTF8 ++ tape ++ le i)

/-- Only a rejected fp64 round pad draws another seed. The count is
provisional until dataWords verifies every rejection and exhaustion. -/
def redraws (seeds : ByteArray) := seeds.size / 32 - 5

/-- Reconstruct the five scheduled seeds and any extra draws for rejected round pads. -/
def seedTape (tape : ByteArray) (extra : Nat) :=
  (List.range (5+extra)).foldl (fun b i => b ++ seedAt tape i) ByteArray.empty

/-- Encode the expected word counts for each mask stream, including single-word redraws. -/
def readCounts (p : Profile) (l : Layout) (extra : Nat) :=
  numbers ([l.witness-l.first] ++ List.replicate extra 1 ++ [4*p.arith,l.active-l.witness-1,3072])

/-- Multiply two packed field elements modulo X¹²⁸ + X⁷ + X² + X + 1. -/
def gfMul (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  let mut acc := 0
  for _ in [:128] do
    if y % 2 == 1 then acc := acc ^^^ x
    x := ((x <<< 1) % (2^128)) ^^^ ((x >>> 127)*135)
    y := y >>> 1
  return acc

/-- Read the little-endian field word at word index `i`. -/
def word128 (b : ByteArray) (i : Nat) := readLE b (16*i) 16

def fieldWords (count : Nat) (f : Nat → Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (16*count)
  for i in [:count] do
    let x := f i
    for j in [:16] do b := b.push (x >>> (8*j)).toUInt8
  return b

def HonestRows.inverse (x : Nat) : Nat := Id.run do
  let mut y := x
  for _ in [:126] do y := gfMul (gfMul y y) x
  return gfMul y y

/-- Lagrange basis on the encoded field elements 0 through n−1. -/
def lagrangeBasis (sub mul : Nat → Nat → Nat) (inv : Nat → Nat) (n x : Nat) : Array Nat :=
  Array.ofFn (n := n) fun j => Id.run do
    let mut numerator := 1
    let mut denominator := 1
    for k in [:n] do
      if k != j.val then
        numerator := mul numerator (sub x k)
        denominator := mul denominator (sub j.val k)
    return mul numerator (inv denominator)

def pallasBasis := lagrangeBasis PallasRun.minus PallasRun.mul
  (fun x => Nat.powMod x (PallasRun.q-2) PallasRun.q)
def binaryBasis := lagrangeBasis Nat.xor gfMul HonestRows.inverse

def padEvaluation (add mul : Nat → Nat → Nat) (pad : Nat → Nat)
    (start : Nat) (basis : Array Nat) : Nat := Id.run do
  let mut value := 0
  for i in [:basis.size] do value := add value (mul (pad (start+i)) basis[i]!)
  return value

/-- The input pads determine every evaluation of C = A·B, including the extra
nodes beyond the interpolation domain of A and B. -/
def productPad (m j : Nat) (pad : Nat → Nat) (start : Nat)
    (mul : Nat → Nat → Nat) (basis : Nat → Nat → Array Nat)
    (evaluate : (Nat → Nat) → Nat → Array Nat → Nat) : Nat :=
  let b := start + m + 1
  if j ≤ m then mul (pad (start+j)) (pad (b+j))
  else
    let weights := basis (m+1) j
    mul (evaluate pad start weights) (evaluate pad b weights)

def pallasEvaluation := padEvaluation (fun a b => (a+b) % PallasRun.q) PallasRun.mul
def binaryEvaluation := padEvaluation Nat.xor gfMul

def arithmeticPads (p : Profile) (seed : ByteArray) : ByteArray := Id.run do
  let raw := masks seed (64*p.arith)
  let pad := fun i => readLE raw (64*i) 64 % PallasRun.q
  let m := p.products
  let c := p.messages + 2*(m+1)
  let mut out := ByteArray.empty
  for i in [:p.arith] do
    let value := if m ≥ 2 && c ≤ i then
        productPad m (i-c) pad p.messages PallasRun.mul pallasBasis pallasEvaluation
      else if m < 2 && p.messages ≤ i && (i-p.messages)%3 == 2 then
        PallasRun.mul (pad (i-2)) (pad (i-1))
      else pad i
    out := out ++ le value 32
  return out

def binaryPads (p : Profile) (l : Layout) (seed : ByteArray) :=
  let count := l.active - l.witness - 1
  let raw := masks seed (16*count)
  let m := p.rowLog+1
  let c := l.gkrRounds + 2*(m+1)
  let stop := l.gkrRounds + tripleWords m
  let circuit := stop + 1 + 2*p.productLog
  let atWord := word128 raw
  fieldWords (count+1) fun i =>
    if i == count then gfMul (atWord (i-1)) (atWord (i-1))
    else if c ≤ i && i < stop then
      productPad m (i-c) atWord l.gkrRounds gfMul binaryBasis binaryEvaluation
    else if circuit ≤ i && i < circuit+6 && (i-circuit)%3 == 2 then
      gfMul (atWord (i-2)) (atWord (i-1))
    else atWord i

def canonicalPair (b : ByteArray) (off : Nat) : Bool :=
  off+16 ≤ b.size && readLE b off 8 < 2^64-59 && readLE b (off+8) 8 < 2^64-59

/-- A rejected coordinate invalidates both components of the pair.
Consume one whole additional stream per replacement, in slot order. -/
def roundPads (raw : ByteArray) (start count extra : Nat) (draw : Nat → ByteArray) :
    Option ByteArray := do
  guard (start+16*count ≤ raw.size)
  let mut out := raw
  let mut used := 0
  for i in [:count] do
    let off := start+16*i
    for _ in [:extra-used] do
      if canonicalPair out off then break
      let b := draw used
      guard (b.size == 16)
      used := used+1
      out := out.extract 0 off ++ b ++ out.extract (off+16) out.size
    guard (canonicalPair out off)
  guard (used == extra)
  return out

/-- Assemble logical witness and pad words, requiring the recorded redraw count to match. -/
def dataWords (p : Profile) (l : Layout) (grid tape : ByteArray) (extra : Nat) : Option ByteArray := do
  guard (grid.size ≤ l.first*16 && tape.size == 8)
  let raw := masks (seedAt tape 0) ((l.witness-l.first)*16)
  let cut := (l.pallasStart-l.first)*16
  let tail ← roundPads raw (cut-32*l.logBits) (2*l.logBits) extra fun i =>
    masks (seedAt tape (1+i)) 16
  return grid ++ ByteArray.mk (Array.replicate (l.first*16-grid.size) 0) ++
    tail.extract 0 cut ++ arithmeticPads p (seedAt tape (1+extra)) ++
    tail.extract (cut+32*p.arith) tail.size ++ binaryPads p l (seedAt tape (2+extra))

/-- Place the logical data and tape-derived pads in the physical BEEP message. -/
def masked (l : Layout) (data tape : ByteArray) (extra : Nat) :=
  let raw := masks (seedAt tape (3+extra)) (3072*16)
  fieldWords (2^l.packed) (maskedWord 0 Nat.xor (word128 raw) (word128 data) l.active 128)

/-- Lift logical weights to the same fixed placement as the masked message. -/
def extended (l : Layout) (weights : ByteArray) :=
  fieldWords (2^l.packed) (physicalWeight 0 Nat.xor (word128 weights) l.active 128)

end PQZcash.Hinoki.Spec

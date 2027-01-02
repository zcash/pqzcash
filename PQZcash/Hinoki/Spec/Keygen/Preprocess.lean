module
public import PQZcash.Hinoki.Spec.Hash
public import PQZcash.Hinoki.Spec.Keygen.BeepPolicy

@[expose] public section

/-!
# Deriving the key image from the compiled relation

Preprocessing binds the serialized relation to a circuit profile. The grid size
determines the packed layout, which supplies the frame, opening policy and fixed
pad groups recorded in the key image. The circuit profile pins the expected key digest.
-/

namespace PQZcash.Hinoki.Spec

def bytes (xs : List Nat) : ByteArray := ⟨(xs.map Nat.toUInt8).toArray⟩
def le (n : Nat) (width : Nat := 8) : ByteArray :=
  bytes ((List.range width).map fun i => n >>> (8*i))

def readLE (b : ByteArray) (offset count : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [:count] do
    n := n + ((b[offset+i]?.getD 0).toNat <<< (8*i))
  return n

def numbers (xs : List Nat) := xs.foldl (fun a n => a ++ le n) ByteArray.empty

inductive Circuit where
  | js2 | ks
  deriving DecidableEq, Repr

/-- The two production profile inputs. The separate measurement pass
checks gate groups and binary product arity on the supplied relation. -/
structure Profile where
  fieldBits : Nat
  binaryStart : Nat
  rowLog : Nat
  columns : Nat
  degree : Nat
  groups : List Nat
  rounds : Nat
  productLog : Nat
  rate : Nat
  rate' : Nat
  slack : Nat
  work : Nat
  domain : String
  shape : List (List (Nat × Nat))
  pin : ByteArray

/-- Select the pinned dimensions and policy parameters for the requested circuit. -/
def profile : Circuit → Profile
  | .js2 => ⟨3792238,2168353,16,37,5,[2,3,4,5,3],15,21,6,8,14,18,
    "zcash/ironwood-bitz-signed-recovery/native-pallas/v1",
    [[(1,96),(1,96),(1,64),(0,0),(0,0),(0,0),(0,0)],[(1,128),(1,128)],[(2,64)]],
    bytes [42,240,43,210,5,78,81,78,214,102,2,97,168,81,254,58,
      39,199,151,139,157,99,125,83,250,32,211,145,238,96,81,112]⟩
  | .ks => ⟨357139,189084,14,16,2,[2],11,17,4,7,12,13,"zcash/ironwood-key-binding/native-pallas/v1",
    [List.replicate 8 (1,64),[(1,128),(1,128)]],
    bytes [197,2,120,207,13,229,92,209,3,10,250,2,113,7,58,187,
      12,48,113,160,215,27,211,45,137,22,189,212,106,47,202,51]⟩

def Profile.shapeBytes (p : Profile) : ByteArray :=
  p.shape.foldl (fun b col => b ++ le col.length ++ bytes (col.flatMap fun (t,n) => [t,n]))
    (le p.shape.length)

/-- Compiled relation inputs, including the placement that maps binary wires into the grid. -/
structure Sections where
  fields : ByteArray
  binary : ByteArray
  placement : ByteArray
  optional : ByteArray
  binaryStart : Nat

def chunked (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [:b.size:65536] do
    out := out.push 1 ++ personalizedHash "HinokiKC".toUTF8 (b.extract i (i+65536))
  return out.push 0 ++ le b.size

/-- Both supported circuits have separated binary placement. The binary
section may itself contain digests, whose preimages are outside this input. -/
def relationDigest (p : Profile) (s : Sections) :=
  domainHash "zcash/halo2-bitz/native-pallas-key/v1"
    ("Pallas relation in chunks v1".toUTF8 ++ chunked s.fields ++
     "BitZ instance shape v1".toUTF8 ++ p.shapeBytes ++
     "binary circuit placement v2".toUTF8 ++ le s.binaryStart ++ chunked s.binary ++
     bytes [1] ++ chunked s.placement ++ s.optional)

def ceilLg (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1
def Profile.products (p : Profile) := p.groups.sum - p.groups.length
def Profile.messages (p : Profile) := 1 + p.degree*p.rounds + p.groups.sum
/-- Multi-product batches store the evaluations of A, B and A·B on consecutive nodes. -/
def tripleWords (products : Nat) :=
  if products < 2 then 6*products else 4*products + 3

def Profile.arith (p : Profile) := p.messages + tripleWords p.products

/-- Locations of the A, B and product pads for one multiplication. -/
def tripleIndices (start products i : Nat) : Nat × Nat × Nat :=
  if products < 2 then (start+6*i, start+6*i+1, start+6*i+2)
  else (start+i, start+products+1+i, start+2*(products+1)+i)

/-- Word offsets in the logical witness and the dimensions of the bit grid and packed message. -/
structure Layout where
  logBits : Nat
  first : Nat
  pallasStart : Nat
  witness : Nat
  gkrRounds : Nat
  active : Nat
  packed : Nat

/-- Reserve space for the grid and protocol pads before rounding the BEEP message to a power of two. -/
def layout (p : Profile) (bits : Nat) : Layout :=
  let first := (bits + 127) / 128
  let start := first + 2*p.columns + 13
  let endAt := fun log => start + 2*log + 2*p.arith + 3
  let initial := max 20 (ceilLg bits)
  let log := max initial (ceilLg (128 * endAt initial))
  let witness := endAt log
  let rounds := (p.rowLog+1)*(2*(log-p.rowLog+2)+p.rowLog)
  let active := witness + rounds + tripleWords (p.rowLog+1) + (1+2*p.productLog+6) + 2*log + 130
  ⟨log,first,start+2*log,witness,rounds,active,max (log-7) (ceilLg (active+3072))⟩

/-- Encode the six-byte BEEP schedule bound into the key and the transcript. -/
def frame (p : Profile) (l : Layout) :=
  bytes [224+l.packed,p.work,4,p.rate+16*(p.slack-7),3,p.rate'+48]

def transcriptTag := "Halo2 BitZ masked BEEP bridge v2".toUTF8
def pallasReductionTag := "masked Pallas circuit reduction v3-upper-limb-bbcgi19".toUTF8

/-- Bind the relation digest to the circuit domain, grid dimensions and opening parameters. -/
def keyDigest (p : Profile) (l : Layout) (digest : ByteArray) :=
  domainHash "zcash/halo2-hinoki/key/v3"
    (le transcriptTag.size ++ transcriptTag ++ le pallasReductionTag.size ++ pallasReductionTag ++
     le p.domain.toUTF8.size ++ p.domain.toUTF8 ++ digest ++ bytes [p.rowLog,l.logBits] ++
     frame p l ++ numbers [l.active,128,128] ++ le 8 4 ++ le 2 ++ bytes [p.slack,10] ++
     "beep-dkt26-v1".toUTF8 ++ le 10 4)

/-- Serialized key records compared with the capture, including the digest pinned by the driver. -/
structure KeyImage where
  domain : ByteArray
  shape : ByteArray
  grid : ByteArray
  frame : ByteArray
  policy : ByteArray
  groups : ByteArray
  relation : ByteArray
  digest : ByteArray
  deriving DecidableEq

/-- Serialize the key records for this profile and relation, including the fixed mask groups. -/
def derive (p : Profile) (s : Sections) : KeyImage :=
  let l := layout p (readLE s.fields 0 8)
  let d := relationDigest p s
  ⟨p.domain.toUTF8,p.shapeBytes,numbers [p.rowLog,l.logBits,s.binaryStart],frame p l,
   numbers (policy l.active l.packed p.rate p.rate' p.slack 10 p.work),
   numbers ((groups l.active 128).flatMap fun (h,a,b) => [h,a,b]),d,keyDigest p l d⟩

def Admissible (p : Profile) (s : Sections) : Prop :=
  s.fields.size ≥ 64 ∧ readLE s.fields 0 8 = p.fieldBits ∧ s.binaryStart = p.binaryStart ∧
  readLE s.fields 8 8 = 2^p.rowLog ∧ s.binary.size > 0 ∧ s.placement.size > 0

instance (p : Profile) (s : Sections) : Decidable (Admissible p s) := by
  unfold Admissible
  infer_instance

/-- Require the derived image to match the supplied key and the circuit’s pinned digest. -/
def DerivesKeyImage (c : Circuit) (s : Sections) (k : KeyImage) : Prop :=
  Admissible (profile c) s ∧ k = derive (profile c) s ∧ k.digest = (profile c).pin

end PQZcash.Hinoki.Spec

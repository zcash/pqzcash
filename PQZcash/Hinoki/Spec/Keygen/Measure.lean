module
public import PQZcash.Hinoki.Spec.Keygen.BinaryRelation
public import PQZcash.Hinoki.Spec.Keygen.BinaryBlocks
public import PQZcash.Hinoki.Spec.Keygen.PallasTables
public import PQZcash.Hinoki.Spec.Keygen.Intervals

@[expose] public section

/-!
# Checking the dimensions used in preprocessing

The key fixes the dimensions used by the field and binary reductions. Parse the
compiled relation and its expanded binary records to measure those dimensions
independently of a satisfying witness, then compare them with the circuit profile.
-/

namespace PQZcash.Hinoki.Spec

/-- Check the circuit-specific block representation and locate the binary metadata. -/
def expansionOffset (c : Circuit) (s : Sections) (e : Expansion) : Except String Nat :=
  match c with
  | .js2 => checkBlocks s.binary e.shapes e.derived e.gates
  | .ks => if e.shapes.size = 0 then .ok 0 else .error "unexpected projection shapes"

/-- Compute the packed layout using the grid size declared in the field header. -/
def layoutFor (c : Circuit) (s : Sections) := layout (profile c) (readLE s.fields 0 8)

structure Dimensions where
  eqLog : Nat
  gateLog : Nat
  productLog : Nat
  columnBits : Nat
  groups : List Nat
  rounds : Nat
  degree : Nat
  deriving DecidableEq, Repr

def expectedDimensions (c : Circuit) : Dimensions :=
  let p := profile c
  ⟨p.rounds, if c == .js2 then 21 else 18, p.productLog,
    if c == .js2 then 58 else 55, p.groups, p.rounds, p.degree⟩

/-- Parse the complete relation without assuming a satisfying assignment.
Zero values allow sharing the table reader with the witness evaluator. The
gate and addition readers skip only their output-value comparisons. -/
def measure (c : Circuit) (s : Sections) (e : Expansion) : Except String Dimensions := do
  let p := profile c
  let f := s.fields
  let n := readLE f 24 8
  let eq := readLE f 32 8
  unless readLE f 0 8 == p.fieldBits && n*8 ≤ f.size && eq*8 ≤ f.size &&
      readLE f 40 8 * 12 ≤ f.size && e.counts.size == 48 do throw "relation counts"
  let zeros := fun n => ByteArray.mk (Array.replicate n 0)
  let grid := zeros ((p.fieldBits+63)/64*8)
  let x := zeros (32*(p.shape.map List.length).sum)
  let w := Array.replicate eq 0
  let bat ← FieldRelation.exact "fields" f (PallasRun.readGates p.shapeBytes x grid (zeros (32*n)) w)
  let bat ← FieldRelation.exact "optional" s.optional (PallasRun.readExtra bat w 0)
  let mut limbs := 0
  let start := 64 + "Pallas relation in short numbers v1".toUTF8.size
  for i in [:n] do
    limbs := limbs + (readLE f (start+8*i+4) 4 + 19)/20
  let offset ← expansionOffset c s e
  let g ← FieldRelation.exact "placement" s.placement (SeparatedBindings.read e.addresses grid false)
  FieldRelation.exact "placement classes" s.placement (Intervals.placement p s e)
  let ng := readLE e.counts 24 8
  let np := readLE e.counts 32 8
  let ni := readLE e.counts 8 8
  unless ni*4 == e.slots.size && np ≤ ng && ng*7 ≤ e.gates.size do throw "binary dimensions"
  let na ← FieldRelation.exact "binary" (s.binary.extract offset s.binary.size)
    (Binary.metadata e (offset == 0) g (zeros ni))
  let aux ← FieldRelation.exact "derived" e.derived (Binary.derivations g (readLE e.counts 16 8))
  FieldRelation.exact "gates" e.gates (Binary.gates g aux ng np false)
  FieldRelation.exact "additions" e.additions (Binary.additions g na ng false)
  let groups := (bat.groups.map (·.degree)).toList
  let rounds := bat.groups.foldl (fun r group => max r (ceilLg group.rows.size)) 0
  return ⟨ceilLg eq, ceilLg ng, ceilLg np, (limbs*1048575^2).log2+1, groups, rounds, groups.foldl max 0⟩

/-- Require both the pinned key image and the dimensions measured from its relation. -/
def Preprocesses (c : Circuit) (s : Sections) (e : Expansion) (k : KeyImage) : Prop :=
  DerivesKeyImage c s k ∧ measure c s e = .ok (expectedDimensions c)

end PQZcash.Hinoki.Spec

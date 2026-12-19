/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import CompElliptic.Hashing.PastaSSWU

/-!
# The hash to the twist, and its collisions

The definition of `HashToTwist_x(pool^old, nf^old)`, by which the SproutToIronwood,
SaplingToIronwood, and OrchardToIronwood statements take an output's ρ from the nullifier of
the note that is spent, and the breaks that the arguments about it compute. The book's page
"ρ for the ToIronwood statements' outputs" defines the hash in five steps.

Steps 2 to 4 are a map on field elements with nothing of this protocol in it:
`Pallas.mapToTwistX` of CompElliptic. The hash to the field of step 1, `hashToField`, is a
parameter. The page takes it to be the specification's `hash_to_field_XMD:BLAKE2b`, first
element, with the domain separator `“z.cash:ZIP-XXXX-rho”`.

What is proved about these definitions is in `PQZcash/ToIronwood`.
-/

@[expose] public section

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Curves.Pasta

namespace PQZcash.Vocabulary.HashToTwist

/-- A pool whose notes a ToIronwood statement spends. -/
inductive OldPool where
  | sprout
  | sapling
  | orchard
deriving DecidableEq, Repr

/-- A pool's identifier: its name in US-ASCII, padded to 8 bytes with zero bytes. The
bytes are written out, so that the kernel can compute with them. -/
def OldPool.poolid : OldPool → List UInt8
  -- "Sprout"
  | .sprout => [0x53, 0x70, 0x72, 0x6f, 0x75, 0x74, 0, 0]
  -- "Sapling"
  | .sapling => [0x53, 0x61, 0x70, 0x6c, 0x69, 0x6e, 0x67, 0]
  -- "Orchard"
  | .orchard => [0x4f, 0x72, 0x63, 0x68, 0x61, 0x72, 0x64, 0]

/-- The bytes of a list of US-ASCII characters. -/
private def ascii (cs : List Char) : List UInt8 := cs.map (fun c => c.toNat.toUInt8)

/-- The identifiers are the pools' names, padded. -/
example : OldPool.sprout.poolid = ascii ['S', 'p', 'r', 'o', 'u', 't'] ++ [0, 0] := by decide
example : OldPool.sapling.poolid = ascii ['S', 'a', 'p', 'l', 'i', 'n', 'g'] ++ [0] := by decide
example : OldPool.orchard.poolid = ascii ['O', 'r', 'c', 'h', 'a', 'r', 'd'] ++ [0] := by decide

/-- `Extract_ℙ`: a Pallas point's x-coordinate, and `0` for the identity. A nullifier of the
Ironwood pool is a value of this function. CompElliptic stores the identity as the pair
`(0, 0)`, so this is the point's first coordinate. -/
def extractP (P : SWPoint Pallas.curve) : PallasBaseField := P.x

section

variable (hashToField : List UInt8 → PallasBaseField)

/-- A pool's constant `ρ^exc`: steps 1 to 4 on the pool's identifier alone, with no
nullifier after it. -/
def rhoExc (pool : OldPool) : PallasBaseField :=
  Pallas.mapToTwistX (hashToField pool.poolid)

/-- `HashToTwist_x(pool^old, nf^old)`. Step 1 hashes the pool's identifier followed by the
nullifier. Steps 2 to 4 are `Pallas.mapToTwistX`. Step 5 substitutes the pool's constant
when the hash to the field gives `0`. -/
def hashToTwistX (pool : OldPool) (nf : List UInt8) : PallasBaseField :=
  let u := hashToField (pool.poolid ++ nf)
  if u = 0 then rhoExc hashToField pool else Pallas.mapToTwistX u

/-- The condition on a pool's constant: the hash to the field of the pool's identifier alone
is not `0`, so that the constant is itself a value of the map at a nonzero input. -/
def ConstantDefined (pool : OldPool) : Prop := hashToField pool.poolid ≠ 0

/-! ## Breaks

A break is data, and a structure below is not a claim that its data cannot exist. Messages
are unbounded and the field is finite, so each structure has inhabitants for every
`hashToField`. What an argument assumes is that an adversary cannot compute one.

The security sketch models the hash to the field as a random oracle. Let `p` be the size
of the field, and consider an adversary that makes `q` queries to the oracle. The docstrings
of the three terminal breaks give the probability of each event for that adversary. The lift
of these bounds to a quantum adversary is not done. -/

/-- A collision in the hash to the twist, as data: two different inputs with one result. -/
structure HashToTwistCollision where
  pool₁ : OldPool
  nf₁ : List UInt8
  pool₂ : OldPool
  nf₂ : List UInt8
  ne : (pool₁, nf₁) ≠ (pool₂, nf₂)
  eq : hashToTwistX hashToField pool₁ nf₁ = hashToTwistX hashToField pool₂ nf₂

variable {hashToField} in
/-- The message that the hash to the field takes for a collision's first input. -/
def HashToTwistCollision.msg₁ (c : HashToTwistCollision hashToField) : List UInt8 :=
  c.pool₁.poolid ++ c.nf₁

variable {hashToField} in
/-- The message that the hash to the field takes for a collision's second input. -/
def HashToTwistCollision.msg₂ (c : HashToTwistCollision hashToField) : List UInt8 :=
  c.pool₂.poolid ++ c.nf₂

/-- Two messages with one hash to the field, as data. For a random oracle, the probability
that two of the `q` queries have the same answer is at most `q (q - 1) / (2 p)`. -/
structure FieldHashCollision where
  msg₁ : List UInt8
  msg₂ : List UInt8
  ne : msg₁ ≠ msg₂
  eq : hashToField msg₁ = hashToField msg₂

/-- A message that a spend hashes, whose hash to the field is `0`, as data. For a random
oracle, the probability that one of the `q` queries has the answer `0` is at most `q / p`. -/
structure ZeroPreimage where
  pool : OldPool
  nf : List UInt8
  eq : hashToField (pool.poolid ++ nf) = 0

/-- Two messages whose hashes to the field are different, and neither `0`, with one image
under the map to the twist, as data.

This is an event about the hash to the field, and not only a property of the map, because
both field elements are outputs of the hash. The map sends at most 24 field elements to one
value. That count is from the book's page on ρ, and is not proved here. So for a random
oracle, the probability that two of the `q` queries have different answers with one image is
at most `23 q (q - 1) / (2 p)`. -/
structure MapCollision where
  msg₁ : List UInt8
  msg₂ : List UInt8
  ne : hashToField msg₁ ≠ hashToField msg₂
  ne_zero₁ : hashToField msg₁ ≠ 0
  ne_zero₂ : hashToField msg₂ ≠ 0
  eq : Pallas.mapToTwistX (hashToField msg₁) = Pallas.mapToTwistX (hashToField msg₂)

end

end PQZcash.Vocabulary.HashToTwist

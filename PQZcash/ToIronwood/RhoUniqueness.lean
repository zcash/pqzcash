/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.ToIronwood.HashToTwist

/-!
# ρ-uniqueness across the statements

Faerie Gold needs two notes of the Ironwood pool with one ρ. An output's ρ comes from the
nullifier of an input of the same spend, in one of two ways. A spend in the Ironwood pool,
by an Action or the IronwoodJoinSplit, gives its output the input's nullifier itself, which
is `Extract_ℙ` of a point of Pallas. A spend by a ToIronwood statement gives the hash to the
twist of the old pool and the old nullifier. `RhoSource` records which.

Consensus keeps one nullifier set for each pool, so no two spends have the same `key`: the
nullifier for the Ironwood pool, or the old pool with its nullifier. This module shows that
two spends with different keys and one ρ compute a collision in the hash to the twist
(`collisionOfRhoEq`). There are three cases, as in the table of the book's page that
sketches the security argument:

* two spends in the Ironwood pool: their ρ values are their keys, so they differ;
* one of each kind: an `Extract_ℙ` value against a value of the hash to the twist, which
  differ by `extractP_ne_hashToTwistX`, with no assumption about the hash to the field;
* two ToIronwood spends: the collision.

`HashToTwistCollision.classify` then says what a collision is in terms of the hash to the
field: two messages with one hash, a message whose hash is `0`, or two field elements with
one image under `Pallas.mapToTwistX`. All three are events about the hash to the field. In
the third, the two field elements are outputs of the hash that the map sends to one value.
The map sends at most 24 field elements to one value, by the count on the book's page.

No statement here assumes that a collision does not exist. One always exists, since the
messages are unbounded and the field is finite. An argument that uses these reductions
bounds the probability that an adversary computes one, and
`PQZcash/Vocabulary/HashToTwist.lean` gives the bound for each event.

This follows the convention of the Ironwood formalization: a violation computes a break, as
data, and no probability or hardness assumption appears here.
-/

@[expose] public section

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Curves.Pasta

namespace PQZcash.ToIronwood
open PQZcash.Vocabulary.HashToTwist

/-- Where an output note of the Ironwood pool takes its ρ from. -/
inductive RhoSource where
  /-- A spend in the Ironwood pool: ρ is the spent note's nullifier, `Extract_ℙ` of a point. -/
  | ironwood (P : SWPoint Pallas.curve)
  /-- A spend by a ToIronwood statement: ρ is the hash to the twist of the old pool and the
  spent note's nullifier there. -/
  | old (pool : OldPool) (nf : List UInt8)

/-- What consensus keeps unique for a spend: its nullifier, in its pool's nullifier set. Two
points with one `Extract_ℙ` are one nullifier, so the key of a spend in the Ironwood pool is
the extracted value and not the point. -/
def RhoSource.key : RhoSource → PallasBaseField ⊕ (OldPool × List UInt8)
  | .ironwood P => .inl (extractP P)
  | .old pool nf => .inr (pool, nf)

section

variable (hashToField : List UInt8 → PallasBaseField)

/-- The ρ of the output. -/
def RhoSource.rho : RhoSource → PallasBaseField
  | .ironwood P => extractP P
  | .old pool nf => hashToTwistX hashToField pool nf

variable {hashToField}

/-- **Two spends with different keys and one ρ compute a collision in the hash to the
twist.** Every pool's constant is assumed to be defined. -/
def collisionOfRhoEq (hconst : ∀ pool, ConstantDefined hashToField pool)
    {s₁ s₂ : RhoSource} (hne : s₁.key ≠ s₂.key)
    (heq : s₁.rho hashToField = s₂.rho hashToField)
  : HashToTwistCollision hashToField :=
  match s₁, s₂, hne, heq with
  | .ironwood _, .ironwood _, hne, heq => absurd (congrArg Sum.inl heq) hne
  | .ironwood P, .old pool nf, _, heq => absurd heq (extractP_ne_hashToTwistX (hconst pool) nf P)
  | .old pool nf, .ironwood P, _, heq =>
      absurd heq.symm (extractP_ne_hashToTwistX (hconst pool) nf P)
  | .old pool₁ nf₁, .old pool₂ nf₂, hne, heq =>
      ⟨pool₁, nf₁, pool₂, nf₂, fun h => hne (congrArg Sum.inr h), heq⟩

/-- **What a collision in the hash to the twist is.** One of its two messages hashes to
`0`, or the two messages have one hash to the field, or their hashes are two different
nonzero field elements with one image under the map to the twist. -/
def _root_.PQZcash.Vocabulary.HashToTwist.HashToTwistCollision.classify
    (c : HashToTwistCollision hashToField)
  : FieldHashCollision hashToField ⊕' (ZeroPreimage hashToField ⊕' MapCollision hashToField) :=
  if h₁ : hashToField c.msg₁ = 0 then .inr (.inl ⟨c.pool₁, c.nf₁, h₁⟩)
  else if h₂ : hashToField c.msg₂ = 0 then .inr (.inl ⟨c.pool₂, c.nf₂, h₂⟩)
  else if hu : hashToField c.msg₁ = hashToField c.msg₂ then
    .inl ⟨c.msg₁, c.msg₂,
      fun h => c.ne (by obtain ⟨hp, hn⟩ := message_injective h; rw [hp, hn]), hu⟩
  else
    .inr (.inr ⟨c.msg₁, c.msg₂, hu, h₁, h₂, by
      have h := c.eq
      simp only [HashToTwistCollision.msg₁, HashToTwistCollision.msg₂] at h₁ h₂
      simpa [hashToTwistX, HashToTwistCollision.msg₁, HashToTwistCollision.msg₂, h₁, h₂]
        using h⟩)

end

end PQZcash.ToIronwood

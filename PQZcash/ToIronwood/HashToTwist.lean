/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.Vocabulary.HashToTwist

/-!
# The hash to the twist: ρ for an output of a ToIronwood statement

The SproutToIronwood, SaplingToIronwood, and OrchardToIronwood statements take an output's ρ
from the nullifier of the note that is spent, by
`ρ = HashToTwist_x(pool^old, nf^old)`. The book's page "ρ for the ToIronwood statements'
outputs" defines it in five steps. The definition is in `PQZcash/Vocabulary/HashToTwist.lean`.
This module has its first claim: ρ is not a nullifier of the Ironwood pool.

A nullifier of the Ironwood pool is `Extract_ℙ` of a point of Pallas: the point's
x-coordinate, or `0` for the identity. So the claim is that ρ is not the x-coordinate of
any Pallas point, and is not `0` (`extractP_ne_hashToTwistX`). It needs no assumption about the hash
to the field, which is a parameter here, beyond one condition on each pool's constant.

## What is taken from CompElliptic

Steps 2 to 4 are a map on field elements with nothing of this protocol in it:
`Pallas.mapToTwistX`, the x-coordinate of the simplified SWU candidate that the group hash
does not take, carried across the isogeny from iso-Pallas. CompElliptic proves that for
every `u ≠ 0` its value is not the x-coordinate of any element of Pallas's group, and is
not `0` (`Pallas.x_ne_mapToTwistX`).

## What is a parameter or a hypothesis

* The hash to the field of step 1, `hashToField`. The page takes it to be the
  specification's `hash_to_field_XMD:BLAKE2b`, first element, with the domain separator
  `“z.cash:ZIP-XXXX-rho”`. Nothing here depends on which function it is.
* That the hash to the field of a pool's identifier alone is not `0`
  (`ConstantDefined`). The page requires this of each of the three constants. It can be
  checked only when the ZIP's number fixes the domain separator.
-/

@[expose] public section

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Curves.Pasta

namespace PQZcash.ToIronwood
open PQZcash.Vocabulary.HashToTwist

/-- Every pool's identifier is 8 bytes. -/
theorem poolid_length (pool : OldPool) : pool.poolid.length = 8 := by
  cases pool <;> rfl

/-- Distinct pools have distinct identifiers, so one message is not another pool's. -/
theorem poolid_injective : Function.Injective OldPool.poolid := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **The message determines the pool and the nullifier.** The identifiers all have 8
bytes, so the message of step 1 splits in one way only. Two outputs with different pools or
different nullifiers therefore give different inputs to the hash to the field. -/
theorem message_injective {pool pool' : OldPool} {nf nf' : List UInt8}
    (h : pool.poolid ++ nf = pool'.poolid ++ nf')
  : pool = pool' ∧ nf = nf' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [poolid_length pool, poolid_length pool'])
  exact ⟨poolid_injective h1, h2⟩

section

variable (hashToField : List UInt8 → PallasBaseField)

variable {hashToField}

/-- **ρ is not a nullifier of the Ironwood pool.** For a pool whose constant is defined, and
every nullifier, `HashToTwist_x` is not `Extract_ℙ` of any element of Pallas's group. It is
not the x-coordinate of any Pallas point, and it is not `0`. This holds for every hash to the
field. -/
theorem extractP_ne_hashToTwistX {pool : OldPool} (hconst : ConstantDefined hashToField pool)
    (nf : List UInt8) (P : SWPoint Pallas.curve)
  : extractP P ≠ hashToTwistX hashToField pool nf := by
  unfold hashToTwistX extractP
  by_cases hu : hashToField (pool.poolid ++ nf) = 0
  · simpa [hu, rhoExc] using Pallas.x_ne_mapToTwistX hconst P
  · simpa [hu] using Pallas.x_ne_mapToTwistX hu P

end

end PQZcash.ToIronwood

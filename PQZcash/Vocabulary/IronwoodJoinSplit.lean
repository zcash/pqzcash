/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.Statements.IronwoodJoinSplit

/-!
# Notes of the Ironwood pool, and the breaks of the IronwoodJoinSplit's arguments

A note as a commitment opens to it, an entry of the pool's tree, and the breaks that the
arguments about the IronwoodJoinSplit statement compute. The reductions that produce the
breaks are in `PQZcash/Ledger/IronwoodJoinSplit.lean`.
-/

@[expose] public section

namespace PQZcash.Vocabulary.IronwoodJoinSplit
open PQZcash.Statements PQZcash.Vocabulary.RehashedTree
open Orchard.Spec Halo2.Gadgets Halo2.Gadgets.Pasta Halo2.Gadgets.Ecc

variable (params : JoinSplitParams)

/-- An Ironwood note, as a commitment opens to it.

The value and the randomness have their ranges as types. A commitment takes 64 bits of the
value, and takes the randomness as a scalar. With unbounded fields, a note and the same note
with `2^64` added to its value would be two notes with one commitment, and `NoteCommitBreak`
would hold for them. -/
structure Note where
  /-- `g_d`. -/
  gd : Point
  /-- `pk_d`. -/
  pkd : Point
  /-- `v`. -/
  v : Fin (2^64)
  /-- `ρ`. -/
  rho : Fp
  /-- `ψ`. -/
  psi : Fp
  /-- `rcm`, as an integer below the order of the group. -/
  rcm : Fin q
deriving DecidableEq

/-- The x-coordinate of a note's commitment, if the commitment is not `⊥`. -/
def Note.cmx (n : Note) : Option Fp :=
  (noteCommit params.toParams n.rcm.val n.gd n.pkd n.v.val n.rho n.psi).map extract

/-- An entry of the pool's tree: a note, with the x-coordinate of its commitment. -/
structure Entry where
  /-- The note. -/
  note : Note
  /-- The x-coordinate of its commitment. -/
  cmx : Fp
  /-- The note's commitment has that x-coordinate. -/
  opens : note.cmx params = some cmx

/-! ## Breaks -/

/-- A collision in the hash of a leaf: two different inputs at one position with one
output.

This is a terminal break, under the same model as `RehashedTree.NodeCollision` and with the
same bound. -/
structure LeafCollision where
  /-- The position of the two leaves. -/
  pos : ℕ
  /-- The commitment x-coordinate of the first. -/
  cmx : Fp
  /-- The `ρ` of the first. -/
  rho : Fp
  /-- The commitment x-coordinate of the second. -/
  cmx' : Fp
  /-- The `ρ` of the second. -/
  rho' : Fp
  /-- The inputs differ. -/
  ne : cmx ≠ cmx' ∨ rho ≠ rho'
  /-- The outputs are equal. -/
  eq : params.rehashLeaf pos cmx rho = params.rehashLeaf pos cmx' rho'

/-- Two different notes with one commitment x-coordinate.

This is an intermediate break, and not a terminal one. An adversary who can find discrete
logarithms computes two such notes when the randomness is free. What makes that hard is that
a statement derives a note's randomness by hashing the note. This structure does not record
how either note's randomness was derived, and the reduction that uses the derivation is not
made here. -/
structure NoteCommitBreak where
  /-- The first note. -/
  note : Note
  /-- The second note. -/
  note' : Note
  /-- The x-coordinate of both commitments. -/
  cmx : Fp
  /-- The notes differ. -/
  ne : note ≠ note'
  /-- The first note's commitment has that x-coordinate. -/
  opens : note.cmx params = some cmx
  /-- The second note's commitment has that x-coordinate. -/
  opens' : note'.cmx params = some cmx

/-- A pinning break: what a spend computes when it is not pinned. -/
inductive PinBreak where
  /-- A collision in the hash of a node of the tree. -/
  | node (c : NodeCollision params.rehashNode)
  /-- A collision in the hash of a leaf. -/
  | leaf (c : LeafCollision params)
  /-- Two different notes with one commitment x-coordinate. -/
  | noteCommit (c : NoteCommitBreak params)

/-- A set of keys as the statement derives it from a spending key, with the incoming viewing
key that the commitment to the keys gives. `rivk` is `rivk_ext` or `rivk_int`. -/
structure DerivedKeys where
  /-- `sk`. -/
  sk : Vector Bool 256
  /-- `rivk`. -/
  rivk : ℕ
  /-- `ak`. -/
  ak : Fp
  /-- `nk`. -/
  nk : Fp
  /-- `ivk`. -/
  ivk : Fp
  /-- `ak = Extract_ℙ([H^ask(sk)] 𝒢^Orchard)`. -/
  ak_eq : ak = extract (hAsk params sk.toList • params.spendAuthG)
  /-- `nk = H^nk(sk)`. -/
  nk_eq : nk = hNk params sk.toList
  /-- `rivk` is `H^rivk_legacy(sk)`, or `H^rivk_int` of that, `ak`, and `nk`. -/
  rivk_eq : rivk = hRivkLegacy params sk.toList
    ∨ rivk = hRivkInt params (hRivkLegacy params sk.toList) ak nk
  /-- `ivk` is the commitment to the keys. -/
  commits : commitIvk params.toParams rivk ak nk = some ivk
  /-- `ivk ≠ 0`. -/
  ivk_ne : ivk ≠ 0

/-- Two sets of keys for one address, with different nullifier keys, each derived from a
spending key as the statement derives it.

The derivations are part of the break. Without them, an adversary who can find discrete
logarithms computes two openings of one commitment to an incoming viewing key, and they
would be a break. With them, the two sets of keys are what ZIP 2005's key-binding theorem
is about. The reduction from this break to a collision of a random oracle is not made here. -/
structure KeyBindingBreak where
  /-- The address's `g_d`. -/
  gd : Point
  /-- `g_d` is not the identity. -/
  gd_ne : gd ≠ 0
  /-- The first set of keys. -/
  keys : DerivedKeys params
  /-- The second set of keys. -/
  keys' : DerivedKeys params
  /-- The two incoming viewing keys give one `pk_d`. -/
  same : keys.ivk.val • gd = keys'.ivk.val • gd
  /-- The nullifier keys differ. -/
  ne : keys.nk ≠ keys'.nk

end PQZcash.Vocabulary.IronwoodJoinSplit

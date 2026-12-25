/-
Copyright (c) 2026 Zcash Protocol Developers.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.Statements.IronwoodJoinSplit

/-!
# Notes of the Ironwood pool, and the breaks of the IronwoodJoinSplit's arguments

A note as a commitment opens to it, ZIP 2005's note tuple, a note created in the pool, and
the breaks that the arguments about the IronwoodJoinSplit statement compute. The reductions
that produce the breaks are in `PQZcash/Ledger/IronwoodJoinSplit.lean`.

## Notes and note tuples

A `Note` is what a note commitment opens to: `g_d`, `pk_d`, the value, `ρ`, `ψ`, and the
randomness. It is the protocol specification's note, with `g_d` where that has the
diversifier. It is the object that the arguments of both eras have in common.

A `NoteTuple` is ZIP 2005's note tuple: the input of the hash `H^rcm`. It has an `rseed`
where a note has its randomness. A tuple gives a note, by `NoteTuple.note`: `ψ` and the
randomness are hashes of the tuple, as the statements of the interim protocol derive them.
A note's randomness may instead be free. The witness of a statement that leaves it free
holds a note and no tuple.

Each is the input of what binds in its era. Before a quantum adversary the commitment binds,
and its input is a note. After, the commitment does not bind and the hash does, and the
hash's input is a tuple. Forgetting the tuple leaves the note. That is the bridge from an
argument about tuples to zcash/ironwood's argument, which is about notes. What zcash/ironwood
calls a note tuple is a `Note` here, since its own type for a note leaves the randomness out.

## What a created note is

A *created note* is what the witness of a description holds for one of its outputs, with the
x-coordinate of that output's commitment. The commitment is public. The witness is the
description's annotation.

The pool has two trees over the list of its created notes, in the order of the outputs. A
leaf of the original tree is the commitment's x-coordinate. A leaf of the rehashed tree is a
hash of the position, that x-coordinate, and the note's `ρ`. A spend by an Action opens the
first, and a spend by the IronwoodJoinSplit opens the second. So a created note is common to
both trees, and each tree's leaf is a function of the created note and its position.

Consensus computes both trees from public data: a note's `ρ` is the nullifier that the
creating description reveals, or a hash of one. Here a leaf's `ρ` is read from the created
note. That it is the public value is a condition of each statement that creates a note.

## Why that is well defined

A created note is defined by the annotation, and not by the commitment. A commitment may have
other openings, and an adversary who can find discrete logarithms can compute them. None of
them is the created note. For an annotated ledger the term is well defined: each output
belongs to one description, and that description has one witness. It is not a function of the
public ledger.

What gives an annotation its meaning is the knowledge-soundness extractor of the proof system of
the description's statement. The annotation is what that extractor returns from the prover's
run. Which statements are accepted depends on the block height (`PQZcash/Ledger/Model.lean`,
"Statements, proof systems, and statement lifetimes"). So what a witness holds for an output
depends on when the output was made, and `Creation` has a case for each.

* **Before the interim protocol**, an Action creates a note (`Creation.action`). The Action
  statement leaves the note's randomness free. So its witness holds the note, and does not
  hold anything that the randomness is derived from. The extractor is Halo 2's, in the
  algebraic group model (AGM), and that note is what it returns. It is assumed that no
  adversary can find discrete logarithms while Actions are accepted. So if another opening
  of the same commitment can be computed from the prover's run, the two give a
  discrete-logarithm relation in the AGM, which is zcash/ironwood's argument.
* **Under the interim protocol**, an IronwoodJoinSplit creates a note (`Creation.interim`).
  That statement derives the note's `ψ` and randomness by hashing. So the witness holds a
  note tuple, and the note is the one that the tuple gives.

An annotation does not change after its description is accepted. What a later adversary
computes for an earlier commitment is in the witness of a later description: it is the note
that a spend opens the commitment to.

## Why a created note records how it was made

The argument about a spend needs it. Take a spend by the IronwoodJoinSplit that opens a
created note's commitment to another note. That is a `NoteCommitBreak`. An adversary who can
find discrete logarithms computes a second note for any commitment, with randomness of its
choice. So two notes with one commitment are not a break for that adversary. What the spend
adds is its tuple: the randomness of the spend's note is `H^rcm` of the tuple.

How that is expected to bound the break depends on how the created note was made, and on when
the spend's tuple was first hashed. No reduction from the break is made here. With `H^rcm` as
a random oracle, there are three cases.

* **The created note was made under the interim protocol.** Then it has a tuple too. The two
  tuples differ, and their hashes satisfy an equation that the two notes fix. That is an
  event of the kind of a collision. It needs the created note's tuple: an adversary who could
  make a commitment for one note with free randomness could then spend another.
* **It was made by an Action, and the spend's tuple was first hashed after that.** Then the
  hash has to equal a value that the commitment and the spend's note fix. That is an event of
  the kind of a preimage, and it is the case that ZIP 2005 bounds.
* **It was made by an Action, and the spend's tuple was hashed before that.** Then two notes
  for one commitment are computed from the adversary's run up to the Action: the created
  note, which Halo 2's extractor returns, and the note of the spend's tuple, which is among
  the queries to the hash by then. Forgetting the tuple, that is zcash/ironwood's break of
  the note commitment, which gives a discrete-logarithm relation in the AGM.

So a spend under the interim protocol needs the arguments of both eras. Which one applies
depends on how the created note was made, which is what a created note records.

## A note that an Action spent

An `ActionSpend` is what the witness of an Action holds for its spend, as far as the arguments
here use it: the position, the note, the nullifier, and the keys `ak`, `nk`, and `rivk`, with
the conditions of the Action statement that tie them together. It is an annotation, as a
created note is.

A note that an Action spent can be spent again by the IronwoodJoinSplit only with another
nullifier. The two spends have one note, so their nullifiers differ only if their nullifier
keys differ. Then there are two sets of keys for the note's address. The Action's keys are tied
to the address by a commitment, and the Action statement leaves them free otherwise. The
IronwoodJoinSplit's keys are derived from a spending key. That is an `ActionKeyBindingBreak`.

An adversary who can find discrete logarithms computes keys that meet the Action's condition for
any address. So this is a break only because the Action's keys are those of an Action's witness,
from while discrete logarithms were hard. The expectation is that the arguments of both eras
bound it, as for a `NoteCommitBreak`. If the spending key was first hashed after the Action, the
derived keys have to hit an address that is already fixed, which is the case that ZIP 2005's key
binding is about. If it was hashed before, the Action's keys are a second opening of a
commitment, computed while discrete logarithms were hard, which is zcash/ironwood's case. That
needs proof, and no reduction from the break is made here.
-/

@[expose] public section

namespace PQZcash.Vocabulary.IronwoodJoinSplit
open PQZcash.Statements.IronwoodJoinSplit PQZcash.Vocabulary.RehashedTree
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

/-- A scalar that the statement derives by `ToScalar^Orchard` is below the order of the
group. -/
theorem prfExpandScalar_lt (key t : List Bool) : prfExpandScalar params key t < q :=
  Nat.mod_lt _ (by decide)

/-- ZIP 2005's note tuple, `(rseed, noterepr)`: the input of `H^rcm`. `ψ` is computed. In
every statement that derives a note, `noterepr` has `ψ = H^ψ_rseed(ρ)`, which is
`NoteTuple.psi`. -/
structure NoteTuple where
  /-- `rseed`. -/
  rseed : Vector Bool 256
  /-- `g_d`. -/
  gd : Point
  /-- `pk_d`. -/
  pkd : Point
  /-- `v`. -/
  v : Fin (2^64)
  /-- `ρ`. -/
  rho : Fp

/-- `ψ = H^ψ_rseed(ρ)`, of the byte sequence of `ρ`. -/
def NoteTuple.psi (t : NoteTuple) : Fp := hPsi params t.rseed.toList (i2lebsp 256 t.rho.val)

/-- `rcm = H^rcm_rseed(noterepr)`, as an integer. -/
def NoteTuple.rcm (t : NoteTuple) : ℕ :=
  hRcm params t.rseed.toList
    (noteRepr t.gd t.pkd t.v.val (i2lebsp 256 t.rho.val) (t.psi params))

/-- The note that a tuple gives: the tuple without its `rseed`, with the `ψ` and the
randomness that the statement derives from it. This forgets the tuple, and it is the bridge
to an argument about notes. -/
def NoteTuple.note (t : NoteTuple) : Note where
  gd := t.gd
  pkd := t.pkd
  v := t.v
  rho := t.rho
  psi := t.psi params
  rcm := ⟨t.rcm params, prfExpandScalar_lt params _ _⟩

/-- How a note was created: what the witness of the creating description holds for it. The
cases are the two kinds of statement that create notes in the pool, and the module's
docstring says why a created note records which. -/
inductive Creation where
  /-- By an Action, before the interim protocol. The witness holds the note, with randomness
  that the statement leaves free. -/
  | action (note : Note)
  /-- By a statement of the interim protocol. The witness holds a note tuple. -/
  | interim (tuple : NoteTuple)

/-- The note that was created. -/
def Creation.note : Creation → Note
  | .action note => note
  | .interim tuple => tuple.note params

/-- A created note: what the witness of a description holds for one of its outputs, with the
x-coordinate of the output's commitment.

It holds how the note was created, and so the note. The note is what a spend is compared
with. How it was created decides which argument is expected to bound a spend of another note
with the same commitment. The module's docstring says what a witness's contents are based on,
why the term is well defined, and why the creation is recorded. -/
structure CreatedNote where
  /-- How the note was created. -/
  creation : Creation
  /-- The x-coordinate of the note's commitment, which is public. -/
  cmx : Fp
  /-- The note's commitment has that x-coordinate. -/
  opens : (creation.note params).cmx params = some cmx

variable {params} in
/-- The note of a created note. -/
def CreatedNote.note (c : CreatedNote params) : Note := c.creation.note params

/-! ## Breaks -/

/-- A collision in the hash of a leaf: two different inputs at one position with one
output.

This is a terminal break, under the same model as `RehashedTree.NodeCollision` and with the
same bound. -/
structure LeafCollision where
  /-- The position of the two leaves. -/
  pos : ℕ
  /-- The commitment x-coordinate of the first. -/
  cmx₁ : Fp
  /-- The `ρ` of the first. -/
  rho₁ : Fp
  /-- The commitment x-coordinate of the second. -/
  cmx₂ : Fp
  /-- The `ρ` of the second. -/
  rho₂ : Fp
  /-- The inputs differ. -/
  ne : (cmx₁, rho₁) ≠ (cmx₂, rho₂)
  /-- The outputs are equal. -/
  eq : params.rehashLeaf pos cmx₁ rho₁ = params.rehashLeaf pos cmx₂ rho₂

/-- A created note and the note tuple of a spend, which give two different notes with one
`ρ` and one commitment x-coordinate.

Forgetting the tuple, and how the note was created, leaves two different notes with one
commitment x-coordinate: `created.note` and `spend.note`. That is zcash/ironwood's break.

This is an intermediate break. What is expected to bound it depends on how the created note
was made, and "Why a created note records how it was made" in the module's docstring has the
cases. No reduction from it is made here. -/
structure NoteCommitBreak where
  /-- The created note. -/
  created : CreatedNote params
  /-- The tuple of the spend's note. -/
  spend : NoteTuple
  /-- The two notes have one `ρ`, since the rehashed leaf holds `ρ`. -/
  rho_eq : created.note.rho = spend.rho
  /-- The notes differ. -/
  ne : created.note ≠ spend.note params
  /-- The spend's note's commitment has the x-coordinate of the created note's. -/
  opens : (spend.note params).cmx params = some created.cmx

/-- A pinning break: what a spend computes when it is not pinned. -/
inductive PinBreak where
  /-- A collision in the hash of a node of the tree. -/
  | node (c : NodeCollision params.rehashNode)
  /-- A collision in the hash of a leaf. -/
  | leaf (c : LeafCollision params)
  /-- A created note and a spend's tuple, which give two notes with one commitment
  x-coordinate. -/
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

The derivations are part of the break. Without those derivations, an adversary who can find
discrete logarithms computes two openings of one commitment to an incoming viewing key, and they
would be a break. With the derivations, the two sets of keys are what ZIP 2005's key-binding
theorem is about. The reduction from this break to a collision of a random oracle is not made
here. -/
structure KeyBindingBreak where
  /-- The address's `g_d`. -/
  gd : Point
  /-- `g_d` is not the identity. -/
  gd_ne : gd ≠ 0
  /-- The first set of keys. -/
  keys₁ : DerivedKeys params
  /-- The second set of keys. -/
  keys₂ : DerivedKeys params
  /-- The two incoming viewing keys give one `pk_d`. -/
  same : keys₁.ivk.val • gd = keys₂.ivk.val • gd
  /-- The nullifier keys differ. -/
  ne : keys₁.nk ≠ keys₂.nk

/-! ## An Action's spend -/

/-- A spend that an Action made from the pool, as the Action's witness had it: the position,
the note, the nullifier, and the keys, with three conditions of the Action statement on them.
It is an annotation, taken as given. The conditions are those of § 4.18.4 ‘Action Statement
(Orchard)’ of the protocol specification, with `ak` for `Extract_ℙ(ak^ℙ)`. -/
structure ActionSpend where
  /-- The position that the witness gives for the note. -/
  pos : ℕ
  /-- The note. -/
  note : Note
  /-- The nullifier that the Action reveals. -/
  nf : Fp
  /-- `ak`. -/
  ak : Fp
  /-- `nk`. -/
  nk : Fp
  /-- `rivk`. -/
  rivk : ℕ
  /-- `cm^old`. -/
  cm : Point
  /-- Old note commitment integrity: the note's commitment is `cm^old`, or `⊥`. -/
  commitment : ∀ c, noteCommit params.toParams note.rcm.val note.gd note.pkd note.v.val
    note.rho note.psi = some c → c = cm
  /-- Nullifier integrity: `nf^old = DeriveNullifier_nk(ρ^old, ψ^old, cm^old)`. -/
  nullifier : nf = deriveNullifier params.toParams nk note.rho note.psi cm
  /-- Diversified address integrity: `ivk = ⊥`, or `pk_d = [ivk] g_d`, where `ivk` is the
  commitment to `ak` and `nk` under `rivk`. -/
  address : ∀ ivk, commitIvk params.toParams rivk ak nk = some ivk → note.pkd = ivk.val • note.gd

/-- An Action's keys and a set of keys derived from a spending key, for one address, with
different nullifier keys.

The Action's keys are those of an `ActionSpend`, with the Action statement's condition that
ties them to the address. An adversary who can find discrete logarithms computes such keys for
any address, so the structure by itself is not a break. It is one for keys that an Action's
witness held while discrete logarithms were hard.

This is an intermediate break. "A note that an Action spent" in the module's docstring says
what is expected to bound it. No reduction from it is made here. -/
structure ActionKeyBindingBreak where
  /-- The address's `g_d`. -/
  gd : Point
  /-- `g_d` is not the identity. -/
  gd_ne : gd ≠ 0
  /-- The address's `pk_d`. -/
  pkd : Point
  /-- The Action's `ak`. -/
  ak : Fp
  /-- The Action's `nk`. -/
  nk : Fp
  /-- The Action's `rivk`. -/
  rivk : ℕ
  /-- The Action statement's condition on its keys: their commitment is `⊥`, or it is an
  incoming viewing key that takes `g_d` to `pk_d`. -/
  address : ∀ ivk, commitIvk params.toParams rivk ak nk = some ivk → pkd = ivk.val • gd
  /-- The keys derived from a spending key. -/
  derived : DerivedKeys params
  /-- The derived incoming viewing key takes `g_d` to `pk_d`. -/
  derived_pkd : pkd = derived.ivk.val • gd
  /-- The nullifier keys differ. -/
  ne : nk ≠ derived.nk

end PQZcash.Vocabulary.IronwoodJoinSplit

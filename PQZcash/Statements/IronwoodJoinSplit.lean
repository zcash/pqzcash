/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import Orchard.Spec.Action
public import PQZcash.Vocabulary.RehashedTree

/-!
# The IronwoodJoinSplit statement

The IronwoodJoinSplit statement, as "The statement" of
<https://github.com/zcash/pqzcash/blob/main/ragu-pcs/statement-ironwood-joinsplit.md>
gives it, with the functions that it takes from ZIP 2005.

This file is meant to be read against that page. It does not depend on any circuit,
and nothing here is proved.

Naming follows the page, with `Old` and `New` for the `old` and `new` superscripts.
A `Fin 2` indexes inputs and outputs from zero, as the page does.

## Where this file comes from

It is an adaptation of Jack Grigg's statement of the same name, which is written for the
Orchard Lean package and is not yet published there. It is kept here so that the security
arguments have a statement to consume, and is to be replaced by an import of his. Three things
differ from his version:

* `PRF^expand` is a parameter. His version defines it as BLAKE2b-512 under a
  personalization, from a specification of BLAKE2b in the halo2 Lean library that the
  revision required here does not have.
* The public value is `ironwoodPoolBalance`, the page's $v^{IronwoodPoolBalance}$. His
  version has `vNet`, as the page had.
* The hashes of the rehashed tree take a position, as the page on the commitment tree
  has them, and a node has a left child and an optional right child. His version has a
  node hash of a level and two children. The root of a path is `Vocabulary.RehashedTree.pathRoot`,
  which the arguments about the tree are written for.

## What comes from the Action statement

The statement shares its curve, its commitments, and its nullifier with the Action
statement, and they are the definitions of `Orchard/Spec/Action.lean`: `Params`,
`reprP`, `PointStar`, `noteCommit`, `commitIvk`, and `deriveNullifier`.

## Byte sequences

A byte sequence is the sequence of its bits, eight to a byte, the least significant
bit of each byte first. `LEBS2OSP` and `I2LEOSP` are then the identity and `I2LEBSP`,
and the concatenation of byte sequences is the concatenation of their bits.

## What is a parameter

The page leaves the hash of the rehashed tree open. It is not defined here, so it is
a parameter, as the fixed group elements of `Params` are. `PRF^expand` is a parameter
for the reason above.
-/

@[expose] public section

namespace PQZcash.Statements
open Orchard.Spec Halo2.Gadgets Halo2.Gadgets.Pasta Halo2.Gadgets.Ecc

/-! ## Parameters -/

/-- `MerkleRehash`, the type of the hashes of the rehashed commitment tree: a
256-bit hash, as the integer its bytes encode, least significant first. -/
abbrev MerkleRehash := Fin (2 ^ 256)

/-- `MerkleRehashDepth`, the depth of the rehashed commitment tree. -/
def merkleRehashDepth : ℕ := 32

/-- The parameters of the IronwoodJoinSplit statement: those of the Action statement, the
hash of the rehashed tree, and `PRF^expand`. -/
structure JoinSplitParams extends Params where
  /-- The hash of the leaf of a note in the rehashed tree, from the leaf's position and
  the note's `cm_x` and `ρ`. -/
  rehashLeaf : (pos : ℕ) → (cmx rho : Fp) → MerkleRehash
  /-- The hash of a node of the rehashed tree from its children. Level `0` is the level
  whose children are leaves, and `pos` is the position of the node's leftmost descendant
  leaf. The tree fills from the left, so a node always has a left child, and has a right
  child or none. A node with no children is not in the tree. -/
  rehashNode : (level pos : ℕ) → (left : MerkleRehash) → (right : Option MerkleRehash) →
    MerkleRehash
  /-- `LEOS2IP_512(PRF^expand_key(t))` (protocol specification, § 5.4.2), of a key and an
  input given as byte sequences. -/
  prfExpand : (key t : List Bool) → ℕ

variable (params : JoinSplitParams)

/-! ## The functions of ZIP 2005 -/

/-- The byte sequence of one byte. -/
def byte (b : ℕ) : List Bool := i2lebsp 8 b

/-- `ToScalar^Orchard(PRF^expand_key(t))`, as an integer. -/
def prfExpandScalar (key t : List Bool) : ℕ := params.prfExpand key t % q

/-- `ToBase^Orchard(PRF^expand_key(t))`. -/
def prfExpandBase (key t : List Bool) : Fp := (params.prfExpand key t : Fp)

/-- `H^ask(sk)`. -/
def hAsk (sk : List Bool) : ℕ := prfExpandScalar params sk (byte 0x06)

/-- `H^nk(sk)`. -/
def hNk (sk : List Bool) : Fp := prfExpandBase params sk (byte 0x07)

/-- `H^rivk_legacy(sk)`. -/
def hRivkLegacy (sk : List Bool) : ℕ := prfExpandScalar params sk (byte 0x08)

/-- `H^rivk_int_{rivk_ext}(ak, nk)`. -/
def hRivkInt (rivkExt : ℕ) (ak nk : Fp) : ℕ :=
  prfExpandScalar params (i2lebsp 256 rivkExt)
    (byte 0x83 ++ i2lebsp 256 ak.val ++ i2lebsp 256 nk.val)

/-- `H^{ψ,Orchard}_rseed(ρ)`, of the byte sequence of `ρ`. -/
def hPsi (rseed rho : List Bool) : Fp := prfExpandBase params rseed (byte 0x09 ++ rho)

/-- `noterepr`, as the byte sequence that `H^{rcm,Orchard}` hashes: `g_d`, `pk_d`,
`v`, the byte sequence of `ρ`, and `ψ`. -/
def noteRepr (gd pkd : Point) (v : ℕ) (rho : List Bool) (psi : Fp) : List Bool :=
  reprP gd ++ reprP pkd ++ i2lebsp 64 v ++ rho ++ i2lebsp 256 psi.val

/-- `H^{rcm,Orchard}_rseed(noterepr)`: the note commitment randomness of a note whose
plaintext has the lead byte `0x03`. -/
def hRcm (rseed noterepr : List Bool) : ℕ :=
  prfExpandScalar params rseed (byte 0x0B ++ noterepr)

/-! ## The rehashed commitment tree -/

/-- The root of the path of depth `MerkleRehashDepth` from a leaf at a position, if the path
is one. An entry of the path is the sibling at that level, or `none` where there is no
sibling: the node on the path is then a left child with no right sibling. -/
def rehashedRoot (path : Vector (Option MerkleRehash) 32) (pos : ℕ) (leaf : MerkleRehash) :
    Option MerkleRehash :=
  Vocabulary.RehashedTree.pathRoot params.rehashNode (fun level => path[level]?.join) pos leaf 32

/-! ## Inputs -/

/-- The primary input. -/
structure JoinSplitPrimaryInput where
  /-- `rt^rehashed`. -/
  rtRehashed : MerkleRehash
  /-- `nf^old`. -/
  nfOld : Vector Fp 2
  /-- `cm^new_x`. -/
  cmxNew : Vector Fp 2
  /-- `v^IronwoodPoolBalance`: the net value that leaves the Ironwood pool. -/
  ironwoodPoolBalance : { v : ℤ // -2 ^ 63 ≤ v ∧ v < 2 ^ 63 }
  /-- `SigHash`. -/
  sigHash : Fin (2 ^ 256)

/-- The auxiliary input. -/
structure JoinSplitAuxiliaryInput where
  /-- `sk`. -/
  sk : Vector Bool 256
  /-- `path`. -/
  path : Vector (Vector (Option MerkleRehash) 32) 2
  /-- `pos`. -/
  pos : Vector (Fin (2 ^ 32)) 2
  /-- `internal`. -/
  internal : Vector Bool 2
  /-- `rseed^old`. -/
  rseedOld : Vector (Vector Bool 256) 2
  /-- `g_d^old`. -/
  gdOld : Vector PointStar 2
  /-- `v^old`. -/
  vOld : Vector (Fin (2 ^ 64)) 2
  /-- `ρ^old`. -/
  rhoOld : Vector Fp 2
  /-- `g_d^new`. -/
  gdNew : Vector PointStar 2
  /-- `pk_d^new`. -/
  pkdNew : Vector Point 2
  /-- `v^new`. -/
  vNew : Vector (Fin (2 ^ 64)) 2
  /-- `rseed^new`. -/
  rseedNew : Vector (Vector Bool 256) 2

/-! ## The values the conditions name

The conditions name some values with `let`. Those that are a function of the inputs
are the definitions below. A Sinsemilla commitment is not: it can be `⊥`, for which
the statement has no witness. `JoinSplitDerived` holds the values that depend on
one, and the conditions say what they are. -/

/-- The values that the conditions define from a commitment. -/
structure JoinSplitDerived where
  /-- `ak`. -/
  ak : Fp
  /-- `nk`. -/
  nk : Fp
  /-- `ivk_ext`. -/
  ivkExt : Fp
  /-- `ivk_int`. -/
  ivkInt : Fp
  /-- `cm^old`. -/
  cmOld : Vector Point 2

/-- `ak^ℙ`. -/
def akP (aux : JoinSplitAuxiliaryInput) : Point :=
  hAsk params aux.sk.toList • params.spendAuthG

/-- `rivk_ext`. -/
def rivkExt (aux : JoinSplitAuxiliaryInput) : ℕ := hRivkLegacy params aux.sk.toList

/-- `rivk_int`. -/
def rivkInt (aux : JoinSplitAuxiliaryInput) (d : JoinSplitDerived) : ℕ :=
  hRivkInt params (rivkExt params aux) d.ak d.nk

/-- `ivk_i`. -/
def ivk (aux : JoinSplitAuxiliaryInput) (d : JoinSplitDerived) (i : Fin 2) : Fp :=
  if aux.internal[i] then d.ivkInt else d.ivkExt

/-- The byte sequence of `ρ^old_i`, `I2LEOSP_256(ρ^old_i)`. -/
def rhoOldBytes (aux : JoinSplitAuxiliaryInput) (i : Fin 2) : List Bool :=
  i2lebsp 256 aux.rhoOld[i].val

/-- `pk_d^old_i`. -/
def pkdOld (aux : JoinSplitAuxiliaryInput) (d : JoinSplitDerived) (i : Fin 2) : Point :=
  (ivk aux d i).val • (aux.gdOld[i] : Point)

/-- `ψ^old_i`. -/
def psiOld (aux : JoinSplitAuxiliaryInput) (i : Fin 2) : Fp :=
  hPsi params aux.rseedOld[i].toList (rhoOldBytes aux i)

/-- `rcm^old_i`. -/
def rcmOld (aux : JoinSplitAuxiliaryInput) (d : JoinSplitDerived) (i : Fin 2) : ℕ :=
  hRcm params aux.rseedOld[i].toList
    (noteRepr aux.gdOld[i] (pkdOld aux d i) aux.vOld[i] (rhoOldBytes aux i)
      (psiOld params aux i))

/-- The byte sequence of `ρ^new_j`, where `ρ^new_j = nf^old_j`. -/
def rhoNewBytes (pub : JoinSplitPrimaryInput) (j : Fin 2) : List Bool :=
  i2lebsp 256 pub.nfOld[j].val

/-- `ψ^new_j`. -/
def psiNew (pub : JoinSplitPrimaryInput) (aux : JoinSplitAuxiliaryInput) (j : Fin 2) : Fp :=
  hPsi params aux.rseedNew[j].toList (rhoNewBytes pub j)

/-- `rcm^new_j`. -/
def rcmNew (pub : JoinSplitPrimaryInput) (aux : JoinSplitAuxiliaryInput) (j : Fin 2) : ℕ :=
  hRcm params aux.rseedNew[j].toList
    (noteRepr aux.gdNew[j] aux.pkdNew[j] aux.vNew[j] (rhoNewBytes pub j)
      (psiNew params pub aux j))

/-! ## The statement -/

/-- The conditions of the IronwoodJoinSplit statement on a primary and an auxiliary
input and on the values that they define, one field per condition, in the order the
page gives them. -/
structure JoinSplitConditions (pub : JoinSplitPrimaryInput) (aux : JoinSplitAuxiliaryInput)
    (d : JoinSplitDerived) : Prop where
  /-- `ak^ℙ ≠ 𝒪_ℙ`. -/
  spendValidatingKey : akP params aux ≠ 0
  /-- `ak = Extract_ℙ(ak^ℙ)`. -/
  ak : d.ak = extract (akP params aux)
  /-- `nk = H^nk(sk)`. -/
  nk : d.nk = hNk params aux.sk.toList
  /-- `ivk_ext = Commit^ivk_{rivk_ext}(ak, nk)`, which is not `⊥`. -/
  ivkExt : commitIvk params.toParams (rivkExt params aux) d.ak d.nk = some d.ivkExt
  /-- `ivk_int = Commit^ivk_{rivk_int}(ak, nk)`, which is not `⊥`. -/
  ivkInt : commitIvk params.toParams (rivkInt params aux d) d.ak d.nk = some d.ivkInt
  /-- `ivk_ext ≠ 0`. -/
  ivkExtNonzero : d.ivkExt ≠ 0
  /-- `ivk_int ≠ 0`. -/
  ivkIntNonzero : d.ivkInt ≠ 0
  /-- For each input, `cm^old_i = NoteCommit^Orchard_{rcm^old_i}(noterepr^old_i)`,
  which is not `⊥`. -/
  oldNoteCommitment : ∀ i : Fin 2,
    noteCommit params.toParams (rcmOld params aux d i) aux.gdOld[i] (pkdOld aux d i)
      aux.vOld[i] aux.rhoOld[i] (psiOld params aux i) = some d.cmOld[i]
  /-- For each input, `v^old_i = 0`, or `path_i` is a path from the leaf of
  `(Extract_ℙ(cm^old_i), ρ^old_i)` at position `pos_i` to `rt^rehashed`. -/
  merklePath : ∀ i : Fin 2,
    aux.vOld[i] = 0 ∨
      rehashedRoot params aux.path[i] aux.pos[i]
        (params.rehashLeaf aux.pos[i] (extract d.cmOld[i]) aux.rhoOld[i]) = some pub.rtRehashed
  /-- For each input, `nf^old_i = DeriveNullifier_nk(ρ^old_i, ψ^old_i, cm^old_i)`. -/
  nullifier : ∀ i : Fin 2,
    pub.nfOld[i] =
      deriveNullifier params.toParams d.nk aux.rhoOld[i] (psiOld params aux i) d.cmOld[i]
  /-- For each output, `cm^new_{x,j}` is `Extract_ℙ` of
  `NoteCommit^Orchard_{rcm^new_j}(noterepr^new_j)`, which is not `⊥`, where
  `ρ^new_j = nf^old_j`. -/
  newNoteCommitment : ∀ j : Fin 2,
    (noteCommit params.toParams (rcmNew params pub aux j) aux.gdNew[j] aux.pkdNew[j]
      aux.vNew[j] pub.nfOld[j] (psiNew params pub aux j)).map extract = some pub.cmxNew[j]
  /-- Balance, over the integers. -/
  balance :
    (aux.vOld[0] : ℤ) + (aux.vOld[1] : ℤ) =
      (pub.ironwoodPoolBalance : ℤ) + (aux.vNew[0] : ℤ) + (aux.vNew[1] : ℤ)

/-- The IronwoodJoinSplit statement: the values that the conditions define exist,
and the conditions hold of them. -/
def JoinSplitStatement (pub : JoinSplitPrimaryInput) (aux : JoinSplitAuxiliaryInput) : Prop :=
  ∃ d : JoinSplitDerived, JoinSplitConditions params pub aux d

end PQZcash.Statements

module

public import CompPoly.Data.Bytes.Vector
public import CompPoly.Fields.Binary.BF128Ghash.Bytes
public import PQZcash.Fields.Binary128
public import PQZcash.Hinoki.ZK.Blake2s
public import PQZcash.Oracle.Random

@[expose] public section

/-!
# Merkle trees over BLAKE2s

Hinoki commits to a table by its Merkle root. Each leaf is the hash of a column with a random
salt. A proof opens several columns of one table together, and adds only those digests that the
verifier cannot compute from the opened columns. This file has the hashes and the check of an
opening on the oracles of `Blake2s.lean`, as the Rust has them at `8fd5d966`
(`crates/hinoki/src/pcs/commitment.rs`). It follows `PQZcash/Hinoki/Merkle.lean`, which models
the tree of an older revision over BLAKE3 and which nothing under `PQZcash/Hinoki/ZK/` uses.

## The hashes

A node hashes its two children, 64 bytes, under the personalization `HinokiN1` (`hash_node`,
`:370-379`). A salted leaf hashes the 32-byte salt and then each field element of the column in 16
bytes, under `HinokiA1` (`hash_salted_leaf`, `hash_row`, `:386-400`). The digests, the salts
and the order of the bytes are those of the older tree; the hash function is not.

## The check

`Opening.verify` is the check that Hinoki makes. It hashes the opened columns and then climbs the
tree. At each height, `pairUp` finds the sibling of every node, among the nodes themselves or
in the proof, and `climb` hashes the pairs.

## What is not restated

Binding (`collisionOfOpenings`, `binding_prob_le` of `PQZcash/Hinoki/Merkle.lean`) concerns
soundness and is not restated over BLAKE2s. The zero-knowledge development uses `OpenedRow`
and `Opening` as the data of a published opening, and builds its trees with `merkleLevels` of
`Trees.lean`.
-/

namespace PQZcash.Hinoki.ZK.Merkle

open CompPoly PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## Nodes and hashes -/

/-- A node at some height of the tree: its position from the left, and its digest. -/
structure Node where
  /-- The position from the left, starting at 0. -/
  position : ℕ
  /-- The hash at this node. -/
  digest : Digest

/-- A node at the next height up, by its position and the digests of its children. -/
structure Parent where
  /-- The position from the left, starting at 0. -/
  position : ℕ
  /-- The digest of the child at position `2 * position`. -/
  left : Digest
  /-- The digest of the child at position `2 * position + 1`. -/
  right : Digest

/-- A column of the committed table (a row in the Rust) that a proof opens, with its position
and its salt. -/
structure OpenedRow where
  /-- The position of the column's leaf. -/
  position : ℕ
  /-- The field elements of the column, one for each lane. -/
  row : List F128
  /-- The salt, which is 32 bytes as a digest is. -/
  salt : Digest
  deriving DecidableEq

/-- What `hash_node` hashes: the two digests. -/
def Parent.bytes (p : Parent) : List UInt8 := p.left.toList ++ p.right.toList

/-- What `hash_salted_leaf` hashes: the salt, then each field element in 16 bytes. -/
def OpenedRow.bytes (r : OpenedRow) : List UInt8 := r.salt.toList ++ ByteCodec.encodeList r.row

/-- Hash a pair of children to get their parent as a node. -/
def Parent.hash (p : Parent) : Blake2sComp Node :=
  return ⟨p.position, ← ask (spec := blake2s) .merkleNode p.bytes⟩

/-- Hash an opened column to get a leaf as a node. -/
def OpenedRow.hash (r : OpenedRow) : Blake2sComp Node :=
  return ⟨r.position, ← ask (spec := blake2s) .merkleLeaf (.salted, r.bytes)⟩

/-- The node that `Parent.hash` gives against fixed functions. -/
def Parent.node (O : blake2s.Tables) (p : Parent) : Node := ⟨p.position, O .merkleNode p.bytes⟩

/-- The node that `OpenedRow.hash` gives against fixed functions. -/
def OpenedRow.node (O : blake2s.Tables) (r : OpenedRow) : Node :=
  ⟨r.position, O .merkleLeaf (.salted, r.bytes)⟩

/-- `Parent.hash` gives `Parent.node`. -/
@[simp] theorem Parent.runTables_hash (O : blake2s.Tables) (p : Parent) :
    p.hash.runTables O = p.node O := rfl

/-- `OpenedRow.hash` gives `OpenedRow.node`. -/
@[simp] theorem OpenedRow.runTables_hash (O : blake2s.Tables) (r : OpenedRow) :
    r.hash.runTables O = r.node O := rfl

/-- `Parent.hash` makes one query. -/
@[simp] theorem Parent.queries_hash (O : blake2s.Tables) (p : Parent) :
    p.hash.queries O = [⟨.merkleNode, p.bytes⟩] := rfl

/-- `OpenedRow.hash` makes one query. -/
@[simp] theorem OpenedRow.queries_hash (O : blake2s.Tables) (r : OpenedRow) :
    r.hash.queries O = [⟨.merkleLeaf, (.salted, r.bytes)⟩] := rfl

/-- The bytes of a pair of children determine both, because a digest has a fixed length. -/
theorem Parent.bytes_inj {p q : Parent} (h : p.bytes = q.bytes) :
    p.left = q.left ∧ p.right = q.right := by
  obtain ⟨hl, hr⟩ := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.mp hl, Vector.toList_inj.mp hr⟩

/-- The bytes of a column at a given position determine it. Columns of different lengths also
differ in their bytes. -/
theorem OpenedRow.bytes_inj {r s : OpenedRow} (hpos : r.position = s.position)
    (h : r.bytes = s.bytes) : r = s := by
  obtain ⟨p, row, salt⟩ := r
  obtain ⟨p', row', salt'⟩ := s
  obtain ⟨hsalt, hrow⟩ := List.append_inj h (by simp)
  simp only at hpos hsalt hrow
  have hlen : row.length = row'.length := by
    have := congrArg List.length hrow
    rw [ByteCodec.length_encodeList, ByteCodec.length_encodeList] at this
    exact Nat.eq_of_mul_eq_mul_right (by simp) this
  have hdecode := ByteCodec.decodeList_encodeList row
  rw [hrow, hlen, ByteCodec.decodeList_encodeList] at hdecode
  rw [hpos, Vector.toList_inj.mp hsalt, Option.some.inj hdecode]

/-! ## The check -/

/-- The parent of a node, given the digest of the node's sibling. A node at an even position is a
left child. -/
def Node.parent (n : Node) (sibling : Digest) : Parent :=
  if n.position % 2 = 0 then ⟨n.position / 2, n.digest, sibling⟩
  else ⟨n.position / 2, sibling, n.digest⟩

/-- One height of `climb`: pair every node with its sibling. The sibling is the next node if that is
at the position to the right, and the next digest in the proof if not. Returns the parents and the
rest of the proof, or `none` if the proof runs out. -/
def pairUp : List Node → List Digest → Option (List Parent × List Digest)
  | [], siblings => some ([], siblings)
  | [n], s :: siblings => some ([n.parent s], siblings)
  | [_], [] => none
  | n :: m :: nodes, siblings =>
    if n.position % 2 = 0 ∧ m.position = n.position + 1 then
      (pairUp nodes siblings).map fun (parents, rest) => (n.parent m.digest :: parents, rest)
    else match siblings with
      | [] => none
      | s :: siblings =>
        (pairUp (m :: nodes) siblings).map fun (parents, rest) => (n.parent s :: parents, rest)

/-- Climb the given number of levels. Returns the nodes at the top and the rest of the proof, or
`none` if the proof runs out. -/
def climb : ℕ → List Node → List Digest → Blake2sComp (Option (List Node × List Digest))
  | 0, nodes, siblings => return some (nodes, siblings)
  | height + 1, nodes, siblings =>
    match pairUp nodes siblings with
    | none => return none
    | some (parents, siblings) => do climb height (← parents.mapM' Parent.hash) siblings

/-- Check nodes at height `0` of a tree against its root (`commitment::verify`). Their positions
must increase and be in range, and the proof must be used up. Rust compares the length of the proof
with the number of siblings that the positions need before it hashes anything. Here a proof of the
wrong length fails during the climb or at its end. -/
def verify (root : Digest) (height : ℕ) (nodes : List Node) (siblings : List Digest) :
    Blake2sComp Bool :=
  if nodes.Pairwise (·.position < ·.position) ∧ ∀ n ∈ nodes, n.position < 2 ^ height then do
    match ← climb height nodes siblings with
    | some (top :: _, []) => return top.digest = root
    | _ => return false
  else return false

/-- An opening of a commitment: some columns, and the digests that the proof adds. -/
structure Opening where
  /-- The opened columns, by increasing position. -/
  rows : List OpenedRow
  /-- The digests that the proof adds, in the order in which the climb uses them. -/
  siblings : List Digest

/-- Check an opening of a table with `2 ^ height` columns. -/
def Opening.verify (o : Opening) (root : Digest) (height : ℕ) : Blake2sComp Bool := do
  Merkle.verify root height (← o.rows.mapM' OpenedRow.hash) o.siblings

end PQZcash.Hinoki.ZK.Merkle

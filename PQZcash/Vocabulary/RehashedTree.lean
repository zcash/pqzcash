/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import Mathlib.Data.Nat.Bits

/-!
# A rehashed commitment tree

The shape of a rehashed note commitment tree, as the commitment tree's page gives it
(`ragu-pcs/commitment-tree-hash.md`), over any type of hashes and any hash of a node. A
statement gives the hash of a node and of a leaf, and uses `pathRoot` for its condition that
a path is valid. Consensus keeps `treeRoot` of the leaves so far.

A tree fills from the left. A node has a left child, and a right child or none: a node with
no right child hashes its left child alone, and a node with no children is not in the tree.
So a subtree with no leaves has no root, and neither has a tree with no leaves.

The hash of a node takes its level and its position. Level `0` is the level whose children
are leaves, and the position is that of the node's leftmost descendant leaf.
-/

@[expose] public section

namespace PQZcash.Vocabulary.RehashedTree

variable {H : Type}

/-- The position of the leftmost descendant leaf of the node at a level above the leaf at a
position. -/
def nodePos (level pos : ℕ) : ℕ := pos / 2^(level+1) * 2^(level+1)

/-- One step up a path: the hash of the parent at a level of the node on the path, from that
node's hash and its sibling, if there is one. The node is a right child when the position's
bit at the level is set, and then it must have a sibling, its parent's left child. -/
def step (node : ℕ → ℕ → H → Option H → H) (pos level : ℕ) (sibling : Option H) (x : H)
  : Option H :=
  if pos.testBit level then sibling.map fun left => node level (nodePos level pos) left (some x)
  else some (node level (nodePos level pos) x sibling)

/-- The root of a path of a depth from a leaf at a position, if the path is one. `sibling`
gives the sibling at each level, or `none` where there is none. -/
def pathRoot (node : ℕ → ℕ → H → Option H → H) (sibling : ℕ → Option H) (pos : ℕ) (leaf : H)
  : ℕ → Option H
  | 0 => some leaf
  | depth + 1 => (pathRoot node sibling pos leaf depth).bind (step node pos depth (sibling depth))

/-- The root of the subtree of a depth whose leftmost leaf is at position `base`, holding
the given leaves from the left. It has no root when it has no leaves. -/
def treeRoot (node : ℕ → ℕ → H → Option H → H) : (depth base : ℕ) → List H → Option H
  | 0, _, leaves => leaves.head?
  | depth + 1, base, leaves =>
      (treeRoot node depth base (leaves.take (2^depth))).map fun left =>
        node depth base left (treeRoot node depth (base + 2^depth) (leaves.drop (2^depth)))

/-! ## Breaks -/

/-- A collision in the hash of a node: two different inputs at one level and one position
with one output.

This is a terminal break. Model the hash as a random oracle with `N` possible outputs, and
consider an adversary that makes `q` queries to it. The probability that two of the queries
have the same answer is at most `q (q - 1) / (2 N)`. The lift of that bound to a quantum
adversary is not done. -/
structure NodeCollision (node : ℕ → ℕ → H → Option H → H) where
  /-- The level of the two nodes. -/
  level : ℕ
  /-- The position of the two nodes. -/
  pos : ℕ
  /-- The left child of the first. -/
  left : H
  /-- The right child of the first, if it has one. -/
  right : Option H
  /-- The left child of the second. -/
  left' : H
  /-- The right child of the second, if it has one. -/
  right' : Option H
  /-- The inputs differ. -/
  ne : left ≠ left' ∨ right ≠ right'
  /-- The outputs are equal. -/
  eq : node level pos left right = node level pos left' right'

end PQZcash.Vocabulary.RehashedTree

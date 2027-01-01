module

public import PQZcash.Hinoki.Merkle

@[expose] public section

/-!
# The Merkle check of the opening, for an honest prover

The opening of Hinoki's verifier opens rows of a committed table against the table's Merkle
root (`Merkle.Opening.verify`, `PQZcash/Hinoki/Merkle.lean`). A proof opens several rows
together, and adds only the digests that the climb from the opened rows to the root cannot
compute.

This file has what an honest prover commits to and sends, as a function of the rows of its
table and of their salts: the root of the tree (`tree`, with the leaves `rowLeaf`), the opened
rows at the queried positions (`openRows`), and the digests that the climb needs, height by
height (`allSiblings`). Its result is that the check accepts them (`Opening.verify_honest`):
for every queried positions that increase and are in the table, against any fixed functions for
the hashes.

## What is proved, and what is not

The completeness of the check is perfect: it holds for every function of the hashes and every
nonempty set of positions in the table. Nothing here is about where the positions come from, the
rows that the opening's test reads, the transcript or the bytes of a proof. The tree follows
the verifier's check (`hash_node` of the two children, `hash_salted_leaf` of the salt and the
row); it is not compared here with the Rust's commitment.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle

/-! ## The tree -/

/-- **The digests of a Merkle tree**, by height and position, for the digests of its leaves and
fixed functions for the hashes: a leaf at height zero, and above it the hash of the two children
(`hash_node`). The root of a tree of height `h` is `tree O leaf h 0`. -/
def tree (O : blake3.Tables) (leaf : ℕ → Digest) : ℕ → ℕ → Digest
  | 0 => leaf
  | h + 1 => fun p =>
    O .merkleNode ((tree O leaf h (2 * p)).toList ++ (tree O leaf h (2 * p + 1)).toList)

/-- The position of the sibling of a node: the one to the right of a node at an even position,
and the one to the left of a node at an odd position. -/
def sibling (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p - 1

/-- **The digests that one height of the climb needs**, for nodes at the positions `ps` and the
digests `d` of that height: the digest of the sibling of each node whose sibling is not the next
node, as `pairUp` takes them. -/
def levelSiblings (d : ℕ → Digest) : List ℕ → List Digest
  | [] => []
  | [p] => [d (sibling p)]
  | p :: q :: ps =>
    if p % 2 = 0 ∧ q = p + 1 then levelSiblings d ps
    else d (sibling p) :: levelSiblings d (q :: ps)

/-- **The positions of the parents** of nodes at the positions `ps`, as `pairUp` makes them: one
parent for each node, and one for two siblings that come together. -/
def parentsOf : List ℕ → List ℕ
  | [] => []
  | [p] => [p / 2]
  | p :: q :: ps =>
    if p % 2 = 0 ∧ q = p + 1 then p / 2 :: parentsOf ps else p / 2 :: parentsOf (q :: ps)

/-- **The digests that the climb needs**, for nodes at the positions `ps` at the height `base` of
a tree, over `h` heights: those of each height, from the bottom up. -/
def allSiblings (O : blake3.Tables) (leaf : ℕ → Digest) (base : ℕ) : ℕ → List ℕ → List Digest
  | 0, _ => []
  | h + 1, ps =>
    levelSiblings (tree O leaf base) ps ++ allSiblings O leaf (base + 1) h (parentsOf ps)

/-! ## One height -/

/-- The parent that `Node.parent` makes of a node of a tree and the digest of its sibling is the
node of the tree one height up. -/
theorem node_parent (O : blake3.Tables) (leaf : ℕ → Digest) (h p : ℕ) :
    (Node.parent ⟨p, tree O leaf h p⟩ (tree O leaf h (sibling p))).node O
      = ⟨p / 2, tree O leaf (h + 1) (p / 2)⟩ := by
  unfold Node.parent sibling
  by_cases hp : p % 2 = 0
  · have h2 : 2 * (p / 2) = p := by omega
    simp only [hp, ↓reduceIte, Parent.node, Parent.bytes, tree, h2]
  · have h2 : 2 * (p / 2) = p - 1 := by omega
    have h3 : p - 1 + 1 = p := by omega
    simp only [hp, ↓reduceIte, Parent.node, Parent.bytes, tree, h2, h3]

/-- **One height of the climb, on an honest prover's digests.** For nodes of a tree at any
positions, `pairUp` takes the digests of `levelSiblings` and leaves the rest, and the parents
that it makes are the nodes of the tree one height up at `parentsOf` of the positions. -/
theorem pairUp_honest (O : blake3.Tables) (leaf : ℕ → Digest) (h : ℕ) (ps : List ℕ)
    (rest : List Digest) :
    ∃ parents, pairUp (ps.map fun p => (⟨p, tree O leaf h p⟩ : Node))
        (levelSiblings (tree O leaf h) ps ++ rest) = some (parents, rest)
      ∧ parents.map (Parent.node O)
        = (parentsOf ps).map fun p => (⟨p, tree O leaf (h + 1) p⟩ : Node) := by
  induction ps using parentsOf.induct with
  | case1 => exact ⟨[], rfl, rfl⟩
  | case2 p =>
    refine ⟨[Node.parent ⟨p, tree O leaf h p⟩ (tree O leaf h (sibling p))], rfl, ?_⟩
    rw [List.map_singleton, node_parent]
    rfl
  | case3 p q ps hpair ih =>
    obtain ⟨parents, hup, hmap⟩ := ih
    refine ⟨Node.parent ⟨p, tree O leaf h p⟩ (tree O leaf h (p + 1)) :: parents, ?_, ?_⟩
    · simp only [List.map_cons, levelSiblings, hpair, and_self, ↓reduceIte, pairUp, hup,
        Option.map_some]
    · have hsib : sibling p = p + 1 := by simp [sibling, hpair.1]
      rw [List.map_cons, ← hsib, node_parent, hmap, parentsOf]
      simp only [hpair, and_self, ↓reduceIte, List.map_cons]
  | case4 p q ps hpair ih =>
    obtain ⟨parents, hup, hmap⟩ := ih
    refine ⟨Node.parent ⟨p, tree O leaf h p⟩ (tree O leaf h (sibling p)) :: parents, ?_, ?_⟩
    · simp only [List.map_cons] at hup
      simp only [List.map_cons, levelSiblings, hpair, ↓reduceIte, pairUp, List.cons_append, hup,
        Option.map_some]
    · rw [List.map_cons, node_parent, hmap, parentsOf]
      simp only [hpair, ↓reduceIte, List.map_cons]

/-! ## The positions of the parents -/

/-- A parent's position is half that of one of the nodes. -/
theorem mem_parentsOf {ps : List ℕ} {x : ℕ} (hx : x ∈ parentsOf ps) : ∃ p ∈ ps, x = p / 2 := by
  induction ps using parentsOf.induct with
  | case1 => simp [parentsOf] at hx
  | case2 p => exact ⟨p, by simp, by simpa [parentsOf] using hx⟩
  | case3 p q ps hpair ih =>
    simp only [parentsOf, hpair, and_self, ↓reduceIte, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨p, by simp, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := ih hx
      exact ⟨r, by simp [hr], rfl⟩
  | case4 p q ps hpair ih =>
    simp only [parentsOf, hpair, ↓reduceIte, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨p, by simp, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := ih hx
      exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩

/-- Nodes have a parent if there are any. -/
theorem parentsOf_ne_nil {ps : List ℕ} (h : ps ≠ []) : parentsOf ps ≠ [] := by
  match ps with
  | [p] => simp [parentsOf]
  | p :: q :: ps => by_cases hpair : p % 2 = 0 ∧ q = p + 1 <;> simp [parentsOf, hpair]

/-- The positions of the parents of nodes at increasing positions increase. -/
theorem pairwise_parentsOf {ps : List ℕ} (h : ps.Pairwise (· < ·)) :
    (parentsOf ps).Pairwise (· < ·) := by
  induction ps using parentsOf.induct with
  | case1 => simp [parentsOf]
  | case2 p => simp [parentsOf]
  | case3 p q ps hpair ih =>
    have hq := List.pairwise_cons.mp h
    have hps := List.pairwise_cons.mp hq.2
    simp only [parentsOf, hpair, and_self, ↓reduceIte]
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hps.2⟩
    obtain ⟨r, hr, rfl⟩ := mem_parentsOf hx
    have := hps.1 r hr
    omega
  | case4 p q ps hpair ih =>
    have hq := List.pairwise_cons.mp h
    simp only [parentsOf, hpair, ↓reduceIte]
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hq.2⟩
    obtain ⟨r, hr, rfl⟩ := mem_parentsOf hx
    rcases List.mem_cons.mp hr with rfl | hr
    · have := hq.1 _ List.mem_cons_self
      omega
    · have h1 := hq.1 _ List.mem_cons_self
      have h2 := hq.1 r (List.mem_cons_of_mem _ hr)
      have h3 := (List.pairwise_cons.mp hq.2).1 r hr
      omega

/-! ## The climb -/

/-- **The climb, on an honest prover's digests.** From nodes of a tree at increasing positions
below `2 ^ h`, at the height `base`, the climb of `h` heights takes the digests of
`allSiblings` and leaves the rest, and ends at nodes of the tree at the height `base + h`, all at
the position zero, of which there is one at least if there was a node. -/
theorem climb_honest (O : blake3.Tables) (leaf : ℕ → Digest) (h : ℕ) :
    ∀ (base : ℕ) (ps : List ℕ) (rest : List Digest), ps.Pairwise (· < ·) →
      (∀ p ∈ ps, p < 2 ^ h) →
      ∃ top : List ℕ,
        (climb h (ps.map fun p => (⟨p, tree O leaf base p⟩ : Node))
            (allSiblings O leaf base h ps ++ rest)).runTables O
          = some (top.map fun p => (⟨p, tree O leaf (base + h) p⟩ : Node), rest)
        ∧ (∀ p ∈ top, p = 0) ∧ (ps ≠ [] → top ≠ []) := by
  induction h with
  | zero =>
    intro base ps rest _ hlt
    refine ⟨ps, rfl, fun p hp => by simpa using hlt p hp, id⟩
  | succ h ih =>
    intro base ps rest hinc hlt
    obtain ⟨parents, hup, hmap⟩ := pairUp_honest O leaf base ps
      (allSiblings O leaf (base + 1) h (parentsOf ps) ++ rest)
    have hlt' : ∀ x ∈ parentsOf ps, x < 2 ^ h := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_parentsOf hx
      have := hlt p hp
      rw [pow_succ] at this
      omega
    obtain ⟨top, hrun, hzero, hne⟩ :=
      ih (base + 1) (parentsOf ps) rest (pairwise_parentsOf hinc) hlt'
    refine ⟨top, ?_, hzero, fun h => hne (parentsOf_ne_nil h)⟩
    rw [allSiblings, List.append_assoc, climb_succ hup, runTables_bind, runTables_mapM']
    simp only [Parent.runTables_hash]
    rw [show (parents.map fun c => c.node O) = parents.map (Parent.node O) from rfl, hmap, hrun,
      show base + 1 + h = base + (h + 1) by omega]

/-- **The check of nodes, on an honest prover's digests.** For leaves of a tree at positions
that increase, are below `2 ^ height` and are not none, the check of the leaves against the
tree's root, with the digests of `allSiblings`, accepts. -/
theorem verify_honest (O : blake3.Tables) (leaf : ℕ → Digest) {height : ℕ} {ps : List ℕ}
    (hne : ps ≠ []) (hinc : ps.Pairwise (· < ·)) (hlt : ∀ p ∈ ps, p < 2 ^ height) :
    (Merkle.verify (tree O leaf height 0) height (ps.map fun p => (⟨p, leaf p⟩ : Node))
        (allSiblings O leaf 0 height ps)).runTables O = true := by
  obtain ⟨top, hrun, hzero, htop⟩ := climb_honest O leaf height 0 ps [] hinc hlt
  rw [List.append_nil] at hrun
  have hvalid : (ps.map fun p => (⟨p, leaf p⟩ : Node)).Pairwise (·.position < ·.position)
      ∧ ∀ n ∈ ps.map (fun p => (⟨p, leaf p⟩ : Node)), n.position < 2 ^ height :=
    ⟨List.pairwise_map.mpr hinc, fun n hn => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
      exact hlt p hp⟩
  unfold Merkle.verify
  rw [ite_eq_left hvalid, runTables_bind]
  change (match (climb height (ps.map fun p => (⟨p, tree O leaf 0 p⟩ : Node))
      (allSiblings O leaf 0 height ps)).runTables O with
    | some (top :: _, []) => (return decide (top.digest = tree O leaf height 0) : Blake3Comp Bool)
    | _ => return false).runTables O = true
  rw [hrun]
  match top, hzero, htop hne with
  | x :: _, hzero, _ =>
    have hx : x = 0 := hzero x List.mem_cons_self
    subst hx
    simp

/-! ## The opening of rows -/

/-- **The leaf of a row**, as an honest prover commits to it: the hash of the row at the position
with its salt (`hash_salted_leaf`). -/
def rowLeaf (O : blake3.Tables) (salt : ℕ → Digest) (row : ℕ → List F128) (p : ℕ) : Digest :=
  O .merkleSaltedLeaf (OpenedRow.bytes ⟨p, row p, salt p⟩)

/-- **The rows that an honest prover opens** at the queried positions: each with its position,
its row and its salt. -/
def openRows (salt : ℕ → Digest) (row : ℕ → List F128) (ps : List ℕ) : List OpenedRow :=
  ps.map fun p => ⟨p, row p, salt p⟩

/-- **The opening that an honest prover sends** for the queried positions: the rows, and the
digests that the climb needs in the tree of the rows' leaves. -/
def honestOpening (O : blake3.Tables) (salt : ℕ → Digest) (row : ℕ → List F128) (height : ℕ)
    (ps : List ℕ) : Opening where
  rows := openRows salt row ps
  siblings := allSiblings O (rowLeaf O salt row) 0 height ps

/-- **The Merkle check of an opening accepts an honest prover's opening.** Fix the functions of
the hashes, and a table of `2 ^ height` rows with their salts. For queried positions that
increase, are below `2 ^ height` and are not none, the check of the honest opening against the
root of the tree of the rows' leaves accepts. -/
theorem verify_honestOpening (O : blake3.Tables) (salt : ℕ → Digest) (row : ℕ → List F128)
    {height : ℕ} {ps : List ℕ} (hne : ps ≠ []) (hinc : ps.Pairwise (· < ·))
    (hlt : ∀ p ∈ ps, p < 2 ^ height) :
    ((honestOpening O salt row height ps).verify (tree O (rowLeaf O salt row) height 0)
        height).runTables O = true := by
  rw [Merkle.Opening.runTables_verify]
  have hnodes : (honestOpening O salt row height ps).rows.map (OpenedRow.node O)
      = ps.map fun p => (⟨p, rowLeaf O salt row p⟩ : Node) := by
    simp [honestOpening, openRows, OpenedRow.node, rowLeaf]
  rw [hnodes]
  exact verify_honest O (rowLeaf O salt row) hne hinc hlt

end PQZcash.Hinoki.Complete.Opening

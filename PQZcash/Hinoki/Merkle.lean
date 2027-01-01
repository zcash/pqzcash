module

public import CompPoly.Data.Bytes.Vector
public import CompPoly.Fields.Binary.BF128Ghash.Bytes
public import PQZcash.Fields.Binary128
public import PQZcash.Hinoki.Blake3
public import PQZcash.Oracle.Random

@[expose] public section

/-!
# Merkle trees

Hinoki commits to a table by its Merkle root. Each leaf is the hash of a row with a random salt.
A proof opens several rows of one table together, and their paths to the root share nodes. So it
adds only those digests that the verifier cannot compute from the opened rows.

## The check

`Opening.verify` is the check that Hinoki makes. halo2's `writeups/PIOP.md` specifies it under
"BEEP opening", and the Rust is in `halo2_proofs/src/plonk/hinoki/pcs/commitment.rs`. It hashes the
opened rows and then climbs the tree. At each height, `pairUp` finds the sibling of every node,
among the nodes themselves or in the proof, and `climb` hashes the pairs.

## Binding

If two openings of one root are accepted and show different rows at one position, then
`collisionOfOpenings` computes a collision. It compares the two digests at that position, then
those of the parents, and so on up. They differ at first or the rows collide, and they agree at
the root, so at some height two different pairs have the same hash. Both are among the queries of
the two checks.

`binding_prob_le` turns this into a probability in the classical random-oracle model: the chance
that a classical adversary with a budget of classical queries outputs two such openings. The lift to
a quantum adversary is not done. Binding compares openings only. It does not give the rows that a
prover has committed to but not opened, and extracting them from its queries is left to the proof
of BEEP.
-/

namespace PQZcash.Hinoki.Merkle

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

/-- A row of the committed table that a proof opens, with its position and its salt. -/
structure OpenedRow where
  /-- The position of the row's leaf. -/
  position : ℕ
  /-- The field elements of the row, one for each lane. -/
  row : List F128
  /-- The salt, which is 32 bytes as a digest is. -/
  salt : Digest
  deriving DecidableEq

/-- What `hash_node` hashes: the two digests. -/
def Parent.bytes (p : Parent) : List UInt8 := p.left.toList ++ p.right.toList

/-- What `hash_salted_leaf` hashes: the salt, then each field element in 16 bytes. -/
def OpenedRow.bytes (r : OpenedRow) : List UInt8 := r.salt.toList ++ ByteCodec.encodeList r.row

/-- Hash a pair of children to get their parent as a node. -/
def Parent.hash (p : Parent) : Blake3Comp Node :=
  return ⟨p.position, ← ask (spec := blake3) .merkleNode p.bytes⟩

/-- Hash an opened row to get a leaf as a node. -/
def OpenedRow.hash (r : OpenedRow) : Blake3Comp Node :=
  return ⟨r.position, ← ask (spec := blake3) .merkleSaltedLeaf r.bytes⟩

/-- The node that `Parent.hash` gives against fixed functions. -/
def Parent.node (O : blake3.Tables) (p : Parent) : Node := ⟨p.position, O .merkleNode p.bytes⟩

/-- The node that `OpenedRow.hash` gives against fixed functions. -/
def OpenedRow.node (O : blake3.Tables) (r : OpenedRow) : Node :=
  ⟨r.position, O .merkleSaltedLeaf r.bytes⟩

/-- `Parent.hash` gives `Parent.node`. -/
@[simp] theorem Parent.runTables_hash (O : blake3.Tables) (p : Parent) :
    p.hash.runTables O = p.node O := rfl

/-- `OpenedRow.hash` gives `OpenedRow.node`. -/
@[simp] theorem OpenedRow.runTables_hash (O : blake3.Tables) (r : OpenedRow) :
    r.hash.runTables O = r.node O := rfl

/-- `Parent.hash` makes one query. -/
@[simp] theorem Parent.queries_hash (O : blake3.Tables) (p : Parent) :
    p.hash.queries O = [⟨.merkleNode, p.bytes⟩] := rfl

/-- `OpenedRow.hash` makes one query. -/
@[simp] theorem OpenedRow.queries_hash (O : blake3.Tables) (r : OpenedRow) :
    r.hash.queries O = [⟨.merkleSaltedLeaf, r.bytes⟩] := rfl

/-- The bytes of a pair of children determine both, because a digest has a fixed length. -/
theorem Parent.bytes_inj {p q : Parent} (h : p.bytes = q.bytes) :
    p.left = q.left ∧ p.right = q.right := by
  obtain ⟨hl, hr⟩ := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.mp hl, Vector.toList_inj.mp hr⟩

/-- The bytes of a row at a given position determine it. Rows of different lengths also differ in
their bytes. -/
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
def climb : ℕ → List Node → List Digest → Blake3Comp (Option (List Node × List Digest))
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
    Blake3Comp Bool :=
  if nodes.Pairwise (·.position < ·.position) ∧ ∀ n ∈ nodes, n.position < 2 ^ height then do
    match ← climb height nodes siblings with
    | some (top :: _, []) => return top.digest = root
    | _ => return false
  else return false

/-- An opening of a commitment: some rows, and the digests that the proof adds. -/
structure Opening where
  /-- The opened rows, by increasing position. -/
  rows : List OpenedRow
  /-- The digests that the proof adds, in the order in which the climb uses them. -/
  siblings : List Digest

/-- Check an opening of a table with `2 ^ height` rows. -/
def Opening.verify (o : Opening) (root : Digest) (height : ℕ) : Blake3Comp Bool := do
  Merkle.verify root height (← o.rows.mapM' OpenedRow.hash) o.siblings

/-! ## Following a node up the tree -/

/-- The child of a parent that is at position `p` one height below. -/
def Parent.child (parent : Parent) (p : ℕ) : Digest :=
  if p % 2 = 0 then parent.left else parent.right

/-- A node is the child of its parent at its own position. -/
@[simp] theorem Node.child_parent (n : Node) (s : Digest) :
    (n.parent s).child n.position = n.digest := by
  unfold Node.parent Parent.child; split <;> rfl

/-- The position of a node's parent. -/
@[simp] theorem Node.position_parent (n : Node) (s : Digest) :
    (n.parent s).position = n.position / 2 := by
  unfold Node.parent; split <;> rfl

/-- Every node has its parent in the next level, with the node's digest at the node's position. -/
theorem exists_parent {nodes : List Node} {siblings rest : List Digest} {parents : List Parent}
    (h : pairUp nodes siblings = some (parents, rest)) {n : Node} (hn : n ∈ nodes) :
    ∃ p, p ∈ parents ∧ p.position = n.position / 2 ∧ p.child n.position = n.digest := by
  fun_induction pairUp nodes siblings generalizing parents rest with
  | case1 => cases hn
  | case2 m s =>
    cases h
    cases List.mem_singleton.mp hn
    exact ⟨_, List.mem_singleton_self _, by simp⟩
  | case3 => cases h
  | case4 m m' nodes siblings hpair ih =>
    obtain ⟨⟨parents, rest⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨_, List.mem_cons_self, by simp⟩
    rcases List.mem_cons.mp hn with rfl | hn
    · refine ⟨_, List.mem_cons_self, by simp only [Node.position_parent]; omega, ?_⟩
      rw [Node.parent, ite_eq_left hpair.1, Parent.child, ite_eq_right (by omega)]
    · obtain ⟨p, hp, hprop⟩ := ih hrec hn
      exact ⟨p, List.mem_cons_of_mem _ hp, hprop⟩
  | case5 => cases h
  | case6 m m' nodes hpair s siblings ih =>
    obtain ⟨⟨parents, rest⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨_, List.mem_cons_self, by simp⟩
    · obtain ⟨p, hp, hprop⟩ := ih hrec hn
      exact ⟨p, List.mem_cons_of_mem _ hp, hprop⟩

/-- Every parent in the next level is the parent of some node. -/
theorem exists_child {nodes : List Node} {siblings rest : List Digest} {parents : List Parent}
    (h : pairUp nodes siblings = some (parents, rest)) {p : Parent} (hp : p ∈ parents) :
    ∃ n ∈ nodes, p.position = n.position / 2 := by
  fun_induction pairUp nodes siblings generalizing parents rest with
  | case1 => cases h; cases hp
  | case2 =>
    cases h
    cases List.mem_singleton.mp hp
    exact ⟨_, List.mem_singleton_self _, Node.position_parent ..⟩
  | case3 => cases h
  | case4 _ _ _ _ _ ih | case6 _ _ _ _ _ _ ih =>
    obtain ⟨⟨parents, rest⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, List.mem_cons_self, Node.position_parent ..⟩
    · obtain ⟨n, hn, hpos⟩ := ih hrec hp
      exact ⟨n, by simp_all, hpos⟩
  | case5 => cases h

/-- Positions still increase at the next height. Two nodes with one parent are next to each other,
and those are paired. -/
theorem pairUp_increasing {nodes : List Node} {siblings rest : List Digest} {parents : List Parent}
    (h : pairUp nodes siblings = some (parents, rest))
    (hinc : nodes.Pairwise (·.position < ·.position)) :
    parents.Pairwise (·.position < ·.position) := by
  fun_induction pairUp nodes siblings generalizing parents rest with
  | case1 => cases h; exact List.Pairwise.nil
  | case2 => cases h; exact List.pairwise_singleton _ _
  | case3 => cases h
  | case4 n m nodes siblings hpair ih =>
    obtain ⟨⟨parents, rest⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    obtain ⟨-, hinc⟩ := List.pairwise_cons.mp hinc
    obtain ⟨hm, hinc⟩ := List.pairwise_cons.mp hinc
    refine List.pairwise_cons.mpr ⟨fun p hp => ?_, ih hrec hinc⟩
    obtain ⟨k, hk, hpos⟩ := exists_child hrec hp
    have := hm k hk
    rw [Node.position_parent]
    omega
  | case5 => cases h
  | case6 n m nodes hpair s siblings ih =>
    obtain ⟨⟨parents, rest⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    obtain ⟨hn, hinc⟩ := List.pairwise_cons.mp hinc
    refine List.pairwise_cons.mpr ⟨fun p hp => ?_, ih hrec hinc⟩
    obtain ⟨k, hk, hpos⟩ := exists_child hrec hp
    have hnm := hn m List.mem_cons_self
    have hmk : m.position ≤ k.position := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hinc).1 k hk).le
    rw [Node.position_parent]
    omega

section

variable {O : blake3.Tables}

/-- Climbing a level and then the rest, when the proof does not run out. -/
theorem climb_succ {height : ℕ} {nodes : List Node} {siblings rest : List Digest}
    {parents : List Parent} (h : pairUp nodes siblings = some (parents, rest)) :
    climb (height + 1) nodes siblings =
      parents.mapM' Parent.hash >>= fun nodes => climb height nodes rest := by
  simp only [climb, h]

/-- The climb succeeds, uses up the proof, and ends only at nodes with the digest `root`. -/
def Reaches (O : blake3.Tables) (root : Digest) (height : ℕ) (nodes : List Node)
    (siblings : List Digest) : Prop :=
  ∃ top, (climb height nodes siblings).runTables O = some (top, []) ∧ ∀ n ∈ top, n.digest = root

/-- A climb that reaches the root also does so from the next height. -/
theorem Reaches.next {root : Digest} {height : ℕ} {nodes : List Node} {siblings : List Digest}
    (h : Reaches O root (height + 1) nodes siblings) :
    ∃ parents rest, pairUp nodes siblings = some (parents, rest) ∧
      Reaches O root height (parents.map (Parent.node O)) rest := by
  obtain ⟨top, hrun, htop⟩ := h
  cases hp : pairUp nodes siblings with
  | none => simp [climb, hp] at hrun
  | some next =>
    obtain ⟨parents, rest⟩ := next
    simp only [climb_succ hp, runTables_bind, runTables_mapM', Parent.runTables_hash] at hrun
    exact ⟨parents, rest, rfl, top, hrun, htop⟩

/-- A climb of `height` levels from increasing positions below `2 ^ height` can only end at position
`0`. -/
theorem climb_top {height : ℕ} {nodes top : List Node} {siblings rest : List Digest}
    (hinc : nodes.Pairwise (·.position < ·.position)) (hlt : ∀ n ∈ nodes, n.position < 2 ^ height)
    (h : (climb height nodes siblings).runTables O = some (top, rest)) :
    top.Pairwise (·.position < ·.position) ∧ ∀ n ∈ top, n.position = 0 := by
  induction height generalizing nodes siblings with
  | zero =>
    cases h
    exact ⟨hinc, fun n hn => by simpa using hlt n hn⟩
  | succ height ih =>
    cases hp : pairUp nodes siblings with
    | none => simp [climb, hp] at h
    | some next =>
      obtain ⟨parents, rest'⟩ := next
      simp only [climb_succ hp, runTables_bind, runTables_mapM', Parent.runTables_hash] at h
      refine ih (List.pairwise_map.mpr (pairUp_increasing hp hinc)) ?_ h
      rintro _ hmem
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
      obtain ⟨n, hn, hpos⟩ := exists_child hp hp'
      have := hlt n hn
      change p.position < 2 ^ height
      omega

/-- If the check accepts, then the climb reaches the root and uses up the proof. The check looks
only at the first node at the top, but there is no other. -/
theorem reaches_of_verify {root : Digest} {height : ℕ} {nodes : List Node} {siblings : List Digest}
    (h : (verify root height nodes siblings).runTables O = true) :
    Reaches O root height nodes siblings := by
  unfold verify at h
  split at h
  · rename_i hvalid
    rw [runTables_bind] at h
    split at h
    · rename_i first others hrun
      have hdigest : first.digest = root := by simpa using h
      obtain ⟨hinc, hzero⟩ := climb_top hvalid.1 hvalid.2 hrun
      refine ⟨_, hrun, fun n hn => ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · exact hdigest
      · have h₁ := (List.pairwise_cons.mp hinc).1 n hn
        have h₂ := hzero n (List.mem_cons_of_mem _ hn)
        omega
    · cases h
  · cases h

/-- An accepted check makes all the queries of its climb. -/
theorem queries_climb_subset {root : Digest} {height : ℕ} {nodes : List Node}
    {siblings : List Digest} (h : (verify root height nodes siblings).runTables O = true) :
    (climb height nodes siblings).queries O ⊆ (verify root height nodes siblings).queries O := by
  unfold verify at h ⊢
  split at h
  · rename_i hvalid
    rw [ite_eq_left hvalid, queries_bind]
    exact List.subset_append_left _ _
  · cases h

/-- Checking an opening is checking the nodes of its rows. -/
theorem Opening.runTables_verify (o : Opening) (root : Digest) (height : ℕ) :
    (o.verify root height).runTables O =
      (Merkle.verify root height (o.rows.map (OpenedRow.node O)) o.siblings).runTables O := by
  simp [verify, runTables_mapM']

/-- Checking an opening hashes its rows and then checks their nodes. -/
theorem Opening.queries_verify (o : Opening) (root : Digest) (height : ℕ) :
    (o.verify root height).queries O =
      (o.rows.map fun r => ⟨.merkleSaltedLeaf, r.bytes⟩) ++
        (Merkle.verify root height (o.rows.map (OpenedRow.node O)) o.siblings).queries O := by
  simp [verify, runTables_mapM', queries_mapM', List.map_eq_flatMap]

end

/-! ## Binding -/

/-- Two climbs that reach one root from different digests at one position compute a collision of the
node oracle. Either the parents of the two nodes have the same digest, and then their children are
the collision, or they differ, and then the search goes on one height up. -/
def collisionOfClimbs (O : blake3.Tables) {root : Digest} :
    (height : ℕ) → {nodes₁ nodes₂ : List Node} → {siblings₁ siblings₂ : List Digest} →
    {n₁ n₂ : Node} → n₁ ∈ nodes₁ → n₂ ∈ nodes₂ → n₁.position = n₂.position →
    n₁.digest ≠ n₂.digest →
    Reaches O root height nodes₁ siblings₁ → Reaches O root height nodes₂ siblings₂ →
    Collision O .merkleNode ((climb height nodes₁ siblings₁).queries O ++
      (climb height nodes₂ siblings₂).queries O)
  | 0, _, _, _, _, _, _, hn₁, hn₂, _, hne, hreach₁, hreach₂ =>
    absurd (by
      obtain ⟨_, hrun₁, htop₁⟩ := hreach₁
      obtain ⟨_, hrun₂, htop₂⟩ := hreach₂
      cases hrun₁; cases hrun₂
      exact (htop₁ _ hn₁).trans (htop₂ _ hn₂).symm) hne
  | height + 1, nodes₁, nodes₂, siblings₁, siblings₂, n₁, n₂, hn₁, hn₂, hpos, hne, hreach₁,
      hreach₂ =>
    match h₁ : pairUp nodes₁ siblings₁, h₂ : pairUp nodes₂ siblings₂ with
    | some (parents₁, rest₁), some (parents₂, rest₂) =>
      let p₁ := parents₁.chooseX
        (fun p => p.position = n₁.position / 2 ∧ p.child n₁.position = n₁.digest)
        (exists_parent h₁ hn₁)
      let p₂ := parents₂.chooseX
        (fun p => p.position = n₂.position / 2 ∧ p.child n₂.position = n₂.digest)
        (exists_parent h₂ hn₂)
      if heq : O .merkleNode p₁.1.bytes = O .merkleNode p₂.1.bytes then
        { x := p₁.1.bytes
          y := p₂.1.bytes
          ne := fun h => hne <| by
            obtain ⟨hl, hr⟩ := Parent.bytes_inj h
            rw [← p₁.2.2.2, ← p₂.2.2.2, Parent.child, Parent.child, hl, hr, hpos]
          eq := heq
          mem_x := by
            simp only [climb_succ h₁, queries_bind, queries_mapM', Parent.queries_hash,
              List.mem_append, List.mem_flatMap, List.mem_singleton]
            exact Or.inl (Or.inl ⟨p₁.1, p₁.2.1, rfl⟩)
          mem_y := by
            simp only [climb_succ h₂, queries_bind, queries_mapM', Parent.queries_hash,
              List.mem_append, List.mem_flatMap, List.mem_singleton]
            exact Or.inr (Or.inl ⟨p₂.1, p₂.2.1, rfl⟩) }
      else
        (collisionOfClimbs O (root := root) height (siblings₁ := rest₁) (siblings₂ := rest₂)
          (List.mem_map_of_mem (f := Parent.node O) p₁.2.1)
          (List.mem_map_of_mem (f := Parent.node O) p₂.2.1)
          (p₁.2.2.1.trans ((congrArg (· / 2) hpos).trans p₂.2.2.1.symm)) heq
          (by obtain ⟨_, _, h, hreach⟩ := hreach₁.next; cases h₁.symm.trans h; exact hreach)
          (by obtain ⟨_, _, h, hreach⟩ := hreach₂.next; cases h₂.symm.trans h; exact hreach)).mono
        (by
          intro x hx
          simp only [climb_succ h₁, climb_succ h₂, queries_bind, runTables_mapM',
            Parent.runTables_hash, List.mem_append] at hx ⊢
          tauto)
    | none, _ => absurd hreach₁.next (by simp [h₁])
    | some _, none => absurd hreach₂.next (by simp [h₂])

/-- **Merkle binding, collision derived.** Two accepted openings of one root that show different
rows at one position compute a collision, *either* of two rows *or* of two inner nodes, among the
queries of the two checks. -/
def collisionOfOpenings (O : blake3.Tables) {root : Digest} {height : ℕ} {o₁ o₂ : Opening}
    (h₁ : (o₁.verify root height).runTables O = true)
    (h₂ : (o₂.verify root height).runTables O = true) {r₁ r₂ : OpenedRow} (hr₁ : r₁ ∈ o₁.rows)
    (hr₂ : r₂ ∈ o₂.rows) (hpos : r₁.position = r₂.position) (hne : r₁ ≠ r₂) :
    let queries := (o₁.verify root height).queries O ++ (o₂.verify root height).queries O
    Collision O .merkleSaltedLeaf queries ⊕ Collision O .merkleNode queries :=
  if heq : O .merkleSaltedLeaf r₁.bytes = O .merkleSaltedLeaf r₂.bytes then
    .inl
      { x := r₁.bytes
        y := r₂.bytes
        ne := fun h => hne (OpenedRow.bytes_inj hpos h)
        eq := heq
        mem_x := by
          simp only [Opening.queries_verify, List.mem_append, List.mem_map]
          exact Or.inl (Or.inl ⟨r₁, hr₁, rfl⟩)
        mem_y := by
          simp only [Opening.queries_verify, List.mem_append, List.mem_map]
          exact Or.inr (Or.inl ⟨r₂, hr₂, rfl⟩) }
  else
    have hv₁ := (o₁.runTables_verify root height).symm.trans h₁
    have hv₂ := (o₂.runTables_verify root height).symm.trans h₂
    .inr <| (collisionOfClimbs O height (List.mem_map_of_mem (f := OpenedRow.node O) hr₁)
      (List.mem_map_of_mem (f := OpenedRow.node O) hr₂) hpos heq (reaches_of_verify hv₁)
      (reaches_of_verify hv₂)).mono <| by
        intro x hx
        simp only [Opening.queries_verify, List.mem_append] at hx ⊢
        exact hx.imp (Or.inr <| queries_climb_subset hv₁ ·) (Or.inr <| queries_climb_subset hv₂ ·)

/-- Two openings show different rows at one position. -/
def Opening.Disagree (o₁ o₂ : Opening) : Prop :=
  ∃ r₁ ∈ o₁.rows, ∃ r₂ ∈ o₂.rows, r₁.position = r₂.position ∧ r₁ ≠ r₂

instance (o₁ o₂ : Opening) : Decidable (o₁.Disagree o₂) :=
  inferInstanceAs (Decidable (∃ r₁ ∈ o₁.rows, ∃ r₂ ∈ o₂.rows, r₁.position = r₂.position ∧ r₁ ≠ r₂))

/-- The binding game. The adversary outputs a root and two openings, and the result is `true` if
both are accepted and they disagree. -/
def bindingGame (A : Blake3Comp (Digest × Opening × Opening)) (height : ℕ) : Blake3Comp Bool := do
  let (root, o₁, o₂) ← A
  let accepted₁ ← o₁.verify root height
  let accepted₂ ← o₂.verify root height
  return accepted₁ && accepted₂ && decide (o₁.Disagree o₂)

/-- **Merkle binding with classical random oracles (classical ROM).** A classical adversary opens
one root in two ways with probability at most that of a collision of rows or of inner nodes. The
budget `q` counts the classical queries of the two checks as well as its own. The lift to a quantum
adversary is not done. -/
theorem binding_prob_le {A : Blake3Comp (Digest × Opening × Opening)} {height : ℕ}
    {q : Blake3Oracle → ℕ} (hq : (bindingGame A height).QueryBound q) :
    ((bindingGame A height).runRandom []).toOuterMeasure {y | y.1 = true} ≤
      ((q .merkleSaltedLeaf).choose 2 + (q .merkleNode).choose 2) / 2 ^ 256 := by
  have hcard : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 256 := by
    rw [Bytes.card_vector_uint8]; norm_num
  have hleaf : (Fintype.card (blake3.range .merkleSaltedLeaf) : ℝ≥0∞) = 2 ^ 256 := hcard
  have hnode : (Fintype.card (blake3.range .merkleNode) : ℝ≥0∞) = 2 ^ 256 := hcard
  refine (event_prob_le_of_collision hq {.merkleSaltedLeaf, .merkleNode} (E := {true})
    ?_).trans_eq ?_
  · intro O hwin
    simp only [bindingGame, runTables_bind, runTables_pure, Set.mem_singleton_iff,
      Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨⟨h₁, h₂⟩, r₁, hr₁, r₂, hr₂, hpos, hne⟩ := hwin
    have hsub : ((A.runTables O).2.1.verify (A.runTables O).1 height).queries O ++
        ((A.runTables O).2.2.verify (A.runTables O).1 height).queries O ⊆
          (bindingGame A height).queries O := by
      simp only [bindingGame, queries_bind, queries_pure, List.append_nil]
      exact List.subset_append_right _ _
    rcases collisionOfOpenings O h₁ h₂ hr₁ hr₂ hpos hne with c | c
    · exact ⟨_, by simp, ⟨c.mono hsub⟩⟩
    · exact ⟨_, by simp, ⟨c.mono hsub⟩⟩
  · rw [Finset.sum_pair (by decide), hleaf, hnode, ENNReal.add_div]

end PQZcash.Hinoki.Merkle

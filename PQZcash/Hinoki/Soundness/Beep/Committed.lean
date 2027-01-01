module

public import PQZcash.Hinoki.Merkle
public import PQZcash.Oracle.Scan

@[expose] public section

/-!
# The rows that a Merkle root commits to

A Merkle root stands for a table that the verifier never sees, and the analysis of BEEP is about
that table. So it needs the rows as a function of what the prover did before the root was fixed.
This file reads them from the prover's queries. It shows that an accepted Merkle check opens those
rows and no others, unless the prover found a collision or a hash that was fixed beforehand.

## Extraction

`committedRow log root height position` reads one row from a log of queries with their answers.
It walks down from the root. At each height it takes the first query to the node oracle in the log
that the current digest answers, and goes on with the half that the position selects
(`digestAt`). At the bottom it takes the first query to the leaf oracle that the digest answers,
and decodes it into a salt and a row. It gives at most one row for each position, and none where
the log has no such query.

## What an accepted check opens

`breakOfOpening` is for a log that the oracles answered as it says. If `Opening.verify` accepts
some rows against the root, then *either* each opened row is the committed row at its position,
*or* the run computes a break, as data. `PQZcash/Hinoki/Merkle.lean` states binding in the same
form. A break is one of:

* a `Collision` of the leaf oracle or of the node oracle, among the queries of the log and of the
  check;
* a `Hit`: a query of the check that is not in the log, whose answer is one of `fixedDigests`.
  These are the root, and the two halves of each query to the node oracle in the log.

The statement holds for every such log, and a log with fewer queries commits to fewer rows. It
says something when the log holds all the prover's queries up to the point where the root was
fixed. Then a query that is not in it was first asked after its target was fixed, so a random
oracle answers it with the target only by chance.

## What is proved and what is not

Proved: the extraction is a function of the log, and an accepted check opens the committed rows or
computes a break (`breakOfOpening`).

Not proved here: the chance of a break against random oracles. In Hinoki the root is fixed when a
transcript first hashes it, which is a query among the prover's others. The composition takes the
log up to such a query: an extraction that changes after it is one of the events of two queries
(`Composition.events_of_unstable_of_root`), each with chance at most `pairError` of the budget
(`Composition.pairEvents_le`). Nothing here says that the committed rows are near a codeword: that
is the analysis of BEEP, in `PQZcash/Hinoki/Soundness/Beep.lean`.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Oracle.OracleSpec.Log (entriesOf mem_entriesOf)
open PQZcash.Hinoki.Merkle
open Finset MeasureTheory
open scoped ENNReal

universe u

/-! ## A hit, and the preimage that a log gives -/

section Oracle

variable {ι : Type*} {spec : OracleSpec ι}

/-- A hit, as data: a query among `queries` that is not among `known`, whose answer is in the set
of targets for it.

The two lists are what gives this content. An answer in a set of targets says nothing if the
targets could be chosen after the answer was seen. `known` stands for the queries that were made
before the targets were fixed, so a hit is a first answer that lands in a set fixed before it. -/
structure Hit (O : spec.Tables) (targets : (x : spec.Query) → Set (spec.range x.1))
    (known queries : List spec.Query) where
  /-- The query. -/
  query : spec.Query
  /-- The query is among `queries`. -/
  mem : query ∈ queries
  /-- The query is not among `known`. -/
  fresh : query ∉ known
  /-- Its answer is in the set of targets for it. -/
  hit : O query.1 query.2 ∈ targets query

/-- A hit among some queries is one among any list that contains them. -/
def Hit.mono {O : spec.Tables} {targets : (x : spec.Query) → Set (spec.range x.1)}
    {known queries queries' : List spec.Query} (h : Hit O targets known queries)
    (hsub : queries ⊆ queries') : Hit O targets known queries' :=
  { h with mem := hsub h.mem }

variable [DecidableEq ι]

variable [∀ i, DecidableEq (spec.range i)]

/-- The first query to oracle `i` in a log that got the answer `r`. -/
def preimage (log : spec.Log) (i : ι) (r : spec.range i) : Option (spec.domain i) :=
  ((entriesOf log i).find? fun entry => entry.2 = r).map (·.1)

/-- A preimage that the log gives is in the log, with its answer. -/
theorem mem_of_preimage {log : spec.Log} {i : ι} {r : spec.range i} {t : spec.domain i}
    (h : preimage log i r = some t) :
    (⟨⟨i, t⟩, r⟩ : Σ x : spec.Query, spec.range x.1) ∈ log := by
  obtain ⟨⟨t', r'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  have hr : r' = r := by simpa using List.find?_some hfind
  subst hr
  exact mem_entriesOf.mp (List.mem_of_find?_eq_some hfind)

/-- The log gives a preimage of each answer in it. -/
theorem preimage_isSome {log : spec.Log} {i : ι} {t : spec.domain i} {r : spec.range i}
    (h : (⟨⟨i, t⟩, r⟩ : Σ x : spec.Query, spec.range x.1) ∈ log) :
    (preimage log i r).isSome := by
  rw [preimage, Option.isSome_map, List.find?_isSome]
  exact ⟨(t, r), mem_entriesOf.mpr h, by simp⟩

variable [∀ i, DecidableEq (spec.domain i)]

/-- **A preimage that the log does not give.** Take a log that the oracles answered as it says,
and a query `t` to oracle `i` among `queries`, whose answer is a target. If the log's preimage of
that answer is not `t`, then *either* `t` is in the log, and it collides with the preimage that
the log gives, *or* it is not, and it is a hit. -/
def breakOfPreimage (O : spec.Tables) {log : spec.Log} (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2)
    {i : ι} {t : spec.domain i} {queries : List spec.Query} (hmem : ⟨i, t⟩ ∈ queries)
    {targets : (x : spec.Query) → Set (spec.range x.1)} (htarget : O i t ∈ targets ⟨i, t⟩)
    (hne : preimage log i (O i t) ≠ some t) :
    Collision O i (log.keys ++ queries) ⊕ Hit O targets log.keys queries :=
  if hknown : (⟨i, t⟩ : spec.Query) ∈ log.keys then
    match hfind : preimage log i (O i t) with
    | some t' =>
      .inl
        { x := t'
          y := t
          ne := fun h => hne (h ▸ hfind)
          eq := hlog _ (mem_of_preimage hfind)
          mem_x := List.mem_append_left _ (List.mem_keys_of_mem (mem_of_preimage hfind))
          mem_y := List.mem_append_right _ hmem }
    | none =>
      absurd hfind <| by
        obtain ⟨r, hr⟩ := List.exists_of_mem_keys hknown
        rw [← show O i t = r from hlog _ hr] at hr
        exact Option.ne_none_iff_isSome.mpr (preimage_isSome hr)
  else .inr { query := ⟨i, t⟩, mem := hmem, fresh := hknown, hit := htarget }

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

end Oracle

/-! ## Extraction -/

/-- The two digests that the bytes of an inner node are, if there are 64 bytes. -/
def halves (bytes : List UInt8) : Option (Digest × Digest) :=
  if h : bytes.length = 64 then
    some (⟨(bytes.take 32).toArray, by simp [h]⟩, ⟨(bytes.drop 32).toArray, by simp [h]⟩)
  else none

/-- The bytes that `hash_node` hashes give back the two children. -/
theorem halves_bytes (p : Parent) : halves p.bytes = some (p.left, p.right) := by
  have hlen : p.bytes.length = 64 := by simp [Parent.bytes]
  have htake : p.bytes.take 32 = p.left.toList := List.take_left' Vector.length_toList
  have hdrop : p.bytes.drop 32 = p.right.toList := List.drop_left' Vector.length_toList
  simp only [halves, hlen, ↓reduceDIte, htake, hdrop, Vector.toList, Array.toArray_toList,
    Vector.mk_toArray]

/-- The row with its salt that the bytes of a leaf are, at a given position: the first 32 bytes
are the salt, and the rest is a field element for each 16 bytes. -/
def rowOfBytes (position : ℕ) (bytes : List UInt8) : Option OpenedRow :=
  if h : 32 ≤ bytes.length then
    (ByteCodec.decodeList ((bytes.length - 32) / ByteCodec.width F128) (bytes.drop 32)).map
      fun row =>
        { position := position, row := row, salt := ⟨(bytes.take 32).toArray, by simp [h]⟩ }
  else none

/-- The bytes that `hash_salted_leaf` hashes give back the row and its salt. -/
theorem rowOfBytes_bytes (r : OpenedRow) : rowOfBytes r.position r.bytes = some r := by
  have hlen : r.bytes.length = 32 + r.row.length * ByteCodec.width F128 := by
    simp [OpenedRow.bytes]
  have hwidth : 0 < ByteCodec.width F128 := by simp
  have hcount : (r.bytes.length - 32) / ByteCodec.width F128 = r.row.length := by
    rw [hlen, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hwidth]
  have htake : r.bytes.take 32 = r.salt.toList := List.take_left' Vector.length_toList
  have hdrop : r.bytes.drop 32 = ByteCodec.encodeList r.row :=
    List.drop_left' Vector.length_toList
  have hle : 32 ≤ r.bytes.length := by omega
  simp only [rowOfBytes, hle, ↓reduceDIte, hcount, hdrop, ByteCodec.decodeList_encodeList,
    Option.map_some, htake, Vector.toList, Array.toArray_toList, Vector.mk_toArray]

/-- The digest at `position`, `depth` levels below the root, in the tree that the log spells out.
One level down from a digest is a half of the first query to the node oracle that the digest
answers: the left half at an even position. -/
def digestAt (log : blake3.Log) (root : Digest) : ℕ → ℕ → Option Digest
  | 0, _ => some root
  | depth + 1, position =>
    (digestAt log root depth (position / 2)).bind fun parent =>
      (preimage log .merkleNode parent).bind fun bytes =>
        (halves bytes).map fun children =>
          if position % 2 = 0 then children.1 else children.2

/-- **The row that a root commits to at a position**, in a tree of `2 ^ height` rows, by a log of
queries with their answers: the row and salt that the first query to the leaf oracle is, among
those that the digest at the position answers. There is none if the position is out of range, or
if the log lacks a query on the way down or at the bottom. -/
def committedRow (log : blake3.Log) (root : Digest) (height position : ℕ) : Option OpenedRow :=
  if position < 2 ^ height then
    (digestAt log root height position).bind fun leaf =>
      (preimage log .merkleSaltedLeaf leaf).bind fun bytes => rowOfBytes position bytes
  else none

/-- The two halves of the bytes of an inner node, as a list. -/
def halvesList (bytes : List UInt8) : List Digest :=
  match halves bytes with
  | some children => [children.1, children.2]
  | none => []

/-- **The digests that a log and a root fix**: the root, and the two halves of each query to the
node oracle in the log. -/
def fixedDigests (log : blake3.Log) (root : Digest) : List Digest :=
  root :: (entriesOf log .merkleNode).flatMap fun entry => halvesList entry.1

/-- Every digest of the tree that the log spells out is fixed. -/
theorem digestAt_mem_fixedDigests {log : blake3.Log} {root : Digest} {depth position : ℕ}
    {digest : Digest} (h : digestAt log root depth position = some digest) :
    digest ∈ fixedDigests log root := by
  cases depth with
  | zero =>
    rw [digestAt] at h
    cases h
    exact List.mem_cons_self
  | succ depth =>
    rw [digestAt] at h
    obtain ⟨parent, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bytes, hpre, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨children, hhalves, rfl⟩ := Option.map_eq_some_iff.mp h
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨(bytes, parent), mem_entriesOf.mpr (mem_of_preimage hpre), ?_⟩)
    have hlist : halvesList bytes = [children.1, children.2] := by
      simp only [halvesList, hhalves]
    change _ ∈ halvesList bytes
    rw [hlist]
    split <;> simp

/-- The targets of a hit on a Merkle tree: for a query to the leaf oracle or to the node oracle,
the given digests. -/
def digestTargets (digests : List Digest) : (x : blake3.Query) → Set (blake3.range x.1)
  | ⟨.merkleSaltedLeaf, _⟩ => {digest | digest ∈ digests}
  | ⟨.merkleNode, _⟩ => {digest | digest ∈ digests}
  | _ => ∅

/-! ## What an accepted check opens -/

/-- More queries after the same ones. -/
theorem append_subset_append {α : Type*} {known queries queries' : List α}
    (h : queries ⊆ queries') : known ++ queries ⊆ known ++ queries' := fun _ hx =>
  (List.mem_append.mp hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (h hx)

section

variable {O : blake3.Tables} {log : blake3.Log} {root : Digest}

/-- One level down from a committed digest whose preimage in the log is a pair of children is
the child at the position. -/
theorem digestAt_succ {depth position : ℕ} {p : Parent}
    (hparent : digestAt log root depth (position / 2) = some (O .merkleNode p.bytes))
    (hpre : preimage log .merkleNode (O .merkleNode p.bytes) = some p.bytes) :
    digestAt log root (depth + 1) position = some (p.child position) := by
  rw [digestAt, hparent]
  change (preimage log .merkleNode (O .merkleNode p.bytes)).bind _ = _
  rw [hpre]
  change (halves p.bytes).map _ = _
  rw [halves_bytes]
  rfl

/-- A row is the committed one at its position if its leaf's digest is the committed one there
and the log's preimage of that digest is the row. -/
theorem committedRow_eq {height : ℕ} {r : OpenedRow} (hlt : r.position < 2 ^ height)
    (hleaf : digestAt log root height r.position = some (O .merkleSaltedLeaf r.bytes))
    (hpre : preimage log .merkleSaltedLeaf (O .merkleSaltedLeaf r.bytes) = some r.bytes) :
    committedRow log root height r.position = some r := by
  rw [committedRow, ite_eq_left hlt, hleaf]
  change (preimage log .merkleSaltedLeaf (O .merkleSaltedLeaf r.bytes)).bind _ = _
  rw [hpre]
  exact rowOfBytes_bytes r

/-- The check accepts nodes only at positions in range. -/
theorem position_lt_of_verify {height : ℕ} {nodes : List Node} {siblings : List Digest}
    (h : (Merkle.verify root height nodes siblings).runTables O = true) :
    ∀ n ∈ nodes, n.position < 2 ^ height := by
  unfold Merkle.verify at h
  split at h
  · rename_i hvalid
    exact hvalid.2
  · cases h

end

/-- A climb that reaches the root from a node whose digest is not the committed one at its
position computes a collision of the node oracle, or a hit. The search goes up from the node. If
the parent's digest is not the committed one either, it goes on from the parent. If it is, then
the parent's two children are not the preimage that the log gives, and `breakOfPreimage` says
what they are instead. At the top the digest is the root, which is committed. -/
def breakOfClimb (O : blake3.Tables) {log : blake3.Log} (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2)
    {root : Digest} :
    (height : ℕ) → {nodes : List Node} → {siblings : List Digest} → {n : Node} → n ∈ nodes →
    Reaches O root height nodes siblings →
    digestAt log root height n.position ≠ some n.digest →
    Collision O .merkleNode (log.keys ++ (climb height nodes siblings).queries O) ⊕
      Hit O (digestTargets (fixedDigests log root)) log.keys
        ((climb height nodes siblings).queries O)
  | 0, _, _, _, hn, hreach, hne =>
    absurd (by
      obtain ⟨_, hrun, htop⟩ := hreach
      cases hrun
      rw [digestAt, htop _ hn]) hne
  | height + 1, nodes, siblings, n, hn, hreach, hne =>
    match h₁ : pairUp nodes siblings with
    | some (parents, rest) =>
      let p := parents.chooseX
        (fun p => p.position = n.position / 2 ∧ p.child n.position = n.digest)
        (exists_parent h₁ hn)
      if hparent : digestAt log root height (n.position / 2) = some (p.1.node O).digest then
        breakOfPreimage O hlog (i := .merkleNode) (t := p.1.bytes)
          (by
            simp only [climb_succ h₁, queries_bind, queries_mapM', Parent.queries_hash,
              List.mem_append, List.mem_flatMap, List.mem_singleton]
            exact Or.inl ⟨p.1, p.2.1, rfl⟩)
          (digestAt_mem_fixedDigests hparent)
          (fun hpre => hne (by rw [digestAt_succ hparent hpre, p.2.2.2]))
      else
        have hsub : (climb height (parents.map (Parent.node O)) rest).queries O ⊆
            (climb (height + 1) nodes siblings).queries O := by
          intro x hx
          simp only [climb_succ h₁, queries_bind, runTables_mapM', Parent.runTables_hash,
            List.mem_append]
          exact Or.inr hx
        match breakOfClimb O hlog height (List.mem_map_of_mem (f := Parent.node O) p.2.1)
            (by obtain ⟨_, _, h, hreach⟩ := hreach.next; cases h₁.symm.trans h; exact hreach)
            (by
              rw [show (p.1.node O).position = n.position / 2 from p.2.2.1]
              exact hparent) with
        | .inl c => .inl (c.mono (append_subset_append hsub))
        | .inr hit => .inr (hit.mono hsub)
    | none => absurd hreach.next (by simp [h₁])

/-- **Extraction, break derived.** Take a log that the oracles answered as it says. If the check
accepts an opening against a root, then *either* each opened row is the row that the root commits
to at its position, by that log, *or* the run computes a collision of the leaf oracle or of the
node oracle among the queries of the log and of the check, or a hit: a query of the check that is
not in the log, whose answer is one of `fixedDigests`. -/
def breakOfOpening (O : blake3.Tables) {log : blake3.Log} (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2)
    {root : Digest} {height : ℕ} {o : Opening} (h : (o.verify root height).runTables O = true)
    {r : OpenedRow} (hr : r ∈ o.rows) (hne : committedRow log root height r.position ≠ some r) :
    let queries := (o.verify root height).queries O
    Collision O .merkleSaltedLeaf (log.keys ++ queries) ⊕
      Collision O .merkleNode (log.keys ++ queries) ⊕
        Hit O (digestTargets (fixedDigests log root)) log.keys queries :=
  have hv := (o.runTables_verify root height).symm.trans h
  if hleaf : digestAt log root height r.position = some (r.node O).digest then
    match breakOfPreimage O hlog (i := .merkleSaltedLeaf) (t := r.bytes)
        (queries := (o.verify root height).queries O)
        (by
          simp only [Opening.queries_verify, List.mem_append, List.mem_map]
          exact Or.inl ⟨r, hr, rfl⟩)
        (targets := digestTargets (fixedDigests log root)) (digestAt_mem_fixedDigests hleaf)
        (fun hpre => hne (committedRow_eq
          (position_lt_of_verify hv _ (List.mem_map_of_mem (f := OpenedRow.node O) hr))
          hleaf hpre)) with
    | .inl c => .inl c
    | .inr hit => .inr (.inr hit)
  else
    have hsub : (climb height (o.rows.map (OpenedRow.node O)) o.siblings).queries O ⊆
        (o.verify root height).queries O := by
      intro x hx
      simp only [Opening.queries_verify, List.mem_append]
      exact Or.inr (queries_climb_subset hv hx)
    match breakOfClimb O hlog height (List.mem_map_of_mem (f := OpenedRow.node O) hr)
        (reaches_of_verify hv) hleaf with
    | .inl c => .inr (.inl (c.mono (append_subset_append hsub)))
    | .inr hit => .inr (.inr (hit.mono hsub))

end PQZcash.Hinoki.Beep

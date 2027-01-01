module

public import PQZcash.Hinoki.Common.Opening

@[expose] public section

/-!
# The unsalted S1 commitment

The first tree uses a different oracle from the second. Read the row directly
from the bytes of a leaf query. The inner nodes are unchanged, so the same
argument up the authentication path works for both trees.
-/

namespace PQZcash.Hinoki.Common

open CompPoly PQZcash.Fields Beep Merkle
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

def firstNode (O : blake3.Tables) (row : OpenedRow) : Node :=
  ⟨row.position, O .merkleLeaf (ByteCodec.encodeList row.row)⟩

def firstHashes (O : blake3.Tables) (root : Digest) (height : ℕ) (o : Merkle.Opening) :
    List blake3.Query :=
  (o.rows.map fun r => ⟨.merkleLeaf, ByteCodec.encodeList r.row⟩) ++
    (Merkle.verify root height (o.rows.map (firstNode O)) o.siblings).queries O

theorem nodes_zip (O : blake3.Tables) (indices : List ℕ) (rows : List (List F128)) :
    ((indices.zip rows).mapM' leaf).runTables O =
      (openedRows indices rows (List.replicate indices.length (Vector.replicate 32 0))).map
        (firstNode O) := by
  rw [runTables_mapM']
  induction indices generalizing rows with
  | nil => simp [openedRows]
  | cons i indices ih =>
    cases rows with
    | nil => simp [openedRows]
    | cons row rows =>
      rw [List.zip_cons_cons, List.map_cons, ih, List.length_cons, List.replicate_succ,
        openedRows, List.map_cons]
      rfl

theorem FirstVerified.checked {O : blake3.Tables} {p : Policy} {sec : Security}
    {root : Digest} {o : Merkle.Opening} (h : FirstVerified O p sec root o) :
    (Merkle.verify root sec.positions.log2 (o.rows.map (firstNode O)) o.siblings).runTables O
        = true ∧ o.rows.length = sec.queries ∧
      ∀ r ∈ o.rows, r.row.length = 2 ^ p.first.lanesLog := by
  obtain ⟨indices, rows, hi, hr, hw, he, hcheck⟩ := h
  rw [nodes_zip, ← he] at hcheck
  refine ⟨hcheck, ?_, ?_⟩
  · rw [he, length_openedRows hr (List.length_replicate ..), hi]
  · rw [he]
    exact fun r hm => hw _ (of_mem_openedRows hm).2

/-- Read the first logged leaf with the digest on the path. A missing or
malformed opening gives the all-zero row of the correct width. -/
def firstWord (log : blake3.Log) (root : Digest) (code : Code) :
    Fin code.positions → List F128 :=
  fun i =>
    let row := do
      let hash ← digestAt log root code.positions.log2 i.val
      let bytes ← preimage log .merkleLeaf hash
      ByteCodec.decodeList code.lanes bytes
    match row with
    | some values => if values.length = code.lanes then values else List.replicate code.lanes 0
    | none => List.replicate code.lanes 0

theorem length_firstWord (log : blake3.Log) (root : Digest) (code : Code)
    (i : Fin code.positions) : (firstWord log root code i).length = code.lanes := by
  simp only [firstWord]
  split
  · split
    · assumption
    · simp
  · simp

def leafTargets (digests : List Digest) : (x : blake3.Query) → Set (blake3.range x.1)
  | ⟨.merkleLeaf, _⟩ => {digest | digest ∈ digests}
  | _ => ∅

/-- The two possible collisions and two possible fresh hits. Both targets
depend only on the log and the root fixed before the opening. -/
def FirstBroken (O : blake3.Tables) (log : blake3.Log) (root : Digest)
    (code : Code) (o : Merkle.Opening) : Prop :=
  let qs := firstHashes O root code.positions.log2 o
  let digests := fixedDigests log root
  Nonempty (Collision O .merkleLeaf (log.keys ++ qs) ⊕ Collision O .merkleNode (log.keys ++ qs) ⊕
    Hit O (leafTargets digests) log.keys qs ⊕ Hit O (digestTargets digests) log.keys qs)

/-- The first tree opens the word computed from the log, except for an
explicit Merkle collision or a fresh hit on a previously fixed digest. -/
theorem firstWord_or_broken {O : blake3.Tables} {log : blake3.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) {root : Digest} {code : Code}
    {o : Merkle.Opening}
    (hv : (Merkle.verify root code.positions.log2 (o.rows.map (firstNode O))
      o.siblings).runTables O = true) (hw : ∀ r ∈ o.rows, r.row.length = code.lanes) :
    OpensWord (firstWord log root code) o ∨ FirstBroken O log root code o := by
  by_cases hopen : OpensWord (firstWord log root code) o
  · exact .inl hopen
  right
  unfold OpensWord at hopen
  push Not at hopen
  obtain ⟨r, hr, hne⟩ := hopen
  have hn := List.mem_map_of_mem (f := firstNode O) hr
  have hlt : r.position < code.positions := by
    have hp := position_lt_of_verify hv _ hn
    rwa [Code.positions, Nat.log2_two_pow] at hp
  let qs := firstHashes O root code.positions.log2 o
  by_cases hd : digestAt log root code.positions.log2 r.position = some (firstNode O r).digest
  · have hpre : preimage log .merkleLeaf (firstNode O r).digest ≠
        some (ByteCodec.encodeList r.row) := by
      intro hp
      apply hne hlt
      simp only [firstWord, hd, Bind.bind, Option.bind, hp, ← hw r hr,
        ByteCodec.decodeList_encodeList, ↓reduceIte]
    rcases breakOfPreimage O hlog (i := .merkleLeaf) (t := ByteCodec.encodeList r.row)
        (queries := qs) (List.mem_append_left _ (List.mem_map_of_mem hr))
        (targets := leafTargets (fixedDigests log root)) (digestAt_mem_fixedDigests hd) hpre with
      coll | hit
    · exact ⟨.inl coll⟩
    · exact ⟨.inr (.inr (.inl hit))⟩
  · have hsub : (climb code.positions.log2 (o.rows.map (firstNode O)) o.siblings).queries O
        ⊆ qs := fun _ hx => List.mem_append_right _ (queries_climb_subset hv hx)
    rcases breakOfClimb O hlog _ hn (reaches_of_verify hv) hd with coll | hit
    · exact ⟨.inr (.inl (coll.mono (append_subset_append hsub)))⟩
    · exact ⟨.inr (.inr (.inr (hit.mono hsub)))⟩

end PQZcash.Hinoki.Common

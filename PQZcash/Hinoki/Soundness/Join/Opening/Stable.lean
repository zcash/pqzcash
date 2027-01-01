module

public import PQZcash.Hinoki.Soundness.Beep

@[expose] public section

/-!
# The word that a root commits to, by a log and by a longer one

The word that a root commits to is read from a log of queries with their answers
(`Beep.committedWord`). The set of a challenge of the opening is a set for that word, and it is
fixed before the challenge only if the word is read from the queries before the challenge. The
committed message of a run is read from the whole log of the run. This file relates the two.

## The statement

A log is a list with the newest query first, so `new ++ old` is the log `old` with the later
queries `new`. `committedWord_append_or_unstable`: for oracles that answered both parts as they
say, *either* the longer log gives the root the same word as `old` does, *or* the extraction is
`Unstable`: two queries of the two parts are a collision of rows or of inner nodes, or a query
of `new` that is not in `old` has an answer among the digests that `old` and the root fix
(`Beep.fixedDigests`). That is the break of `Beep.breakOfOpening`, with the later queries in
the place of the Merkle check's.

## Why

The walk down from the root takes, at each digest, the newest query that the digest answers
(`Beep.preimage`). A later query changes the walk only if it answers a digest of the walk. If
`old` has a query with that answer too, the two collide. If it has none, the later query hit a
digest that was fixed before it was asked.

## What is proved, and what is not

Proved: the statement, for one preimage (`preimage_append_or_break`), a digest of the walk
(`digestAt_append_or_break`), a row (`committedRow_append_or_unstable`) and the word.

Not proved here: the chance of an unstable extraction. It is that of a collision, and of a hit for
each later query. The composition bounds it: an unstable extraction at a query that holds the root
is one of the events of two queries (`Composition.events_of_unstable_of_root`), each with chance at
most `pairError` of the budget (`Composition.pairEvents_le`).

## The break as a property

`Unstable` says that a break exists, and so do `Broken` of
`PQZcash/Hinoki/Soundness/Join/Opening/Run.lean` and the conclusion of `Beep.opensWord_or_break`,
though `Beep.breakOfOpening` computes one. What takes them is an event of the log, whose chance the
composition bounds, and an event is a property. The break that the top theorem returns as data is
not this one: `Composition.breakOf` finds the two queries again by a search through the log
(`PQZcash/Hinoki/Soundness/Composition/Find/Break.lean`).
-/

namespace PQZcash.Hinoki.Beep.Join

open CompPoly PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Oracle.OracleSpec.Log (entriesOf)
open PQZcash.Hinoki.Merkle

/-! ## A preimage -/

section Oracle

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]

/-- The queries to an oracle in a log with later queries: those of the later ones, and then
those of the log. -/
theorem entriesOf_append (new old : spec.Log) (i : ι) :
    entriesOf (new ++ old) i = entriesOf new i ++ entriesOf old i := by
  rw [entriesOf, List.filterMap_append]
  rfl

variable [∀ i, DecidableEq (spec.range i)]

/-- The preimage that a log with later queries gives is the one among the later queries, if
there is one, and the log's if not. -/
theorem preimage_append (new old : spec.Log) (i : ι) (r : spec.range i) :
    preimage (new ++ old) i r = (preimage new i r).or (preimage old i r) := by
  rw [preimage, entriesOf_append, List.find?_append]
  cases hnew : (entriesOf new i).find? fun entry => entry.2 = r with
  | none => simp [preimage, hnew]
  | some entry => simp [preimage, hnew]

variable [∀ i, DecidableEq (spec.domain i)]

/-- **A preimage, by a log and by a longer one.** For oracles that answered both parts as they
say, and an answer that is a target of every query to its oracle: *either* the longer log gives
the answer the preimage that the log gives, *or* a later query has that answer, and it collides
with a query of the log or is a hit. -/
theorem preimage_append_or_break (O : spec.Tables) {old new : spec.Log}
    (hold : ∀ e ∈ old, O e.1.1 e.1.2 = e.2) (hnew : ∀ e ∈ new, O e.1.1 e.1.2 = e.2) (i : ι)
    (r : spec.range i) {targets : (x : spec.Query) → Set (spec.range x.1)}
    (htarget : ∀ t, r ∈ targets ⟨i, t⟩) :
    preimage (new ++ old) i r = preimage old i r
      ∨ Nonempty (Collision O i (old.keys ++ new.keys) ⊕ Hit O targets old.keys new.keys) := by
  rw [preimage_append]
  cases hlater : preimage new i r with
  | none => exact Or.inl rfl
  | some t =>
    have hmem := mem_of_preimage hlater
    have hanswer : O i t = r := hnew _ hmem
    by_cases heq : preimage old i r = some t
    · exact Or.inl (by rw [heq]; rfl)
    · exact Or.inr ⟨breakOfPreimage O hold (i := i) (t := t) (queries := new.keys)
        (List.mem_keys_of_mem hmem) (targets := targets) (by rw [hanswer]; exact htarget t)
        (by rw [hanswer]; exact heq)⟩

end Oracle

/-! ## The walk down from the root -/

/-- **A digest of the walk, by a log and by a longer one**: *either* the longer log gives the
position the digest that the log gives, *or* a later query collides with a query of the log at
the node oracle, or is a hit on a digest that the log and the root fix. -/
theorem digestAt_append_or_break (O : blake3.Tables) {old new : blake3.Log}
    (hold : ∀ e ∈ old, O e.1.1 e.1.2 = e.2) (hnew : ∀ e ∈ new, O e.1.1 e.1.2 = e.2)
    (root : Digest) : ∀ depth position,
    digestAt (new ++ old) root depth position = digestAt old root depth position
      ∨ Nonempty (Collision O .merkleNode (old.keys ++ new.keys)
        ⊕ Hit O (digestTargets (fixedDigests old root)) old.keys new.keys)
  | 0, _ => Or.inl rfl
  | depth + 1, position => by
    rcases digestAt_append_or_break O hold hnew root depth (position / 2) with hparent | hbreak
    · rw [digestAt, digestAt, hparent]
      cases hdigest : digestAt old root depth (position / 2) with
      | none => exact Or.inl rfl
      | some parent =>
        rcases preimage_append_or_break O hold hnew .merkleNode parent
            (targets := digestTargets (fixedDigests old root))
            (fun _ => digestAt_mem_fixedDigests hdigest) with hpre | hbreak
        · refine Or.inl ?_
          change (preimage (new ++ old) .merkleNode parent).bind _
            = (preimage old .merkleNode parent).bind _
          rw [hpre]
        · exact Or.inr hbreak
    · exact Or.inr hbreak

/-- **The extraction is unstable**, against the oracles `O`, for a log `old`, later queries
`new` and a root: two queries of the two parts are a collision of rows or of inner nodes, or a
query of `new` that is not in `old` has an answer among the digests that `old` and the root fix
(`Beep.fixedDigests`). It says that a break exists, and is not the break as data
(`§ The break as a property` in the module docstring). -/
def Unstable (O : blake3.Tables) (old new : blake3.Log) (root : Digest) : Prop :=
  Nonempty
    (Collision O .merkleSaltedLeaf (old.keys ++ new.keys)
      ⊕ Collision O .merkleNode (old.keys ++ new.keys)
        ⊕ Hit O (digestTargets (fixedDigests old root)) old.keys new.keys)

/-- An unstable extraction stays unstable with more later queries. -/
theorem Unstable.mono {O : blake3.Tables} {old new new' : blake3.Log} {root : Digest}
    (h : Unstable O old new root) (hsub : new.keys ⊆ new'.keys) : Unstable O old new' root := by
  obtain ⟨hbreak⟩ := h
  have hkeys : old.keys ++ new.keys ⊆ old.keys ++ new'.keys := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (hsub hx)
  rcases hbreak with collision | collision | hit
  · exact ⟨.inl (collision.mono hkeys)⟩
  · exact ⟨.inr (.inl (collision.mono hkeys))⟩
  · exact ⟨.inr (.inr (hit.mono hsub))⟩

/-- **A committed row, by a log and by a longer one**: *either* the longer log gives the
position the row that the log gives, *or* the extraction is unstable. -/
theorem committedRow_append_or_unstable (O : blake3.Tables) {old new : blake3.Log}
    (hold : ∀ e ∈ old, O e.1.1 e.1.2 = e.2) (hnew : ∀ e ∈ new, O e.1.1 e.1.2 = e.2)
    (root : Digest) (height position : ℕ) :
    committedRow (new ++ old) root height position = committedRow old root height position
      ∨ Unstable O old new root := by
  unfold committedRow
  split
  · rcases digestAt_append_or_break O hold hnew root height position with hleaf | ⟨hbreak⟩
    · rw [hleaf]
      cases hdigest : digestAt old root height position with
      | none => exact Or.inl rfl
      | some leaf =>
        rcases preimage_append_or_break O hold hnew .merkleSaltedLeaf leaf
            (targets := digestTargets (fixedDigests old root))
            (fun _ => digestAt_mem_fixedDigests hdigest) with hpre | ⟨hbreak⟩
        · refine Or.inl ?_
          change (preimage (new ++ old) .merkleSaltedLeaf leaf).bind _
            = (preimage old .merkleSaltedLeaf leaf).bind _
          rw [hpre]
        · rcases hbreak with collision | hit
          · exact Or.inr ⟨.inl collision⟩
          · exact Or.inr ⟨.inr (.inr hit)⟩
    · rcases hbreak with collision | hit
      · exact Or.inr ⟨.inr (.inl collision)⟩
      · exact Or.inr ⟨.inr (.inr hit)⟩
  · exact Or.inl rfl

/-- **The word that a root commits to, by a log and by a longer one.** For oracles that
answered both parts as they say: *either* the longer log gives the root the word that the log
gives it, *or* the extraction is unstable. -/
theorem committedWord_append_or_unstable (O : blake3.Tables) {old new : blake3.Log}
    (hold : ∀ e ∈ old, O e.1.1 e.1.2 = e.2) (hnew : ∀ e ∈ new, O e.1.1 e.1.2 = e.2)
    (root : Digest) (code : Code) :
    committedWord (new ++ old) root code = committedWord old root code
      ∨ Unstable O old new root := by
  by_cases hrows : ∀ position : Fin code.positions,
      committedRow (new ++ old) root code.positions.log2 position
        = committedRow old root code.positions.log2 position
  · refine Or.inl (funext fun position => ?_)
    unfold committedWord
    rw [hrows position]
  · obtain ⟨position, hne⟩ := not_forall.mp hrows
    exact Or.inr
      ((committedRow_append_or_unstable O hold hnew root code.positions.log2 position).resolve_left
        hne)

end PQZcash.Hinoki.Beep.Join

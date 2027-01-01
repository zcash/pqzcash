module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
public import PQZcash.Oracle.Scan

@[expose] public section

/-!
# Finders of a property of a log

`Breaks classes pairs log` says that a log has the property of one of the classes or one of the
events of two answers. A reduction returns it as data by a finder for each class and event.

* `Finder Bad`: what a class or an event needs beside its property to be returned with what it
  is made of: a type of witnesses in a log, a scan that is computed and returns one, and the two
  lemmas that a witness gives the property and that the scan finds one when the property holds.
  `Finder.ofHits` makes one from a `Bool` test of the bad answers of a class of `Log.Hits`, with
  the entry of the log as witness (`Log.HitAt`), and `Finder.ofProjCollision` and
  `Finder.ofCollision` from an oracle and a projection, with the two entries as witness
  (`Log.CollisionAt`).
* The three events of `pairEvents` that are two answers that agree, with their finders:
  `transcriptHalfFinder` (the first halves of two answers of the transcript oracle),
  `saltedLeafFinder` and `nodeFinder` (two answers of the oracle of salted leaves, of nodes).

The finders are joined, with the place of what they find, in
`PQZcash/Hinoki/Soundness/Composition/Find/Join.lean`, and the break of a log is returned by
`breakOf` (`PQZcash/Hinoki/Soundness/Composition/Find/Break.lean`).
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec

/-! ## Finders -/

/-- **A finder for a property of a log**: a type of witnesses of the property in a log, a scan
that returns one, a witness gives the property, and the scan finds one when the property
holds. -/
structure Finder (Bad : blake3.Log → Prop) where
  /-- The witnesses in a log. -/
  Witness : blake3.Log → Type
  /-- The scan. -/
  find : (log : blake3.Log) → Option (Witness log)
  /-- A witness gives the property. -/
  sound : ∀ {log}, Witness log → Bad log
  /-- The scan finds a witness when the property holds. -/
  complete : ∀ {log}, Bad log → (find log).isSome

/-- The scan of a finder finds a witness exactly when the property holds. -/
theorem Finder.isSome_find_iff {Bad : blake3.Log → Prop} (F : Finder Bad) (log : blake3.Log) :
    (F.find log).isSome ↔ Bad log := by
  refine ⟨fun h => ?_, F.complete⟩
  obtain ⟨w, -⟩ := Option.isSome_iff_exists.mp h
  exact F.sound w

/-- **A finder for a class of bad answers**: the entry of the log whose answer was bad, found by a
`Bool` test that takes exactly the bad answers. -/
def Finder.ofHits {Bad : blake3.Log → Prop}
    (bad : (log : blake3.Log) → (x : blake3.Query) → Set (blake3.range x.1))
    (test : blake3.Log → (x : blake3.Query) → blake3.range x.1 → Bool)
    (test_iff : ∀ log x r, test log x r = true ↔ r ∈ bad log x)
    (hBad : ∀ log, Bad log ↔ Log.Hits bad log) : Finder Bad where
  Witness := Log.HitAt bad
  find := Log.findHit bad test fun l x r => (test_iff l x r).mp
  sound w := (hBad _).mpr w.hits
  complete h := (Log.isSome_findHit_iff test_iff _).mpr ((hBad _).mp h)

/-- **A finder for two answers that agree under a projection**: the two entries. -/
def Finder.ofProjCollision {Bad : blake3.Log → Prop} (i : Blake3Oracle) {β : Type}
    [DecidableEq β] (f : blake3.range i → β) (hBad : ∀ log, Bad log ↔ Log.HasProjCollision log i f) :
    Finder Bad where
  Witness log := Log.CollisionAt log i f
  find log := Log.findProjCollision log i f
  sound c := (hBad _).mpr c.hasProjCollision
  complete h := (Log.isSome_findProjCollision_iff _ i f).mpr ((hBad _).mp h)

/-- **A finder for two answers that are the same**: the two entries. -/
def Finder.ofCollision {Bad : blake3.Log → Prop} (i : Blake3Oracle)
    (hBad : ∀ log, Bad log ↔ Log.HasCollision log i) : Finder Bad where
  Witness log := Log.CollisionAt log i id
  find log := Log.findCollision log i
  sound c := (hBad _).mpr ((Log.hasCollision_iff_hasProjCollision _ i).mpr c.hasProjCollision)
  complete h := (Log.isSome_findCollision_iff _ i).mpr ((hBad _).mp h)

/-! ## The events of `pairEvents` that are two answers that agree -/

/-- The finder of the first event of `pairEvents`: the two entries of the transcript oracle. -/
def transcriptHalfFinder : Finder (pairEvents.get ⟨0, by decide⟩) :=
  Finder.ofProjCollision .transcript Transcript.half fun _ => Iff.rfl

/-- The finder of the third event of `pairEvents`: the two entries of salted leaves. -/
def saltedLeafFinder : Finder (pairEvents.get ⟨2, by decide⟩) :=
  Finder.ofCollision .merkleSaltedLeaf fun _ => Iff.rfl

/-- The finder of the fourth event of `pairEvents`: the two entries of nodes. -/
def nodeFinder : Finder (pairEvents.get ⟨3, by decide⟩) :=
  Finder.ofCollision .merkleNode fun _ => Iff.rfl

end PQZcash.Hinoki.Composition

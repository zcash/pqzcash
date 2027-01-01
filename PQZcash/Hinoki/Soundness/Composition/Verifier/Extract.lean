module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Game
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Queries
public import PQZcash.Hinoki.Soundness.Join.Opening.Verify

@[expose] public section

/-!
# The extractor reads the same message from the game's log and from the log with the binding
points first

The composition reads the committed message of a run from the log of the game that asks for the
binding points first (`pointsFirst scales key A`), with `Beep.Join.messageOfBytes`. The knowledge
soundness statement wants it from the log of the game itself. This file shows that the two logs
give the same message, for a run that the verifier accepts.

* `entriesOf_record_filter`: what a log records of one oracle depends only on the queries to
  that oracle.
* `entriesOf_logOf_pointsFirst`: the log of the game with the binding points first has, for each
  oracle but the transcript oracle, the answers of the game's log: the queries that it adds are
  queries to the transcript oracle.
* `committedWord_congr`: the word that a root commits to depends on a log only by its answers
  of the two Merkle oracles.
* `messageOfBytes_pointsFirst`: for a run that the verifier accepts, the message of the proof's
  bytes is the same by both logs. The binding points are read from queries that the verifier
  asks itself, which both logs hold with the oracles' answers.

## What is proved

The statements, against every fixed oracles. Nothing here is about a chance.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep.Join (messageOfBytes)
open Beep (preimage)
open PQZcash.Oracle.OracleSpec.Log (entriesOf mem_entriesOf)

variable {scales : ℕ}

/-! ## What a log records of one oracle -/

/-- An entry of another oracle adds nothing to what a log has of an oracle. -/
theorem entriesOf_cons_of_ne {i : Blake3Oracle} (e : Σ x : blake3.Query, blake3.range x.1)
    (log : blake3.Log) (h : e.1.1 ≠ i) : entriesOf (e :: log) i = entriesOf log i := by
  simp [entriesOf, h]

/-- An entry of an oracle comes first in what a log has of it. -/
theorem entriesOf_cons_self {i : Blake3Oracle} (t : blake3.domain i) (r : blake3.range i)
    (log : blake3.Log) :
    entriesOf ((⟨⟨i, t⟩, r⟩ : Σ x : blake3.Query, blake3.range x.1) :: log) i
      = (t, r) :: entriesOf log i := by
  simp [entriesOf]

/-- A query of an oracle is in a log exactly if it is among what the log has of the oracle. -/
theorem isSome_dlookup_iff {i : Blake3Oracle} (t : blake3.domain i) (log : blake3.Log) :
    (log.dlookup ⟨i, t⟩).isSome ↔ ∃ r, (t, r) ∈ entriesOf log i := by
  rw [List.dlookup_isSome, List.mem_keys]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, mem_entriesOf.mpr hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, mem_entriesOf.mp hr⟩

/-- **What a log records of one oracle depends only on the queries to that oracle**: recording
other queries changes nothing of it. -/
theorem entriesOf_record_filter (O : blake3.Tables) (i : Blake3Oracle) :
    ∀ (xs : List blake3.Query) (log log' : blake3.Log),
      entriesOf log i = entriesOf log' i →
        entriesOf (record O xs log) i
          = entriesOf (record O (xs.filter fun x => decide (x.1 = i)) log') i
  | [], _, _, h => h
  | ⟨j, t⟩ :: xs, log, log', h => by
    by_cases hj : j = i
    · subst hj
      have hsome : (log.dlookup ⟨j, t⟩).isSome = (log'.dlookup ⟨j, t⟩).isSome := by
        rw [Bool.eq_iff_iff, isSome_dlookup_iff, isSome_dlookup_iff, h]
      rw [List.filter_cons_of_pos (by simp)]
      simp only [record]
      cases hl : log.dlookup ⟨j, t⟩ with
      | some r =>
        rw [hl] at hsome
        obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hsome.symm
        rw [hr']
        exact entriesOf_record_filter O j xs log log' h
      | none =>
        rw [hl] at hsome
        have hl' : log'.dlookup ⟨j, t⟩ = none := by
          cases h' : log'.dlookup ⟨j, t⟩ with
          | none => rfl
          | some _ => rw [h'] at hsome; exact absurd hsome (by simp)
        rw [hl']
        refine entriesOf_record_filter O j xs _ _ ?_
        rw [entriesOf_cons_self, entriesOf_cons_self, h]
    · rw [List.filter_cons_of_neg (by simpa using hj)]
      simp only [record]
      split
      · exact entriesOf_record_filter O i xs log log' h
      · refine entriesOf_record_filter O i xs _ log' ?_
        rw [entriesOf_cons_of_ne _ _ hj, h]

/-- What a log records of an oracle is what it records of the queries to that oracle alone. -/
theorem entriesOf_record_eq (O : blake3.Tables) (i : Blake3Oracle) {xs ys : List blake3.Query}
    (h : (xs.filter fun x => decide (x.1 = i)) = ys.filter fun x => decide (x.1 = i)) :
    entriesOf (record O xs []) i = entriesOf (record O ys []) i := by
  rw [entriesOf_record_filter O i xs [] [] rfl, h,
    ← entriesOf_record_filter O i ys [] [] rfl]

/-! ## The two logs -/

/-- Extra transcript queries preserve the recorded answers of every other oracle. -/
theorem entriesOf_intercept {α : Type} (pre : blake3.Query → Blake3Comp Unit)
    (G : Blake3Comp α) (O : blake3.Tables)
    (h : ∀ x z, z ∈ (pre x).queries O → z.1 = .transcript)
    {i : Blake3Oracle} (hi : i ≠ .transcript) :
    entriesOf ((intercept pre G).logFrom O []) i = entriesOf (G.logFrom O []) i := by
  rw [logFrom_eq_record, logFrom_eq_record, queries_intercept]
  refine entriesOf_record_eq O i ?_
  generalize (G).queries O = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_append]
    have hpre : ((pre x).queries O).filter (fun y => decide (y.1 = i)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun z hz => ?_
      simpa [h x z hz] using hi.symm
    rw [hpre, List.nil_append, ← List.filter_append]
    rfl

/-- **The log of the game with the binding points first has the game's answers of every oracle
but the transcript oracle.** The queries that it adds are those of the binding points, which
are queries to the transcript oracle. -/
theorem entriesOf_logOf_pointsFirst (key : Key) (A : Adversary) (O : blake3.Tables)
    {i : Blake3Oracle} (hi : i ≠ .transcript) :
    entriesOf ((pointsFirst scales key A).logFrom O []) i = entriesOf ((game scales key A).logFrom
        O []) i := by
  refine entriesOf_intercept (bindingPre key) _ O ?_ hi
  intro x z hz
  obtain ⟨_, rfl, -⟩ := witnessBinding_of_mem_queries_bindingPre key O x hz
  rfl

/-- The digest at a node of a tree depends on a log only by its answers of the node oracle. -/
theorem digestAt_congr {log log' : blake3.Log}
    (h : entriesOf log .merkleNode = entriesOf log' .merkleNode) (root : Digest) :
    ∀ depth position, Beep.digestAt log root depth position = Beep.digestAt log' root depth position
  | 0, _ => rfl
  | depth + 1, position => by
    simp only [Beep.digestAt, digestAt_congr h root depth (position / 2), preimage, h]

/-- **The word that a root commits to depends on a log only by its answers of the two Merkle
oracles.** -/
theorem committedWord_congr {log log' : blake3.Log}
    (hnode : entriesOf log .merkleNode = entriesOf log' .merkleNode)
    (hleaf : entriesOf log .merkleSaltedLeaf = entriesOf log' .merkleSaltedLeaf) (root : Digest)
    (code : Beep.Code) :
    Beep.committedWord log root code = Beep.committedWord log' root code := by
  funext position
  simp only [Beep.committedWord, Beep.committedRow, digestAt_congr hnode root, preimage, hleaf]

/-- **The extractor reads the same message from both logs, for an accepted run.** If the
verifier accepts what the adversary output, against fixed oracles, the message of the proof's
bytes by the log of the game is the message by the log of the game with the binding points
first. -/
theorem messageOfBytes_pointsFirst {key : Key} {A : Adversary} {O : blake3.Tables}
    (haccepts : Accepts scales key A O) :
    messageOfBytes scales key ((game scales key A).logFrom O []) (A.runTables O).2
      = messageOfBytes scales key ((pointsFirst scales key A).logFrom O []) (A.runTables O).2 := by
  obtain ⟨s, policy, extended, hrun, haccepted⟩ := stages_of_verify haccepts
  rw [Beep.Join.messageOfBytes_eq haccepted.policy_eq hrun.decodes,
    Beep.Join.messageOfBytes_eq haccepted.policy_eq hrun.decodes]
  -- The binding points of the run are asked by the verifier, so both logs hold them.
  have hgame : ∀ x ∈ (Beep.bindingPoints policy s.switched.packed).queries O,
      x ∈ ((game scales key A).logFrom O []).keys := by
    intro x hx
    have hverify : x ∈ (key.verifyWithin (SamplingLimits.reading scales) (A.runTables O).1
        (A.runTables O).2).queries O := by
      rw [hrun.queries_verify]
      exact List.mem_append_right _
        (Beep.Join.mem_queries_beepOpening haccepted.policy_eq hrun.opened hx)
    have hmem : x ∈ (game scales key A).queries O := by
      rw [game, queries_soundnessGame]
      exact List.mem_append_right _ hverify
    exact List.mem_keys.mpr ⟨_, ((game scales key A).logFrom_spec O (log := []) (by simp)).2.1 x
        hmem⟩
  have hfirst : ∀ x ∈ (Beep.bindingPoints policy s.switched.packed).queries O,
      x ∈ ((pointsFirst scales key A).logFrom O []).keys := by
    intro x hx
    obtain ⟨r, hr⟩ := List.mem_keys.mp (hgame x hx)
    have hq : x ∈ (game scales key A).queries O := by
      rw [logFrom_eq_record] at hr
      exact (mem_of_mem_record O hr).elim id fun h => absurd h List.not_mem_nil
    exact List.mem_keys.mpr ⟨_, ((pointsFirst scales key A).logFrom_spec O (log := []) (by
        simp)).2.1 x
      (mem_queries_pointsFirst key A O hq)⟩
  have hlogGame := ((game scales key A).logFrom_spec O (log := []) (by simp)).2.2
  have hlogFirst := ((pointsFirst scales key A).logFrom_spec O (log := []) (by simp)).2.2
  have hp1 := Beep.Join.pointsOf_eq hlogGame policy s.switched.packed hgame
  have hp2 := Beep.Join.pointsOf_eq hlogFirst policy s.switched.packed hfirst
  rw [haccepted.root, haccepted.mixerSeed] at hp1 hp2
  unfold Beep.Join.messageOfLog Beep.Join.messageOf
  rw [hp1, hp2, committedWord_congr
    (entriesOf_logOf_pointsFirst key A O (i := .merkleNode) (by decide)).symm
    (entriesOf_logOf_pointsFirst key A O (i := .merkleSaltedLeaf) (by decide)).symm]

end PQZcash.Hinoki.Composition

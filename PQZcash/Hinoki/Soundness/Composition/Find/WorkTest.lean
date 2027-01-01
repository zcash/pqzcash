module

public import PQZcash.Hinoki.Soundness.Composition.Find.Work
public import PQZcash.Hinoki.Soundness.Composition.Positions

@[expose] public section

/-!
# The finder of a test behind a proof of work

`WorkTestHit C bits count log` is `WorkHit` with any test in the place of the block: the log
holds the queries of `C before s` against the functions, from the state `s` after the nonce,
and the test passes. The search is that of `Find/Work.lean`, and the test runs the same against
the answers of the log (`run_answersOf`).

* `workTestFinder C bits count` is the finder of `WorkTestHit C bits count`. With the test of
  the positions of a level's queries (`positionsTest`) it finds the event of the class
  `Way.ofWorkPositions`, in a log where no two digests agree in their first 32 bytes.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-- The condition of `WorkTestHit` on a transcript with a nonce, functions and an entry of the
log: what the definition says after the entry and the functions are named. -/
def WorkTestHitAt (C : blake3.Log → Transcript → Blake3Comp Bool) (bits count : ℕ)
    (log : blake3.Log) (p : Transcript × UInt64) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) : Prop :=
  p.fst.Valid ∧ p.fst.context ≠ .openingWork
    ∧ TouchesWork bits count split.before p split.entry.fst
    ∧ ¬TouchedWork bits count split.before p
    ∧ (⟨.transcript, p.fst.digestQuery⟩ : blake3.Query) ∈ log.keys
    ∧ (⟨.transcript, Transcript.workQuery (O .transcript p.fst.digestQuery) bits p.snd⟩ :
      blake3.Query) ∈ log.keys
    ∧ (⟨.transcript, Transcript.workQuery (O .transcript p.fst.digestQuery) bits p.snd⟩ :
      blake3.Query) ∉ split.before.keys
    ∧ (∀ x ∈ (C split.before (afterWork p.fst p.snd)).queries O, x ∈ log.keys)
    ∧ bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript p.fst.digestQuery) bits p.snd))
    ∧ (C split.before (afterWork p.fst p.snd)).runTables O = true

/-- The condition of `WorkTestHit` is decided, part by part. -/
instance WorkTestHitAt.decidable (C : blake3.Log → Transcript → Blake3Comp Bool)
    (bits count : ℕ) (log : blake3.Log) (p : Transcript × UInt64) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (WorkTestHitAt C bits count log p O split) := by
  unfold WorkTestHitAt
  exact inferInstance

/-- **The finder of a test behind a proof of work**: the search of `WorkTestHit C bits count`
through the transcripts whose digests the log asks for, the nonces of the works that it asks
for, and its entries, with the answers of the log as the functions. The witness names the
transcript, the nonce and the entry. -/
def workTestFinder (C : blake3.Log → Transcript → Blake3Comp Bool) (bits count : ℕ) :
    Finder (WorkTestHit C bits count) :=
  Finder.ofSplits (WorkTestHitAt C bits count)
    (fun log => (digestStates log).product (workNonces log))
    (fun log => by
      constructor
      · rintro ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hdigest,
          hwork, hnew, hq, hpass, hacc⟩
        exact ⟨(t, nonce), O, after, e, before, hsplit, hO, ht, hcontext, htouch, hfirst, hdigest,
          hwork, hnew, hq, hpass, hacc⟩
      · rintro ⟨⟨t, nonce⟩, O, after, e, before, hsplit, hO, ht, hcontext, htouch, hfirst,
          hdigest, hwork, hnew, hq, hpass, hacc⟩
        exact ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hdigest,
          hwork, hnew, hq, hpass, hacc⟩)
    (fun log p O split _ _ h => by
      obtain ⟨t, nonce⟩ := p
      obtain ⟨ht, -, -, -, hdigest, hwork, -⟩ := h
      exact List.pair_mem_product.mpr ⟨mem_digestStates ht hdigest, mem_workNonces hwork⟩)
    (fun log p O split _ hO h => by
      obtain ⟨t, nonce⟩ := p
      obtain ⟨ht, hcontext, htouch, hfirst, hdigest, hwork, hnew, hq, hpass, hacc⟩ := h
      have hd : answersOf log .transcript t.digestQuery = O .transcript t.digestQuery :=
        answersOf_of_mem hO hdigest
      have hw : answersOf log .transcript
          (Transcript.workQuery (O .transcript t.digestQuery) bits nonce)
          = O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce) :=
        answersOf_of_mem hO hwork
      obtain ⟨hrun, hsame⟩ := run_answersOf (C split.before (afterWork t nonce)) hO hq
      refine ⟨ht, hcontext, htouch, hfirst, hdigest, ?_, ?_, ?_, ?_, ?_⟩
      · change (⟨.transcript, Transcript.workQuery (answersOf log .transcript t.digestQuery)
          bits nonce⟩ : blake3.Query) ∈ log.keys
        rw [hd]
        exact hwork
      · change (⟨.transcript, Transcript.workQuery (answersOf log .transcript t.digestQuery)
          bits nonce⟩ : blake3.Query) ∉ split.before.keys
        rw [hd]
        exact hnew
      · change ∀ x ∈ (C split.before (afterWork t nonce)).queries (answersOf log), x ∈ log.keys
        rw [hsame]
        exact hq
      · change bits ≤ Transcript.leadingZeros 8 (answersOf log .transcript
          (Transcript.workQuery (answersOf log .transcript t.digestQuery) bits nonce))
        rw [hd, hw]
        exact hpass
      · change (C split.before (afterWork t nonce)).runTables (answersOf log) = true
        rw [hrun]
        exact hacc)

end PQZcash.Hinoki.Composition

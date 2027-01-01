module

public import PQZcash.Hinoki.Soundness.Composition.Find.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Work

@[expose] public section

/-!
# The finder of a block behind a proof of work

`WorkHit accept bits count log` says that there are a transcript, a nonce, functions that give
the answers of the log, and a first entry of the log that touched the block behind the work,
such that the work passes and the block is accepted. This file makes it a search.

* Whether a query touches the block (`TouchesWork`) and whether a log has touched it
  (`TouchedWork`) are decided.
* The transcript is one whose digest the log asks for (`digestStates`), the nonce one of a work
  that the log asks for (`workNonces`), and the functions are the answers of the log.
* `workFinder accept bits count` is the finder of `WorkHit accept bits count`, the event of the
  class `Way.ofWorkBlocks` in a log where no two digests agree in their first 32 bytes.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-! ## Whether a query touches the block behind a proof of work -/

/-- A query touches the block behind a proof of work exactly when it is a query of the block,
or the work for one of the answers that the log before has to the digest's query. -/
theorem touchesWork_iff {bits count : ℕ} {before : blake3.Log} {p : Transcript × UInt64}
    {x : blake3.Query} :
    TouchesWork bits count before p x
      ↔ InBlock count (afterWork p.fst p.snd) x
        ∨ ∃ digest ∈ transcriptAnswers before p.fst.digestQuery,
          x = ⟨.transcript, Transcript.workQuery digest bits p.snd⟩ :=
  or_congr Iff.rfl
    ⟨fun ⟨digest, hmem, hx⟩ => ⟨digest, mem_transcriptAnswers.mpr hmem, hx⟩,
      fun ⟨digest, hmem, hx⟩ => ⟨digest, mem_transcriptAnswers.mp hmem, hx⟩⟩

/-- Whether a query touches the block behind a proof of work is decided. -/
instance TouchesWork.decidable (bits count : ℕ) (before : blake3.Log) (p : Transcript × UInt64)
    (x : blake3.Query) :
    Decidable (TouchesWork bits count before p x) :=
  decidable_of_iff _ touchesWork_iff.symm

/-- Whether a log has touched the block behind a proof of work is decided entry by entry. -/
instance TouchedWork.decidable (bits count : ℕ) (log : blake3.Log) (p : Transcript × UInt64) :
    Decidable (TouchedWork bits count log p) :=
  decidable_of_iff (∃ s ∈ splitsOf log, TouchesWork bits count s.before p s.entry.fst)
    (exists_split_iff_mem (P := fun s => TouchesWork bits count s.before p s.entry.fst)).symm

/-! ## The finder -/

/-- The condition of `WorkHit` on a transcript with a nonce, functions and an entry of the log:
what the definition says after the entry and the functions are named. -/
def WorkHitAt (accept : blake3.Log → Transcript → List F128 → Bool) (bits count : ℕ)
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
    ∧ (∀ x ∈ blockQueries O (afterWork p.fst p.snd) count, x ∈ log.keys)
    ∧ bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript p.fst.digestQuery) bits p.snd))
    ∧ accept split.before (afterWork p.fst p.snd) (blockOf O (afterWork p.fst p.snd) count)
      = true

/-- The condition of `WorkHit` is decided, part by part. -/
instance WorkHitAt.decidable (accept : blake3.Log → Transcript → List F128 → Bool)
    (bits count : ℕ) (log : blake3.Log) (p : Transcript × UInt64) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (WorkHitAt accept bits count log p O split) := by
  unfold WorkHitAt
  exact inferInstance

/-- **The finder of a block behind a proof of work**: the search of `WorkHit accept bits count`
through the transcripts whose digests the log asks for, the nonces of the works that it asks
for, and its entries, with the answers of the log as the functions. The witness names the
transcript, the nonce and the entry. -/
def workFinder (accept : blake3.Log → Transcript → List F128 → Bool) (bits count : ℕ) :
    Finder (WorkHit accept bits count) :=
  Finder.ofSplits (WorkHitAt accept bits count)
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
      obtain ⟨hsame, hrun⟩ := block_answersOf hO hq (accept split.before (afterWork t nonce))
      refine ⟨ht, hcontext, htouch, hfirst, hdigest, ?_, ?_, ?_, ?_, ?_⟩
      · change (⟨.transcript, Transcript.workQuery (answersOf log .transcript t.digestQuery)
          bits nonce⟩ : blake3.Query) ∈ log.keys
        rw [hd]
        exact hwork
      · change (⟨.transcript, Transcript.workQuery (answersOf log .transcript t.digestQuery)
          bits nonce⟩ : blake3.Query) ∉ split.before.keys
        rw [hd]
        exact hnew
      · change ∀ x ∈ blockQueries (answersOf log) (afterWork t nonce) count, x ∈ log.keys
        rw [hsame]
        exact hq
      · change bits ≤ Transcript.leadingZeros 8 (answersOf log .transcript
          (Transcript.workQuery (answersOf log .transcript t.digestQuery) bits nonce))
        rw [hd, hw]
        exact hpass
      · change accept split.before (afterWork t nonce)
          (blockOf (answersOf log) (afterWork t nonce) count) = true
        rw [hrun]
        exact hacc)

end PQZcash.Hinoki.Composition

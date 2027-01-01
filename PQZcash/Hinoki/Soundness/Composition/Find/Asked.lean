module

public import PQZcash.Hinoki.Soundness.Composition.Find.Work
public import PQZcash.Hinoki.Soundness.Composition.Preamble

@[expose] public section

/-!
# The finders of the blocks whose sets are asked for

`AskedHit` and `AskedWorkHit` are `BlockHit` and `WorkHit` for a set that a computation gives:
`ask before s` runs against the same functions, the log holds its queries, and `accept` takes
what it returns. The searches are those of `Find/Blocks.lean` and `Find/Work.lean`, and the
computation runs the same against the answers of the log (`run_answersOf`).

* `askedFinder ask accept count` is the finder of `AskedHit ask accept count`, the event of the
  class `Way.ofAskedBlocks`.
* `askedWorkFinder ask accept bits count` is the finder of `AskedWorkHit ask accept bits count`,
  the event of the class `Way.ofAskedWorkBlocks` in a log where no two digests agree in their
  first 32 bytes.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

variable {ρ : Type}

/-! ## With no proof of work -/

/-- The condition of `AskedHit` on a state, functions and an entry of the log: what the
definition says after the entry and the functions are named. -/
def AskedHitAt (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (count : ℕ) (log : blake3.Log)
    (s : Transcript) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) : Prop :=
  s.Valid ∧ StartsBlock s ∧ InBlock count s split.entry.fst
    ∧ (∀ e' ∈ split.before, ¬InBlock count s e'.fst)
    ∧ (∀ x ∈ (ask split.before s).queries O, x ∈ log.keys)
    ∧ (∀ x ∈ blockQueries O s count, x ∈ log.keys)
    ∧ accept ((ask split.before s).runTables O) s (blockOf O s count) = true

/-- The condition of `AskedHit` is decided, part by part. -/
instance AskedHitAt.decidable (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (count : ℕ) (log : blake3.Log)
    (s : Transcript) (O : blake3.Tables) (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (AskedHitAt ask accept count log s O split) := by
  unfold AskedHitAt
  exact inferInstance

/-- **The finder of a block in the set that is asked for**: the search of
`AskedHit ask accept count` through the states that the log's samples went through and the
entries of the log, with the answers of the log as the functions. The witness names the state
and the entry. -/
def askedFinder (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (count : ℕ) :
    Finder (AskedHit ask accept count) :=
  Finder.ofSplits (AskedHitAt ask accept count) prefixStates
    (fun log => by
      constructor
      · rintro ⟨s, O, after, e, before, hs, hstart, hsplit, hin, hfirst, hO, hqa, hq, hacc⟩
        exact ⟨s, O, after, e, before, hsplit, hO, hs, hstart, hin, hfirst, hqa, hq, hacc⟩
      · rintro ⟨s, O, after, e, before, hsplit, hO, hs, hstart, hin, hfirst, hqa, hq, hacc⟩
        exact ⟨s, O, after, e, before, hs, hstart, hsplit, hin, hfirst, hO, hqa, hq, hacc⟩)
    (fun log s O split hsplit _ h => by
      obtain ⟨hs, -, ⟨blocks, -, hx⟩, -⟩ := h
      have hmem : split.entry.fst ∈ log.keys :=
        List.mem_keys_of_mem (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
      rw [hx, afterSamples_eq] at hmem
      exact mem_prefixStates (by rw [← afterSamples_eq]; exact valid_afterSamples hs blocks)
        (by norm_num) hmem)
    (fun log s O split _ hO h => by
      obtain ⟨hs, hstart, hin, hfirst, hqa, hq, hacc⟩ := h
      obtain ⟨hrunA, hsameA⟩ := run_answersOf (ask split.before s) hO hqa
      obtain ⟨hsame, hrun⟩ := block_answersOf hO hq
        (accept ((ask split.before s).runTables O) s)
      refine ⟨hs, hstart, hin, hfirst, ?_, ?_, ?_⟩
      · rw [hsameA]
        exact hqa
      · rw [hsame]
        exact hq
      · rw [hrunA, hrun]
        exact hacc)

/-! ## Behind a proof of work -/

/-- The condition of `AskedWorkHit` on a transcript with a nonce, functions and an entry of the
log: what the definition says after the entry and the functions are named. -/
def AskedWorkHitAt (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (bits count : ℕ) (log : blake3.Log)
    (p : Transcript × UInt64) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) : Prop :=
  p.fst.Valid ∧ p.fst.context ≠ .openingWork
    ∧ TouchesWork bits count split.before p split.entry.fst
    ∧ ¬TouchedWork bits count split.before p
    ∧ (⟨.transcript, p.fst.digestQuery⟩ : blake3.Query) ∈ log.keys
    ∧ (⟨.transcript, Transcript.workQuery (O .transcript p.fst.digestQuery) bits p.snd⟩ :
      blake3.Query) ∈ log.keys
    ∧ (⟨.transcript, Transcript.workQuery (O .transcript p.fst.digestQuery) bits p.snd⟩ :
      blake3.Query) ∉ split.before.keys
    ∧ (∀ x ∈ (ask split.before (afterWork p.fst p.snd)).queries O, x ∈ log.keys)
    ∧ (∀ x ∈ blockQueries O (afterWork p.fst p.snd) count, x ∈ log.keys)
    ∧ bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript p.fst.digestQuery) bits p.snd))
    ∧ accept ((ask split.before (afterWork p.fst p.snd)).runTables O) (afterWork p.fst p.snd)
      (blockOf O (afterWork p.fst p.snd) count) = true

/-- The condition of `AskedWorkHit` is decided, part by part. -/
instance AskedWorkHitAt.decidable (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (bits count : ℕ) (log : blake3.Log)
    (p : Transcript × UInt64) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (AskedWorkHitAt ask accept bits count log p O split) := by
  unfold AskedWorkHitAt
  exact inferInstance

/-- **The finder of a block behind a proof of work in the set that is asked for**: the search
of `AskedWorkHit ask accept bits count` through the transcripts whose digests the log asks for,
the nonces of the works that it asks for, and its entries, with the answers of the log as the
functions. The witness names the transcript, the nonce and the entry. -/
def askedWorkFinder (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (bits count : ℕ) :
    Finder (AskedWorkHit ask accept bits count) :=
  Finder.ofSplits (AskedWorkHitAt ask accept bits count)
    (fun log => (digestStates log).product (workNonces log))
    (fun log => by
      constructor
      · rintro ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hdigest,
          hwork, hnew, hqa, hq, hpass, hacc⟩
        exact ⟨(t, nonce), O, after, e, before, hsplit, hO, ht, hcontext, htouch, hfirst, hdigest,
          hwork, hnew, hqa, hq, hpass, hacc⟩
      · rintro ⟨⟨t, nonce⟩, O, after, e, before, hsplit, hO, ht, hcontext, htouch, hfirst,
          hdigest, hwork, hnew, hqa, hq, hpass, hacc⟩
        exact ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hdigest,
          hwork, hnew, hqa, hq, hpass, hacc⟩)
    (fun log p O split _ _ h => by
      obtain ⟨t, nonce⟩ := p
      obtain ⟨ht, -, -, -, hdigest, hwork, -⟩ := h
      exact List.pair_mem_product.mpr ⟨mem_digestStates ht hdigest, mem_workNonces hwork⟩)
    (fun log p O split _ hO h => by
      obtain ⟨t, nonce⟩ := p
      obtain ⟨ht, hcontext, htouch, hfirst, hdigest, hwork, hnew, hqa, hq, hpass, hacc⟩ := h
      have hd : answersOf log .transcript t.digestQuery = O .transcript t.digestQuery :=
        answersOf_of_mem hO hdigest
      have hw : answersOf log .transcript
          (Transcript.workQuery (O .transcript t.digestQuery) bits nonce)
          = O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce) :=
        answersOf_of_mem hO hwork
      obtain ⟨hrunA, hsameA⟩ := run_answersOf (ask split.before (afterWork t nonce)) hO hqa
      obtain ⟨hsame, hrun⟩ := block_answersOf hO hq
        (accept ((ask split.before (afterWork t nonce)).runTables O) (afterWork t nonce))
      refine ⟨ht, hcontext, htouch, hfirst, hdigest, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (⟨.transcript, Transcript.workQuery (answersOf log .transcript t.digestQuery)
          bits nonce⟩ : blake3.Query) ∈ log.keys
        rw [hd]
        exact hwork
      · change (⟨.transcript, Transcript.workQuery (answersOf log .transcript t.digestQuery)
          bits nonce⟩ : blake3.Query) ∉ split.before.keys
        rw [hd]
        exact hnew
      · change ∀ x ∈ (ask split.before (afterWork t nonce)).queries (answersOf log),
          x ∈ log.keys
        rw [hsameA]
        exact hqa
      · change ∀ x ∈ blockQueries (answersOf log) (afterWork t nonce) count, x ∈ log.keys
        rw [hsame]
        exact hq
      · change bits ≤ Transcript.leadingZeros 8 (answersOf log .transcript
          (Transcript.workQuery (answersOf log .transcript t.digestQuery) bits nonce))
        rw [hd, hw]
        exact hpass
      · change accept ((ask split.before (afterWork t nonce)).runTables (answersOf log))
          (afterWork t nonce) (blockOf (answersOf log) (afterWork t nonce) count) = true
        rw [hrunA, hrun]
        exact hacc)

end PQZcash.Hinoki.Composition

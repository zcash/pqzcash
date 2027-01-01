module

public import PQZcash.Hinoki.Soundness.Composition.Find.Events
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Context
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Merkle

@[expose] public section

/-!
# The finders of the events that the stages add

The ties of the fifth and of the sixth stage add the event that a context was used before it
was sampled (`BitzTie.ContextGuess`), and those of the opening the event that a Merkle hash is
a root which one of the opening's own queries held (`DigestGuess (Opening.ownRootOf offset)`).
Both are properties of an entry of the log and the log before it that are decided by
comparisons of bytes: `contextGuessFinder` and `ownRootGuessFinder offset`.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-- **A context that was used before it was sampled is found at an entry of the log**: an
answer of the transcript oracle whose first 32 bytes are the first message of a query to the
transcript oracle in the log before it. -/
theorem contextGuess_iff {log : blake3.Log} :
    BitzTie.ContextGuess log ↔ ∃ s ∈ splitsOf log, ∃ block,
      transcriptAnswer? s.entry = some block
        ∧ inDigests (guessTargets BitzTie.contextIn s.before) (Transcript.half block) = true := by
  constructor
  · rintro ⟨after, input, block, before, hsplit, h⟩
    exact ⟨⟨after, _, before⟩, mem_splitsOf.mpr hsplit, block, rfl, inDigests_iff.mpr h⟩
  · rintro ⟨s, hs, block, he, h⟩
    obtain ⟨input, hentry⟩ := transcriptAnswer?_eq_some_iff.mp he
    have hsplit := mem_splitsOf.mp hs
    rw [hentry] at hsplit
    exact ⟨s.after, input, block, s.before, hsplit, inDigests_iff.mp h⟩

/-- **The finder of a context that was used before it was sampled**: the search of
`BitzTie.ContextGuess` through the entries of the log. The witness is the entry. -/
def contextGuessFinder : Finder BitzTie.ContextGuess :=
  Finder.ofSearch splitsOf
    (fun _ s => ∃ block, transcriptAnswer? s.entry = some block
      ∧ inDigests (guessTargets BitzTie.contextIn s.before) (Transcript.half block) = true)
    fun _ => contextGuess_iff

/-- **The finder of a Merkle hash that is a root which one of the opening's own queries held**:
the search of `DigestGuess (Opening.ownRootOf offset)`. The reading is a comparison of
bytes. -/
def ownRootGuessFinder (offset : ℕ) : Finder (DigestGuess (Opening.ownRootOf offset)) :=
  digestGuessFinder (Opening.ownRootOf offset)

end PQZcash.Hinoki.Composition

module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs

@[expose] public section

/-!
# A context that is used before it is sampled

The transcript of the BitZ reduction starts with a context of 32 bytes that the circuit
transcript samples at its end, and it holds what the third and the fourth stage left only
through that context. So the reading of those stages, at a query of the reduction's
transcript, takes the sample of the context from the log before the query. This file is the
event that it is not there yet.

* `contextIn x` is the first message of the history that a query to the transcript oracle
  hashes, if it has 32 bytes. For a sample or a digest of a state whose history starts with a
  context, it is that context (`contextIn_sampleQuery`, `contextIn_digestQuery`).
* `ContextGuess log`: an answer of the transcript oracle starts with 32 bytes that an earlier
  query holds as its first message.
* `contextGuess_prob_le`: a computation with `Q` queries in all gets that with probability at
  most `C(Q, 2) / 2 ^ 256`, and `contextGuess_le` puts it under the term of two answers that
  agree.

Proved: the bound, for any computation with a budget. Not proved here: that a run of the
verifier with the context's sample after a query of the reduction is such a log, which is in
the file of the reading.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNReal NNRat

/-- **The context that a query holds**: the first message of the history that a query to the
transcript oracle hashes, if it has 32 bytes. A step is its tag, its length in 8 bytes, and its
payload, so the message is the 32 bytes after the first 9. -/
def contextIn : blake3.Query → Option Digest
  | ⟨.transcript, input⟩ => digest? ((input.2.drop 9).take 32)
  | _ => none

/-- A query that hashes a history which starts with a context, and anything after it, holds
that context. -/
theorem contextIn_encode (c : Context) (context : Digest) (rest : List Transcript.Entry)
    (suffix : List UInt8) :
    contextIn ⟨.transcript, (c, Transcript.encode (.absorbed context.toList :: rest) ++ suffix)⟩
      = some context := by
  have hbytes : Transcript.encode (.absorbed context.toList :: rest) ++ suffix
      = (0 :: encodeU64 32) ++ (context.toList ++ (Transcript.encode rest ++ suffix)) := by
    simp [Transcript.encode, Transcript.Entry.bytes, Transcript.Entry.tag,
      Transcript.Entry.payload]
  change digest? (((Transcript.encode (.absorbed context.toList :: rest) ++ suffix).drop 9).take
    32) = _
  rw [hbytes, List.drop_left' (by simp), List.take_left' (by simp), digest?_toList]

/-- A sample from a state whose history starts with a context holds that context. -/
theorem contextIn_sampleQuery {s : Transcript} {context : Digest}
    {rest : List Transcript.Entry} (hs : s.history = .absorbed context.toList :: rest) (n : ℕ) :
    contextIn ⟨.transcript, s.sampleQuery n⟩ = some context := by
  rw [Transcript.sampleQuery, hs]
  exact contextIn_encode _ _ _ _

/-- The digest of a state whose history starts with a context holds that context. -/
theorem contextIn_digestQuery {s : Transcript} {context : Digest}
    {rest : List Transcript.Entry} (hs : s.history = .absorbed context.toList :: rest) :
    contextIn ⟨.transcript, s.digestQuery⟩ = some context := by
  rw [Transcript.digestQuery, hs, ← List.append_nil (Transcript.encode _)]
  exact contextIn_encode _ _ _ _

/-- A transcript answer begins with a digest that a previous query
already fixed. The reader may select at most one target per query. -/
def HalfGuess (target : blake3.Query → Option Digest) (log : blake3.Log) : Prop :=
  ∃ (after : blake3.Log) (input : Context × List UInt8) (block : Block) (before : blake3.Log),
    log = after
        ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1) :: before
      ∧ Transcript.half block ∈ guessTargets target before

theorem halfGuess_prob_le (target : blake3.Query → Option Digest)
    {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | HalfGuess target y.2}
      ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
  let bad : (log : blake3.Log) → (x : blake3.Query) → Set (blake3.range x.1) :=
    onTranscript fun log _ => {block : Block |
      Transcript.half block ∈ guessTargets target log}
  have hbad (log : blake3.Log) (x : blake3.Query) :
      (uniform (blake3.range x.1)).toOuterMeasure (bad log x)
        ≤ (log.length : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    obtain ⟨i, input⟩ := x
    cases i
    case transcript =>
      have hsub : {block : Block | Transcript.half block ∈ guessTargets target log}
          ⊆ {b : Block | Transcript.half b
            ∈ ((guessTargets target log).toFinset : Set (Vector UInt8 32))} := by
        intro block hblock
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hblock)
      have hcard : ((guessTargets target log).toFinset : Set (Vector UInt8 32)).ncard
          ≤ log.length := by
        rw [Set.ncard_coe_finset]
        exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
      exact (MeasureTheory.measure_mono hsub).trans (uniform_half_le hcard)
    all_goals
      show (uniform _).toOuterMeasure (∅ : Set _) ≤ _
      rw [MeasureTheory.measure_empty]
      exact zero_le
  have hits_of_guess (log : blake3.Log) (h : HalfGuess target log) : log.Hits bad := by
    obtain ⟨after, input, block, before, rfl, hcontext⟩ := h
    exact OracleSpec.Log.hits_append_cons after ⟨.transcript, input⟩ block before hcontext
  refine (MeasureTheory.measure_mono fun y hy => hits_of_guess y.2 hy).trans
    ((guess_prob_le hbad hq).trans_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-- **A context was used before it was sampled.** An answer of the transcript oracle starts
with 32 bytes that an earlier query to the transcript oracle holds as its first message. -/
def ContextGuess (log : blake3.Log) : Prop := HalfGuess contextIn log

/-- **The chance of a context that is used before it is sampled.** A computation with `Q`
queries in all gets an answer of the transcript oracle that starts with a context of an
earlier query with probability at most `C(Q, 2) / 2 ^ 256`. -/
theorem contextGuess_prob_le {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | ContextGuess y.2}
      ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) / 2 ^ 256 :=
  halfGuess_prob_le contextIn hq

/-- The chance of a context that is used before it is sampled is at most the term of two
answers that agree, for the number of the computation's queries. -/
theorem contextGuess_le {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | ContextGuess y.2} ≤ bound (pairError (∑ i, q i)) :=
  (contextGuess_prob_le hq).trans (choose_div_le_pairError (le_refl _))

end PQZcash.Hinoki.Composition.BitzTie

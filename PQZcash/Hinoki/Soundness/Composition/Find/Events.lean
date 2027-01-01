module

public import PQZcash.Hinoki.Soundness.Composition.Find.Search
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs

@[expose] public section

/-!
# The finders of the events of two queries that are not two equal answers

Five of the eight events of `pairEvents` say that an answer of the log fits a query before it:
a digest that a proof of work was asked for (`WorkGuess`), a Merkle hash that an earlier query
held (`DigestGuess`, for the root, the left half and the right half), and a seed that the
keyed oracle was asked for (`SeedGuess`). Each is a property of an entry of the log and the log
before it that is decided, so its finder is a search through the entries
(`Finder.ofSearch` with `splitsOf`). The witness is the entry.

* `workGuessFinder`, `seedGuessFinder`: comparisons of bytes with the queries before.
* `digestGuessFinder targetOf`: for a reading `targetOf` of a digest from a query. The readings
  of the root and of the two halves are computed (`rootOf`, `leftOf`, `rightOf`), and
  `rootGuessFinder`, `leftGuessFinder` and `rightGuessFinder` are the finders with them.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-! ## A digest that a proof of work was asked for -/

/-- The answer of an entry of a log, if the entry is a query to the transcript oracle. -/
def transcriptAnswer? : (Σ x : blake3.Query, blake3.range x.fst) → Option Block
  | ⟨⟨.transcript, _⟩, answer⟩ => some answer
  | ⟨⟨.merkleLeaf, _⟩, _⟩ => none
  | ⟨⟨.merkleSaltedLeaf, _⟩, _⟩ => none
  | ⟨⟨.merkleNode, _⟩, _⟩ => none
  | ⟨⟨.bindingWeights, _⟩, _⟩ => none

/-- The reader gives an answer exactly when the entry is a query to the transcript oracle with
that answer. -/
theorem transcriptAnswer?_eq_some_iff {e : Σ x : blake3.Query, blake3.range x.fst}
    {answer : Block} :
    transcriptAnswer? e = some answer ↔ ∃ input, e = ⟨⟨.transcript, input⟩, answer⟩ := by
  constructor
  · obtain ⟨⟨i, t⟩, r⟩ := e
    cases i
    case transcript =>
      intro h
      obtain rfl : r = answer := Option.some.inj h
      exact ⟨t, rfl⟩
    all_goals
      intro h
      exact absurd h (Option.some_ne_none answer).symm
  · rintro ⟨input, rfl⟩
    rfl

/-- A log has the query of a proof of work for a digest with the given first 32 bytes, or of a
proof of work of the circuit transcript with them as its seed. -/
def WorkAsked (log : blake3.Log) (half : Vector UInt8 32) : Prop :=
  (∃ input ∈ transcriptInputs log, ∃ parts, Transcript.workParts? input = some parts
      ∧ parts.half = half)
    ∨ ∃ input ∈ transcriptInputs log, ∃ parts, Transcript.circuitWorkParts? input = some parts
      ∧ parts.fst = half

/-- Whether a log has a proof of work for 32 bytes is decided by reading its queries. -/
instance WorkAsked.decidable (log : blake3.Log) (half : Vector UInt8 32) :
    Decidable (WorkAsked log half) := by
  unfold WorkAsked
  exact inferInstance

/-- A log has a proof of work for the first 32 bytes of a digest exactly when it has the query
of a work for the digest, or of a work of the circuit transcript for those bytes as its seed. -/
theorem workAsked_iff {log : blake3.Log} {digest : Block} :
    WorkAsked log (Transcript.half digest)
      ↔ (∃ bits nonce,
          (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ log.keys)
        ∨ ∃ nonce,
          (⟨.transcript, Transcript.circuitWorkQuery (Transcript.half digest) nonce⟩ :
            blake3.Query) ∈ log.keys := by
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨input, hmem, ⟨half, bits, nonce⟩, hparts, hhalf⟩
    obtain ⟨-, rfl⟩ := Transcript.workParts?_eq_some_iff.mp hparts
    obtain rfl : half = Transcript.half digest := hhalf
    have hkey := mem_transcriptInputs.mp hmem
    rw [half_toList] at hkey
    exact ⟨bits, nonce, hkey⟩
  · rintro ⟨bits, nonce, hmem⟩
    exact ⟨_, mem_transcriptInputs.mpr hmem, _, workParts?_workQuery_mod digest bits nonce, rfl⟩
  · rintro ⟨input, hmem, ⟨seed, nonce⟩, hparts, hseed⟩
    obtain rfl := Transcript.circuitWorkParts?_eq_some_iff.mp hparts
    obtain rfl : seed = Transcript.half digest := hseed
    exact ⟨nonce, mem_transcriptInputs.mp hmem⟩
  · rintro ⟨nonce, hmem⟩
    exact ⟨_, mem_transcriptInputs.mpr hmem, _,
      Transcript.circuitWorkParts?_eq_some_iff.mpr rfl, rfl⟩

/-- **A digest that a proof of work was asked for is found at an entry of the log**: an answer
of the transcript oracle, with a proof of work for its first 32 bytes in the log before it. -/
theorem workGuess_iff {log : blake3.Log} :
    WorkGuess log ↔ ∃ s ∈ splitsOf log, ∃ digest, transcriptAnswer? s.entry = some digest
      ∧ WorkAsked s.before (Transcript.half digest) := by
  constructor
  · rintro ⟨after, input, digest, before, hsplit, h⟩
    exact ⟨⟨after, _, before⟩, mem_splitsOf.mpr hsplit, digest, rfl, workAsked_iff.mpr h⟩
  · rintro ⟨s, hs, digest, he, h⟩
    obtain ⟨input, hentry⟩ := transcriptAnswer?_eq_some_iff.mp he
    have hsplit := mem_splitsOf.mp hs
    rw [hentry] at hsplit
    exact ⟨s.after, input, digest, s.before, hsplit, workAsked_iff.mp h⟩

/-- **The finder of a digest that a proof of work was asked for**: the search of `WorkGuess`
through the entries of the log. The witness is the entry. -/
def workGuessFinder : Finder WorkGuess :=
  Finder.ofSearch splitsOf
    (fun _ s => ∃ digest, transcriptAnswer? s.entry = some digest
      ∧ WorkAsked s.before (Transcript.half digest))
    fun _ => workGuess_iff

/-! ## A Merkle hash that an earlier query held -/

/-- Whether a digest is one of a list, by comparing it with each. -/
def inDigests (digests : List Digest) (digest : Digest) : Bool :=
  digests.any fun d => decide (d = digest)

/-- The test of a list of digests takes exactly its digests. -/
theorem inDigests_iff {digests : List Digest} {digest : Digest} :
    inDigests digests digest = true ↔ digest ∈ digests := by
  rw [inDigests, List.any_eq_true]
  exact ⟨fun ⟨d, hd, h⟩ => of_decide_eq_true h ▸ hd, fun h => ⟨digest, h, decide_eq_true rfl⟩⟩

/-- **The test of the targets of a hit on a Merkle tree**: whether an answer to a query of the
salted leaf oracle or the node oracle is one of the given digests. -/
def digestTargetsTest (digests : List Digest) : (x : blake3.Query) → blake3.range x.fst → Bool
  | ⟨.merkleSaltedLeaf, _⟩, r => inDigests digests r
  | ⟨.merkleNode, _⟩, r => inDigests digests r
  | ⟨.transcript, _⟩, _ => false
  | ⟨.merkleLeaf, _⟩, _ => false
  | ⟨.bindingWeights, _⟩, _ => false

/-- The test takes exactly the answers of `Beep.digestTargets`. -/
theorem digestTargetsTest_iff (digests : List Digest) (x : blake3.Query)
    (r : blake3.range x.fst) :
    digestTargetsTest digests x r = true ↔ r ∈ Beep.digestTargets digests x := by
  obtain ⟨i, t⟩ := x
  cases i
  case merkleSaltedLeaf => exact inDigests_iff
  case merkleNode => exact inDigests_iff
  all_goals exact ⟨fun h => absurd h Bool.false_ne_true, fun h => h.elim⟩

/-- **A Merkle hash that an earlier query held is found at an entry of the log**: an answer
that is one of the digests which the reading gives for the queries before it. -/
theorem digestGuess_iff {targetOf : blake3.Query → Option Digest} {log : blake3.Log} :
    DigestGuess targetOf log ↔ ∃ s ∈ splitsOf log,
      digestTargetsTest (guessTargets targetOf s.before) s.entry.fst s.entry.snd = true := by
  constructor
  · rintro ⟨after, z, r, before, hsplit, hr⟩
    exact ⟨⟨after, ⟨z, r⟩, before⟩, mem_splitsOf.mpr hsplit,
      (digestTargetsTest_iff _ z r).mpr hr⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s.after, s.entry.fst, s.entry.snd, s.before, mem_splitsOf.mp hs,
      (digestTargetsTest_iff _ _ _).mp h⟩

/-- **The finder of a Merkle hash that an earlier query held**, for a reading of a digest from
a query: the search of `DigestGuess targetOf` through the entries of the log. The witness is
the entry. It is computed when the reading is. -/
def digestGuessFinder (targetOf : blake3.Query → Option Digest) :
    Finder (DigestGuess targetOf) :=
  Finder.ofSearch splitsOf
    (fun _ s => digestTargetsTest (guessTargets targetOf s.before) s.entry.fst s.entry.snd = true)
    fun _ => digestGuess_iff

/-- **The finder of a Merkle hash that is a root which an earlier query held**: the search of
`DigestGuess rootOf`. -/
def rootGuessFinder : Finder (DigestGuess rootOf) := digestGuessFinder rootOf

/-- **The finder of a Merkle hash that is the left half of a node which an earlier query
held**: the search of `DigestGuess leftOf`. -/
def leftGuessFinder : Finder (DigestGuess leftOf) := digestGuessFinder leftOf

/-- **The finder of a Merkle hash that is the right half of a node which an earlier query
held**: the search of `DigestGuess rightOf`. -/
def rightGuessFinder : Finder (DigestGuess rightOf) := digestGuessFinder rightOf

/-! ## A seed that the keyed oracle was asked for before -/

/-- **A seed that was asked for before is found at an entry of the log**: an answer of the
transcript oracle, with a query to the keyed oracle for its first 32 bytes in the log before
it. -/
theorem seedGuess_iff {log : blake3.Log} :
    SeedGuess log ↔ ∃ s ∈ splitsOf log, ∃ block, transcriptAnswer? s.entry = some block
      ∧ s.before.keys.any (isSeedQuery (Transcript.half block)) = true := by
  constructor
  · rintro ⟨after, input, block, before, hsplit, h⟩
    exact ⟨⟨after, _, before⟩, mem_splitsOf.mpr hsplit, block, rfl, exists_seedQuery_iff.mp h⟩
  · rintro ⟨s, hs, block, he, h⟩
    obtain ⟨input, hentry⟩ := transcriptAnswer?_eq_some_iff.mp he
    have hsplit := mem_splitsOf.mp hs
    rw [hentry] at hsplit
    exact ⟨s.after, input, block, s.before, hsplit, exists_seedQuery_iff.mpr h⟩

/-- **The finder of a seed that the keyed oracle was asked for before**: the search of
`SeedGuess` through the entries of the log. The witness is the entry. -/
def seedGuessFinder : Finder SeedGuess :=
  Finder.ofSearch splitsOf
    (fun _ s => ∃ block, transcriptAnswer? s.entry = some block
      ∧ s.before.keys.any (isSeedQuery (Transcript.half block)) = true)
    fun _ => seedGuess_iff

end PQZcash.Hinoki.Composition

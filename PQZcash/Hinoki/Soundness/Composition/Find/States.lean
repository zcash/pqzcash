module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.BreakData
public import PQZcash.Hinoki.Soundness.Composition.Verifier.States
public import PQZcash.Hinoki.Transcript.Decode

@[expose] public section

/-!
# Finders for the classes of single challenges

A class of `Way.ofStates` has the property that some answer of the log is in the set of the
valid state that its query samples from. `stateTargets` reaches the state by existence. Here it
is read from the query (`Transcript.sampleState?`), so a `Bool` test of the sets gives a test of
the answers, and the entry of the log is found by a scan (`Finder.ofHits`).

* `stateTest len test` is the test of an answer to a query: the test of the set of the state
  that the query samples `len` bytes from. `stateTest_iff`: it takes exactly the answers of
  `stateTargets`, for a test that decides the sets of the valid states.
* `Finder.ofStates`, `Finder.ofPallasStates` and `Finder.ofFq2States` are the finders of
  `Way.ofStates`, `Way.ofPallasStates` and `Way.ofFq2States`, from a test of the sets. The test
  has to decide the set of a state only if the state is valid.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.OracleSpec

/-- **The test of an answer by the state of its query**: for a query to the transcript oracle
that samples `len` bytes from a valid state, the test of that state's set, for the log before
the query. No answer to another query passes. -/
def stateTest (len : ℕ) (test : blake3.Log → Transcript → Block → Bool) (log : blake3.Log) :
    (x : blake3.Query) → blake3.range x.fst → Bool
  | ⟨.transcript, input⟩, b =>
    match Transcript.sampleState? len input with
    | some s => test log s b
    | none => false
  | ⟨.merkleLeaf, _⟩, _ => false
  | ⟨.merkleSaltedLeaf, _⟩, _ => false
  | ⟨.merkleNode, _⟩, _ => false
  | ⟨.bindingWeights, _⟩, _ => false

/-- **The test by the state takes exactly the answers of `stateTargets`**, for a test that
decides the set of every valid state. -/
theorem stateTest_iff {len : ℕ} {sets : blake3.Log → Transcript → Set Block}
    {test : blake3.Log → Transcript → Block → Bool}
    (htest : ∀ log s b, s.Valid → (test log s b = true ↔ b ∈ sets log s)) (log : blake3.Log)
    (x : blake3.Query) (r : blake3.range x.fst) :
    stateTest len test log x r = true ↔ r ∈ onTranscript (stateTargets len sets) log x := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    change (match Transcript.sampleState? len input with
      | some s => test log s r
      | none => false) = true ↔ r ∈ stateTargets len sets log input
    cases hstate : Transcript.sampleState? len input with
    | none =>
      refine ⟨fun h => absurd h (by simp), ?_⟩
      rintro ⟨s, hs, hquery, -⟩
      rw [Transcript.sampleState?_eq_some_iff.mpr ⟨hs, hquery⟩] at hstate
      exact absurd hstate (by simp)
    | some s =>
      obtain ⟨hs, hquery⟩ := Transcript.sampleState?_eq_some_iff.mp hstate
      refine ⟨fun h => ⟨s, hs, hquery, (htest log s r hs).mp h⟩, ?_⟩
      rintro ⟨s', hs', hquery', hr⟩
      have hsame : s' = s := Option.some.inj
        ((Transcript.sampleState?_eq_some_iff.mpr ⟨hs', hquery'⟩).symm.trans hstate)
      exact (htest log s r hs).mpr (hsame ▸ hr)
  all_goals exact ⟨fun h => absurd h (by simp [stateTest]), fun h => h.elim⟩

/-- **The finder of a class of single challenges, by their states**: the entry of the log whose
answer is in the set of the state that its query samples from, found by a test that decides the
set of every valid state. -/
def Finder.ofStates (len : ℕ) (sets : blake3.Log → Transcript → Set Block) (term : Term)
    (test : blake3.Log → Transcript → Block → Bool)
    (htest : ∀ log s b, s.Valid → (test log s b = true ↔ b ∈ sets log s)) :
    Finder (Way.ofStates len sets term).Bad :=
  Finder.ofHits (onTranscript (stateTargets len sets)) (stateTest len test) (stateTest_iff htest)
    fun _ => Iff.rfl

/-- **The finder of a class of Pallas challenges**, from a test that decides the set of every
valid state. -/
def Finder.ofPallasStates (sets : blake3.Log → Transcript → Set PallasBaseField) (n : ℕ)
    (test : blake3.Log → Transcript → PallasBaseField → Bool)
    (htest : ∀ log s c, s.Valid → (test log s c = true ↔ c ∈ sets log s)) :
    Finder (Way.ofPallasStates sets n).Bad :=
  Finder.ofStates 64 (fun log s => {b | pallasOfBlock b ∈ sets log s}) (Term.pallas n)
    (fun log s b => test log s (pallasOfBlock b)) fun log s b hs => htest log s (pallasOfBlock b) hs

/-- The test of an answer of 16 bytes by the element of the extension of the fp64 field that it
is read as: an answer that is not read as an element does not pass. -/
def fq2StateTest (test : blake3.Log → Transcript → Fq2 → Bool) (log : blake3.Log)
    (s : Transcript) (b : Block) : Bool :=
  match fq2OfBlock? b with
  | some c => test log s c
  | none => false

/-- The test by the element takes exactly the answers that are read as an element of the set,
for a test that decides the set. -/
theorem fq2StateTest_iff {sets : blake3.Log → Transcript → Set Fq2}
    {test : blake3.Log → Transcript → Fq2 → Bool} {log : blake3.Log} {s : Transcript}
    (htest : ∀ c, test log s c = true ↔ c ∈ sets log s) (b : Block) :
    fq2StateTest test log s b = true ↔ ∃ c ∈ sets log s, fq2OfBlock? b = some c := by
  rw [fq2StateTest]
  cases hc : fq2OfBlock? b with
  | none =>
    constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · rintro ⟨c, -, h⟩
      exact absurd h (Option.some_ne_none c).symm
  | some c =>
    constructor
    · intro h
      exact ⟨c, (htest c).mp h, rfl⟩
    · rintro ⟨c', hc', heq⟩
      exact (htest c).mpr (Option.some.inj heq ▸ hc')

/-- **The finder of a class of challenges of the extension of the fp64 field**, from a test that
decides the set of every valid state. -/
def Finder.ofFq2States (sets : blake3.Log → Transcript → Set Fq2) (n : ℕ)
    (test : blake3.Log → Transcript → Fq2 → Bool)
    (htest : ∀ log s c, s.Valid → (test log s c = true ↔ c ∈ sets log s)) :
    Finder (Way.ofFq2States sets n).Bad :=
  Finder.ofStates 16 (fun log s => {b | ∃ c ∈ sets log s, fq2OfBlock? b = some c})
    (Term.bytes16 n) (fq2StateTest test) fun log s b hs =>
      fq2StateTest_iff (fun c => htest log s c hs) b

end PQZcash.Hinoki.Composition

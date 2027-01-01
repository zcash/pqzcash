module

public import PQZcash.Hinoki.Soundness.Composition
public import PQZcash.Hinoki.Soundness.Composition.Challenges
public import PQZcash.Hinoki.Soundness.Composition.Counted

@[expose] public section

/-!
# A challenge and the state that it is sampled from

A reduction's lemma names a challenge as an element of a field and its set by what the set
depends on: the committed message, the public inputs, and the messages and challenges before.
The composition counts answers of the oracles. This file is the step between the two for a
challenge that is one sample: its set is given for the transcript state that the challenge is
sampled from.

* `stateTargets len sets` gives the query of a sample of `len` bytes the answers that are in
  the set of the valid state that the query samples from. `Transcript.sampleQuery_inj` says
  that there is one such state at most, so the answers of a query are one set of `sets`
  (`uniform_stateTargets_le`).
* `Way.ofStates` is the class of those answers. `Way.ofPallasStates` and `Way.ofFq2States` are
  the classes for the two kinds of single challenge, with sets of elements of the field.
  `Way.ofPallasStates_le` bounds the chance of the first by the number of queries times the
  term. `Way.ofStates_stage` and `Way.ofFq2States_stage`: a class whose sets are empty outside
  the context of one stage charges a query of that stage its term, and any other query nothing
  (`Way.OfStage`).
* `Way.ofStates_bad` is the tie: if a run samples from a valid state, and the answer is in the
  set of that state for the log before the query, the log of the run is bad in the class.
* `ncard_setOf_exists_le`: a set that is given by data which a state determines is as small as
  the set of each datum. A class states its set of a state by the data that give the state,
  and this is why that is one set.

## What is proved, and what is not

The bounds hold for every computation with a budget, and the tie for every run. Nothing here
says which state a challenge of the verifier is sampled from, or that the state determines what
the set of a reduction's lemma depends on: that is said class by class, in the files beside
this one.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNReal NNRat

/-! ## The answers of a state -/

/-- The answers that a class gives a query of the transcript oracle: those in the set of a
valid state that the query samples `len` bytes from, for the log before. -/
def stateTargets (len : ℕ) (sets : blake3.Log → Transcript → Set Block) (log : blake3.Log)
    (input : Context × List UInt8) : Set Block :=
  {b | ∃ s : Transcript, s.Valid ∧ s.sampleQuery len = input ∧ b ∈ sets log s}

/-- **The answers of a query are the set of one state.** If every set of `sets` has
probability at most `ε`, so have the answers that `stateTargets` gives a query: a query
samples from one valid state at most. -/
theorem uniform_stateTargets_le {len : ℕ} (hlen : len < 2 ^ 64)
    {sets : blake3.Log → Transcript → Set Block} {ε : ℝ≥0∞}
    (h : ∀ log s, (uniform Block).toOuterMeasure (sets log s) ≤ ε) (log : blake3.Log)
    (input : Context × List UInt8) :
    (uniform Block).toOuterMeasure (stateTargets len sets log input) ≤ ε := by
  by_cases hstate : ∃ s : Transcript, s.Valid ∧ s.sampleQuery len = input
  · obtain ⟨s, hs, hinput⟩ := hstate
    refine le_trans ((uniform Block).toOuterMeasure.mono ?_) (h log s)
    rintro b ⟨s', hs', hinput', hb⟩
    have hsame := (Transcript.sampleQuery_inj hs' hs hlen hlen (hinput'.trans hinput.symm)).1
    rwa [hsame] at hb
  · have hempty : stateTargets len sets log input = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun b hb => ?_
      obtain ⟨s, hs, hinput, -⟩ := hb
      exact hstate ⟨s, hs, hinput⟩
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

/-- **A class of single challenges, by their states.** The set of bad answers of a sample of
`len` bytes is a function of the state that it samples from and of the log before its query.
The run goes wrong when the answer to such a query is in the set of its state. -/
def Way.ofStates (len : ℕ) (sets : blake3.Log → Transcript → Set Block) (term : Term) : Way :=
  Way.ofTargets (onTranscript (stateTargets len sets)) term

/-- **The chance of a class of single challenges, by their states.** If every set has
probability at most the value of the term, a computation with `q i` queries to each oracle `i`
goes wrong that way with probability at most the number of its queries times the term. -/
theorem Way.ofStates_le {α : Type} {len : ℕ} (hlen : len < 2 ^ 64)
    {sets : blake3.Log → Transcript → Set Block} {term : Term}
    (hsets : ∀ log s, (uniform Block).toOuterMeasure (sets log s) ≤ bound term.error)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (Way.ofStates len sets term).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * term.error) :=
  Way.ofTargets_le (uniform_onTranscript_le (uniform_stateTargets_le hlen hsets)) hq

/-- **A class of single challenges charges the queries of one stage.** Suppose that every set
has probability at most the value of the term, and that a set is empty unless its state has
the context `k`, which is not a context of the proofs of work. Then the class charges a query
of the stage with that context its term, and any other query nothing. -/
theorem Way.ofStates_stage {len : ℕ} (hlen : len < 2 ^ 64)
    {sets : blake3.Log → Transcript → Set Block} {term : Term}
    (hsets : ∀ log s, (uniform Block).toOuterMeasure (sets log s) ≤ bound term.error)
    {k : Context} (hwork : k ≠ .openingWork) (hcircuit : k ≠ .circuitWork)
    (hstage : ∀ log s b, b ∈ sets log s → s.context = k) :
    (Way.ofStates len sets term).OfStage k := by
  refine (hits_charged (onTranscript (stateTargets len sets))).mono (fun _ h => h)
    fun log x _ _ => ?_
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    change (uniform Block).toOuterMeasure (stateTargets len sets log input) ≤ _
    by_cases hne : (stateTargets len sets log input).Nonempty
    · obtain ⟨b, s, -, rfl, hb⟩ := hne
      have hk : s.context = k := hstage log s b hb
      rw [stageCharge_of_stageOf ((stageOf_sampleQuery (hk ▸ hwork) (hk ▸ hcircuit) log
        len).trans (congrArg some hk))]
      exact uniform_stateTargets_le hlen hsets log _
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]
      exact zero_le
  all_goals
    change (uniform _).toOuterMeasure (∅ : Set _) ≤ _
    rw [MeasureTheory.measure_empty]
    exact zero_le

/-- **From a challenge to a bad log.** Suppose that a run against the functions `O` samples
`len` bytes from the valid state `s`, and that the answer is in the set of `s` for the log
before that query. Then the log of the run is bad in the class. -/
theorem Way.ofStates_bad {α : Type} (A : Blake3Comp α) (O : blake3.Tables) {len : ℕ}
    {sets : blake3.Log → Transcript → Set Block} {term : Term} {s : Transcript} (hs : s.Valid)
    (hx : (⟨.transcript, s.sampleQuery len⟩ : blake3.Query) ∈ A.queries O)
    (h : ∀ after before : blake3.Log,
      A.logFrom O [] = after
          ++ ⟨⟨.transcript, s.sampleQuery len⟩, O .transcript (s.sampleQuery len)⟩ :: before →
        O .transcript (s.sampleQuery len) ∈ sets before s) :
    (Way.ofStates len sets term).Bad (A.logFrom O []) :=
  hits_logFrom_of_mem_queries A O hx (bad := onTranscript (stateTargets len sets))
    fun after before hlog => ⟨s, hs, rfl, h after before hlog⟩

/-! ## The two kinds of single challenge -/

/-- The class of the Pallas challenges, 64 bytes each, whose sets, which `sets` gives for the
log before the query and the state that the challenge is sampled from, have at most `n`
elements. -/
def Way.ofPallasStates (sets : blake3.Log → Transcript → Set PallasBaseField) (n : ℕ) : Way :=
  Way.ofStates 64 (fun log s => {b | pallasOfBlock b ∈ sets log s}) (Term.pallas n)

/-- **The chance of a class of Pallas challenges.** With sets of at most `n` elements, the
class has the term `Term.pallas n`. -/
theorem Way.ofPallasStates_le {α : Type} {sets : blake3.Log → Transcript → Set PallasBaseField}
    {n : ℕ} (hsets : ∀ log s, (sets log s).ncard ≤ n) {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (Way.ofPallasStates sets n).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (Term.pallas n).error) := by
  refine Way.ofStates_le (by norm_num) (fun log s => ?_) hq
  rw [bound_error _ (by norm_num [Term.pallas])]
  simpa [Term.pallas] using uniform_pallasOfBlock_le (hsets log s)

/-- The class of the challenges of 16 bytes that are elements of the extension of the fp64
field, whose sets have at most `n` elements. An answer whose bytes are not an element is in no
set: the verifier samples again, from another state. -/
def Way.ofFq2States (sets : blake3.Log → Transcript → Set Fq2) (n : ℕ) : Way :=
  Way.ofStates 16 (fun log s => {b | ∃ c ∈ sets log s, fq2OfBlock? b = some c})
    (Term.bytes16 n)

/-- **A class of challenges of the extension of the fp64 field charges the queries of one
stage.** With sets of at most `n` elements, which are empty unless the state has the context
`k`, not a context of the proofs of work, the class charges a query of the stage with that
context `Term.bytes16 n`, and any other query nothing. -/
theorem Way.ofFq2States_stage {sets : blake3.Log → Transcript → Set Fq2} {n : ℕ}
    (hsets : ∀ log s, (sets log s).ncard ≤ n) {k : Context} (hwork : k ≠ .openingWork)
    (hcircuit : k ≠ .circuitWork) (hstage : ∀ log s c, c ∈ sets log s → s.context = k) :
    (Way.ofFq2States sets n).OfStage k := by
  refine Way.ofStates_stage (by norm_num) (fun log s => ?_) hwork hcircuit
    fun log s b ⟨c, hc, _⟩ => hstage log s c hc
  rw [bound_error _ (by norm_num [Term.bytes16])]
  simpa [Term.bytes16] using uniform_fq2OfBlock_le (hsets log s)

/-! ## A set that is given by what the state determines -/

/-- **A set by the data of a state.** Take the elements that are in the set `S d` of some
datum `d` with the property `P`. If two data with the property have the same set, and each set
has at most `n` elements, there are at most `n` such elements. A class takes for `P` that the
datum gives the state, and then the first hypothesis is that the state determines what the set
depends on. -/
theorem ncard_setOf_exists_le {α D : Type*} {P : D → Prop} {S : D → Set α} {n : ℕ}
    (hsame : ∀ d d', P d → P d' → S d = S d') (hcard : ∀ d, P d → (S d).ncard ≤ n) :
    {a | ∃ d, P d ∧ a ∈ S d}.ncard ≤ n := by
  by_cases hdatum : ∃ d, P d
  · obtain ⟨d, hd⟩ := hdatum
    have hset : {a | ∃ d, P d ∧ a ∈ S d} = S d := by
      ext a
      refine ⟨?_, fun ha => ⟨d, hd, ha⟩⟩
      rintro ⟨d', hd', ha⟩
      rwa [hsame d d' hd hd']
    rw [hset]
    exact hcard d hd
  · have hempty : {a | ∃ d, P d ∧ a ∈ S d} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨d, hd, -⟩ := ha
      exact hdatum ⟨d, hd⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le n

end PQZcash.Hinoki.Composition

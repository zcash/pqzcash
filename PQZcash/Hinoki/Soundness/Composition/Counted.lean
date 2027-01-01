module

public import PQZcash.Hinoki.Soundness.Composition
public import PQZcash.Oracle.Charge

@[expose] public section

/-!
# The queries that a class counts

A verifier's game may ask queries that no challenge of a class can come from. The game of the
composition asks for the binding points of a commitment before each query that holds one, in the
context of the witness binding. A class whose challenges are sampled in another context has no
challenge among the answers to those queries, so its chance needs to count only the other
queries.

`Counted x` says that the query `x` is not a query to the transcript oracle in the context of
the witness binding. The game asks at most as many counted queries as the game without the
binding points asks queries (`ChargeBound Counted`).

## The stage of a query

The stages of the verifier have transcripts in different contexts: the circuit proof, the fp64
reduction, the ring switch, the opening, and the witness binding for the binding points. So a
query to the transcript oracle can start a test of one stage only, and a class needs to charge
only the queries of its stage. `stageOf log x` is the context of the stage that the query `x`
can start a test of, after the log `log`:

* a sample or a digest is of the context that it is asked in;
* the hash of a proof of work of the circuit transcript is of the circuit proof;
* the hash of a proof of work of the other transcripts is asked in one context for the three
  of them. It has the first 32 bytes of a digest, and it is of the context in which the log has
  an answer with those bytes (`DigestIn`). There is one such context unless two answers of the
  log agree in their first 32 bytes, which is one of the events of two queries.

A query to another oracle starts no test of a class.

`stageCharge k δ` is the charge `δ` for the queries of the stage with the context `k`, and 0
for the others. `Way.OfStage w k` says that the class `w` has that charge, with its term
(`Charged`), and `Way.OfStage.le` is its chance for a computation with a budget. A query is of
one stage, so the charges of three different stages add up to the largest of the three at most
(`stageCharge_add_add_le`).

## What is not here

Which classes have empty sets outside the context of their stage, and the count of the game:
both are with the classes and the game.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-- **A query that is not for a binding point**: any query but one to the transcript oracle in
the context of the witness binding. -/
def Counted (x : blake3.Query) : Prop :=
  ¬∃ bytes : List UInt8, x = ⟨.transcript, (Context.witnessBinding, bytes)⟩

/-- A sample from a state in the context of the witness binding is not counted. -/
theorem not_counted_sampleQuery {s : Transcript} (hs : s.context = .witnessBinding) (n : ℕ) :
    ¬Counted ⟨.transcript, s.sampleQuery n⟩ :=
  not_not.mpr ⟨(s.sampleQuery n).snd,
    congrArg (fun input => (⟨.transcript, input⟩ : blake3.Query)) (Prod.ext hs rfl)⟩

/-! ## The stage of a query -/

/-- The log has an answer of the transcript oracle, to a query in the context `c`, whose first
32 bytes are the first 32 of `bytes`. -/
def DigestIn (log : blake3.Log) (bytes : List UInt8) (c : Context) : Prop :=
  ∃ (asked : List UInt8) (digest : Block),
    (⟨⟨.transcript, (c, asked)⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1) ∈ log
      ∧ digest.toList.take 32 = bytes.take 32

open Classical in
/-- **The stage that a query can start a test of**, as the context of the stage's transcript,
after a log. A query in the context of the proofs of work of the circuit proof is of the
circuit proof. One in the context of the other proofs of work is of a context in which the log
has an answer with its first 32 bytes, if there is one. Any other query to the transcript
oracle is of its own context, and a query to another oracle is of none. -/
noncomputable def stageOf (log : blake3.Log) : blake3.Query → Option Context
  | ⟨.transcript, (context, bytes)⟩ =>
    if context = .openingWork then
      if h : ∃ c, DigestIn log bytes c then some (Classical.choose h) else none
    else if context = .circuitWork then some .circuitProof
    else some context
  | _ => none

/-- A sample from a state is of the state's context, if that is not a context of the proofs of
work. -/
theorem stageOf_sampleQuery {s : Transcript} (hwork : s.context ≠ .openingWork)
    (hcircuit : s.context ≠ .circuitWork) (log : blake3.Log) (n : ℕ) :
    stageOf log ⟨.transcript, s.sampleQuery n⟩ = some s.context :=
  (ite_eq_right hwork).trans (ite_eq_right hcircuit)

/-- The hash of a proof of work of the circuit transcript is of the circuit proof. -/
theorem stageOf_circuitWorkQuery (log : blake3.Log) (seed : Vector UInt8 32) (nonce : UInt64) :
    stageOf log ⟨.transcript, Transcript.circuitWorkQuery seed nonce⟩ = some .circuitProof :=
  rfl

/-- A query that is not counted is of the context of the witness binding. -/
theorem stageOf_of_not_counted {x : blake3.Query} (h : ¬Counted x) (log : blake3.Log) :
    stageOf log x = some .witnessBinding := by
  obtain ⟨bytes, rfl⟩ := not_not.mp h
  rfl

/-! ## The charge of a class of one stage -/

/-- **The charge of a class of one stage**: `δ` for a query of the stage whose transcript has
the context `k`, after the log, and 0 for any other query. -/
noncomputable def stageCharge (k : Context) (δ : ℝ≥0∞) (log : blake3.Log) (x : blake3.Query) :
    ℝ≥0∞ :=
  if stageOf log x = some k then δ else 0

/-- The charge of a query is at most the charge of a query of the stage. -/
theorem stageCharge_le (k : Context) (δ : ℝ≥0∞) (log : blake3.Log) (x : blake3.Query) :
    stageCharge k δ log x ≤ δ := by
  unfold stageCharge
  split
  · exact le_rfl
  · exact zero_le

/-- A query of the stage has the charge. -/
theorem stageCharge_of_stageOf {k : Context} {log : blake3.Log} {x : blake3.Query}
    (h : stageOf log x = some k) (δ : ℝ≥0∞) : stageCharge k δ log x = δ :=
  ite_eq_left h

/-- A query of another stage has charge 0. -/
theorem stageCharge_of_ne {k other : Context} {log : blake3.Log} {x : blake3.Query}
    (h : stageOf log x = some other) (hne : other ≠ k) (δ : ℝ≥0∞) : stageCharge k δ log x = 0 :=
  ite_eq_right fun hk => hne (Option.some.inj (h.symm.trans hk))

/-- The charges of one stage add up. -/
theorem stageCharge_add (k : Context) (δ δ' : ℝ≥0∞) (log : blake3.Log) (x : blake3.Query) :
    stageCharge k δ log x + stageCharge k δ' log x = stageCharge k (δ + δ') log x := by
  unfold stageCharge
  split
  · rfl
  · exact add_zero 0

/-- **A query is of one stage.** The charges of three different stages add up, for any query,
to the largest of the three at most. -/
theorem stageCharge_add_add_le {k₁ k₂ k₃ : Context} (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃)
    (h₂₃ : k₂ ≠ k₃) (δ₁ δ₂ δ₃ : ℝ≥0∞) (log : blake3.Log) (x : blake3.Query) :
    stageCharge k₁ δ₁ log x + (stageCharge k₂ δ₂ log x + stageCharge k₃ δ₃ log x)
      ≤ max (max δ₁ δ₂) δ₃ := by
  by_cases h₁ : stageOf log x = some k₁
  · rw [stageCharge_of_ne h₁ h₁₂, stageCharge_of_ne h₁ h₁₃, add_zero, add_zero]
    exact (stageCharge_le k₁ δ₁ log x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hzero : stageCharge k₁ δ₁ log x = 0 := ite_eq_right h₁
    rw [hzero, zero_add]
    by_cases h₂ : stageOf log x = some k₂
    · rw [stageCharge_of_ne h₂ h₂₃, add_zero]
      exact (stageCharge_le k₂ δ₂ log x).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hzero' : stageCharge k₂ δ₂ log x = 0 := ite_eq_right h₂
      rw [hzero', zero_add]
      exact (stageCharge_le k₃ δ₃ log x).trans (le_max_right _ _)

/-- The charges of the classes of one stage add up to the charge of their sum. -/
theorem sum_map_stageCharge {κ : Type*} (k : Context) (δ : κ → ℝ≥0∞) (l : List κ)
    (log : blake3.Log) (x : blake3.Query) :
    (l.map fun i => stageCharge k (δ i) log x).sum = stageCharge k (l.map δ).sum log x := by
  unfold stageCharge
  split
  · rfl
  · simp

/-- **A class of one stage**: the class charges a query of the stage whose transcript has the
context `k` its term, and any other query nothing. -/
def Way.OfStage (w : Way) (k : Context) : Prop :=
  Charged w.Bad (stageCharge k (bound w.term.error))

/-- **The chance of a class of one stage.** A computation with `q i` queries to each oracle `i`
goes wrong that way with probability at most the number of its queries times the term. -/
theorem Way.OfStage.le {α : Type} {w : Way} {k : Context} (h : w.OfStage k) {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | w.Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * w.term.error) := by
  rw [bound_mul, bound_natCast]
  exact Charged.queries_prob_le h (stageCharge_le k _) hq

/-- **The classes of one stage, together.** If each class of a list charges only the queries of
the stage with the context `k`, the event that the log is bad in one of them charges such a
query the sum of their terms, and any other query nothing. -/
theorem Way.charged_of_ofStage {ways : List Way} {k : Context} (h : ∀ w ∈ ways, w.OfStage k) :
    Charged (fun log => ∃ w ∈ ways, w.Bad log)
      (stageCharge k (bound ((ways.map Way.term).map Term.error).sum)) := by
  refine (Charged.exists_mem ways h).mono (fun _ hbad => hbad) fun log x _ _ => le_of_eq ?_
  rw [sum_map_stageCharge]
  congr 1
  induction ways with
  | nil => simp [bound]
  | cons w ways ih =>
    rw [List.map_cons, List.sum_cons, ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw'),
      List.map_cons, List.map_cons, List.sum_cons, bound_add]

end PQZcash.Hinoki.Composition

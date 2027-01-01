module

public import PQZcash.Hinoki.Soundness.Composition.WorkTest

@[expose] public section

/-!
# A test behind a proof of work of the circuit transcript

`PQZcash/Hinoki/Soundness/Composition/WorkTest.lean` puts the proof of work of `checkWork` in
front of a test. The circuit transcript has another proof of work, `checkCircuitWork`: it
samples a seed of 32 bytes, hashes the seed with a nonce of the proof, and goes on only if the
hash has 10 leading zero bits. Then the transcript absorbs the nonce, and the challenge is
sampled from that state. This file puts that proof of work in front of a test.

The seed is a sample, so it is in the state that the challenge is sampled from: the state
after the work is the state before it with the seed and the nonce
(`afterCircuitWork`). An adversary that wants another challenge from the same messages has to
find another nonce whose hash passes, and each try is a query.

* `SamplesAfter s x`: the query `x` is a sample from the state `s` after samples only. The
  tests here ask such queries: the samples of one challenge.
* `circuitWorkThen C asked t nonce` is the computation that asks the seed of `t` and the hash
  of the work, and runs the test `C` from the state after the nonce if the hash passes. It says
  no if the work was among the queries `asked`.
* `chance_circuitWorkThen_le`: the test passes with probability at most `2 ^ -10` times the
  chance of `C` against fresh answers, from a state after the work, given a log that has none
  of the samples after the work.
* `CircuitWorkHit C log`: for some transcript and nonce, the log has the answers to the seed,
  to the work, which passes, and to the queries of the test `C before s`, which passes, where
  `s` is the state after the nonce and `before` is the log before the first query that touched
  the test. A test is touched by a sample after its work, whatever the seed, and by the work
  for the seed that the log has.
* `circuitWorkHit_charged`: **the product**. If every test `C before s` asks only samples
  after `s`, the event of such a log, in which no two answers agree in their first 32 bytes,
  has a charge for each query (`Charged`): `2 ^ -10 * d` for a query that touches a test whose
  chance against fresh answers is at most `d`.
* `circuitWorkHit_logFrom`: a run that asks the seed, a work that passes and the queries of the
  test, which passes, has `CircuitWorkHit` in its log, *or* `WorkGuess`: the seed came out
  with the 32 bytes that a work query, asked before it, has.
* `fq2Test accept attempts s` is the test of a challenge of the extension of the fp64 field:
  it samples 16 bytes until they are an element, `attempts` times at most, and says whether
  `accept` holds of the element and the state that it was sampled from.
  `chance_fq2Test_le` bounds its chance by `attempts * n / 2 ^ 128` for sets of `n` elements.
* `Way.ofCircuitWorkFq2` is the class of the formula, with the term
  `attempts * n / (2 ^ 128 * 2 ^ 10)`. `Way.ofCircuitWorkFq2_stage`: it charges a query of the
  circuit proof that term, and any other query nothing, when its sets are empty outside that
  context. `Way.ofCircuitWorkFq2_bad` is the tie to a run.

## What is proved

The bound and the event of a run, for any family of tests, and the chance of the test of a
challenge of the extension. That the verifier's fourth stage asks these queries, and that the
set of its lemma is fixed by the log before the test is touched, is proved in
`PQZcash/Hinoki/Soundness/Composition/Verifier/BitSumcheck.lean`. The bound of `fq2Test` is a
union over the samples: it does not use that a sample is seldom no element.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## The state after the work, and the samples after a state -/

/-- The state that a challenge behind a proof of work of the circuit transcript is sampled
from: `t` after it sampled the seed and absorbed the nonce. -/
def afterCircuitWork (t : Transcript) (seed : Vector UInt8 32) (nonce : UInt64) : Transcript :=
  ⟨t.context, t.history ++ [.sampled seed.toList, .absorbed (encodeU64 nonce.toNat)]⟩

/-- The seed that the proof of work of the circuit transcript hashes, against fixed functions:
the first 32 bytes of the answer to the sample from `t`. -/
abbrev circuitSeed (O : blake3.Tables) (t : Transcript) : Vector UInt8 32 :=
  Transcript.half (O .transcript (t.sampleQuery 32))

/-- The seed and the nonce keep a transcript valid. -/
theorem valid_afterCircuitWork {t : Transcript} (ht : t.Valid) (seed : Vector UInt8 32)
    (nonce : UInt64) : (afterCircuitWork t seed nonce).Valid := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · change (Vector.toList seed).length < 2 ^ 64
      rw [Vector.length_toList]
      norm_num
    · change (encodeU64 _).length < 2 ^ 64
      rw [length_encodeU64]
      norm_num

/-- A state after a proof of work of the circuit transcript can start a block: it ends with the
nonce, which is absorbed. -/
theorem startsBlock_afterCircuitWork (t : Transcript) (seed : Vector UInt8 32) (nonce : UInt64) :
    StartsBlock (afterCircuitWork t seed nonce) := by
  intro output h
  simp [afterCircuitWork] at h

/-- The state after a proof of work of the circuit transcript fixes the state before it, the
seed and the nonce. -/
theorem afterCircuitWork_inj {t t' : Transcript} {seed seed' : Vector UInt8 32}
    {nonce nonce' : UInt64}
    (h : afterCircuitWork t seed nonce = afterCircuitWork t' seed' nonce') :
    t = t' ∧ seed = seed' ∧ nonce = nonce' := by
  have hcontext : t.context = t'.context := by
    have := congrArg Transcript.context h
    exact this
  have hhistory := congrArg Transcript.history h
  change t.history ++ [_, _] = t'.history ++ [_, _] at hhistory
  obtain ⟨hh, hlast⟩ := List.append_inj' hhistory rfl
  have hseed : seed.toList = seed'.toList := by simpa using (List.cons.inj hlast).1
  have hbytes : encodeU64 nonce.toNat = encodeU64 nonce'.toNat := by
    simpa using (List.cons.inj hlast).2
  have hnat := toListLE_inj_of_lt (w := 8) (lt_of_lt_of_eq nonce.toNat_lt (by norm_num))
    (lt_of_lt_of_eq nonce'.toNat_lt (by norm_num)) hbytes
  refine ⟨?_, Vector.toList_inj.mp hseed, UInt64.toNat_inj.mp hnat⟩
  obtain ⟨context, history⟩ := t
  obtain ⟨context', history'⟩ := t'
  cases hcontext
  cases hh
  rfl

/-- **A sample after a state**: the query `x` samples from the state `s` after samples only,
whatever their outputs were, each shorter than `2 ^ 64` bytes. The samples of one challenge
from `s` are such queries. -/
def SamplesAfter (s : Transcript) (x : blake3.Query) : Prop :=
  ∃ (outputs : List (List UInt8)) (len : ℕ),
    (∀ output ∈ outputs, output.length < 2 ^ 64) ∧ len < 2 ^ 64
      ∧ x = ⟨.transcript,
        (⟨s.context, s.history ++ outputs.map .sampled⟩ : Transcript).sampleQuery len⟩

/-- A valid state with short samples after it is valid. -/
theorem valid_samples {s : Transcript} (hs : s.Valid) {outputs : List (List UInt8)}
    (hshort : ∀ output ∈ outputs, output.length < 2 ^ 64) :
    (⟨s.context, s.history ++ outputs.map .sampled⟩ : Transcript).Valid := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hs e he
  · obtain ⟨output, houtput, rfl⟩ := List.mem_map.mp he
    exact hshort output houtput

/-- **A sample is after one state.** Two valid states that can start a block, and that have a
sample after both, are the same state. -/
theorem eq_of_samplesAfter {s s' : Transcript} {x : blake3.Query} (hs : s.Valid)
    (hs' : s'.Valid) (hstart : StartsBlock s) (hstart' : StartsBlock s')
    (h : SamplesAfter s x) (h' : SamplesAfter s' x) : s = s' := by
  obtain ⟨outputs, len, hshort, hlen, rfl⟩ := h
  obtain ⟨outputs', len', hshort', hlen', hx⟩ := h'
  have hstate := (Transcript.sampleQuery_inj (valid_samples hs hshort) (valid_samples hs' hshort')
    hlen hlen' (eq_of_heq (Sigma.mk.inj hx).2)).1
  have hcontext : s.context = s'.context := by
    have := congrArg Transcript.context hstate
    exact this
  have hhistory : s.history = s'.history := by
    have happend : s.history ++ outputs.map .sampled = s'.history ++ outputs'.map .sampled :=
      congrArg Transcript.history hstate
    refine eq_of_append_eq_append (P := fun e => ∃ output, e = .sampled output) happend ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨output, -, rfl⟩ := List.mem_map.mp he
      exact ⟨_, rfl⟩
    · intro e he
      obtain ⟨output, -, rfl⟩ := List.mem_map.mp he
      exact ⟨_, rfl⟩
    · rintro e he ⟨output, rfl⟩
      exact hstart output he
    · rintro e he ⟨output, rfl⟩
      exact hstart' output he
  obtain ⟨context, history⟩ := s
  obtain ⟨context', history'⟩ := s'
  cases hcontext
  cases hhistory
  rfl

/-- A query of a proof of work of the circuit transcript is no sample after a state whose
context is not the one of those proofs of work. -/
theorem not_samplesAfter_circuitWorkQuery {s : Transcript} (hs : s.context ≠ .circuitWork)
    (seed : Vector UInt8 32) (nonce : UInt64) :
    ¬SamplesAfter s ⟨.transcript, Transcript.circuitWorkQuery seed nonce⟩ := by
  rintro ⟨outputs, len, -, -, hx⟩
  have hquery : Transcript.circuitWorkQuery seed nonce
      = (⟨s.context, s.history ++ outputs.map .sampled⟩ : Transcript).sampleQuery len :=
    eq_of_heq (Sigma.mk.inj hx).2
  exact hs (congrArg Prod.fst hquery).symm

/-- The sample of the seed is no sample after the work that hashes it: the state after the
work is longer. -/
theorem not_samplesAfter_seedQuery {t : Transcript} (ht : t.Valid) (seed : Vector UInt8 32)
    (nonce : UInt64) :
    ¬SamplesAfter (afterCircuitWork t seed nonce) ⟨.transcript, t.sampleQuery 32⟩ := by
  rintro ⟨outputs, len, hshort, hlen, hx⟩
  have hstate := (Transcript.sampleQuery_inj ht
    (valid_samples (valid_afterCircuitWork ht seed nonce) hshort) (by norm_num) hlen
    (eq_of_heq (Sigma.mk.inj hx).2)).1
  have hlength := congrArg (fun u : Transcript => u.history.length) hstate
  simp [afterCircuitWork] at hlength

/-! ## The test -/

/-- **A test behind a proof of work of the circuit transcript**: ask the sample of the seed
from `t` and the hash of the seed with the nonce, and, if the hash has 10 leading zero bits,
run the test `C` from the state after the nonce. The test says no if the work is among the
queries `asked`. -/
def circuitWorkThen (C : Transcript → Blake3Comp Bool) (asked : List blake3.Query)
    (t : Transcript) (nonce : UInt64) : Blake3Comp Bool :=
  .query .transcript (t.sampleQuery 32) fun answer =>
    if (⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩ :
        blake3.Query) ∈ asked then
      .pure false
    else
      .query .transcript (Transcript.circuitWorkQuery (Transcript.half answer) nonce) fun hash =>
        if 10 ≤ Transcript.leadingZeros 4 hash then
          C (afterCircuitWork t (Transcript.half answer) nonce)
        else .pure false

/-- The chance of the work and the test, given a log that has neither the work nor a sample
after the state of the test: `2 ^ -10` for the work, times the chance of the test against
fresh answers. -/
theorem chance_circuitWorkTail_le {C : Blake3Comp Bool} {s : Transcript} {d : ℝ≥0∞}
    (hreach : ∀ x, C.Reaches x → SamplesAfter s x) (hchance : chance C [] ≤ d)
    (work : Context × List UInt8) (hwork : ¬SamplesAfter s ⟨.transcript, work⟩)
    {log : blake3.Log} (hlog : ∀ e ∈ log, ¬SamplesAfter s e.1)
    (hnew : (⟨.transcript, work⟩ : blake3.Query) ∉ log.keys) :
    chance (MultiOracleComp.query (spec := blake3) .transcript work fun hash =>
        if 10 ≤ Transcript.leadingZeros 4 hash then C else .pure false) log
      ≤ (2 ^ 10 : ℝ≥0∞)⁻¹ * d := by
  refine (chance_query_of_none (spec := blake3) (i := .transcript) (t := work) _
    (List.dlookup_eq_none.mpr hnew)).trans_le ?_
  calc ∑ hash : Block, uniform Block hash
        * chance (if 10 ≤ Transcript.leadingZeros 4 hash then C else .pure false)
          (⟨⟨.transcript, work⟩, hash⟩ :: log)
      ≤ ∑ hash : Block,
          {b : Block | 10 ≤ Transcript.leadingZeros 4 b}.indicator (uniform Block) hash * d := by
        refine Finset.sum_le_sum fun hash _ => ?_
        by_cases hpass : 10 ≤ Transcript.leadingZeros 4 hash
        · rw [Set.indicator_of_mem (show hash ∈ {b : Block | 10 ≤ Transcript.leadingZeros 4 b}
            from hpass)]
          simp only [hpass, ↓reduceIte]
          have huntouched := chance_of_untouched C []
            (⟨⟨.transcript, work⟩, hash⟩ :: log) fun e he hreach' => by
              rcases List.mem_cons.mp he with rfl | he
              · exact hwork (hreach _ hreach')
              · exact hlog e he (hreach _ hreach')
          rw [List.nil_append] at huntouched
          rw [huntouched]
          gcongr
        · rw [Set.indicator_of_notMem
            (show hash ∉ {b : Block | 10 ≤ Transcript.leadingZeros 4 b} from hpass)]
          simp only [hpass, ↓reduceIte, chance_pure, Bool.false_eq_true, mul_zero, zero_mul,
            le_refl]
    _ = (uniform Block).toOuterMeasure {b | 10 ≤ Transcript.leadingZeros 4 b} * d := by
        rw [PMF.toOuterMeasure_apply_fintype, Finset.sum_mul]
    _ = (2 ^ 10 : ℝ≥0∞)⁻¹ * d := by
        rw [Transcript.leadingZeros_prob (by norm_num) (by norm_num)]

/-- **The chance of a test behind a proof of work of the circuit transcript.** Take a valid
transcript whose context is not the one of those proofs of work. Given a log that has no sample
after the work, whatever the seed, a test that asks only samples after its state passes behind
the work with probability at most `2 ^ -10 * d`, if it passes against fresh answers with
probability at most `d` from the state after the work, whatever the seed. The whole test says
no for a work that is in the log. The log may have the seed. -/
theorem chance_circuitWorkThen_le {C : Transcript → Blake3Comp Bool} {t : Transcript}
    {nonce : UInt64} {d : ℝ≥0∞} (ht : t.Valid) (hcontext : t.context ≠ .circuitWork)
    (hreach : ∀ s x, (C s).Reaches x → SamplesAfter s x)
    (hchance : ∀ seed, chance (C (afterCircuitWork t seed nonce)) [] ≤ d) {log : blake3.Log}
    (hlog : ∀ e ∈ log, ∀ seed, ¬SamplesAfter (afterCircuitWork t seed nonce) e.1) :
    chance (circuitWorkThen C log.keys t nonce) log ≤ (2 ^ 10 : ℝ≥0∞)⁻¹ * d := by
  -- What follows the seed, given a log that has no sample after the work and has the work only
  -- if `log` has it.
  have hrest : ∀ (answer : Block) (log' : blake3.Log),
      (∀ e ∈ log', ¬SamplesAfter (afterCircuitWork t (Transcript.half answer) nonce) e.1) →
      ((⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩ :
          blake3.Query) ∉ log.keys →
        (⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩ :
          blake3.Query) ∉ log'.keys) →
      chance (if (⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩ :
            blake3.Query) ∈ log.keys
          then .pure false
          else MultiOracleComp.query (spec := blake3) .transcript
            (Transcript.circuitWorkQuery (Transcript.half answer) nonce) fun hash =>
              if 10 ≤ Transcript.leadingZeros 4 hash then
                C (afterCircuitWork t (Transcript.half answer) nonce)
              else .pure false) log'
        ≤ (2 ^ 10 : ℝ≥0∞)⁻¹ * d := by
    intro answer log' hlog' hnew
    by_cases hasked : (⟨.transcript,
        Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩ : blake3.Query) ∈ log.keys
    · simp only [hasked, ↓reduceIte, chance_pure, Bool.false_eq_true]
      exact zero_le
    · simp only [hasked, ↓reduceIte]
      exact chance_circuitWorkTail_le (hreach _) (hchance _) _
        (not_samplesAfter_circuitWorkQuery (s := afterCircuitWork t _ nonce) hcontext _ _)
        hlog' (hnew hasked)
  cases hd : List.dlookup (⟨.transcript, t.sampleQuery 32⟩ : blake3.Query) log with
  | some answer =>
    refine (chance_query_of_some (spec := blake3) (i := .transcript) (t := t.sampleQuery 32) _
      hd).trans_le ?_
    exact hrest answer log (fun e he => hlog e he _) id
  | none =>
    refine (chance_query_of_none (spec := blake3) (i := .transcript) (t := t.sampleQuery 32) _
      hd).trans_le ?_
    have hsum : ∑ answer : Block, uniform Block answer = 1 :=
      (tsum_fintype fun answer : Block => uniform Block answer).symm.trans (PMF.tsum_coe _)
    refine (Finset.sum_le_sum fun answer _ => mul_le_mul_right
      (hrest answer (⟨⟨.transcript, t.sampleQuery 32⟩, answer⟩ :: log) ?_ ?_) _).trans_eq ?_
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact not_samplesAfter_seedQuery ht _ nonce
      · exact hlog e he _
    · intro hnew hmem
      rw [List.keys_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · have hquery : Transcript.circuitWorkQuery (Transcript.half answer) nonce
            = t.sampleQuery 32 := eq_of_heq (Sigma.mk.inj heq).2
        exact hcontext (congrArg Prod.fst hquery).symm
      · exact hnew hmem
    · change ∑ answer : Block, uniform Block answer * _ = _
      rw [← Finset.sum_mul, hsum, one_mul]

/-- Against fixed functions, if the work was not among the queries `asked` and it passes, the
test behind it says what the test says from the state after the nonce. -/
theorem runTables_circuitWorkThen {O : blake3.Tables} {C : Transcript → Blake3Comp Bool}
    {asked : List blake3.Query} {t : Transcript} {nonce : UInt64}
    (hasked : (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩ :
      blake3.Query) ∉ asked)
    (hpass : 10 ≤ Transcript.leadingZeros 4
      (O .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce))) :
    (circuitWorkThen C asked t nonce).runTables O
      = (C (afterCircuitWork t (circuitSeed O t) nonce)).runTables O := by
  simp only [circuitWorkThen, runTables, hasked, hpass, ↓reduceIte]

/-- The test behind a proof of work of the circuit transcript asks the seed, the work and the
queries of the test, and nothing else. -/
theorem mem_queries_circuitWorkThen {O : blake3.Tables} {C : Transcript → Blake3Comp Bool}
    {asked : List blake3.Query} {t : Transcript} {nonce : UInt64} {x : blake3.Query}
    (hx : x ∈ (circuitWorkThen C asked t nonce).queries O) :
    x = ⟨.transcript, t.sampleQuery 32⟩
      ∨ x = ⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩
      ∨ x ∈ (C (afterCircuitWork t (circuitSeed O t) nonce)).queries O := by
  by_cases hasked : (⟨.transcript,
      Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩ : blake3.Query) ∈ asked
  · simp only [circuitWorkThen, queries, hasked, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact Or.inl hx
  · by_cases hpass : 10 ≤ Transcript.leadingZeros 4
        (O .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce))
    · simp only [circuitWorkThen, queries, hasked, hpass, ↓reduceIte, List.mem_cons] at hx
      exact hx
    · simp only [circuitWorkThen, queries, hasked, hpass, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)

/-! ## A test behind a proof of work of the circuit transcript that passes -/

/-- The query `x` touches the test behind the proof of work of the transcript `t` with the
nonce, after the log `before`: it is a sample after the work, whatever the seed, or it is the
work for the seed that `before` has. -/
def TouchesCircuitWork (before : blake3.Log) (t : Transcript) (nonce : UInt64)
    (x : blake3.Query) : Prop :=
  (∃ seed, SamplesAfter (afterCircuitWork t seed nonce) x)
    ∨ ∃ answer : Block,
      (⟨⟨.transcript, t.sampleQuery 32⟩, answer⟩ : Σ x : blake3.Query, blake3.range x.1) ∈ before
        ∧ x = ⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩

/-- Some entry of the log touched the test when it was asked. -/
def TouchedCircuitWork (log : blake3.Log) (t : Transcript) (nonce : UInt64) : Prop :=
  ∃ after e before, log = after ++ e :: before ∧ TouchesCircuitWork before t nonce e.1

/-- **A query touches the test of one proof of work.** Two transcripts with nonces whose tests
one query touches are the same, with the same nonce, or two answers in the log agree in their
first 32 bytes. -/
theorem eq_of_touchesCircuitWork {log : blake3.Log} {t t' : Transcript} {nonce nonce' : UInt64}
    {x : blake3.Query} (ht : t.Valid) (hcontext : t.context ≠ .circuitWork) (ht' : t'.Valid)
    (hcontext' : t'.context ≠ .circuitWork) (h : TouchesCircuitWork log t nonce x)
    (h' : TouchesCircuitWork log t' nonce' x)
    (hagree : ¬log.HasProjCollision .transcript Transcript.half) : t = t' ∧ nonce = nonce' := by
  rcases h with ⟨seed, h⟩ | ⟨answer, hanswer, rfl⟩ <;>
    rcases h' with ⟨seed', h'⟩ | ⟨answer', hanswer', hx'⟩
  · have hs := eq_of_samplesAfter (valid_afterCircuitWork ht seed nonce)
      (valid_afterCircuitWork ht' seed' nonce') (startsBlock_afterCircuitWork t seed nonce)
      (startsBlock_afterCircuitWork t' seed' nonce') h h'
    obtain ⟨rfl, -, rfl⟩ := afterCircuitWork_inj hs
    exact ⟨rfl, rfl⟩
  · rw [hx'] at h
    exact absurd h
      (not_samplesAfter_circuitWorkQuery (s := afterCircuitWork t seed nonce) hcontext _ _)
  · exact absurd h'
      (not_samplesAfter_circuitWorkQuery (s := afterCircuitWork t' seed' nonce') hcontext' _ _)
  · have hquery : Transcript.circuitWorkQuery (Transcript.half answer) nonce
        = Transcript.circuitWorkQuery (Transcript.half answer') nonce' :=
      eq_of_heq (Sigma.mk.inj hx').2
    obtain ⟨hhalf, rfl⟩ := Transcript.circuitWorkQuery_inj hquery
    by_cases hsame : t = t'
    · exact ⟨hsame, rfl⟩
    · exact absurd ⟨t.sampleQuery 32, t'.sampleQuery 32, answer, answer',
        fun hq => hsame (Transcript.sampleQuery_inj ht ht' (by norm_num) (by norm_num) hq).1,
        hhalf, hanswer, hanswer'⟩ hagree

/-- A test behind a proof of work of the circuit transcript, as a query starts it: the log
before the query, the transcript before the work, and the nonce. -/
structure CircuitStart where
  /-- The log before the query that touched the test first. -/
  before : blake3.Log
  /-- The transcript that the seed is sampled from. -/
  state : Transcript
  /-- The nonce of the work. -/
  nonce : UInt64

open Classical in
/-- The test behind a proof of work of the circuit transcript that a query touches first: a
transcript and a nonce whose test the query touches after the log, if no entry of the log
touched it, with the log. -/
noncomputable def circuitWorkStarts (log : blake3.Log) (x : blake3.Query) : List CircuitStart :=
  if h : ∃ start : CircuitStart, start.before = log ∧ start.state.Valid
      ∧ start.state.context ≠ .circuitWork
      ∧ TouchesCircuitWork log start.state start.nonce x
      ∧ ¬TouchedCircuitWork log start.state start.nonce
  then [Classical.choose h] else []

/-- The first query that touches a test behind a proof of work of the circuit transcript
starts it, unless two answers in the log agree in their first 32 bytes. -/
theorem mem_circuitWorkStarts {log : blake3.Log} {x : blake3.Query} {t : Transcript}
    {nonce : UInt64} (ht : t.Valid) (hcontext : t.context ≠ .circuitWork)
    (hx : TouchesCircuitWork log t nonce x) (hlog : ¬TouchedCircuitWork log t nonce)
    (hagree : ¬log.HasProjCollision .transcript Transcript.half) :
    (⟨log, t, nonce⟩ : CircuitStart) ∈ circuitWorkStarts log x := by
  have hex : ∃ start : CircuitStart, start.before = log ∧ start.state.Valid
      ∧ start.state.context ≠ .circuitWork
      ∧ TouchesCircuitWork log start.state start.nonce x
      ∧ ¬TouchedCircuitWork log start.state start.nonce :=
    ⟨⟨log, t, nonce⟩, rfl, ht, hcontext, hx, hlog⟩
  have hchoose : Classical.choose hex = ⟨log, t, nonce⟩ := by
    have hspec := Classical.choose_spec hex
    revert hspec
    generalize Classical.choose hex = start
    rintro ⟨hbefore, ht', hcontext', hx', -⟩
    obtain ⟨hstate, hnonce⟩ := eq_of_touchesCircuitWork ht' hcontext' ht hcontext hx' hx hagree
    obtain ⟨before, state, nonce'⟩ := start
    dsimp only at hbefore hstate hnonce
    rw [hbefore, hstate, hnonce]
  unfold circuitWorkStarts
  split
  · exact List.mem_singleton.mpr (by rw [← hchoose])
  · next h => exact absurd hex h

/-- **A test behind a proof of work of the circuit transcript passes.** For some valid
transcript `t`, not one of those proofs of work, and some nonce: the log has the answers to the
sample of the seed from `t`, to the work for the seed and the nonce, which passes, and to the
queries of the test `C before s`, which passes, where `s` is `t` after the seed and the nonce
and `before` is the log before the first entry that touched the test, and has not the work.
The functions `O` are any that give the answers of the log. -/
def CircuitWorkHit (C : blake3.Log → Transcript → Blake3Comp Bool) (log : blake3.Log) : Prop :=
  ∃ (t : Transcript) (nonce : UInt64) (O : blake3.Tables) (after : blake3.Log)
    (e : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
    t.Valid ∧ t.context ≠ .circuitWork ∧ log = after ++ e :: before
      ∧ TouchesCircuitWork before t nonce e.1
      ∧ ¬TouchedCircuitWork before t nonce
      ∧ (∀ e' ∈ log, O e'.1.1 e'.1.2 = e'.2)
      ∧ (⟨.transcript, t.sampleQuery 32⟩ : blake3.Query) ∈ log.keys
      ∧ (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩ :
        blake3.Query) ∈ log.keys
      ∧ (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩ :
        blake3.Query) ∉ before.keys
      ∧ (∀ x ∈ (C before (afterCircuitWork t (circuitSeed O t) nonce)).queries O, x ∈ log.keys)
      ∧ 10 ≤ Transcript.leadingZeros 4
        (O .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce))
      ∧ (C before (afterCircuitWork t (circuitSeed O t) nonce)).runTables O = true

/-- **The product for a test behind a proof of work of the circuit transcript, as a charge for
each query.** Suppose that each test `C before s` asks only samples after `s`. Take a charge
such that, for a query that touches the test of a valid transcript and a nonce after a log in
which no two answers agree in their first 32 bytes, the charge is at least `2 ^ -10 * d` for
some `d`, where the tests from the states after the work pass against fresh answers with
probability at most `d`, whatever the seed. Then the event that a test passes behind a passed
proof of work, and no two answers agree in their first 32 bytes, has that charge. -/
theorem circuitWorkHit_charged {C : blake3.Log → Transcript → Blake3Comp Bool}
    (hreach : ∀ before s x, (C before s).Reaches x → SamplesAfter s x)
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before t nonce x, t.Valid → t.context ≠ .circuitWork →
      TouchesCircuitWork before t nonce x →
      ¬before.HasProjCollision .transcript Transcript.half →
      ∃ d : ℝ≥0∞, (∀ seed, chance (C before (afterCircuitWork t seed nonce)) [] ≤ d)
        ∧ (2 ^ 10 : ℝ≥0∞)⁻¹ * d ≤ c before x) :
    Charged (fun log => CircuitWorkHit C log
      ∧ ¬log.HasProjCollision .transcript Transcript.half) c := by
  refine (tests_charged
    (fun start : CircuitStart =>
      circuitWorkThen (C start.before) start.before.keys start.state start.nonce)
    circuitWorkStarts
    (Excl := fun log => log.HasProjCollision .transcript Transcript.half) (c := c)
    ?_ ?_).mono ?_ fun _ _ _ _ => le_rfl
  · rintro log e ⟨x, x', r, r', hne, hf, hx, hx'⟩
    exact ⟨x, x', r, r', hne, hf, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hx'⟩
  · intro log x _ _ hagree
    unfold circuitWorkStarts
    split
    · next h =>
      obtain ⟨hbefore, hp, hcontext, htouch, huntouched⟩ := Classical.choose_spec h
      rw [List.map_singleton, List.sum_singleton, hbefore]
      obtain ⟨d, hd, hle⟩ := hc log _ _ x hp hcontext htouch hagree
      refine (chance_circuitWorkThen_le hp hcontext (hreach _) hd
        fun e he seed hin => huntouched ?_).trans hle
      obtain ⟨after, before, hsplit⟩ := List.append_of_mem he
      exact ⟨after, e, before, hsplit, Or.inl ⟨seed, hin⟩⟩
    · exact zero_le
  · rintro log ⟨⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched,
      hagrees, hseed, hwork, hasked, htest, hpass, hacc⟩, hcollision⟩
    have hqueries : ∀ x ∈ (circuitWorkThen (C before) before.keys t nonce).queries O,
        x ∈ log.keys := by
      intro x hx
      rcases mem_queries_circuitWorkThen hx with rfl | rfl | hx
      · exact hseed
      · exact hwork
      · exact htest x hx
    refine ⟨hcollision, ⟨before, t, nonce⟩, ?_, ?_⟩
    · rw [hlog]
      refine mem_startedBy_append _ after e before
        (mem_circuitWorkStarts ht hcontext htouches huntouched fun hbefore => hcollision ?_)
      obtain ⟨x, x', r, r', hne, hf, hx, hx'⟩ := hbefore
      rw [hlog]
      exact ⟨x, x', r, r', hne, hf, List.mem_append_right _ (List.mem_cons_of_mem _ hx),
        List.mem_append_right _ (List.mem_cons_of_mem _ hx')⟩
    · change chance (circuitWorkThen (C before) before.keys t nonce) log = 1
      rw [chance_of_agrees _ O hagrees hqueries, runTables_circuitWorkThen hasked hpass, hacc]
      rfl

/-! ## The test of a run behind a proof of work of the circuit transcript -/

/-- The work for the seed that a log has was not asked before the test was touched, unless it
was asked before the seed came out. -/
theorem circuitWork_notMem_keys {log after before : blake3.Log}
    {e : Σ x : blake3.Query, blake3.range x.1} {O : blake3.Tables} {t : Transcript}
    {nonce : UInt64} (hcontext : t.context ≠ .circuitWork) (hlog : log = after ++ e :: before)
    (hagrees : ∀ e' ∈ log, O e'.1.1 e'.1.2 = e'.2)
    (hseed : (⟨.transcript, t.sampleQuery 32⟩ : blake3.Query) ∈ log.keys)
    (huntouched : ¬TouchedCircuitWork before t nonce) (hguess : ¬WorkGuess log) :
    (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩ :
      blake3.Query) ∉ before.keys := by
  intro hmem
  obtain ⟨hash, hhash⟩ := List.exists_of_mem_keys hmem
  obtain ⟨b1, b2, hbefore⟩ := List.append_of_mem hhash
  obtain ⟨answer, hentry⟩ := List.exists_of_mem_keys hseed
  have hO : circuitSeed O t = Transcript.half answer :=
    congrArg Transcript.half (hagrees _ hentry)
  rw [hO] at hbefore
  by_cases hb2 : (⟨⟨.transcript, t.sampleQuery 32⟩, answer⟩ :
      Σ x : blake3.Query, blake3.range x.1) ∈ b2
  · exact huntouched ⟨b1, _, b2, hbefore, Or.inr ⟨answer, hb2, rfl⟩⟩
  · have hsplit : log = (after ++ e :: b1)
        ++ (⟨⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩, hash⟩ :
          Σ x : blake3.Query, blake3.range x.1) :: b2 := by
      rw [hlog, hbefore, List.append_assoc, List.cons_append]
    rw [hsplit] at hentry
    rcases List.mem_append.mp hentry with hfront | hback
    · obtain ⟨l1, l2, hfront⟩ := List.append_of_mem hfront
      refine hguess ⟨l1, t.sampleQuery 32, answer, l2
        ++ (⟨⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩, hash⟩ :
          Σ x : blake3.Query, blake3.range x.1) :: b2, ?_, Or.inr ⟨nonce, ?_⟩⟩
      · rw [hsplit, hfront, List.append_assoc, List.cons_append]
      · exact List.mem_keys_of_mem (List.mem_append_right _ List.mem_cons_self)
    · rcases List.mem_cons.mp hback with heq | hback
      · have hquery : t.sampleQuery 32
            = Transcript.circuitWorkQuery (Transcript.half answer) nonce :=
          eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2
        exact hcontext (congrArg Prod.fst hquery)
      · exact hb2 hback

/-- **A test of a run behind a proof of work of the circuit transcript.** Suppose that a
computation, run against the functions `O`, asks the sample of the seed from a valid transcript
`t`, the work for the seed and a nonce, which passes, and the queries of the test `C before s`
for every log `before`, where `s` is `t` after the seed and the nonce; and that the test passes
for the log `before` any entry that touches it. Then the log of the run has the test behind
its proof of work, *or* a work in it was asked before its seed came out. -/
theorem circuitWorkHit_logFrom {α : Type} {C : blake3.Log → Transcript → Blake3Comp Bool}
    (A : Blake3Comp α) (O : blake3.Tables) {t : Transcript} {nonce : UInt64} (ht : t.Valid)
    (hcontext : t.context ≠ .circuitWork)
    (hseed : (⟨.transcript, t.sampleQuery 32⟩ : blake3.Query) ∈ A.queries O)
    (hwork : (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩ :
      blake3.Query) ∈ A.queries O)
    (hpass : 10 ≤ Transcript.leadingZeros 4
      (O .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce)))
    (hqueries : ∀ before,
      ∀ x ∈ (C before (afterCircuitWork t (circuitSeed O t) nonce)).queries O, x ∈ A.queries O)
    (hacc : ∀ after e before, A.logFrom O [] = after ++ e :: before →
      TouchesCircuitWork before t nonce e.1 →
      (C before (afterCircuitWork t (circuitSeed O t) nonce)).runTables O = true) :
    CircuitWorkHit C (A.logFrom O []) ∨ WorkGuess (A.logFrom O []) := by
  by_cases hguess : WorkGuess (A.logFrom O [])
  · exact Or.inr hguess
  refine Or.inl ?_
  have hspec := A.logFrom_spec O (log := []) fun _ he => by cases he
  have hkeys : ∀ x ∈ A.queries O, x ∈ (A.logFrom O []).keys := fun x hx =>
    List.mem_keys_of_mem (A.mem_logFrom O hx)
  -- The work touches the test, since the log has the seed before it.
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (A.mem_logFrom O hwork)
  have hbefore : (⟨⟨.transcript, t.sampleQuery 32⟩, O .transcript (t.sampleQuery 32)⟩ :
      Σ x : blake3.Query, blake3.range x.1) ∈ l₂ := by
    have hentry := A.mem_logFrom O hseed
    rw [hsplit] at hentry
    rcases List.mem_append.mp hentry with hfront | hback
    · obtain ⟨f₁, f₂, hfront⟩ := List.append_of_mem hfront
      refine absurd ⟨f₁, t.sampleQuery 32, O .transcript (t.sampleQuery 32), f₂
        ++ (⟨⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩,
          O .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce)⟩ :
            Σ x : blake3.Query, blake3.range x.1) :: l₂, ?_, Or.inr ⟨nonce,
        List.mem_keys_of_mem (List.mem_append_right _ List.mem_cons_self)⟩⟩ hguess
      rw [hsplit, hfront, List.append_assoc, List.cons_append]
    · rcases List.mem_cons.mp hback with heq | hback
      · have hquery : t.sampleQuery 32
            = Transcript.circuitWorkQuery (circuitSeed O t) nonce :=
          eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2
        exact absurd (congrArg Prod.fst hquery) hcontext
      · exact hback
  obtain ⟨after, e, before, hlog, htouches, huntouched⟩ := exists_first_split
    (P := fun (before : blake3.Log) (e : Σ x : blake3.Query, blake3.range x.1) =>
      TouchesCircuitWork before t nonce e.1) (A.logFrom O [])
    ⟨l₁, _, l₂, hsplit, Or.inr ⟨_, hbefore, rfl⟩⟩
  exact ⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched, hspec.2.2,
    hkeys _ hseed, hkeys _ hwork,
    circuitWork_notMem_keys hcontext hlog hspec.2.2 (hkeys _ hseed) huntouched hguess,
    fun x hx => hkeys x (hqueries before x hx), hpass, hacc after e before hlog htouches⟩

/-! ## The test of a challenge of the extension of the fp64 field -/

/-- **The test of a challenge of the extension of the fp64 field**: sample 16 bytes from the
state, `attempts` times at most, until they are an element, and say whether `accept` holds of
the state that the element was sampled from and of the element. A sample that is no element is
in the state of the next. With no sample left the test says no. -/
def fq2Test (accept : Transcript → Fq2 → Bool) : ℕ → Transcript → Blake3Comp Bool
  | 0, _ => .pure false
  | attempts + 1, s =>
    .query .transcript (s.sampleQuery 16) fun block =>
      match fq2OfBlock? block with
      | some c => .pure (accept s c)
      | none => fq2Test accept attempts (afterSample s block)

/-- A query that the test of a challenge can make is a sample after its state. -/
theorem samplesAfter_of_reaches_fq2Test {accept : Transcript → Fq2 → Bool} {attempts : ℕ}
    {s : Transcript} {x : blake3.Query} (h : (fq2Test accept attempts s).Reaches x) :
    SamplesAfter s x := by
  induction attempts generalizing s with
  | zero => exact absurd h (not_reaches_pure _ _)
  | succ attempts ih =>
    rcases reaches_query_iff.mp h with rfl | ⟨block, h⟩
    · exact ⟨[], 16, by simp, by norm_num, by rw [List.map_nil, List.append_nil]⟩
    · cases hc : fq2OfBlock? block with
      | some c =>
        simp only [hc] at h
        exact absurd h (not_reaches_pure _ _)
      | none =>
        simp only [hc] at h
        obtain ⟨outputs, len, hshort, hlen, hx⟩ := ih h
        refine ⟨(firstBytes 16 (by decide) block).toList :: outputs, len, ?_, hlen, ?_⟩
        · intro output houtput
          rcases List.mem_cons.mp houtput with rfl | houtput
          · rw [Vector.length_toList]
            norm_num
          · exact hshort output houtput
        · rw [hx]
          simp [afterSample, List.append_assoc]

/-- **The chance of a challenge of the extension.** Against fresh answers, the test of a
challenge from a valid state passes with probability at most `attempts * n / 2 ^ 128`, when
`accept` holds of at most `n` elements at each state in the context of that state: a sample is
in the set of its state with probability at most `n / 2 ^ 128`, and there are `attempts`
samples at most, from states in one context. -/
theorem chance_fq2Test_le {accept : Transcript → Fq2 → Bool} {n : ℕ} (attempts : ℕ)
    {s : Transcript}
    (hsets : ∀ s' : Transcript, s'.context = s.context → {c | accept s' c = true}.ncard ≤ n)
    (hs : s.Valid) :
    chance (fq2Test accept attempts s) [] ≤ ((attempts * n : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
  induction attempts generalizing s with
  | zero =>
    rw [show fq2Test accept 0 s = .pure false from rfl, chance_pure]
    simp
  | succ attempts ih =>
    have hsum : ∑ block : Block, uniform Block block = 1 :=
      (tsum_fintype fun block : Block => uniform Block block).symm.trans (PMF.tsum_coe _)
    have hfresh : ∀ block : Block,
        chance (fq2Test accept attempts (afterSample s block))
            [⟨⟨.transcript, s.sampleQuery 16⟩, block⟩]
          = chance (fq2Test accept attempts (afterSample s block)) [] := by
      intro block
      refine chance_of_untouched _ [] _ fun e he hreach => ?_
      rw [List.mem_singleton.mp he] at hreach
      obtain ⟨outputs, len, hshort, hlen, hx⟩ := samplesAfter_of_reaches_fq2Test hreach
      have hstate := (Transcript.sampleQuery_inj hs
        (valid_samples (valid_afterSample hs block) hshort) (by norm_num) hlen
        (eq_of_heq (Sigma.mk.inj hx).2)).1
      have hlength := congrArg (fun u : Transcript => u.history.length) hstate
      simp [afterSample] at hlength
    calc chance (fq2Test accept (attempts + 1) s) []
        = ∑ block, uniform Block block
            * chance (match fq2OfBlock? block with
              | some c => .pure (accept s c)
              | none => fq2Test accept attempts (afterSample s block))
              [⟨⟨.transcript, s.sampleQuery 16⟩, block⟩] :=
          chance_query (spec := blake3) .transcript (s.sampleQuery 16) _ []
      _ ≤ ∑ block,
            ({b : Block | ∃ c ∈ {c | accept s c = true}, fq2OfBlock? b = some c}.indicator
                (uniform Block) block
              + uniform Block block * (((attempts * n : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ))) := by
          refine Finset.sum_le_sum fun block _ => ?_
          cases hc : fq2OfBlock? block with
          | some c =>
            simp only [chance_pure]
            by_cases hacc : accept s c = true
            · rw [Set.indicator_of_mem (show block ∈ {b : Block |
                ∃ c ∈ {c | accept s c = true}, fq2OfBlock? b = some c} from ⟨c, hacc, hc⟩)]
              simp only [hacc, ↓reduceIte, mul_one]
              exact le_self_add
            · simp only [hacc, Bool.false_eq_true, ↓reduceIte, mul_zero]
              exact zero_le
          | none =>
            simp only
            rw [hfresh]
            exact (mul_le_mul_right (ih (s := afterSample s block) (fun s' hs' => hsets s' hs')
              (valid_afterSample hs block)) _).trans le_add_self
      _ = (uniform Block).toOuterMeasure
              {b | ∃ c ∈ {c | accept s c = true}, fq2OfBlock? b = some c}
            + ((attempts * n : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
            PMF.toOuterMeasure_apply_fintype]
      _ ≤ (n : ℝ≥0∞) / (2 ^ 128 : ℕ) + ((attempts * n : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) :=
          add_le_add_left (uniform_fq2OfBlock_le (hsets s rfl)) _
      _ = (((attempts + 1) * n : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
          have hcount : (n : ℝ≥0∞) + ((attempts * n : ℕ) : ℝ≥0∞)
              = (((attempts + 1) * n : ℕ) : ℝ≥0∞) := by
            rw [← Nat.cast_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [← ENNReal.add_div, hcount]

/-! ## The class of the formula -/

open Classical in
/-- **The class of the challenges of the extension of the fp64 field behind a proof of work of
the circuit transcript**, whose sets, which `sets` gives for the log before the test was touched
and the state that the challenge is sampled from, have at most `n` elements. The challenge is
the first of at most `attempts` samples that is an element. The log has no two answers that
agree in their first 32 bytes. Its term has the 10 bits of the work. -/
def Way.ofCircuitWorkFq2 (sets : blake3.Log → Transcript → Set Fq2)
    (attempts n : ℕ) : Way :=
  ⟨fun log =>
    CircuitWorkHit (fun before => fq2Test (fun s c => decide (c ∈ sets before s)) attempts) log
      ∧ ¬log.HasProjCollision .transcript Transcript.half,
    Term.bytes16 (attempts * n) 10⟩

/-- **A class of challenges of the extension behind a proof of work of the circuit transcript
charges the queries of the circuit proof.** With sets of at most `n` elements, which are empty
unless the state is in the context of the circuit proof, the class charges a query of that
stage its term, `attempts * n / (2 ^ 128 * 2 ^ 10)`, and any other query nothing. -/
theorem Way.ofCircuitWorkFq2_stage {sets : blake3.Log → Transcript → Set Fq2}
    {attempts n : ℕ} (hsets : ∀ log s, (sets log s).ncard ≤ n)
    (hstage : ∀ log s c, c ∈ sets log s → s.context = .circuitProof) :
    (Way.ofCircuitWorkFq2 sets attempts n).OfStage .circuitProof := by
  classical
  refine circuitWorkHit_charged (fun _ _ _ h => samplesAfter_of_reaches_fq2Test h)
    fun before t nonce x ht hcontext htouch _ => ?_
  by_cases hk : t.context = .circuitProof
  · refine ⟨((attempts * n : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ), fun seed =>
      chance_fq2Test_le attempts (fun s' _ => ?_) (valid_afterCircuitWork ht seed nonce), ?_⟩
    · simpa using hsets before s'
    · have hwork : t.context ≠ .openingWork := by
        rw [hk]
        decide
      have hstageOf : stageOf before x = some .circuitProof := by
        rcases htouch with ⟨seed, outputs, len, -, -, rfl⟩ | ⟨answer, -, rfl⟩
        · exact (stageOf_sampleQuery
            (s := ⟨t.context, (afterCircuitWork t seed nonce).history ++ outputs.map .sampled⟩)
            hwork hcontext before len).trans (congrArg some hk)
        · exact stageOf_circuitWorkQuery before _ nonce
      rw [stageCharge_of_stageOf hstageOf]
      exact (bound_bytes16_error (attempts * n) 10).ge
  · refine ⟨0, fun seed => ?_, by simp⟩
    refine (chance_fq2Test_le (n := 0) attempts (fun s' hs' => ?_)
      (valid_afterCircuitWork ht seed nonce)).trans_eq (by simp)
    have hempty : {c | decide (c ∈ sets before s') = true} = (∅ : Set Fq2) :=
      Set.eq_empty_of_forall_notMem fun c hc =>
        hk (hs'.symm.trans (hstage before s' c (of_decide_eq_true hc)))
    rw [hempty, Set.ncard_empty]

/-- **From a challenge behind a proof of work of the circuit transcript to a bad log.** Suppose
that a run against the functions `O` asks the sample of the seed from the valid transcript `t`,
the work for the seed and a nonce, which passes, and the samples of a challenge from the state
after the nonce, which give the element `c` from the state `s`; and that `c` is in the set of
`s` for the log before any entry that touches the test. Then the log of the run is bad in the
class, *or* a work in it was asked before its seed came out, *or* two of its answers agree in
their first 32 bytes. -/
theorem Way.ofCircuitWorkFq2_bad {α : Type} (A : Blake3Comp α) (O : blake3.Tables)
    {sets : blake3.Log → Transcript → Set Fq2} {attempts n : ℕ} {t : Transcript}
    {nonce : UInt64} (ht : t.Valid) (hcontext : t.context ≠ .circuitWork)
    (hseed : (⟨.transcript, t.sampleQuery 32⟩ : blake3.Query) ∈ A.queries O)
    (hwork : (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O t) nonce⟩ :
      blake3.Query) ∈ A.queries O)
    (hpass : 10 ≤ Transcript.leadingZeros 4
      (O .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce)))
    {s : Transcript} {c : Fq2}
    (hrun : ∀ accept : Transcript → Fq2 → Bool,
      (fq2Test accept attempts (afterCircuitWork t (circuitSeed O t) nonce)).runTables O
        = accept s c)
    (hqueries : ∀ accept : Transcript → Fq2 → Bool,
      ∀ x ∈ (fq2Test accept attempts (afterCircuitWork t (circuitSeed O t) nonce)).queries O,
        x ∈ A.queries O)
    (hmem : ∀ after e before, A.logFrom O [] = after ++ e :: before →
      TouchesCircuitWork before t nonce e.1 → c ∈ sets before s) :
    (Way.ofCircuitWorkFq2 sets attempts n).Bad (A.logFrom O [])
      ∨ WorkGuess (A.logFrom O [])
      ∨ (A.logFrom O []).HasProjCollision .transcript Transcript.half := by
  classical
  by_cases hcollision : (A.logFrom O []).HasProjCollision .transcript Transcript.half
  · exact Or.inr (Or.inr hcollision)
  rcases circuitWorkHit_logFrom
      (C := fun before => fq2Test (fun s c => decide (c ∈ sets before s)) attempts) A O ht
      hcontext hseed hwork hpass (fun before => hqueries _)
      (fun after e before hlog htouch => by
        rw [hrun]
        exact decide_eq_true (hmem after e before hlog htouch)) with hhit | hguess
  · exact Or.inl ⟨hhit, hcollision⟩
  · exact Or.inr (Or.inl hguess)

end PQZcash.Hinoki.Composition

module

public import PQZcash.Hinoki.Soundness.Composition.CircuitWork
public import PQZcash.Hinoki.Soundness.Composition.Find.Work

@[expose] public section

/-!
# The finder of a test behind a proof of work of the circuit transcript

`CircuitWorkHit C log` says that there are a transcript, a nonce, functions that give the
answers of the log, and a first entry of the log that touched the test behind the work, such
that the work passes and the test passes from the state after the seed and the nonce. This
file makes it a search.

* Whether a query is a sample after the work (`samplesAfterWork_iff`), whether it touches the
  test (`TouchesCircuitWork`) and whether a log has touched it (`TouchedCircuitWork`) are
  decided.
* The transcript is one that the log samples from (`sampledStates`), the nonce one of a work
  that the log asks for (`circuitNonces`), and the functions are the answers of the log.
* `circuitWorkFinder C` is the finder of `CircuitWorkHit C`, and `Finder.ofCircuitWorkFq2`
  that of the class `Way.ofCircuitWorkFq2`, from a test of its sets. The test has to decide
  the set of a state only if the state is valid.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-! ## Whether a query touches the test -/

/-- Whether a step is a sample. -/
def isSampleStep : Transcript.Entry → Bool
  | .sampled _ => true
  | .absorbed _ => false

/-- Whether steps are those of a state after a proof of work of the circuit transcript with the
nonce: a seed of 32 bytes that was sampled, the nonce that was absorbed, and then samples
only. -/
def circuitSteps (nonce : UInt64) : List Transcript.Entry → Bool
  | .sampled seed :: .absorbed message :: rest =>
    decide (seed.length = 32) && decide (message = encodeU64 nonce.toNat)
      && rest.all isSampleStep
  | _ => false

/-- **A query is a sample after a proof of work of the circuit transcript exactly when it is
read as one**: the steps of its state after the transcript are a seed, the nonce and
samples. -/
theorem samplesAfterWork_iff {t : Transcript} {nonce : UInt64} {x : blake3.Query} :
    (∃ seed, SamplesAfter (afterCircuitWork t seed nonce) x)
      ↔ ∃ p, stepsOf? t x = some p ∧ circuitSteps nonce p.fst = true := by
  constructor
  · rintro ⟨seed, outputs, len, hshort, hlen, rfl⟩
    refine ⟨(.sampled seed.toList :: .absorbed (encodeU64 nonce.toNat)
      :: outputs.map Transcript.Entry.sampled, len), ?_, ?_⟩
    · refine stepsOf?_eq_some_iff.mpr ⟨?_, hlen, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · change seed.toList.length < 2 ^ 64
          rw [Vector.length_toList]
          norm_num
        · rcases List.mem_cons.mp he with rfl | he
          · change (encodeU64 nonce.toNat).length < 2 ^ 64
            rw [length_encodeU64]
            norm_num
          · obtain ⟨output, hout, rfl⟩ := List.mem_map.mp he
            exact hshort output hout
      · change (⟨.transcript, (⟨t.context, (t.history ++ [.sampled seed.toList,
          .absorbed (encodeU64 nonce.toNat)]) ++ outputs.map Transcript.Entry.sampled⟩ :
          Transcript).sampleQuery len⟩ : blake3.Query) = _
        rw [List.append_assoc]
        rfl
    · have hall : (outputs.map Transcript.Entry.sampled).all isSampleStep = true := by
        rw [List.all_eq_true]
        intro e he
        obtain ⟨output, -, rfl⟩ := List.mem_map.mp he
        rfl
      change (decide (seed.toList.length = 32)
        && decide (encodeU64 nonce.toNat = encodeU64 nonce.toNat)
        && (outputs.map Transcript.Entry.sampled).all isSampleStep) = true
      rw [hall, Vector.length_toList]
      simp
  · rintro ⟨⟨more, len⟩, hsome, hsteps⟩
    obtain ⟨hvalid, hlen, hx⟩ := stepsOf?_eq_some_iff.mp hsome
    cases more with
    | nil => exact absurd hsteps (by simp [circuitSteps])
    | cons first rest1 =>
      cases first with
      | absorbed message => exact absurd hsteps (by simp [circuitSteps])
      | sampled seed =>
        cases rest1 with
        | nil => exact absurd hsteps (by simp [circuitSteps])
        | cons second rest =>
          cases second with
          | sampled output => exact absurd hsteps (by simp [circuitSteps])
          | absorbed message =>
            simp only [circuitSteps, Bool.and_eq_true, decide_eq_true_eq] at hsteps
            obtain ⟨⟨hseed, rfl⟩, hall⟩ := hsteps
            have hmap : (rest.map fun e => e.payload).map Transcript.Entry.sampled = rest := by
              rw [List.map_map]
              conv_rhs => rw [← List.map_id rest]
              refine List.map_congr_left fun e he => ?_
              have hstep := List.all_eq_true.mp hall e he
              cases e with
              | absorbed message => exact absurd hstep (by simp [isSampleStep])
              | sampled output => rfl
            obtain ⟨vector, hvector⟩ : ∃ v : Vector UInt8 32, v.toList = seed :=
              ⟨Vector.ofFn fun i : Fin 32 => seed.getD i.val 0, by
                rw [Transcript.toList_ofFn_getD (by omega)]
                exact List.take_of_length_le (by omega)⟩
            subst hvector
            refine ⟨vector, rest.map fun e => e.payload, len, ?_, hlen, ?_⟩
            · intro output hout
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hout
              exact hvalid e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
            · rw [hmap, hx]
              change _ = (⟨.transcript, (⟨t.context, (t.history ++ [.sampled vector.toList,
                .absorbed (encodeU64 nonce.toNat)]) ++ rest⟩ : Transcript).sampleQuery len⟩ :
                blake3.Query)
              rw [List.append_assoc]
              rfl

/-- A query touches the test behind a proof of work of the circuit transcript exactly when it
is a sample after the work, or the work for one of the answers that the log before has to the
sample of the seed. -/
theorem touchesCircuitWork_iff {before : blake3.Log} {t : Transcript} {nonce : UInt64}
    {x : blake3.Query} :
    TouchesCircuitWork before t nonce x
      ↔ (∃ p, stepsOf? t x = some p ∧ circuitSteps nonce p.fst = true)
        ∨ ∃ answer ∈ transcriptAnswers before (t.sampleQuery 32),
          x = ⟨.transcript, Transcript.circuitWorkQuery (Transcript.half answer) nonce⟩ :=
  or_congr samplesAfterWork_iff
    ⟨fun ⟨answer, hmem, hx⟩ => ⟨answer, mem_transcriptAnswers.mpr hmem, hx⟩,
      fun ⟨answer, hmem, hx⟩ => ⟨answer, mem_transcriptAnswers.mp hmem, hx⟩⟩

/-- Whether a query touches the test behind a proof of work of the circuit transcript is
decided. -/
instance TouchesCircuitWork.decidable (before : blake3.Log) (t : Transcript) (nonce : UInt64)
    (x : blake3.Query) : Decidable (TouchesCircuitWork before t nonce x) :=
  decidable_of_iff _ touchesCircuitWork_iff.symm

/-- Whether a log has touched the test behind a proof of work of the circuit transcript is
decided entry by entry. -/
instance TouchedCircuitWork.decidable (log : blake3.Log) (t : Transcript) (nonce : UInt64) :
    Decidable (TouchedCircuitWork log t nonce) :=
  decidable_of_iff (∃ s ∈ splitsOf log, TouchesCircuitWork s.before t nonce s.entry.fst)
    (exists_split_iff_mem (P := fun s => TouchesCircuitWork s.before t nonce s.entry.fst)).symm

/-! ## The finder -/

/-- The condition of `CircuitWorkHit` on a transcript with a nonce, functions and an entry of
the log: what the definition says after the entry and the functions are named. -/
def CircuitWorkHitAt (C : blake3.Log → Transcript → Blake3Comp Bool) (log : blake3.Log)
    (p : Transcript × UInt64) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) : Prop :=
  p.fst.Valid ∧ p.fst.context ≠ .circuitWork
    ∧ TouchesCircuitWork split.before p.fst p.snd split.entry.fst
    ∧ ¬TouchedCircuitWork split.before p.fst p.snd
    ∧ (⟨.transcript, p.fst.sampleQuery 32⟩ : blake3.Query) ∈ log.keys
    ∧ (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O p.fst) p.snd⟩ :
      blake3.Query) ∈ log.keys
    ∧ (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed O p.fst) p.snd⟩ :
      blake3.Query) ∉ split.before.keys
    ∧ (∀ x ∈ (C split.before (afterCircuitWork p.fst (circuitSeed O p.fst) p.snd)).queries O,
      x ∈ log.keys)
    ∧ 10 ≤ Transcript.leadingZeros 4
      (O .transcript (Transcript.circuitWorkQuery (circuitSeed O p.fst) p.snd))
    ∧ (C split.before (afterCircuitWork p.fst (circuitSeed O p.fst) p.snd)).runTables O = true

/-- The condition of `CircuitWorkHit` is decided, part by part. -/
instance CircuitWorkHitAt.decidable (C : blake3.Log → Transcript → Blake3Comp Bool)
    (log : blake3.Log) (p : Transcript × UInt64) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (CircuitWorkHitAt C log p O split) := by
  unfold CircuitWorkHitAt
  exact inferInstance

/-- **The finder of a test behind a proof of work of the circuit transcript**: the search of
`CircuitWorkHit C` through the states that the log samples from, the nonces of the works that
it asks for, and its entries, with the answers of the log as the functions. The witness names
the transcript, the nonce and the entry. -/
def circuitWorkFinder (C : blake3.Log → Transcript → Blake3Comp Bool) :
    Finder (CircuitWorkHit C) :=
  Finder.ofSplits (CircuitWorkHitAt C)
    (fun log => (sampledStates log).product (circuitNonces log))
    (fun log => by
      constructor
      · rintro ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hsample,
          hwork, hnew, hq, hpass, hrun⟩
        exact ⟨(t, nonce), O, after, e, before, hsplit, hO, ht, hcontext, htouch, hfirst, hsample,
          hwork, hnew, hq, hpass, hrun⟩
      · rintro ⟨⟨t, nonce⟩, O, after, e, before, hsplit, hO, ht, hcontext, htouch, hfirst,
          hsample, hwork, hnew, hq, hpass, hrun⟩
        exact ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hsample,
          hwork, hnew, hq, hpass, hrun⟩)
    (fun log p O split _ _ h => by
      obtain ⟨t, nonce⟩ := p
      obtain ⟨ht, -, -, -, hsample, hwork, -⟩ := h
      exact List.pair_mem_product.mpr
        ⟨mem_sampledStates ht (by norm_num) hsample, mem_circuitNonces hwork⟩)
    (fun log p O split _ hO h => by
      obtain ⟨t, nonce⟩ := p
      obtain ⟨ht, hcontext, htouch, hfirst, hsample, hwork, hnew, hq, hpass, hrun⟩ := h
      have hseed : circuitSeed (answersOf log) t = circuitSeed O t :=
        congrArg Transcript.half (answersOf_of_mem hO hsample)
      have hw : answersOf log .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce)
          = O .transcript (Transcript.circuitWorkQuery (circuitSeed O t) nonce) :=
        answersOf_of_mem hO hwork
      obtain ⟨hsameRun, hsame⟩ :=
        run_answersOf (C split.before (afterCircuitWork t (circuitSeed O t) nonce)) hO hq
      refine ⟨ht, hcontext, htouch, hfirst, hsample, ?_, ?_, ?_, ?_, ?_⟩
      · change (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed (answersOf log) t)
          nonce⟩ : blake3.Query) ∈ log.keys
        rw [hseed]
        exact hwork
      · change (⟨.transcript, Transcript.circuitWorkQuery (circuitSeed (answersOf log) t)
          nonce⟩ : blake3.Query) ∉ split.before.keys
        rw [hseed]
        exact hnew
      · change ∀ x ∈ (C split.before
          (afterCircuitWork t (circuitSeed (answersOf log) t) nonce)).queries (answersOf log),
          x ∈ log.keys
        rw [hseed, hsame]
        exact hq
      · change 10 ≤ Transcript.leadingZeros 4 (answersOf log .transcript
          (Transcript.circuitWorkQuery (circuitSeed (answersOf log) t) nonce))
        rw [hseed, hw]
        exact hpass
      · change (C split.before
          (afterCircuitWork t (circuitSeed (answersOf log) t) nonce)).runTables (answersOf log)
          = true
        rw [hseed, hsameRun]
        exact hrun)

/-! ## The class of the challenges of the extension -/

/-- Tests that are the same from every valid state after a work have the same event: the state
after the seed and the nonce of a valid transcript is valid. -/
theorem circuitWorkHit_of_eq {C C' : blake3.Log → Transcript → Blake3Comp Bool}
    (h : ∀ before s, s.Valid → C before s = C' before s) {log : blake3.Log}
    (hit : CircuitWorkHit C log) : CircuitWorkHit C' log := by
  obtain ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hsample,
    hwork, hnew, hq, hpass, hrun⟩ := hit
  have heq := h before _ (valid_afterCircuitWork ht (circuitSeed O t) nonce)
  exact ⟨t, nonce, O, after, e, before, ht, hcontext, hsplit, htouch, hfirst, hO, hsample,
    hwork, hnew, by rw [← heq]; exact hq, hpass, by rw [← heq]; exact hrun⟩

/-- The tests of a challenge for two sets that are the same at every valid state are the same
from a valid state: the states of the attempts are valid. -/
theorem fq2Test_congr {accept accept' : Transcript → Fq2 → Bool}
    (h : ∀ s c, s.Valid → accept s c = accept' s c) (attempts : ℕ) :
    ∀ s : Transcript, s.Valid → fq2Test accept attempts s = fq2Test accept' attempts s := by
  induction attempts with
  | zero =>
    intro s _
    rfl
  | succ attempts ih =>
    intro s hs
    rw [fq2Test, fq2Test]
    refine congrArg
      (MultiOracleComp.query (spec := blake3) Blake3Oracle.transcript (s.sampleQuery 16))
      (funext fun block => ?_)
    generalize fq2OfBlock? block = o
    cases o with
    | some c => exact congrArg MultiOracleComp.pure (h s c hs)
    | none => exact ih _ (valid_afterSample hs block)

open Classical in
/-- The event of the class of the challenges of the extension is that of the test with a `Bool`
test of the sets, for a test that decides the set of every valid state. -/
theorem circuitWorkFq2_iff (sets : blake3.Log → Transcript → Set Fq2) (attempts : ℕ)
    (test : blake3.Log → Transcript → Fq2 → Bool)
    (htest : ∀ log s c, s.Valid → (test log s c = true ↔ c ∈ sets log s)) (log : blake3.Log) :
    CircuitWorkHit (fun before => fq2Test (fun s c => decide (c ∈ sets before s)) attempts) log
      ↔ CircuitWorkHit (fun before => fq2Test (fun s c => test before s c) attempts) log :=
  ⟨circuitWorkHit_of_eq fun before s hs => fq2Test_congr (fun s' c hs' =>
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (htest before s' c hs').symm))
      attempts s hs,
    circuitWorkHit_of_eq fun before s hs => fq2Test_congr (fun s' c hs' =>
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact htest before s' c hs'))
      attempts s hs⟩

/-- **The finder of a class of challenges of the extension behind a proof of work of the
circuit transcript**, from a test that decides the set of every valid state: the search for
the test of the challenge, in a log where no two answers agree in their first 32 bytes. -/
def Finder.ofCircuitWorkFq2 (sets : blake3.Log → Transcript → Set Fq2) (attempts n : ℕ)
    (test : blake3.Log → Transcript → Fq2 → Bool)
    (htest : ∀ log s c, s.Valid → (test log s c = true ↔ c ∈ sets log s)) :
    Finder (Way.ofCircuitWorkFq2 sets attempts n).Bad :=
  (circuitWorkFinder fun before =>
    fq2Test (fun s c => test before s c) attempts).withoutHalfCollision.ofIff fun log =>
      and_congr (circuitWorkFq2_iff sets attempts test htest log) Iff.rfl

end PQZcash.Hinoki.Composition

module

public import PQZcash.Hinoki.Soundness.Bridge.Primes
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Data
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Primes

@[expose] public section

/-!
# The tie of the three primes

The lemma of the BitZ bridge says that the hidden columns recompose the Pallas claim, or each
of the three primes is in the set of the residual (`Bitz.Bridge.primeSet`). This file ties
that second case to the log of a run: the log is bad in the class of the primes.

* `prime_test` and `primes_test`: a run of the verifier's `Bitz.primes` is a run of
  `primesTest`. The test asks only queries of the run, and it passes if every prime is
  accepted.
* `primes_bad`: for a run of `Bitz.primes` in a computation `G`, from a valid state that the
  primes can start from, if every prime is accepted for the log before the first query after
  that state, then the log of `G` has the three primes in their set (`PrimesHit`).
* `primeAccept layout reading` is the set of the class: the primes of the residual of the
  bridge, for the reading of the log and the quotient of the bridge that the state holds, if
  at most four integers of 64 bits are among them, and none for a state outside the context
  of the fp64 reduction. `ncard_primeAccept_le`: at most four are accepted. `primesClass layout
  reading` is the class, and `primesClass_stage` says that it charges only the queries of the
  fifth stage (`Way.OfStage`).
* `primes_of_exchange`: an accepted exchange ran `Bitz.primes` from a valid state that ends
  with the quotient of the bridge.

Proved: the statements above. Not proved here: that a reading gives the committed message.
`bitzReads` proves it for the reading `bitzReading`, or an event of two queries happened
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Reads.lean`).
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {O : blake3.Tables} {Q : List blake3.Query}

/-! ## The verifier's primes are a run of the test -/

/-- What a sample of 8 bytes gives and leaves, for the answer to its query. -/
theorem runTables_sample8 (O : blake3.Tables) (t : Transcript) :
    (t.sample 8).runTables O
      = (firstBytes 8 (by decide) (O .transcript (t.sampleQuery 8)),
        afterCandidate t (O .transcript (t.sampleQuery 8))) := rfl

/-- **A prime of the verifier is a run of the test of one prime.** If `Bitz.prime` runs, the
test from the same transcript goes on with `next`, for the prime that was found and the
transcript that the verifier is left with, and before that it asks only queries of the run. -/
theorem prime_test {earlier : List ℕ} (next : ℕ → Transcript → Blake3Comp Bool) :
    ∀ {attempts : ℕ} {e last : Bitz.Exchange} {p : ℕ},
      Runs (Bitz.prime earlier attempts) O Q e p last →
      (primeTest earlier next attempts e.transcript).runTables O
          = (next p last.transcript).runTables O
        ∧ ∀ x ∈ (primeTest earlier next attempts e.transcript).queries O,
          x ∈ Q ∨ x ∈ (next p last.transcript).queries O
  | 0, e, last, p, h => by
    rw [Bitz.prime] at h
    exact absurd h Runs.not_refuse
  | attempts + 1, e, last, p, h => by
    rw [Bitz.prime] at h
    obtain ⟨current, state, hget, h⟩ := h.of_bind
    obtain ⟨rfl, rfl⟩ := hget.of_get
    obtain ⟨⟨bytes, sampled⟩, state, hsample, h⟩ := h.of_bind
    have hsampled : (e.transcript.sample 8).runTables O = (bytes, sampled) ∧ e = state := by
      have h1 := hsample.1
      have h2 : Step.result ((e.transcript.sample 8 : Blake3Comp _) : Bitz.Step _) O e
          = .ok ((e.transcript.sample 8).runTables O, e) := rfl
      rw [h2, Except.ok.injEq, Prod.mk.injEq] at h1
      exact h1
    have hquery : (⟨.transcript, e.transcript.sampleQuery 8⟩ : blake3.Query) ∈ Q :=
      hsample.2 _ (List.mem_singleton.mpr rfl)
    obtain ⟨hpair, rfl⟩ := hsampled
    rw [runTables_sample8, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    dsimp only at h
    change Runs (if (!earlier.contains (candidateOfBlock
        (O .transcript (e.transcript.sampleQuery 8)))
        && Bitz.isPrime (candidateOfBlock (O .transcript (e.transcript.sampleQuery 8)))) = true
        then _ else _) O Q e p last at h
    have hrun : (primeTest earlier next (attempts + 1) e.transcript).runTables O
        = (if (!earlier.contains (candidateOfBlock (O .transcript (e.transcript.sampleQuery 8)))
            && Bitz.isPrime (candidateOfBlock (O .transcript (e.transcript.sampleQuery 8))))
            = true then
          next (candidateOfBlock (O .transcript (e.transcript.sampleQuery 8)))
            (afterPrime e.transcript (O .transcript (e.transcript.sampleQuery 8)))
          else primeTest earlier next attempts
            (afterCandidate e.transcript (O .transcript (e.transcript.sampleQuery 8)))).runTables
          O := rfl
    have hqueries : (primeTest earlier next (attempts + 1) e.transcript).queries O
        = ⟨.transcript, e.transcript.sampleQuery 8⟩
          :: (if (!earlier.contains (candidateOfBlock
              (O .transcript (e.transcript.sampleQuery 8)))
            && Bitz.isPrime (candidateOfBlock (O .transcript (e.transcript.sampleQuery 8))))
            = true then
          next (candidateOfBlock (O .transcript (e.transcript.sampleQuery 8)))
            (afterPrime e.transcript (O .transcript (e.transcript.sampleQuery 8)))
          else primeTest earlier next attempts
            (afterCandidate e.transcript (O .transcript (e.transcript.sampleQuery 8)))).queries
          O := rfl
    rw [hrun, hqueries]
    by_cases hc : (!earlier.contains (candidateOfBlock
        (O .transcript (e.transcript.sampleQuery 8)))
        && Bitz.isPrime (candidateOfBlock (O .transcript (e.transcript.sampleQuery 8)))) = true
    · rw [ite_eq_left hc] at h ⊢
      obtain ⟨u, s1, hset, h⟩ := h.of_bind
      obtain rfl := hset.of_set
      obtain ⟨rfl, rfl⟩ := h.of_pure
      refine ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hquery
      · exact Or.inr hx
    · rw [ite_eq_right hc] at h ⊢
      obtain ⟨u, s1, hset, h⟩ := h.of_bind
      obtain rfl := hset.of_set
      obtain ⟨hrest, hqrest⟩ := prime_test next h
      refine ⟨hrest, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hquery
      · exact hqrest x hx

/-- **The primes of the verifier are a run of the test of the primes.** If `Bitz.primes` runs,
and `accept` holds of every prime that it leaves, then the test from the same transcript
passes, and it asks only queries of the run. -/
theorem primes_test (accept : ℕ → Bool) {attempts : ℕ} :
    ∀ {count : ℕ} {found out : List ℕ} {e last : Bitz.Exchange},
      Runs (Bitz.primes attempts count found) O Q e out last →
      (∀ p ∈ out, accept p = true) →
      (primesTest accept attempts count found e.transcript).runTables O = true
        ∧ ∀ x ∈ (primesTest accept attempts count found e.transcript).queries O, x ∈ Q
  | 0, found, out, e, last, _, _ => ⟨rfl, fun x hx => by cases hx⟩
  | count + 1, found, out, e, last, h, hout => by
    rw [Bitz.primes] at h
    obtain ⟨next, s1, hnext, h⟩ := h.of_bind
    obtain ⟨new, hnew, -⟩ := Bitz.of_primes h.1
    have haccept : accept next = true := hout next (by rw [hnew]; simp)
    obtain ⟨hrun, hqueries⟩ := prime_test (fun p t' =>
      if accept p then primesTest accept attempts count (found ++ [p]) t' else .pure false) hnext
    rw [ite_eq_left haccept] at hrun hqueries
    obtain ⟨hrest, hqrest⟩ := primes_test accept h hout
    refine ⟨hrun.trans hrest, fun x hx => ?_⟩
    rcases hqueries x hx with hx | hx
    · exact hx
    · exact hqrest x hx

/-- The first sample of the verifier's primes is a query of the run. -/
theorem first_query_of_primes {attempts : ℕ} {e last : Bitz.Exchange} {primes : List ℕ}
    (hruns : Runs (Bitz.primes attempts 3 []) O Q e primes last) :
    (⟨.transcript, e.transcript.sampleQuery 8⟩ : blake3.Query) ∈ Q := by
  cases attempts with
  | zero =>
    rw [Bitz.primes] at hruns
    obtain ⟨next, s1, hnext, -⟩ := hruns.of_bind
    rw [Bitz.prime] at hnext
    exact absurd hnext Runs.not_refuse
  | succ attempts =>
    exact (primes_test (fun _ => true) hruns fun _ _ => rfl).2 _ List.mem_cons_self

/-- **Three primes of a run that are all accepted make the log bad.** Suppose that a run of
`G` ran the verifier's three primes from a valid state that the primes can start from, and that
`accept before` holds of each prime for the log `before` the first query after that state.
Then the log of the run has the three primes in their set. -/
theorem primes_bad {α : Type} (G : Blake3Comp α) (O : blake3.Tables)
    {accept : blake3.Log → Transcript → ℕ → Bool} {attempts : ℕ} {e last : Bitz.Exchange}
    {primes : List ℕ} (hvalid : e.transcript.Valid) (hstart : StartsPrimes e.transcript)
    (hruns : Runs (Bitz.primes attempts 3 []) O (G.queries O) e primes last)
    (hacc : ∀ later x before, G.logFrom O [] = later ++ x :: before →
      Later e.transcript x.1 → (∀ e' ∈ before, ¬Later e.transcript e'.1) →
      ∀ p ∈ primes, accept before e.transcript p = true) :
    PrimesHit accept attempts (G.logFrom O []) := by
  have hfirst := first_query_of_primes hruns
  have hspec := G.logFrom_spec O (log := []) fun _ he => by cases he
  obtain ⟨later, x, before, hlog, hx, hbefore⟩ := exists_split_last
    (P := fun e' : Σ x : blake3.Query, blake3.range x.1 => Later e.transcript e'.1)
    (G.logFrom O []) ⟨_, G.mem_logFrom O hfirst, ⟨[], by simp, by simp⟩⟩
  obtain ⟨hrun, hqueries⟩ := primes_test (accept before e.transcript) hruns
    (hacc later x before hlog hx hbefore)
  exact ⟨e.transcript, O, later, x, before, hvalid, hstart, hlog, hx, hbefore, hspec.2.2,
    fun y hy => List.mem_keys_of_mem (G.mem_logFrom O (hqueries y hy)), hrun⟩

/-! ## The class of the primes of the stage -/

/-- The quotient of the bridge that a state before the primes holds: its last message, as an
integer. -/
def bridgeQuotientOf (s : Transcript) : ℕ :=
  ofListLE ((s.history.getLast?.map (·.payload)).getD [])

/-- **The primes of the residual**, for the reading of the log and the state before the
primes, which holds the quotient of the bridge. -/
def primeTargets (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)
    (before : blake3.Log) (s : Transcript) : Set ℕ :=
  Bitz.Bridge.primeSet (Bitz.Bridge.residual (reading before s).bit
    (Bitz.pallasBridge layout (reading before s).inputs) layout.quotientStart
    (bridgeQuotientOf s))

open Classical in
/-- **The integers that the class of the primes accepts**, for the log before the primes are
touched and the state that they are sampled from: the primes of the residual, if at most four
integers of 64 bits are among them, and none for a state outside the context of the fp64
reduction, where no prime of the stage is sampled. For the residual of a run there are at most
four (`Bitz.Bridge.ncard_primeSet_residual_le`). -/
noncomputable def primeAccept (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) (before : blake3.Log) (s : Transcript)
    (p : ℕ) : Bool :=
  decide (s.context = .fp64Reduction ∧ p ∈ primeTargets layout reading before s
    ∧ {q : Fin (2 ^ 64) | q.val ∈ primeTargets layout reading before s}.ncard ≤ 4)

open Classical in
/-- A prime of the residual is accepted, if at most four integers of 64 bits are among the
primes of the residual, for a state in the context of the fp64 reduction. -/
theorem primeAccept_eq_true {layout : BitzLayout}
    {reading : blake3.Log → Transcript → Reading} {before : blake3.Log} {s : Transcript}
    {p : ℕ} (hs : s.context = .fp64Reduction)
    (hp : p ∈ primeTargets layout reading before s)
    (hsmall : {q : Fin (2 ^ 64) | q.val ∈ primeTargets layout reading before s}.ncard ≤ 4) :
    primeAccept layout reading before s p = true :=
  decide_eq_true ⟨hs, hp, hsmall⟩

open Classical in
/-- An integer is accepted only for a state in the context of the fp64 reduction. -/
theorem context_of_primeAccept {layout : BitzLayout}
    {reading : blake3.Log → Transcript → Reading} {before : blake3.Log} {s : Transcript}
    {p : ℕ} (h : primeAccept layout reading before s p = true) :
    s.context = .fp64Reduction :=
  (of_decide_eq_true h).1

open Classical in
/-- At most four integers of 64 bits are accepted. -/
theorem ncard_primeAccept_le (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) (before : blake3.Log) (s : Transcript) :
    {p : Fin (2 ^ 64) | primeAccept layout reading before s p.val = true}.ncard ≤ 4 := by
  by_cases hsmall : {q : Fin (2 ^ 64) | q.val ∈ primeTargets layout reading before s}.ncard ≤ 4
  · refine (Set.ncard_le_ncard fun p hp => ?_).trans hsmall
    exact (of_decide_eq_true hp).2.1
  · have hempty : {p : Fin (2 ^ 64) | primeAccept layout reading before s p.val = true} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hsmall (of_decide_eq_true hp).2.2
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 4

/-- **The class of the three primes of the stage**, with the term `Term.primes`. -/
noncomputable def primesClass (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) : Way :=
  primesWay (primeAccept layout reading)

/-- **The class of the three primes charges the queries of the fifth stage.** A query of the
stage is charged `Term.primes`, and any other query nothing: no prime of the class is sampled
outside the context of the fp64 reduction. -/
theorem primesClass_stage (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading) :
    (primesClass layout reading).OfStage .fp64Reduction :=
  primesWay_stage (ncard_primeAccept_le layout reading) (by decide) (by decide)
    fun _ _ _ h => context_of_primeAccept h

/-- The integers of 64 bits in a finite set are no more than the set has. -/
theorem ncard_fin_le {T : Set ℕ} (hT : T.Finite) :
    {q : Fin (2 ^ 64) | q.val ∈ T}.ncard ≤ T.ncard :=
  Set.ncard_le_ncard_of_injOn (fun q : Fin (2 ^ 64) => q.val) (fun _ hq => hq)
    (Fin.val_injective.injOn) hT

/-! ## The primes of an accepted exchange -/

/-- **An accepted exchange ran the three primes from a state that ends with the quotient of the
bridge.** That state is valid, it comes after the start of the exchange, the primes can start
from it, and the quotient that it holds is the one of the messages. -/
theorem primes_of_exchange {attempts : ℕ} {layout : BitzLayout} {fits : List ℕ → Bool}
    {e last : Bitz.Exchange} {m : Bitz.Messages} (hwidth : divCeil layout.foldBits 8 < 2 ^ 64)
    (hstart : e.transcript.Valid)
    (h : Runs (Bitz.exchange attempts layout fits) O Q e m last) :
    ∃ s2 s3 : Bitz.Exchange, Runs (Bitz.primes attempts 3 []) O Q s2 m.primes s3
      ∧ s2.transcript.Valid ∧ s2.transcript.context = e.transcript.context
      ∧ e.transcript.history <+: s2.transcript.history
      ∧ StartsPrimes s2.transcript ∧ bridgeQuotientOf s2.transcript = m.bridgeQuotient := by
  unfold Bitz.exchange at h
  obtain ⟨folds, s1, hfolds, h⟩ := h.of_bind
  obtain ⟨bridge, s2, hbridge, h⟩ := h.of_bind
  obtain ⟨primes, s3, hprimes, h⟩ := h.of_bind
  obtain ⟨quotients, s4, hquotients, h⟩ := h.of_bind
  by_cases hfits : (!fits folds) = true
  · rw [ite_eq_left hfits] at h
    exact absurd h Runs.not_refuse
  rw [ite_eq_right hfits] at h
  obtain ⟨point, s5, hpoint, h⟩ := h.of_bind
  obtain ⟨layers, s6, hlayers, h⟩ := h.of_bind
  obtain ⟨batch, s7, hbatch, h⟩ := h.of_bind
  obtain ⟨current, s8, hget, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := hget.of_get
  by_cases hempty : s7.bytes.isEmpty = true
  swap
  · rw [ite_eq_right hempty] at h
    exact absurd h Runs.not_refuse
  rw [ite_eq_left hempty] at h
  obtain ⟨rfl, rfl⟩ := h.of_pure
  obtain ⟨fb, hfb, rfl, g1⟩ := grew_integers hfolds
  obtain ⟨bb, hbb, rfl, g2⟩ := grew_integers hbridge
  have hbridgeLength : bb.length = 1 := by
    have := (Bitz.of_integers hbridge.1).1
    rwa [List.length_map] at this
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbridgeLength
  have htranscript := (g1.trans g2).transcript
  have hlast : s2.transcript.history.getLast? = some (.absorbed b) := by
    rw [htranscript]
    simp
  refine ⟨s2, s3, hprimes, ?_, by rw [htranscript], ?_, ?_, ?_⟩
  · intro entry hentry
    rw [htranscript] at hentry
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      at hentry
    rcases hentry with hentry | ⟨x, hx, rfl⟩ | ⟨x, rfl, rfl⟩
    · exact hstart entry hentry
    · exact (hfb x hx).trans_lt hwidth
    · rw [Transcript.Entry.payload, hbb x List.mem_cons_self]
      norm_num
  · rw [htranscript]
    exact List.prefix_append _ _
  · intro entry hentry
    rw [hlast, Option.some.injEq] at hentry
    rw [← hentry, Transcript.Entry.payload, hbb b List.mem_cons_self]
    norm_num
  · rw [bridgeQuotientOf, hlast]
    rfl

end PQZcash.Hinoki.Composition.BitzTie

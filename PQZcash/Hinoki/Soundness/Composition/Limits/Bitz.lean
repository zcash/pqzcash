module

public import PQZcash.Hinoki.Soundness.Composition.Limits.Agree
public import PQZcash.Hinoki.Soundness.Composition.Limits.Prime
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Run

@[expose] public section

/-!
# The BitZ reduction within more candidates for a prime

The fifth stage refuses a prime after `attempts` candidates in a row that are not prime, or
that are a prime it took before. This file compares the stage within `few` candidates with the
stage within `many`, against fixed oracles: the two leave the same, unless the queries of the
first have `few` candidates in a row, from a valid state that starts a run, of which none will
do (`UnusableAmong notNewPrime`).

* `prime_eq_or_test`: one prime. With more candidates it leaves the same, unless the test of
  `few` candidates passes from its state, among its queries. The primes before it are among
  the last two messages that the transcript absorbed, so a candidate that the verifier turns
  down will not do for the test.
* `starts_of_prime`, `starts_of_bridge`: the state that a prime is sampled from is valid and
  starts a run. Its last step is the quotient of the bridge, or the prime before.
* `exchange_agrees`, `bitzReductionUsing_agrees`: the exchange, and the stage for a key.

Nothing here is about a chance. `primeLimit_prob_le` bounds the chance of such candidates in
the log of a computation.
-/

namespace PQZcash.Hinoki.Composition.Limits

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked asked_bind)
open BitzTie (Runs grew_integers Grew)

/-! ## One candidate -/

/-- Reading the state asks nothing. -/
theorem asked_get_exchange (O : blake3.Tables) (e : Bitz.Exchange) :
    asked (get : Bitz.Step Bitz.Exchange) O e = [] := rfl

/-- A sample of 8 bytes as a step of the exchange: its bytes with the state that it leaves the
transcript in, and the exchange as it is. -/
theorem result_sample8 (O : blake3.Tables) (e : Bitz.Exchange) :
    Step.result ((e.transcript.sample 8 : Blake3Comp _) : Bitz.Step _) O e
      = .ok ((firstBytes 8 (by decide) (O .transcript (e.transcript.sampleQuery 8)),
          withSampled e.transcript (firstBytes 8 (by decide)
            (O .transcript (e.transcript.sampleQuery 8))).toList), e) := rfl

/-- A sample of 8 bytes as a step of the exchange asks its query. -/
theorem asked_sample8 (O : blake3.Tables) (e : Bitz.Exchange) :
    asked ((e.transcript.sample 8 : Blake3Comp _) : Bitz.Step _) O e
      = [⟨.transcript, e.transcript.sampleQuery 8⟩] := rfl

/-- Setting the state of the exchange leaves the state that is set. -/
theorem result_set_exchange (O : blake3.Tables) (x e : Bitz.Exchange) :
    (set x : Bitz.Step PUnit).result O e = .ok (⟨⟩, x) := rfl

/-- A candidate that is prime and new is the prime, and the transcript absorbs it after the
sample. -/
theorem result_prime_succ_of_new (O : blake3.Tables) (earlier : List ℕ) (attempts : ℕ)
    (e : Bitz.Exchange)
    (h : (!earlier.contains (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)
        && Bitz.isPrime (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)) = true) :
    (Bitz.prime earlier (attempts + 1)).result O e
      = .ok (Bitz.candidateOf (firstBytes 8 (by decide)
            (O .transcript (e.transcript.sampleQuery 8))).toList,
          { e with
            transcript := (withSampled e.transcript (firstBytes 8 (by decide)
                (O .transcript (e.transcript.sampleQuery 8))).toList).absorb
                  (encodeU64 (Bitz.candidateOf (firstBytes 8 (by decide)
                    (O .transcript (e.transcript.sampleQuery 8))).toList)) }) := by
  rw [Bitz.prime, Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, result_sample8]
  dsimp only
  rw [ite_eq_left h, Step.result_bind, result_set_exchange]
  rfl

/-- A candidate that will not do goes on to the next one, from the state with the sample. -/
theorem result_prime_succ_of_old (O : blake3.Tables) (earlier : List ℕ) (attempts : ℕ)
    (e : Bitz.Exchange)
    (h : ¬(!earlier.contains (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)
        && Bitz.isPrime (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)) = true) :
    (Bitz.prime earlier (attempts + 1)).result O e
      = (Bitz.prime earlier attempts).result O
          { e with transcript := withSampled e.transcript (firstBytes 8 (by decide)
            (O .transcript (e.transcript.sampleQuery 8))).toList } := by
  rw [Bitz.prime, Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, result_sample8]
  dsimp only
  rw [ite_eq_right h, Step.result_bind, result_set_exchange]

/-- A candidate that will not do asks its query, and then the next ones ask theirs. -/
theorem asked_prime_succ_of_old (O : blake3.Tables) (earlier : List ℕ) (attempts : ℕ)
    (e : Bitz.Exchange)
    (h : ¬(!earlier.contains (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)
        && Bitz.isPrime (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)) = true) :
    asked (Bitz.prime earlier (attempts + 1)) O e
      = ⟨.transcript, e.transcript.sampleQuery 8⟩
        :: asked (Bitz.prime earlier attempts) O
          { e with transcript := withSampled e.transcript (firstBytes 8 (by decide)
            (O .transcript (e.transcript.sampleQuery 8))).toList } := by
  rw [Bitz.prime, asked_bind, asked_get_exchange, Step.result_get, List.nil_append]
  dsimp only
  rw [asked_bind, asked_sample8, result_sample8]
  dsimp only
  rw [ite_eq_right h, asked_bind, result_set_exchange]
  rfl

/-- A candidate that is prime and new asks its query and nothing more. -/
theorem asked_prime_succ_of_new (O : blake3.Tables) (earlier : List ℕ) (attempts : ℕ)
    (e : Bitz.Exchange)
    (h : (!earlier.contains (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)
        && Bitz.isPrime (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)) = true) :
    asked (Bitz.prime earlier (attempts + 1)) O e
      = [(⟨.transcript, e.transcript.sampleQuery 8⟩ : blake3.Query)] := by
  rw [Bitz.prime, asked_bind, asked_get_exchange, Step.result_get, List.nil_append]
  dsimp only
  rw [asked_bind, asked_sample8, result_sample8]
  dsimp only
  rw [ite_eq_left h, asked_bind, result_set_exchange]
  rfl

/-! ## A prime -/

/-- **A prime within more candidates.** Against fixed oracles, and from a state whose last two
absorbed messages hold the primes before, the prime within `many` candidates leaves what the
one within `few` leaves, unless the test of `few` candidates passes from that state: none of
them will do, and the prime within `few` asks their queries. -/
theorem prime_eq_or_test (O : blake3.Tables) {earlier : List ℕ} {few many : ℕ} (h : few ≤ many)
    (e : Bitz.Exchange) (hearlier : ∀ c ∈ earlier, c ∈ lastAbsorbed e.transcript) :
    ((Bitz.prime earlier many).result O e = (Bitz.prime earlier few).result O e
        ∧ asked (Bitz.prime earlier many) O e = asked (Bitz.prime earlier few) O e)
      ∨ ((unusableTest notNewPrime 8 (by decide) few e.transcript).runTables O = true
        ∧ ∀ x ∈ (unusableTest notNewPrime 8 (by decide) few e.transcript).queries O,
          x ∈ asked (Bitz.prime earlier few) O e) := by
  induction few generalizing many e with
  | zero => exact .inr ⟨rfl, fun x hx => by cases hx⟩
  | succ few ih =>
    obtain ⟨many, rfl⟩ : ∃ k, many = k + 1 := ⟨many - 1, by omega⟩
    by_cases hnew : (!earlier.contains (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)
        && Bitz.isPrime (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)) = true
    · rw [result_prime_succ_of_new O earlier many e hnew,
        result_prime_succ_of_new O earlier few e hnew,
        asked_prime_succ_of_new O earlier many e hnew, asked_prime_succ_of_new O earlier few e hnew]
      exact .inl ⟨rfl, rfl⟩
    · have hbad : notNewPrime e.transcript (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList = true := by
        rw [notNewPrime, Bool.or_eq_true]
        rw [Bool.and_eq_true, not_and_or] at hnew
        rcases hnew with hold | hcomposite
        · exact .inl (List.contains_iff_mem.mpr (hearlier _ (by simpa using hold)))
        · exact .inr (by simpa using hcomposite)
      rw [result_prime_succ_of_old O earlier many e hnew,
        result_prime_succ_of_old O earlier few e hnew,
        asked_prime_succ_of_old O earlier many e hnew, asked_prime_succ_of_old O earlier few e hnew]
      rcases ih (by omega : few ≤ many)
          { e with transcript := withSampled e.transcript (firstBytes 8 (by decide)
            (O .transcript (e.transcript.sampleQuery 8))).toList }
          (fun c hc => by rw [lastAbsorbed_withSampled]; exact hearlier c hc)
        with ⟨heq, hq⟩ | ⟨hpass, hqueries⟩
      · exact .inl ⟨heq, by rw [hq]⟩
      · refine .inr ⟨?_, ?_⟩
        · rw [runTables_unusableTest_succ, hbad, sample_snd_eq_withSampled]
          exact (Bool.true_and _).trans hpass
        · rw [queries_unusableTest_succ, hbad, sample_snd_eq_withSampled]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hqueries x hx)

/-- **A prime leaves a state that starts a run**, and that is valid if the state before was:
its last step is the prime, which the transcript absorbed. The prime is then the last absorbed
message, and the one before it stays the second. -/
theorem starts_of_prime {O : blake3.Tables} {earlier : List ℕ} {attempts : ℕ}
    {e last : Bitz.Exchange} {p : ℕ} (he : e.transcript.Valid)
    (h : (Bitz.prime earlier attempts).result O e = .ok (p, last)) :
    last.transcript.Valid ∧ StartsRun notNewPrime 8 last.transcript
      ∧ lastAbsorbed last.transcript = p :: (lastAbsorbed e.transcript).take 1 := by
  induction attempts generalizing e with
  | zero =>
    rw [Bitz.prime, Step.result_refuse] at h
    exact absurd h (by simp)
  | succ attempts ih =>
    have hvalid : (withSampled e.transcript (firstBytes 8 (by decide)
        (O .transcript (e.transcript.sampleQuery 8))).toList).Valid :=
      valid_withSampled he (by rw [Vector.length_toList]; norm_num)
    by_cases hnew : (!earlier.contains (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)
        && Bitz.isPrime (Bitz.candidateOf (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList)) = true
    · rw [result_prime_succ_of_new O earlier attempts e hnew, Except.ok.injEq,
        Prod.mk.injEq] at h
      rw [← h.2, ← h.1]
      refine ⟨hvalid.absorb (by rw [length_encodeU64]; norm_num),
        startsRun_of_getLast? fun output hlast => ?_, ?_⟩
      · simp [Transcript.absorb] at hlast
      · change lastAbsorbed (Transcript.absorb _ _) = _
        have hlt : Bitz.candidateOf (firstBytes 8 (by decide)
            (O .transcript (e.transcript.sampleQuery 8))).toList < 2 ^ 64 :=
          BitzTie.candidateOfBlock_lt (O .transcript (e.transcript.sampleQuery 8))
        rw [lastAbsorbed_absorb, lastAbsorbed_withSampled, BitzTie.ofListLE_encodeU64 hlt]
    · rw [result_prime_succ_of_old O earlier attempts e hnew] at h
      obtain ⟨hlast, hstarts, habsorbed⟩ := ih (e := { e with
        transcript := withSampled e.transcript (firstBytes 8 (by decide)
          (O .transcript (e.transcript.sampleQuery 8))).toList }) hvalid h
      exact ⟨hlast, hstarts, by rw [habsorbed, lastAbsorbed_withSampled]⟩

/-- **A prime agrees with the prime within more candidates**, from a valid state that starts a
run and whose last two absorbed messages hold the primes before, unless its queries have `few`
candidates in a row of which none will do. -/
theorem prime_agrees (O : blake3.Tables) (earlier : List ℕ) {few many : ℕ} (hfew : 0 < few)
    (h : few ≤ many) :
    StepsAgree O (UnusableAmong notNewPrime 8 (by decide) few O)
      (fun e : Bitz.Exchange => (e.transcript.Valid ∧ StartsRun notNewPrime 8 e.transcript)
        ∧ ∀ c ∈ earlier, c ∈ lastAbsorbed e.transcript)
      (Bitz.prime earlier few) (Bitz.prime earlier many) := by
  intro e he
  rcases prime_eq_or_test O h e he.2 with heq | ⟨hpass, hqueries⟩
  · exact .inl heq
  · refine .inr ⟨e.transcript, he.1, ?_, hqueries, hpass⟩
    obtain ⟨few, rfl⟩ : ∃ k, few = k + 1 := ⟨few - 1, by omega⟩
    rw [queries_unusableTest_succ]
    exact List.cons_ne_nil _ _

/-- More queries keep a run of candidates that will not do. -/
theorem keptByMore_primes (n : ℕ) (O : blake3.Tables) :
    KeptByMore (UnusableAmong notNewPrime 8 (by decide) n O) :=
  fun _ _ h hsub => PassedAmong.mono h hsub

/-- **The primes agree with the primes within more candidates**, for three primes at most with
those that were found: from a valid state that starts a run, where the last two absorbed
messages start with the last two primes that were found. -/
theorem primes_agrees (O : blake3.Tables) {few many : ℕ} (hfew : 0 < few) (h : few ≤ many)
    (count : ℕ) (found : List ℕ) (hcount : found.length + count ≤ 3) :
    StepsAgree O (UnusableAmong notNewPrime 8 (by decide) few O)
      (fun e : Bitz.Exchange => (e.transcript.Valid ∧ StartsRun notNewPrime 8 e.transcript)
        ∧ found.reverse.take 2 <+: lastAbsorbed e.transcript)
      (Bitz.primes few count found) (Bitz.primes many count found) := by
  induction count generalizing found with
  | zero => exact StepsAgree.refl _ _ _ _
  | succ count ih =>
    rw [Bitz.primes, Bitz.primes]
    have hshort : found.reverse.take 2 = found.reverse :=
      List.take_of_length_le (by rw [List.length_reverse]; omega)
    refine StepsAgree.bind (keptByMore_primes _ O)
      ((prime_agrees O found hfew h).of_imp fun e he => ⟨he.1, fun c hc => ?_⟩)
      (Q := fun next (e : Bitz.Exchange) =>
        (e.transcript.Valid ∧ StartsRun notNewPrime 8 e.transcript)
          ∧ (found ++ [next]).reverse.take 2 <+: lastAbsorbed e.transcript)
      (fun e p last he hp => ?_) fun next => ih (found ++ [next])
        (by rw [List.length_append, List.length_singleton]; omega)
    · have hprefix := he.2
      rw [hshort] at hprefix
      exact hprefix.subset (List.mem_reverse.mpr hc)
    · obtain ⟨hvalid, hstarts, habsorbed⟩ := starts_of_prime he.1.1 hp
      refine ⟨⟨hvalid, hstarts⟩, ?_⟩
      rw [habsorbed, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.take_succ_cons, List.prefix_cons_inj]
      have hprefix := he.2.take 1
      rwa [List.take_take] at hprefix

/-! ## The exchange -/

/-- **Integers that are read keep the transcript valid**, if their width is below `2 ^ 64`. -/
theorem valid_of_integers {O : blake3.Tables} {width bound count : ℕ} (hwidth : width < 2 ^ 64)
    {e last : Bitz.Exchange} {found : List ℕ} (he : e.transcript.Valid)
    (h : (Bitz.integers width bound count).result O e = .ok (found, last)) :
    last.transcript.Valid := by
  obtain ⟨bytes, hbytes, -, hgrew⟩ := grew_integers (Q := Hinoki.Step.asked _ O e)
    ⟨h, fun x hx => hx⟩
  rw [hgrew.transcript]
  intro entry hentry
  rcases List.mem_append.mp hentry with hentry | hentry
  · exact he entry hentry
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hentry
    exact (hbytes b hb).trans_lt hwidth

/-- **The quotient of the bridge leaves a state that starts a run**, and that is valid if the
state before was: its last step is the quotient, an absorbed message. -/
theorem starts_of_bridge {O : blake3.Tables} {bound : ℕ} {e last : Bitz.Exchange}
    {found : List ℕ} (he : e.transcript.Valid)
    (h : (Bitz.integers 3 bound 1).result O e = .ok (found, last)) :
    last.transcript.Valid ∧ StartsRun notNewPrime 8 last.transcript := by
  refine ⟨valid_of_integers (by norm_num) he h, startsRun_of_getLast? fun output hlast => ?_⟩
  obtain ⟨bytes, -, hfound, hgrew⟩ := grew_integers (Q := Hinoki.Step.asked _ O e)
    ⟨h, fun x hx => hx⟩
  have hlength : bytes.length = 1 := by
    have := (Bitz.of_integers h).1
    rwa [hfound, List.length_map] at this
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlength
  rw [hgrew.transcript] at hlast
  simp at hlast

/-- **The exchange agrees with the exchange within more candidates**, from a valid state and
for folds of fewer than `2 ^ 64` bytes, unless its queries have `few` candidates in a row of
which none will do. -/
theorem bitzExchange_agrees (O : blake3.Tables) {few many : ℕ} (hfew : 0 < few)
    (h : few ≤ many) (layout : BitzLayout) (hwidth : divCeil layout.foldBits 8 < 2 ^ 64)
    (fits : List ℕ → Bool) :
    StepsAgree O (UnusableAmong notNewPrime 8 (by decide) few O)
      (fun e : Bitz.Exchange => e.transcript.Valid) (Bitz.exchange few layout fits)
      (Bitz.exchange many layout fits) := by
  unfold Bitz.exchange
  refine StepsAgree.bind (keptByMore_primes _ O) (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Bitz.Exchange) => e.transcript.Valid)
    (fun e folds last he hfolds => valid_of_integers hwidth he hfolds) fun folds => ?_
  refine StepsAgree.bind (keptByMore_primes _ O) (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Bitz.Exchange) =>
      (e.transcript.Valid ∧ StartsRun notNewPrime 8 e.transcript)
        ∧ ([] : List ℕ).reverse.take 2 <+: lastAbsorbed e.transcript)
    (fun e bridge last he hbridge => ⟨starts_of_bridge he hbridge, List.nil_prefix⟩)
    fun bridge => ?_
  exact StepsAgree.bind (keptByMore_primes _ O) (primes_agrees O hfew h 3 [] (by simp))
    (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial) fun primes => StepsAgree.refl _ _ _ _

/-- **The fifth stage agrees with the stage within more candidates of a prime**: against fixed
oracles the two leave the same, unless the queries of the first have `few` candidates in a
row, from a valid state that starts a run, of which none will do. -/
theorem bitzReductionUsing_agrees (O : blake3.Tables) (key : Key)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim) {few many : ℕ}
    (hfew : 0 < few) (h : few ≤ many) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal)
    (proof : Proof) (circuit : Transcript) :
    AgreeUnless O (UnusableAmong notNewPrime 8 (by decide) few O)
      (key.bitzReductionUsing claimOf few pallas terminal proof circuit)
      (key.bitzReductionUsing claimOf many pallas terminal proof circuit) := by
  unfold Key.bitzReductionUsing
  cases hlayout : key.bitz? with
  | none => exact AgreeUnless.refl _ _ _
  | some layout =>
    have hrows : layout.grid.logRows ≤ 25 := by
      have hvalid := (Bitz.Bridge.keyLayout_of_bitz? hlayout).valid
      unfold Grid.valid at hvalid
      rw [Bool.and_eq_true] at hvalid
      have h2 : layout.grid.logRows + layout.grid.logColumns ≤ 25 := of_decide_eq_true hvalid.2
      omega
    have hwidth : divCeil layout.foldBits 8 < 2 ^ 64 := by
      unfold divCeil BitzLayout.foldBits
      omega
    dsimp only
    refine AgreeUnless.bind (keptByMore_primes _ O) ?_ (AgreeUnless.refl _ _ _)
    unfold Bitz.runExchange
    refine AgreeUnless.bind (keptByMore_primes _ O) (AgreeUnless.refl _ _ _) ?_
    dsimp only
    refine AgreeUnless.bind (keptByMore_primes _ O)
      ((bitzExchange_agrees O hfew h layout hwidth _).run ?_) (AgreeUnless.refl _ _ _)
    exact BitzTie.valid_startOf key layout proof _

end PQZcash.Hinoki.Composition.Limits

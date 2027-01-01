module

public import PQZcash.Hinoki.Soundness.Composition.Limits.Agree
public import PQZcash.Hinoki.Soundness.Composition.Limits.Challenge
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitStates

@[expose] public section

/-!
# The bit sumcheck within more samples for a challenge

The fourth stage refuses a challenge after `attempts` samples in a row that are no element.
This file compares the stage within `few` samples with the stage within `many`, against fixed
oracles and from a valid transcript: the two leave the same, unless the queries of the first
have `few` samples in a row, from a valid state that starts a run, of which none is an element
(`UnusableAmong notElement`).

* `challenge_eq_or_test`: one challenge. With more samples it leaves the same, unless the test
  of `few` samples passes from its state, among its queries.
* `starts_of_challenge`, `starts_of_checkWork`, `starts_of_absorbAll`: the state that a
  challenge is sampled from is valid and starts a run. It follows an absorbed message, or a
  sample that was an element.
* `exchange_agrees`, `bitSumcheckWithin_agrees`: the exchange, and the stage for a key.

Nothing here is about a chance. `challengeLimit_prob_le` bounds the chance of such samples in
the log of a computation.
-/

namespace PQZcash.Hinoki.Composition.Limits

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked asked_bind)
open BitSumcheck (sampleOr challenge challenges absorbAll checkWork rounds exchange)

/-! ## One sample -/

/-- Setting the state leaves the state that is set. -/
theorem result_set_transcript (O : blake3.Tables) (x s : Transcript) :
    (set x : BitSumcheck.Step PUnit).result O s = .ok (⟨⟩, x) := rfl

/-- A sample that is no element goes on to what follows, from the state with the sample. -/
theorem result_sampleOr_of_none (O : blake3.Tables) (otherwise : BitSumcheck.Step Fq2)
    (t : Transcript)
    (h : (decode? (firstBytes 16 (by decide) (O .transcript (t.sampleQuery 16))).toList :
      Option (Fq2 × List UInt8)) = none) :
    (sampleOr otherwise).result O t
      = otherwise.result O (withSampled t (firstBytes 16 (by decide)
          (O .transcript (t.sampleQuery 16))).toList) := by
  unfold sampleOr
  rw [Step.result_bind, result_sample, sample_eq_withSampled]
  dsimp only
  rw [Step.result_bind, result_set_transcript]
  dsimp only
  rw [h]

/-- A sample that is an element is the challenge, and the state gets the sample. -/
theorem result_sampleOr_of_some (O : blake3.Tables) (otherwise : BitSumcheck.Step Fq2)
    (t : Transcript) {element : Fq2} {rest : List UInt8}
    (h : (decode? (firstBytes 16 (by decide) (O .transcript (t.sampleQuery 16))).toList :
      Option (Fq2 × List UInt8)) = some (element, rest)) :
    (sampleOr otherwise).result O t
      = .ok (element, withSampled t (firstBytes 16 (by decide)
          (O .transcript (t.sampleQuery 16))).toList) := by
  unfold sampleOr
  rw [Step.result_bind, result_sample, sample_eq_withSampled]
  dsimp only
  rw [Step.result_bind, result_set_transcript]
  dsimp only
  rw [h]
  rfl

/-- A sample that is no element asks its query, and then what follows asks its own. -/
theorem asked_sampleOr_of_none (O : blake3.Tables) (otherwise : BitSumcheck.Step Fq2)
    (t : Transcript)
    (h : (decode? (firstBytes 16 (by decide) (O .transcript (t.sampleQuery 16))).toList :
      Option (Fq2 × List UInt8)) = none) :
    asked (sampleOr otherwise) O t
      = ⟨.transcript, t.sampleQuery 16⟩ :: asked otherwise O (withSampled t (firstBytes 16
          (by decide) (O .transcript (t.sampleQuery 16))).toList) := by
  have hsample : asked ((get >>= fun t => t.sample 16) :
      BitSumcheck.Step (Vector UInt8 16 × Transcript)) O t
      = [⟨.transcript, t.sampleQuery 16⟩] := rfl
  unfold sampleOr
  rw [asked_bind, hsample, result_sample, sample_eq_withSampled]
  dsimp only
  rw [asked_bind, result_set_transcript]
  dsimp only
  rw [h]
  rfl

/-- A sample that is an element asks its query and nothing more. -/
theorem asked_sampleOr_of_some (O : blake3.Tables) (otherwise : BitSumcheck.Step Fq2)
    (t : Transcript) {element : Fq2} {rest : List UInt8}
    (h : (decode? (firstBytes 16 (by decide) (O .transcript (t.sampleQuery 16))).toList :
      Option (Fq2 × List UInt8)) = some (element, rest)) :
    asked (sampleOr otherwise) O t = [(⟨.transcript, t.sampleQuery 16⟩ : blake3.Query)] := by
  have hsample : asked ((get >>= fun t => t.sample 16) :
      BitSumcheck.Step (Vector UInt8 16 × Transcript)) O t
      = [⟨.transcript, t.sampleQuery 16⟩] := rfl
  unfold sampleOr
  rw [asked_bind, hsample, result_sample, sample_eq_withSampled]
  dsimp only
  rw [asked_bind, result_set_transcript]
  dsimp only
  rw [h]
  rfl

/-! ## A challenge -/

/-- **A challenge within more samples.** Against fixed oracles and from any state, the
challenge within `many` samples leaves what the one within `few` leaves, unless the test of
`few` samples passes from that state: none of them is an element, and the challenge within
`few` asks their queries. -/
theorem challenge_eq_or_test (O : blake3.Tables) {few many : ℕ} (h : few ≤ many)
    (t : Transcript) :
    ((challenge many).result O t = (challenge few).result O t
        ∧ asked (challenge many) O t = asked (challenge few) O t)
      ∨ ((unusableTest notElement 16 (by decide) few t).runTables O = true
        ∧ ∀ x ∈ (unusableTest notElement 16 (by decide) few t).queries O,
          x ∈ asked (challenge few) O t) := by
  induction few generalizing many t with
  | zero => exact .inr ⟨rfl, fun x hx => by cases hx⟩
  | succ few ih =>
    obtain ⟨many, rfl⟩ : ∃ k, many = k + 1 := ⟨many - 1, by omega⟩
    change ((sampleOr (challenge many)).result O t = (sampleOr (challenge few)).result O t
        ∧ asked (sampleOr (challenge many)) O t = asked (sampleOr (challenge few)) O t)
      ∨ ((unusableTest notElement 16 (by decide) (few + 1) t).runTables O = true
        ∧ ∀ x ∈ (unusableTest notElement 16 (by decide) (few + 1) t).queries O,
          x ∈ asked (sampleOr (challenge few)) O t)
    cases hdecode : (decode? (firstBytes 16 (by decide)
        (O .transcript (t.sampleQuery 16))).toList : Option (Fq2 × List UInt8)) with
    | some r =>
      obtain ⟨element, rest⟩ := r
      rw [result_sampleOr_of_some O _ t hdecode, result_sampleOr_of_some O _ t hdecode,
        asked_sampleOr_of_some O _ t hdecode, asked_sampleOr_of_some O _ t hdecode]
      exact .inl ⟨rfl, rfl⟩
    | none =>
      have hbad : notElement t (firstBytes 16 (by decide)
          (O .transcript (t.sampleQuery 16))).toList = true := by
        rw [notElement, hdecode]
        rfl
      rw [result_sampleOr_of_none O _ t hdecode, result_sampleOr_of_none O _ t hdecode,
        asked_sampleOr_of_none O _ t hdecode, asked_sampleOr_of_none O _ t hdecode]
      rcases ih (by omega : few ≤ many) (withSampled t (firstBytes 16 (by decide)
          (O .transcript (t.sampleQuery 16))).toList) with ⟨heq, hq⟩ | ⟨hpass, hqueries⟩
      · exact .inl ⟨heq, by rw [hq]⟩
      · refine .inr ⟨?_, ?_⟩
        · rw [runTables_unusableTest_succ, hbad, sample_snd_eq_withSampled, hpass]
          rfl
        · rw [queries_unusableTest_succ, hbad, sample_snd_eq_withSampled]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hqueries x hx)

/-- **A challenge leaves a state that starts a run**, and that is valid if the state before
was: its last step is the sample that was an element. -/
theorem starts_of_challenge {O : blake3.Tables} {attempts : ℕ} {t last : Transcript} {c : Fq2}
    (ht : t.Valid) (h : (challenge attempts).result O t = .ok (c, last)) :
    last.Valid ∧ StartsRun notElement 16 last := by
  induction attempts generalizing t with
  | zero =>
    rw [challenge, Step.result_refuse] at h
    exact absurd h (by simp)
  | succ attempts ih =>
    change (sampleOr (challenge attempts)).result O t = .ok (c, last) at h
    have hvalid : (withSampled t (firstBytes 16 (by decide)
        (O .transcript (t.sampleQuery 16))).toList).Valid :=
      valid_withSampled ht (by rw [Vector.length_toList]; norm_num)
    cases hdecode : (decode? (firstBytes 16 (by decide)
        (O .transcript (t.sampleQuery 16))).toList : Option (Fq2 × List UInt8)) with
    | some r =>
      obtain ⟨element, rest⟩ := r
      rw [result_sampleOr_of_some O _ t hdecode, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      refine ⟨hvalid, startsRun_withSampled ?_⟩
      rw [notElement, hdecode]
      rfl
    | none =>
      rw [result_sampleOr_of_none O _ t hdecode] at h
      exact ih hvalid h

/-- **A challenge agrees with the challenge within more samples**, from a valid state that
starts a run, unless its queries have `few` samples in a row of which none is an element. -/
theorem challenge_agrees (O : blake3.Tables) {few many : ℕ} (hfew : 0 < few) (h : few ≤ many) :
    StepsAgree O (UnusableAmong notElement 16 (by decide) few O)
      (fun t => t.Valid ∧ StartsRun notElement 16 t) (challenge few) (challenge many) := by
  intro t ht
  rcases challenge_eq_or_test O h t with heq | ⟨hpass, hqueries⟩
  · exact .inl heq
  · refine .inr ⟨t, ht, ?_, hqueries, hpass⟩
    obtain ⟨few, rfl⟩ : ∃ k, few = k + 1 := ⟨few - 1, by omega⟩
    rw [queries_unusableTest_succ]
    exact List.cons_ne_nil _ _

/-- More queries keep a run of samples that will not do. -/
theorem keptByMore_unusableAmong (bad : Transcript → List UInt8 → Bool) (len : ℕ)
    (hlen : len ≤ 64) (n : ℕ) (O : blake3.Tables) :
    KeptByMore (UnusableAmong bad len hlen n O) :=
  fun _ _ h hsub => PassedAmong.mono h hsub

/-! ## The exchange -/

/-- Challenges one after another agree with those within more samples. -/
theorem challenges_agrees (O : blake3.Tables) {few many : ℕ} (hfew : 0 < few) (h : few ≤ many)
    (count : ℕ) :
    StepsAgree O (UnusableAmong notElement 16 (by decide) few O)
      (fun t => t.Valid ∧ StartsRun notElement 16 t) (challenges few count)
      (challenges many count) := by
  induction count with
  | zero => exact StepsAgree.refl _ _ _ _
  | succ count ih =>
    refine StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) (challenge_agrees O hfew h)
      (Q := fun _ t => t.Valid ∧ StartsRun notElement 16 t)
      (fun t c last ht hc => starts_of_challenge ht.1 hc) fun first => ?_
    exact StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) ih (Q := fun _ _ => True)
      (fun _ _ _ _ _ => trivial) fun rest => StepsAgree.refl _ _ _ _

/-- **Absorbing messages leaves a state that starts a run**, if there is a message, and that is
valid if the state before was and the messages are short. -/
theorem starts_of_absorbAll {O : blake3.Tables} {messages : List (List UInt8)}
    (hsome : messages ≠ []) (hshort : ∀ message ∈ messages, message.length < 2 ^ 64)
    {t last : Transcript} {u : Unit} (ht : t.Valid)
    (h : (absorbAll messages).result O t = .ok (u, last)) :
    last.Valid ∧ StartsRun notElement 16 last := by
  refine ⟨valid_absorbAll hshort O t u last h ht, startsRun_of_getLast? fun output hlast => ?_⟩
  have hresult : (absorbAll messages).result O t = .ok ((), t.absorbAll messages) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2] at hlast
  change (t.history ++ messages.map Transcript.Entry.absorbed).getLast? = _ at hlast
  rw [List.getLast?_append_of_ne_nil _ (by simpa using hsome), List.getLast?_map] at hlast
  cases hmessage : messages.getLast? with
  | none => rw [hmessage] at hlast; exact absurd hlast (by simp)
  | some message => rw [hmessage] at hlast; exact absurd hlast (by simp)

/-- **A proof of work leaves a state that starts a run**, and that is valid if the state before
was: its last step is the nonce that it absorbed. -/
theorem starts_of_checkWork {O : blake3.Tables} {nonce : UInt64} {t last : Transcript}
    {u : Unit} (ht : t.Valid) (h : (checkWork nonce).result O t = .ok (u, last)) :
    last.Valid ∧ StartsRun notElement 16 last := by
  refine ⟨valid_checkWork nonce O t u last h ht, startsRun_of_getLast? fun output hlast => ?_⟩
  obtain ⟨seed, rfl⟩ := of_checkWork h
  simp at hlast

/-- The rounds agree with the rounds within more samples, from a valid state. -/
theorem rounds_agrees (O : blake3.Tables) {few many : ℕ} (hfew : 0 < few) (h : few ≤ many)
    (proof : List BitRound) :
    StepsAgree O (UnusableAmong notElement 16 (by decide) few O) Transcript.Valid
      (rounds few proof) (rounds many proof) := by
  induction proof with
  | nil => exact StepsAgree.refl _ _ _ _
  | cons round rest ih =>
    refine StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) (StepsAgree.refl _ _ _ _)
      (Q := fun _ t => t.Valid)
      (fun t u last ht hu => valid_absorbAll (short_coefficients round) O t u last hu ht)
      fun _ => ?_
    refine StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) (StepsAgree.refl _ _ _ _)
      (Q := fun _ t => t.Valid ∧ StartsRun notElement 16 t)
      (fun t u last ht hu => starts_of_checkWork ht hu) fun _ => ?_
    refine StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) (challenge_agrees O hfew h)
      (Q := fun _ t => t.Valid) (fun t c last ht hc => (starts_of_challenge ht.1 hc).1)
      fun first => ?_
    exact StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) ih (Q := fun _ _ => True)
      (fun _ _ _ _ _ => trivial) fun point => StepsAgree.refl _ _ _ _

/-- **The exchange agrees with the exchange within more samples**, from a valid state, unless
its queries have `few` samples in a row of which none is an element. -/
theorem exchange_agrees (O : blake3.Tables) {few many : ℕ} (hfew : 0 < few) (h : few ≤ many)
    (columnBits logBits : ℕ) (proof : BitSumcheckProof) :
    StepsAgree O (UnusableAmong notElement 16 (by decide) few O) Transcript.Valid
      (exchange few columnBits logBits proof) (exchange many columnBits logBits proof) := by
  unfold exchange
  refine StepsAgree.ite (StepsAgree.refl _ _ _ _) ?_
  refine StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) (StepsAgree.refl _ _ _ _)
    (Q := fun _ t => t.Valid ∧ StartsRun notElement 16 t)
    (fun t u last ht hu => starts_of_absorbAll (by simp) (short_columns _) ht hu) fun _ => ?_
  refine StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) (challenges_agrees O hfew h 25)
    (Q := fun _ t => t.Valid)
    (fun t mixes last ht hmixes => valid_challenges few 25 O t mixes last hmixes ht.1)
    fun mixes => ?_
  refine StepsAgree.ite (StepsAgree.refl _ _ _ _) ?_
  exact StepsAgree.bind (keptByMore_unusableAmong _ _ _ _ O) (rounds_agrees O hfew h _)
    (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial) fun point => StepsAgree.refl _ _ _ _

/-- **The fourth stage agrees with the stage within more samples of a challenge**, from a valid
transcript: against fixed oracles the two leave the same, unless the queries of the first have
`few` samples in a row, from a valid state that starts a run, of which none is an element. -/
theorem bitSumcheckWithin_agrees (O : blake3.Tables) (key : Key) {few many : ℕ}
    (hfew : 0 < few) (h : few ≤ many) (words : Array CompElliptic.Fields.Pasta.PallasBaseField)
    (proof : Proof)
    {t : Transcript} (ht : t.Valid) :
    AgreeUnless O (UnusableAmong notElement 16 (by decide) few O)
      (key.bitSumcheckWithin few words proof t) (key.bitSumcheckWithin many words proof t) := by
  unfold Key.bitSumcheckWithin
  refine AgreeUnless.bind (keptByMore_unusableAmong _ _ _ _ O)
    ((exchange_agrees O hfew h _ _ _).run ht) (AgreeUnless.refl _ _ _)

end PQZcash.Hinoki.Composition.Limits

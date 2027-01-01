module

public import PQZcash.Hinoki.Soundness.Composition.Limits.Agree
public import PQZcash.Hinoki.Soundness.Composition.Limits.Positions
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties

@[expose] public section

/-!
# The opening within larger bounds

The opening refuses a level if `samples` samples leave fewer distinct positions than the level
has queries, and it refuses a claim if a scale of the mask is not found within `scales` reads.
This file compares the opening within the bounds `few` with the opening within bounds `many`
that have more samples and the same limit on the reads of a scale, against fixed oracles.

* `positions_eq_or_test`: the positions of a level. With more samples they are the same,
  unless the test of `few` samples passes from their state, among their queries
  (`shortTest`).
* `queries_agrees`, `openingExchange_agrees`: the queries of a level, and the exchange. The
  positions of a level are sampled after a proof of work, from a valid state whose last step
  is the nonce.
* `runExchange_agrees`, `beepOpeningWithin_agrees`: the opening of a claim, and the stage for a
  key, with the same limit on the reads of a scale in both. The two read the mask alike, so
  nothing is taken of the claim's seed.

`ShortAmong first second samples O asked` is what the two may differ by: among the queries
`asked`, the positions of the first or of the second level were sampled `samples` times, from
a valid state that starts a block, and fewer distinct ones were left than the level has
queries. Nothing here is about a chance. `positionsLimit_prob_le` bounds the chance of such
samples in the log of a computation.
-/

namespace PQZcash.Hinoki.Composition.Limits

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Policy Security insertPosition result_refuseFor)
open PQZcash.Hinoki.Step (asked asked_bind)
open Opening (Grown grown_work grown_points grown_fields grown_hashes grown_folds grown_queries
  walk_work Stepped)

/-! ## One sample -/

/-- With enough positions, they are returned, and the state stays. -/
theorem result_positions_of_le {modulus count : ℕ} {found : List ℕ} (h : count ≤ found.length)
    (attempts : ℕ) (O : blake3.Tables) (e : Exchange) :
    (Beep.positions modulus count found attempts).result O e = .ok (found, e) := by
  cases attempts with
  | zero => rw [Beep.positions, ite_eq_left h, Step.result_pure]
  | succ attempts => rw [Beep.positions, ite_eq_left h, Step.result_pure]

/-- With enough positions, nothing is asked. -/
theorem asked_positions_of_le {modulus count : ℕ} {found : List ℕ} (h : count ≤ found.length)
    (attempts : ℕ) (O : blake3.Tables) (e : Exchange) :
    asked (Beep.positions modulus count found attempts) O e = [] := by
  cases attempts with
  | zero => rw [Beep.positions, ite_eq_left h]; rfl
  | succ attempts => rw [Beep.positions, ite_eq_left h]; rfl

/-- A sample of 16 bytes as a step of the exchange: its bytes with the state that it leaves the
transcript in, and the exchange as it is. -/
theorem result_sample16 (O : blake3.Tables) (e : Exchange) :
    Step.result ((e.transcript.sample 16 : Blake3Comp _) : Beep.Step _) O e
      = .ok ((firstBytes 16 (by decide) (O .transcript (e.transcript.sampleQuery 16)),
          afterSample e.transcript (O .transcript (e.transcript.sampleQuery 16))), e) := rfl

/-- A sample of 16 bytes as a step of the exchange asks its query. -/
theorem asked_sample16 (O : blake3.Tables) (e : Exchange) :
    asked ((e.transcript.sample 16 : Blake3Comp _) : Beep.Step _) O e
      = [⟨.transcript, e.transcript.sampleQuery 16⟩] := rfl

/-- Reading the state of the exchange asks nothing. -/
theorem asked_get_opening (O : blake3.Tables) (e : Exchange) :
    asked (get : Beep.Step Exchange) O e = [] := rfl

/-- With too few positions, one more is sampled, and the positions go on from the state with
the sample. -/
theorem result_positions_succ_of_lt {modulus count : ℕ} {found : List ℕ}
    (h : found.length < count) (attempts : ℕ) (O : blake3.Tables) (e : Exchange) :
    (Beep.positions modulus count found (attempts + 1)).result O e
      = (Beep.positions modulus count
          (insertPosition (positionOf modulus (O .transcript (e.transcript.sampleQuery 16)))
            found) attempts).result O
          { e with
            transcript := afterSample e.transcript
              (O .transcript (e.transcript.sampleQuery 16)) } := by
  rw [Beep.positions, ite_eq_right (Nat.not_le.mpr h), Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, result_sample16]
  dsimp only
  rw [Step.result_bind, Opening.result_set,
    positionOf_eq modulus (O .transcript (e.transcript.sampleQuery 16))]

/-- With too few positions, the sample asks its query, and then the positions ask theirs. -/
theorem asked_positions_succ_of_lt {modulus count : ℕ} {found : List ℕ}
    (h : found.length < count) (attempts : ℕ) (O : blake3.Tables) (e : Exchange) :
    asked (Beep.positions modulus count found (attempts + 1)) O e
      = ⟨.transcript, e.transcript.sampleQuery 16⟩
        :: asked (Beep.positions modulus count
          (insertPosition (positionOf modulus (O .transcript (e.transcript.sampleQuery 16)))
            found) attempts) O
          { e with
            transcript := afterSample e.transcript
              (O .transcript (e.transcript.sampleQuery 16)) } := by
  rw [Beep.positions, ite_eq_right (Nat.not_le.mpr h), asked_bind, asked_get_opening,
    Step.result_get, List.nil_append]
  dsimp only
  rw [asked_bind, asked_sample16, result_sample16]
  dsimp only
  rw [asked_bind, Opening.result_set,
    positionOf_eq modulus (O .transcript (e.transcript.sampleQuery 16))]
  rfl

/-! ## The positions of a level -/

/-- **The positions of a level within more samples.** Against fixed oracles and from any state,
the positions within `many` samples are those within `few`, unless the test of `few` samples
passes from that state: they leave fewer than `count` distinct positions, and the positions
within `few` ask their queries. -/
theorem positions_eq_or_test (O : blake3.Tables) (modulus count : ℕ) {few many : ℕ}
    (h : few ≤ many) (found : List ℕ) (e : Exchange) :
    ((Beep.positions modulus count found many).result O e
        = (Beep.positions modulus count found few).result O e
        ∧ asked (Beep.positions modulus count found many) O e
          = asked (Beep.positions modulus count found few) O e)
      ∨ ((shortTest modulus count few found e.transcript).runTables O = true
        ∧ ∀ x ∈ (shortTest modulus count few found e.transcript).queries O,
          x ∈ asked (Beep.positions modulus count found few) O e) := by
  induction few generalizing many found e with
  | zero =>
    by_cases hle : count ≤ found.length
    · rw [result_positions_of_le hle, result_positions_of_le hle, asked_positions_of_le hle,
        asked_positions_of_le hle]
      exact .inl ⟨rfl, rfl⟩
    · rw [shortTest_zero_of_lt (Nat.not_le.mp hle)]
      exact .inr ⟨rfl, fun x hx => by cases hx⟩
  | succ few ih =>
    obtain ⟨many, rfl⟩ : ∃ k, many = k + 1 := ⟨many - 1, by omega⟩
    by_cases hle : count ≤ found.length
    · rw [result_positions_of_le hle, result_positions_of_le hle, asked_positions_of_le hle,
        asked_positions_of_le hle]
      exact .inl ⟨rfl, rfl⟩
    · have hlt := Nat.not_le.mp hle
      rw [result_positions_succ_of_lt hlt, result_positions_succ_of_lt hlt,
        asked_positions_succ_of_lt hlt, asked_positions_succ_of_lt hlt]
      rcases ih (by omega : few ≤ many)
          (insertPosition (positionOf modulus (O .transcript (e.transcript.sampleQuery 16)))
            found)
          { e with
            transcript := afterSample e.transcript
              (O .transcript (e.transcript.sampleQuery 16)) }
        with ⟨heq, hq⟩ | ⟨hpass, hqueries⟩
      · exact .inl ⟨heq, by rw [hq]⟩
      · rw [shortTest_succ_of_lt hlt]
        refine .inr ⟨hpass, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hqueries x hx)

/-- **The positions of a level agree with those within more samples**, from a valid state that
starts a block, unless their queries have `few` samples that leave fewer than `count` distinct
positions. -/
theorem positions_agrees (O : blake3.Tables) (modulus count : ℕ) {few many : ℕ}
    (hfew : 0 < few) (h : few ≤ many) :
    StepsAgree O
      (PassedAmong (shortTest modulus count few []) (fun s => s.Valid ∧ StartsBlock s) O)
      (fun e : Exchange => e.transcript.Valid ∧ StartsBlock e.transcript)
      (Beep.positions modulus count [] few) (Beep.positions modulus count [] many) := by
  intro e he
  by_cases hcount : count ≤ ([] : List ℕ).length
  · rw [result_positions_of_le hcount, result_positions_of_le hcount,
      asked_positions_of_le hcount, asked_positions_of_le hcount]
    exact .inl ⟨rfl, rfl⟩
  rcases positions_eq_or_test O modulus count h [] e with heq | ⟨hpass, hqueries⟩
  · exact .inl heq
  · refine .inr ⟨e.transcript, he, ?_, hqueries, hpass⟩
    obtain ⟨few, rfl⟩ : ∃ k, few = k + 1 := ⟨few - 1, by omega⟩
    rw [shortTest_succ_of_lt (Nat.not_le.mp hcount)]
    exact List.cons_ne_nil _ _

/-- More queries keep samples that leave too few positions. -/
theorem keptByMore_short (modulus count n : ℕ) (O : blake3.Tables) :
    KeptByMore
      (PassedAmong (shortTest modulus count n []) (fun s => s.Valid ∧ StartsBlock s) O) :=
  fun _ _ h hsub => PassedAmong.mono h hsub

/-- **The queries of a level agree with those within more samples of the positions**, from a
valid state, unless their queries have `few` samples that leave too few positions. -/
theorem queries_agrees (O : blake3.Tables) {few many : ℕ} (hfew : 0 < few) (h : few ≤ many)
    (queryWork : ℕ) (security : Security) (root : Digest) (foldPoint : List F128) (claim : F128)
    (rows : List ℕ → Beep.Step (List (List F128))) :
    StepsAgree O
      (PassedAmong (shortTest security.positions security.queries few [])
        (fun s => s.Valid ∧ StartsBlock s) O)
      (fun e : Exchange => e.transcript.Valid)
      (Beep.queries few queryWork security root foldPoint claim rows)
      (Beep.queries many queryWork security root foldPoint claim rows) := by
  unfold Beep.queries
  refine StepsAgree.bind (keptByMore_short _ _ _ O) (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid ∧ StartsBlock e.transcript)
    (fun e u last he hu => ?_) fun _ => ?_
  · obtain ⟨nonce, hlast, -⟩ := walk_work (Stepped.of_result hu)
    rw [hlast]
    exact ⟨valid_afterWork he nonce, startsBlock_afterWork _ nonce⟩
  · exact StepsAgree.bind (keptByMore_short _ _ _ O) (positions_agrees O _ _ hfew h)
      (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial) fun indices => StepsAgree.refl _ _ _ _

/-! ## The exchange -/

/-- **Samples that leave a level too few positions, among some queries**: the positions of the
first or of the second level were sampled `samples` times from a valid state that starts a
block, with queries among `asked`, and fewer distinct ones were left than the level has
queries. -/
def ShortAmong (first second : Security) (samples : ℕ) (O : blake3.Tables)
    (asked : List blake3.Query) : Prop :=
  PassedAmong (shortTest first.positions first.queries samples [])
      (fun s => s.Valid ∧ StartsBlock s) O asked
    ∨ PassedAmong (shortTest second.positions second.queries samples [])
      (fun s => s.Valid ∧ StartsBlock s) O asked

/-- More queries keep samples that leave a level too few positions. -/
theorem keptByMore_shortAmong (first second : Security) (samples : ℕ) (O : blake3.Tables) :
    KeptByMore (ShortAmong first second samples O) := by
  rintro asked asked' (h | h) hsub
  · exact .inl (PassedAmong.mono h hsub)
  · exact .inr (PassedAmong.mono h hsub)

/-- **The exchange agrees with the exchange within more samples of the positions**, from a
valid state, unless its queries have `few` samples that leave a level too few positions. -/
theorem openingExchange_agrees (O : blake3.Tables) (mul : F128 → F128 → F128) {few many : ℕ}
    (hfew : 0 < few) (h : few ≤ many) (p : Policy) (first second : Security)
    (claim : PackedClaim) (extended bindingPoints : List F128) :
    StepsAgree O (ShortAmong first second few O) (fun e : Exchange => e.transcript.Valid)
      (Beep.exchange mul few p first second claim extended bindingPoints)
      (Beep.exchange mul many p first second claim extended bindingPoints) := by
  have hkept := keptByMore_shortAmong first second few O
  unfold Beep.exchange
  dsimp only
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_work hstep).valid he) fun _ => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_points hstep).valid he) fun batch => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_folds hstep).valid he) fun firstFolds => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_hashes hstep).valid he) fun roots => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_points hstep).valid he) fun pinPoints => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_fields hstep).valid he) fun pinClaims => ?_
  refine StepsAgree.bind hkept
    ((queries_agrees O hfew h _ first _ _ _ _).of_hit_imp fun _ hhit => .inl hhit)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_queries (fun indices s a s' hrows => by
      obtain ⟨values, state, hvalues, hrows⟩ := Step.of_result_bind hrows
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrows
      rw [← hrows.2]
      exact grown_fields hvalues) hstep).valid he) fun firstOpening => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_work hstep).valid he) fun _ => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_points hstep).valid he) fun join => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_folds hstep).valid he) fun secondFolds => ?_
  refine StepsAgree.bind hkept (StepsAgree.refl _ _ _ _)
    (Q := fun _ (e : Exchange) => e.transcript.Valid)
    (fun e _ last he hstep => (grown_fields hstep).valid he) fun final => ?_
  refine StepsAgree.ite (StepsAgree.refl _ _ _ _) ?_
  exact StepsAgree.bind hkept
    ((queries_agrees O hfew h _ second _ _ _ _).of_hit_imp fun _ hhit => .inr hhit)
    (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial) fun secondOpening =>
      StepsAgree.refl _ _ _ _

/-- **The opening of a claim agrees with the opening within more samples of the positions**, for
the verifier's mixer and the same limit on the reads of a scale: against fixed oracles the two
leave the same and ask the same, unless the queries of the first have samples that leave a level
too few positions. -/
theorem runExchange_agrees (O : blake3.Tables) (mul : F128 → F128 → F128)
    {few many : Beep.Bounds} (hsamples : 0 < few.samples) (hle : few.samples ≤ many.samples)
    (hscales : few.scales = many.scales) (p : Policy) (first second : Security)
    (claim : PackedClaim) (bytes : List UInt8) :
    AgreeUnless O (ShortAmong first second few.samples O)
      (Beep.runExchange mul Beep.blake3Mixer few p first second claim bytes)
      (Beep.runExchange mul Beep.blake3Mixer many p first second claim bytes) := by
  have hkept := keptByMore_shortAmong first second few.samples O
  unfold Beep.runExchange
  rw [← hscales]
  cases Beep.Mask.extend mul p.maskLayout (Beep.blake3Mixer claim.mixerSeed) few.scales
      claim.weights with
  | error failure =>
    cases failure with
    | refused => exact AgreeUnless.refl _ _ _
    | bound => exact AgreeUnless.refl _ _ _
  | ok extended =>
    dsimp only
    refine AgreeUnless.bind hkept (AgreeUnless.refl _ _ _) ?_
    exact AgreeUnless.bind hkept
      ((openingExchange_agrees O mul hsamples hle p first second claim _ _).run
        (Opening.valid_header p claim extended.toList)) (AgreeUnless.refl _ _ _)

/-- **The opening for a key agrees with the opening within more samples of the positions**, with
the same limit on the reads of a scale: against fixed oracles the two leave the same and ask the
same, unless the queries of the first have samples that leave a level too few positions. -/
theorem beepOpeningWithin_agrees (O : blake3.Tables) (key : Key) {policy : Policy}
    (hpolicy : key.policy? = some policy) {few many : Beep.Bounds} (hsamples : 0 < few.samples)
    (hle : few.samples ≤ many.samples) (hscales : few.scales = many.scales)
    (claim : PackedClaim) (stream : List UInt8) :
    AgreeUnless O (ShortAmong policy.firstSecurity policy.secondSecurity few.samples O)
      (key.beepOpeningWithin few claim stream) (key.beepOpeningWithin many claim stream) := by
  unfold Key.beepOpeningWithin
  rw [hpolicy]
  dsimp only
  exact AgreeUnless.bind (keptByMore_shortAmong _ _ _ O)
    (runExchange_agrees O _ hsamples hle hscales policy _ _ claim stream)
    (AgreeUnless.refl _ _ _)

end PQZcash.Hinoki.Composition.Limits

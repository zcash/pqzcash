module

public import PQZcash.Hinoki.Soundness.Composition.Work

@[expose] public section

/-!
# The steps of the fifth stage, with their queries

The composition ties a challenge to the queries that sampled it. The BitZ reduction reads its
messages and samples its challenges through steps over an exchange (`Bitz.Step`). This file
says what each kind of step asks and leaves, against fixed oracles.

* `Runs step O Q s a last` says that the step accepts from `s` with the result `a`, leaves
  `last`, and asks only queries of `Q`, where `Step.asked step O s` is the list of the queries
  that a step asks from a state. `Runs.of_bind` takes a sequence apart, with the state between.
* `Sampled O Q t nonce count`: a run with the queries `Q` asked for the digest of the
  transcript `t`, for the hash of a proof of work with the nonce, which passes, and for the
  samples of the block of `count` challenges behind it. These are the hypotheses of
  `workHit_logFrom`.
* `of_read`, `of_field` and `of_integer`: a message that is read is absorbed, and the step asks
  nothing.
* `of_challenge`: a block of challenges of the stage (`Bitz.challenge`) was sampled behind its
  proof of work, from the transcript of the exchange, and it is the block that `blockOf` reads
  from the answers.
* `sampledBytes` gives the bytes of the samples of a block, which the transcript keeps.

Proved: the statements above, for any oracles. Not proved here: anything about a chance.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked asked_bind)

variable {σ α β : Type} {O : blake3.Tables} {Q : List blake3.Query}

/-! ## A step that runs -/

/-- **A step runs**: it accepts from the state `s` with the result `a`, leaves the state `last`,
and every query that it asks is one of `Q`. -/
def Runs (step : Step σ α) (O : blake3.Tables) (Q : List blake3.Query) (s : σ) (a : α)
    (last : σ) : Prop :=
  step.result O s = .ok (a, last) ∧ ∀ x ∈ asked step O s, x ∈ Q

/-- If two steps in sequence run, the first runs, and the second runs from the state that the
first leaves. -/
theorem Runs.of_bind {step : Step σ α} {next : α → Step σ β} {s last : σ} {b : β}
    (h : Runs (step >>= next) O Q s b last) :
    ∃ a s', Runs step O Q s a s' ∧ Runs (next a) O Q s' b last := by
  obtain ⟨a, s', hstep, hnext⟩ := Step.of_result_bind h.1
  have hq := h.2
  rw [asked_bind, hstep] at hq
  exact ⟨a, s', ⟨hstep, fun x hx => hq x (List.mem_append_left _ hx)⟩,
    ⟨hnext, fun x hx => hq x (List.mem_append_right _ hx)⟩⟩

/-- A step that only returns gives its result and leaves the state. -/
theorem Runs.of_pure {a b : α} {s last : σ} (h : Runs (Pure.pure a : Step σ α) O Q s b last) :
    a = b ∧ s = last := by
  have h1 := h.1
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h1
  exact h1

/-- Reading the state gives it and leaves it. -/
theorem Runs.of_get {a s last : σ} (h : Runs (get : Step σ σ) O Q s a last) :
    s = a ∧ s = last := by
  have h1 := h.1
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at h1
  exact h1

/-- Setting the state leaves the new state. -/
theorem Runs.of_set {x s last : σ} {u : PUnit} (h : Runs (set x : Step σ PUnit) O Q s u last) :
    x = last := by
  have h1 := h.1
  have h2 : Step.result (set x : Step σ PUnit) O s = .ok (PUnit.unit, x) := rfl
  rw [h2, Except.ok.injEq, Prod.mk.injEq] at h1
  exact h1.2

/-- A refusal does not run. -/
theorem Runs.not_refuse {a : α} {s last : σ} : ¬Runs (Step.refuse : Step σ α) O Q s a last := by
  intro h
  have h1 := h.1
  rw [Step.result_refuse] at h1
  exact absurd h1 (by simp)

/-- A step that runs with some queries runs with more. -/
theorem Runs.mono {step : Step σ α} {Q' : List blake3.Query} {s last : σ} {a : α}
    (h : Runs step O Q s a last) (hQ : ∀ x ∈ Q, x ∈ Q') : Runs step O Q' s a last :=
  ⟨h.1, fun x hx => hQ x (h.2 x hx)⟩

/-! ## Messages -/

/-- **A message that is read is absorbed.** The message has the length that was asked for, the
transcript absorbs it, and the step asks nothing of the oracles. -/
theorem of_read {length : ℕ} {e last : Bitz.Exchange} {message : List UInt8}
    (h : Runs (Bitz.read length) O Q e message last) :
    message.length = length ∧ last.transcript = e.transcript.absorb message
      ∧ last.compactWork = e.compactWork := by
  rw [Bitz.read] at h
  obtain ⟨current, state, hget, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := hget.of_get
  cases hread : readBytes length e.bytes with
  | none =>
    rw [hread] at h
    exact absurd h Runs.not_refuse
  | some p =>
    obtain ⟨found, rest⟩ := p
    rw [hread] at h
    dsimp only at h
    obtain ⟨u, state, hset, h⟩ := h.of_bind
    obtain rfl := hset.of_set
    obtain ⟨rfl, rfl⟩ := h.of_pure
    refine ⟨?_, rfl, rfl⟩
    unfold readBytes at hread
    split at hread
    · rename_i hle
      rw [Option.some.injEq, Prod.mk.injEq] at hread
      rw [← hread.1, List.length_take, Nat.min_eq_left hle]
    · exact absurd hread (by simp)

/-- **A field that is read**: 16 bytes, which the transcript absorbs. -/
theorem of_field {e last : Bitz.Exchange} {x : F128} (h : Runs Bitz.field O Q e x last) :
    ∃ bytes : List UInt8, bytes.length = 16 ∧ x = Bitz.fieldOfBytes bytes
      ∧ last.transcript = e.transcript.absorb bytes ∧ last.compactWork = e.compactWork := by
  rw [Bitz.field] at h
  obtain ⟨bytes, state, hread, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := h.of_pure
  obtain ⟨hlength, htranscript, hcompact⟩ := of_read hread
  exact ⟨bytes, hlength, rfl, htranscript, hcompact⟩

/-- **An integer that is read**: `width` bytes, which the transcript absorbs. -/
theorem of_integer {width : ℕ} {e last : Bitz.Exchange} {x : ℕ}
    (h : Runs (Bitz.integer width) O Q e x last) :
    ∃ bytes : List UInt8, bytes.length = width ∧ x = ofListLE bytes
      ∧ last.transcript = e.transcript.absorb bytes ∧ last.compactWork = e.compactWork := by
  rw [Bitz.integer] at h
  obtain ⟨bytes, state, hread, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := h.of_pure
  obtain ⟨hlength, htranscript, hcompact⟩ := of_read hread
  exact ⟨bytes, hlength, rfl, htranscript, hcompact⟩

/-! ## The samples of a block -/

/-- The bytes that `count` samples of 16 bytes give, from the transcript `t`: for each, the
first 16 bytes of the answer to the query of its sample. -/
def sampledBytes (O : blake3.Tables) (t : Transcript) : ℕ → List (List UInt8)
  | 0 => []
  | count + 1 => (firstBytes 16 (by decide) (O .transcript (t.sampleQuery 16))).toList
      :: sampledBytes O ((t.sample 16).runTables O).2 count

/-- There are as many samples as were asked for. -/
theorem length_sampledBytes (O : blake3.Tables) (t : Transcript) (count : ℕ) :
    (sampledBytes O t count).length = count := by
  induction count generalizing t with
  | zero => rfl
  | succ count ih => exact congrArg Nat.succ (ih _)

/-- A sample is 16 bytes. -/
theorem length_of_mem_sampledBytes (O : blake3.Tables) (t : Transcript) (count : ℕ) :
    ∀ bytes ∈ sampledBytes O t count, bytes.length = 16 := by
  induction count generalizing t with
  | zero => intro bytes h; cases h
  | succ count ih =>
    intro bytes h
    rcases List.mem_cons.mp h with rfl | h
    · exact Vector.length_toList
    · exact ih _ bytes h

/-- The challenges of a block are the fields that the bytes of its samples spell. -/
theorem blockOf_eq_map (O : blake3.Tables) (t : Transcript) (count : ℕ) :
    blockOf O t count = (sampledBytes O t count).map Bitz.fieldOfBytes := by
  induction count generalizing t with
  | zero => rfl
  | succ count ih => exact congrArg (List.cons _) (ih _)

/-- The transcript after a block has the bytes of its samples at the end of its history. -/
theorem history_afterBlock (O : blake3.Tables) (t : Transcript) (count : ℕ) :
    (afterBlock O t count).history
      = t.history ++ (sampledBytes O t count).map Transcript.Entry.sampled := by
  induction count generalizing t with
  | zero => exact (List.append_nil _).symm
  | succ count ih =>
    refine (ih _).trans ?_
    rw [Transcript.history_sample, List.append_assoc]
    rfl

/-- A block of samples keeps the context. -/
theorem context_afterBlock (O : blake3.Tables) (t : Transcript) (count : ℕ) :
    (afterBlock O t count).context = t.context := by
  induction count generalizing t with
  | zero => rfl
  | succ count ih => exact ih _

/-- The samples of a block ask its queries. -/
theorem asked_fields (O : blake3.Tables) (count : ℕ) (e : Bitz.Exchange) :
    asked (Bitz.fields count) O e = blockQueries O e.transcript count := by
  induction count generalizing e with
  | zero => rfl
  | succ count ih =>
    have hstep : asked (Bitz.fields (count + 1)) O e
        = ⟨.transcript, e.transcript.sampleQuery 16⟩
          :: asked (Bitz.fields count >>= fun rest =>
            (Pure.pure (fieldOfBlock (O .transcript (e.transcript.sampleQuery 16)) :: rest) :
              Bitz.Step (List F128))) O
            { e with transcript := ((e.transcript.sample 16).runTables O).2 } := rfl
    rw [hstep, asked_bind, ih, result_fields]
    exact congrArg _ (List.append_nil _)

/-! ## A block of challenges behind its proof of work -/

/-- **A block of challenges was sampled behind its proof of work**, in a run with the queries
`Q`: the run asked for the digest of the transcript `t`, for the hash of the proof of work of
`arity (3 * count)` bits with the nonce, which passes, and for the samples of the `count`
challenges from `t` after it absorbed the nonce. -/
structure Sampled (O : blake3.Tables) (Q : List blake3.Query) (t : Transcript) (nonce : UInt64)
    (count : ℕ) : Prop where
  /-- The run asked for the digest of the transcript. -/
  digest : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ Q
  /-- The run asked for the hash of the proof of work. -/
  work : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) (arity (3 * count))
    nonce⟩ : blake3.Query) ∈ Q
  /-- The proof of work passes. -/
  passes : arity (3 * count) ≤ Transcript.leadingZeros 8 (O .transcript
    (Transcript.workQuery (O .transcript t.digestQuery) (arity (3 * count)) nonce))
  /-- The run asked for the samples of the block. -/
  block : ∀ x ∈ blockQueries O (afterWork t nonce) count, x ∈ Q

/-- **What a block of challenges of the stage asks and leaves.** If `Bitz.challenge` runs for a
block that is not empty, then for some nonce the block was sampled behind its proof of work from
the transcript of the exchange, it is the block that `blockOf` reads from the answers, and the
exchange is left with the transcript after the samples. -/
theorem of_challenge {count : ℕ} (hcount : count ≠ 0) {e last : Bitz.Exchange}
    {block : List F128} (h : Runs (Bitz.challenge count) O Q e block last) :
    ∃ nonce : UInt64, Sampled O Q e.transcript nonce count
      ∧ block = blockOf O (afterWork e.transcript nonce) count
      ∧ last.transcript = afterBlock O (afterWork e.transcript nonce) count
      ∧ last.compactWork = e.compactWork := by
  rw [Bitz.challenge, ite_eq_right hcount] at h
  obtain ⟨current, state, hget, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := hget.of_get
  cases hread : readBytes (if e.compactWork then 2 else 8) e.bytes with
  | none =>
    rw [hread] at h
    exact absurd h Runs.not_refuse
  | some p =>
    obtain ⟨nonce, rest⟩ := p
    rw [hread] at h
    dsimp only at h
    obtain ⟨checked, state, hwork, h⟩ := h.of_bind
    have hchecked : (e.transcript.checkWork (arity (3 * count))
        (UInt64.ofNat (ofListLE nonce))).runTables O = checked ∧ e = state := by
      have h1 := hwork.1
      have h2 : Step.result ((e.transcript.checkWork (arity (3 * count))
          (UInt64.ofNat (ofListLE nonce)) : Blake3Comp _) : Bitz.Step _) O e
          = .ok ((e.transcript.checkWork (arity (3 * count))
            (UInt64.ofNat (ofListLE nonce))).runTables O, e) := rfl
      rw [h2, Except.ok.injEq, Prod.mk.injEq] at h1
      exact h1
    have hqueries : ∀ x ∈ (e.transcript.checkWork (arity (3 * count))
        (UInt64.ofNat (ofListLE nonce))).queries O, x ∈ Q := hwork.2
    obtain ⟨hcheck, rfl⟩ := hchecked
    cases checked with
    | none => exact absurd h.1 (by intro h'; cases h')
    | some checked =>
      dsimp only at h
      obtain ⟨hafter, hmem, hpass⟩ := Transcript.of_checkWork hcheck
      obtain ⟨u, state, hset, h⟩ := h.of_bind
      obtain rfl := hset.of_set
      have h1 := h.1
      rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at h1
      have h2 := h.2
      rw [asked_fields] at h2
      refine ⟨UInt64.ofNat (ofListLE nonce), ⟨hqueries _ List.mem_cons_self, hqueries _ hmem,
        hpass, ?_⟩, ?_, ?_, ?_⟩
      · rw [afterWork, ← hafter]
        exact h2
      · rw [afterWork, ← hafter]
        exact h1.1.symm
      · rw [afterWork, ← hafter, ← h1.2]
      · rw [← h1.2]

end PQZcash.Hinoki.Composition.BitzTie

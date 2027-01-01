module

public import Batteries.Control.Lemmas
public import Mathlib.Control.Lawful
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Class
public import PQZcash.Hinoki.Soundness.Join.Opening.Queries

@[expose] public section

/-!
# The steps of the opening's exchange, one by one

A tie needs the state of the opening's transcript that a round's block is sampled from, the
queries that the block and its proof of work ask, and that the run of the stage asks them.
This file says what each step of `Beep.exchange` does to the transcript, so that the files
beside it can follow the exchange to a round.

* `Stepped O known step s a s'`: the step ran from the state `s` to `s'` with the result `a`,
  and its queries are among `known`. A run of two steps in sequence is a run of each
  (`Stepped.bind`), with the same `known`, and a run of one of two steps is a run of the one
  that the condition chooses (`Stepped.of_ite`).
* `Grown s s'`: the transcript of `s'` is that of `s` with more entries, each shorter than
  `2 ^ 64` bytes. So it is valid if that of `s` is, and it has the same context. Every step of
  the exchange grows the transcript: `grown_work`, `grown_points`, `grown_fields`,
  `grown_hashes`, `grown_fold`, `grown_folds`.
* `walk_work`: an accepted proof of work asked for the digest of the transcript and for the
  work with a nonce, which passed, and left the transcript with the nonce absorbed.
* `result_points` and `asked_points`: sampling `count` elements gives `blockOf`, asks
  `blockQueries`, and leaves the transcript `afterBlock`.
* `worked_of_stepped` and `sampled_of_stepped` put these together: a proof of work and the
  block behind it are `Worked`, and a block alone is `Sampled`.

## What is proved, and what is not

Proved: the lemmas above, for every run of each step. Nothing here says what a step read from
the stream, beyond the number and the widths of the messages that the transcript absorbed.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (Exchange Fold points work pieces fields hashes fold folds result_lift
  result_refuseFor)

/-! ## A step of a run -/

/-- **A step of a run**: against the functions `O`, the step ran from the state `s` to the
state `s'` with the result `a`, and its queries are among `known`. -/
structure Stepped {α : Type} (O : blake3.Tables) (known : List blake3.Query) (step : Beep.Step α)
    (s : Exchange) (a : α) (s' : Exchange) : Prop where
  /-- The step accepted, with the result and the state. -/
  result : step.result O s = .ok (a, s')
  /-- The queries of the step are known. -/
  queries : ∀ x ∈ Hinoki.Step.asked step O s, x ∈ known

/-- A step that accepted is a step of a run, among its own queries. -/
theorem Stepped.of_result {α : Type} {O : blake3.Tables} {step : Beep.Step α} {s s' : Exchange}
    {a : α} (h : step.result O s = .ok (a, s')) :
    Stepped O (Hinoki.Step.asked step O s) step s a s' :=
  ⟨h, fun _ hx => hx⟩

/-- **Two steps in sequence.** If they ran, the first ran to some state with some result, and
the second ran from that state, with the same known queries. -/
theorem Stepped.bind {α β : Type} {O : blake3.Tables} {known : List blake3.Query}
    {step : Beep.Step α} {next : α → Beep.Step β} {s last : Exchange} {b : β}
    (h : Stepped O known (step >>= next) s b last) :
    ∃ a s', Stepped O known step s a s' ∧ Stepped O known (next a) s' b last := by
  obtain ⟨a, s', hstep, hnext⟩ := Step.of_result_bind h.result
  exact ⟨a, s', ⟨hstep, fun x hx => h.queries x (Hinoki.Step.mem_asked_bind_left hx)⟩,
    ⟨hnext, fun x hx => h.queries x (Hinoki.Step.mem_asked_bind_right hstep hx)⟩⟩

/-- A step of a run that is one of two, by a condition, is the one that the condition
chooses. -/
theorem Stepped.of_ite {α : Type} {O : blake3.Tables} {known : List blake3.Query} {c : Prop}
    [Decidable c] {step step' : Beep.Step α} {s s' : Exchange} {a : α}
    (h : Stepped O known (if c then step else step') s a s') :
    (c ∧ Stepped O known step s a s') ∨ (¬c ∧ Stepped O known step' s a s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact .inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact .inr ⟨hc, h⟩

/-- Writing a state leaves that state. -/
theorem result_set (O : blake3.Tables) (s x : Exchange) :
    (set x : Beep.Step PUnit).result O s = .ok (⟨⟩, x) := rfl

/-- Changing the state leaves the changed state. -/
theorem result_modify (O : blake3.Tables) (f : Exchange → Exchange) (s : Exchange) :
    (modify f : Beep.Step PUnit).result O s = .ok (⟨⟩, f s) := rfl

/-! ## A transcript that grows -/

/-- **The transcript grew**: that of `s'` is that of `s` with more entries, each shorter than
`2 ^ 64` bytes. -/
def Grown (s s' : Exchange) : Prop :=
  ∃ entries : List Transcript.Entry,
    s'.transcript = ⟨s.transcript.context, s.transcript.history ++ entries⟩
      ∧ ∀ x ∈ entries, x.payload.length < 2 ^ 64

/-- A transcript that did not change grew by nothing. -/
theorem Grown.of_eq {s s' : Exchange} (h : s'.transcript = s.transcript) : Grown s s' :=
  ⟨[], by rw [h, List.append_nil], fun _ hx => by cases hx⟩

/-- Growing twice is growing. -/
theorem Grown.trans {s s' s'' : Exchange} (h : Grown s s') (h' : Grown s' s'') :
    Grown s s'' := by
  obtain ⟨entries, hs, hshort⟩ := h
  obtain ⟨entries', hs', hshort'⟩ := h'
  refine ⟨entries ++ entries', ?_, fun x hx => ?_⟩
  · rw [hs', hs, List.append_assoc]
  · rcases List.mem_append.mp hx with hx | hx
    · exact hshort x hx
    · exact hshort' x hx

/-- A transcript that grew from a valid one is valid. -/
theorem Grown.valid {s s' : Exchange} (h : Grown s s') (hs : s.transcript.Valid) :
    s'.transcript.Valid := by
  obtain ⟨entries, hs', hshort⟩ := h
  rw [hs']
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · exact hshort x hx

/-- A transcript that grew has the same context. -/
theorem Grown.context {s s' : Exchange} (h : Grown s s') :
    s'.transcript.context = s.transcript.context := by
  obtain ⟨entries, hs', -⟩ := h
  rw [hs']

/-- The history of a transcript that grew, from a history that is given. -/
theorem Grown.history {s s' : Exchange} (h : Grown s s') {before : List Transcript.Entry}
    {trail : List Transcript.Entry} (hs : s.transcript.history = before ++ trail) :
    ∃ more, s'.transcript.history = before ++ (trail ++ more) := by
  obtain ⟨entries, hs', -⟩ := h
  exact ⟨entries, by rw [hs', hs, List.append_assoc]⟩

/-! ## Samples -/

/-- The transcript after samples is the transcript with more entries, each of 16 bytes. -/
theorem afterBlock_eq (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    ∃ entries : List Transcript.Entry,
      afterBlock O t count = ⟨t.context, t.history ++ entries⟩
        ∧ ∀ x ∈ entries, x.payload.length < 2 ^ 64
  | 0, t => ⟨[], by rw [List.append_nil]; rfl, fun _ hx => by cases hx⟩
  | count + 1, t => by
    obtain ⟨entries, heq, hshort⟩ := afterBlock_eq O count ((t.sample 16).runTables O).2
    refine ⟨.sampled ((t.sample 16).runTables O).1.toList :: entries, ?_, fun x hx => ?_⟩
    · change afterBlock O ((t.sample 16).runTables O).2 count = _
      rw [heq]
      change (⟨t.context, (t.history ++ [_]) ++ entries⟩ : Transcript) = _
      rw [List.append_assoc]
      rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · change ((t.sample 16).runTables O).1.toList.length < 2 ^ 64
        rw [Vector.length_toList]
        norm_num
      · exact hshort x hx

/-- **Sampling `count` elements** gives the block of the answers, and leaves the transcript
after the samples. -/
theorem result_points (O : blake3.Tables) : ∀ (count : ℕ) (e : Exchange),
    (points count).result O e
      = .ok (blockOf O e.transcript count,
        { e with transcript := afterBlock O e.transcript count })
  | 0, e => rfl
  | count + 1, e => by
    have hstep : (points (count + 1)).result O e
        = ((points count >>= fun rest =>
            (Pure.pure (fieldOfBlock (O .transcript (e.transcript.sampleQuery 16)) :: rest) :
              Beep.Step (List F128))).result O
            { e with transcript := ((e.transcript.sample 16).runTables O).2 }) := rfl
    rw [hstep, Step.result_bind, result_points O count]
    rfl

/-- **Sampling `count` elements asks the queries of the block.** -/
theorem asked_points (O : blake3.Tables) : ∀ (count : ℕ) (e : Exchange),
    Hinoki.Step.asked (points count) O e = blockQueries O e.transcript count
  | 0, e => rfl
  | count + 1, e => by
    have hstep : Hinoki.Step.asked (points (count + 1)) O e
        = ⟨.transcript, e.transcript.sampleQuery 16⟩
          :: Hinoki.Step.asked (points count >>= fun rest =>
            (Pure.pure (fieldOfBlock (O .transcript (e.transcript.sampleQuery 16)) :: rest) :
              Beep.Step (List F128))) O
            { e with transcript := ((e.transcript.sample 16).runTables O).2 } := rfl
    rw [hstep, Hinoki.Step.asked_bind, asked_points O count, result_points]
    exact congrArg (List.cons _) (List.append_nil _)

/-- Sampling grows the transcript. -/
theorem grown_points {O : blake3.Tables} {count : ℕ} {s s' : Exchange} {a : List F128}
    (h : (points count).result O s = .ok (a, s')) : Grown s s' := by
  rw [result_points, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨entries, heq, hshort⟩ := afterBlock_eq O count s.transcript
  exact ⟨entries, by rw [← h.2]; exact heq, hshort⟩

/-- **A block of a run with no proof of work.** -/
theorem sampled_of_stepped {O : blake3.Tables} {known : List blake3.Query} {count : ℕ}
    {s s' : Exchange} {block : List F128} (h : Stepped O known (points count) s block s') :
    Sampled O known count s.transcript block := by
  have hresult := h.result
  rw [result_points, Except.ok.injEq, Prod.mk.injEq] at hresult
  exact ⟨fun x hx => h.queries x (by rw [asked_points]; exact hx), hresult.1⟩

/-! ## A proof of work -/

/-- **An accepted proof of work**: the transcript absorbed a nonce, and the digest of the
transcript before and the work for the nonce were asked, and the work passed. -/
theorem walk_work {O : blake3.Tables} {known : List blake3.Query} {bits : ℕ} {s s' : Exchange}
    {a : PUnit} (h : Stepped O known (work bits) s a s') :
    ∃ nonce : UInt64, s'.transcript = afterWork s.transcript nonce
      ∧ (⟨.transcript, s.transcript.digestQuery⟩ : blake3.Query) ∈ known
      ∧ (⟨.transcript, Transcript.workQuery (O .transcript s.transcript.digestQuery) bits
        nonce⟩ : blake3.Query) ∈ known
      ∧ bits ≤ Transcript.leadingZeros 8
        (O .transcript (Transcript.workQuery (O .transcript s.transcript.digestQuery) bits
          nonce)) := by
  unfold work at h
  obtain ⟨current, state, hget, h⟩ := h.bind
  have hcurrent := hget.result
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hcurrent
  obtain ⟨rfl, rfl⟩ := hcurrent
  cases hread : readBytes 8 s.bytes with
  | none =>
    rw [hread] at h
    exact absurd h.result (by rw [result_refuseFor]; simp)
  | some pair =>
    obtain ⟨nonce, rest⟩ := pair
    rw [hread] at h
    obtain ⟨checked, state, hcheck, h⟩ := h.bind
    have hchecked := hcheck.result
    rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hchecked
    obtain ⟨hchecked, rfl⟩ := hchecked
    cases checked with
    | none => exact absurd h.result (by simp [Step.result])
    | some checked =>
      have hset := h.result
      rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      obtain ⟨habsorb, -, hpass⟩ := Transcript.of_checkWork hchecked
      refine ⟨UInt64.ofNat (ofListLE nonce), by rw [← hset.2, habsorb]; rfl, ?_, ?_, hpass⟩
      · exact hcheck.queries _ (by rw [Beep.Join.asked_lift]; exact List.mem_cons_self)
      · exact hcheck.queries _ (by
          rw [Beep.Join.asked_lift]
          exact List.mem_cons_of_mem _ List.mem_cons_self)

/-- A proof of work grows the transcript. -/
theorem grown_work {O : blake3.Tables} {bits : ℕ} {s s' : Exchange} {a : PUnit}
    (h : (work bits).result O s = .ok (a, s')) : Grown s s' := by
  obtain ⟨nonce, hs', -⟩ := walk_work (Stepped.of_result h)
  refine ⟨[.absorbed (encodeU64 nonce.toNat)], by rw [hs']; rfl, fun x hx => ?_⟩
  rw [List.mem_singleton.mp hx]
  change (encodeU64 nonce.toNat).length < 2 ^ 64
  rw [length_encodeU64]
  norm_num

/-- **A block of a run behind its proof of work.** -/
theorem worked_of_stepped {O : blake3.Tables} {known : List blake3.Query} {bits count : ℕ}
    {s worked s' : Exchange} {a : PUnit} {block : List F128}
    (hwork : Stepped O known (work bits) s a worked)
    (hblock : Stepped O known (points count) worked block s') :
    ∃ nonce, Worked O known bits count s.transcript nonce block := by
  obtain ⟨nonce, hworked, hdigest, hasked, hpass⟩ := walk_work hwork
  have hsampled := sampled_of_stepped hblock
  rw [hworked] at hsampled
  exact ⟨nonce, hdigest, hasked, hpass, hsampled.queries, hsampled.block_eq⟩

/-! ## Messages -/

/-- **Messages that were read**: the transcript absorbed each, they are as many as were asked
for, and each has the width that was asked for. -/
theorem walk_pieces {O : blake3.Tables} {width count : ℕ} {s s' : Exchange}
    {read : List (List UInt8)} (h : (pieces width count).result O s = .ok (read, s')) :
    s'.transcript = s.transcript.absorbAll read ∧ read.length = count
      ∧ ∀ piece ∈ read, piece.length = width := by
  have hshape := Beep.of_pieces h
  unfold pieces at h
  obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  cases hread : readBytes (count * width) s.bytes with
  | none =>
    rw [hread, result_refuseFor] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨bytes, rest⟩ := pair
    rw [hread] at h
    obtain ⟨done, state, hset, h⟩ := Step.of_result_bind h
    rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    refine ⟨?_, hshape⟩
    rw [← h.2, ← hset.2, ← h.1]

/-- Reading messages of a width below `2 ^ 64` grows the transcript. -/
theorem grown_pieces {O : blake3.Tables} {width count : ℕ} (hwidth : width < 2 ^ 64)
    {s s' : Exchange} {read : List (List UInt8)}
    (h : (pieces width count).result O s = .ok (read, s')) : Grown s s' := by
  obtain ⟨hs', -, hpieces⟩ := walk_pieces h
  refine ⟨read.map .absorbed, by rw [hs']; rfl, fun x hx => ?_⟩
  obtain ⟨piece, hpiece, rfl⟩ := List.mem_map.mp hx
  change piece.length < 2 ^ 64
  rw [hpieces piece hpiece]
  exact hwidth

/-- Reading field elements grows the transcript. -/
theorem grown_fields {O : blake3.Tables} {count : ℕ} {s s' : Exchange} {values : List F128}
    (h : (fields count).result O s = .ok (values, s')) : Grown s s' := by
  unfold fields at h
  obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact grown_pieces (by norm_num) hread

/-- Reading hashes grows the transcript. -/
theorem grown_hashes {O : blake3.Tables} {count : ℕ} {s s' : Exchange} {digests : List Digest}
    (h : (hashes count).result O s = .ok (digests, s')) : Grown s s' := by
  unfold hashes at h
  obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact grown_pieces (by norm_num) hread

/-- After hashes were read, with one at least, the transcript ends with a message. -/
theorem startsBlock_of_hashes {O : blake3.Tables} {count : ℕ} (hcount : 0 < count)
    {s s' : Exchange} {digests : List Digest}
    (h : (hashes count).result O s = .ok (digests, s')) : StartsBlock s'.transcript := by
  unfold hashes at h
  obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hs', hlength, -⟩ := walk_pieces hread
  rw [← h.2, hs']
  intro output hlast
  obtain ⟨front, piece, rfl⟩ : ∃ front piece, read = front ++ [piece] := by
    refine ⟨read.dropLast, read.getLast (by rintro rfl; simp at hlength; omega), ?_⟩
    rw [List.dropLast_append_getLast]
  simp [Transcript.absorbAll] at hlast

/-! ## The folds -/

/-- A fold grows the transcript. -/
theorem grown_fold {O : blake3.Tables} {foldWork batchWork samples : ℕ} {first : Bool}
    {s s' : Exchange} {f : Fold}
    (h : (fold foldWork batchWork samples first).result O s = .ok (f, s')) : Grown s s' := by
  unfold fold at h
  obtain ⟨deep, s₁, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨evaluations, s₂, h₂, h⟩ := Step.of_result_bind h
  obtain ⟨polynomial, s₃, h₃, h⟩ := Step.of_result_bind h
  obtain ⟨worked, s₄, h₄, h⟩ := Step.of_result_bind h
  obtain ⟨challenge, s₅, h₅, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · obtain ⟨worked', s₆, h₆, h⟩ := Step.of_result_bind h
    obtain ⟨batch, s₇, h₇, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact (grown_points h₁).trans ((grown_fields h₂).trans ((grown_fields h₃).trans
      ((grown_work h₄).trans ((grown_points h₅).trans ((grown_work h₆).trans
        (grown_points h₇))))))

/-- The folds of a level grow the transcript. -/
theorem grown_folds {O : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {s s' : Exchange} {fs : List Fold},
      (folds foldWork batchWork samples first).result O s = .ok (fs, s') → Grown s s'
  | [], _, s, s', fs, h => by
    rw [folds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact Grown.of_eq (by rw [h.2])
  | samples :: rest, first, s, s', fs, h => by
    rw [folds] at h
    obtain ⟨head, s₁, h₁, h⟩ := Step.of_result_bind h
    obtain ⟨tail, s₂, h₂, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact (grown_fold h₁).trans (grown_folds h₂)

end PQZcash.Hinoki.Composition.Opening

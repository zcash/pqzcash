module

public import PQZcash.Hinoki.Capture.Replay

@[expose] public section

/-!
# What a replay establishes

`TranscriptCapture.replays` is one check of a whole transcript, and a fixture proves it by running
it. The lemmas here take it apart, so that a statement about one point of a run follows from the
replay of the run and needs no run of its own.

`TranscriptCapture.replay_eq` says that the loop of the replay is a recursion on the events,
`Cursor.replayFrom`. So the replay of a transcript is a replay of its first events and then of
the rest (`Cursor.replayFrom_append`), and there is a cursor at each event.

Every event only adds to the model's transcript (`Cursor.history_of_step`), and the transcript at
the end has the stream as its bytes. So at every event the bytes of the model's transcript are
the first bytes of the stream (`TranscriptCapture.step_of_replays`).

`Cursor.of_step_circuitWork` says what the replay checks at the proof of work of the circuit
transcript, and `Cursor.replayFrom_absorbs` how many bytes the messages before it take.
`PQZcash/Hinoki/Capture/Verifier.lean` uses them to show that the start of the verifier agrees
with a run that replays.
-/

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Capture

/-! ## The loop, by recursion on the events -/

/-- Replay events one after another from a cursor. The flag says whether the transcript goes on:
a proof of work that the Rust rejected ends it, and an event after that fails the replay. This is
the loop of `TranscriptCapture.replay`. -/
def Cursor.replayFrom (O : blake3.Tables) : Cursor → Bool → List Event → Option (Cursor × Bool)
  | cursor, goesOn, [] => some (cursor, goesOn)
  | cursor, goesOn, event :: events =>
    if goesOn then
      (cursor.step O event).bind fun stepped =>
        Cursor.replayFrom O stepped.cursor stepped.goesOn events
    else none

/-- The replay of a transcript is `Cursor.replayFrom` on its events, from an empty transcript. -/
theorem TranscriptCapture.replay_eq (O : blake3.Tables) (t : TranscriptCapture) :
    t.replay O = (context? t.domain).bind fun context =>
      (Cursor.replayFrom O ⟨Transcript.new context, unhex t.stream, 0, unhex t.stream⟩ true
        t.events).map (·.1) := by
  unfold TranscriptCapture.replay
  have hloop : ∀ (events : List Event) (cursor : Cursor) (goesOn : Bool),
      (forIn events (cursor, goesOn) fun event (s : Cursor × Bool) =>
        if s.2 = false then none
        else (Cursor.step O s.1 event).bind fun stepped =>
          some (ForInStep.yield (stepped.cursor, stepped.goesOn)))
        = Cursor.replayFrom O cursor goesOn events := by
    intro events
    induction events with
    | nil => intro cursor goesOn; rfl
    | cons event events ih =>
      intro cursor goesOn
      rw [List.forIn_cons]
      cases goesOn with
      | false => simp [Cursor.replayFrom]
      | true =>
        cases hstep : Cursor.step O cursor event with
        | none => simp [Cursor.replayFrom, hstep]
        | some stepped => simp [Cursor.replayFrom, hstep, ih]
  simp [hloop, Option.map_eq_bind]

/-- Replaying events and then more events is replaying them all. -/
theorem Cursor.replayFrom_append (O : blake3.Tables) (first rest : List Event) (cursor : Cursor)
    (goesOn : Bool) :
    Cursor.replayFrom O cursor goesOn (first ++ rest)
      = (Cursor.replayFrom O cursor goesOn first).bind fun state =>
        Cursor.replayFrom O state.1 state.2 rest := by
  induction first generalizing cursor goesOn with
  | nil => rfl
  | cons event first ih =>
    cases goesOn with
    | false => rfl
    | true =>
      cases hstep : Cursor.step O cursor event with
      | none => simp [Cursor.replayFrom, hstep]
      | some stepped => simp [Cursor.replayFrom, hstep, ih]

/-! ## The messages before the first call of another kind -/

/-- The bytes of the stream that an event which absorbs takes: its messages with their frames. -/
def Event.absorbedBytes : Event → ℕ
  | .absorb len => len + 9
  | .absorbs len count => count * (len + 9)
  | _ => 0

/-- The events before the first one that does not absorb are the ones that `absorbedFirst`
counts. -/
theorem takeWhile_isAbsorb_append {first rest : List Event} {event : Event}
    (hfirst : ∀ e ∈ first, e.isAbsorb = true) (hevent : event.isAbsorb = false) :
    (first ++ event :: rest).takeWhile (·.isAbsorb) = first := by
  induction first with
  | nil => simp [hevent]
  | cons e first ih =>
    have he : e.isAbsorb = true := hfirst e List.mem_cons_self
    rw [List.cons_append, List.takeWhile_cons, he]
    simp only [↓reduceIte]
    rw [ih fun a ha => hfirst a (List.mem_cons_of_mem e ha)]

/-- A count that every event raises by its bytes is raised by their sum. -/
theorem bytes_foldl {count : AbsorbedFirst → Event → AbsorbedFirst}
    (hcount : ∀ absorbed event,
      (count absorbed event).bytes = absorbed.bytes + event.absorbedBytes)
    (events : List Event) (start : AbsorbedFirst) :
    (events.foldl count start).bytes = start.bytes + (events.map Event.absorbedBytes).sum := by
  induction events generalizing start with
  | nil => simp
  | cons event events ih =>
    rw [List.foldl_cons, ih, hcount, List.map_cons, List.sum_cons]
    omega

/-- The bytes that `absorbedFirst` counts are those of the events before the first one that does
not absorb. -/
theorem TranscriptCapture.bytes_absorbedFirst {t : TranscriptCapture} {first rest : List Event}
    {event : Event} (hevents : t.events = first ++ event :: rest)
    (hfirst : ∀ e ∈ first, e.isAbsorb = true) (hevent : event.isAbsorb = false) :
    t.absorbedFirst.bytes = (first.map Event.absorbedBytes).sum := by
  unfold TranscriptCapture.absorbedFirst
  rw [hevents, takeWhile_isAbsorb_append hfirst hevent]
  refine (bytes_foldl ?_ first _).trans (by simp)
  intro absorbed event
  cases event <;> simp [Event.absorbedBytes]

/-- A message that is replayed moves the cursor by its bytes, and the transcript goes on. -/
theorem Cursor.of_step_isAbsorb {O : blake3.Tables} {c : Cursor} {event : Event} {stepped : Stepped}
    (hevent : event.isAbsorb = true) (h : c.step O event = some stepped) :
    stepped.goesOn = true ∧ stepped.cursor.hashed = c.hashed + event.absorbedBytes := by
  cases event with
  | absorb len =>
    simp only [Cursor.step, Cursor.absorb, Cursor.advance, Option.bind_eq_bind,
      Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨cursor, ⟨_, _, _, _, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | absorbs len count =>
    simp only [Cursor.step, Cursor.absorbs, Cursor.advance, Option.bind_eq_bind,
      Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨cursor, ⟨_, _, _, _, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | sample len => simp [Event.isAbsorb] at hevent
  | work bits nonce input hash accepted => simp [Event.isAbsorb] at hevent
  | circuitWork nonce input hash accepted => simp [Event.isAbsorb] at hevent

/-- Messages that are replayed move the cursor by their bytes, and the transcript goes on. -/
theorem Cursor.replayFrom_absorbs {O : blake3.Tables} {events : List Event} {c final : Cursor}
    {goesOn : Bool} (hevents : ∀ e ∈ events, e.isAbsorb = true)
    (h : Cursor.replayFrom O c true events = some (final, goesOn)) :
    goesOn = true ∧ final.hashed = c.hashed + (events.map Event.absorbedBytes).sum := by
  induction events generalizing c with
  | nil =>
    rw [Cursor.replayFrom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons event events ih =>
    simp only [Cursor.replayFrom, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨stepped, hstep, hrest⟩ := h
    obtain ⟨hgoesOn, hhashed⟩ :=
      Cursor.of_step_isAbsorb (hevents event List.mem_cons_self) hstep
    rw [hgoesOn] at hrest
    obtain ⟨hfinal, hsum⟩ := ih (fun e he => hevents e (List.mem_cons_of_mem event he)) hrest
    refine ⟨hfinal, ?_⟩
    rw [hsum, hhashed, List.map_cons, List.sum_cons]
    omega

/-! ## What an event adds -/

/-- A cursor that is moved on has the transcript that it was given, and the same stream. -/
theorem Cursor.of_advance {c moved : Cursor} {n : ℕ} {transcript : Transcript}
    (h : c.advance n transcript = some moved) :
    moved.transcript = transcript ∧ moved.stream = c.stream := by
  simp only [Cursor.advance, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- **Every event only adds to the model's transcript.** After a replayed event the transcript has
the same context and the same steps as before, with the steps of the event after them. The stream
of the cursor does not change. -/
theorem Cursor.history_of_step {O : blake3.Tables} {c : Cursor} {event : Event} {stepped : Stepped}
    (h : c.step O event = some stepped) :
    stepped.cursor.stream = c.stream
      ∧ stepped.cursor.transcript.context = c.transcript.context
      ∧ ∃ added, stepped.cursor.transcript.history = c.transcript.history ++ added := by
  cases event with
  | absorb len =>
    simp only [Cursor.step, Cursor.absorb, Option.bind_eq_bind, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at h
    obtain ⟨moved, ⟨_, _, hmoved⟩, rfl⟩ := h
    obtain ⟨htranscript, hstream⟩ := Cursor.of_advance hmoved
    exact ⟨hstream, by rw [Cursor.continues, htranscript]; rfl,
      ⟨_, by rw [Cursor.continues, htranscript]; rfl⟩⟩
  | absorbs len count =>
    simp only [Cursor.step, Cursor.absorbs, Option.bind_eq_bind, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at h
    obtain ⟨moved, ⟨_, _, hmoved⟩, rfl⟩ := h
    obtain ⟨htranscript, hstream⟩ := Cursor.of_advance hmoved
    exact ⟨hstream, by rw [Cursor.continues, htranscript]; rfl,
      ⟨_, by rw [Cursor.continues, htranscript]; rfl⟩⟩
  | sample len =>
    simp only [Cursor.step] at h
    split at h
    · split at h
      · split at h
        · rw [Option.map_eq_some_iff] at h
          obtain ⟨moved, hmoved, rfl⟩ := h
          obtain ⟨htranscript, hstream⟩ := Cursor.of_advance hmoved
          exact ⟨hstream, by rw [Cursor.continues, htranscript]; rfl,
            ⟨_, by rw [Cursor.continues, htranscript, Transcript.history_sample]⟩⟩
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | work bits nonce input hash accepted =>
    simp only [Cursor.step] at h
    split at h
    · split at h
      · cases hrun : (c.transcript.checkWork bits (UInt64.ofNat nonce)).runTables O with
        | none =>
          rw [hrun] at h
          cases accepted with
          | true => exact absurd h (by simp)
          | false =>
            simp only [Option.some.injEq] at h
            subst h
            exact ⟨rfl, rfl, ⟨[], by rw [Cursor.ends, List.append_nil]⟩⟩
        | some transcript =>
          rw [hrun] at h
          cases accepted with
          | false => exact absurd h (by simp)
          | true =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨moved, hmoved, rfl⟩ := h
            obtain ⟨htranscript, hstream⟩ := Cursor.of_advance hmoved
            obtain ⟨hwork, -⟩ := Transcript.of_checkWork hrun
            exact ⟨hstream, by rw [Cursor.continues, htranscript, hwork]; rfl,
              ⟨_, by rw [Cursor.continues, htranscript, hwork, Transcript.history_absorb]⟩⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | circuitWork nonce input hash accepted =>
    simp only [Cursor.step] at h
    split at h
    · split at h
      · cases hrun : (c.transcript.checkCircuitWork (UInt64.ofNat nonce)).runTables O with
        | none =>
          rw [hrun] at h
          cases accepted with
          | true => exact absurd h (by simp)
          | false =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨moved, hmoved, rfl⟩ := h
            obtain ⟨htranscript, hstream⟩ := Cursor.of_advance hmoved
            exact ⟨hstream, by rw [Cursor.ends, htranscript]; rfl,
              ⟨_, by rw [Cursor.ends, htranscript, Transcript.history_sample]⟩⟩
        | some transcript =>
          rw [hrun] at h
          cases accepted with
          | false => exact absurd h (by simp)
          | true =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨moved, hmoved, rfl⟩ := h
            obtain ⟨htranscript, hstream⟩ := Cursor.of_advance hmoved
            obtain ⟨hwork, -⟩ := Transcript.of_checkCircuitWork hrun
            exact ⟨hstream, by rw [Cursor.continues, htranscript, hwork]; rfl,
              ⟨_, by
                rw [Cursor.continues, htranscript, hwork, Transcript.history_absorb,
                  Transcript.history_sample, List.append_assoc]⟩⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- Replayed events only add to the model's transcript, and leave the stream of the cursor. -/
theorem Cursor.history_of_replayFrom {O : blake3.Tables} {events : List Event} {c final : Cursor}
    {goesOn goesOn' : Bool} (h : Cursor.replayFrom O c goesOn events = some (final, goesOn')) :
    final.stream = c.stream
      ∧ final.transcript.context = c.transcript.context
      ∧ ∃ added, final.transcript.history = c.transcript.history ++ added := by
  induction events generalizing c goesOn with
  | nil =>
    rw [Cursor.replayFrom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl, ⟨[], (List.append_nil _).symm⟩⟩
  | cons event events ih =>
    cases goesOn with
    | false => exact absurd h (by simp [Cursor.replayFrom])
    | true =>
      simp only [Cursor.replayFrom, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨stepped, hstep, hrest⟩ := h
      obtain ⟨hstream, hcontext, added, hadded⟩ := Cursor.history_of_step hstep
      obtain ⟨hstream', hcontext', added', hadded'⟩ := ih hrest
      exact ⟨hstream'.trans hstream, hcontext'.trans hcontext,
        ⟨added ++ added', by rw [hadded', hadded, List.append_assoc]⟩⟩

/-! ## The proof of work of the circuit transcript -/

/-- **What the replay checks at the proof of work of the circuit transcript.** The nonce is an
integer of 8 bytes. What the model hashes for the sample of the seed is the stream up to there
and the frame of the sample. The work hash takes the input that the capture records. The model
decides as the capture records. And the transcript after the event is the one that an accepted
check leaves, or the one after the sample if the check refuses. -/
theorem Cursor.of_step_circuitWork {O : blake3.Tables} {c : Cursor} {nonce : ℕ}
    {input hash : String} {accepted : Bool} {stepped : Stepped}
    (h : c.step O (.circuitWork nonce input hash accepted) = some stepped) :
    nonce < 2 ^ 64
      ∧ (c.transcript.sampleQuery 32).2.length = c.hashed + 9
      ∧ (c.transcript.sampleQuery 32).2 <+: c.stream
      ∧ unhex? input = some (Transcript.circuitWorkQuery
          ((c.transcript.sample 32).runTables O).1 (UInt64.ofNat nonce)).2
      ∧ ((c.transcript.checkCircuitWork (UInt64.ofNat nonce)).runTables O).isSome = accepted
      ∧ stepped.cursor.transcript
        = ((c.transcript.checkCircuitWork (UInt64.ofNat nonce)).runTables O).getD
          ((c.transcript.sample 32).runTables O).2 := by
  simp only [Cursor.step, Transcript.queries_checkCircuitWork] at h
  split at h
  · rename_i hchecks
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchecks
    obtain ⟨⟨hnonce, hprefix⟩, hinput⟩ := hchecks
    have hstream : (c.transcript.sampleQuery 32).2.length = c.hashed + 9
        ∧ (c.transcript.sampleQuery 32).2 <+: c.stream := by
      simpa [Cursor.hashesPrefix, hashed?, Transcript.sampleQuery, List.isPrefixOf_iff_prefix]
        using hprefix
    have hasked : unhex? input = some (Transcript.circuitWorkQuery
        ((c.transcript.sample 32).runTables O).1 (UInt64.ofNat nonce)).2 := by
      simp only [hashesInput, hashed?, Transcript.circuitWorkQuery, ↓reduceIte, beq_iff_eq]
        at hinput
      exact hinput.symm
    refine ⟨hnonce, hstream.1, hstream.2, hasked, ?_⟩
    cases hrun : (c.transcript.checkCircuitWork (UInt64.ofNat nonce)).runTables O with
    | none =>
      rw [hrun] at h
      cases accepted with
      | true => exact absurd h (by simp)
      | false =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨moved, hmoved, rfl⟩ := h
        exact ⟨rfl, (Cursor.of_advance hmoved).1⟩
    | some transcript =>
      rw [hrun] at h
      cases accepted with
      | false => exact absurd h (by simp)
      | true =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨moved, hmoved, rfl⟩ := h
        exact ⟨rfl, (Cursor.of_advance hmoved).1⟩
  · exact absurd h (by simp)

/-- **What a replay gives at one event.** If a transcript replays, then at each of its events
there is the cursor that the events before it leave, the transcript still goes on there, the
event is replayed from that cursor, and the bytes of the model's transcript after the event are
the first bytes of the stream. -/
theorem TranscriptCapture.step_of_replays {O : blake3.Tables} {t : TranscriptCapture}
    (h : t.replays O = true) {context : Context} (hcontext : context? t.domain = some context)
    {first rest : List Event} {event : Event} (hevents : t.events = first ++ event :: rest) :
    ∃ (c : Cursor) (stepped : Stepped),
      Cursor.replayFrom O ⟨Transcript.new context, unhex t.stream, 0, unhex t.stream⟩ true first
          = some (c, true)
        ∧ c.step O event = some stepped
        ∧ Transcript.encode stepped.cursor.transcript.history <+: unhex t.stream := by
  unfold TranscriptCapture.replays at h
  split at h
  · rename_i final hreplay
    rw [TranscriptCapture.replay_eq, hcontext, Option.bind_some, Option.map_eq_some_iff] at hreplay
    obtain ⟨⟨final', goesOn'⟩, hall, rfl⟩ := hreplay
    rw [hevents, Cursor.replayFrom_append, Option.bind_eq_some_iff] at hall
    obtain ⟨⟨c, goesOn⟩, hfirst, hrest⟩ := hall
    cases goesOn with
    | false => exact absurd hrest (by simp [Cursor.replayFrom])
    | true =>
      simp only [Cursor.replayFrom, ↓reduceIte, Option.bind_eq_some_iff] at hrest
      obtain ⟨stepped, hstep, hlast⟩ := hrest
      refine ⟨c, stepped, hfirst, hstep, ?_⟩
      obtain ⟨hstreamFirst, -, -⟩ := Cursor.history_of_replayFrom hfirst
      obtain ⟨hstreamStep, -, -⟩ := Cursor.history_of_step hstep
      obtain ⟨hstreamLast, -, added, hadded⟩ := Cursor.history_of_replayFrom hlast
      rw [Bool.and_eq_true, beq_iff_eq] at h
      have hbytes : Transcript.encode final'.transcript.history = unhex t.stream := by
        rw [h.2, hstreamLast, hstreamStep, hstreamFirst]
      rw [← hbytes, hadded]
      simp only [Transcript.encode, List.flatMap_append]
      exact List.prefix_append _ _
  · exact absurd h (by simp)

end Capture

end PQZcash.Hinoki

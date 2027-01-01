module

public import PQZcash.Hinoki.Encoding.Pallas
public import PQZcash.Hinoki.Encoding.RingSwitch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Recorded

@[expose] public section

/-!
# The opening's part of the opening stream is fixed by what its transcript absorbed

The seventh stage's exchange (`Beep.exchange`) reads what the ring switch left of the opening
stream. It absorbs what it reads as it reads it (`Beep.pieces`, the nonce of `Beep.work`), but
for the rows of the final level (`Beep.finalRows`): the stream holds each row without one lane,
and the transcript absorbs the whole row, with the lane reconstructed. So the stream is fixed by
what the transcript absorbed (`PQZcash/Hinoki/Encoding/Reads.lean`): the bytes of a final row are
its absorbed lanes but the left-out one.

* `reads_beepPieces`, `reads_beepWork`, `reads_beepPoints`, `reads_beepPositions`: the steps
  that read or sample. `reads_beepFinalRows`: the rows of the final level consumed their lanes
  but the left-out one (`finalConsumed`).
* `reads_beepQueries`, `reads_beepFolds`, `reads_beepExchange`: the queries of a level, with
  their Merkle check, the folds, and the whole exchange.
* `rest_eq_of_runExchange`: **two runs of the opening that accept, against the same oracles, for
  one policy and one claim, that use their streams up and leave the same transcript, were on the
  same stream.**

## What is proved, and what is not

Proved: the statements above, against any oracles that are the same for the two runs.
-/

namespace PQZcash.Hinoki.Encoding

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition (Frame Comparable)
open PQZcash.Hinoki.Composition.Opening (beepFrame agree_of_kept kept_work)
open Beep (Exchange)

/-- A step of the opening's exchange reads what its transcript records (`Reads`), with the
stream of the exchange. -/
abbrev BeepReads {α : Type} (step : Beep.Step α) : Prop := Reads beepFrame Exchange.bytes step

/-! ## Lists cut into pieces -/

/-- The absorbed bytes of messages absorbed one after another are the messages, in turn. -/
theorem absorbed_map_absorbed (messages : List (List UInt8)) :
    absorbed (messages.map .absorbed) = messages.flatten := by
  induction messages with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, show (Transcript.Entry.absorbed m :: ms.map .absorbed)
      = [.absorbed m] ++ ms.map .absorbed from rfl, absorbed_append, absorbed_absorbed, ih,
      List.flatten_cons]

/-- The pieces of a list of `count` pieces of `width`, one after another, are the list. -/
theorem flatten_cut {α : Type} {width : ℕ} :
    ∀ {count : ℕ} {list : List α}, list.length = count * width →
      (Beep.cut width count list).flatten = list
  | 0, list, h => by
    rw [Nat.zero_mul, List.length_eq_zero_iff] at h
    rw [h]
    rfl
  | count + 1, list, h => by
    rw [Beep.cut, List.flatten_cons,
      flatten_cut (by rw [List.length_drop, h, Nat.succ_mul, Nat.add_sub_cancel]),
      List.take_append_drop]

/-! ## The steps that read and sample -/

/-- **What an accepted read of messages consumed**: `count` pieces of `width`, which the
transcript absorbed, each as a message. -/
theorem of_beepPieces {O : blake3.Tables} {width count : ℕ} {e last : Exchange}
    {read : List (List UInt8)} (h : (Beep.pieces width count).result O e = .ok (read, last)) :
    ∃ bytes rest, e.bytes = bytes ++ rest ∧ bytes.length = count * width
      ∧ read = Beep.cut width count bytes
      ∧ last = { e with bytes := rest, transcript := e.transcript.absorbAll read } := by
  unfold Beep.pieces at h
  obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  cases hread : readBytes (count * width) e.bytes with
  | none =>
    rw [hread, Beep.result_refuseFor] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨bytes, rest⟩ := pair
    rw [hread] at h
    obtain ⟨done, state, hset, h⟩ := Step.of_result_bind h
    rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    refine ⟨bytes, rest, (eq_append_of_readBytes hread).1, (eq_append_of_readBytes hread).2,
      h.1.symm, ?_⟩
    rw [← h.2, ← hset.2, ← h.1]

/-- **A read of messages reads what the transcript records**: it consumes the messages that the
transcript absorbed, and returns a function of each. -/
theorem reads_beepPieces {α : Type} (width count : ℕ) (decode : List UInt8 → α) :
    BeepReads (Beep.pieces width count >>= fun read =>
      (Pure.pure (read.map decode) : Beep.Step (List α))) := by
  refine Reads.of_appended count (fun entries => entries.map fun e => decode e.payload)
    (fun _ entries => absorbed entries) ?_ (fun _ _ _ => rfl) ?_
  · intro O e a last h
    obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨bytes, rest, hbytes, hlength, rfl, rfl⟩ := of_beepPieces hread
    refine ⟨(Beep.cut width count bytes).map .absorbed, by rw [List.length_map, Beep.length_cut],
      ?_, ?_, ?_, ?_⟩
    · rw [← h.2]
      rfl
    · rw [← h.2]
      rfl
    · rw [← h.1, List.map_map]
      rfl
    · rw [absorbed_map_absorbed, flatten_cut hlength, hbytes, ← h.2]
  · intro O O' e e' a a' last last' hagree h h' htranscript
    obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
    obtain ⟨read', state', hread', h'⟩ := Step.of_result_bind h'
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h h'
    exact agree_of_kept hagree (h.2 ▸ Composition.Opening.kept_pieces hread)
      (h'.2 ▸ Composition.Opening.kept_pieces hread') htranscript

/-- Field elements read read what the transcript records. -/
theorem reads_beepFields (count : ℕ) : BeepReads (Beep.fields count) :=
  reads_beepPieces 16 count Bitz.fieldOfBytes

/-- Hashes read read what the transcript records. -/
theorem reads_beepHashes (count : ℕ) : BeepReads (Beep.hashes count) :=
  reads_beepPieces 32 count Beep.digestOf

/-- **What an accepted proof of work consumed**: the 8 bytes of the nonce, which the transcript
absorbed as they were. -/
theorem of_beepWork {O : blake3.Tables} {bits : ℕ} {e last : Exchange} {u : PUnit}
    (h : (Beep.work bits).result O e = .ok (u, last)) :
    ∃ nonce rest, e.bytes = nonce ++ rest ∧ nonce.length = 8 ∧ last.bytes = rest
      ∧ last.transcript
        = e.transcript.absorb (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat) := by
  unfold Beep.work at h
  obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  cases hread : readBytes 8 e.bytes with
  | none =>
    rw [hread, Beep.result_refuseFor] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨nonce, rest⟩ := pair
    rw [hread] at h
    obtain ⟨checked, state, hcheck, h⟩ := Step.of_result_bind h
    rw [Beep.result_lift, Except.ok.injEq, Prod.mk.injEq] at hcheck
    obtain ⟨hchecked, rfl⟩ := hcheck
    cases checked with
    | none => exact absurd h (by simp [Step.result])
    | some checked =>
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ht, -, -⟩ := Transcript.of_checkWork hchecked
      refine ⟨nonce, rest, (eq_append_of_readBytes hread).1, (eq_append_of_readBytes hread).2,
        by rw [← h.2], by rw [← h.2, ht]⟩

/-- **A proof of work reads what the transcript records**: it consumes the 8 bytes of the nonce
that the transcript absorbed. -/
theorem reads_beepWork (bits : ℕ) : BeepReads (Beep.work bits) := by
  refine Reads.of_appended 1 (fun _ => PUnit.unit) (fun _ entries => absorbed entries) ?_
    (fun _ _ _ => rfl) ?_
  · intro O e u last h
    obtain ⟨nonce, rest, hbytes, hlength, hrest, ht⟩ := of_beepWork h
    refine ⟨[.absorbed _], rfl,
      by change last.transcript.context = e.transcript.context; rw [ht]; rfl,
      by change last.transcript.history = e.transcript.history ++ _; rw [ht]; rfl, rfl, ?_⟩
    rw [absorbed_absorbed, Transcript.encodeU64_ofNat_ofListLE hlength, hbytes, hrest]
  · intro O O' e e' u u' last last' hagree h h' htranscript
    exact agree_of_kept hagree (kept_work h) (kept_work h') htranscript

/-- **A block of samples reads what the transcript records**: it consumes nothing. -/
theorem reads_beepPoints (count : ℕ) : BeepReads (Beep.points count) := by
  refine Reads.of_appended count
    (fun entries => entries.map fun e => Bitz.fieldOfBytes e.payload) (fun _ _ => []) ?_
    (fun _ _ _ => rfl) ?_
  · intro O s a last h
    rw [Composition.Opening.result_points, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨entries, hlength, heq, hblock⟩ :=
      Composition.Opening.afterBlock_entries O count s.transcript
    refine ⟨entries, hlength, ?_, ?_, by rw [← h.1, hblock], by rw [← h.2]; rfl⟩
    · change last.transcript.context = s.transcript.context
      rw [← h.2]
      change (Composition.afterBlock O s.transcript count).context = _
      rw [heq]
    · change last.transcript.history = s.transcript.history ++ entries
      rw [← h.2]
      change (Composition.afterBlock O s.transcript count).history = _
      rw [heq]
  · intro O O' s s' a a' last last' hagree h h' htranscript
    rw [Composition.Opening.result_points, Except.ok.injEq, Prod.mk.injEq] at h h'
    exact agree_of_kept hagree (by rw [← h.2]; exact ⟨rfl, rfl, rfl⟩)
      (by rw [← h'.2]; exact ⟨rfl, rfl, rfl⟩) htranscript

/-- Sample 16 bytes for a position (a turn of `Beep.positions`). -/
def samplePosition : Beep.Step (List UInt8) :=
  get >>= fun e =>
    (e.transcript.sample 16 : Blake3Comp _) >>= fun p =>
      set { e with transcript := p.2 } >>= fun _ => Pure.pure p.1.toList

/-- A sample for a position reads what the transcript records: it consumes nothing. -/
theorem reads_samplePosition : BeepReads samplePosition := by
  have hresult : ∀ (O : blake3.Tables) (e : Exchange), samplePosition.result O e
      = .ok (((e.transcript.sample 16).runTables O).1.toList,
        { e with transcript := ((e.transcript.sample 16).runTables O).2 }) := fun _ _ => rfl
  refine Reads.of_appended 1
    (fun entries => match entries with
      | [.sampled b] => b
      | _ => [])
    (fun _ _ => []) ?_ (fun _ _ _ => rfl) ?_
  · intro O e x last h
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨[.sampled ((e.transcript.sample 16).runTables O).1.toList], rfl, rfl, rfl, rfl, rfl⟩
  · intro O O' e e' x x' last last' hagree h h' htranscript
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    exact agree_of_kept hagree (by rw [← h.2]; exact ⟨rfl, rfl, rfl⟩)
      (by rw [← h'.2]; exact ⟨rfl, rfl, rfl⟩) htranscript

/-- A refusal for a reason never accepts. -/
theorem refuseFor_ne {α : Type} (reason : Beep.Reason) (O : blake3.Tables) (s : Exchange)
    (a : α) (last : Exchange) : (Beep.refuseFor reason : Beep.Step α).result O s ≠ .ok (a, last) :=
  fun h => by
    rw [Beep.result_refuseFor] at h
    exact absurd h (by simp)

/-- **The positions of a level read what the transcript records**: they are samples. -/
theorem reads_beepPositions (modulus count : ℕ) :
    ∀ (found : List ℕ) (attempts : ℕ), BeepReads (Beep.positions modulus count found attempts)
  | found, 0 => by
    rw [Beep.positions]
    split
    · exact Reads.pure _
    · exact Reads.of_never (refuseFor_ne _)
  | found, attempts + 1 => by
    rw [Beep.positions]
    split
    · exact Reads.pure _
    · refine Reads.congr (step' := samplePosition >>= fun bytes =>
        Beep.positions modulus count (Beep.insertPosition (ofListLE bytes % modulus) found)
          attempts) (fun O e => ?_)
        (Reads.bind reads_samplePosition fun _ => reads_beepPositions modulus count _ attempts)
      rw [Step.result_bind samplePosition]
      rfl

/-- **A change of the records reads what the transcript records**: it keeps the transcript and
the stream, and takes states that agree to states that agree. -/
theorem reads_beepModify (g : Exchange → Exchange)
    (htranscript : ∀ e, (g e).transcript = e.transcript) (hbytes : ∀ e, (g e).bytes = e.bytes)
    (hagree : ∀ e e', beepFrame.Agree e e' → beepFrame.Agree (g e) (g e')) :
    BeepReads (modify g : Beep.Step PUnit) := by
  have hresult : ∀ (O : blake3.Tables) (e : Exchange),
      (modify g : Beep.Step PUnit).result O e = .ok (⟨⟩, g e) := fun _ _ => rfl
  constructor
  · intro O e u last h
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    change (g e).transcript.context = _ ∧ _ <+: (g e).transcript.history
    rw [htranscript]
    exact ⟨rfl, List.prefix_refl _⟩
  · intro O e e' u u' last last' hstates h h' _
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2, ← h'.2]
    exact ⟨rfl, hagree e e' hstates, [], by rw [hbytes]; rfl, by rw [hbytes]; rfl⟩

/-- **The queries of a level read what the transcript records**, if the rows that they read
do: a proof of work, the positions, the rows, the siblings and the salts, and the Merkle check,
which is a computation with the oracles. -/
theorem reads_beepQueries (attempts queryWork : ℕ) (security : Beep.Security) (root : Digest)
    (foldPoint : List F128) (claim : F128) (rows : List ℕ → Beep.Step (List (List F128)))
    (hrows : ∀ indices, BeepReads (rows indices)) :
    BeepReads (Beep.queries attempts queryWork security root foldPoint claim rows) := by
  unfold Beep.queries
  refine Reads.bind (reads_beepWork _) fun _ =>
    Reads.bind (reads_beepPositions _ _ _ _) fun indices => Reads.bind ?_ fun _ =>
      Reads.bind (hrows indices) fun opened => Reads.bind (reads_beepHashes _) fun siblings =>
        Reads.bind (reads_beepHashes _) fun salts => Reads.bind (Reads.lift _) fun authentic =>
          Reads.bind ?_ fun _ => ?_
  · exact reads_beepModify _ (fun _ => rfl) (fun _ => rfl) fun e e' h =>
      ⟨h.1, by simp only [h.2.1], h.2.2.1, h.2.2.2⟩
  · exact reads_beepModify _ (fun _ => rfl) (fun _ => rfl) fun e e' h =>
      ⟨h.1, h.2.1, by simp only [h.2.2.1], h.2.2.2⟩
  · split
    · exact Reads.pure _
    · exact Reads.of_never (refuseFor_ne _)

/-! ## The rows of the final level -/

/-- **What the rows of the final level consumed, from what the transcript absorbed**: the
absorbed lanes, cut into `count` rows of `lanes`, each without the lane `omitted`, in 16 bytes
each. -/
def finalConsumed (lanes count omitted : ℕ) (entries : List Transcript.Entry) : List UInt8 :=
  ((Beep.cut lanes count (entries.map fun e => Bitz.fieldOfBytes e.payload)).map fun row =>
    ((row.eraseIdx omitted).map Bitz.fieldBytes).flatten).flatten

/-- A row with its left-out lane put back, without that lane, is the row that was sent. -/
theorem eraseIdx_reconstruct (mul : F128 → F128 → F128) (foldBasis : List F128) {omitted : ℕ}
    (expected : F128) {others : List F128} (h : omitted ≤ others.length) :
    (Beep.reconstruct mul foldBasis omitted expected others).eraseIdx omitted = others := by
  unfold Beep.reconstruct
  rw [List.eraseIdx_append_of_length_le (by rw [List.length_take]; omega),
    List.length_take, Nat.min_eq_left h, Nat.sub_self, List.eraseIdx_cons_zero,
    List.take_append_drop]

/-- A row with its left-out lane put back has one lane more than was sent. -/
theorem length_reconstruct (mul : F128 → F128 → F128) (foldBasis : List F128) {omitted : ℕ}
    (expected : F128) {others : List F128} (h : omitted ≤ others.length) :
    (Beep.reconstruct mul foldBasis omitted expected others).length = others.length + 1 := by
  unfold Beep.reconstruct
  rw [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left h]
  omega

/-- A map of rows that each come from one of two lists, by a function of the second only. -/
theorem map_zipWith_right {α β γ δ : Type} (f : α → β → γ) (g : γ → δ) (h : β → δ) :
    ∀ {as : List α} {bs : List β}, as.length = bs.length →
      (∀ a, ∀ b ∈ bs, g (f a b) = h b) → (List.zipWith f as bs).map g = bs.map h
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlength, hfg => by
    rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, hfg a b (List.mem_cons_self ..),
      map_zipWith_right f g h (Nat.succ.inj hlength)
        fun a b hb => hfg a b (List.mem_cons_of_mem _ hb)]

/-- A row of a list made from two lists comes from an entry of the second. -/
theorem exists_of_mem_zipWith {α β γ : Type} (f : α → β → γ) {x : γ} :
    ∀ {as : List α} {bs : List β}, x ∈ List.zipWith f as bs → ∃ a, ∃ b ∈ bs, x = f a b
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, List.mem_cons_self .., rfl⟩
    · obtain ⟨a', b', hb', rfl⟩ := exists_of_mem_zipWith f h
      exact ⟨a', b', List.mem_cons_of_mem _ hb', rfl⟩

/-- The bytes of rows, each one after another, are the bytes of all their entries. -/
theorem flatten_map_flatten {α β : Type} (f : α → List β) :
    ∀ rows : List (List α), (rows.map fun row => (row.map f).flatten).flatten
      = (rows.flatten.map f).flatten
  | [] => rfl
  | row :: rows => by
    rw [List.map_cons, List.flatten_cons, flatten_map_flatten f rows, List.flatten_cons,
      List.map_append, List.flatten_append]

/-- **What accepted rows of the final level consumed**: the lanes that were sent, 16 bytes
each, and the transcript absorbed the rows with the left-out lane put back. -/
theorem of_beepFinalRows {O : blake3.Tables} {mul : F128 → F128 → F128}
    {foldBasis expected : List F128} {e last : Exchange} {rows : List (List F128)}
    (h : (Beep.finalRows mul foldBasis expected).result O e = .ok (rows, last)) :
    ∃ omitted read rest, Beep.omittedLane foldBasis = some omitted
      ∧ e.bytes = read ++ rest ∧ read.length = expected.length * (foldBasis.length - 1) * 16
      ∧ rows = List.zipWith (Beep.reconstruct mul foldBasis omitted) expected
        (Beep.cut (foldBasis.length - 1) expected.length
          ((Beep.cut 16 (expected.length * (foldBasis.length - 1)) read).map Bitz.fieldOfBytes))
      ∧ last = { e with bytes := rest,
                        transcript := e.transcript.absorbAll (rows.flatten.map Bitz.fieldBytes) }
    := by
  unfold Beep.finalRows at h
  cases homitted : Beep.omittedLane foldBasis with
  | none =>
    rw [homitted, Beep.result_refuseFor] at h
    exact absurd h (by simp)
  | some omitted =>
    rw [homitted] at h
    obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
    rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    cases hread : readBytes (expected.length * (foldBasis.length - 1) * 16) e.bytes with
    | none =>
      rw [hread, Beep.result_refuseFor] at h
      exact absurd h (by simp)
    | some pair =>
      obtain ⟨read, rest⟩ := pair
      rw [hread] at h
      obtain ⟨done, state, hset, h⟩ := Step.of_result_bind h
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      refine ⟨omitted, read, rest, rfl, (eq_append_of_readBytes hread).1,
        (eq_append_of_readBytes hread).2, h.1.symm, ?_⟩
      rw [← h.2, ← hset.2, ← h.1]

/-- **The rows of the final level read what the transcript records**: they consumed the lanes
that the transcript absorbed, but the left-out one of each row. -/
theorem reads_beepFinalRows (mul : F128 → F128 → F128) (foldBasis expected : List F128) :
    BeepReads (Beep.finalRows mul foldBasis expected) := by
  refine Reads.of_appended (expected.length * foldBasis.length)
    (fun entries => Beep.cut foldBasis.length expected.length
      (entries.map fun e => Bitz.fieldOfBytes e.payload))
    (fun _ => finalConsumed foldBasis.length expected.length
      ((Beep.omittedLane foldBasis).getD 0)) ?_ (fun _ _ _ => rfl) ?_
  · intro O e rows last h
    obtain ⟨omitted, read, rest, homitted, hbytes, hlength, hrows, hlast⟩ := of_beepFinalRows h
    have hlt := (Beep.of_omittedLane homitted).1
    set sent := Beep.cut (foldBasis.length - 1) expected.length
      ((Beep.cut 16 (expected.length * (foldBasis.length - 1)) read).map Bitz.fieldOfBytes)
      with hsent
    have hchunks : ∀ chunk ∈ Beep.cut 16 (expected.length * (foldBasis.length - 1)) read,
        chunk.length = 16 := Beep.length_of_mem_cut (by rw [hlength])
    have hsentLength : sent.length = expected.length := Beep.length_cut _ _ _
    have hsentRows : ∀ others ∈ sent, others.length = foldBasis.length - 1 :=
      Beep.length_of_mem_cut (by rw [List.length_map, Beep.length_cut])
    have hrowsLength : rows.length = expected.length := by
      rw [hrows, List.length_zipWith, hsentLength, Nat.min_self]
    have hrowLanes : ∀ row ∈ rows, row.length = foldBasis.length := by
      intro row hrow
      rw [hrows] at hrow
      obtain ⟨a, b, hb, rfl⟩ := exists_of_mem_zipWith _ hrow
      rw [length_reconstruct _ _ _ (by rw [hsentRows b hb]; omega), hsentRows b hb]
      omega
    have hdecode : (rows.flatten.map Bitz.fieldBytes).map (fun m => Bitz.fieldOfBytes m)
        = rows.flatten := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id rows.flatten]
      exact List.map_congr_left fun x _ => Bitz.fieldOfBytes_fieldBytes x
    have hcut : Beep.cut foldBasis.length expected.length rows.flatten = rows := by
      rw [← hrowsLength]
      exact Beep.cut_flatten _ hrowLanes
    refine ⟨(rows.flatten.map Bitz.fieldBytes).map .absorbed, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, List.length_map, List.length_flatten, ← hrowsLength]
      have hmap : rows.map List.length = rows.map fun _ => foldBasis.length :=
        List.map_congr_left hrowLanes
      rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul]
    · rw [hlast]
      rfl
    · rw [hlast]
      rfl
    · rw [List.map_map]
      change rows = Beep.cut _ _ ((rows.flatten.map Bitz.fieldBytes).map
        fun m => Bitz.fieldOfBytes m)
      rw [hdecode, hcut]
    · rw [homitted, Option.getD_some, hlast, hbytes]
      congr 1
      unfold finalConsumed
      rw [List.map_map]
      change read = (List.map _ (Beep.cut _ _ ((rows.flatten.map Bitz.fieldBytes).map
        fun m => Bitz.fieldOfBytes m))).flatten
      have hid : (Beep.cut 16 (expected.length * (foldBasis.length - 1)) read).map
          (Bitz.fieldBytes ∘ Bitz.fieldOfBytes)
          = Beep.cut 16 (expected.length * (foldBasis.length - 1)) read := by
        conv_rhs => rw [← List.map_id (Beep.cut 16 _ read)]
        exact List.map_congr_left fun c hc => Bitz.fieldBytes_fieldOfBytes (hchunks c hc)
      rw [hdecode, hcut, hrows, map_zipWith_right _ _ (fun others => (others.map
        Bitz.fieldBytes).flatten) hsentLength.symm fun a others hothers => by
          rw [eraseIdx_reconstruct _ _ _ (by rw [hsentRows others hothers]; omega)],
        flatten_map_flatten, hsent, flatten_cut (by rw [List.length_map, Beep.length_cut]),
        List.map_map, hid, flatten_cut hlength]
  · intro O O' e e' a a' last last' hagree h h' htranscript
    obtain ⟨o, r, rest, -, -, -, -, hlast⟩ := of_beepFinalRows h
    obtain ⟨o', r', rest', -, -, -, -, hlast'⟩ := of_beepFinalRows h'
    exact agree_of_kept hagree (by rw [hlast]; exact ⟨rfl, rfl, rfl⟩)
      (by rw [hlast']; exact ⟨rfl, rfl, rfl⟩) htranscript

/-! ## The folds and the exchange -/

/-- A fold reads what the transcript records. -/
theorem reads_beepFold (foldWork batchWork samples : ℕ) (first : Bool) :
    BeepReads (Beep.fold foldWork batchWork samples first) := by
  unfold Beep.fold
  refine Reads.bind (reads_beepPoints _) fun _ => Reads.bind (reads_beepFields _) fun _ =>
    Reads.bind (reads_beepFields _) fun _ => Reads.bind (reads_beepWork _) fun _ =>
      Reads.bind (reads_beepPoints _) fun _ => ?_
  split
  · exact Reads.of_never (refuseFor_ne _)
  · exact Reads.bind (reads_beepWork _) fun _ => Reads.bind (reads_beepPoints _) fun _ =>
      Reads.pure _

/-- The folds of a level read what the transcript records. -/
theorem reads_beepFolds (foldWork batchWork : ℕ) :
    ∀ (samples : List ℕ) (first : Bool), BeepReads (Beep.folds foldWork batchWork samples first)
  | [], _ => by
    rw [Beep.folds]
    exact Reads.pure _
  | samples :: rest, first => by
    rw [Beep.folds]
    exact Reads.bind (reads_beepFold _ _ _ _) fun _ =>
      Reads.bind (reads_beepFolds foldWork batchWork rest false) fun _ => Reads.pure _

/-- **The opening's exchange reads what its transcript records**: two accepted runs against the
same oracles, from states that agree, whose histories at the end are comparable, consumed the
same stream. -/
theorem reads_beepExchange (mul : F128 → F128 → F128) (attempts : ℕ) (p : Beep.Policy)
    (first second : Beep.Security) (claim : RingSwitch.PackedClaim)
    (extended bindingPoints : List F128) :
    BeepReads (Beep.exchange mul attempts p first second claim extended bindingPoints) := by
  unfold Beep.exchange
  refine Reads.bind (reads_beepWork _) fun _ => Reads.bind (reads_beepPoints _) fun batch =>
    Reads.bind (reads_beepFolds _ _ _ _) fun firstFolds => Reads.bind (reads_beepHashes _)
      fun roots => Reads.bind (reads_beepPoints _) fun pinPoints =>
        Reads.bind (reads_beepFields _) fun pinClaims =>
          Reads.bind (reads_beepQueries _ _ _ _ _ _ _ fun _ =>
            Reads.bind (reads_beepFields _) fun _ => Reads.pure _) fun firstOpening =>
            Reads.bind (reads_beepWork _) fun _ => Reads.bind (reads_beepPoints _) fun join =>
              Reads.bind (reads_beepFolds _ _ _ _) fun secondFolds =>
                Reads.bind (reads_beepFields _) fun final => ?_
  dsimp only
  split
  · exact Reads.of_never (refuseFor_ne _)
  · exact Reads.bind (reads_beepQueries _ _ _ _ _ _ _ fun _ => reads_beepFinalRows _ _ _)
      fun _ => Reads.ended _ _ (refuseFor_ne _)

/-- **Two runs of the opening that absorb the same were on the same stream.** For one policy and
one packed claim, against the same oracles: if the opening accepts two streams, uses each up and
leaves the same transcript, the streams are the same. -/
theorem rest_eq_of_runExchange {O : blake3.Tables} {mul : F128 → F128 → F128}
    {mixer : Digest → ℕ → Block} {bounds : Beep.Bounds} {p : Beep.Policy}
    {first second : Beep.Security} {claim : RingSwitch.PackedClaim} {bytes bytes' : List UInt8}
    {output output' : Beep.Output}
    (h : (Beep.runExchange mul mixer bounds p first second claim bytes).runTables O = .ok output)
    (h' : (Beep.runExchange mul mixer bounds p first second claim bytes').runTables O
      = .ok output')
    (hused : output.exchange.bytes = []) (hused' : output'.exchange.bytes = [])
    (htranscript : output.exchange.transcript = output'.exchange.transcript) : bytes = bytes' := by
  rw [Beep.runTables_runExchange] at h h'
  split at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rename_i extended hextend
    rw [hextend] at h'
    dsimp only at h'
    split at h
    · rename_i messages last hresult
      split at h'
      · rename_i messages' last' hresult'
        rw [Except.ok.injEq] at h h'
        rw [← h, ← h'] at htranscript
        rw [← h] at hused
        rw [← h'] at hused'
        have hbytes := (reads_beepExchange mul bounds.samples p first second claim extended.toList
          ((Beep.bindingPoints p claim).runTables O).points).bytes_eq
          (by exact ⟨rfl, rfl, rfl, rfl⟩) hresult hresult'
          (congrArg Transcript.history htranscript) hused hused'
        exact hbytes
      · exact absurd h' (by simp)
    · exact absurd h (by simp)

end PQZcash.Hinoki.Encoding

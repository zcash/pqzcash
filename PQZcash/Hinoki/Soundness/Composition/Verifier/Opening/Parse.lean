module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Rounds

@[expose] public section

/-!
# What the opening read, read back from its history

The ties of the opening take a function `parse` with `Reads p round parse`: for an exchange from
the opening's header, what it read and sampled before a round is `parse` of the history of the
transcript at the round's station (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Rounds.lean`).
This file gives that function, computed, and proves `Reads` of it for every round.

## Readers

A `Reader` takes entries from the front of a history. `Parses r step` says that the reader reads
what the step returns from what the step adds to the history: for every accepted run of the
step, the history after it is the history before it and some entries, and the reader, on those
entries followed by anything, returns the step's result and leaves what follows.

* `Parses` passes through `>>=` (`Parses.bind`), and holds of the steps of the opening that a
  history records: a proof of work (`parses_work`), samples (`parses_points`), messages
  (`parses_fields`, `parses_hashes`), a fold and the folds of a level (`parses_fold`,
  `parses_folds`), the positions of a level's queries (`parses_positions`), and the queries of
  a level (`parses_queries`), whose Merkle check asks the Merkle oracles but adds nothing to the
  history.
* `readFoldPart` reads a fold as far as one of its challenges, and `readFolds_of_foldsAt` the
  folds before a fold.
* `readMessages p round` reads, from the history after the opening's header, what an exchange
  read before the round, and `parse p round` is it on a history, from which the header is
  dropped.

## The lemma

`ran_reads`: the history at each station of an accepted exchange is the history at the start
with entries from which the readers read what the exchange read so far. `reads_parse`:
`Reads p round (parse p round)`, for every policy and every round. Nothing is decided about
whether some run came to a history: the ties need only what `parse` returns at the history of an
accepted run.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Fold Folded Messages Policy Security Round Tier Part points work fields
  hashes fold folds foldSamples header noRows result_refuseFor)

/-! ## Readers -/

/-- **A reader of a history**: it takes entries from the front, and returns a value with the
entries that are left, or fails. -/
def Reader (α : Type) : Type := List Transcript.Entry → Option (α × List Transcript.Entry)

/-- The reader that takes nothing and returns a value. -/
def Reader.pure {α : Type} (a : α) : Reader α := fun h => some (a, h)

/-- Two readers one after the other. -/
def Reader.bind {α β : Type} (r : Reader α) (k : α → Reader β) : Reader β := fun h =>
  match r h with
  | some (a, h') => k a h'
  | none => none

/-- A reader with its value changed. -/
def Reader.map {α β : Type} (f : α → β) (r : Reader α) : Reader β :=
  r.bind fun a => Reader.pure (f a)

/-- The message of an absorbed entry at the front. -/
def readAbsorbed : Reader (List UInt8)
  | .absorbed message :: rest => some (message, rest)
  | _ => none

/-- The bytes of a sampled entry at the front. -/
def readSampled : Reader (List UInt8)
  | .sampled bytes :: rest => some (bytes, rest)
  | _ => none

/-- `count` absorbed entries at the front. -/
def readAbsorbedN : ℕ → Reader (List (List UInt8))
  | 0 => Reader.pure []
  | count + 1 => readAbsorbed.bind fun a => (readAbsorbedN count).map (a :: ·)

/-- `count` sampled entries at the front. -/
def readSampledN : ℕ → Reader (List (List UInt8))
  | 0 => Reader.pure []
  | count + 1 => readSampled.bind fun a => (readSampledN count).map (a :: ·)

/-- `readAbsorbedN` reads absorbed messages back. -/
theorem readAbsorbedN_map : ∀ (messages : List (List UInt8)) (rest : List Transcript.Entry),
    readAbsorbedN messages.length (messages.map .absorbed ++ rest) = some (messages, rest)
  | [], _ => rfl
  | m :: messages, rest => by
    simp only [List.length_cons, readAbsorbedN, Reader.bind, Reader.map, List.map_cons,
      List.cons_append, readAbsorbed, readAbsorbedN_map messages rest, Reader.pure]

/-- `readSampledN` reads samples back. -/
theorem readSampledN_map : ∀ (bytes : List (List UInt8)) (rest : List Transcript.Entry),
    readSampledN bytes.length (bytes.map .sampled ++ rest) = some (bytes, rest)
  | [], _ => rfl
  | b :: bytes, rest => by
    simp only [List.length_cons, readSampledN, Reader.bind, Reader.map, List.map_cons,
      List.cons_append, readSampled, readSampledN_map bytes rest, Reader.pure]

/-! ## A reader of a step -/

/-- **The reader reads what the step returns**: an accepted run of the step adds entries to the
history, and the reader returns the step's result from them, whatever follows. -/
def Parses {α : Type} (r : Reader α) (step : Beep.Step α) : Prop :=
  ∀ (O : blake3.Tables) (s : Exchange) (a : α) (s' : Exchange), step.result O s = .ok (a, s') →
    ∃ added : List Transcript.Entry, s'.transcript.history = s.transcript.history ++ added
      ∧ ∀ rest, r (added ++ rest) = some (a, rest)

/-- A step that only returns is read by the reader that only returns. -/
theorem parses_pure {α : Type} (a : α) : Parses (Reader.pure a) (Pure.pure a : Beep.Step α) := by
  intro O s b s' h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by rw [List.append_nil], fun _ => rfl⟩

/-- **Readers pass through `>>=`.** -/
theorem Parses.bind {α β : Type} {r : Reader α} {step : Beep.Step α} {k : α → Reader β}
    {next : α → Beep.Step β} (h : Parses r step) (hk : ∀ a, Parses (k a) (next a)) :
    Parses (r.bind k) (step >>= next) := by
  intro O s b s' hrun
  obtain ⟨a, mid, hstep, hnext⟩ := Step.of_result_bind hrun
  obtain ⟨added, hmid, hread⟩ := h O s a mid hstep
  obtain ⟨added', hs', hread'⟩ := hk a O mid b s' hnext
  refine ⟨added ++ added', by rw [hs', hmid, List.append_assoc], fun rest => ?_⟩
  simp only [Reader.bind, List.append_assoc, hread, hread']

/-- A reader with its value changed reads a step whose result is changed. -/
theorem Parses.map {α β : Type} {r : Reader α} {step : Beep.Step α} (f : α → β)
    (h : Parses r step) :
    Parses (r.map f) (step >>= fun a => (Pure.pure (f a) : Beep.Step β)) :=
  h.bind fun a => parses_pure (f a)

/-- **A step whose state is left as it is reads nothing**, if it returns what the reader
returns. -/
theorem parses_of_keeps {α : Type} {step : Beep.Step α} (a : α)
    (h : ∀ O s b s', step.result O s = .ok (b, s') → b = a ∧ s'.transcript = s.transcript) :
    Parses (Reader.pure a) step := by
  intro O s b s' hrun
  obtain ⟨rfl, ht⟩ := h O s b s' hrun
  exact ⟨[], by rw [ht, List.append_nil], fun _ => rfl⟩

/-! ## The steps of the opening -/

/-- The reader of a proof of work: the absorbed nonce. -/
def readWork : Reader PUnit := readAbsorbed.map fun _ => ⟨⟩

/-- **A proof of work is read**: it absorbs its nonce. -/
theorem parses_work (bits : ℕ) : Parses readWork (work bits) := by
  intro O s a s' h
  obtain ⟨nonce, hlast, -⟩ := walk_work (Stepped.of_result h)
  refine ⟨[.absorbed (CompPoly.DelimitedCodec.encodeU64 nonce.toNat)], by rw [hlast]; rfl,
    fun rest => ?_⟩
  cases a
  rfl

/-- The reader of `count` messages of `width` bytes. -/
def readPieces (count : ℕ) : Reader (List (List UInt8)) := readAbsorbedN count

/-- **Messages are read**: the transcript absorbs each. -/
theorem parses_pieces (width count : ℕ) : Parses (readPieces count) (Beep.pieces width count) := by
  intro O s read s' h
  obtain ⟨hlast, hlength, -⟩ := walk_pieces h
  refine ⟨read.map .absorbed, by rw [hlast]; rfl, fun rest => ?_⟩
  rw [readPieces, ← hlength]
  exact readAbsorbedN_map read rest

/-- The reader of `count` field elements. -/
def readFields (count : ℕ) : Reader (List F128) :=
  (readPieces count).map fun read => read.map Bitz.fieldOfBytes

/-- **Field elements are read.** -/
theorem parses_fields (count : ℕ) : Parses (readFields count) (fields count) :=
  (parses_pieces 16 count).map _

/-- The reader of `count` hashes. -/
def readHashes (count : ℕ) : Reader (List Digest) :=
  (readPieces count).map fun read => read.map Beep.digestOf

/-- **Hashes are read.** -/
theorem parses_hashes (count : ℕ) : Parses (readHashes count) (hashes count) :=
  (parses_pieces 32 count).map _

/-- Samples add their bytes to the history, and the block is the elements that the bytes
spell. -/
theorem afterBlock_sampled (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    ∃ bytes : List (List UInt8), bytes.length = count
      ∧ (afterBlock O t count).history = t.history ++ bytes.map .sampled
      ∧ blockOf O t count = bytes.map Bitz.fieldOfBytes
  | 0, t => ⟨[], rfl, by rw [List.map_nil, List.append_nil]; rfl, rfl⟩
  | count + 1, t => by
    obtain ⟨bytes, hlength, heq, hblock⟩ :=
      afterBlock_sampled O count ((t.sample 16).runTables O).2
    refine ⟨((t.sample 16).runTables O).1.toList :: bytes, by rw [List.length_cons, hlength],
      ?_, ?_⟩
    · change (afterBlock O ((t.sample 16).runTables O).2 count).history = _
      rw [heq]
      change (t.history ++ [_]) ++ bytes.map .sampled = _
      rw [List.append_assoc]
      rfl
    · change _ :: blockOf O ((t.sample 16).runTables O).2 count = _
      rw [hblock]
      rfl

/-- The reader of `count` samples, as field elements. -/
def readPoints (count : ℕ) : Reader (List F128) :=
  (readSampledN count).map fun bytes => bytes.map Bitz.fieldOfBytes

/-- **Samples are read.** -/
theorem parses_points (count : ℕ) : Parses (readPoints count) (points count) := by
  intro O s a s' h
  rw [result_points, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨bytes, hlength, heq, hblock⟩ := afterBlock_sampled O count s.transcript
  refine ⟨bytes.map .sampled, heq, fun rest => ?_⟩
  rw [hblock]
  subst hlength
  simp only [readPoints, Reader.map, Reader.bind, readSampledN_map, Reader.pure]

/-- A step that is refused under a condition is read as the step that it is otherwise. -/
theorem Parses.ite_refuse {α : Type} {r : Reader α} {step : Beep.Step α} (c : Prop) [Decidable c]
    (reason : Beep.Reason) (h : Parses r step) :
    Parses r (if c then Beep.refuseFor reason else step) := by
  intro O s a s' hrun
  split at hrun
  · rw [result_refuseFor] at hrun
    exact absurd hrun (by simp)
  · exact h O s a s' hrun

/-- A change of the state that keeps the transcript is read as nothing. -/
theorem Parses.modify_bind {β : Type} {r : Reader β} {next : Beep.Step β}
    (f : Exchange → Exchange) (hf : ∀ e, (f e).transcript = e.transcript) (h : Parses r next) :
    Parses r (modify f >>= fun _ => next) := by
  intro O s b s' hrun
  obtain ⟨u, mid, hmod, hnext⟩ := Step.of_result_bind hrun
  rw [result_modify, Except.ok.injEq, Prod.mk.injEq] at hmod
  obtain ⟨-, rfl⟩ := hmod
  obtain ⟨added, hs', hread⟩ := h O _ b s' hnext
  exact ⟨added, by rw [hs', hf], hread⟩

/-! ## The folds -/

/-- The reader of a fold with `samples` points. -/
def readFold (samples : ℕ) : Reader Fold :=
  (readPoints samples).bind fun deep =>
    (readFields (2 * samples)).bind fun evaluations =>
      (readFields 2).bind fun polynomial =>
        readWork.bind fun _ =>
          (readPoints 1).bind fun challenge =>
            readWork.bind fun _ =>
              (readPoints (samples + 1)).bind fun batch =>
                Reader.pure
                  { points := deep, evaluations := evaluations
                    constant := polynomial.headD 0, leading := polynomial.getD 1 0
                    challenge := challenge.headD 0, batch := batch }

/-- **A fold is read.** -/
theorem parses_fold (foldWork batchWork samples : ℕ) (first : Bool) :
    Parses (readFold samples) (fold foldWork batchWork samples first) := by
  unfold fold readFold
  exact (parses_points samples).bind fun deep => (parses_fields _).bind fun evaluations =>
    (parses_fields 2).bind fun polynomial => (parses_work foldWork).bind fun _ =>
      (parses_points 1).bind fun challenge => Parses.ite_refuse _ _ <|
        (parses_work batchWork).bind fun _ => (parses_points _).bind fun batch =>
          parses_pure _

/-- The reader of the folds of a level, with the numbers of points of its folds. -/
def readFolds : List ℕ → Reader (List Fold)
  | [] => Reader.pure []
  | samples :: rest => (readFold samples).bind fun head => (readFolds rest).map (head :: ·)

/-- **The folds of a level are read.** -/
theorem parses_folds (foldWork batchWork : ℕ) : ∀ (samples : List ℕ) (first : Bool),
    Parses (readFolds samples) (folds foldWork batchWork samples first)
  | [], _ => by
    rw [folds]
    exact parses_pure _
  | samples :: rest, first => by
    rw [folds, readFolds]
    exact (parses_fold foldWork batchWork samples first).bind fun head =>
      (parses_folds foldWork batchWork rest false).map _

/-! ## The positions of a level's queries -/

/-- The reader of the positions of a level's queries, with at most `fuel` samples: the
positions that the samples give, until there are `count` of them. -/
def readPositions (modulus count : ℕ) : List ℕ → ℕ → Reader (List ℕ)
  | found, 0 => fun h => if count ≤ found.length then some (found, h) else none
  | found, fuel + 1 => fun h =>
    if count ≤ found.length then some (found, h)
    else
      match readSampled h with
      | some (bytes, h') =>
        readPositions modulus count (Beep.insertPosition (ofListLE bytes % modulus) found) fuel h'
      | none => none

/-- The reader of the positions, with as many samples as the history has entries. -/
def readPositionsAll (modulus count : ℕ) (found : List ℕ) : Reader (List ℕ) := fun h =>
  readPositions modulus count found h.length h

/-- A sample of 16 bytes adds them to the history. -/
theorem history_sample (O : blake3.Tables) (t : Transcript) :
    ((t.sample 16).runTables O).2.history
      = t.history ++ [.sampled ((t.sample 16).runTables O).1.toList] := rfl

/-- The positions are read with any number of samples at least the number that they took. -/
theorem readPositions_of_positions (modulus count : ℕ) : ∀ (attempts : ℕ) (found : List ℕ)
    (O : blake3.Tables) (s : Exchange) (a : List ℕ) (s' : Exchange),
    (Beep.positions modulus count found attempts).result O s = .ok (a, s') →
    ∃ added : List Transcript.Entry, s'.transcript.history = s.transcript.history ++ added
      ∧ ∀ fuel, added.length ≤ fuel → ∀ rest,
        readPositions modulus count found fuel (added ++ rest) = some (a, rest)
  | 0, found, O, s, a, s', h => by
    unfold Beep.positions at h
    split at h
    · next hcount =>
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], by rw [List.append_nil], fun fuel _ rest => ?_⟩
      cases fuel <;> simp [readPositions, hcount]
    · rw [result_refuseFor] at h
      exact absurd h (by simp)
  | attempts + 1, found, O, s, a, s', h => by
    unfold Beep.positions at h
    split at h
    · next hcount =>
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], by rw [List.append_nil], fun fuel _ rest => ?_⟩
      cases fuel <;> simp [readPositions, hcount]
    · next hcount =>
      obtain ⟨e, mid, hget, h⟩ := Step.of_result_bind h
      rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      obtain ⟨pair, mid, hsample, h⟩ := Step.of_result_bind h
      rw [Beep.result_lift, Except.ok.injEq, Prod.mk.injEq] at hsample
      obtain ⟨rfl, rfl⟩ := hsample
      obtain ⟨u, mid, hset, h⟩ := Step.of_result_bind h
      rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      obtain ⟨-, rfl⟩ := hset
      obtain ⟨added, hs', hread⟩ := readPositions_of_positions modulus count attempts _ O _ a s' h
      refine ⟨.sampled ((s.transcript.sample 16).runTables O).1.toList :: added, ?_,
        fun fuel hfuel rest => ?_⟩
      · rw [hs']
        change ((s.transcript.sample 16).runTables O).2.history ++ added = _
        rw [history_sample, List.append_assoc]
        rfl
      · obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 :=
          ⟨fuel - 1, by simp only [List.length_cons] at hfuel; omega⟩
        rw [List.cons_append]
        dsimp only [readPositions]
        simp only [hcount, ↓reduceIte]
        exact hread fuel (by simp only [List.length_cons] at hfuel; omega) rest

/-- **The positions of a level's queries are read.** -/
theorem parses_positions (modulus count : ℕ) (found : List ℕ) (attempts : ℕ) :
    Parses (readPositionsAll modulus count found) (Beep.positions modulus count found attempts) := by
  intro O s a s' h
  obtain ⟨added, hs', hread⟩ := readPositions_of_positions modulus count attempts found O s a s' h
  exact ⟨added, hs', fun rest => hread _ (by simp) rest⟩

/-! ## The queries of a level -/

/-- The reader of the queries of a level, with a reader of its rows: the proof of work, the
positions, the rows, the siblings and the salts. -/
def readQueries (security : Security) (rows : List ℕ → Reader (List (List F128))) :
    Reader Merkle.Opening :=
  readWork.bind fun _ =>
    (readPositionsAll security.positions security.queries []).bind fun indices =>
      (rows indices).bind fun opened =>
        (readHashes (Beep.siblingCount security.positions.log2 indices)).bind fun siblings =>
          (readHashes indices.length).bind fun salts =>
            Reader.pure { rows := Beep.openedRows indices opened salts, siblings := siblings }

/-- **The queries of a level are read**, if its rows are. The Merkle check asks the Merkle
oracles, and adds nothing to the history. -/
theorem parses_queries (attempts queryWork : ℕ) (security : Security) (root : Digest)
    (foldPoint : List F128) (claim : F128) {rows : List ℕ → Beep.Step (List (List F128))}
    {readRows : List ℕ → Reader (List (List F128))} (hrows : ∀ indices, Parses (readRows indices)
      (rows indices)) :
    Parses (readQueries security readRows)
      (Beep.queries attempts queryWork security root foldPoint claim rows) := by
  unfold Beep.queries readQueries
  refine (parses_work queryWork).bind fun _ =>
    (parses_positions _ _ _ attempts).bind fun indices =>
      Parses.modify_bind _ (fun _ => rfl) <| (hrows indices).bind fun opened =>
        (parses_hashes _).bind fun siblings => (parses_hashes _).bind fun salts => ?_
  refine parses_of_keeps _ fun O s b s' hrun => ?_
  obtain ⟨authentic, mid, hverify, hrun⟩ := Step.of_result_bind hrun
  rw [Beep.result_lift, Except.ok.injEq, Prod.mk.injEq] at hverify
  obtain ⟨-, rfl⟩ := hverify
  obtain ⟨u, mid, hmod, hrun⟩ := Step.of_result_bind hrun
  rw [result_modify, Except.ok.injEq, Prod.mk.injEq] at hmod
  obtain ⟨-, rfl⟩ := hmod
  split at hrun
  · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨rfl, rfl⟩
  · rw [result_refuseFor] at hrun
    exact absurd hrun (by simp)

/-- The reader of the rows of the first level: `count` rows of `width` field elements. -/
def readCutRows (width count : ℕ) : Reader (List (List F128)) :=
  (readFields (count * width)).map fun values => Beep.cut width count values

/-- **The rows of the first level are read.** -/
theorem parses_cutRows (width count : ℕ) :
    Parses (readCutRows width count)
      (fields (count * width) >>= fun values =>
        (Pure.pure (Beep.cut width count values) : Beep.Step (List (List F128)))) :=
  (parses_fields _).map _

/-! ## Inside a fold, and the folds before one -/

/-- **The fold of an index**, in the folds of a level that ran: it ran from the state before
it, and its result is the fold of that index. -/
theorem fold_of_foldsAt {O : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e last : Exchange} {fs : List Fold} {index : ℕ}
      {t : Exchange}, (folds foldWork batchWork samples first).result O e = .ok (fs, last) →
      FoldsAt O foldWork batchWork samples first e fs index t →
      ∃ f flag t', fs[index]? = some f
        ∧ (fold foldWork batchWork (samples.getD index 0) flag).result O t = .ok (f, t')
  | [], _, _, _, _, _, _, _, h => absurd h (by simp [FoldsAt])
  | samples :: rest, first, e, last, fs, index, t, hrun, h => by
    rw [folds] at hrun
    obtain ⟨head, e₁, hhead, hrun⟩ := Step.of_result_bind hrun
    obtain ⟨tail, e₂, htail, hrun⟩ := Step.of_result_bind hrun
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    cases index with
    | zero =>
      have ht : _ = _ := h
      rw [ht]
      exact ⟨head, first, e₁, rfl, hhead⟩
    | succ index =>
      obtain ⟨e₁', hfold, hat⟩ := h
      rw [hhead, Except.ok.injEq, Prod.mk.injEq] at hfold
      rw [← hfold.2] at hat
      exact fold_of_foldsAt (samples := rest) htail hat


/-- The parts of an accepted fold: the steps that it ran, one after the other, and the fold as
what they returned. -/
theorem of_fold {O : blake3.Tables} {foldWork batchWork samples : ℕ} {first : Bool}
    {t t' : Exchange} {f : Fold} (h : (fold foldWork batchWork samples first).result O t = .ok (f, t')) :
    ∃ deep s₁ evaluations s₂ polynomial s₃ u s₄ challenge s₅ u' s₆ batch,
      (points samples).result O t = .ok (deep, s₁)
        ∧ (fields (2 * samples)).result O s₁ = .ok (evaluations, s₂)
        ∧ (fields 2).result O s₂ = .ok (polynomial, s₃)
        ∧ (work foldWork).result O s₃ = .ok (u, s₄)
        ∧ (points 1).result O s₄ = .ok (challenge, s₅)
        ∧ (work batchWork).result O s₅ = .ok (u', s₆)
        ∧ (points (samples + 1)).result O s₆ = .ok (batch, t')
        ∧ f = { points := deep, evaluations := evaluations, constant := polynomial.headD 0
                leading := polynomial.getD 1 0, challenge := challenge.headD 0, batch := batch } := by
  unfold fold at h
  obtain ⟨deep, s₁, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨evaluations, s₂, h₂, h⟩ := Step.of_result_bind h
  obtain ⟨polynomial, s₃, h₃, h⟩ := Step.of_result_bind h
  obtain ⟨u, s₄, h₄, h⟩ := Step.of_result_bind h
  obtain ⟨challenge, s₅, h₅, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · obtain ⟨u', s₆, h₆, h⟩ := Step.of_result_bind h
    obtain ⟨batch, s₇, h₇, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨deep, s₁, evaluations, s₂, polynomial, s₃, u, s₄, challenge, s₅, u', s₆, batch, h₁, h₂,
      h₃, h₄, h₅, h₆, h₇, rfl⟩

/-- The reader of a fold as far as one of its challenges. -/
def readFoldPart (samples : ℕ) : Part → Reader Fold
  | .points => Reader.pure
    { points := [], evaluations := [], constant := 0, leading := 0, challenge := 0, batch := [] }
  | .challenge =>
    (readPoints samples).bind fun deep =>
      (readFields (2 * samples)).bind fun evaluations =>
        (readFields 2).bind fun polynomial =>
          Reader.pure
            { points := deep, evaluations := evaluations, constant := polynomial.headD 0
              leading := polynomial.getD 1 0, challenge := 0, batch := [] }
  | .batch =>
    (readPoints samples).bind fun deep =>
      (readFields (2 * samples)).bind fun evaluations =>
        (readFields 2).bind fun polynomial =>
          readWork.bind fun _ =>
            (readPoints 1).bind fun challenge =>
              Reader.pure
                { points := deep, evaluations := evaluations, constant := polynomial.headD 0
                  leading := polynomial.getD 1 0, challenge := challenge.headD 0, batch := [] }

/-- **A fold as far as a challenge is read**: the state inside an accepted fold before one of
its challenges is the state before the fold with entries from which the reader reads the fold
as far as that challenge. -/
theorem readFoldPart_of_station {O : blake3.Tables} {foldWork batchWork samples : ℕ}
    {flag : Bool} {t t' s : Exchange} {f : Fold}
    (hf : (fold foldWork batchWork samples flag).result O t = .ok (f, t')) {part : Part}
    (hstation : FoldStation O foldWork samples t part s) :
    ∃ added : List Transcript.Entry, s.transcript.history = t.transcript.history ++ added
      ∧ ∀ rest, readFoldPart samples part (added ++ rest) = some (f.before part, rest) := by
  obtain ⟨deep, s₁, evaluations, s₂, polynomial, s₃, u, s₄, challenge, s₅, u', s₆, batch, h₁,
    h₂, h₃, h₄, h₅, -, -, rfl⟩ := of_fold hf
  cases part with
  | points =>
    rw [FoldStation] at hstation
    subst hstation
    exact ⟨[], by rw [List.append_nil], fun _ => rfl⟩
  | challenge =>
    obtain ⟨deep', s₁', evaluations', s₂', polynomial', g₁, g₂, g₃⟩ := hstation
    rw [h₁, Except.ok.injEq, Prod.mk.injEq] at g₁
    obtain ⟨rfl, rfl⟩ := g₁
    rw [h₂, Except.ok.injEq, Prod.mk.injEq] at g₂
    obtain ⟨rfl, rfl⟩ := g₂
    obtain ⟨a₁, e₁, r₁⟩ := parses_points samples O t deep s₁ h₁
    obtain ⟨a₂, e₂, r₂⟩ := parses_fields _ O s₁ evaluations s₂ h₂
    obtain ⟨a₃, e₃, r₃⟩ := parses_fields 2 O s₂ polynomial' s g₃
    refine ⟨a₁ ++ (a₂ ++ a₃), by rw [e₃, e₂, e₁]; simp only [List.append_assoc], fun rest => ?_⟩
    simp only [readFoldPart, Reader.bind, List.append_assoc, r₁, r₂, r₃, Reader.pure]
    rw [h₃, Except.ok.injEq, Prod.mk.injEq] at g₃
    obtain ⟨rfl, -⟩ := g₃
    rfl
  | batch =>
    obtain ⟨deep', s₁', evaluations', s₂', polynomial', s₃', worked, s₄', challenge', g₁, g₂, g₃,
      g₄, g₅⟩ := hstation
    rw [h₁, Except.ok.injEq, Prod.mk.injEq] at g₁
    obtain ⟨rfl, rfl⟩ := g₁
    rw [h₂, Except.ok.injEq, Prod.mk.injEq] at g₂
    obtain ⟨rfl, rfl⟩ := g₂
    rw [h₃, Except.ok.injEq, Prod.mk.injEq] at g₃
    obtain ⟨rfl, rfl⟩ := g₃
    rw [h₄, Except.ok.injEq, Prod.mk.injEq] at g₄
    obtain ⟨rfl, rfl⟩ := g₄
    obtain ⟨a₁, e₁, r₁⟩ := parses_points samples O t deep s₁ h₁
    obtain ⟨a₂, e₂, r₂⟩ := parses_fields _ O s₁ evaluations s₂ h₂
    obtain ⟨a₃, e₃, r₃⟩ := parses_fields 2 O s₂ polynomial s₃ h₃
    obtain ⟨a₄, e₄, r₄⟩ := parses_work foldWork O s₃ u s₄ h₄
    obtain ⟨a₅, e₅, r₅⟩ := parses_points 1 O s₄ challenge' s g₅
    refine ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ a₅))), by
      rw [e₅, e₄, e₃, e₂, e₁]; simp only [List.append_assoc], fun rest => ?_⟩
    simp only [readFoldPart, Reader.bind, List.append_assoc, r₁, r₂, r₃, r₄, r₅, Reader.pure]
    rw [h₅, Except.ok.injEq, Prod.mk.injEq] at g₅
    obtain ⟨rfl, -⟩ := g₅
    rfl

/-- **The folds before a fold are read**: the state at the fold of an index is the state before
the folds with entries from which the reader reads the folds before that index. -/
theorem readFolds_of_foldsAt {O : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e : Exchange} {fs : List Fold} {index : ℕ}
      {s : Exchange}, FoldsAt O foldWork batchWork samples first e fs index s →
      ∃ added : List Transcript.Entry, s.transcript.history = e.transcript.history ++ added
        ∧ ∀ rest, readFolds (samples.take index) (added ++ rest) = some (fs.take index, rest)
  | _ :: _, _, e, _, 0, s, h => by
    rw [FoldsAt] at h
    subst h
    exact ⟨[], by rw [List.append_nil], fun _ => rfl⟩
  | samples :: rest, first, e, f :: fs, index + 1, s, h => by
    obtain ⟨e', hfold, hat⟩ := h
    obtain ⟨a₁, e₁, r₁⟩ := parses_fold foldWork batchWork samples first O e f e' hfold
    obtain ⟨a₂, e₂, r₂⟩ := readFolds_of_foldsAt hat
    refine ⟨a₁ ++ a₂, by rw [e₂, e₁, List.append_assoc], fun tail => ?_⟩
    simp only [List.take_succ_cons, readFolds, Reader.bind, Reader.map, List.append_assoc, r₁, r₂,
      Reader.pure]
  | [], _, _, _, _, _, h => by simp [FoldsAt] at h
  | _ :: _, _, _, [], _ + 1, _, h => by simp [FoldsAt] at h

/-! ## The exchange, station by station -/

section Exchange

variable (p : Policy)

/-- The numbers of points of the folds of the first level. -/
def firstSamples : List ℕ := foldSamples p.firstSecurity p.packedLog p.first.lanesLog

/-- The numbers of points of the folds of the second level. -/
def secondSamples : List ℕ := foldSamples p.secondSecurity p.secondLog p.second.lanesLog

/-- The reader of the first proof of work and the first batch, with two binding points. -/
def readStart : Reader (List F128) := readWork.bind fun _ => readPoints 3

/-- The reader of what the exchange reads up to the root of the second level. -/
def readToRooted : Reader Folded :=
  readStart.bind fun batch => (readFolds (firstSamples p)).bind fun first =>
    (readHashes 1).bind fun roots => Reader.pure
      { Folded.blank with batch := batch, first := first
                          root := roots.headD (Vector.replicate 32 0) }

/-- The reader of what the exchange reads up to the evaluations at the points that bind the
second level. -/
def readToClaimed : Reader Folded :=
  (readToRooted p).bind fun f =>
    (readPoints (p.secondSecurity.bindingSamples p.secondLog)).bind fun pinPoints =>
      (readFields pinPoints.length).bind fun pinClaims =>
        Reader.pure { f with pinPoints := pinPoints, pinClaims := pinClaims }

/-- The reader of what the exchange reads up to the queries of the first level. -/
def readToQueried : Reader Folded :=
  (readToClaimed p).bind fun f =>
    (readQueries p.firstSecurity fun _ =>
      readCutRows (2 ^ p.first.lanesLog) p.firstSecurity.queries).bind fun opening =>
        Reader.pure { f with opening := opening }

/-- The reader of what the exchange reads up to the batch between the levels. -/
def readToJoined : Reader Folded :=
  (readToQueried p).bind fun f => readWork.bind fun _ =>
    (readPoints (1 + f.pinClaims.length + f.opening.rows.length)).bind fun join =>
      Reader.pure { f with join := join }

/-- The reader of what the exchange reads up to the final message. -/
def readToFinal : Reader Folded :=
  (readToJoined p).bind fun f => (readFolds (secondSamples p)).bind fun second =>
    (readFields (2 ^ p.finalLog)).bind fun final =>
      Reader.pure { f with second := second, final := final }

/-- A record of what the opening read with nothing read. -/
def blankMessages : Messages := { folded := Folded.blank, opening := noRows }

/-- **The reader of what the exchange read before a round**, from the history after the
opening's header. -/
def readMessages : Round → Reader Messages
  | .binding | .batch => Reader.pure blankMessages
  | .fold .first index part =>
    readStart.bind fun batch => (readFolds ((firstSamples p).take index)).bind fun first =>
      (readFoldPart ((firstSamples p).getD index 0) part).bind fun f =>
        Reader.pure
          { folded := { Folded.blank with batch := batch, first := first ++ [f] }
            opening := noRows }
  | .pin => (readToRooted p).map fun f => { folded := f, opening := noRows }
  | .queries .first => (readToClaimed p).map fun f => { folded := f, opening := noRows }
  | .join => (readToQueried p).map fun f => { folded := f, opening := noRows }
  | .fold .second index part =>
    (readToJoined p).bind fun f => (readFolds ((secondSamples p).take index)).bind fun second =>
      (readFoldPart ((secondSamples p).getD index 0) part).bind fun last =>
        Reader.pure { folded := { f with second := second ++ [last] }, opening := noRows }
  | .queries .second => (readToFinal p).map fun f => { folded := f, opening := noRows }

/-- The number of messages of the opening's header, for weights for the whole committed
message. -/
def headerLength : ℕ := 2 ^ p.packedLog + 7

/-- **What the exchange read before a round, read back from the history at the round**: the
header is dropped, and the rest is read by `readMessages`. A history that the reader cannot
read gives the blank record. -/
def parse (round : Round) (history : List Transcript.Entry) : Messages :=
  match readMessages p round (history.drop (headerLength p)) with
  | some (m, _) => m
  | none => blankMessages

end Exchange

/-! ## A run is read back -/

/-- **The stations of an accepted exchange are read back.** For the stations after the first
batch, the root of the second level, the evaluations at the points that bind it, the queries of
the first level, the batch between the levels and the final message, the history at the station
is the history at the start with entries from which the reader reads what the exchange read so
far. -/
theorem ran_reads {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ} {p : Policy}
    {claim : PackedClaim} {bindingPoints : List F128} {e : Exchange} {m : Messages}
    {st : Stations}
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hpoints : bindingPoints.length = 2) :
    (∃ a, st.batched.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readStart (a ++ rest) = some (m.folded.batch, rest))
    ∧ (∃ a, st.rooted.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToRooted p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root }, rest))
    ∧ (∃ a, st.claimed.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToClaimed p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims }, rest))
    ∧ (∃ a, st.queried.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToQueried p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
          opening := m.folded.opening }, rest))
    ∧ (∃ a, st.joined.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToJoined p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
          opening := m.folded.opening, join := m.folded.join }, rest))
    ∧ (∃ a, st.final.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToFinal p (a ++ rest) = some (m.folded, rest)) := by
  obtain ⟨a₁, e₁, r₁⟩ := parses_work _ O _ _ _ hran.firstWork.result
  obtain ⟨a₂, e₂, r₂⟩ := parses_points _ O _ _ _ hran.batch.result
  simp only [hpoints, Nat.reduceAdd] at r₂
  obtain ⟨a₃, e₃, r₃⟩ := parses_folds _ _ _ true O _ _ _ hran.firstFolds.result
  obtain ⟨roots, hroot, hrootEq⟩ := hran.root
  obtain ⟨a₄, e₄, r₄⟩ := parses_hashes 1 O _ _ _ hroot.result
  obtain ⟨a₅, e₅, r₅⟩ := parses_points _ O _ _ _ hran.pin.result
  obtain ⟨a₆, e₆, r₆⟩ := parses_fields _ O _ _ _ hran.pinClaims.result
  obtain ⟨a₇, e₇, r₇⟩ := parses_queries attempts p.queryWork p.firstSecurity claim.root _ _
    (fun _ => parses_cutRows (2 ^ p.first.lanesLog) p.firstSecurity.queries) O _ _ _
    hran.firstQueries.result
  obtain ⟨a₈, e₈, r₈⟩ := parses_work _ O _ _ _ hran.joinWork.result
  obtain ⟨a₉, e₉, r₉⟩ := parses_points _ O _ _ _ hran.join.result
  obtain ⟨a₁₀, e₁₀, r₁₀⟩ := parses_folds _ _ _ false O _ _ _ hran.secondFolds.result
  obtain ⟨a₁₁, e₁₁, r₁₁⟩ := parses_fields _ O _ _ _ hran.final.result
  have hS : ∀ rest, readStart (a₁ ++ (a₂ ++ rest)) = some (m.folded.batch, rest) := fun rest => by
    simp only [readStart, Reader.bind, r₁, r₂]
  have hR : ∀ rest, readToRooted p (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ rest)))) = some ({ Folded.blank with
      batch := m.folded.batch, first := m.folded.first, root := m.folded.root }, rest) :=
    fun rest => by
      simp only [readToRooted, Reader.bind, hS, r₃, r₄, Reader.pure, hrootEq, firstSamples]
  have hC : ∀ rest, readToClaimed p (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ rest))))))
      = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims }, rest) :=
    fun rest => by
    simp only [readToClaimed, Reader.bind, hR, r₅, r₆, Reader.pure]
  have hQ : ∀ rest, readToQueried p
      (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ rest))))))) = some ({ Folded.blank with
        batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
        pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
        opening := m.folded.opening }, rest) := fun rest => by
    simp only [readToQueried, Reader.bind, hC, r₇, Reader.pure]
  have hJ : ∀ rest, readToJoined p
      (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ (a₉ ++ rest)))))))))
      = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
          opening := m.folded.opening, join := m.folded.join }, rest) :=
    fun rest => by
    simp only [readToJoined, Reader.bind, hQ, r₈, r₉, Reader.pure]
  have hF : ∀ rest, readToFinal p
      (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ (a₉ ++ (a₁₀ ++ (a₁₁ ++ rest)))))))))))
      = some (m.folded, rest) := fun rest => by
    simp only [readToFinal, Reader.bind, hJ, r₁₀, r₁₁, Reader.pure, secondSamples]
  refine ⟨⟨a₁ ++ a₂, ?_, fun rest => ?_⟩, ⟨a₁ ++ (a₂ ++ (a₃ ++ a₄)), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ a₆)))), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ a₇))))), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ a₉))))))), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ (a₉ ++ (a₁₀ ++ a₁₁))))))))), ?_,
      fun rest => ?_⟩⟩
  · simp only [e₁, e₂, List.append_assoc]
  · simpa only [List.append_assoc] using hS rest
  · simp only [e₁, e₂, e₃, e₄, List.append_assoc]
  · simpa only [List.append_assoc] using hR rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, List.append_assoc]
  · simpa only [List.append_assoc] using hC rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, List.append_assoc]
  · simpa only [List.append_assoc] using hQ rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, List.append_assoc]
  · simpa only [List.append_assoc] using hJ rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, List.append_assoc]
  · simpa only [List.append_assoc] using hF rest

/-- The history of the opening's header has `headerLength` entries, for weights for the whole
committed message. -/
theorem length_header_history {p : Policy} {claim : PackedClaim} {extended : List F128}
    (hextended : extended.length = 2 ^ p.packedLog) :
    ((Transcript.new .opening).absorbAll (header p claim extended)).history.length
      = headerLength p := by
  simp [Transcript.absorbAll, Transcript.new, Beep.header, Beep.policyHeader, hextended,
    headerLength]

/-- **`parse` reads what a reader reads after the header.** -/
theorem parse_eq_of {p : Policy} {round : Round} {claim : PackedClaim} {extended : List F128}
    (hextended : extended.length = 2 ^ p.packedLog) {e : Exchange}
    (he : e.transcript = (Transcript.new .opening).absorbAll (header p claim extended))
    {added history : List Transcript.Entry} (hhistory : history = e.transcript.history ++ added)
    {msg : Messages} (hread : ∀ rest, readMessages p round (added ++ rest) = some (msg, rest)) :
    parse p round history = msg := by
  have hdrop : history.drop (headerLength p) = added ++ [] := by
    rw [hhistory, ← length_header_history (claim := claim) hextended, he, List.drop_left,
      List.append_nil]
  unfold parse
  rw [hdrop, hread]

/-- **`parse` reads back what an exchange read before a round** (`Reads`): for an accepted
exchange from the opening's header, what it read and sampled before the round is `parse` of
the history at the round's station. -/
theorem reads_parse (p : Policy) (round : Round) : Reads p round (parse p round) := by
  intro O known attempts claim extended bindingPoints e m st s hpoints hextended he _ _ _ hran
    hstation
  obtain ⟨⟨aB, eB, rB⟩, ⟨aR, eR, rR⟩, ⟨aC, eC, rC⟩, ⟨aQ, eQ, rQ⟩, ⟨aJ, eJ, rJ⟩, ⟨aF, eF, rF⟩⟩ :=
    ran_reads hran hpoints
  symm
  rcases round with _ | _ | ⟨_ | _, index, part⟩ | _ | ⟨_ | _⟩ | _
  · exact absurd hstation id
  · exact parse_eq_of (added := []) hextended he (by rw [hstation, List.append_nil])
      fun rest => rfl
  · obtain ⟨t, hat, hpart⟩ := hstation
    obtain ⟨aT, eT, rT⟩ := readFolds_of_foldsAt hat
    obtain ⟨f, flag, t', hf, hfold⟩ := fold_of_foldsAt hran.firstFolds.result hat
    obtain ⟨aP, eP, rP⟩ := readFoldPart_of_station hfold hpart
    refine parse_eq_of (added := aB ++ (aT ++ aP)) hextended he
      (by rw [eP, eT, eB]; simp only [List.append_assoc]) fun rest => ?_
    simp only [readMessages, Reader.bind, List.append_assoc, rB, firstSamples, rT, rP,
      Reader.pure, Messages.before, Beep.foldsBefore, hf, Option.map_some, Option.toList_some]
  · obtain ⟨t, hat, hpart⟩ := hstation
    obtain ⟨aT, eT, rT⟩ := readFolds_of_foldsAt hat
    obtain ⟨f, flag, t', hf, hfold⟩ := fold_of_foldsAt hran.secondFolds.result hat
    obtain ⟨aP, eP, rP⟩ := readFoldPart_of_station hfold hpart
    refine parse_eq_of (added := aJ ++ (aT ++ aP)) hextended he
      (by rw [eP, eT, eJ]; simp only [List.append_assoc]) fun rest => ?_
    simp only [readMessages, Reader.bind, List.append_assoc, rJ, secondSamples, rT, rP,
      Reader.pure, Messages.before, Beep.foldsBefore, hf, Option.map_some, Option.toList_some]
    rfl
  · refine parse_eq_of (added := aR) hextended he (by rw [hstation, eR]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rR, Reader.pure]
    rfl
  · refine parse_eq_of (added := aC) hextended he (by rw [hstation, eC]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rC, Reader.pure]
    rfl
  · refine parse_eq_of (added := aF) hextended he (by rw [hstation, eF]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rF, Reader.pure]
    rfl
  · refine parse_eq_of (added := aQ) hextended he (by rw [hstation, eQ]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rQ, Reader.pure]
    rfl

end PQZcash.Hinoki.Composition.Opening

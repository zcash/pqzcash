module

public import PQZcash.Hinoki.Soundness.Composition.Recorded
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Walk

@[expose] public section

/-!
# The frame of the opening's exchange

`beepFrame` is the frame of the opening's exchange: two states agree when they have the same
transcript, the same recorded levels and checks, and the same refusal. They may differ in the
bytes of the stream that are left.

A step that leaves the levels, the checks and the refusal as they were (`Kept`) takes states
that agree to states that agree, if it leaves the same transcript (`agree_of_kept`). A proof of
work and the reading of messages are such steps (`kept_work`, `kept_pieces`), and a block of
samples adds as many entries as it has samples (`afterBlock_entries`).
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (Exchange Fold points work pieces fields hashes fold folds result_lift
  result_refuseFor)

/-! ## The frame -/

/-- **The frame of the opening's exchange**: its transcript, and two states agree when they
have the same transcript, the same levels, the same checks and the same refusal. The bytes of
the stream that are left may differ. -/
def beepFrame : Frame Exchange where
  transcript := Exchange.transcript
  Agree s s' := s.transcript = s'.transcript ∧ s.levels = s'.levels ∧ s.checks = s'.checks
    ∧ s.reason = s'.reason
  transcript_eq := fun h => h.1

/-- A step left the levels, the checks and the refusal as they were. -/
def Kept (s s' : Exchange) : Prop :=
  s'.levels = s.levels ∧ s'.checks = s.checks ∧ s'.reason = s.reason

/-- Two steps from states that agree, which left the levels, the checks and the refusal as
they were and left the same transcript, left states that agree. -/
theorem agree_of_kept {s s' last last' : Exchange} (h : beepFrame.Agree s s')
    (hkept : Kept s last) (hkept' : Kept s' last')
    (htranscript : last.transcript = last'.transcript) : beepFrame.Agree last last' :=
  ⟨htranscript, by rw [hkept.1, hkept'.1, h.2.1], by rw [hkept.2.1, hkept'.2.1, h.2.2.1],
    by rw [hkept.2.2, hkept'.2.2, h.2.2.2]⟩

/-! ## A proof of work -/

/-- A proof of work leaves the levels, the checks and the refusal as they were. -/
theorem kept_work {O : blake3.Tables} {bits : ℕ} {s s' : Exchange} {a : PUnit}
    (h : (work bits).result O s = .ok (a, s')) : Kept s s' := by
  unfold work at h
  obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  cases hread : readBytes 8 s.bytes with
  | none =>
    rw [hread, result_refuseFor] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨nonce, rest⟩ := pair
    rw [hread] at h
    obtain ⟨checked, state, hcheck, h⟩ := Step.of_result_bind h
    rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hcheck
    obtain ⟨-, rfl⟩ := hcheck
    cases checked with
    | none => exact absurd h (by simp [Step.result])
    | some checked =>
      rw [result_set, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact ⟨rfl, rfl, rfl⟩

/-! ## A block of samples -/

/-- The entries that a block of samples adds, and the block as a function of them. -/
theorem afterBlock_entries (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    ∃ entries : List Transcript.Entry, entries.length = count
      ∧ afterBlock O t count = ⟨t.context, t.history ++ entries⟩
      ∧ blockOf O t count = entries.map fun e => Bitz.fieldOfBytes e.payload
  | 0, t => ⟨[], rfl, by rw [List.append_nil]; rfl, rfl⟩
  | count + 1, t => by
    obtain ⟨entries, hlength, heq, hblock⟩ :=
      afterBlock_entries O count ((t.sample 16).runTables O).2
    refine ⟨.sampled ((t.sample 16).runTables O).1.toList :: entries, by rw [List.length_cons,
      hlength], ?_, ?_⟩
    · change afterBlock O ((t.sample 16).runTables O).2 count = _
      rw [heq]
      change (⟨t.context, (t.history ++ [_]) ++ entries⟩ : Transcript) = _
      rw [List.append_assoc]
      rfl
    · change _ :: blockOf O ((t.sample 16).runTables O).2 count = _
      rw [hblock]
      rfl

/-! ## Messages -/

/-- Reading messages leaves the levels, the checks and the refusal as they were. -/
theorem kept_pieces {O : blake3.Tables} {width count : ℕ} {s s' : Exchange}
    {read : List (List UInt8)} (h : (pieces width count).result O s = .ok (read, s')) :
    Kept s s' := by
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
    rw [← h.2, ← hset.2]
    exact ⟨rfl, rfl, rfl⟩

end PQZcash.Hinoki.Composition.Opening

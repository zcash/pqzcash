module

public import PQZcash.Hinoki.Common.Verifier

@[expose] public section

/-!
# Properties of the S1 verifier

The transcript dispatcher separates a complete history from a pending sample.
The extension of the mask preserves the inner product on the occupied prefix.
The decoder fixes the encoding and shape of every accepted proof.
-/

namespace PQZcash.Hinoki.Common

open Beep CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

theorem pending_nil (fuel : ℕ) : pending fuel [] = false := by
  cases fuel <;> rfl

theorem pending_step (e : Transcript.Entry) (h : e.payload.length < 2 ^ 64)
    (rest : List UInt8) (fuel : ℕ) :
    pending (fuel + 1) (e.bytes ++ rest) = pending fuel rest := by
  have ht : ∀ xs, (encodeU64 e.payload.length ++ xs).take 8 = encodeU64 e.payload.length :=
    fun _ => List.take_left' (length_encodeU64 _)
  have hd : ∀ xs, (encodeU64 e.payload.length ++ xs).drop 8 = xs :=
    fun _ => List.drop_left' (length_encodeU64 _)
  rw [Transcript.Entry.bytes, List.cons_append, List.append_assoc, pending, ht, hd,
    encodeU64, ofListLE_toListLE_of_lt (by exact h), List.drop_left]
  split
  · rename_i hempty
    obtain ⟨h₁, rfl⟩ := List.append_eq_nil_iff.mp (List.isEmpty_iff.mp hempty)
    simp [h₁, pending_nil]
  · rfl

theorem pending_history (history : List Transcript.Entry)
    (valid : ∀ e ∈ history, e.payload.length < 2 ^ 64) (rest : List UInt8) (fuel : ℕ)
    (enough : history.length ≤ fuel) :
    pending fuel (Transcript.encode history ++ rest) = pending (fuel - history.length) rest := by
  induction history generalizing fuel with
  | nil => simp [Transcript.encode]
  | cons e history ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      rw [List.forall_mem_cons] at valid
      rw [Transcript.encode, List.flatMap_cons, List.append_assoc, pending_step e valid.1]
      rw [List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih valid.2 fuel (by simpa using enough)

theorem history_length_le (history : List Transcript.Entry) :
    history.length ≤ (Transcript.encode history).length := by
  induction history with
  | nil => simp
  | cons e history ih =>
    rw [Transcript.encode, List.flatMap_cons, List.length_append,
      Transcript.Entry.length_bytes, List.length_cons]
    rw [Transcript.encode] at ih
    omega

theorem pending_digest (t : Transcript) (ht : t.Valid) :
    pending t.digestQuery.2.length t.digestQuery.2 = false := by
  simpa [Transcript.digestQuery, pending_nil] using
    pending_history t.history ht [] (Transcript.encode t.history).length (history_length_le _)

theorem pending_sample (t : Transcript) (ht : t.Valid) {n : ℕ} (h : 0 < n) (hn : n < 2 ^ 64) :
    pending (t.sampleQuery n).2.length (t.sampleQuery n).2 = true := by
  have hlen := history_length_le t.history
  simp only [Transcript.sampleQuery, List.length_append, Transcript.length_samplePrefix]
  rw [pending_history t.history ht _ _ (by omega)]
  generalize heq : (Transcript.encode t.history).length + 9 - t.history.length = k
  cases k with
  | zero => omega
  | succ k =>
    rw [Transcript.samplePrefix, pending, List.take_of_length_le (by simp),
      List.drop_eq_nil_of_le (by simp), encodeU64, ofListLE_toListLE_of_lt (by exact hn)]
    simp [h.ne']

namespace Wire

open Transcript (Entry)

theorem read_step (e : Entry) (h : e.payload.length < 2 ^ 64)
    (rest : List UInt8) (fuel : ℕ) (rev : History) :
    read (fuel + 1) (e.bytes ++ rest) rev = read fuel rest (e :: rev) := by
  have ht : ∀ xs, (encodeU64 e.payload.length ++ xs).take 8 = encodeU64 e.payload.length :=
    fun _ => List.take_left' (length_encodeU64 _)
  have hd : ∀ xs, (encodeU64 e.payload.length ++ xs).drop 8 = xs :=
    fun _ => List.drop_left' (length_encodeU64 _)
  have complete : (e.tag == 1 && (e.payload ++ rest).isEmpty && e.payload.length != 0) = false := by
    by_cases he : e.payload = [] <;> simp [he]
  rw [Entry.bytes, List.cons_append, List.append_assoc, read, ht, hd,
    encodeU64, ofListLE_toListLE_of_lt (by exact h)]
  simp only [complete, Bool.false_eq_true, ↓reduceIte, List.take_left, List.drop_left]
  cases e <;> rfl

theorem read_history (history : History) (valid : ∀ e ∈ history, e.payload.length < 2 ^ 64)
    (rest : List UInt8) (rev : History) (fuel : ℕ) (enough : history.length ≤ fuel) :
    read fuel (Transcript.encode history ++ rest) rev =
      read (fuel - history.length) rest (history.reverse ++ rev) := by
  induction history generalizing fuel rev with
  | nil => simp [Transcript.encode]
  | cons e history ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      rw [List.forall_mem_cons] at valid
      rw [Transcript.encode, List.flatMap_cons, List.append_assoc, read_step e valid.1,
        List.length_cons, Nat.succ_sub_succ_eq_sub]
      simpa [Transcript.encode] using ih valid.2 (e :: rev) fuel (by simpa using enough)

theorem read_digest (t : Transcript) (ht : t.Valid) :
    read t.digestQuery.2.length t.digestQuery.2 [] = (t.history, none) := by
  have h := read_history t.history ht [] [] _ (history_length_le _)
  simp only [List.append_nil] at h
  rw [Transcript.digestQuery, h]
  cases (Transcript.encode t.history).length - t.history.length <;> simp [read]

theorem read_sample (t : Transcript) (ht : t.Valid) {n : ℕ} (h : 0 < n) (hn : n < 2 ^ 64) :
    read (t.sampleQuery n).2.length (t.sampleQuery n).2 [] = (t.history, some n) := by
  have hlen := history_length_le t.history
  simp only [Transcript.sampleQuery, List.length_append, Transcript.length_samplePrefix]
  rw [read_history t.history ht _ _ _ (by omega)]
  generalize heq : (Transcript.encode t.history).length + 9 - t.history.length = k
  cases k with
  | zero => omega
  | succ k =>
    rw [Transcript.samplePrefix, read, List.take_of_length_le (by simp),
      List.drop_eq_nil_of_le (by simp), encodeU64, ofListLE_toListLE_of_lt (by exact hn)]
    simp [h.ne']

end Wire

/-- Policy parsing always uses the same counts as the verifier's schedule. -/
theorem schedule_of_parameters {key : Key} {params : Parameters}
    (h : parameters? key = some params) :
    params.schedule = schedule params.schedule.policy := by
  unfold parameters? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨layout, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simp only [schedule?] at hs
  split at hs
  -- Explicit slacks have one additional range check.
  swap
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
  all_goals
    iterate 5 obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    rfl

theorem occupied_le_of_extend {p : Policy} {claim : RingSwitch.PackedClaim} {weights : List F128}
    (h : extend p claim = .ok weights) : occupied p ≤ 2 ^ p.packedLog := by
  unfold extend at h
  split at h
  · cases h
  rename_i ok
  have fits : Fixed.Fits p := not_not.mp (not_or.mp ok).1
  exact fits.2.2.1

/-- No accepted opening transmits more words than the final message holds. -/
theorem finalWords_le {key : Key} {params : Parameters} {claim : RingSwitch.PackedClaim}
    {weights : List F128} (hp : parameters? key = some params)
    (h : extend params.schedule.policy claim = .ok weights) :
    params.schedule.finalWords ≤ 2 ^ params.schedule.policy.finalLog := by
  have hle := occupied_le_of_extend h
  rw [schedule_of_parameters hp]
  let p := params.schedule.policy
  change occupied p / lanes p ≤ 2 ^ p.finalLog
  apply Nat.div_le_of_le_mul
  apply le_trans hle
  rw [lanes, ← pow_add, Policy.finalLog]
  exact Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega)

theorem dot_zero_suffix (n : ℕ) (xs : List F128) :
    dot (· * ·) (List.replicate n 0) xs = 0 := by
  induction n generalizing xs with
  | zero => simp [dot]
  | succ n ih =>
    cases xs with
    | nil => rw [dot_nil_right]
    | cons x xs => rw [List.replicate_succ, dot_cons, zero_mul, zero_add, ih]

/-- Zero weights outside the masked prefix make the claim independent of the
suffix. The statement holds for any message of the full packed length. -/
theorem dot_extend {p : Policy} {claim : RingSwitch.PackedClaim} {extended : List F128}
    (h : extend p claim = .ok extended) (message : List F128)
    (hlen : message.length = 2 ^ p.packedLog) :
    extended.length = 2 ^ p.packedLog ∧
    dot (· * ·) extended message = dot (· * ·) claim.weights.toList (Fixed.unmasked p message) := by
  have fits := occupied_le_of_extend h
  unfold extend at h
  split at h
  · cases h
  rename_i ok
  have hw : ¬ occupied p < p.dataWords := fun h => ok (.inr (.inl h))
  have hs : ¬ claim.weights.size < p.dataWords := fun h => ok (.inr (.inr (.inl h)))
  have hdata : (claim.weights.extract 0 p.dataWords).size = p.dataWords := by
    rw [Array.size_extract]; omega
  rw [F128.mulFast_eq_mul, Except.ok.injEq] at h
  subst extended
  have ht : (message.take (occupied p)).length = occupied p := by rw [List.length_take]; omega
  have size : (Mask.spreadWeights (· * ·) (maskLayout p)
      (claim.weights.extract 0 p.dataWords) (Fixed.copies p)).toList.length = occupied p := by
    rw [Array.length_toList, Mask.size_spreadWeights, hdata]
    change occupied p - p.dataWords + p.dataWords = _
    omega
  refine ⟨by rw [List.length_append, size, List.length_replicate]; omega, ?_⟩
  conv_lhs => rhs; rw [← List.take_append_drop (occupied p) message]
  rw [dot_append (size.trans ht.symm), dot_zero_suffix, add_zero,
    Mask.dot_spreadWeights _ _ _ _ (by
      rw [ht, hdata]; change occupied p ≤ occupied p - p.dataWords + p.dataWords; omega),
    hdata, show (claim.weights.extract 0 p.dataWords).toList = claim.weights.toList.take p.dataWords by
      simp [Array.toList_extract], Mask.dot_take_left (by simp)]
  rfl

theorem run_of_verify {key : Key} {inputs : List (List CompElliptic.Fields.Pasta.Fp)}
    {bytes : List UInt8} {foldRaise : ℕ} (h : verify key inputs bytes foldRaise = true) :
    (run key inputs bytes).runTables (tables key inputs bytes foldRaise).get = .ok () := by
  unfold verify at h
  replace h := (Bool.and_eq_true _ _ |>.mp h).2
  cases he : (run key inputs bytes).runTables (tables key inputs bytes foldRaise).get with
  | error err => rw [he] at h; cases h
  | ok value => rfl

theorem of_verify {key : Key} {inputs : List (List CompElliptic.Fields.Pasta.Fp)}
    {bytes : List UInt8} {foldRaise : ℕ} (h : verify key inputs bytes foldRaise = true) :
    ∃ params proof, parameters? key = some params ∧ bytes = encodeProof proof ∧
      proof.HasShape params.shape ∧ proof.Encodable ∧
      (check key params inputs proof).runTables (tables key inputs bytes foldRaise).get = .ok () := by
  replace h := run_of_verify h
  unfold run at h
  split at h
  · cases h
  · rename_i params hp
    split at h
    · cases h
    · rename_i proof hd
      obtain ⟨hb, _, hs, he⟩ := of_decodeProof hd
      exact ⟨params, proof, hp, hb, hs, he, h⟩

end PQZcash.Hinoki.Common

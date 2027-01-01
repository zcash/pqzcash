module

public import PQZcash.Hinoki.Complete.OpeningExchange
public import PQZcash.Hinoki.Complete.Siblings

@[expose] public section

/-!
# How many bytes the honest prover of the opening writes

The key bounds the length of the opening stream (`Beep.Policy.openingLengths`): after the ring
switch's part, BEEP's part has a fixed number of bytes (its field elements, two nonces for each
fold and for each level, and the second root), and then a number of hashes of 32 bytes within
bounds (a salt for each queried row, and the siblings of the two multiproofs). This file counts
what the honest prover of the opening (`Opening.Prover.exchange`) writes.

A field element is 16 bytes, a nonce 8 and a digest 32; samples and records write nothing.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Hinoki.Beep
open PQZcash.Hinoki.Complete.BeepStream

/-! ## The readers -/

/-- Provers of the opening in sequence write one after the other. -/
theorem bytes_bind {α β : Type} (P : BeepStream.Prover α) (Q : α → BeepStream.Prover β)
    (e : Exchange) : (P.bind Q e).bytes = (P e).bytes ++ (Q (P e).value (P e).next).bytes := rfl

/-- Field elements are 16 bytes each. -/
theorem length_fields (xs : List F128) (e : Exchange) :
    (BeepStream.Prover.fields xs e).bytes.length = 16 * xs.length := by
  simp only [BeepStream.Prover.fields]
  rw [length_flatten (width := 16) _ (fun m hm => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
    exact Bitz.length_fieldBytes x), List.length_map]
  ring

/-- Digests are 32 bytes each. -/
theorem length_hashes (ds : List Digest) (e : Exchange) :
    (BeepStream.Prover.hashes ds e).bytes.length = 32 * ds.length := by
  simp only [BeepStream.Prover.hashes]
  rw [length_flatten (width := 32) _ (fun m hm => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hm
    simp), List.length_map]
  ring

/-- A proof of work is a nonce of 8 bytes. -/
theorem length_work (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (bits : ℕ)
    (e : Exchange) : (BeepStream.Prover.work O nonce bits e).bytes.length = 8 := by
  simp [BeepStream.Prover.work]

/-- **A fold writes two evaluations for each point, the two coefficients, and two nonces.** -/
theorem length_fold (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (foldWork batchWork : ℕ)
    (basis : NovelBasis) (samples : ℕ) (first : Bool) (log : ℕ) (interleaved : Option ℕ)
    (weights message : List F128) (e : Exchange) :
    (Prover.fold O nonce foldWork batchWork basis samples first log interleaved weights message
      e).bytes.length = 16 * (2 * samples + 2) + 2 * 8 := by
  simp only [Prover.fold, bytes_bind, List.length_append, bytes_points, List.length_nil,
    length_fields, length_work, BeepStream.Prover.unless, BeepStream.Prover.pure,
    length_evaluationsOf, deepRows, List.length_map, length_points, List.length_cons]
  ring

/-- **The folds of a level write what their folds write.** -/
theorem length_folds_bytes (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    (foldWork batchWork : ℕ) (basis : NovelBasis) :
    ∀ (samples : List ℕ) (first : Bool) (log : ℕ) (interleaved : Option ℕ)
      (weights message : List F128) (e : Exchange),
      (Prover.folds O nonce foldWork batchWork basis samples first log interleaved weights message
        e).bytes.length = (samples.map fun s => 16 * (2 * s + 2) + 2 * 8).sum
  | [], _, _, _, _, _, _ => rfl
  | s :: rest, first, log, interleaved, weights, message, e => by
    simp only [Prover.folds, bytes_bind, List.length_append, length_fold,
      length_folds_bytes O nonce foldWork batchWork basis rest, BeepStream.Prover.pure,
      List.length_nil, List.map_cons, List.sum_cons]
    ring

/-- **The queries of a level write a nonce, the rows, the siblings that the walk reads, and a salt
for each row**, at positions that the verifier sampled: as many as the level asks for, under the
condition of the run, increasing and below the number of positions. -/
theorem length_queries (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    (attempts queryWork : ℕ) (security : Security) (root : Digest) (foldPoint : List F128)
    (claim : F128) (rowsP : List ℕ → BeepStream.Prover (List (List F128))) (row : ℕ → List F128)
    (salt : ℕ → Digest) (rowsBytes : List ℕ → ℕ)
    (hrows : ∀ indices e, (rowsP indices e).bytes.length = rowsBytes indices)
    (hpositions : 0 < security.positions) (e : Exchange)
    (hok : (Prover.queries O nonce attempts queryWork security root foldPoint claim rowsP row salt
      e).ok) :
    ∃ indices : List ℕ, indices.length = security.queries ∧ indices.Pairwise (· < ·)
      ∧ (∀ x ∈ indices, x < security.positions)
      ∧ (Prover.queries O nonce attempts queryWork security root foldPoint claim rowsP row salt
          e).bytes.length
        = 8 + rowsBytes indices + 32 * siblingCount security.positions.log2 indices
          + 32 * indices.length := by
  simp only [Prover.queries, BeepStream.Prover.bind, BeepStream.Prover.pure,
    BeepStream.Prover.modify, BeepStream.Prover.lift] at hok ⊢
  obtain ⟨-, hpos, -⟩ := hok
  have hlen := length_positions O security.positions security.queries attempts []
    (BeepStream.Prover.work O nonce queryWork e).next (Nat.zero_le _) hpos
  obtain ⟨hinc, hlt, -⟩ := value_positions O hpositions security.queries attempts []
    (BeepStream.Prover.work O nonce queryWork e).next (by simp) (by simp)
  refine ⟨_, hlen, hinc, hlt, ?_⟩
  simp only [List.length_append, length_work, bytes_positions, List.length_nil, hrows,
    length_hashes, length_allSiblings, List.length_map]
  ring

/-- **The rows of the first level are the field elements of the rows**, `lanes` for each. -/
theorem length_firstRows {row : ℕ → List F128} {lanes : ℕ} (hrow : ∀ p, (row p).length = lanes)
    (indices : List ℕ) (e : Exchange) :
    (Prover.firstRows row indices e).bytes.length = 16 * (indices.length * lanes) := by
  simp only [Prover.firstRows, bytes_bind, List.length_append, length_fields,
    BeepStream.Prover.pure, List.length_nil, Nat.add_zero]
  rw [length_flatten' _ (fun m hm => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hm
    exact hrow p), List.length_map]

/-- **The rows of the final level are the lanes that they do not leave out.** -/
theorem length_finalRows {foldBasis : List F128} {omitted : ℕ} {expected : List F128}
    {sent : List (List F128)} {width : ℕ} (hrow : ∀ r ∈ sent, r.length = width) (e : Exchange) :
    (Prover.finalRows foldBasis omitted expected sent e).bytes.length
      = 16 * (sent.length * width) := by
  simp only [Prover.finalRows]
  rw [length_flatten (width := 16) _ (fun m hm => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
    exact Bitz.length_fieldBytes x), List.length_map, length_flatten' _ hrow]
  ring

/-- **The second part of the exchange writes the second level's folds, the final message, and
the second level's queries**, with the lanes of its rows that they do not leave out, at positions
that the verifier sampled, under the conditions of the run. -/
theorem length_secondPart (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts : ℕ)
    {p : Policy} (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog) {second : Security}
    (hpos2 : 0 < second.positions) (claim : RingSwitch.PackedClaim)
    (extended bindingPoints : List F128) {message : List F128}
    (hmessage : message.length = 2 ^ p.packedLog) (salt : ℕ → Digest) (batch : List F128)
    {firstFolds : List Fold} (hfirstFolds : firstFolds.length = p.first.lanesLog) (root : Digest) (pinPoints pinClaims : List F128)
    (firstOpening : Merkle.Opening) (join : List F128) (e : Exchange)
    (hok : (Prover.secondPart O nonce attempts p second claim extended bindingPoints message salt
      batch firstFolds root pinPoints pinClaims firstOpening join e).ok) :
    ∃ indices : List ℕ, indices.length = second.queries ∧ indices.Pairwise (· < ·)
      ∧ (∀ x ∈ indices, x < second.positions)
      ∧ (Prover.secondPart O nonce attempts p second claim extended bindingPoints message salt
          batch firstFolds root pinPoints pinClaims firstOpening join e).bytes.length
        = ((foldSamples second p.secondLog p.second.lanesLog).map
              fun s => 16 * (2 * s + 2) + 2 * 8).sum
          + 16 * 2 ^ p.finalLog
          + (8 + 16 * (second.queries * (2 ^ p.second.lanesLog - 1))
            + 32 * siblingCount second.positions.log2 indices + 32 * second.queries) := by
  unfold Prover.secondPart at hok ⊢
  simp only [BeepStream.Prover.bind] at hok ⊢
  have hfl := length_folds_bytes O nonce second.foldWork second.batchWork
    (NovelBasis.new (· * ·) p.packedLog) (foldSamples second p.secondLog p.second.lanesLog) false
    p.secondLog none
    (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
      (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        (some (p.first.lanesLog - 1))
        (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints)) firstFolds)
      join pinPoints (firstOpening.rows.map (·.position)))
    (bindAll (· * ·) (foldPoint firstFolds) message) e
  have hfv := length_folds O nonce second.foldWork second.batchWork
    (NovelBasis.new (· * ·) p.packedLog) (foldSamples second p.secondLog p.second.lanesLog) false
    p.secondLog none
    (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
      (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        (some (p.first.lanesLog - 1))
        (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints)) firstFolds)
      join pinPoints (firstOpening.rows.map (·.position)))
    (bindAll (· * ·) (foldPoint firstFolds) message) e
  generalize Prover.folds O nonce second.foldWork second.batchWork
    (NovelBasis.new (· * ·) p.packedLog) (foldSamples second p.secondLog p.second.lanesLog) false
    p.secondLog none
    (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
      (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        (some (p.first.lanesLog - 1))
        (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints)) firstFolds)
      join pinPoints (firstOpening.rows.map (·.position)))
    (bindAll (· * ·) (foldPoint firstFolds) message) e = folds at hok hfl hfv ⊢
  rw [length_foldSamples] at hfv
  cases hom : omittedLane (Bitz.eqTable (· * ·) (foldPoint folds.value)).toList with
  | none => exact absurd (omittedLane_eqTable_isSome _) (by rw [hom]; simp)
  | some omitted =>
    simp only [hom, BeepStream.Prover.bind] at hok ⊢
    obtain ⟨-, -, hq2, -⟩ := hok
    have hbound : omitted < 2 ^ p.second.lanesLog := by
      rw [omittedLane, List.findIdx?_eq_some_iff_getElem] at hom
      obtain ⟨hlt, -⟩ := hom
      rw [Array.length_toList, RingSwitch.size_eqTable, foldPoint, List.length_map, hfv] at hlt
      exact hlt
    have hrow : ∀ indices : List ℕ, ∀ r ∈ indices.map (fun position =>
        (rowsAfter p firstFolds message position).eraseIdx omitted),
        r.length = 2 ^ p.second.lanesLog - 1 := by
      intro indices r hr
      obtain ⟨position, -, rfl⟩ := List.mem_map.mp hr
      rw [List.length_eraseIdx_of_lt (by rw [rowsAfter, length_codeRow]; exact hbound), rowsAfter,
        length_codeRow]
    obtain ⟨I2, hl2, hi2, hb2, hlen2⟩ := length_queries O nonce attempts p.queryWork second root
      _ _ _ (rowsAfter p firstFolds message) salt
      (fun indices => 16 * (indices.length * (2 ^ p.second.lanesLog - 1)))
      (fun indices e => by
        rw [length_finalRows (hrow indices), List.length_map]) hpos2 _ hq2
    refine ⟨I2, hl2, hi2, hb2, ?_⟩
    have hfinalLen : (bindAll (· * ·) (foldPoint folds.value)
        (bindAll (· * ·) (foldPoint firstFolds) message)).length = 2 ^ p.finalLog := by
      have hp1 : (foldPoint firstFolds).length = p.first.lanesLog := by
        rw [foldPoint, List.length_map, hfirstFolds]
      have hp2 : (foldPoint folds.value).length = p.second.lanesLog := by
        rw [foldPoint, List.length_map, hfv]
      have hinner := length_bindAll (foldPoint firstFolds) (by omega) hmessage
      rw [length_bindAll (foldPoint folds.value) (log := p.packedLog - (foldPoint firstFolds).length)
        (by omega) hinner, hp1, hp2, Policy.finalLog]
      congr 1
      omega
    simp only [List.length_append, hfl, length_fields, BeepStream.Prover.pure, List.length_nil,
      Nat.add_zero, hfinalLen]
    rw [hlen2, hl2]
    ring

/-- **The exchange writes BEEP's part of the opening stream**: its fixed bytes (the field
elements of the folds, of the evaluations that bind the second level, of the queried rows and of
the final message, the nonces, and the second root), and a salt and the siblings of each level's
multiproof, at positions that the verifier sampled, under the conditions of the run. -/
theorem length_exchange (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts : ℕ)
    {p : Policy} (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog)
    {first second : Security} (hpos1 : 0 < first.positions) (hpos2 : 0 < second.positions)
    (claim : RingSwitch.PackedClaim) (extended bindingPoints message : List F128)
    (hmessage : message.length = 2 ^ p.packedLog) (firstSalt secondSalt : ℕ → Digest)
    (e : Exchange)
    (hok : (Prover.exchange O nonce attempts p first second claim extended bindingPoints message
      firstSalt secondSalt e).ok) :
    ∃ firstIndices secondIndices : List ℕ,
      firstIndices.length = first.queries ∧ firstIndices.Pairwise (· < ·)
        ∧ (∀ x ∈ firstIndices, x < first.positions)
        ∧ secondIndices.length = second.queries ∧ secondIndices.Pairwise (· < ·)
        ∧ (∀ x ∈ secondIndices, x < second.positions)
        ∧ (Prover.exchange O nonce attempts p first second claim extended bindingPoints message
            firstSalt secondSalt e).bytes.length
          = 8 + ((foldSamples first p.packedLog p.first.lanesLog).map
                fun s => 16 * (2 * s + 2) + 2 * 8).sum
            + 32 + 16 * second.bindingSamples p.secondLog
            + (8 + 16 * (first.queries * 2 ^ p.first.lanesLog)
              + 32 * siblingCount first.positions.log2 firstIndices + 32 * first.queries)
            + 8 + ((foldSamples second p.secondLog p.second.lanesLog).map
                fun s => 16 * (2 * s + 2) + 2 * 8).sum
            + 16 * 2 ^ p.finalLog
            + (8 + 16 * (second.queries * (2 ^ p.second.lanesLog - 1))
              + 32 * siblingCount second.positions.log2 secondIndices + 32 * second.queries) := by
  unfold Prover.exchange at hok ⊢
  simp only [BeepStream.Prover.bind] at hok
  obtain ⟨-, -, -, -, -, -, hq1, -, -, hsp⟩ := hok
  simp only [bytes_bind, List.length_append, length_work, bytes_points, List.length_nil,
    length_folds_bytes, length_hashes, List.length_singleton, length_fields, List.length_map,
    length_points]
  obtain ⟨I1, hl1, hi1, hb1, hlen1⟩ := length_queries O nonce attempts p.queryWork first claim.root
    _ _ (Prover.firstRows (firstRow p message)) (firstRow p message) firstSalt
    (fun indices => 16 * (indices.length * 2 ^ p.first.lanesLog))
    (fun indices e => length_firstRows (fun pos => length_codeRow _ _ _ _ _) indices e) hpos1 _ hq1
  rw [hlen1, hl1]
  obtain ⟨I2, hl2, hi2, hb2, hlen2⟩ := length_secondPart O nonce attempts hfolds hpos2 claim extended
    bindingPoints hmessage secondSalt _
    (by rw [length_folds, length_foldSamples]) _ _ _ _ _ _ hsp
  refine ⟨I1, I2, hl1, hi1, hb1, hl2, hi2, hb2, ?_⟩
  rw [hlen2]
  ring

/-- The bytes of a level's folds are the fields that the key counts for them, and two nonces each. -/
theorem sum_foldBytes (s : Security) (log lanesLog : ℕ) :
    ((foldSamples s log lanesLog).map fun n => 16 * (2 * n + 2) + 2 * 8).sum
      = 16 * Policy.foldViews s log lanesLog + 16 * lanesLog := by
  unfold foldSamples Policy.foldViews
  induction lanesLog with
  | zero => rfl
  | succ l ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_append, List.sum_append,
      List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- **The opening stream that the honest provers write is one that the key takes**, after the
`before` bytes of the ring switch's part: its fixed bytes, and as many hashes as the salts and the
siblings of the two levels, within the key's bounds, for a policy that passes the check of its
levels, under the conditions of the run. -/
theorem takes_exchange (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts : ℕ)
    {p : Policy} (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog)
    (hlevels : p.levelsCheck = true) (claim : RingSwitch.PackedClaim)
    (extended bindingPoints message : List F128) (hmessage : message.length = 2 ^ p.packedLog)
    (firstSalt secondSalt : ℕ → Digest) (e : Exchange) (before : ℕ)
    (hok : (Prover.exchange O nonce attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints message firstSalt secondSalt e).ok) :
    (p.openingLengths before).takes (before + (Prover.exchange O nonce attempts p p.firstSecurity
      p.secondSecurity claim extended bindingPoints message firstSalt secondSalt e).bytes.length)
      = true := by
  obtain ⟨hpow1, htwo1, hq1, hpow2, htwo2, hq2⟩ := (Policy.levelsCheck_iff p).mp hlevels
  obtain ⟨I1, I2, hl1, hi1, hb1, hl2, hi2, hb2, hlen⟩ := length_exchange O nonce attempts hfolds
    (by omega) (by omega) claim extended bindingPoints message hmessage firstSalt secondSalt e hok
  have hH1 : 1 ≤ p.firstSecurity.positions.log2 := by
    by_contra h
    rw [show p.firstSecurity.positions.log2 = 0 by omega, pow_zero] at hpow1
    omega
  have hH2 : 1 ≤ p.secondSecurity.positions.log2 := by
    by_contra h
    rw [show p.secondSecurity.positions.log2 = 0 by omega, pow_zero] at hpow2
    omega
  have hs1 := siblingCount_mem_bounds hH1 (by intro h; rw [h] at hl1; simp at hl1; omega) hi1
    (fun x hx => by rw [← hpow1]; exact hb1 x hx)
  have hs2 := siblingCount_mem_bounds hH2 (by intro h; rw [h] at hl2; simp at hl2; omega) hi2
    (fun x hx => by rw [← hpow2]; exact hb2 x hx)
  rw [hl1, ← hpow1] at hs1
  rw [hl2, ← hpow2] at hs2
  rw [OpeningLengths.takes_iff]
  refine ⟨p.firstSecurity.queries + siblingCount p.firstSecurity.positions.log2 I1
    + p.secondSecurity.queries + siblingCount p.secondSecurity.positions.log2 I2, ?_, ?_, ?_⟩
  · simp only [Policy.openingLengths]
    omega
  · simp only [Policy.openingLengths]
    omega
  · rw [hlen, sum_foldBytes, sum_foldBytes]
    simp only [Policy.openingLengths, Policy.viewCount]
    generalize p.firstSecurity.queries * 2 ^ p.first.lanesLog = A
    generalize p.secondSecurity.queries * (2 ^ p.second.lanesLog - 1) = B
    generalize 2 ^ p.finalLog = C
    omega

end PQZcash.Hinoki.Complete.Opening

module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties

@[expose] public section

/-!
# The place of the opening's second root

The opening's transcript absorbs the root of the second level after the folds of the first
level. The ties read that root from the bytes of a later query, at a fixed place
(`ownRootOf offset`), and take as a hypothesis that the place is right: `SecondRootAt p offset`
says that the transcript holds `offset - 9` bytes when it comes to the root. This file proves
it, for the number `secondRootOffset p`, for every policy.

## The count

A step of the transcript takes 9 bytes for its tag and its length, and then its payload
(`Transcript.Entry.length_bytes`). So each step of the exchange adds a number of bytes that
does not depend on what the prover sent or on what the oracle answered:

* a proof of work absorbs a nonce of 8 bytes: 17 bytes (`size_work`);
* a sampled field element has 16 bytes: 25 bytes each (`size_points`);
* a field element that is read has 16 bytes: 25 bytes each (`size_fields`);
* a fold with `samples` points samples them, reads two evaluations for each and two
  coefficients, and samples one challenge and `samples + 1` batching challenges, each of the
  two behind a proof of work: `100 * samples + 134` bytes (`foldBytes`, `size_fold`).

The header has the root, the frame, the number of data words, the seed, the binding
evaluations and the context, then the weights and the target: `221 + 25 * 2 ^ packedLog` bytes
for weights of the whole committed message (`headerBytes`, `length_encode_header`). After it
come the first proof of work, the first batch of three elements, and the folds of the first
level. The root is 9 bytes after all of these (`secondRootOffset`).

## What is proved, and what is not

Proved: `secondRootAt`, for every policy. So the hypothesis `SecondRootAt` of the opening's
ties can be met, with this number. Nothing here says that the Rust's transcript has these
bytes: the count is of `Transcript.encode`, which is the Lean verifier's.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Fold Policy points work pieces fields fold folds foldSamples header
  policyHeader result_refuseFor)
open Bitz (fieldBytes)

/-! ## The bytes that a step adds -/

/-- The number of bytes of the steps of a state's transcript. -/
def size (s : Exchange) : ℕ := (Transcript.encode s.transcript.history).length

/-- The bytes of two lists of steps, one after the other, are those of each. -/
theorem length_encode_append (a b : List Transcript.Entry) :
    (Transcript.encode (a ++ b)).length
      = (Transcript.encode a).length + (Transcript.encode b).length := by
  rw [Transcript.encode, List.flatMap_append, List.length_append]
  rfl

/-- The bytes of one step. -/
theorem length_encode_singleton (entry : Transcript.Entry) :
    (Transcript.encode [entry]).length = entry.payload.length + 9 := by
  rw [Transcript.encode, List.flatMap_singleton, Transcript.Entry.length_bytes]

/-- **A proof of work adds 17 bytes**: its nonce, of 8 bytes. -/
theorem size_work {O : blake3.Tables} {bits : ℕ} {s s' : Exchange} {a : PUnit}
    (h : (work bits).result O s = .ok (a, s')) : size s' = size s + 17 := by
  obtain ⟨nonce, hs', -⟩ := walk_work (Stepped.of_result h)
  unfold size
  rw [hs']
  change (Transcript.encode (s.transcript.history ++ [.absorbed (encodeU64 nonce.toNat)])).length
    = _
  rw [length_encode_append, length_encode_singleton]
  change _ + ((encodeU64 nonce.toNat).length + 9) = _
  rw [length_encodeU64]

/-- The transcript after `count` samples has 25 bytes more for each. -/
theorem length_encode_afterBlock (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    (Transcript.encode (afterBlock O t count).history).length
      = (Transcript.encode t.history).length + 25 * count
  | 0, _ => rfl
  | count + 1, t => by
    change (Transcript.encode (afterBlock O ((t.sample 16).runTables O).2 count).history).length
      = _
    rw [length_encode_afterBlock O count, Transcript.history_sample, length_encode_append,
      length_encode_singleton]
    change _ + (((t.sample 16).runTables O).1.toList.length + 9) + _ = _
    rw [Vector.length_toList]
    omega

/-- **Sampling `count` elements adds 25 bytes for each.** -/
theorem size_points {O : blake3.Tables} {count : ℕ} {s s' : Exchange} {a : List F128}
    (h : (points count).result O s = .ok (a, s')) : size s' = size s + 25 * count := by
  rw [result_points, Except.ok.injEq, Prod.mk.injEq] at h
  unfold size
  rw [← h.2]
  exact length_encode_afterBlock O count s.transcript

/-- **Reading `count` messages of `width` bytes adds `width + 9` bytes for each.** -/
theorem size_pieces {O : blake3.Tables} {width count : ℕ} {s s' : Exchange}
    {read : List (List UInt8)} (h : (pieces width count).result O s = .ok (read, s')) :
    size s' = size s + count * (width + 9) := by
  obtain ⟨hs', hlength, hwidth⟩ := walk_pieces h
  unfold size
  rw [hs']
  change (Transcript.encode (s.transcript.history ++ read.map .absorbed)).length = _
  rw [length_encode_append, Transcript.length_encode_absorbed, ← hlength,
    List.map_congr_left fun piece hpiece => by rw [hwidth piece hpiece], List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- **Reading `count` field elements adds 25 bytes for each.** -/
theorem size_fields {O : blake3.Tables} {count : ℕ} {s s' : Exchange} {values : List F128}
    (h : (fields count).result O s = .ok (values, s')) : size s' = size s + 25 * count := by
  unfold fields at h
  obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2, size_pieces hread, Nat.mul_comm]

/-- The number of bytes that a fold with `samples` points adds. -/
def foldBytes (samples : ℕ) : ℕ := 100 * samples + 134

/-- **A fold adds `foldBytes` bytes**, for the number of its points. -/
theorem size_fold {O : blake3.Tables} {foldWork batchWork samples : ℕ} {first : Bool}
    {s s' : Exchange} {f : Fold}
    (h : (fold foldWork batchWork samples first).result O s = .ok (f, s')) :
    size s' = size s + foldBytes samples := by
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
    rw [← h.2, size_points h₇, size_work h₆, size_points h₅, size_work h₄, size_fields h₃,
      size_fields h₂, size_points h₁, foldBytes]
    omega

/-- **The folds of a level add `foldBytes` bytes each.** -/
theorem size_folds {O : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {s s' : Exchange} {fs : List Fold},
      (folds foldWork batchWork samples first).result O s = .ok (fs, s') →
      size s' = size s + (samples.map foldBytes).sum
  | [], _, s, s', fs, h => by
    rw [folds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  | samples :: rest, first, s, s', fs, h => by
    rw [folds] at h
    obtain ⟨head, s₁, h₁, h⟩ := Step.of_result_bind h
    obtain ⟨tail, s₂, h₂, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, size_folds h₂, size_fold h₁, List.map_cons, List.sum_cons, Nat.add_assoc]

/-! ## The header -/

/-- The number of bytes of the opening's header, with weights for the whole committed
message. -/
def headerBytes (p : Policy) : ℕ := 221 + 25 * 2 ^ p.packedLog

/-- **The header has `headerBytes` bytes**, with weights for the whole committed message. -/
theorem length_encode_header (p : Policy) (claim : PackedClaim) {extended : List F128}
    (hextended : extended.length = 2 ^ p.packedLog) :
    (Transcript.encode
        ((Transcript.new .opening).absorbAll (header p claim extended)).history).length
      = headerBytes p := by
  have hweights : ((extended.map fieldBytes).map (·.length + 9)).sum = 25 * extended.length := by
    rw [List.map_map, List.map_congr_left (g := fun _ => 25) fun x _ => by simp [fieldBytes],
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  rw [history_header, Transcript.length_encode_absorbed, header, policyHeader, List.map_append,
    List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append, hweights,
    hextended, headerBytes]
  simp [fieldBytes, length_encodeU64]
  omega

/-! ## The second root -/

/-- **The place of the opening's second root** in the bytes of a later query: after the
header, the first proof of work, the first batch, the folds of the first level, and the 9
bytes that frame the root. -/
def secondRootOffset (p : Policy) : ℕ :=
  headerBytes p + 17 + 75
    + ((foldSamples p.firstSecurity p.packedLog p.first.lanesLog).map foldBytes).sum + 9

/-- **The second root is at `secondRootOffset`**, for every policy: in an accepted exchange
from the opening's header, with weights for the whole committed message and two binding
points, the transcript holds that many bytes less 9 when it comes to the root of the second
level. -/
theorem secondRootAt (p : Policy) : SecondRootAt p (secondRootOffset p) := by
  intro O known attempts claim extended bindingPoints e m st hpoints hextended he hran
  have hstart : size e = headerBytes p := by
    unfold size
    rw [he]
    exact length_encode_header p claim hextended
  have hwork := size_work hran.firstWork.result
  have hbatch := size_points hran.batch.result
  have hfolds := size_folds hran.firstFolds.result
  rw [hpoints] at hbatch
  change size st.folded + 9 = _
  rw [hfolds, hbatch, hwork, hstart, secondRootOffset]

end PQZcash.Hinoki.Composition.Opening

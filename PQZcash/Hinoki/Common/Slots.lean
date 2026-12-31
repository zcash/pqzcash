module

public import PQZcash.Hinoki.Common.Prefix

@[expose] public section

/-!
# Locating S1 opening challenges in the transcript

Only work nonces contribute eight-byte messages after the opening header.
Count them to locate each block before looking at its answer. A batch and
the following DEEP points have the same count and can use the same block.
-/

namespace PQZcash.Hinoki.Common

open CompPoly CompPoly.DelimitedCodec PQZcash.Fields Beep Beep.Analysis
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Composition.Opening
  (FoldsAt FoldStation walk_work walk_pieces Stepped sampledWith
   afterBlock_eq_sampledWith result_points positions_of_le result_positions_zero
   result_positions_succ)

namespace History

def isNonce : Transcript.Entry → Bool
  | .absorbed bytes => bytes.length == 8
  | .sampled _ => false

def nonces (t : Transcript) : ℕ := t.history.countP isNonce

theorem nonces_work (t : Transcript) (nonce : UInt64) :
    nonces (afterWork t nonce) = nonces t + 1 := by
  simp [nonces, afterWork, Transcript.absorb, isNonce, length_encodeU64]

theorem nonces_sampled (t : Transcript) (xs : List F128) :
    nonces (sampledWith t xs) = nonces t := by
  simp [nonces, sampledWith, List.countP_eq_zero, isNonce]

variable {O : blake3.Tables} {a b : Exchange} {n m k : ℕ}

private theorem of_work {u} (h : (work n).result O a = .ok (u, b)) :
    nonces b.transcript = nonces a.transcript + 1 := by
  obtain ⟨nonce, eq, -⟩ := walk_work (Stepped.of_result h)
  rw [eq, nonces_work]

private theorem of_pieces {xs} (hn : n ≠ 8)
    (h : (pieces n m).result O a = .ok (xs, b)) :
    nonces b.transcript = nonces a.transcript := by
  obtain ⟨eq, -, hw⟩ := walk_pieces h
  rw [eq]
  simp only [nonces, Transcript.absorbAll, List.countP_append, Nat.add_eq_left,
    List.countP_eq_zero]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp [isNonce, hw y hy, hn]

private theorem of_fields {xs} (h : (fields n).result O a = .ok (xs, b)) :
    nonces b.transcript = nonces a.transcript := by
  unfold fields at h
  obtain ⟨_, _, hp, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2, of_pieces (by decide) hp]

private theorem of_hashes {xs} (h : (hashes n).result O a = .ok (xs, b)) :
    nonces b.transcript = nonces a.transcript := by
  unfold hashes at h
  obtain ⟨_, _, hp, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2, of_pieces (by decide) hp]

private theorem of_points {xs} (h : (points n).result O a = .ok (xs, b)) :
    nonces b.transcript = nonces a.transcript := by
  rw [result_points, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact (congrArg nonces (afterBlock_eq_sampledWith O n _)).trans (nonces_sampled _ _)

private theorem of_positions {found xs}
    (h : (positions n m found k).result O a = .ok (xs, b)) :
    nonces b.transcript = nonces a.transcript := by
  induction k generalizing a found with
  | zero =>
    by_cases done : m ≤ found.length
    · rw [positions_of_le done, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2]
    exact absurd h (result_positions_zero done _ _ _ _)
  | succ k ih =>
    by_cases done : m ≤ found.length
    · rw [positions_of_le done, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2]
    rw [result_positions_succ done] at h
    rw [ih h]
    change nonces ⟨a.transcript.context, a.transcript.history ++
      [.sampled ((a.transcript.sample 16).runTables O).1.toList]⟩ = _
    simp [nonces, isNonce]

private theorem of_first {policy : Policy} {sec : Security} {root : Digest} {o}
    (h : (Common.firstQueries policy sec root).result O a = .ok (o, b)) :
    nonces b.transcript = nonces a.transcript + 1 := by
  unfold Common.firstQueries at h
  obtain ⟨_, _, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₂, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₃, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₄, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, hn, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, hok, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hn hok
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2, ← hok.2, ← hn.2, of_hashes h₄, of_fields h₃, of_positions h₂, of_work h₁]

private theorem of_fold {first f}
    (h : (fold n m k first).result O a = .ok (f, b)) :
    nonces b.transcript = nonces a.transcript + 2 := by
  unfold fold at h
  obtain ⟨_, _, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₂, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₃, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₄, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₅, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    cases h
  obtain ⟨_, _, h₆, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₇, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2, of_points h₇, of_work h₆, of_points h₅, of_work h₄, of_fields h₃,
    of_fields h₂, of_points h₁]

private theorem of_folds {samples first fs}
    (h : (folds n m samples first).result O a = .ok (fs, b)) :
    nonces b.transcript = nonces a.transcript + 2 * samples.length := by
  induction samples generalizing a b first fs with
  | nil =>
    rw [folds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    simp [h.2]
  | cons k ks ih =>
    rw [folds] at h
    obtain ⟨_, _, hf, h⟩ := Step.of_result_bind h
    obtain ⟨_, _, hr, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, ih hr, of_fold hf, List.length_cons]
    omega

private theorem of_at {samples first fs} (h : FoldsAt O n m samples first a fs k b) :
    nonces b.transcript = nonces a.transcript + 2 * k := by
  induction k generalizing a samples first fs with
  | zero =>
    cases samples <;> simp only [FoldsAt] at h
    simp [h]
  | succ k ih =>
    cases samples <;> cases fs <;> simp only [FoldsAt] at h
    obtain ⟨_, hf, rest⟩ := h
    rw [ih rest, of_fold hf]
    omega

private theorem of_station {part} (h : FoldStation O n m a part b) :
    nonces b.transcript = nonces a.transcript + (match part with
      | .batch => 1 | _ => 0) := by
  cases part with
  | points => exact congrArg (fun x : Exchange => nonces x.transcript) (show b = a from h)
  | challenge =>
    obtain ⟨_, _, _, _, _, hp, he, hf⟩ := h
    rw [of_fields hf, of_fields he, of_points hp]
    rfl
  | batch =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hp, he, hf, hw, hc⟩ := h
    rw [of_points hc, of_work hw, of_fields hf, of_fields he, of_points hp]

/-- The station before a work test precedes its block by one nonce. -/
def ahead : Round → ℕ
  | .pin | .fold _ _ .points => 0
  | _ => 1

theorem Ran.nonceCount {known p claim points e msg st r}
    (run : Ran O known p claim points e msg st) (station : Station O p e msg st r a) :
    nonces a.transcript + ahead r = nonces e.transcript + p.nonceCount r := by
  obtain ⟨_, root, -⟩ := run.root
  obtain ⟨_, final, -⟩ := run.final
  have batched := of_points run.batch.result
  rw [of_work run.firstWork.result] at batched
  have rooted := of_hashes root.result
  rw [of_folds run.firstFolds.result, batched, foldSamples, List.length_map,
    List.length_range] at rooted
  have claimed := of_fields run.pinClaims.result
  rw [of_points run.pin.result, rooted] at claimed
  have queried := of_first run.firstQueries.result
  rw [claimed] at queried
  have joined := of_points run.join.result
  rw [of_work run.joinWork.result, queried] at joined
  have last := of_fields final.result
  rw [of_folds run.secondFolds.result, joined, foldSamples, List.length_map,
    List.length_range] at last
  cases r with
  | binding => cases station
  | fold tier i part =>
    cases tier <;> obtain ⟨_, ha, hs⟩ := station <;> rw [of_station hs, of_at ha] <;>
      cases part <;> simp only [ahead, Schedule.nonceCount] <;> simp only [joined, batched] <;> omega
  | queries tier =>
    cases tier <;> simp only [Station] at station <;>
      simp only [station, ahead, Schedule.nonceCount, last, claimed] <;> omega
  | batch | join | pin =>
    simp only [Station] at station
    simp only [station, ahead, Schedule.nonceCount, queried, rooted]
    all_goals omega

end History

def bodyNonces (key : Key) (t : Transcript) : ℕ :=
  let len := (key.ringSwitchSetup?.map History.headerLength).getD 0
  History.nonces t - (t.history.take len).countP History.isNonce

theorem Trace.nonceCount {α : Type} {key params s} {G : Blake3Comp α} {O st ext r a}
    (h : Trace key params s G O st ext)
    (station : History.Station O params.schedule (startOf params s) s.opened.messages st r a)
    (t : Transcript) {trail}
    (hist : t.history = (openingHeader params s.switched).map .absorbed ++ trail)
    (hn : History.nonces t = History.nonces a.transcript + History.ahead r) :
    bodyNonces key t = params.schedule.nonceCount r := by
  obtain ⟨_, _, accepted⟩ := h.accepted
  obtain ⟨_, hs⟩ := h.setup
  have len : ((openingHeader params s.switched).map Transcript.Entry.absorbed).length =
      (key.ringSwitchSetup?.map History.headerLength).getD 0 := by
    rw [List.length_map, History.length_of_header accepted hs, hs]
    rfl
  dsimp only [bodyNonces]
  rw [hn, h.ran.nonceCount station, hist, List.take_left' len]
  exact Nat.add_sub_cancel_left _ _

end PQZcash.Hinoki.Common

module

public import PQZcash.Hinoki.Common.Challenges
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Parse

@[expose] public section

/-!
# Transcript states of an accepted S1 opening

Record the intermediate states together with their queries. Use the same
fold and position readers as the original opening, omitting the first
tree's salts and restoring the missing zeros after the last fold.
-/

namespace PQZcash.Hinoki.Common.History

open CompPoly PQZcash.Fields Beep
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition.Opening
  (Stepped Stations Reader Parses FoldsAt FoldStation readPositionsAll
   readWork readFields readHashes
   parses_positions parses_work parses_fields parses_hashes parses_of_keeps)
open RingSwitch (PackedClaim)

structure Ran (O : blake3.Tables) (known : List blake3.Query) (sch : Schedule)
    (claim : PackedClaim) (bindingPoints : List F128) (e : Exchange)
    (m : Messages) (st : Stations) : Prop where
  /-- The first proof of work. -/
  firstWork : Stepped O known (work sch.first.batchWork) e ⟨⟩ st.worked
  /-- The first batch. -/
  batch : Stepped O known (points (bindingPoints.length + 1)) st.worked m.folded.batch
    st.batched
  /-- The folds of the first level. -/
  firstFolds : Stepped O known (folds sch.first.foldWork sch.first.batchWork
    (foldSamples sch.first sch.policy.packedLog sch.policy.first.lanesLog) true)
    st.batched m.folded.first st.folded
  /-- The root of the second level. -/
  root : ∃ roots, Stepped O known (hashes 1) st.folded roots st.rooted
    ∧ m.folded.root = roots.headD (Vector.replicate 32 0)
  /-- The points that bind the second level. -/
  pin : Stepped O known (points (sch.second.bindingSamples sch.policy.secondLog)) st.rooted
    m.folded.pinPoints st.pinned
  /-- The evaluations at those points. -/
  pinClaims : Stepped O known (fields m.folded.pinPoints.length) st.pinned m.folded.pinClaims
    st.claimed
  /-- The queries of the first level. -/
  firstQueries : Stepped O known (Common.firstQueries sch.policy sch.first claim.root)
    st.claimed m.folded.opening st.queried
  /-- The proof of work of the batch between the levels. -/
  joinWork : Stepped O known (work sch.second.batchWork) st.queried ⟨⟩ st.joining
  /-- The batch between the levels. -/
  join : Stepped O known
    (points (1 + m.folded.pinClaims.length + m.folded.opening.rows.length)) st.joining
    m.folded.join st.joined
  /-- The folds of the second level. -/
  secondFolds : Stepped O known (folds sch.second.foldWork sch.second.batchWork
    (foldSamples sch.second sch.policy.secondLog sch.policy.second.lanesLog) false)
    st.joined m.folded.second st.refolded
  /-- The final message. -/
  final : ∃ sent, Stepped O known (fields sch.finalWords) st.refolded sent st.final ∧
    m.folded.final = sent ++ List.replicate (2 ^ sch.policy.finalLog - sch.finalWords) 0
  /-- The queries of the second level, which come last. -/
  secondQueries : ∃ last rows, Stepped O known
    (Beep.queries bounds.samples sch.policy.queryWork sch.second m.folded.root (foldPoint m.folded.second)
      (m.folded.secondClaim F128.mulFast claim.target claim.bindingValues) rows)
    st.final m.opening last

variable {O : blake3.Tables} {known : List blake3.Query} {sch : Schedule}
    {claim : PackedClaim} {bindingPoints extended : List F128}
    {e last : Exchange} {m : Messages} {st : Stations}

theorem ran_of_exchange
    (h : Stepped O known (Common.exchange sch claim extended bindingPoints) e m last) :
    ∃ st, Ran O known sch claim bindingPoints e m st := by
  simp only [Common.exchange] at h
  obtain ⟨worked, s₁, h₁, h⟩ := h.bind
  obtain ⟨batch, s₂, h₂, h⟩ := h.bind
  obtain ⟨firstFolds, s₃, h₃, h⟩ := h.bind
  rcases h.of_ite with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, _, fail, -⟩ := h.bind
    have bad := fail.result
    rw [result_refuseFor] at bad
    cases bad
  obtain ⟨roots, s₄, h₄, h⟩ := h.bind
  obtain ⟨pinPoints, s₅, h₅, h⟩ := h.bind
  obtain ⟨pinClaims, s₆, h₆, h⟩ := h.bind
  obtain ⟨firstOpening, s₇, h₇, h⟩ := h.bind
  obtain ⟨joined, s₈, h₈, h⟩ := h.bind
  obtain ⟨join, s₉, h₉, h⟩ := h.bind
  obtain ⟨secondFolds, s₁₀, h₁₀, h⟩ := h.bind
  obtain ⟨final, s₁₁, h₁₁, h⟩ := h.bind
  rcases h.of_ite with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, _, fail, -⟩ := h.bind
    have bad := fail.result
    rw [result_refuseFor] at bad
    cases bad
  obtain ⟨_, s₁₂, h₁₂, h⟩ := h.bind
  obtain ⟨_, _, _, h⟩ := h.bind
  have result := h.result
  split at result
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind result
    rw [result_refuseFor] at fail
    cases fail
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at result
  obtain ⟨rfl, -⟩ := result
  exact ⟨⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁⟩,
    ⟨h₁, h₂, h₃, ⟨roots, h₄, rfl⟩, h₅, h₆, h₇, h₈, h₉, h₁₀, ⟨final, h₁₁, rfl⟩,
      ⟨s₁₂, _, h₁₂⟩⟩⟩

def readFirst (p : Policy) (sec : Security) : Reader Merkle.Opening :=
  readWork.bind fun _ => (readPositionsAll sec.positions sec.queries []).bind fun indices =>
    (readFields (sec.queries * 2 ^ p.first.lanesLog)).bind fun values =>
      (readHashes (siblingCount sec.positions.log2 indices)).bind fun siblings =>
        let rows := cut (2 ^ p.first.lanesLog) sec.queries values
        Reader.pure ⟨openedRows indices rows
          (List.replicate indices.length (Vector.replicate 32 0)), siblings⟩

theorem parses_first (p : Policy) (sec : Security) (root : Digest) :
    Parses (readFirst p sec) (Common.firstQueries p sec root) := by
  unfold Common.firstQueries readFirst
  refine (parses_work _).bind fun _ => (parses_positions _ _ _ _).bind fun indices =>
    (parses_fields _).bind fun values => (parses_hashes _).bind fun siblings => ?_
  refine parses_of_keeps _ fun O s a s' h => ?_
  obtain ⟨_, _, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₂, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at h₁ h₂
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1, ← h.2, ← h₂.2, ← h₁.2]
  exact ⟨rfl, rfl⟩

def Station (O : blake3.Tables) (p : Schedule) (e : Exchange) (m : Messages) (st : Stations) :
    Round → Exchange → Prop
  | .binding, _ => False
  | .batch, s => s = e
  | .fold .first index part, s => ∃ t,
    FoldsAt O p.first.foldWork p.first.batchWork
        (foldSamples p.first p.policy.packedLog p.policy.first.lanesLog) true st.batched
        m.folded.first index t
      ∧ FoldStation O p.first.foldWork
        ((foldSamples p.first p.policy.packedLog p.policy.first.lanesLog).getD index 0) t part s
  | .pin, s => s = st.rooted
  | .queries .first, s => s = st.claimed
  | .join, s => s = st.queried
  | .fold .second index part, s => ∃ t,
    FoldsAt O p.second.foldWork p.second.batchWork
        (foldSamples p.second p.policy.secondLog p.policy.second.lanesLog) false st.joined
        m.folded.second index t
      ∧ FoldStation O p.second.foldWork
        ((foldSamples p.second p.policy.secondLog p.policy.second.lanesLog).getD index 0) t part s
  | .queries .second, s => s = st.final

end PQZcash.Hinoki.Common.History

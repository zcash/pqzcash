module

public import PQZcash.Hinoki.Common.Verifier
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Exchange
public import PQZcash.Hinoki.Soundness.Join.Opening.Run

@[expose] public section

/-!
# What the S1 opening checked

The first tree authenticates the row bytes alone. The second authenticates
the reconstructed rows with their salts. The verifier uses the zero suffix
in the final equation and consumes the entire stream.
-/

namespace PQZcash.Hinoki.Common

open Beep PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {O : blake3.Tables} {before last : Exchange}

/-- The first tree has an unsalted multiproof of exactly the requested
number of complete rows. The zeros in the shared row type are placeholders. -/
def FirstVerified (O : blake3.Tables) (p : Policy) (s : Security) (root : Digest)
    (o : Merkle.Opening) : Prop :=
  ∃ indices rows, indices.length = s.queries ∧ rows.length = indices.length ∧
    (∀ row ∈ rows, row.length = 2 ^ p.first.lanesLog) ∧
    o.rows = openedRows indices rows (List.replicate indices.length (Vector.replicate 32 0)) ∧
    (Merkle.verify root s.positions.log2 (((indices.zip rows).mapM' leaf).runTables O)
      o.siblings).runTables O = true

theorem of_firstQueries {p : Policy} {s : Security} {root : Digest} {o : Merkle.Opening}
    (h : (firstQueries p s root).result O before = .ok (o, last)) :
    FirstVerified O p s root o := by
  unfold firstQueries at h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨indices, _, hi, h⟩ := Step.of_result_bind h
  obtain ⟨values, _, hv, h⟩ := Step.of_result_bind h
  obtain ⟨siblings, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨nodes, _, hn, h⟩ := Step.of_result_bind h
  obtain ⟨ok, _, hok, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hn hok
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  · rename_i good
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have hlen := of_positions hi (Nat.zero_le _)
    refine ⟨indices, cut _ s.queries values, hlen, ?_, ?_, rfl, ?_⟩
    · rw [length_cut, hlen]
    · exact length_of_mem_cut (by rw [of_fields hv])
    · rw [hn.1, hok.1]
      simpa using good

open Beep.Analysis

structure Opened (O : blake3.Tables) (s : Schedule) (claim : RingSwitch.PackedClaim)
    (extended binding : List F128) (m : Messages) : Prop where
  shape : Shape s.policy s.first s.second binding m
  nonzero : ∀ f ∈ m.folded.first, f.challenge ≠ 0
  first : FirstVerified O s.policy s.first claim.root m.folded.opening
  final : ∃ sent, sent.length = s.finalWords ∧
    m.folded.final = sent ++ List.replicate (2 ^ s.policy.finalLog - s.finalWords) 0
  equation : m.folded.opens (· * ·) s.policy claim extended binding = true
  secondCount : m.opening.rows.length = s.second.queries
  secondRows : ∀ row ∈ m.opening.rows, row.row.length = 2 ^ s.policy.second.lanesLog ∧
    dot (· * ·) row.row (Bitz.eqTable (· * ·) (foldPoint m.folded.second)).toList
      = dot (· * ·) m.folded.final
        ((NovelBasis.new (· * ·) s.policy.packedLog).weights (· * ·) s.policy.finalLog
          (fieldOfNat row.position))
  second : (m.opening.verify m.folded.root s.second.positions.log2).runTables O = true

theorem of_exchange {s : Schedule} {claim : RingSwitch.PackedClaim} {extended binding : List F128}
    {m : Messages} (h : (exchange s claim extended binding).result O before = .ok (m, last)) :
    Opened O s claim extended binding m ∧ last.bytes = [] := by
  simp only [exchange] at h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨batch, _, hbatchRead, h⟩ := Step.of_result_bind h
  obtain ⟨first, _, hfirstRead, h⟩ := Step.of_result_bind h
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rename_i nonzero
  obtain ⟨roots, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨pins, _, hpinsRead, h⟩ := Step.of_result_bind h
  obtain ⟨values, _, hvaluesRead, h⟩ := Step.of_result_bind h
  obtain ⟨opened, _, hfirst, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨join, _, hjoinRead, h⟩ := Step.of_result_bind h
  obtain ⟨second, _, hsecondRead, h⟩ := Step.of_result_bind h
  obtain ⟨sent, _, hsent, h⟩ := Step.of_result_bind h
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rename_i equation
  obtain ⟨_, _, hsecond, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rename_i empty
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1, ← h.2, ← hget.2, hget.1]
  have hfirstLen : first.length = s.policy.first.lanesLog := by
    rw [(of_folds hfirstRead).1, length_foldSamples]
  have hsecondLen : second.length = s.policy.second.lanesLog := by
    rw [(of_folds hsecondRead).1, length_foldSamples]
  obtain ⟨hauth, indices, rows, salts, _, _, hrows, heq, hi, hs⟩ := of_queries hsecond
  rw [F128.mulFast_eq_mul] at hrows
  obtain ⟨omitted, others, homit, hlen, hwidth, hrebuilt⟩ := of_finalRows hrows
  rw [List.length_map] at hlen
  have hr : rows.length = indices.length := by
    rw [hrebuilt, List.length_zipWith, List.length_map, hlen, Nat.min_self]
  refine ⟨⟨?_, by simpa using nonzero, of_firstQueries hfirst, ⟨sent, of_fields hsent, rfl⟩,
    by rw [← F128.mulFast_eq_mul]; simpa using equation, ?_, ?_, hauth⟩, by simpa using empty⟩
  · refine ⟨length_of_points hbatchRead, hfirstLen, ?_, length_of_points hpinsRead,
      of_fields hvaluesRead, length_of_points hjoinRead, hsecondLen, ?_⟩
    · intro i f hf
      have hi : i < s.policy.first.lanesLog :=
        (List.getElem?_eq_some_iff.mp hf).1.trans_eq hfirstLen
      rw [← getD_foldSamples s.first s.policy.packedLog hi]
      exact shape_of_folds hfirstRead i f hf
    · intro i f hf
      have hi : i < s.policy.second.lanesLog :=
        (List.getElem?_eq_some_iff.mp hf).1.trans_eq hsecondLen
      rw [← getD_foldSamples s.second s.policy.secondLog hi]
      exact shape_of_folds hsecondRead i f hf
  · dsimp only
    rw [heq, length_openedRows hr hs, hi]
  · intro row hrow
    dsimp only at hrow ⊢
    rw [heq, hrebuilt] at hrow
    obtain ⟨lanes, hmem, heq'⟩ := of_mem_openedRows_zipWith hrow
    have hw := hwidth lanes hmem
    obtain ⟨hlt, hne⟩ := of_omittedLane homit
    rw [heq']
    refine ⟨?_, dot_reconstruct _ (by omega) hlt hne⟩
    rw [Beep.Join.length_reconstruct _ _ (by omega), hw, Nat.sub_add_cancel (by omega),
      Array.length_toList, RingSwitch.size_eqTable, foldPoint, List.length_map, hsecondLen]

/-- The output of an accepted opening uses the binding points sampled from
its own policy header, and the check consumed all the ring switch's bytes. -/
theorem of_opening {params : Parameters} {out : RingSwitch.Output} {result : Output}
    (h : (opening params out).runTables O = .ok result) :
    ∃ extended, extend params.schedule.policy out.packed = .ok extended ∧
      result.binding = (samplePoints 2 ((Transcript.new .witnessBinding).absorbAll
        (policyHeader params.schedule.policy out.packed))).runTables O ∧
      Opened O params.schedule out.packed extended result.binding.points result.messages ∧
      result.exchange.bytes = [] := by
  simp only [opening] at h
  split at h
  · cases h
  rename_i extended he
  simp only [runTables_bind, runTables_pure] at h
  rw [← Step.result] at h
  cases hstep : (exchange params.schedule out.packed extended
      ((samplePoints 2 ((Transcript.new .witnessBinding).absorbAll
        (policyHeader params.schedule.policy out.packed))).runTables O).points).result O
        { start out.rest with
          transcript := (Transcript.new .opening).absorbAll (openingHeader params out) } with
  | error err => rw [hstep] at h; cases h
  | ok pair =>
    obtain ⟨m, last⟩ := pair
    obtain ⟨opened, done_⟩ := of_exchange hstep
    rw [hstep] at h
    cases h
    exact ⟨extended, he, rfl, opened, done_⟩

end PQZcash.Hinoki.Common

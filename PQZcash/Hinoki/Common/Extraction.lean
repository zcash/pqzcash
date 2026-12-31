module

public import PQZcash.Hinoki.Common.Check
public import PQZcash.Hinoki.Common.Committed
public import PQZcash.Hinoki.Common.Decode.Select
public import PQZcash.Hinoki.Common.Reduction
public import PQZcash.Hinoki.Soundness.Beep.Analysis
public import PQZcash.Hinoki.Soundness.Beep.Binding
public import PQZcash.Hinoki.Soundness.Join.Opening.Log

@[expose] public section

/-!
# Extraction from the S1 opening

Use the full polynomial space for the two lists, even though honest messages
end in zeros. The verifier's actual numbers of points and rows determine the
challenges. A successful extraction discards the suffix before unmasking.
-/

namespace PQZcash.Hinoki.Common

open Beep Beep.Analysis PQZcash.Fields RingSwitch.Packing
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)

variable {params : Parameters} {key : Key} {O : blake3.Tables}

private theorem guarded {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  by_contra hn
  simp [guard, hn] at h

theorem decoder_ranges_of_schedule {logWords dataWords frame s}
    (hs : schedule? logWords dataWords frame = some s) :
    Ranges s.policy ∧ s.policy.secondLog ≤ 14 ∧ s.policy.first.lanesLog = 4 ∧ 10 ≤ s.policy.packedLog := by
  simp only [schedule?] at hs
  split at hs
  swap
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
  all_goals
    obtain ⟨slack, hslack, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hslack
    obtain ⟨_, hsize, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, hfold, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    obtain ⟨hlow, hlog, hrate, hrate', hnext, hnext'⟩ := guarded hsize
    have hhigh := (guarded hfold).2.1
    refine ⟨?_, by simp only [schedule, Policy.secondLog]; omega, rfl, hlow⟩
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, le_rfl, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, Nat.sub_le _ _, ?_⟩⟩
    all_goals
      simp only [setting, Tier.code, Tier.slack, Johnson.firstCode, Johnson.secondCode,
        Johnson.firstSlack, Johnson.secondSlack, Option.mem_def, Option.map_none, Option.map_some,
        Level.code, schedule, Policy.secondLog, Code.positions]
    all_goals
      first
      | omega
      | apply Nat.pow_le_pow_right (by decide); omega
      | simp

theorem ranges_of_schedule {logWords dataWords frame s}
    (hs : schedule? logWords dataWords frame = some s) :
    Ranges s.policy ∧ s.policy.secondLog ≤ 14 :=
  ⟨(decoder_ranges_of_schedule hs).1, (decoder_ranges_of_schedule hs).2.1⟩

theorem decoder_ranges (h : parameters? key = some params) :
    Ranges params.schedule.policy ∧ params.schedule.policy.secondLog ≤ 14 ∧
      params.schedule.policy.first.lanesLog = 4 ∧ 10 ≤ params.schedule.policy.packedLog := by
  unfold parameters? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨layout, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact decoder_ranges_of_schedule hs

theorem ranges_of_parameters (h : parameters? key = some params) :
    Ranges params.schedule.policy := (decoder_ranges h).1

theorem first_dimension (h : parameters? key = some params) :
    1 < 2 ^ (setting params.schedule.policy .first).rank := by
  obtain ⟨_, _, lanes, log⟩ := decoder_ranges h
  change 1 < 2 ^ (params.schedule.policy.packedLog - params.schedule.policy.first.lanesLog)
  exact one_lt_pow₀ (by decide) (by omega)

theorem pin_pos (h : parameters? key = some params) :
    0 < params.schedule.second.bindingSamples params.schedule.policy.secondLog := by
  have hlog := (decoder_ranges h).2.1
  unfold Security.bindingSamples divCeil
  exact Nat.div_pos (by omega) (by omega)

theorem positions_of_parameters (h : parameters? key = some params) :
    params.schedule.first.positions = (Johnson.firstCode params.schedule.policy).positions ∧
    params.schedule.second.positions = (Johnson.secondCode params.schedule.policy).positions := by
  rw [schedule_of_parameters h]
  simp only [schedule, levelSecurity_positions, Johnson.firstCode, Johnson.secondCode, and_self]

/-- The logical header includes the legacy slot, fixed to zero by `Accepted.seedless`.
The concrete binding transcript uses only the root and policy. -/
def binding (p : Policy) (root seed : Digest) : Blake3Comp Binding :=
  samplePoints 2 ((Transcript.new .witnessBinding).absorbAll
    (policyHeader p (Beep.Join.seededClaim root seed)))

def pointsOf (p : Policy) (log : blake3.Log) (root seed : Digest) : List F128 :=
  ((binding p root seed).runTables (Beep.Join.answersFrom Beep.Join.zeroTables log)).points

/-- Read each row of the commitment log once. All lane decoders and
prefix checks share the resulting table. -/
def cacheRows {n : ℕ} (word : Fin n → List F128) : Fin n → List F128 :=
  let rows := Array.ofFn word
  fun i => rows[i.val]'(by simpa only [rows, Array.size_ofFn] using i.isLt)

theorem cacheRows_eq {n : ℕ} (word : Fin n → List F128) : cacheRows word = word := by
  funext i
  simp [cacheRows]

/-- Decode the lanes from the first tree of the original log, select the
message with both binding evaluations and remove its fixed masks. -/
def messageOf (p : Policy) (log : blake3.Log) (root : Digest)
    (points : List F128) (values : Vector UInt8 32) : List F128 :=
  match Decode.select p (cacheRows (firstWord log root (Johnson.firstCode p))) points
      (bindingClaims values) with
  | none => []
  | some full => Fixed.unmasked p full

def extract (key : Key) (log : blake3.Log) (bytes : List UInt8) : Option (List F128) := do
  let params ← parameters? key
  let proof ← decodeProof? params.shape bytes
  let p := params.schedule.policy
  return messageOf p log proof.root (pointsOf p log proof.root proof.mixerSeed)
    proof.bindingValues

/-- The bad sets for S1 have the sizes of the full code evaluated at
the numbers of challenges actually drawn by the compact schedule. -/
theorem opening_bounds (hp : parameters? key = some params)
    (word : Fin (Johnson.firstCode params.schedule.policy).positions → List F128)
    {extended points : List F128} (claim : PackedClaim)
    (he : extend params.schedule.policy claim = .ok extended) (hn : points.length = 2) :
    (bindingSet params.schedule.policy word).encard ≤
        (Round.setSize params.schedule.policy .binding : ℕ) ∧
      BoundedFor params.schedule.policy params.schedule.security
        (setsFor params.schedule.policy word claim extended points params.schedule.security) := by
  have hr := ranges_of_parameters hp
  have hlen := (dot_extend he (List.replicate _ 0) (List.length_replicate ..)).1
  exact ⟨encard_bindingSet_le_of_list (evader_of_basis hr.first.size_le hr.first.lanes_le)
    word (hr.encard_listOf_le word), hr.sets_bounded_for _ word claim hlen hn⟩

def OpeningHit (s : Schedule) (claim : PackedClaim) (extended : List F128)
    (first second : blake3.Log) (out : Output) : Prop :=
  let p := s.policy
  let word := firstWord first claim.root (Johnson.firstCode p)
  out.binding.points ∈ bindingSet p word ∨
    (setsFor p word claim extended out.binding.points s.security).Hit
      (committedWord second out.messages.folded.root (Johnson.secondCode p)) out.messages

/-- A message computed from the first tree and the binding evaluations
satisfies the packed claim, unless a challenge is in a bounded set or a
tree authentication disagrees with a logged commitment. The logs can
be fixed separately at the two commitments. -/
theorem packed_or_event {out : Output} {switched : RingSwitch.Output}
    (hp : parameters? key = some params)
    (ho : (opening params switched).runTables O = .ok out)
    {first second : blake3.Log}
    (hf : ∀ e ∈ first, O e.1.1 e.1.2 = e.2)
    (hs : ∀ e ∈ second, O e.1.1 e.1.2 = e.2) :
    let p := params.schedule.policy
    let claim := switched.packed
    ∃ extended, extend p claim = .ok extended ∧
      (PackedHolds claim.weights claim.target
          (messageOf p first claim.root out.binding.points claim.bindingValues)
        ∨ OpeningHit params.schedule claim extended first second out
        ∨ FirstBroken O first claim.root (Johnson.firstCode p) out.messages.folded.opening
        ∨ Beep.Join.Broken O second out.messages.folded.root (Johnson.secondCode p)
            out.messages.opening) := by
  obtain ⟨extended, he, hb, read, _⟩ := of_opening ho
  refine ⟨extended, he, ?_⟩
  have hn : out.binding.points.length = 2 := by
    rw [hb, Beep.Join.length_points_samplePoints]
  obtain ⟨h₁, h₂⟩ := positions_of_parameters hp
  obtain ⟨hv, hcount, hw⟩ := read.first.checked
  rw [h₁] at hv
  have ht := read.second
  rw [h₂] at ht
  rcases firstWord_or_broken hf (code := Johnson.firstCode params.schedule.policy) hv hw
      with rows | broken
  swap
  · exact .inr (.inr (.inl broken))
  rcases opensWord_or_break O hs (code := Johnson.secondCode params.schedule.policy) ht
      (fun row hm => (read.secondRows row hm).1) with rows' | broken
  swap
  · exact .inr (.inr (.inr broken))
  have hfinal := read.equation
  rw [Folded.opens, beq_iff_eq] at hfinal
  have hlen := (dot_extend he (List.replicate _ 0) (List.length_replicate ..)).1
  have hflen : out.messages.folded.final.length = 2 ^ params.schedule.policy.finalLog := by
    obtain ⟨sent, hl, eq⟩ := read.final
    rw [eq, List.length_append, List.length_replicate, hl,
      Nat.add_sub_of_le (finalWords_le hp he)]
  rcases (ranges_of_parameters hp).holds_or_hit_for (sec := params.schedule.security)
      (claim := switched.packed) (m := out.messages)
      (length_firstWord first switched.packed.root _) hlen read.shape rows rows' hcount hflen hfinal
      (fun row hm => (read.secondRows row hm).2) with ⟨full, hc, holds⟩ | hit
  · by_cases bad : out.binding.points ∈ bindingSet params.schedule.policy
        (firstWord first switched.packed.root (Johnson.firstCode params.schedule.policy))
    · exact .inr (.inl (.inl bad))
    obtain ⟨_, eq⟩ := dot_extend he full hc.1.1
    left
    rw [messageOf, cacheRows_eq, Decode.select_eq (ranges_of_parameters hp) (first_dimension hp),
      committed_eq_some hn bad hc]
    simp only [PackedHolds]
    exact eq.symm.trans holds
  · exact .inr (.inl (.inr hit))

end PQZcash.Hinoki.Common

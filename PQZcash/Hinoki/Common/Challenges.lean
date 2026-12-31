module

public import PQZcash.Hinoki.Common.Bounds
public import PQZcash.Hinoki.Common.Descriptor
public import PQZcash.Hinoki.Soundness.Composition.Positions
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.FoldPoints

@[expose] public section

/-!
# S1 challenge sets at a cut in the query log

A transcript supplies the compact header and the messages read so far.
The log supplies the words of the commitments and the two binding points.
Define a test for each challenge, using only those data. If the history
cannot occur in an accepted run, the test accepts no challenge.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep Beep.Analysis
open RingSwitch (PackedClaim)
open PQZcash.Hinoki.Composition (Way)
open PQZcash.Hinoki.Composition.Opening (sampledWith batchBefore ncard_suffix_le)

def Header (key : Key) (params : Parameters) (t : Transcript) (claim : PackedClaim) : Prop :=
  ∃ O inputs bytes s trail, Accepted O key inputs bytes params s ∧
    t.history = (openingHeader params s.switched).map .absorbed ++ trail ∧
    claim = s.switched.packed

variable {key : Key} {params : Parameters} {t : Transcript} {claim : PackedClaim}

theorem Header.unique (h : Header key params t claim)
    {other : PackedClaim} (h' : Header key params t other) : claim = other := by
  obtain ⟨_, _, _, _, _, ran, eq, rfl⟩ := h
  obtain ⟨_, _, _, _, _, ran', eq', rfl⟩ := h'
  exact ran.header_fixes_claim ran' (eq.symm.trans eq')

noncomputable def challenges (params : Parameters) (log : blake3.Log) (claim : PackedClaim)
    (extended : List F128) : Sets params.schedule.policy :=
  let p := params.schedule.policy
  setsFor p (firstWord log claim.root (Johnson.firstCode p)) claim extended
    (pointsOf p log claim.root claim.mixerSeed) params.schedule.security

open Classical in
noncomputable def challengesAt (key : Key) (params : Parameters) (log : blake3.Log)
    (t : Transcript) : Sets params.schedule.policy :=
  if h : ∃ c, Header key params t c then
    match extend params.schedule.policy h.choose with
    | .ok ext => challenges params log h.choose ext
    | .error _ => ⟨fun _ _ => ∅, fun _ _ => ∅⟩
  else ⟨fun _ _ => ∅, fun _ _ => ∅⟩

theorem Header.challengesAt_eq (h : Header key params t claim) (log : blake3.Log)
    {ext : List F128} (he : extend params.schedule.policy claim = .ok ext) :
    challengesAt key params log t = challenges params log claim ext := by
  have ex : ∃ c, Header key params t c := ⟨claim, h⟩
  rw [challengesAt, dite_eq_left ex, ex.choose_spec.unique h, he]

theorem challengesAt_bounded (hp : parameters? key = some params) (log : blake3.Log)
    (t : Transcript) :
    BoundedFor params.schedule.policy params.schedule.security (challengesAt key params log t) := by
  unfold challengesAt
  split
  · split
    · rename_i he
      exact (opening_bounds hp _ _ he (by
        unfold pointsOf binding
        rw [Beep.Join.length_points_samplePoints])).2
    · simp [BoundedFor]
  · simp [BoundedFor]

/-- The reader only has access to the history at the challenge. -/
abbrev ReadBefore := Round → List Transcript.Entry → Messages

def previous (s : Schedule) (read : ReadBefore) (r : Round) (log : blake3.Log)
    (t : Transcript) : Seen s.policy :=
  let m := read r t.history
  ⟨m, if r.afterRoot then some (committedWord log m.folded.root (Johnson.secondCode s.policy))
    else none⟩

open Classical in
noncomputable def acceptsFields (key : Key) (params : Parameters) (read : ReadBefore)
    (r : Round) (log : blake3.Log) (t : Transcript) (block : List F128) : Bool :=
  decide (block ∈ (challengesAt key params log t).elements r
    (previous params.schedule read r log t))

open Classical in
noncomputable def acceptsPositions (key : Key) (params : Parameters) (read : ReadBefore)
    (tier : Tier) (log : blake3.Log) (t : Transcript) (found : List ℕ) : Bool :=
  decide (∀ i ∈ found, i ∈ (challengesAt key params log t).positions tier
    (previous params.schedule read (.queries tier) log t))

theorem elements_le (hp : parameters? key = some params)
    (log : blake3.Log) (t : Transcript)
    (r : Round) (seen : Seen params.schedule.policy) :
    ((challengesAt key params log t).elements r seen).encard ≤ (params.schedule.term r).set := by
  have general := (challengesAt_bounded hp log t).1 r seen
  cases r with
  | fold tier i part =>
    cases part with
    | points =>
      unfold challengesAt
      split
      · split
        · have hr := ranges_of_parameters hp
          exact (support_of_ranges hr).points hr tier i _ _ _
        · simp
      · simp
    | _ => exact general
  | _ => exact general

theorem ncard_fields_le (hp : parameters? key = some params) (read : ReadBefore) (r : Round)
    (n : ℕ) (log : blake3.Log) (t : Transcript) :
    {x : Fin n → F128 | acceptsFields key params read r log t (List.ofFn x) = true}.ncard
      ≤ (params.schedule.term r).set := by
  have hs := elements_le hp log t r (previous params.schedule read r log t)
  obtain ⟨finite, card⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hs
  refine (Set.ncard_le_ncard_of_injOn (fun x : Fin n → F128 => List.ofFn x) ?_
    List.ofFn_injective.injOn finite).trans card
  intro x hx
  simpa only [acceptsFields, Set.mem_ofPred, decide_eq_true_eq] using hx

/-- At a cut with the correct prior messages, the test uses the analysis
sets of the accepted run if the two words and binding points are stable. -/
theorem challengesAt_of_cut {O inputs bytes s}
    (h : Accepted O key inputs bytes params s) {trail : List Transcript.Entry}
    (ht : t.history = (openingHeader params s.switched).map .absorbed ++ trail)
    {ext : List F128} (he : extend params.schedule.policy s.switched.packed = .ok ext)
    {log before : blake3.Log}
    (hf : firstWord before s.switched.packed.root (Johnson.firstCode params.schedule.policy) =
      firstWord log s.switched.packed.root (Johnson.firstCode params.schedule.policy))
    (hb : pointsOf params.schedule.policy before s.switched.packed.root
      s.switched.packed.mixerSeed = s.opened.binding.points) :
    let p := params.schedule.policy
    challengesAt key params before t = setsFor p
      (firstWord log s.switched.packed.root (Johnson.firstCode p))
      s.switched.packed ext s.opened.binding.points params.schedule.security := by
  have head : Header key params t s.switched.packed := ⟨_, _, _, _, _, h, ht, rfl⟩
  rw [head.challengesAt_eq before he, challenges, hf, hb]

theorem previous_eq {s : Schedule} {read : ReadBefore} {r : Round} {m : Messages}
    {log before : blake3.Log} (hr : read r t.history = m.before r)
    (hs : r.afterRoot = true → committedWord before m.folded.root (Johnson.secondCode s.policy) =
      committedWord log m.folded.root (Johnson.secondCode s.policy)) :
    previous s read r before t = seenAt s.policy r
      (committedWord log m.folded.root (Johnson.secondCode s.policy)) m := by
  simp only [previous, hr, seenAt]
  split
  · rename_i hroot
    rw [Composition.Opening.root_before m hroot, hs hroot]
  · rfl

end PQZcash.Hinoki.Common

module

public import PQZcash.Hinoki.Common.Queries
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs

@[expose] public section

/-!
# From an accepting S1 run to the compiled relation

A log that contains all verifier queries suffices for extraction. In particular
it can include the queries that produced the proof. A fresh Merkle query is
impossible relative to this log, leaving only collisions and challenge events.
-/

namespace PQZcash.Hinoki.Common

open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep PQZcash.Hinoki.Composition

def MerkleCollision (log : blake3.Log) : Prop :=
  log.HasCollision .merkleLeaf ∨ log.HasCollision .merkleSaltedLeaf ∨ log.HasCollision .merkleNode

variable {key : Key} {inputs : List (List Fp)} {bytes : List UInt8}
  {O : blake3.Tables} {log : blake3.Log}

theorem extract_or_event (h : (run key inputs bytes).runTables O = .ok ())
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2)
    (hqs : (run key inputs bytes).queries O ⊆ log.keys)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true) :
    ∃ layout setup params s message extended,
      key.bitz? = some layout ∧ key.ringSwitchSetup? = some setup ∧
      Accepted O key inputs bytes params s ∧ extract key log bytes = some message ∧
      extend params.schedule.policy s.switched.packed = .ok extended ∧
      (relation key inputs layout setup message ∨
        challengeEvent key inputs O layout setup s message ∨
        OpeningHit params.schedule s.switched.packed extended log log s.opened ∨
        MerkleCollision log) := by
  obtain ⟨_, _, ran⟩ := stages_of_run h
  obtain ⟨layout, setup, hl, hr⟩ := ran.layouts
  obtain ⟨params, s, accepted, reduce⟩ := relation_of_run h hl hr hkey hrange
  obtain ⟨hb, hf, hs⟩ := queries_of_opening accepted.opened (qs := log.keys)
    (fun _ hx => hqs (accepted.queries hx))
  obtain ⟨h₁, h₂⟩ := positions_of_parameters accepted.parameters
  rw [h₁] at hf
  rw [h₂] at hs
  obtain ⟨extended, he, cases⟩ := packed_or_event accepted.parameters accepted.opened hlog hlog
  let claim := s.switched.packed
  let msg := messageOf params.schedule.policy log claim.root
    s.opened.binding.points claim.bindingValues
  refine ⟨layout, setup, params, s, msg, extended, hl, hr, accepted, ?_, he, ?_⟩
  · obtain ⟨root, seed, values, _⟩ := accepted.openingChecks
    obtain ⟨_, _, hbind, _⟩ := of_opening accepted.opened
    have eq : pointsOf params.schedule.policy log s.switched.packed.root
        s.switched.packed.mixerSeed = s.opened.binding.points := by
      rw [pointsOf, Beep.Join.runTables_answersFrom _ O Beep.Join.zeroTables hlog
        (fun _ hx => hb hx), hbind]
      rfl
    simp only [extract, accepted.parameters, Bind.bind, Option.bind, accepted.decoded,
      ← root, ← seed, ← values, eq]
    rfl
  rcases cases with packed | hit | ⟨broken⟩ | ⟨broken⟩
  · exact (reduce msg packed).imp_right Or.inl
  · exact .inr (.inr (.inl hit))
  · refine .inr (.inr (.inr ?_))
    have sub := List.append_subset.mpr ⟨List.Subset.refl log.keys, hf⟩
    rcases broken with c | c | hit | hit
    · exact .inl (hasCollision_of_collision hlog sub c)
    · exact .inr (.inr (hasCollision_of_collision hlog sub c))
    · exact False.elim (hit.fresh (hf hit.mem))
    · exact False.elim (hit.fresh (hf hit.mem))
  · refine .inr (.inr (.inr ?_))
    have sub := List.append_subset.mpr ⟨List.Subset.refl log.keys, hs⟩
    rcases broken with c | c | hit
    · exact .inr (.inl (hasCollision_of_collision hlog sub c))
    · exact .inr (.inr (hasCollision_of_collision hlog sub c))
    · exact False.elim (hit.fresh (hs hit.mem))

/-- A witness for the compiled relation, with layouts computed from the key. -/
def Satisfies (key : Key) (inputs : List (List Fp)) (message : List F128) : Prop :=
  key.relation.acceptsInstance inputs = true ∧
  ∃ layout setup, key.bitz? = some layout ∧ key.ringSwitchSetup? = some setup ∧
    relation key inputs layout setup message

/-- The concrete hash functions determine the log. No distributional assumption
on their outputs occurs in this implication. -/
theorem extract_of_verify {foldRaise : ℕ} (h : verify key inputs bytes foldRaise = true)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true) :
    let concrete := (tables key inputs bytes foldRaise).get
    let log := (run key inputs bytes).logFrom concrete []
    ∃ layout setup params s message extended,
      key.bitz? = some layout ∧ key.ringSwitchSetup? = some setup ∧
      Accepted concrete key inputs bytes params s ∧ extract key log bytes = some message ∧
      extend params.schedule.policy s.switched.packed = .ok extended ∧
      (Satisfies key inputs message ∨ challengeEvent key inputs concrete layout setup s message ∨
        OpeningHit params.schedule s.switched.packed extended log log s.opened ∨
        MerkleCollision log) := by
  have hr := run_of_verify h
  obtain ⟨_, mem, valid⟩ := (run key inputs bytes).logFrom_spec (tables key inputs bytes foldRaise).get
    (log := []) (by simp)
  obtain ⟨layout, setup, params, s, message, extended, hl, hs, accepted, extracted, he, cases⟩ :=
    extract_or_event hr valid (fun _ hx => List.mem_keys_of_mem (mem _ hx)) hkey hrange
  exact ⟨layout, setup, params, s, message, extended, hl, hs, accepted, extracted, he,
    cases.imp_left fun rel => ⟨accepted.takes, layout, setup, hl, hs, rel⟩⟩

end PQZcash.Hinoki.Common

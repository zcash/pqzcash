module

public import PQZcash.Hinoki.Common.Opening
public import PQZcash.Hinoki.Common.Properties
public import PQZcash.Hinoki.Common.Fingerprints
public import PQZcash.Hinoki.Soundness.KeyConditions

@[expose] public section

/-!
# Reductions of an accepted S1 proof

This connects the S1 verifier to the stage lemmas for Pallas, the bit sumcheck,
BitZ and the ring switch. For any message meeting the packed claim, it gives
the compiled relation or a challenge in one of the sets of those stages.
Extracting such a message from the S1 opening and bounding the probability
of those events remain separate obligations.
-/

namespace PQZcash.Hinoki.Common

open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition RingSwitch.Join RingSwitch.Packing

structure Accepted (O : blake3.Tables) (key : Key) (inputs : List (List Fp))
    (bytes : List UInt8) (params : Parameters) (s : Stages) : Prop where
  parameters : parameters? key = some params
  decoded : decodeProof? params.shape bytes = some s.proof
  takes : key.relation.acceptsInstance inputs = true
  starts : (Verifier.start key.header inputs s.proof).runTables O = some s.start
  reductions : s.Reductions O key inputs
  opened : (opening params s.switched).runTables O = .ok s.opened

variable {key : Key} {inputs : List (List Fp)} {bytes : List UInt8} {O : blake3.Tables}

/-- A successful S1 run checks every stage on the output of its predecessor. -/
theorem stages_of_run (h : (run key inputs bytes).runTables O = .ok ()) :
    ∃ params s, Accepted O key inputs bytes params s := by
  unfold run at h
  split at h
  · cases h
  rename_i params hp
  split at h
  · cases h
  rename_i proof hd
  unfold check at h
  cases hi : key.relation.acceptsInstance inputs with
  | false => simp [hi] at h
  | true =>
    simp only [hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, runTables_bind] at h
    split at h
    · rename_i start hs
      rw [runTables_bind] at h
      split at h
      · rename_i pallas hpal
        rw [runTables_bind] at h
        split at h
        · rename_i bits hb
          rw [runTables_bind] at h
          split at h
          · rename_i reduced hr
            rw [runTables_bind] at h
            split at h
            · rename_i switched hsw
              rw [runTables_bind] at h
              split at h
              · rename_i opened ho
                exact ⟨params, ⟨proof, start, pallas, bits, reduced, switched, opened⟩,
                  hp, hd, hi, hs, ⟨hpal, hb, hr, hsw⟩, ho⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-- The same equations and binary relation as in the original composition,
specified without assuming the original BEEP policy. -/
def relation (key : Key) (inputs : List (List Fp)) (layout : BitzLayout)
    (setup : RingSwitch.Setup) (message : List F128) : Prop :=
  Pallas.EquationsHold key.relation inputs
      (Bitz.Join.slotValues key.relation (bitOf layout.endWord message))
    ∧ BinaryHolds setup.circuit layout.endWord message

def challengeEvent (key : Key) (inputs : List (List Fp)) (O : blake3.Tables)
    (layout : BitzLayout) (setup : RingSwitch.Setup) (s : Stages) (message : List F128) : Prop :=
  let bit := bitOf layout.endWord message
  RingSwitchWrong key setup O s message
    ∨ bitzHit layout s bit (masksOf layout.endWord (wordOf message))
    ∨ BitSumcheckWrong key layout O s bit
    ∨ PallasWrong key O inputs s.proof s.start s.pallas
        (Bitz.Join.slotValues key.relation bit) (Bitz.Bridge.pallasPad layout bit)

/-- For any oracle tables, including the S1 tables, an accepted proof reduces
the relation to the packed claim and the challenge events of stages 3–6. -/
theorem relation_of_run (h : (run key inputs bytes).runTables O = .ok ())
    {layout : BitzLayout} (hl : key.bitz? = some layout)
    {setup : RingSwitch.Setup} (hs : key.ringSwitchSetup? = some setup)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true) :
    ∃ params s, Accepted O key inputs bytes params s ∧
      ∀ message, PackedHolds s.switched.packed.weights s.switched.packed.target message →
        relation key inputs layout setup message ∨ challengeEvent key inputs O layout setup s message := by
  obtain ⟨params, s, accepted⟩ := stages_of_run h
  refine ⟨params, s, accepted, ?_⟩
  intro message packed
  have run := accepted.reductions
  obtain ⟨forms, even, slots⟩ := Key.of_soundnessConditions hkey
  rcases bitzHolds_or_wrong run hl hs packed with ⟨reduced, binary⟩ | hit
  · rcases bitSumcheckClaim_or_hit run hl reduced with bits | hit
    · rcases pallasClaim_or_wrong run hl (slots layout hl) _ bits with pallas | hit
      · rcases equationsHold_or_pallasWrong run.pallas forms hrange even _ _
          (fun i hi => Bitz.Join.slotValues_of_le key.relation _ hi) pallas with equations | hit
        · exact .inl ⟨equations, binary⟩
        · exact .inr (.inr (.inr (.inr hit)))
      · exact .inr (.inr (.inr (.inl hit)))
    · exact .inr (.inr (.inl hit))
  · exact .inr (.inl hit)

/-- The opening checked the commitment and binding evaluations from
the decoded proof, using the weights computed by the ring switch. -/
theorem Accepted.openingChecks {params : Parameters} {s : Stages}
    (h : Accepted O key inputs bytes params s) :
    s.switched.packed.root = s.proof.root ∧
    s.switched.packed.mixerSeed = s.proof.mixerSeed ∧
    s.switched.packed.bindingValues = s.proof.bindingValues ∧
    ∃ weights, extend params.schedule.policy s.switched.packed = .ok weights ∧
      Opened O params.schedule s.switched.packed weights s.opened.binding.points
        s.opened.messages ∧ s.opened.exchange.bytes = [] := by
  obtain ⟨root, seed, values⟩ := Key.packed_of_ringSwitchUsing h.reductions.switched
  obtain ⟨weights, he, _, checked, done_⟩ := of_opening h.opened
  exact ⟨root, seed, values, weights, he, checked, done_⟩

/-- No accepted S1 proof can choose the seed field in the shared arithmetic record. -/
theorem Accepted.seedless {params : Parameters} {s : Stages}
    (h : Accepted O key inputs bytes params s) :
    s.switched.packed.mixerSeed = Vector.replicate 32 0 :=
  h.openingChecks.2.1.trans (of_decodeProof h.decoded).2.1

open Beep

/-- A successful ring switch already requires both layouts. -/
theorem Accepted.layouts {params : Parameters} {s : Stages}
    (h : Accepted O key inputs bytes params s) :
    ∃ layout setup, key.bitz? = some layout ∧ key.ringSwitchSetup? = some setup := by
  have hs := h.reductions.switched
  cases hsetup : key.ringSwitchSetup? with
  | none => simp [Key.ringSwitch, Key.ringSwitchUsing, hsetup, runTables_pure] at hs
  | some setup =>
    cases hl : key.bitz? with
    | none => simp [Key.ringSwitchSetup?, hl] at hsetup
    | some layout => exact ⟨layout, setup, rfl, rfl⟩

/-- For the concrete verifier the remaining opening obligation can be
stated on a full length *masked* message. The suffix is discarded and
each occupied data word is unmasked with the key's compact layout. -/
theorem relation_of_verify {foldRaise : ℕ} (h : verify key inputs bytes foldRaise = true)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true) :
    let concrete := (tables key inputs bytes foldRaise).get
    ∃ layout setup params s weights, key.bitz? = some layout ∧ key.ringSwitchSetup? = some setup ∧
      Accepted concrete key inputs bytes params s ∧
      extend params.schedule.policy s.switched.packed = .ok weights ∧
      Opened concrete params.schedule s.switched.packed weights s.opened.binding.points
        s.opened.messages ∧ s.opened.exchange.bytes = [] ∧
      s.opened.messages.folded.final.length = 2 ^ params.schedule.policy.finalLog ∧
      ∀ masked : List F128, masked.length = 2 ^ params.schedule.policy.packedLog →
        dot (· * ·) weights masked = s.switched.packed.target →
        let p := params.schedule.policy
        let message := Fixed.unmasked p masked
        relation key inputs layout setup message ∨
          challengeEvent key inputs concrete layout setup s message := by
  have hr := run_of_verify h
  obtain ⟨_, _, ran⟩ := stages_of_run hr
  obtain ⟨layout, setup, hl, hs⟩ := ran.layouts
  obtain ⟨params, s, accepted, reduce⟩ := relation_of_run hr hl hs hkey hrange
  obtain ⟨_, _, _, weights, he, checked, done_⟩ := accepted.openingChecks
  refine ⟨layout, setup, params, s, weights, hl, hs, accepted, he, checked, done_, ?_, ?_⟩
  · obtain ⟨sent, hlen, eq⟩ := checked.final
    rw [eq, List.length_append, List.length_replicate, hlen,
      Nat.add_sub_of_le (finalWords_le accepted.parameters he)]
  intro masked hlen hdot
  obtain ⟨_, eq⟩ := dot_extend he masked hlen
  exact reduce _ (eq.symm.trans hdot)

end PQZcash.Hinoki.Common

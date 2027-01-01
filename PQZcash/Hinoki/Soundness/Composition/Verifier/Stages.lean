module

public import PQZcash.Hinoki.Beep.Limits

@[expose] public section

/-!
# The stages of an accepted verifier

`Key.verify` runs the stages one after another on the bytes of a proof, and each stage's
soundness lemma is about that stage alone: it takes a hypothesis that the stage accepted, on
what the stages before it left. This file takes an accepted run of the verifier apart into
those hypotheses.

* `Stages` is what the stages left: the decoded proof, the circuit transcript after the first
  proof of work, and the output of each of the five stages from the masked Pallas reduction on.
* `Stages.Run O key scales publicInputs bytes s` says that each stage accepted and left its part of
  `s`, each in the form that the stage's lemma takes, and on what the stage before it left: the
  bit sumcheck on the weights and from the transcript of the Pallas reduction, the BitZ
  reduction on the claim of the first and the terminal of the second and from the transcript of
  the second, the ring switch on the reduction, and the opening on the packed claim and the
  bytes that the ring switch left.
* `stages_of_verify`: an accepted verifier has such stages, and they are the ones of
  `Key.Accepted`, which says what the opening read.

## What is proved

`stages_of_verify`, for the verifier's own definitions and any oracles. Nothing here is about
soundness: no claim is said to hold of a committed message.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

/-- **What the stages of a run of the verifier left.** -/
structure Stages where
  /-- The proof that the bytes decode to. -/
  proof : Proof
  /-- The circuit transcript after the first proof of work. -/
  start : Transcript
  /-- What the masked Pallas reduction left: its claim, the weights of the slots, and the
  circuit transcript. -/
  pallas : Pallas.Output
  /-- What the fp64 bit sumcheck left: its terminal, and the circuit transcript. -/
  bits : BitSumcheck.Output
  /-- What the BitZ reduction left: its exchange, with the context that the circuit transcript
  sampled and the reduction's transcript, and its claim. -/
  reduction : Bitz.Reduction
  /-- What the binary circuit and the ring switch left: the packed claim, the ring switch's
  transcript, and the bytes of the opening stream that are the opening's. -/
  switched : RingSwitch.Output
  /-- What the opening left. -/
  opened : Beep.Output

/-- **The stages of an accepted run**, against the oracles `O`: each stage accepted, on what
the stage before it left, and left its part of `s`. -/
structure Stages.Run (O : blake3.Tables) (key : Key) (scales : ℕ) (publicInputs : List (List Fp))
    (bytes : List UInt8) (s : Stages) : Prop where
  /-- The bytes decode for the key to the proof. -/
  decodes : key.decodeProof? bytes = some s.proof
  /-- The key takes the public inputs. -/
  takes : key.relation.acceptsInstance publicInputs = true
  /-- The circuit transcript absorbed its header, and the first proof of work passed. -/
  starts : (Verifier.start key.header publicInputs s.proof).runTables O = some s.start
  /-- The masked Pallas reduction accepted, from the transcript of the start. -/
  pallas : (key.pallasReduction publicInputs s.proof s.start).runTables O = .ok s.pallas
  /-- The bit sumcheck accepted, on the weights and from the transcript that the Pallas
  reduction left. -/
  bits : (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).runTables O
    = .ok s.bits
  /-- The BitZ reduction accepted, on the claim of the Pallas reduction and the terminal of the
  bit sumcheck, and from the transcript that the bit sumcheck left. -/
  reduction : (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
    s.bits.transcript).runTables O = some (.ok s.reduction)
  /-- The binary circuit and the ring switch accepted, on what the BitZ reduction left. -/
  switched : (key.ringSwitch s.reduction s.proof).runTables O = some (.ok s.switched)
  /-- The opening accepted, within `scales` reads for a scale, on the packed claim and the bytes
  that the ring switch left. -/
  opened : (key.beepOpeningWithin (SamplingLimits.reading scales).opening s.switched.packed
    s.switched.rest).runTables O = some (.ok s.opened)

/-- **The stages of an accepted verifier.** If the verifier with `scales` reads for a scale
accepts the bytes of a proof, then
each of its stages accepted on what the stage before it left (`Stages.Run`), and the proof, the
output of the ring switch and the output of the opening are those of `Key.Accepted`, for the
key's policy and the weights that the opening extended. -/
theorem stages_of_verify {O : blake3.Tables} {key : Key} {publicInputs : List (List Fp)}
    {bytes : List UInt8}
    (h : (key.verifyWithin (SamplingLimits.reading scales) publicInputs bytes).runTables O
      = true) :
    ∃ (s : Stages) (policy : Beep.Policy) (extended : Array F128),
      s.Run O key scales publicInputs bytes
        ∧ key.Accepted O scales publicInputs bytes s.proof s.switched policy extended
          s.opened := by
  obtain ⟨through, switched, opened, hrun, hswitched, hopening⟩ :=
    (Key.verifyWithin_reading_iff O key scales publicInputs bytes).mp h
  have hthrough := hrun
  -- Each stage's run on bytes is the run of the stage before it, with its own part added. So
  -- the run is taken apart stage by stage, down to the start, which decodes the proof.
  rw [Key.runTables_ringSwitchOfBytes, Option.map_eq_some_iff] at hrun
  obtain ⟨result, hbitz, hrun⟩ := hrun
  cases result with
  | error exchange => exact absurd hrun (by simp [Except.map])
  | ok reduced =>
    simp only [Except.map, Except.ok.injEq] at hrun
    rw [← hrun] at hswitched
    dsimp only at hswitched
    rw [Key.runTables_bitzOfBytes, Option.map_eq_some_iff] at hbitz
    obtain ⟨result, hbits, hbitz⟩ := hbitz
    cases result with
    | error exchange => exact absurd hbitz (by simp [Except.map])
    | ok reached =>
      simp only [Except.map, Except.ok.injEq] at hbitz
      rw [← hbitz] at hswitched
      dsimp only at hswitched
      rw [Key.runTables_bitSumcheckOfBytes, Option.map_eq_some_iff] at hbits
      obtain ⟨result, hpallas, hbits⟩ := hbits
      cases result with
      | error exchange => exact absurd hbits (by simp [Except.map])
      | ok left =>
        obtain ⟨proof, pallas⟩ := left
        simp only [Except.map, Except.ok.injEq] at hbits
        rw [← hbits] at hswitched
        dsimp only at hswitched
        rw [Key.runTables_pallasOfBytes, Option.map_eq_some_iff] at hpallas
        obtain ⟨⟨decoded, start⟩, hstart, hpallas⟩ := hpallas
        obtain ⟨hdecode, htakes, hstarted⟩ := Key.of_startOfBytes hstart
        dsimp only at hpallas
        cases hreduction : (key.pallasReduction publicInputs decoded start).runTables O with
        | error exchange =>
          rw [hreduction] at hpallas
          exact absurd hpallas (by simp [Except.map])
        | ok output =>
          rw [hreduction] at hpallas
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hpallas
          obtain ⟨rfl, rfl⟩ := hpallas
          cases hsumcheck : (key.bitSumcheck output.batch.words decoded
              output.transcript).runTables O with
          | error stopped =>
            rw [hsumcheck] at hswitched
            exact absurd hswitched (by simp)
          | ok bits =>
            rw [hsumcheck] at hswitched
            dsimp only at hswitched
            cases hreduced : (key.bitzReduction output.claim bits.terminal decoded
                bits.transcript).runTables O with
            | none =>
              rw [hreduced] at hswitched
              exact absurd hswitched (by simp)
            | some result =>
              cases result with
              | error refusal =>
                rw [hreduced] at hswitched
                exact absurd hswitched (by simp)
              | ok reduction =>
                rw [hreduced] at hswitched
                dsimp only at hswitched
                have hproof : through.through.through.proof = decoded := by
                  rw [← hrun, ← hbitz, ← hbits]
                obtain ⟨hroot, hseed, hvalues⟩ := Key.packed_of_ringSwitchUsing hswitched
                have hwords := Key.dataWords?_of_ringSwitchUsing hswitched
                cases hpolicy : key.policy? with
                | none =>
                  unfold Key.beepOpeningWithin at hopening
                  rw [hpolicy] at hopening
                  exact absurd hopening (by simp [runTables_pure])
                | some policy =>
                  obtain ⟨extended, hextended, hread, hbytes⟩ :=
                    Key.of_beepOpeningWithin hpolicy hopening
                  rw [Key.dataWords?_of_policy? hpolicy, Option.some.injEq] at hwords
                  have hswitch : through.switch = some (.ok switched) := by
                    rw [← hrun, ← hbitz, ← hbits]
                    dsimp only
                    rw [hsumcheck]
                    dsimp only
                    rw [hreduced]
                    exact hswitched
                  exact ⟨⟨decoded, start, output, bits, reduction, switched, opened⟩, policy,
                    extended,
                    { decodes := hdecode
                      takes := htakes
                      starts := hstarted
                      pallas := hreduction
                      bits := hsumcheck
                      reduction := hreduced
                      switched := hswitched
                      opened := hopening },
                    { decodes := hdecode
                      takes := htakes
                      switches := ⟨through, hthrough, hswitch⟩
                      root := hroot
                      mixerSeed := hseed
                      bindingValues := hvalues
                      policy_eq := hpolicy
                      weights_size := hwords.symm
                      extend_eq := hextended
                      read := hread
                      used := hbytes }⟩

end PQZcash.Hinoki.Composition

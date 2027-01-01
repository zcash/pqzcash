module

public import PQZcash.Hinoki.Soundness.BinaryGates.Written
public import PQZcash.Hinoki.Soundness.Composition.Verifier

@[expose] public section

/-!
# The binary relation of the soundness theorem, for a binary circuit that halo2 wrote

The relation that the verifier's soundness theorem extracts a witness for
(`Composition.relationOf`, `PQZcash/Hinoki/Soundness/Composition/Verifier.lean`) has two halves:
the equations of the Pallas side, and `RingSwitch.Join.BinaryHolds` of the binary circuit that
the sixth stage reads from the key. This file says what the second half is for a key whose
binary section is what halo2's writer writes of a binary circuit `c`
(`Relation.Binary.Circuit.write`): that every gate and every binding of `c` holds at the
message's bits (`Composition.binaryHolds_iff_written`).

## What is proved, and what is not

Proved: `Composition.binaryHolds_iff_written`, for a circuit with `Relation.Binary.Circuit.Fits`
and `RingSwitch.StageChecks`. That a key's binary section is halo2's writer's of some circuit is
the condition `Relation.WrittenCompiled.binary`, read from the Rust.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields PQZcash.Hinoki.RingSwitch.Packing

/-- **The binary half of the soundness theorem's relation, for a circuit that halo2 wrote**: for
a key whose binary section is halo2's writer's of a circuit `c` that fits and meets what the
sixth stage checks, `RingSwitch.Join.BinaryHolds` of the circuit that the stage reads is that
every gate and every binding of `c` holds at the bits of the message's words of the witness. -/
theorem binaryHolds_iff_written {key : Key} (P : KeyParts key) {c : Relation.Binary.Circuit}
    {start : ℕ} (hbinary : key.relation.binary = some (c.section start)) (hfits : c.Fits)
    (hs : RingSwitch.StageChecks c start) (message : List F128) :
    RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message
      ↔ c.GatesHold start (bitsOf P.layout.endWord (wordOf message))
        ∧ c.BindingsHold start (bitsOf P.layout.endWord (wordOf message)) := by
  obtain ⟨C, hC, -⟩ := RingSwitch.read?_section c hfits start hs
  have hcircuit : P.setup.circuit = some C := by
    have hsetup := P.setup_eq
    unfold Key.ringSwitchSetup? at hsetup
    rw [P.layout_eq, Option.bind_some, hbinary] at hsetup
    simp only [hC, Option.map_some, Option.some.injEq] at hsetup
    rw [← hsetup]
  unfold RingSwitch.Join.BinaryHolds
  rw [hcircuit]
  constructor
  · intro h
    obtain ⟨hgates, hbindings⟩ := h C rfl
    exact ⟨(RingSwitch.gatesHold_iff c hfits start hs hC _).mp hgates,
      (RingSwitch.bindingsHold_iff c hfits start hs hC _).mp hbindings⟩
  · rintro ⟨hgates, hbindings⟩ C' hC'
    cases hC'
    exact ⟨(RingSwitch.gatesHold_iff c hfits start hs hC _).mpr hgates,
      (RingSwitch.bindingsHold_iff c hfits start hs hC _).mpr hbindings⟩

end PQZcash.Hinoki.Composition

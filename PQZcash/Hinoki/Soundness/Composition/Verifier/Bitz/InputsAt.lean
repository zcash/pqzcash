module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.LeavesReplay

@[expose] public section

/-!
# The inputs of the fifth stage, computed

The sets of the BitZ reduction's challenges are for the inputs of the reduction
(`Bitz.Inputs.of`) of the claim, the terminal and the announced columns that the circuit
transcript was left with (`Leaves`, `PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Inputs.lean`).
The replay of the third and the fourth stage reads them back from the transcript (`leaves?`,
`PQZcash/Hinoki/Soundness/Composition/Verifier/LeavesReplay.lean`), so the reading is computed.

* `inputsOfCircuit key layout c` is the inputs of the reduction for what `c` leaves, and
  `inputsOfCircuit_eq` says that they are the inputs of any run that left `c`.
* `inputsAt key layout before s` is the reading: the inputs for the circuit state that the log
  has the sample of the state's context from (`contextOf?`, `circuitAt`), and `inputsAt_eq` says
  that they are those of the run.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompElliptic.Fields.Pasta
open PQZcash.Fields

/-- **The inputs of the reduction, for a circuit transcript**: those of the claim, the terminal
and the announced columns that the transcript was left with, as the replay reads them back
(`leaves?`). For a transcript that no run left, they are `noInputs`. -/
def inputsOfCircuit (key : Key) (layout : BitzLayout) (c : Transcript) : Bitz.Inputs :=
  match leaves? key c with
  | some left => Bitz.Inputs.of layout.grid left.claim left.terminal left.bits
  | none => noInputs

/-- **The inputs for a circuit transcript are those of any run that left it.** -/
theorem inputsOfCircuit_eq {key : Key} {c : Transcript} {claim : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {bits : BitSumcheckProof}
    (h : Leaves key c claim terminal bits) (layout : BitzLayout) :
    inputsOfCircuit key layout c = Bitz.Inputs.of layout.grid claim terminal bits := by
  unfold inputsOfCircuit
  rw [leaves?_complete h]

/-- **The inputs of the reduction, read from a log and a state of its transcript**: the inputs
for the circuit state that the log has the sample of the state's context from. They are
`noInputs` if the state holds no context or the log has no such sample. -/
def inputsAt (key : Key) (layout : BitzLayout) (before : blake3.Log)
    (s : Transcript) : Bitz.Inputs :=
  match (contextOf? s).bind (circuitAt before) with
  | some c => inputsOfCircuit key layout c
  | none => noInputs

/-- **The reading of the inputs is right**, at a log that has the sample of the state's
context from a valid circuit transcript that a run left, and no two answers that agree in
their first 32 bytes. -/
theorem inputsAt_eq {key : Key} {layout : BitzLayout} {before : blake3.Log} {s c : Transcript}
    {context : Digest} (hcontext : contextOf? s = some context) (hc : c.Valid) {block : Block}
    (hmem : (⟨⟨.transcript, c.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
      ∈ before)
    (hhalf : Transcript.half block = context)
    (hcollision : ¬before.HasProjCollision .transcript Transcript.half)
    {claim : Pallas.Claim} {terminal : BitSumcheck.Terminal} {bits : BitSumcheckProof}
    (hleaves : Leaves key c claim terminal bits) :
    inputsAt key layout before s = Bitz.Inputs.of layout.grid claim terminal bits := by
  rw [inputsAt, hcontext, Option.bind_some, circuitAt_eq hc hmem hhalf hcollision]
  exact inputsOfCircuit_eq hleaves layout

end PQZcash.Hinoki.Composition.BitzTie

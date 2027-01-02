module

public import PQZcash.Hinoki.ZK.RootRows
public import PQZcash.Hinoki.ZK.TraceBasis

@[expose] public section

/-!
# Two facts for instances of the integer rows

`earlyPads_concat_early`: a draw of an early row extends the early draws of the prover. `noCircuit`
is the binary circuit with no gate and no binding. The instance of the Pallas side in
`PallasRunMini.lean` uses both.
-/

namespace PQZcash.Hinoki.ZK.Recovery.RowsMini

open PQZcash.Oracle PQZcash.Fields Schedule Checks

section Defs

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {HC Hd Pins Why : Type}

/-- A draw of rows 1 to 17 is kept among the draws of those rows. -/
theorem earlyPads_concat_early {p : Profile} (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    {l : Label} (u : (kind p l).Pad (sorts Fp Fq2)) (h : beforeTrees l = true) :
    earlyPads (pads ++ [⟨l, u⟩]) = earlyPads pads ++ [⟨l, u⟩] := by
  simp [earlyPads, List.filter_append, h]

variable (dual : Fin 128 → F128) (rho : F128)

/-- The circuit without gates. -/
def noCircuit : Circuit F128 where
  gates := 0
  products := 0
  gateOf := id
  linear := fun _ => ⟨0, 0⟩
  left := fun _ => ⟨0, 0⟩
  right := fun _ => ⟨0, 0⟩
  bindings := 0
  binding := fun _ => ⟨0, 0⟩

end Defs

end PQZcash.Hinoki.ZK.Recovery.RowsMini

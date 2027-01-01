module

public import PQZcash.Hinoki.ZK.RelationSatisfiesField
public import PQZcash.Hinoki.Spec.Prover.Execution

@[expose] public section

/-!
# From the satisfaction predicate of the specification to `Holds`

`Spec.Satisfies c s e x inputs grid values` is the predicate of the specification: the field
check `Spec.checkField` accepts, and the binary check `Spec.Binary.evaluate` accepts.
`RelationModel.Holds` is the predicate of the model, on the record `R` that `Spec.parse`
reads from the same sections. This file derives the second from the first as far as it is
proved.

* The field half is proved (`RelationSatisfiesField.lean`): for a record with no bit product
  and no selection, `pallasHolds_of_satisfies` gives the equations of the record from
  `Spec.Satisfies`, with no further hypothesis about the key.
* The binary half is NOT proved. It is the one proposition `BinaryFromSpec c s e R`: the
  binary check of the specification accepts a grid only if the gates and the bindings of the
  record hold on it. `holds_of_satisfies` and `binaryHolds_of_satisfies` have it as the
  hypothesis `hbin`.

`hinoki-check holds` evaluates both sides of `BinaryFromSpec` on the grid of one capture; a
run is an evaluation, not a proof.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)

/-- **The binary half, as a proposition. NOT PROVED for any sections.** For every packed grid
and every binary input: if the binary check of the specification accepts them at the offset
that `Spec.expansionOffset` returns, the evaluator of the gates and the bindings of the record
`R` accepts the grid.

It is meant for the record `R` that `Spec.parse s e` returns, and is expected to be a theorem
there; what is missing is the simulation of `Spec.Binary.evaluate` (the unpacking of the grid
by `SeparatedBindings.read`, the forms, the derived wires and the gates) by the storing
readers of `Spec.parse`. For a fixed grid it is an implication between two evaluations, and
`hinoki-check holds` runs both of them on the grid of a capture. It says nothing about the
field equations, and it is not used for them. -/
def BinaryFromSpec (c : Spec.Circuit) (s : Spec.Sections) (e : Spec.Expansion)
    (R : Relation) : Prop :=
  ∀ (inputs grid : ByteArray) (offset : ℕ), Spec.expansionOffset c s e = .ok offset →
    Spec.Binary.evaluate (Spec.profile c) s e grid inputs offset = .ok () →
    R.evalBinary grid = true

variable {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
  {x inputs grid values : ByteArray}

/-- A satisfied instance has an accepted shape: `FieldRelation.readShape` returns the public
cells of `x` for the columns and rows of the record. So `Relation.publicCells` is not the
all-zero function of a rejected shape. -/
theorem readShape_of_satisfies (hR : Spec.parse s e = .ok R) (hplain : R.plain = true)
    (h : Spec.Satisfies c s e x inputs grid values) :
    ∃ cols, Spec.FieldRelation.readShape (Spec.profile c).shapeBytes x R.columns R.rows =
      .ok cols :=
  (evalField_of_checkField hR hplain h.1).1

/-- **The equations of the record from `Spec.Satisfies`.** `R` is the record of the sections
and has no bit product and no selection. Then the equations of `R` hold on the slot values of
the grid, with the public cells of the instance. No hypothesis about the binary half, and no
test of the record, is used.

NOT claimed for a record with bit products or selections (join-split). -/
theorem pallasHolds_of_satisfies (hR : Spec.parse s e = .ok R) (hplain : R.plain = true)
    (h : Spec.Satisfies c s e x inputs grid values) :
    PallasHolds R
      (fun a => ((R.publicCells (Spec.profile c).shapeBytes x a : ℕ) : PallasBaseField))
      (fun i => ((((R.slots[i]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
        ℕ) : PallasBaseField)) :=
  (evalField_iff R _ grid).mp (evalField_of_checkField hR hplain h.1).2

/-- **The gates and the bindings of the record from `Spec.Satisfies`, given the binary half.**
This is `BinaryFromSpec` restated on the model; all of its content is the hypothesis `hbin`,
which is not proved. It has no condition on the optional section, so it is also the statement
for join-split, where it is the only one. -/
theorem binaryHolds_of_satisfies (hbin : BinaryFromSpec c s e R)
    (h : Spec.Satisfies c s e x inputs grid values) : BinaryHolds R (gridBits grid) := by
  obtain ⟨offset, hoffset, heval⟩ := h.2
  exact (evalBinary_iff R grid).mp (hbin inputs grid offset hoffset heval)

/-- **`Holds` from `Spec.Satisfies`, given the binary half.** `R` is the record of the
sections and has no bit product and no selection; `hbin` is the binary half, NOT PROVED. Then
the equations, the gates and the bindings of `R` hold on the bits of the grid, with the public
cells of the instance. The field half of the conclusion does not depend on `hbin`
(`pallasHolds_of_satisfies`).

Without `hplain` the statement is false in general: `Holds` leaves the bit products and the
selections out, and `Relation.wf` does not imply `plain`. -/
theorem holds_of_satisfies (hR : Spec.parse s e = .ok R) (hplain : R.plain = true)
    (hbin : BinaryFromSpec c s e R) (h : Spec.Satisfies c s e x inputs grid values) :
    Holds R (fun a => ((R.publicCells (Spec.profile c).shapeBytes x a : ℕ) : PallasBaseField))
      (gridBits grid) :=
  (holds_iff R _ _).mpr ⟨pallasHolds_of_satisfies hR hplain h, binaryHolds_of_satisfies hbin h⟩

end PQZcash.Hinoki.ZK.RelationModel

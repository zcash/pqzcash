module

public import PQZcash.Hinoki.ZK.RelationSatisfiesField
public import PQZcash.Hinoki.ZK.RelationSatisfiesBinary
public import PQZcash.Hinoki.Spec.Prover.Execution

@[expose] public section

/-!
# From the satisfaction predicate of the specification to `Holds`

`Spec.Satisfies c s e x inputs grid values` is the predicate of the specification: the field
check `Spec.checkField` accepts, and the binary check `Spec.Binary.evaluate` accepts.
`RelationModel.Holds` is the predicate of the model, on the record `R` that `Spec.parse`
reads from the same sections. This file derives the second from the first.

* The field half (`RelationSatisfiesField.lean`): for a record with no bit product and no
  selection, `pallasHolds_of_satisfies` gives the equations of the record from
  `Spec.Satisfies`.
* The binary half (`RelationSatisfiesBinary.lean`): `binaryFromSpec_of_parse` proves the
  proposition `BinaryFromSpec c s e R` for the record of the sections, with no condition on
  the record. `binaryHolds_of_satisfies` gives the gates and the bindings of the record from
  `Spec.Satisfies`; it is also the statement for join-split.
* `holds_of_satisfies` puts the two together for a record with no bit product and no
  selection.

The only hypothesis about the key is `Spec.parse s e = .ok R`. It is proved for the sections
of no key; `hinoki-check` evaluates it on a capture. Nothing here says that the sections are
those of a pinned key, and nothing relates the bytes `x`, `inputs`, `grid`, `values` to the
Rust prover.

What is NOT covered: the bit products and the selections of join-split (`Holds` leaves them
out), the word additions and the binary inputs (the specification checks them;
`Relation.evalBinary` and `BinaryHolds` do not read them), and any converse.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)

/-- **The binary half, as a proposition.** For every packed grid and every binary input: if
the binary check of the specification accepts them at the offset that `Spec.expansionOffset`
returns, the evaluator of the gates and the bindings of the record `R` accepts the grid.

It is a theorem for the record `R` that `Spec.parse s e` returns (`binaryFromSpec_of_parse`);
for another record it is a hypothesis like any other. For a fixed grid it is an implication
between two evaluations, and `hinoki-check holds` runs both of them on the grid of a capture,
on a run that the field check accepts. It says nothing about the field equations, and it is
not used for them. -/
def BinaryFromSpec (c : Spec.Circuit) (s : Spec.Sections) (e : Spec.Expansion)
    (R : Relation) : Prop :=
  ∀ (inputs grid : ByteArray) (offset : ℕ), Spec.expansionOffset c s e = .ok offset →
    Spec.Binary.evaluate (Spec.profile c) s e grid inputs offset = .ok () →
    R.evalBinary grid = true

variable {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
  {x inputs grid values : ByteArray}

/-- **The binary half, for the record of the sections.** If `Spec.parse` reads the record `R`
from the sections `s` and the expansion `e`, the binary check of the specification accepts a
packed grid only if every gate and every binding of `R` holds on it
(`evalBinary_of_evaluate`). The circuit `c` is any; the offset is not used.

No condition on `R` is needed: not `Relation.wf`, and not the absence of bit products and
selections, which are in the field half. The word additions and the binary inputs are not in
the conclusion. -/
theorem binaryFromSpec_of_parse (hR : Spec.parse s e = .ok R) : BinaryFromSpec c s e R :=
  fun _ _ _ _ heval => evalBinary_of_evaluate hR heval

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

/-- **The gates and the bindings of the record from `Spec.Satisfies`.** `R` is the record of
the sections. Then the gates and the bindings of `R` hold on the bits of the grid
(`binaryFromSpec_of_parse`). It has no condition on the optional section, so it is also the
statement for join-split, where it is the only one: the bit products and the selections of
join-split are in no statement here. -/
theorem binaryHolds_of_satisfies (hR : Spec.parse s e = .ok R)
    (h : Spec.Satisfies c s e x inputs grid values) : BinaryHolds R (gridBits grid) := by
  obtain ⟨offset, hoffset, heval⟩ := h.2
  exact (evalBinary_iff R grid).mp (binaryFromSpec_of_parse hR inputs grid offset hoffset heval)

/-- **`Holds` from `Spec.Satisfies`.** `R` is the record of the sections and has no bit
product and no selection. Then the equations, the gates and the bindings of `R` hold on the
bits of the grid, with the public cells of the instance. The two halves are
`pallasHolds_of_satisfies` and `binaryHolds_of_satisfies`.

Without `hplain` the statement is false in general: `Holds` leaves the bit products and the
selections out, and `Relation.wf` does not imply `plain`. `hR` is a hypothesis: it is proved
for the sections of no key. -/
theorem holds_of_satisfies (hR : Spec.parse s e = .ok R) (hplain : R.plain = true)
    (h : Spec.Satisfies c s e x inputs grid values) :
    Holds R (fun a => ((R.publicCells (Spec.profile c).shapeBytes x a : ℕ) : PallasBaseField))
      (gridBits grid) :=
  (holds_iff R _ _).mpr ⟨pallasHolds_of_satisfies hR hplain h, binaryHolds_of_satisfies hR h⟩

end PQZcash.Hinoki.ZK.RelationModel

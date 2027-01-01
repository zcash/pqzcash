module

public import PQZcash.Hinoki.ZK.RelationExtra
public import PQZcash.Hinoki.ZK.RelationSatisfies

@[expose] public section

/-!
# From the specification to the equations with the optional section: two named propositions

For a record with no bit product and no selection, `RelationSatisfies.lean` derives
`PallasHolds` from `Spec.Satisfies`. For a record with an optional section (join-split) the
corresponding statement is about `PallasHoldsExtra` (`RelationExtra.lean`), and it is NOT
PROVED. This file names the two propositions it needs and derives it from them.

* `FieldExtraFromSpec s e R`: what the field check of the specification accepts, the evaluator
  with the optional section accepts. NOT PROVED for a record with an optional section. It is
  the simulation of `FieldRelation.readExtra` and `FieldRelation.readSelection` by
  `Relation.readOptional`. `hinoki-check holds` evaluates both sides on a capture.
* `ExtraDecides R`: the evaluator with the optional section returns `true` exactly when
  `PallasHoldsExtra` holds. NOT PROVED for a record with an optional section. It needs that
  the loops of `FieldRelation.indicators` compute `indicator`.
* `fieldExtraFromSpec_of_plain`, `extraDecides_of_plain`: both are theorems for a record with
  no bit product and no selection, where they are the statements of
  `RelationSatisfiesField.lean` and `RelationEval.lean`.
* `pallasHoldsExtra_of_satisfies`: `PallasHoldsExtra` from `Spec.Satisfies`, given the two.

Nothing here reaches the circuit record of join-split: no gate is defined for the optional
section.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)

/-- **The field half with the optional section, as a proposition. NOT PROVED for a record
with bit products or selections.** For every instance shape, instance, packed grid and
recorded slot values: if the field check of the specification accepts them on the sections,
the instance shape was accepted and the evaluator with the optional section accepts the grid.

It is meant for the record `R` that `Spec.parse s e` returns. For a record with no bit
product and no selection it is a theorem (`fieldExtraFromSpec_of_plain`). -/
def FieldExtraFromSpec (s : Spec.Sections) (R : Relation) : Prop :=
  ∀ (shape x grid values : ByteArray),
    Spec.checkField s.fields s.optional shape x grid values = .ok () →
    (∃ cols, Spec.FieldRelation.readShape shape x R.columns R.rows = .ok cols) ∧
      R.evalFieldExtra (R.publicCells shape x) grid = true

/-- **The evaluator with the optional section decides `PallasHoldsExtra`, as a proposition.
NOT PROVED for a record with bit products or selections.** For a record with no bit product
and no selection it is a theorem (`extraDecides_of_plain`). -/
def ExtraDecides (R : Relation) : Prop :=
  ∀ (pub : ℕ → ℕ) (grid : ByteArray), R.evalFieldExtra pub grid = true ↔
    PallasHoldsExtra R (fun c => ((pub c : ℕ) : PallasBaseField)) (fun s =>
      ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
        PallasBaseField))

variable {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
  {x inputs grid values : ByteArray}

/-- `FieldExtraFromSpec` for a record with no bit product and no selection: it is
`evalField_of_checkField`. -/
theorem fieldExtraFromSpec_of_plain (hR : Spec.parse s e = .ok R) (hplain : R.plain = true) :
    FieldExtraFromSpec s R := fun _ _ _ _ h => by
  obtain ⟨h1, h2⟩ := evalField_of_checkField hR hplain h
  exact ⟨h1, (evalFieldExtra_of_plain hplain _ _).trans h2⟩

/-- `ExtraDecides` for a record with no bit product and no selection: it is `evalField_iff`. -/
theorem extraDecides_of_plain (hplain : R.plain = true) : ExtraDecides R := fun pub grid => by
  rw [evalFieldExtra_of_plain hplain, pallasHoldsExtra_iff_of_plain R hplain]
  exact evalField_iff R pub grid

/-- **The equations with the optional section from `Spec.Satisfies`, given the two
propositions.** All of its content for a record with an optional section is in the
hypotheses `hspec` and `hdec`, which are NOT PROVED there. -/
theorem pallasHoldsExtra_of_satisfies (hspec : FieldExtraFromSpec s R) (hdec : ExtraDecides R)
    (h : Spec.Satisfies c s e x inputs grid values) :
    PallasHoldsExtra R
      (fun a => ((R.publicCells (Spec.profile c).shapeBytes x a : ℕ) : PallasBaseField))
      (fun i => ((((R.slots[i]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
        ℕ) : PallasBaseField)) :=
  (hdec _ grid).mp (hspec _ x grid values h.1).2

end PQZcash.Hinoki.ZK.RelationModel

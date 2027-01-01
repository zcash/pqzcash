module

public import PQZcash.Hinoki.ZK.RelationFacts
public import PQZcash.Hinoki.ZK.RelationGateExtra
public import PQZcash.Hinoki.ZK.RelationSatisfiesExtra

@[expose] public section

/-!
# The two facts of the join-split record from the relation, with the optional section

`RelationFacts.lean` derives the two facts `hcirc` and `hrel` of the key switch record from
`RelationModel.Holds`, for a record with no bit product and no selection, and for join-split
only `hcirc`. This file has the statement and the derivation for a record with an optional
section.

* `RelationModel.HoldsExtra R pub b`: the equations of `R` with its bit products and its
  selection rows (`PallasHoldsExtra`) hold on the slot values of the bits `b` with the public
  cells `pub`, and its gates and bindings hold on `b` (`BinaryHolds`). For a record with no
  optional section it is `Holds` (`holdsExtra_iff_of_plain`).
* `RelationModel.holdsExtra_of_satisfies`: `HoldsExtra` on the grid of a witness that
  `Spec.Satisfies` accepts, for the record `R` with `Spec.parse s e = .ok R`. No hypothesis
  on the optional section, and no test of the record.
* `Release.joinSplit2RelationFacts_of_holdsExtra`: for a record that passes `WF` at the JS2
  profile, if `HoldsExtra` holds on the bits of every satisfying witness, the two facts of
  `JoinSplit2RelationFacts` hold for the gate `RelationModel.gateExtra R (pub cx.stmt) e`:
  the gate of `RelationGateExtra.lean` with the weights `eqWeight e` of the equation point
  `e` and the coordinate mix `e 0`. The weights are those of the key switch gate
  `RelationModel.gate`; the mix is the first coordinate of the same point, as the Rust takes
  it (`Hinoki::batch`, `crates/hinoki/src/proof/mod.rs:273` at `2b8f971e4`). The field `hrel`
  quantifies over every `e`, and the gate is a parameter of the record, so this is the gate
  at the point the sumcheck of the model reduces to.

## What is not claimed

No bound is stated here; the bounds with this gate are in
`TraceRefinement/Internal/ComposedSatisfiesJs2.lean`. `hR` and `WF` are hypotheses;
`hinoki-check relation` evaluates them on a key capture, and they are proved for the
sections of no key. `HoldsExtra` says nothing of the word additions and the binary inputs,
as `Holds`. That the tables of the prover of the specification are those of `gateExtra` is
not proved (`ExtraTablesFromSpec`, `RelationGateTables.lean`), and that the Rust prover
builds the tables of the specification is by reading.

The results go one way. `holdsExtra_of_satisfies` and
`joinSplit2RelationFacts_of_holdsExtra` are implications, as is the gate sum
`gateSum_gateOfExtra`; no converse is stated: nothing proves that the gate sum at every
point gives `PallasHoldsExtra` back, or that bits on which `HoldsExtra` holds are the grid of
a witness that the specification accepts.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Recovery Checks
open PQZcash.Hinoki.Spec (Relation)

/-- **The relation with the optional section holds on grid bits.** The equations of `R`, with
its bit products and its selection rows, hold on the slot values of the bits `b` with the
public cells `pub`, and every gate and binding of `R` holds on `b`. It is `Holds` with
`PallasHoldsExtra` in place of `PallasHolds`; what `Holds` does not constrain of the binary
side (the word additions, the binary inputs, `index` and `slot`) it does not constrain
either, and it says nothing of Boolean slots. -/
def HoldsExtra (R : Relation) (pub : ℕ → PallasBaseField) (b : ℕ → Bool) : Prop :=
  PallasHoldsExtra R pub (fun s => (slotVal 20 b (limbs R) s : PallasBaseField)) ∧
    BinaryHolds R b

/-- `HoldsExtra` with the slot values written as integers of grid bits. -/
theorem holdsExtra_iff (R : Relation) (pub : ℕ → PallasBaseField) (b : ℕ → Bool) :
    HoldsExtra R pub b ↔
      PallasHoldsExtra R pub (fun s =>
        ((((R.slots[s]?).map fun x => bitsVal b x.bit x.width).getD 0 : ℕ) : PallasBaseField)) ∧
        BinaryHolds R b := by
  unfold HoldsExtra
  simp only [slotVal_limbs]

/-- For a record with no bit product and no selection, `HoldsExtra` is `Holds`. -/
theorem holdsExtra_iff_of_plain {R : Relation} (h : R.plain = true) (pub : ℕ → PallasBaseField)
    (b : ℕ → Bool) : HoldsExtra R pub b ↔ Holds R pub b := by
  unfold HoldsExtra Holds
  rw [pallasHoldsExtra_iff_of_plain R h]

variable {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
  {x inputs grid values : ByteArray}

/-- **`HoldsExtra` from `Spec.Satisfies`.** `R` is the record of the sections. Then the
equations of `R` with its bit products and its selection rows, its gates and its bindings
hold on the bits of the grid, with the public cells of the instance. The two halves are
`pallasHoldsExtra_of_parse` and `binaryHolds_of_satisfies`. `hR` is a hypothesis: it is
proved for the sections of no key. -/
theorem holdsExtra_of_satisfies (hR : Spec.parse s e = .ok R)
    (h : Spec.Satisfies c s e x inputs grid values) :
    HoldsExtra R
      (fun a => ((R.publicCells (Spec.profile c).shapeBytes x a : ℕ) : PallasBaseField))
      (gridBits grid) :=
  (holdsExtra_iff R _ _).mpr ⟨pallasHoldsExtra_of_parse hR h, binaryHolds_of_satisfies hR h⟩

end PQZcash.Hinoki.ZK.RelationModel

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
open CompElliptic.Fields.Pasta RelationModel
open PQZcash.Hinoki.Spec (Relation)

/-- **The two facts of the JS2 record from the relation, with the optional section.** Let `R`
pass the test at the JS2 profile. If the equations with the bit products and the selection
rows, the gates and the bindings of `R` hold on the bits of every satisfying witness, with
the public cells `pub` of its statement (`HoldsExtra`), then the two facts hold for the gate
`RelationModel.gateExtra` at those public cells: at the equation point `e`, the weights are
`eqWeight e` and the coordinate mix is `e 0`. The test `Relation.bitRowsOk` that the gate sum
needs follows from the groups `[2, 3, 4, 5, 3]` of the profile (`bitRowsOk_of_groups`).

The hypothesis `h` follows from `Spec.Satisfies` for the record of the sections
(`holdsExtra_of_satisfies`). `hwf` is proved for the relation of no key. -/
theorem joinSplit2RelationFacts_of_holdsExtra {Stmt Wit Hd : Type}
    {Satisfies : Stmt → Wit → Prop} {data : Stmt → Wit → ℕ → Bool} {R : Relation}
    (pub : Stmt → ℕ → PallasBaseField)
    (hwf : R.WF (Spec.profile .js2) (Spec.expectedDimensions .js2))
    (h : ∀ x w, Satisfies x w → RelationModel.HoldsExtra R (pub x) (data x w)) :
    JoinSplit2RelationFacts (Hd := Hd) Satisfies data R
      (fun cx e => RelationModel.gateExtra R (pub cx.stmt) e) where
  hcirc := joinSplit2_hcirc_of_binaryHolds hwf fun x w hw => (h x w hw).2
  hrel cx w hw e :=
    gateSum_gateExtra hwf (bitRowsOk_of_groups hwf rfl) (h cx.stmt w hw).1 e

end PQZcash.Hinoki.ZK.Release

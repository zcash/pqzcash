module

public import PQZcash.Hinoki.ZK.RelationGateExtra
public import PQZcash.Hinoki.ZK.RelationSatisfiesExtra

@[expose] public section

/-!
# The tables of the prover and the gate: an open proposition

The gate `gateOfExtra` (`RelationGateExtra.lean`) gives the rows of the bit products and of
the selections as the linear forms of the terminal claim. The prover of the specification
builds its tables for these rows differently (`PallasRun.readExtra`, `subsetBits`): for a
side of a selection row it reads entry 0 and the single-bit entries only, forms the index of
the bits, and puts the value of entry 0 (for the low and the middle side) or the mixed table
entry (for the high side) at that index. It rejects an entry above 1.

`ExtraTablesFromSpec` states that the two agree on what the specification accepts. It is NOT
PROVED here, and nothing uses it. It is not needed for the zero-knowledge bound of the model,
whose prover computes its round polynomials from `Gate.table`. It is part of a comparison of
the model prover with the bytes of the Rust prover (`Matches`).

## Why it should hold, and what it needs

For the rows of the products and of the runs of bit products both sides are the same linear
forms, by reading. For a selection row the linear forms use every entry of a side, and they
are the tables of the prover when

1. every slot that the row names is 0 or 1 (`Relation.extraBits`, with `extraBits_le_one`);
2. every entry at a mask with more than one bit is the product of its single-bit entries
   (`Relation.subsetsOk`, with the equations of the record, `PallasHoldsExtra`);
3. entry 0 of every side is one (`Relation.unitOk`, with the equations of the record).

The three tests are evaluated by `hinoki-check relation`; on the pinned join-split key all
three return `true`. These are conditions that should suffice, as read; no proof has checked
that they do, and they are not all necessary (the prover puts the value of entry 0 of the low
and of the middle side into its tables, and ignores entry 0 of the high side).
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)

/-- **The tables of the prover of the specification are the tables of the gate, as a
proposition. OPEN: not proved, and used by nothing.** For every instance, grid and recorded
slot values that the field check accepts, all weights `ws` and every `mix`: if
`PallasRun.readGates` and then `PallasRun.readExtra` return a batch on the sections, then
entry `j` of row `i` of group `g` of the batch is, in the Pallas base field, factor `j` of
row `i` of group `g` of `gateOfExtra R` on the slot integers of the grid.

It is meant for the record `R` that `Spec.parse s e` returns when the tests
`Relation.bitRowsOk`, `Relation.extraBits`, `Relation.subsetsOk` and `Relation.unitOk` return
`true` on it. For other `s` and `R` it can be false. The public cells do not enter the
tables, so they are left arbitrary. -/
def ExtraTablesFromSpec (s : Spec.Sections) (R : Relation) : Prop :=
  ∀ (shape x grid values : ByteArray) (ws : Array ℕ) (mix : ℕ) (bat bat' : Spec.PallasRun.Batch)
    (pub : ℕ → PallasBaseField),
    Spec.checkField s.fields s.optional shape x grid values = .ok () →
    Spec.FieldRelation.exact "Pallas gate tables" s.fields
        (Spec.PallasRun.readGates shape x grid values ws) = .ok bat →
    Spec.FieldRelation.exact "Pallas lookup tables" s.optional
        (Spec.PallasRun.readExtra bat ws mix) = .ok bat' →
    ∀ g j i : ℕ,
      (((((bat'.groups.getD g default).rows.getD i #[]).getD j 0 : ℕ) : PallasBaseField)) =
        (gateOfExtra R pub (fun k => ((ws.getD k 0 : ℕ) : PallasBaseField))
          ((mix : ℕ) : PallasBaseField)).table R.slots.size
          (fun t => ((((R.slots[t]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
            ℕ) : PallasBaseField)) g j i

end PQZcash.Hinoki.ZK.RelationModel

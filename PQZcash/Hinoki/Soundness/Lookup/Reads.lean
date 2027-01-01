module

public import PQZcash.Hinoki.Soundness.Composition.Verifier
public import PQZcash.Hinoki.Soundness.Lookup.Checks

@[expose] public section

/-!
# The split lookup: each query reads a row of its table

The top theorems conclude that the message satisfies the relation (`Composition.relationOf`):
every equation of the relation is zero at the slots' values that the message gives. This file
says what that means for a query of a point selection. The query's two equations are what the
selection adds to them (`added`) and what else the equation has (`rest`). If they hold, minus
the rest of the two equations is the table's point at the query's index, times the value of the
low group's empty subset (`reads_table`). For a query of the plain table that subset is the unit
slot, so the two equations read the table's row at the index. For a query of the tagged table it
is the query's flag, so they read that row, or zero for a disabled query.

## What the theorem needs, and what gives it

* `Relation.inRange`, `Relation.evenEquations` and `Relation.ownEquations`: checks of the key.
  `Relation.parse` gives the first two (`of_inRange`, `evenEquations_of_parse`). The third is
  checked by `Relation.ownEquations` (`ownEquations_iff`), and halo2's compiler makes it true.
* `Lowered`, of the slots' values that the message gives, the query, and the ten bits of its
  index. It is about the values, not the key, so no check of a key decides it. For a circuit
  that `split_lookup` compiled, the widths of the bits' slots, the equations of the bit products
  and the equation of the unit slot give it (the module docstring of
  `Hinoki/Soundness/Lookup.lean`); the relation does not record which slots are the bits.

## What is proved

* `reads_of_equationsHold`: for any values of the slots at which the equations hold.
* `reads_table`: for the values that a message gives, where `relationOf` holds.

Not proved: that the table is the one that the circuit's author meant, nor that the rest of the
two equations is minus the coordinates that the circuit looks up. Both are about halo2's
compiler.
-/

namespace PQZcash.Hinoki.Pallas.Lookup

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64

/-- The Pallas base field, which the slots' values are in. -/
local notation "Fp" => PallasBaseField

/-- **What an equation has besides a point selection's share**: the value of the equation less
what the selection adds to it. Where the equation holds, the selection's share is minus this.
For an equation that halo2's compiler wrote for a query, it is minus the coordinate that the
circuit looks up (`split_lookup`). -/
def rest (r : Relation) (publicInputs : List (List Fp)) (slots : ℕ → Fp)
    (selection : Relation.Selection) (equation : ℕ) : Fp :=
  equationValue r publicInputs slots equation - added selection slots equation

/-- **Each query reads a row of its table, at values where the equations hold.** For a query of
a point selection of a relation that passes the checks of its range and of the queries'
equations, and bits of its index that meet `Lowered`, minus the rest of each of its two
equations is the table's coordinate at the index, times the value of the low group's empty
subset. -/
theorem reads_of_equationsHold {r : Relation} {publicInputs : List (List Fp)} {slots : ℕ → Fp}
    (hhold : EquationsHold r publicInputs slots) (hrange : r.inRange = true)
    (heven : r.evenEquations = true) (hown : r.ownEquations = true)
    {selection : Relation.Selection} (hselection : selection ∈ r.selections)
    {row : Relation.SelectionRow} (hrow : row ∈ selection.rows) {β : ℕ → Fp}
    (hlowered : Lowered slots row β) :
    -rest r publicInputs slots selection row.equation
        = group slots row.low 0 * entry selection (index β) 0
      ∧ -rest r publicInputs slots selection (row.equation + 1)
        = group slots row.low 0 * entry selection (index β) 1 := by
  have hmem : selection ∈ r.selections.toList := Array.mem_toList_iff.mpr hselection
  have hbelow := (of_inRange hrange hselection).2 row hrow
  obtain ⟨h0, h1⟩ := added_of_own selection slots
    ((Relation.evenEquations_iff r).mp heven selection hmem)
    ((ownEquations_iff r).mp hown selection hmem) hrow
  have hzero0 := hhold row.equation (by omega)
  have hzero1 := hhold (row.equation + 1) hbelow
  refine ⟨?_, ?_⟩
  · rw [← selected_of_lowered selection hlowered 0, ← h0, rest, hzero0]
    ring
  · rw [← selected_of_lowered selection hlowered 1, ← h1, rest, hzero1]
    ring

/-- **Each query reads a row of its table, where the message satisfies the relation.** If
`relationOf key P publicInputs message` holds (the conclusion of the top theorems), the key's
relation passes the checks of its range and of the queries' equations, and the bits of a query's
index meet `Lowered` at the slots' values that the message gives, then minus the rest of each of
the query's two equations is the table's coordinate at the index, times the value of the low
group's empty subset: the unit slot for the plain table, and the query's flag for the tagged
one. -/
theorem reads_table {key : Key} {P : Composition.KeyParts key} {publicInputs : List (List Fp)}
    {message : List F128} (hrelation : Composition.relationOf key P publicInputs message)
    (hrange : key.relation.inRange = true) (heven : key.relation.evenEquations = true)
    (hown : key.relation.ownEquations = true)
    {selection : Relation.Selection} (hselection : selection ∈ key.relation.selections)
    {row : Relation.SelectionRow} (hrow : row ∈ selection.rows) {β : ℕ → Fp}
    (hlowered : Lowered (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message))
      row β) :
    -rest key.relation publicInputs
          (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message)) selection
          row.equation
        = group (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message)) row.low 0
          * entry selection (index β) 0
      ∧ -rest key.relation publicInputs
          (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message)) selection
          (row.equation + 1)
        = group (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message)) row.low 0
          * entry selection (index β) 1 :=
  reads_of_equationsHold hrelation.1 hrange heven hown hselection hrow hlowered

end PQZcash.Hinoki.Pallas.Lookup

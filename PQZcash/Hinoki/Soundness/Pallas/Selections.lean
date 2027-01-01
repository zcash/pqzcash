module

public import PQZcash.Hinoki.Soundness.Lookup.Projection
public import PQZcash.Hinoki.Soundness.Pallas.Gate

@[expose] public section

/-!
# The tables of a point selection

The gate polynomial has three tables for each point selection of the relation, and
`SelectionTables.Fit` says what is taken of them. This file gives the tables, those of the split
lookup, and proves that they fit.

* `selectionTables` are the tables: the low and the middle group's indicators, and the high
  group's with the points of the table, the weights of the query's two equations and the mix of
  the two coordinates.
* `fit_selectionTables` is `SelectionTables.Fit` for them, from `Lookup.sum_tables_eq_sum_added`
  and `Lookup.wordsValue_projectSelection`.
* `fit_of_batch` is the same for the point selections of a relation and the batch of its
  equations. What it takes of the relation is that its indices are in range, which
  `Relation.parse` checks, and that the first equation of each query is even
  (`Lookup.EvenEquations`), which is a hypothesis here: the Rust verifier does not check it,
  and a compiled circuit that `Relation.parse` returns has it.
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-- **The tables of a point selection**: those of the split lookup, for the slots' values, the
weights of the equations and the mix of the batch. -/
def selectionTables (batch : Batch) (slots : ℕ → Fp) (selection : Relation.Selection) :
    SelectionTables where
  low := Lookup.lowTable selection slots
  middle := Lookup.middleTable selection slots
  high := Lookup.highTable selection batch slots

/-- The batch of a table at a point of the whole cube is the sum of the table's entries with
the point's weights. -/
theorem tableAt_zero (point : List Fp) (table : ℕ → Fp) :
    tableAt point table 0
      = ∑ k ∈ Finset.range (2 ^ point.length), (eqTable point).getD k 0 * table k := by
  simp only [tableAt, Nat.mul_zero, Nat.add_zero]

/-- **The tables of the split lookup fit.** The weights of the equations are the table of a
point and the mix is the point's first coordinate, the cube has the six coordinates of a pair of
masks and enough for the queries, the first equation of each query is even, and the equations
and the slots of the queries are those of the batch. -/
theorem fit_selectionTables (selection : Relation.Selection) (batch : Batch) (slots : ℕ → Fp)
    {bits : ℕ} {weights : List Fp} (hbits : 6 ≤ bits)
    (hrows : selection.rows.length ≤ 2 ^ (bits - 6))
    (hequations : batch.equations = eqTable weights)
    (hmix : batch.coordinateMix = (weights[0]?).getD 0)
    (heven : Lookup.EvenEquations selection)
    (hbelow : Lookup.EquationsBelow selection batch.equations.size)
    (hslots : Lookup.SlotsBelow selection batch.words.size) :
    (selectionTables batch slots selection).Fit selection batch bits slots where
  sum := Lookup.sum_tables_eq_sum_added selection batch slots hbits hrows hequations hmix heven
    hbelow
  words := by
    intro point a b c words hpoint hsize
    have h := Lookup.wordsValue_projectSelection selection point a b c
      { batch with words := words } slots
      (by
        rw [show ({ batch with words := words } : Batch).words.size = words.size from rfl, hsize]
        exact hslots)
      (by omega)
    rw [tableAt_zero, tableAt_zero, tableAt_zero]
    exact h

/-- **The tables of the point selections of a relation fit the batch of its equations**, for a
relation with its indices in range and the first equation of each query even. -/
theorem fit_of_batch (r : Relation) (publicInputs : List (List PallasBaseField))
    (t : Transcript) (slots : ℕ → Fp) (hrange : r.inRange = true)
    (heven : ∀ selection ∈ r.selections.toList, Lookup.EvenEquations selection) :
    ∀ selection ∈ r.selections.toList,
      (selectionTables ((r.batch publicInputs t).runTables O).1 slots selection).Fit selection
        ((r.batch publicInputs t).runTables O).1 r.gateRounds slots := by
  intro selection hselection
  have hmem : selection ∈ r.selections := Array.mem_toList_iff.mp hselection
  obtain ⟨weights, hlength, hequations, hmix⟩ := equations_of_batch (O := O) r publicInputs t
  have hsize := (constant_add_wordsValue_of_batch (O := O) (slots := fun _ => 0) r publicInputs t
    (fun _ _ => rfl)).1
  obtain ⟨hbits, hrows⟩ := Lookup.rounds_of_mem hmem
  obtain ⟨hbelowSlots, hbelowEquations⟩ := Lookup.of_inRange hrange hmem
  refine fit_selectionTables selection _ slots hbits hrows hequations hmix
    (heven selection hselection) ?_ ?_
  · intro row hrow
    rw [hequations, size_eqTable, hlength]
    exact lt_of_lt_of_le (hbelowEquations row hrow) (le_two_pow_arity _)
  · rw [hsize]
    exact hbelowSlots

end PQZcash.Hinoki.Pallas

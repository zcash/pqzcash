module

public import PQZcash.Hinoki.Soundness.Lookup.Projection

@[expose] public section

/-!
# The split lookup: the two equations of a query in the relation

A point selection adds to the equations of the relation (`added` in
`Hinoki/Soundness/Lookup/Projection.lean`), and `Hinoki/Soundness/Lookup.lean` says what the two
equations of one query mean for the slots. This file joins the two. Where each query has its own
pair of equations, an even one and the next, what the selection adds to the pair is what that one
query selects (`added_of_own`). So if what the selection adds to the two equations is `x` and
`y`, they are the coordinates of the table's point at the query's index (`plain_of_added`), or,
for the tagged table, the query is disabled with the index and both coordinates zero
(`tagged_of_added`).

## What the lemma needs, and what gives it

* `EvenEquations` and `OwnEquations`: the first equation of each query is even, and no two
  queries have the same. halo2's compiler gives each query two new equations, after an even
  number of them (`split_lookup`). `Relation.parse` refuses a query on an odd equation
  (`evenEquations_of_parse` in `PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`), and does
  not check the second. halo2's verifier checks neither. `Relation.evenEquations` and
  `Relation.ownEquations` check them of every selection of a relation
  (`PQZcash/Hinoki/Soundness/KeyConditions.lean`, `Hinoki/Soundness/Lookup/Checks.lean`).
* `Lowered`: the bits of the index are bits and the subsets of each group are linked by them, as
  `Hinoki/Soundness/Lookup.lean` says, with the equations of the bit products that enforce the
  links (`group_of_bitProduct`).
* The two equations, `added … - x = 0` and `added … - y = 0`, are hypotheses in the form in which
  the compiler writes them: the selection's share, and a linear form that is minus the
  coordinate.

## What is proved

* `added_of_own`: what a selection adds to the two equations of a query is what the query selects
  of each coordinate.
* `plain_of_added`, `tagged_of_added`: what the two equations say of the slots' values.

Not proved: that the equations `row.equation` and the next of a compiled circuit have no other
term than the selection's share and minus the coordinate. That is about halo2's compiler, and
the equations of the relation at the slots are not defined in this file.
-/

namespace PQZcash.Hinoki.Pallas.Lookup

open CompElliptic.Fields.Pasta Finset

/-- The Pallas base field, which the slots' values are in. -/
local notation "Fp" => PallasBaseField

/-- **Each query has its own equations**: no two queries of the selection have the same first
equation. halo2's compiler gives each query two new equations (`split_lookup`). `Relation.parse`
does not check it, and neither does halo2's verifier. `Relation.ownEquations` checks it
(`ownEquations_iff`). -/
def OwnEquations (selection : Relation.Selection) : Prop :=
  (selection.rows.map (·.equation)).Nodup

/-- In a list whose keys differ, the sum of the terms of the entries with one entry's key is that
entry's term. -/
theorem sum_map_single {α : Type} (key : α → ℕ) (g : α → Fp) : ∀ (l : List α),
    (l.map key).Nodup → ∀ a ∈ l, (l.map fun b => if key b = key a then g b else 0).sum = g a
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: l, hnodup, a, ha => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · have hzero : (l.map fun b => if key b = key a then g b else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact ite_eq_right fun h => hnodup.1 (List.mem_map.mpr ⟨c, hc, h⟩)
      rw [hzero, add_zero]
      exact ite_eq_left rfl
    · have hne : ¬key b = key a := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [ite_eq_right hne, zero_add, sum_map_single key g l hnodup.2 a ha]

/-- What a selection adds to the two equations of a query. Where the first equation of each query
is even and each query has its own, a query's first equation gets what that query selects of the
first coordinate, and the next equation what it selects of the second. -/
theorem added_of_own (selection : Relation.Selection) (v : ℕ → Fp)
    (heven : EvenEquations selection) (hown : OwnEquations selection)
    {row : Relation.SelectionRow} (hrow : row ∈ selection.rows) :
    added selection v row.equation = selected selection v row 0
      ∧ added selection v (row.equation + 1) = selected selection v row 1 := by
  have hparity := heven row hrow
  constructor
  · have hterm : ∀ other ∈ selection.rows,
        (if other.equation = row.equation then selected selection v other 0 else 0)
            + (if other.equation + 1 = row.equation then selected selection v other 1 else 0)
          = if other.equation = row.equation then selected selection v other 0 else 0 := by
      intro other hother
      have hparity' := heven other hother
      rw [ite_eq_right (show ¬other.equation + 1 = row.equation by omega), add_zero]
    rw [added, List.map_congr_left hterm]
    exact sum_map_single (fun other : Relation.SelectionRow => other.equation)
      (fun other => selected selection v other 0) selection.rows hown row hrow
  · have hterm : ∀ other ∈ selection.rows,
        (if other.equation = row.equation + 1 then selected selection v other 0 else 0)
            + (if other.equation + 1 = row.equation + 1 then selected selection v other 1
              else 0)
          = if other.equation = row.equation then selected selection v other 1 else 0 := by
      intro other hother
      have hparity' := heven other hother
      rw [ite_eq_right (show ¬other.equation = row.equation + 1 by omega), zero_add]
      by_cases h : other.equation = row.equation <;> simp [h]
    rw [added, List.map_congr_left hterm]
    exact sum_map_single (fun other : Relation.SelectionRow => other.equation)
      (fun other => selected selection v other 1) selection.rows hown row hrow

/-- **The two equations of a query of the plain table, in the relation.** If what the selection
adds to the query's two equations is `x` and `y`, they are the coordinates of the table's point
at the index. -/
theorem plain_of_added (selection : Relation.Selection) {v : ℕ → Fp}
    {row : Relation.SelectionRow} {β : ℕ → Fp} (h : Lowered v row β)
    (heven : EvenEquations selection) (hown : OwnEquations selection)
    (hrow : row ∈ selection.rows) (hunit : group v row.low 0 = 1) {x y : Fp}
    (hx : added selection v row.equation - x = 0)
    (hy : added selection v (row.equation + 1) - y = 0) :
    x = entry selection (index β) 0 ∧ y = entry selection (index β) 1 := by
  obtain ⟨h0, h1⟩ := added_of_own selection v heven hown hrow
  rw [h0] at hx
  rw [h1] at hy
  exact plain_of_equations selection h hunit hx hy

/-- **The two equations of a query of the tagged table, in the relation.** With the flag a bit
and the equation `(1 - flag) * index = 0`, the query is enabled with the table's point at the
index, or disabled with the index and both coordinates zero. -/
theorem tagged_of_added (selection : Relation.Selection) {v : ℕ → Fp}
    {row : Relation.SelectionRow} {β : ℕ → Fp} (h : Lowered v row β)
    (heven : EvenEquations selection) (hown : OwnEquations selection)
    (hrow : row ∈ selection.rows) (hflag : group v row.low 0 = 0 ∨ group v row.low 0 = 1)
    {i x y : Fp} (hindex : (1 - group v row.low 0) * i = 0)
    (hx : added selection v row.equation - x = 0)
    (hy : added selection v (row.equation + 1) - y = 0) :
    (group v row.low 0 = 1 ∧ x = entry selection (index β) 0 ∧ y = entry selection (index β) 1)
      ∨ (group v row.low 0 = 0 ∧ i = 0 ∧ x = 0 ∧ y = 0) := by
  obtain ⟨h0, h1⟩ := added_of_own selection v heven hown hrow
  rw [h0] at hx
  rw [h1] at hy
  exact tagged_of_equations selection h hflag hindex hx hy

end PQZcash.Hinoki.Pallas.Lookup

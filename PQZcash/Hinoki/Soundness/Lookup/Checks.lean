module

public import PQZcash.Hinoki.Soundness.KeyConditions.Checks
public import PQZcash.Hinoki.Soundness.Lookup.Equations

@[expose] public section

/-!
# The split lookup: the check that each query has its own equations

What the two equations of a query mean (`Hinoki/Soundness/Lookup/Equations.lean`) needs that no
two queries of a selection have the same first equation (`Lookup.OwnEquations`). halo2's
compiler makes it so, and neither `Relation.parse` nor halo2's verifier checks it.
`Relation.ownEquations` (`Hinoki/Soundness/KeyConditions/Checks.lean`) checks it of every
selection of a relation, by sorting each selection's first equations and comparing each with the
next. This file proves that the check is true exactly when the property holds.

## What is proved

* `increasing_iff_nodup`: a list in order is increasing exactly when no number is in it twice.
* `ownEquations_iff`: `Relation.ownEquations` holds exactly when every point selection has
  `Lookup.OwnEquations`.
-/

namespace PQZcash.Hinoki.Pallas.Lookup

/-- **A list in order is increasing exactly when no number is in it twice.** -/
theorem increasing_iff_nodup : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) →
    (Relation.increasing l = true ↔ l.Nodup)
  | [], _ => by simp [Relation.increasing]
  | [_], _ => by simp [Relation.increasing]
  | first :: second :: rest, h => by
    have htail := List.Pairwise.of_cons h
    have hfirst : ∀ x ∈ second :: rest, first ≤ x := fun _ hx => List.rel_of_pairwise_cons h hx
    rw [Relation.increasing, Bool.and_eq_true, decide_eq_true_eq, increasing_iff_nodup htail,
      List.nodup_cons (a := first)]
    constructor
    · rintro ⟨hlt, hnodup⟩
      refine ⟨fun hmem => ?_, hnodup⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · omega
      · have := List.rel_of_pairwise_cons htail hmem
        omega
    · rintro ⟨hnot, hnodup⟩
      have hle := hfirst second List.mem_cons_self
      have hne : first ≠ second := fun heq => hnot (heq ▸ List.mem_cons_self)
      exact ⟨by omega, hnodup⟩

/-- **The check of the queries' own equations** is true exactly when every point selection of
the relation has `OwnEquations`. -/
theorem ownEquations_iff (r : Relation) :
    r.ownEquations = true ↔ ∀ selection ∈ r.selections.toList, OwnEquations selection := by
  simp only [Relation.ownEquations, Array.all_eq_true_iff_forall_mem, Array.mem_toList_iff,
    OwnEquations]
  refine forall₂_congr fun selection _ => ?_
  have hsorted := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simpa using Nat.le_total a b) (selection.rows.map (·.equation))
  rw [increasing_iff_nodup (hsorted.imp fun h => by simpa using h),
    (List.mergeSort_perm _ _).nodup_iff]

end PQZcash.Hinoki.Pallas.Lookup

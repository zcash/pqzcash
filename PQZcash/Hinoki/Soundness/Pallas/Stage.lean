module

public import PQZcash.Hinoki.Soundness.Pallas.Project

@[expose] public section

/-!
# The masked Pallas reduction: what joins its steps

The third stage of the Hinoki verifier batches the equations of the relation, runs the gate
sumcheck on what the batch leaves, projects the values that the sumcheck ended with onto the
slots, and ends its exchange with a batch of the forms that have to be zero. This file has two
facts that a lemma of the stage joins the steps with.

* `sum_prod_eq_claim`: when each value that the gate sumcheck ended with is the value of its
  table at the point, the terminal products add up to the claim of the gate's tables after all
  the challenges.
* `formCount` is the number of the forms that `finish` batches, which bounds the set of the
  batch's challenge (`card_batchSet_le_of_size`).

Not proved in this file: the stage as one lemma, which is `Composition.equationsHold_or_pallasWrong`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Steps.lean`). No challenge is sampled here, and no
probability is said. `ProductsHaveForms` is assumed, for the number of factors of a terminal
product (`map_gateDegrees`).
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## The values that the gate sumcheck ended with -/

/-- The values of all the forms that were sent, at the pads. -/
theorem sentValues_size (factors : Array Affine) (pads : ℕ → Fp) :
    sentValues factors pads factors.size = factors.toList.map (·.eval pads) := by
  rw [← map_range_getD (fun a : Affine => a.eval pads) factors.toList (Affine.public 0),
    Array.length_toList, sentValues]
  refine List.map_congr_left fun i _ => ?_
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- Groups that take the products in order have a form each. -/
theorem one_le_degree_of_covers {r : Relation} :
    ∀ {groups : List Relation.GateGroup} {first : ℕ}, Covers r first groups →
      ∀ group ∈ groups, 1 ≤ group.degree
  | [], _, _, _, hmem => absurd hmem List.not_mem_nil
  | _ :: _, _, hcovers, group, hmem => by
    obtain ⟨hdegree, -, hrest⟩ := covers_cons hcovers
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hdegree
    · exact one_le_degree_of_covers hrest group hmem

/-- When every product has a form, a terminal product has as many factors as its degree. -/
theorem map_gateDegrees (r : Relation) (h : ProductsHaveForms r) :
    r.gateDegrees.map (fun degree => 1 + (degree - 1)) = r.gateDegrees := by
  have hone : ∀ degree ∈ r.gateDegrees, 1 ≤ degree := by
    intro degree hdegree
    rw [Relation.gateDegrees, List.mem_append] at hdegree
    rcases hdegree with h1 | h2
    · obtain ⟨group, hgroup, rfl⟩ := List.mem_map.mp h1
      exact one_le_degree_of_covers (covers_gateGroups r h) group hgroup
    · rw [(List.mem_replicate.mp h2).2]
      norm_num
  calc r.gateDegrees.map (fun degree => 1 + (degree - 1)) = r.gateDegrees.map id :=
        List.map_congr_left fun degree hdegree => by
          have := hone degree hdegree
          simp only [id]
          omega
    _ = r.gateDegrees := List.map_id _

/-- **With the values of the gate's tables, the terminal products add up to the gate
polynomial's value at the point.** The values that the gate sumcheck ended with come in groups,
one for each terminal product. If each is the value of its table at the point, the sum of the
products of the groups' values is the claim of the gate's tables after all the challenges. -/
theorem sum_prod_eq_claim (r : Relation) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) {point : List Fp}
    (pads : ℕ → Fp) {factors : Array Affine} {groups : List (List Affine)}
    (hflat : factors.toList = groups.flatten) (hlengths : groups.map List.length = r.gateDegrees)
    (hpoint : point.length = r.gateRounds)
    (hvalues : sentValues factors pads r.gateDegrees.sum
      = tableValues r equations tables slots point) :
    (groups.map fun group => (group.map (·.eval pads)).prod).sum
      = (tablesSumcheck r.gateRounds r.gateDegree (gateTables r equations tables slots)
          (length_le_gateDegree r equations tables slots)).claim point := by
  have hsize : factors.size = r.gateDegrees.sum := by
    rw [← Array.length_toList, hflat, List.length_flatten, hlengths]
  rw [← hsize, sentValues_size, hflat, tableValues, List.map_flatten, List.map_flatten]
    at hvalues
  have hgroups : groups.map (List.map (·.eval pads))
      = (gateTables r equations tables slots).map
        (List.map fun table => tableAt point table 0) := by
    rw [List.eq_iff_flatten_eq]
    refine ⟨hvalues, ?_⟩
    have h1 : (groups.map (List.map (·.eval pads))).map List.length
        = groups.map List.length := by
      rw [List.map_map]
      exact List.map_congr_left fun g _ => by simp
    have h2 : ((gateTables r equations tables slots).map
          (List.map fun table => tableAt point table 0)).map List.length
        = (gateTables r equations tables slots).map List.length := by
      rw [List.map_map]
      exact List.map_congr_left fun g _ => by simp
    rw [h1, h2, hlengths, map_length_gateTables]
  have hl : (groups.map fun group => (group.map (·.eval pads)).prod)
      = (groups.map (List.map (·.eval pads))).map List.prod := by
    rw [List.map_map]
    rfl
  have hr : ((gateTables r equations tables slots).map fun group =>
        (group.map fun table => tableAt point table 0).prod)
      = ((gateTables r equations tables slots).map
        (List.map fun table => tableAt point table 0)).map List.prod := by
    rw [List.map_map]
    rfl
  rw [claim_tablesSumcheck_all _ _ _ _ hpoint, hl, hr, hgroups]

/-! ## The forms that `finish` batches -/

/-- **The number of the forms that `finish` batches**, for a layout: for each product 5 with
the products' own sacrifices and 2 with the check of the products in one batch, one for the sum
of the terminal products, and 6 for the check in one batch. -/
def formCount (layout : PallasLayout) : ℕ :=
  (if layout.batched then 2 else 5) * layout.products + 1 + (if layout.batched then 6 else 0)

/-- The set of the batch of the forms has at most as many elements as there are forms. -/
theorem card_batchSet_le_of_size (pads : ℕ → Fp) (target : Fp) (value : Affine)
    {checks : Array Affine} {n : ℕ} (h : checks.size = n) :
    (batchSet pads target value checks.toList).card ≤ n :=
  (card_batchSet_le pads target value checks.toList).trans (by rw [Array.length_toList, h])

end PQZcash.Hinoki.Pallas

module

public import Mathlib.Data.List.SplitBy
public import PQZcash.Hinoki.Layout

@[expose] public section

/-!
# The groups of the gate sumcheck, as halo2 makes them

`Relation.gateGroups` (`PQZcash/Hinoki/Layout.lean`) groups the products of a compiled circuit
for the gate sumcheck of the masked Pallas reduction. halo2 groups them in `Layout::new`
(`proof/reductions/pallas_gate_sumcheck/mod.rs:92-116`, with `bit_product_groups`, `:34-36`;
the paths are under `halo2_proofs/src/plonk/hinoki/`). `Relation.halo2GateGroups` transcribes
those lines: the products in runs of neighbours with the same number of forms (`chunk_by`,
which is `List.splitBy`), each run a group with the range of its products; the bit products in
runs with the same right slot; and, if there are such runs, a first group of two forms that
takes them, which is added if the first group has another number of forms.

`Relation.gateGroups_eq_halo2` says that `gateGroups` is that, for every compiled circuit,
with a group's number of products the length of its range. `gateGroups` splits the numbers of
forms where halo2 splits the products, and the two give the same runs
(`List.splitBy_map`).

## What is proved, and what is not

Proved: `Relation.gateGroups_eq_halo2`. That `halo2GateGroups` is halo2's `Layout::new` is read
by eye.
-/

namespace List

/-- The loop of `splitBy` on the images of a list splits them where the loop on the list splits
it with the relation of the images. -/
theorem splitBy_loop_map {α β : Type} (f : α → β) (R : β → β → Bool) (l : List α) (b : α)
    (r : List α) (acc : List (List α)) :
    splitBy.loop R (l.map f) (f b) (r.map f) (acc.map (map f))
      = (splitBy.loop (fun x y => R (f x) (f y)) l b r acc).map (map f) := by
  induction l generalizing b r acc with
  | nil => simp [splitBy.loop, map_reverse]
  | cons a as ih =>
    simp only [map_cons, splitBy.loop]
    cases R (f b) (f a) with
    | true => exact ih a (b :: r) acc
    | false =>
      have := ih a [] ((b :: r).reverse :: acc)
      simpa [map_reverse] using this

/-- **Splitting the images of a list** gives the images of the runs of the list under the
relation of the images. -/
theorem splitBy_map {α β : Type} (f : α → β) (R : β → β → Bool) (l : List α) :
    (l.map f).splitBy R = (l.splitBy fun x y => R (f x) (f y)).map (map f) := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [map_cons, splitBy]
    exact splitBy_loop_map f R as a [] []

end List

namespace PQZcash.Hinoki.Relation

/-- A group of the gate sumcheck as halo2 holds it (`Group`,
`proof/reductions/pallas_gate_sumcheck/mod.rs:20-24`): the range of its products, their number
of forms, and the number of runs of bit products that it takes. -/
structure Halo2GateGroup where
  /-- The first product (`terms.start`). -/
  start : ℕ
  /-- The product after the last (`terms.end`). -/
  stop : ℕ
  /-- The number of forms of each product (`degree`). -/
  degree : ℕ
  /-- The number of runs of bit products (`bit_groups`). -/
  bitGroups : ℕ

/-- The groups of runs of products from the product `start` on (`Layout::new`, `:94-104`): each
run is a group of the products from `start` to `start` and its length, with the number of forms
of its first product (`terms[0].factors.len()`). -/
def halo2Runs (start : ℕ) : List (List Product) → List Halo2GateGroup
  | [] => []
  | run :: runs =>
    { start := start
      stop := start + run.length
      degree := match run with
        | product :: _ => product.forms.length
        | [] => 0
      bitGroups := 0 } :: halo2Runs (start + run.length) runs

/-- **The groups of the gate sumcheck, as halo2 makes them** (`Layout::new`,
`proof/reductions/pallas_gate_sumcheck/mod.rs:93-116`): the products in runs with the same
number of forms (`chunk_by`, `:96`), each a group; the bit products in runs with the same right
slot (`bit_product_groups`, `:34-36`, counted at `:105`); and, if there are some, the first
group takes them if it has two forms, and else a group of two forms and no product that takes
them goes first (`:106-117`). -/
def halo2GateGroups (r : Relation) : List Halo2GateGroup :=
  let groups := halo2Runs 0
    (r.products.toList.splitBy fun a b => a.forms.length == b.forms.length)
  let bitGroups := (r.bitProducts.toList.splitBy fun a b => a.right == b.right).length
  if bitGroups ≠ 0 then
    match groups with
    | group :: rest =>
      if group.degree = 2 then { group with bitGroups := bitGroups } :: rest
      else { start := 0, stop := 0, degree := 2, bitGroups := bitGroups } :: group :: rest
    | [] => [{ start := 0, stop := 0, degree := 2, bitGroups := bitGroups }]
  else groups

/-- A group as `Relation.gateGroups` holds it: the number of its products instead of their
range. -/
def Halo2GateGroup.toGateGroup (group : Halo2GateGroup) : GateGroup where
  terms := group.stop - group.start
  degree := group.degree
  bitGroups := group.bitGroups

/-- halo2's groups of runs that are not empty are the runs with their lengths and the numbers of
forms of their first products. -/
theorem halo2Runs_map (start : ℕ) (runs : List (List Product)) (hruns : [] ∉ runs) :
    (halo2Runs start runs).map Halo2GateGroup.toGateGroup
      = runs.filterMap fun run => (run.map (·.forms.length)).head?.map fun degree =>
        ({ terms := run.length, degree := degree, bitGroups := 0 } : GateGroup) := by
  induction runs generalizing start with
  | nil => rfl
  | cons run runs ih =>
    have hrun : run ≠ [] := fun h => hruns (h ▸ List.mem_cons_self ..)
    obtain ⟨product, rest, rfl⟩ := List.exists_cons_of_ne_nil hrun
    simp only [halo2Runs, List.map_cons, List.filterMap_cons, List.head?_cons, Option.map_some,
      Halo2GateGroup.toGateGroup]
    rw [ih _ (fun h => hruns (List.mem_cons_of_mem _ h))]
    congr 2
    simp

/-- **`Relation.gateGroups` groups the products as halo2 does**: its groups are halo2's, with
the number of products of a group the length of its range. -/
theorem gateGroups_eq_halo2 (r : Relation) :
    r.gateGroups = r.halo2GateGroups.map Halo2GateGroup.toGateGroup := by
  have hruns := halo2Runs_map 0
    (r.products.toList.splitBy fun a b => a.forms.length == b.forms.length)
    (List.nil_notMem_splitBy _ _)
  have hbits : ((r.bitProducts.toList.map (·.right)).splitBy (· == ·)).length
      = (r.bitProducts.toList.splitBy fun a b => a.right == b.right).length := by
    rw [List.splitBy_map, List.length_map]
  unfold gateGroups halo2GateGroups
  rw [List.splitBy_map, List.filterMap_map, hbits]
  simp only [Function.comp_def, List.length_map]
  rw [← hruns]
  by_cases hzero : (r.bitProducts.toList.splitBy fun a b => a.right == b.right).length = 0
  · simp only [hzero, ite_true, ne_eq, not_true_eq_false, ite_false]
  · simp only [hzero, ite_false, ne_eq, not_false_eq_true, ite_true]
    cases halo2Runs 0 (r.products.toList.splitBy fun a b => a.forms.length == b.forms.length)
      with
    | nil => rfl
    | cons group rest =>
      simp only [List.map_cons, Halo2GateGroup.toGateGroup]
      by_cases hdegree : group.degree = 2 <;> simp [hdegree, Halo2GateGroup.toGateGroup]

end PQZcash.Hinoki.Relation

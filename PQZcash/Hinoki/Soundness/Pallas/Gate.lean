module

public import Mathlib.Data.List.SplitBy
public import PQZcash.Hinoki.Relation.WriteGroups
public import PQZcash.Hinoki.Soundness.Pallas.Equations
public import PQZcash.Hinoki.Soundness.Pallas.Products

@[expose] public section

/-!
# The gate polynomial and the batch of the equations

The gate sumcheck of the masked Pallas reduction is over the products of the relation. Each
gate group has a table for each of its forms, over the rows of a cube, and a point selection has
three. The gate polynomial is the sum over the groups of the products of the multilinear
extensions of a group's tables. This file constructs it, in the tables that the challenges
leave, and proves that its sum over the cube is the part of the batch of the equations that
the products make.

* `tablesSumcheck` is the honest side of a sumcheck of a sum of products of tables, with
  polynomials of degree at most the largest number of tables of a group. It is of a sum
  (`isSum_tablesSumcheck`), and its claim after all the challenges is the sum of the products of
  the tables' batches at the challenges (`claim_tablesSumcheck_all`).
* `gateTables` are the tables of a relation: `groupTable` for the forms of the gate groups, as
  `project` weighs them, and the tables that a parameter gives each point selection.
* `covers_gateGroups` says that the gate groups take the products in order, each group with
  products of its number of forms, and `of_mem_gateGroups` that the group of the bit products
  has two forms and a row for each run.
* `sum_gateTables` is the sum of the gate's tables over the cube: the products with the weights
  of their equations, the bit products' products of bits, and what the selections add.
* `gate_claim_eq_batch` joins it with the constant and the weights of the batch: together they
  are the sum of the equations' values with the equations' weights.

Two things are named. `ProductsHaveForms` says that every product of the relation has a form: a
compiled circuit that is read has it (`productsHaveForms_of_parse` in
`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`). `SelectionTables.Fit` says what the tables
of a point selection are for the selection's equations and for `projectSelection`: the split
lookup's result gives it for its tables (`fit_selectionTables` in `Selections.lean`).
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## The sumcheck of a sum of products of tables -/

/-- A sum of polynomials of degree at most `d` has degree at most `d`. -/
theorem natDegree_listSum_le {d : ℕ} (l : List (Polynomial Fp))
    (h : ∀ p ∈ l, p.natDegree ≤ d) : l.sum.natDegree ≤ d := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h p (List.mem_cons_self ..)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- A product of polynomials of degree at most 1 has degree at most their number. -/
theorem natDegree_listProd_le (l : List (Polynomial Fp)) (h : ∀ p ∈ l, p.natDegree ≤ 1) :
    l.prod.natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons, List.length_cons, Nat.add_comm]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (h p (List.mem_cons_self ..))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- The value of a sum of polynomials is the sum of their values. -/
theorem eval_listSum (l : List (Polynomial Fp)) (x : Fp) :
    l.sum.eval x = (l.map (·.eval x)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.sum_cons, Polynomial.eval_add, ih, List.map_cons, List.sum_cons]

/-- The value at a challenge of the sum of the products of the folded tables of the groups. -/
theorem eval_sum_prod_foldPolynomial (groups : List (List (ℕ → Fp))) (rs : List Fp) (j : ℕ)
    (x : Fp) :
    Polynomial.eval x (groups.map fun group =>
        (group.map fun table => foldPolynomial (tableAt rs table) j).prod).sum
      = (groups.map fun group =>
        (group.map fun table => foldAt x (tableAt rs table) j).prod).sum := by
  rw [eval_listSum, List.map_map]
  congr 1
  refine List.map_congr_left fun group _ => ?_
  rw [Function.comp_apply, Polynomial.eval_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun table _ => ?_
  rw [Function.comp_apply, eval_foldPolynomial]

/-- **The honest side of a sumcheck of a sum of products of tables** of `2 ^ bits` entries: the
tables come in groups, and the sum is over the entries of the sum over the groups of the
products of a group's tables. After the challenges so far, the true claim is that sum for the
tables that the challenges leave, and the honest polynomial folds every table at the next
challenge. A group has at most `d` tables. -/
noncomputable def tablesSumcheck (bits d : ℕ) (groups : List (List (ℕ → Fp)))
    (hd : ∀ group ∈ groups, group.length ≤ d) : Sumcheck Fp d where
  rounds := bits
  claim := fun rs => ∑ j ∈ Finset.range (2 ^ (bits - rs.length)),
    (groups.map fun group => (group.map fun table => tableAt rs table j).prod).sum
  poly := fun rs => ∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
    (groups.map fun group =>
      (group.map fun table => foldPolynomial (tableAt rs table) j).prod).sum
  natDegree_poly := by
    intro rs _
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine natDegree_listSum_le _ fun p hp => ?_
    obtain ⟨group, hgroup, rfl⟩ := List.mem_map.mp hp
    refine (natDegree_listProd_le _ fun q hq => ?_).trans ?_
    · obtain ⟨table, -, rfl⟩ := List.mem_map.mp hq
      exact natDegree_foldPolynomial_le _ _
    · rw [List.length_map]
      exact hd group hgroup
  eval_poly := by
    intro rs x _
    rw [Polynomial.eval_finsetSum, List.length_append, List.length_singleton, Nat.sub_add_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_sum_prod_foldPolynomial]
    simp only [tableAt_append]

/-- The sumcheck of a sum of products of tables is of a sum. -/
theorem isSum_tablesSumcheck (bits d : ℕ) (groups : List (List (ℕ → Fp)))
    (hd : ∀ group ∈ groups, group.length ≤ d) : (tablesSumcheck bits d groups hd).IsSum := by
  intro rs hrs
  have hrs' : rs.length < bits := hrs
  show Polynomial.eval 0 (∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
        (groups.map fun group =>
          (group.map fun table => foldPolynomial (tableAt rs table) j).prod).sum)
      + Polynomial.eval 1 (∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
        (groups.map fun group =>
          (group.map fun table => foldPolynomial (tableAt rs table) j).prod).sum)
    = ∑ j ∈ Finset.range (2 ^ (bits - rs.length)),
      (groups.map fun group => (group.map fun table => tableAt rs table j).prod).sum
  have hpow : 2 ^ (bits - rs.length) = 2 * 2 ^ (bits - rs.length - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, sum_range_two_mul_pairs, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_sum_prod_foldPolynomial, eval_sum_prod_foldPolynomial]
  simp only [foldAt, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]

/-- With no challenge, the true claim is the sum over the entries. -/
theorem claim_tablesSumcheck_nil (bits d : ℕ) (groups : List (List (ℕ → Fp)))
    (hd : ∀ group ∈ groups, group.length ≤ d) :
    (tablesSumcheck bits d groups hd).claim [] = ∑ j ∈ Finset.range (2 ^ bits),
      (groups.map fun group => (group.map fun table => table j).prod).sum := by
  show ∑ j ∈ Finset.range (2 ^ (bits - 0)),
    (groups.map fun group => (group.map fun table => tableAt [] table j).prod).sum = _
  simp only [tableAt_nil, Nat.sub_zero]

/-- With all the challenges, the true claim is the sum over the groups of the products of the
batches of a group's tables at the challenges. -/
theorem claim_tablesSumcheck_all (bits d : ℕ) (groups : List (List (ℕ → Fp)))
    (hd : ∀ group ∈ groups, group.length ≤ d) {point : List Fp} (h : point.length = bits) :
    (tablesSumcheck bits d groups hd).claim point
      = (groups.map fun group => (group.map fun table => tableAt point table 0).prod).sum := by
  show ∑ j ∈ Finset.range (2 ^ (bits - point.length)),
    (groups.map fun group => (group.map fun table => tableAt point table j).prod).sum = _
  rw [h, Nat.sub_self, pow_zero, Finset.sum_range_one]

/-! ## The tables of the gate sumcheck -/

/-- The runs of neighbouring bit products with the same right bit (`chunk_by` in the Rust), as
`project` takes them. -/
def bitRuns (r : Relation) : List (List Relation.BitProduct) :=
  r.bitProducts.toList.splitBy (·.right == ·.right)

/-- **The table of a form of a gate group**, over the rows of the gate's cube. The group's
products are the rows from the first, from the product `first` on. A product's row has the
value of the product's form of this index, and the last form also has the weight of the
product's equation and the product's coefficient. In a group with bit products, the runs of the
bit products are the next rows: the first form is the right bit of the run, and the second is
the sum of its left bits with the weights of their equations. The other rows are zero. -/
def groupTable (r : Relation) (equations : Array Fp) (slots : ℕ → Fp)
    (group : Relation.GateGroup) (first i : ℕ) : ℕ → Fp := fun x =>
  if x < group.terms then
    match r.products[first + x]? with
    | some product =>
      (if i + 1 = group.degree then equations.getD product.equation 0 * product.coefficient
        else 1) * linearValue (product.forms.getD i []) slots
    | none => 0
  else if group.bitGroups ≠ 0 then
    match (bitRuns r)[x - group.terms]? with
    | some run =>
      if i = 0 then
        match run.head? with
        | some head => slots head.right
        | none => 0
      else if i = 1 then
        (run.map fun product => equations.getD product.equation 0 * slots product.left).sum
      else 0
    | none => 0
  else 0

/-- The tables of the forms of a gate group. -/
def groupTables (r : Relation) (equations : Array Fp) (slots : ℕ → Fp)
    (group : Relation.GateGroup) (first : ℕ) : List (ℕ → Fp) :=
  (List.range group.degree).map fun i => groupTable r equations slots group first i

/-- The tables of the forms of the gate groups, each group from the product after those of the
groups before it. -/
def groupTablesFrom (r : Relation) (equations : Array Fp) (slots : ℕ → Fp) :
    ℕ → List Relation.GateGroup → List (List (ℕ → Fp))
  | _, [] => []
  | first, group :: groups =>
    groupTables r equations slots group first
      :: groupTablesFrom r equations slots (first + group.terms) groups

/-- The tables of the three factors of a point selection, over the rows of the gate's cube. -/
structure SelectionTables where
  /-- The factor of the low index bits. -/
  low : ℕ → Fp
  /-- The factor of the middle index bits. -/
  middle : ℕ → Fp
  /-- The factor of the high index bits, with the points of the table. -/
  high : ℕ → Fp

/-- The three tables of a point selection, in the order of its factors. -/
def SelectionTables.toList (tables : SelectionTables) : List (ℕ → Fp) :=
  [tables.low, tables.middle, tables.high]

/-- **The tables of the gate sumcheck**: a group of tables for each gate group, and for each
point selection the three tables that `tables` gives it. The gate polynomial is the sum over
the groups of the products of the multilinear extensions of a group's tables. -/
def gateTables (r : Relation) (equations : Array Fp) (tables : Relation.Selection → SelectionTables)
    (slots : ℕ → Fp) : List (List (ℕ → Fp)) :=
  groupTablesFrom r equations slots 0 r.gateGroups
    ++ r.selections.toList.map fun selection => (tables selection).toList

/-- The value of the row of a run of bit products: the right bit of the run times the sum of
its left bits with the weights of their equations. -/
def runValue (equations : Array Fp) (slots : ℕ → Fp) (run : List Relation.BitProduct) : Fp :=
  (match run.head? with
    | some head => slots head.right
    | none => 0)
    * (run.map fun product => equations.getD product.equation 0 * slots product.left).sum

/-- The sum of the bit products' products of bits, with the weights of their equations. -/
def bitSum (r : Relation) (equations : Array Fp) (slots : ℕ → Fp) : Fp :=
  (r.bitProducts.toList.map fun product =>
    equations.getD product.equation 0 * (slots product.left * slots product.right)).sum

/-! ## The sum of a group over the cube -/

/-- Reading a list by its indices, with any default, gives the list. -/
theorem map_range_getD {α β : Type} (f : α → β) (l : List α) (d : α) :
    ((List.range l.length).map fun i => f (l.getD i d)) = l.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, hi]

/-- The product of the weights of a product's forms: only the last form has one. -/
theorem prod_map_range_last (c : Fp) {d : ℕ} (hd : 1 ≤ d) :
    ((List.range d).map fun i => if i + 1 = d then c else 1).prod = c := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  have hones : ((List.range d).map fun i => if i + 1 = d + 1 then c else 1)
      = (List.range d).map fun _ => (1 : Fp) := by
    refine List.map_congr_left fun i hi => ?_
    have hlt : i < d := List.mem_range.mp hi
    simp only [Nat.add_right_cancel_iff, hlt.ne, ↓reduceIte]
  rw [hones]
  simp

/-- A sum over the indices of a list is the sum over its entries. -/
theorem sum_range_getElem? {α : Type} (g : Option α → Fp) (l : List α) :
    ∑ k ∈ Finset.range l.length, g l[k]? = (l.map fun a => g (some a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

/-- The sum of the values of the `n` entries from the index `first` on, with 0 for an index past the
end, is the sum over that part of the list. -/
theorem sum_range_take_drop {α : Type} (value : α → Fp) (l : List α) (first n : ℕ) :
    ∑ x ∈ Finset.range n, ((l[first + x]?).map value).getD 0
      = (((l.drop first).take n).map value).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.take_add_one, List.map_append, List.sum_append,
      List.getElem?_drop]
    cases l[first + n]? <;> simp

/-- The sum of the sums of lists is the sum over the lists put end to end. -/
theorem sum_map_sum_eq_sum_flatten {α : Type} (value : α → Fp) (lists : List (List α)) :
    (lists.map fun l => (l.map value).sum).sum = (lists.flatten.map value).sum := by
  induction lists with
  | nil => simp
  | cons l lists ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.map_append, List.sum_append]

/-- The entries of a run of neighbours with the same key have the key of the first. -/
theorem key_eq_of_isChain {α : Type} (key : α → ℕ) :
    ∀ (l : List α) (a : α), List.IsChain (fun x y => (key x == key y) = true) (a :: l) →
      ∀ p ∈ a :: l, key p = key a
  | [], a, _, p, hp => by
    rw [List.mem_singleton] at hp
    rw [hp]
  | b :: l, a, h, p, hp => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · rw [key_eq_of_isChain key l b h.2 p hp]
      exact (beq_iff_eq.mp h.1).symm

/-- The value of the row of a run with one right bit is the sum of its products of bits. -/
theorem runValue_eq (equations : Array Fp) (slots : ℕ → Fp) {run : List Relation.BitProduct}
    (hchain : run.IsChain fun x y => (x.right == y.right) = true) :
    runValue equations slots run = (run.map fun product =>
      equations.getD product.equation 0 * (slots product.left * slots product.right)).sum := by
  cases run with
  | nil => simp [runValue]
  | cons head rest =>
    have hright := key_eq_of_isChain (fun p : Relation.BitProduct => p.right) rest head hchain
    simp only [runValue, List.head?_cons]
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun product hproduct => ?_
    rw [hright product hproduct]
    ring

/-- The rows of the runs add up to the bit products' products of bits. -/
theorem sum_runValue (r : Relation) (equations : Array Fp) (slots : ℕ → Fp) :
    ((bitRuns r).map (runValue equations slots)).sum = bitSum r equations slots := by
  have hruns : (bitRuns r).map (runValue equations slots)
      = (bitRuns r).map fun run => (run.map fun product =>
        equations.getD product.equation 0 * (slots product.left * slots product.right)).sum :=
    List.map_congr_left fun run hrun =>
      runValue_eq equations slots (List.isChain_of_mem_splitBy hrun)
  rw [hruns, sum_map_sum_eq_sum_flatten, bitRuns, List.flatten_splitBy, bitSum]

/-- **The sum over the cube of the products of a group's tables** is the sum of the group's
products with the weights of their equations, and with bit products also the sum of their
products of bits. The group has a form, its products are in the relation with that number of
forms, a group with bit products has two forms, and its rows are within the cube. -/
theorem sum_prod_groupTables (r : Relation) (equations : Array Fp) (slots : ℕ → Fp)
    (group : Relation.GateGroup) (first : ℕ) {bits : ℕ} (hdegree : 1 ≤ group.degree)
    (hproducts : ∀ x < group.terms, ∃ product,
      r.products[first + x]? = some product ∧ product.forms.length = group.degree)
    (hbits : group.bitGroups ≠ 0 → group.degree = 2)
    (hrows : group.terms + (if group.bitGroups ≠ 0 then (bitRuns r).length else 0)
      ≤ 2 ^ bits) :
    ∑ x ∈ Finset.range (2 ^ bits),
        ((groupTables r equations slots group first).map fun table => table x).prod
      = ∑ x ∈ Finset.range group.terms, ((r.products[first + x]?).map fun product =>
          equations.getD product.equation 0 * productValue slots product).getD 0
        + (if group.bitGroups ≠ 0 then bitSum r equations slots else 0) := by
  obtain ⟨rest, hrest⟩ : ∃ rest, 2 ^ bits = group.terms + rest :=
    ⟨2 ^ bits - group.terms, by omega⟩
  rw [hrest, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    obtain ⟨product, hproduct, hforms⟩ := hproducts x hx'
    rw [hproduct, Option.map_some, Option.getD_some, groupTables, List.map_map]
    have hentry : ∀ i, groupTable r equations slots group first i x
        = (if i + 1 = group.degree then equations.getD product.equation 0 * product.coefficient
          else 1) * linearValue (product.forms.getD i []) slots := by
      intro i
      simp only [groupTable, hx', ↓reduceIte, hproduct]
    simp only [Function.comp_def, hentry]
    rw [List.prod_map_mul, prod_map_range_last _ hdegree, ← hforms,
      map_range_getD (fun form => linearValue form slots), productValue]
    ring
  · by_cases hbit : group.bitGroups ≠ 0
    · simp only [ne_eq, hbit, not_false_eq_true, ↓reduceIte] at hrows ⊢
      have hd2 := hbits hbit
      have hentry : ∀ k,
          ((groupTables r equations slots group first).map fun table =>
            table (group.terms + k)).prod
            = (((bitRuns r)[k]?).map (runValue equations slots)).getD 0 := by
        intro k
        rw [groupTables, hd2]
        simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.cons_append]
        simp only [groupTable, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, ne_eq, hbit,
          not_false_eq_true, Nat.add_sub_cancel_left]
        cases (bitRuns r)[k]? with
        | none => simp
        | some run => simp [runValue]
      rw [Finset.sum_congr rfl fun k _ => hentry k]
      have hlength : (bitRuns r).length ≤ rest := by omega
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hlength) (fun k _ hk => by
        have hge : (bitRuns r).length ≤ k := by simpa using hk
        rw [List.getElem?_eq_none hge]
        rfl)]
      rw [sum_range_getElem? (fun o => (o.map (runValue equations slots)).getD 0)]
      exact sum_runValue r equations slots
    · have hzero : group.bitGroups = 0 := by
        by_contra h
        exact hbit h
      simp only [ne_eq, hzero, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      obtain ⟨d, hd⟩ : ∃ d, group.degree = d + 1 := ⟨group.degree - 1, by omega⟩
      rw [groupTables, hd, List.range_succ_eq_map, List.map_cons, List.map_cons, List.prod_cons]
      simp [groupTable, hzero]

/-! ## The gate groups of a relation -/

/-- **Every product of the relation has a form.** A compiled circuit that `Relation.parse`
returns has it (`productsHaveForms_of_parse`): the reader refuses a product with fewer than two
forms. In the Rust a product has a left form, a right form and any more (`FactoredProduct` in
`circuit/relation/mod.rs`), so it has two at least, while the list of forms of a product here
can be empty. For a product without a form, `gateRounds` reads a value that `project` gives no
weight, so the reduction would say nothing of it. -/
def ProductsHaveForms (r : Relation) : Prop :=
  ∀ product ∈ r.products.toList, product.forms ≠ []

/-- The groups take the products from `first` on, in order: a group has a form, its products
are in the relation with the group's number of forms, and the groups after it take the products
after its own. -/
def Covers (r : Relation) : ℕ → List Relation.GateGroup → Prop
  | first, [] => r.products.size ≤ first
  | first, group :: groups =>
    1 ≤ group.degree
      ∧ (∀ x < group.terms, ∃ product,
        r.products[first + x]? = some product ∧ product.forms.length = group.degree)
      ∧ Covers r (first + group.terms) groups

/-- The groups of runs of products with the same number of forms take the products in
order. -/
theorem covers_of_runs (r : Relation) (h : ProductsHaveForms r) :
    ∀ (runs : List (List ℕ)) (first : ℕ),
      (∀ run ∈ runs, run.IsChain fun x y => (x == y) = true) →
      (r.products.toList.map (·.forms.length)).drop first = runs.flatten →
      Covers r first (runs.filterMap fun run => run.head?.map fun degree =>
        ({ terms := run.length, degree := degree, bitGroups := 0 } : Relation.GateGroup))
  | [], first, _, hdrop => by
    rw [List.flatten_nil, List.drop_eq_nil_iff, List.length_map, Array.length_toList] at hdrop
    exact hdrop
  | [] :: runs, first, hchain, hdrop => by
    rw [List.filterMap_cons_none (by rfl)]
    exact covers_of_runs r h runs first
      (fun run hrun => hchain run (List.mem_cons_of_mem _ hrun)) (by simpa using hdrop)
  | (d :: rest) :: runs, first, hchain, hdrop => by
    rw [List.filterMap_cons_some (by rfl)]
    have hconst := key_eq_of_isChain (fun x : ℕ => x) rest d (hchain _ (List.mem_cons_self ..))
    have hentry : ∀ x < rest.length + 1, ∃ product,
        r.products[first + x]? = some product ∧ product.forms.length = d := by
      intro x hx
      have hget : ((r.products.toList.map (·.forms.length)).drop first)[x]? = some d := by
        rw [hdrop, List.flatten_cons, List.getElem?_append_left (by simpa using hx),
          List.getElem?_eq_getElem (by simpa using hx)]
        exact congrArg some (hconst _ (List.getElem_mem _))
      rw [List.getElem?_drop, List.getElem?_map, Array.getElem?_toList] at hget
      obtain ⟨product, hproduct, hlength⟩ := Option.map_eq_some_iff.mp hget
      exact ⟨product, hproduct, hlength⟩
    refine ⟨?_, hentry, ?_⟩
    · obtain ⟨product, hproduct, hlength⟩ := hentry 0 (Nat.succ_pos _)
      have hmem : product ∈ r.products.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hproduct)
      have hne := h product hmem
      show 1 ≤ d
      rw [← hlength]
      exact Nat.pos_of_ne_zero fun h0 => hne (List.length_eq_zero_iff.mp h0)
    · refine covers_of_runs r h runs _
        (fun run hrun => hchain run (List.mem_cons_of_mem _ hrun)) ?_
      show List.drop (first + (rest.length + 1)) _ = _
      rw [← List.drop_drop, hdrop, List.flatten_cons]
      exact List.drop_left' rfl

/-- Put the rows of the bit products on a first group of two forms, or on a new one, as
`Relation.gateGroups` does. -/
def withBitGroups (groups : List Relation.GateGroup) (bitGroups : ℕ) :
    List Relation.GateGroup :=
  if bitGroups = 0 then groups
  else
    match groups with
    | first :: rest =>
      if first.degree = 2 then { first with bitGroups := bitGroups } :: rest
      else { terms := 0, degree := 2, bitGroups := bitGroups } :: first :: rest
    | [] => [{ terms := 0, degree := 2, bitGroups := bitGroups }]

/-- The groups of the products alone: the runs of neighbours with the same number of forms. -/
def productGroups (r : Relation) : List Relation.GateGroup :=
  ((r.products.toList.map (·.forms.length)).splitBy (· == ·)).filterMap fun run =>
    run.head?.map fun degree =>
      ({ terms := run.length, degree := degree, bitGroups := 0 } : Relation.GateGroup)

/-- The gate groups of a relation are the groups of its products with the rows of the bit products
put on, as `withBitGroups` puts them. -/
theorem gateGroups_eq (r : Relation) :
    r.gateGroups = withBitGroups (productGroups r)
      ((r.bitProducts.toList.map (·.right)).splitBy (· == ·)).length := rfl

/-- Groups that take the products in order still do with the rows of the bit products put on. -/
theorem covers_withBitGroups (r : Relation) {groups : List Relation.GateGroup} {first : ℕ}
    (h : Covers r first groups) (bitGroups : ℕ) :
    Covers r first (withBitGroups groups bitGroups) := by
  unfold withBitGroups
  split
  · exact h
  · split
    · split
      · exact h
      · exact ⟨by norm_num, fun x hx => absurd hx (Nat.not_lt_zero x), h⟩
    · exact ⟨by norm_num, fun x hx => absurd hx (Nat.not_lt_zero x), h⟩

/-- **The gate groups take the products in order**, when every product has a form. -/
theorem covers_gateGroups (r : Relation) (h : ProductsHaveForms r) :
    Covers r 0 r.gateGroups := by
  rw [gateGroups_eq]
  refine covers_withBitGroups r ?_ _
  exact covers_of_runs r h _ 0 (fun run hrun => List.isChain_of_mem_splitBy hrun)
    (by rw [List.drop_zero, List.flatten_splitBy])

/-- Of groups that had no rows of bit products, a group that has some after `withBitGroups` has two
forms and has all of the rows. -/
theorem of_mem_withBitGroups {groups : List Relation.GateGroup}
    (hzero : ∀ group ∈ groups, group.bitGroups = 0) {bitGroups : ℕ} :
    ∀ group ∈ withBitGroups groups bitGroups, group.bitGroups ≠ 0 →
      group.degree = 2 ∧ group.bitGroups = bitGroups := by
  unfold withBitGroups
  split
  · exact fun group hgroup hne => absurd (hzero group hgroup) hne
  · split
    · rename_i first rest
      split
      · rename_i hdegree
        intro group hgroup hne
        rcases List.mem_cons.mp hgroup with rfl | hmem
        · exact ⟨hdegree, rfl⟩
        · exact absurd (hzero group (List.mem_cons_of_mem _ hmem)) hne
      · intro group hgroup hne
        rcases List.mem_cons.mp hgroup with rfl | hmem
        · exact ⟨rfl, rfl⟩
        · exact absurd (hzero group hmem) hne
    · intro group hgroup hne
      rw [List.mem_singleton] at hgroup
      rw [hgroup]
      exact ⟨rfl, rfl⟩

/-- A value that is counted for each group with rows of bit products is counted once, if it is 0
when there are no such rows: one group gets them. -/
theorem sum_withBitGroups {groups : List Relation.GateGroup}
    (hzero : ∀ group ∈ groups, group.bitGroups = 0) {bitGroups : ℕ} (c : Fp)
    (hc : bitGroups = 0 → c = 0) :
    ((withBitGroups groups bitGroups).map fun group =>
      if group.bitGroups ≠ 0 then c else 0).sum = c := by
  have hrest : ∀ l : List Relation.GateGroup, (∀ group ∈ l, group.bitGroups = 0) →
      (l.map fun group => if group.bitGroups ≠ 0 then c else 0).sum = 0 := by
    intro l hl
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨group, hgroup, rfl⟩ := List.mem_map.mp hx
    simp [hl group hgroup]
  unfold withBitGroups
  split
  · rename_i h0
    rw [hrest _ hzero, hc h0]
  · rename_i hne
    split
    · rename_i first rest
      split
      · rw [List.map_cons, List.sum_cons,
          hrest rest (fun g hg => hzero g (List.mem_cons_of_mem _ hg))]
        simp [hne]
      · rw [List.map_cons, List.sum_cons, hrest _ hzero]
        simp [hne]
    · simp [hne]

/-- The groups of the products alone have no rows of bit products. -/
theorem bitGroups_productGroups (r : Relation) :
    ∀ group ∈ productGroups r, group.bitGroups = 0 := by
  intro group hgroup
  obtain ⟨run, -, hrun⟩ := List.mem_filterMap.mp hgroup
  obtain ⟨degree, -, rfl⟩ := Option.map_eq_some_iff.mp hrun
  rfl

/-- **The gate group of the bit products** has two forms, and a row for each run. -/
theorem of_mem_gateGroups (r : Relation) :
    ∀ group ∈ r.gateGroups, group.bitGroups ≠ 0 →
      group.degree = 2 ∧ group.bitGroups = (bitRuns r).length := by
  intro group hgroup hne
  rw [gateGroups_eq] at hgroup
  obtain ⟨hdegree, hbits⟩ := of_mem_withBitGroups (bitGroups_productGroups r) group hgroup hne
  refine ⟨hdegree, ?_⟩
  rw [hbits, List.splitBy_map, List.length_map]
  rfl

/-- The bit products are on one gate group. -/
theorem sum_bitSum_gateGroups (r : Relation) (equations : Array Fp) (slots : ℕ → Fp) :
    (r.gateGroups.map fun group =>
      if group.bitGroups ≠ 0 then bitSum r equations slots else 0).sum
      = bitSum r equations slots := by
  rw [gateGroups_eq]
  refine sum_withBitGroups (bitGroups_productGroups r) _ fun h0 => ?_
  have hnil : r.bitProducts.toList = [] := by
    have hsplit := List.length_eq_zero_iff.mp h0
    rw [List.splitBy_eq_nil, List.map_eq_nil_iff] at hsplit
    exact hsplit
  rw [bitSum, hnil]
  rfl

/-- An entry of a list is at most the fold of the list by `max`. -/
theorem le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) (a : ℕ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact (le_max_right a x).trans (le_foldl_max l _)
    · exact ih hmem _

/-- The number of forms of a gate group is at most the degree of the gate sumcheck. -/
theorem degree_le_gateDegree (r : Relation) {group : Relation.GateGroup}
    (h : group ∈ r.gateGroups) : group.degree ≤ r.gateDegree := by
  have hle : group.degree ≤ (r.gateGroups.map (·.degree)).foldl max 2 :=
    le_foldl_max_of_mem (List.mem_map.mpr ⟨group, h, rfl⟩) 2
  unfold Relation.gateDegree
  dsimp only
  split
  · exact hle
  · exact hle.trans (le_max_left _ _)

/-- With a point selection, the degree of the gate sumcheck is at least 3. -/
theorem three_le_gateDegree (r : Relation) (h : r.selections.toList ≠ []) :
    3 ≤ r.gateDegree := by
  unfold Relation.gateDegree
  dsimp only
  split
  · rename_i hempty
    exact absurd (by simpa using hempty) h
  · exact le_max_right _ _

/-- The rows of a gate group are within the cube of the gate sumcheck. -/
theorem rows_le_two_pow_gateRounds (r : Relation) {group : Relation.GateGroup}
    (h : group ∈ r.gateGroups) : group.terms + group.bitGroups ≤ 2 ^ r.gateRounds := by
  have hle : group.terms + group.bitGroups
      ≤ (r.gateGroups.map fun g => g.terms + g.bitGroups).foldl max 1 :=
    le_foldl_max_of_mem (List.mem_map.mpr ⟨group, h, rfl⟩ :
      group.terms + group.bitGroups ∈ r.gateGroups.map fun g => g.terms + g.bitGroups) 1
  refine (hle.trans (le_two_pow_arity _)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold Relation.gateRounds
  exact le_max_left _ _

/-- Each group has as many tables as it has forms. -/
theorem map_length_groupTablesFrom (r : Relation) (equations : Array Fp) (slots : ℕ → Fp) :
    ∀ (groups : List Relation.GateGroup) (first : ℕ),
      (groupTablesFrom r equations slots first groups).map List.length
        = groups.map (·.degree)
  | [], _ => rfl
  | group :: groups, first => by
    rw [groupTablesFrom, List.map_cons, List.map_cons,
      map_length_groupTablesFrom r equations slots groups, groupTables, List.length_map,
      List.length_range]

/-- **The groups of the gate's tables have the numbers of factors of the terminal products.** -/
theorem map_length_gateTables (r : Relation) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) :
    (gateTables r equations tables slots).map List.length = r.gateDegrees := by
  rw [gateTables, List.map_append, map_length_groupTablesFrom, List.map_map, Relation.gateDegrees]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun n hn => ?_⟩
  obtain ⟨selection, -, rfl⟩ := List.mem_map.mp hn
  rfl

/-- A group of the gate's tables has at most as many tables as the degree of the gate
sumcheck. -/
theorem length_le_gateDegree (r : Relation) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) :
    ∀ group ∈ gateTables r equations tables slots, group.length ≤ r.gateDegree := by
  intro group hgroup
  have hmem : group.length ∈ r.gateDegrees := by
    rw [← map_length_gateTables r equations tables slots]
    exact List.mem_map.mpr ⟨group, hgroup, rfl⟩
  rw [Relation.gateDegrees, List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · obtain ⟨g, hg, hdegree⟩ := List.mem_map.mp hmem
    rw [← hdegree]
    exact degree_le_gateDegree r hg
  · obtain ⟨hne, h3⟩ := List.mem_replicate.mp hmem
    rw [h3]
    refine three_le_gateDegree r fun hnil => hne ?_
    rw [← Array.length_toList, hnil]
    rfl

/-! ## The gate claim is the batch of the equations' values -/

/-- **What is taken of a point selection**, for the tables of its three factors. The sum over
the cube of the products of the three tables is what the selection adds to the equations, with
the equations' weights. And `projectSelection` adds to the weights of the slots the weights of
the three tables' values at the point: the sum of the slots' values with the weights grows by
the three values, each with the weight of its factor. The split lookup's result gives both for
its tables (`fit_selectionTables`). -/
structure SelectionTables.Fit (tables : SelectionTables) (selection : Relation.Selection)
    (batch : Batch) (bits : ℕ) (slots : ℕ → Fp) : Prop where
  /-- The products of the three tables add up to what the selection adds to the equations. -/
  sum : ∑ x ∈ Finset.range (2 ^ bits), tables.low x * tables.middle x * tables.high x
    = ∑ i ∈ Finset.range batch.equations.size,
      batch.equations.getD i 0 * selectionValue selection slots i
  /-- `projectSelection` adds the weights of the three tables' values at the point. -/
  words : ∀ (point : List Fp) (a b c : Fp) (words : Array Fp), point.length = bits →
    words.size = batch.words.size →
    wordsValue (projectSelection selection point a b c { batch with words := words }).words
        slots
      = wordsValue words slots + a * tableAt point tables.low 0
        + b * tableAt point tables.middle 0 + c * tableAt point tables.high 0

/-- A sum over a range of sums over a list is the sum over the list of the sums over the range. -/
theorem sum_range_sum_map {α : Type} (n : ℕ) (l : List α) (f : ℕ → α → Fp) :
    ∑ x ∈ Finset.range n, (l.map (f x)).sum
      = (l.map fun a => ∑ x ∈ Finset.range n, f x a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The sum over the cube of the products of the tables of the gate groups, from a group
on. -/
theorem sum_groupTablesFrom (r : Relation) (equations : Array Fp) (slots : ℕ → Fp) {bits : ℕ} :
    ∀ (groups : List Relation.GateGroup) (first : ℕ), Covers r first groups →
      (∀ group ∈ groups, (group.bitGroups ≠ 0 → group.degree = 2)
        ∧ group.terms + (if group.bitGroups ≠ 0 then (bitRuns r).length else 0) ≤ 2 ^ bits) →
      ∑ x ∈ Finset.range (2 ^ bits),
          ((groupTablesFrom r equations slots first groups).map fun group =>
            (group.map fun table => table x).prod).sum
        = ((r.products.toList.drop first).map fun product =>
            equations.getD product.equation 0 * productValue slots product).sum
          + (groups.map fun group =>
            if group.bitGroups ≠ 0 then bitSum r equations slots else 0).sum
  | [], first, hcover, _ => by
    have hdrop : r.products.toList.drop first = [] := by
      rw [List.drop_eq_nil_iff, Array.length_toList]
      exact hcover
    simp [groupTablesFrom, hdrop]
  | group :: groups, first, hcover, hgroups => by
    obtain ⟨hdegree, hproducts, hrest⟩ := hcover
    obtain ⟨hbits, hrows⟩ := hgroups group (List.mem_cons_self ..)
    have ih := sum_groupTablesFrom r equations slots groups (first + group.terms) hrest
      (fun g hg => hgroups g (List.mem_cons_of_mem _ hg))
    have hsplit : r.products.toList.drop first
        = (r.products.toList.drop first).take group.terms
          ++ r.products.toList.drop (first + group.terms) := by
      rw [← List.drop_drop, List.take_append_drop]
    simp only [groupTablesFrom, List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib,
      sum_prod_groupTables r equations slots group first hdegree hproducts hbits hrows, ih]
    conv_rhs => rw [hsplit]
    rw [List.map_append, List.sum_append, ← sum_range_take_drop]
    simp only [Array.getElem?_toList]
    ring

/-- **The sum of the gate's tables over the cube**: the products with the weights of their
equations, the bit products' products of bits with theirs, and what the point selections add to
the equations with the equations' weights. -/
theorem sum_gateTables (r : Relation) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp)
    (hforms : ProductsHaveForms r)
    (hfit : ∀ selection ∈ r.selections.toList,
      ∑ x ∈ Finset.range (2 ^ r.gateRounds),
          (tables selection).low x * (tables selection).middle x * (tables selection).high x
        = ∑ i ∈ Finset.range equations.size,
          equations.getD i 0 * selectionValue selection slots i) :
    ∑ x ∈ Finset.range (2 ^ r.gateRounds),
        ((gateTables r equations tables slots).map fun group =>
          (group.map fun table => table x).prod).sum
      = (r.products.toList.map fun product =>
          equations.getD product.equation 0 * productValue slots product).sum
        + bitSum r equations slots
        + ∑ i ∈ Finset.range equations.size, equations.getD i 0
          * (r.selections.toList.map fun selection => selectionValue selection slots i).sum := by
  have hgroups := sum_groupTablesFrom r equations slots (bits := r.gateRounds) r.gateGroups 0
    (covers_gateGroups r hforms) (fun group hgroup => by
      refine ⟨fun hne => (of_mem_gateGroups r group hgroup hne).1, ?_⟩
      by_cases hne : group.bitGroups ≠ 0
      · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        rw [← (of_mem_gateGroups r group hgroup hne).2]
        exact rows_le_two_pow_gateRounds r hgroup
      · have hzero : group.bitGroups = 0 := by
          by_contra h
          exact hne h
        simp only [ne_eq, hzero, not_true_eq_false, ↓reduceIte, add_zero]
        have := rows_le_two_pow_gateRounds r hgroup
        omega)
  rw [List.drop_zero, sum_bitSum_gateGroups] at hgroups
  simp only [gateTables, List.map_append, List.sum_append, Finset.sum_add_distrib]
  rw [hgroups]
  congr 1
  have hsel : ∀ x, ((r.selections.toList.map fun selection => (tables selection).toList).map
        fun group => (group.map fun table => table x).prod).sum
      = (r.selections.toList.map fun selection =>
        (tables selection).low x * (tables selection).middle x * (tables selection).high x).sum
      := by
    intro x
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun selection _ => ?_
    simp only [Function.comp_apply, SelectionTables.toList, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  simp only [hsel]
  rw [sum_range_sum_map]
  have hselections : (r.selections.toList.map fun selection =>
        ∑ x ∈ Finset.range (2 ^ r.gateRounds),
          (tables selection).low x * (tables selection).middle x * (tables selection).high x)
      = r.selections.toList.map fun selection =>
        ∑ i ∈ Finset.range equations.size,
          equations.getD i 0 * selectionValue selection slots i :=
    List.map_congr_left fun selection hselection => hfit selection hselection
  rw [hselections, ← sum_range_sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.sum_map_mul_left]

/-- A weighted sum of differences is the difference of the weighted sums. -/
theorem sum_map_mul_sub {α : Type} (w a b : α → Fp) (l : List α) :
    (l.map fun x => w x * (a x - b x)).sum
      = (l.map fun x => w x * a x).sum - (l.map fun x => w x * b x).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **The gate claim is the batch of the equations' values.** For slots' values that are zero
past the relation's slots: the constant of the batch of the equations, plus the sum of the
slots' values with its weights, plus the sum of the gate's tables over the cube, is the sum of
the equations' values with the equations' weights. Every product has a form, and the tables of
the point selections are as `SelectionTables.Fit` says. -/
theorem gate_claim_eq_batch (r : Relation) (publicInputs : List (List PallasBaseField))
    (t : Transcript) (tables : Relation.Selection → SelectionTables) {slots : ℕ → Fp}
    (hslots : ∀ i, r.slots.size ≤ i → slots i = 0) (hforms : ProductsHaveForms r)
    (hfit : ∀ selection ∈ r.selections.toList, (tables selection).Fit selection
      ((r.batch publicInputs t).runTables O).1 r.gateRounds slots) :
    ((r.batch publicInputs t).runTables O).1.constant
        + wordsValue ((r.batch publicInputs t).runTables O).1.words slots
        + (tablesSumcheck r.gateRounds r.gateDegree
            (gateTables r ((r.batch publicInputs t).runTables O).1.equations tables slots)
            (length_le_gateDegree r _ tables slots)).claim []
      = ∑ i ∈ Finset.range (2 ^ arity r.equations.size),
        ((r.batch publicInputs t).runTables O).1.equations.getD i 0
          * equationValue r publicInputs slots i := by
  obtain ⟨point, hlength, hequations, -⟩ := equations_of_batch (O := O) r publicInputs t
  have hsize : ((r.batch publicInputs t).runTables O).1.equations.size
      = 2 ^ arity r.equations.size := by
    rw [hequations, size_eqTable, hlength]
  obtain ⟨-, hbatch⟩ := constant_add_wordsValue_of_batch (O := O) r publicInputs t hslots
  rw [hbatch, claim_tablesSumcheck_nil, sum_gateTables r _ tables slots hforms
    (fun selection hselection => (hfit selection hselection).sum)]
  generalize ((r.batch publicInputs t).runTables O).1.equations = equations at hsize ⊢
  rw [← hsize]
  conv_rhs =>
    simp only [equationValue, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_getD_mul_filter, sum_getD_mul_filter, sum_getD_mul_filter, sum_map_mul_sub,
    ← sum_zip_equations r equations _ (by rw [hsize]; exact le_two_pow_arity _), bitSum]
  ring

end PQZcash.Hinoki.Pallas

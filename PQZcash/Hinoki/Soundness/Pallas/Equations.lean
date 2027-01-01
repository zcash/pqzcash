module

public import PQZcash.Hinoki.Soundness.Lookup.Projection
public import PQZcash.Hinoki.Soundness.Pallas.Batch

@[expose] public section

/-!
# What the relation says of the slots

The masked Pallas reduction is for one statement: the equations of the relation hold of the
values of the slots and the public inputs. This file says what that means, and what the batch
of the equations is for the slots.

* `EquationsHold` is the statement: the value of every equation is zero (`equationValue`). It
  follows the check of a witness that the Rust has, `failing` in the tests of
  `circuit/relation/mod.rs`: an equation's constant and linear form, less its public cells,
  plus its products, its bit products less their output slots, and what the point selections
  add to it.
* `selectionValue` is the one place that says what a point selection adds to an equation. It is
  the reading of the split lookup, `Lookup.added`: each query adds what it selects of the first
  coordinate of its point to its own equation, and of the second to the next one.
* `wordsValue` is the sum of the slots' values with the weights of a batch, and
  `wordsValue_foldl_modify` is what a loop of changes of the weights does to it.
* `constant_add_wordsValue_of_batch` is what `Relation.batch` computes: its constant plus the
  sum of the slots' values with its weights, as sums over the equations, the bit products and
  the public cells.

The values of the slots are any function that is zero past the relation's slots. It was not
compared with the Rust how the bytes of a key become the `Relation` here, nor what a slot's
value is for the bits of the committed message.
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## What the relation says of the slots -/

/-- The value of a linear form at the slots' values (`linear_value`). -/
def linearValue (terms : List Relation.Term) (slots : ℕ → Fp) : Fp :=
  (terms.map fun term => term.coefficient * slots term.slot).sum

/-- The value of a product at the slots' values: its coefficient times the values of its
forms. -/
def productValue (slots : ℕ → Fp) (product : Relation.Product) : Fp :=
  product.coefficient * (product.forms.map (linearValue · slots)).prod

/-- **What a point selection adds to an equation**: the reading of the split lookup,
`Lookup.added`. Each query adds what it selects of the first coordinate of its point to its own
equation, and of the second to the next one. It is the sum that `SplitSelection::evaluate` in
`circuit/relation/split_lookup.rs` computes, written with the indicators of the three groups of
index bits. This is the one place that says what a selection means. -/
def selectionValue (selection : Relation.Selection) (slots : ℕ → Fp) (equation : ℕ) : Fp :=
  Lookup.added selection slots equation

/-- **The value of an equation of the relation** at the slots' values and the public inputs
(`failing` in the tests of `circuit/relation/mod.rs`, the check of a witness that the Rust
has): the constant and the linear form, less the public cells that the equation reads, plus
the products, the bit products less their output slots, and what the point selections add. -/
def equationValue (r : Relation) (publicInputs : List (List Fp)) (slots : ℕ → Fp) (i : ℕ) :
    Fp :=
  ((r.equations[i]?).map fun equation =>
      equation.constant + linearValue equation.linear slots).getD 0
    - ((r.publicCells.toList.filter (·.equation = i)).map fun cell =>
        r.publicCell publicInputs cell.cell).sum
    + ((r.products.toList.filter (·.equation = i)).map (productValue slots)).sum
    + ((r.bitProducts.toList.filter (·.equation = i)).map fun product =>
        slots product.left * slots product.right - slots product.output).sum
    + (r.selections.toList.map fun selection => selectionValue selection slots i).sum

/-- **The equations of the relation hold of the slots' values and the public inputs**: the value
of every equation is zero. This is what the verifier is for. It follows `failing` in the tests of
`circuit/relation/mod.rs`, which is the Rust's own check that values satisfy a relation. For the
point selections it has the reading of the split lookup (`Lookup.added`). That reading is the
sum of `SplitSelection::evaluate` in `split_lookup.rs` with the high group of index bits
written with its indicators, where the Rust has the monomial coefficients of the points: the
two forms agree (`Lookup.getD_evaluate`). It was not compared with the Rust how the key's bytes
become the `Relation` here, nor what a slot's value is for the committed bits. -/
def EquationsHold (r : Relation) (publicInputs : List (List Fp)) (slots : ℕ → Fp) : Prop :=
  ∀ i < r.equations.size, equationValue r publicInputs slots i = 0

/-! ## The weights of the slots -/

/-- **A change of one weight changes the sum by the slot's value**, for values that are zero
past the weights. -/
theorem wordsValue_modify (words : Array Fp) (slot : ℕ) (f : Fp → Fp) {slots : ℕ → Fp}
    (hslots : ∀ i, words.size ≤ i → slots i = 0) :
    wordsValue (words.modify slot f) slots
      = wordsValue words slots + (f (words.getD slot 0) - words.getD slot 0) * slots slot := by
  unfold wordsValue
  rw [Array.size_modify]
  have hterm : ∀ i ∈ Finset.range words.size, (words.modify slot f).getD i 0 * slots i
      = words.getD i 0 * slots i
        + (if i = slot then (f (words.getD slot 0) - words.getD slot 0) * slots slot else 0) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : i = slot
    · subst h
      simp only [Array.getD_eq_getD_getElem?, Array.size_modify, hi', getElem?_pos,
        Option.getD_some, Array.getElem_modify, ↓reduceIte]
      ring
    · simp only [Array.getD_eq_getD_getElem?, Array.size_modify, hi', getElem?_pos,
        Option.getD_some, Array.getElem_modify, Ne.symm h, h, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hslot : slot < words.size
  · simp only [Finset.mem_range, hslot, ↓reduceIte]
  · simp only [Finset.mem_range, hslot, ↓reduceIte, add_zero, hslots slot (by omega), mul_zero]

/-- **Changes of weights in a loop change the sum by the slots' values.** Each turn adds
`delta a` to the weight of the slot `slot a`. -/
theorem wordsValue_foldl_modify {α : Type} (slot : α → ℕ) (f : α → Fp → Fp) (delta : α → Fp)
    (hf : ∀ a x, f a x = x + delta a) (l : List α) (words : Array Fp) {slots : ℕ → Fp}
    (hslots : ∀ i, words.size ≤ i → slots i = 0) :
    (l.foldl (fun words a => words.modify (slot a) (f a)) words).size = words.size
      ∧ wordsValue (l.foldl (fun words a => words.modify (slot a) (f a)) words) slots
        = wordsValue words slots + (l.map fun a => delta a * slots (slot a)).sum := by
  induction l generalizing words with
  | nil => simp
  | cons a l ih =>
    have hsize : (words.modify (slot a) (f a)).size = words.size := Array.size_modify
    obtain ⟨hsize', hvalue⟩ := ih (words.modify (slot a) (f a)) (by rwa [hsize])
    refine ⟨by rw [List.foldl_cons, hsize', hsize], ?_⟩
    rw [List.foldl_cons, hvalue, wordsValue_modify _ _ _ hslots, hf, List.map_cons,
      List.sum_cons]
    ring


/-! ## The constant and the weights of the batch of the equations -/

/-- A loop of computations with the oracles whose turns only change the state is a fold. -/
theorem runTables_forIn_yield {α β : Type} (g : α → β → β) (l : List α) (init : β) :
    (forIn l init fun a b =>
        (Pure.pure (ForInStep.yield (g a b)) : Blake3Comp (ForInStep β))).runTables O
      = l.foldl (fun b a => g a b) init := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil, runTables_pure, List.foldl_nil]
  | cons a l ih =>
    rw [List.forIn_cons, runTables_bind, runTables_pure, List.foldl_cons]
    exact ih _

/-- Taking the terms of a list away one by one takes their sum away. -/
theorem foldl_sub_eq {α : Type} (c : α → Fp) (l : List α) (init : Fp) :
    l.foldl (fun b a => b - c a) init = init - (l.map c).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    ring

/-- The sum of the products with the first factors negated is the negated sum of the products. -/
theorem sum_map_neg_mul {α : Type} (c d : α → Fp) (l : List α) :
    (l.map fun a => -c a * d a).sum = -(l.map fun a => c a * d a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    ring

/-- **The constant and the weights of the batch of the equations.** For slots' values that are
zero past the relation's slots, the constant plus the sum of the slots' values with the weights
is the sum of the constants and the linear forms of the equations with their weights, less the
output slots of the bit products and the public cells with the weights of their equations. -/
theorem constant_add_wordsValue_of_batch (r : Relation)
    (publicInputs : List (List PallasBaseField)) (t : Transcript) {slots : ℕ → Fp}
    (hslots : ∀ i, r.slots.size ≤ i → slots i = 0) :
    ((r.batch publicInputs t).runTables O).1.words.size = r.slots.size
      ∧ ((r.batch publicInputs t).runTables O).1.constant
          + wordsValue ((r.batch publicInputs t).runTables O).1.words slots
        = ((r.equations.toList.zip
              ((r.batch publicInputs t).runTables O).1.equations.toList).map fun x =>
            x.2 * (x.1.constant + linearValue x.1.linear slots)).sum
          - (r.bitProducts.toList.map fun product =>
              ((r.batch publicInputs t).runTables O).1.equations.getD product.equation 0
                * slots product.output).sum
          - (r.publicCells.toList.map fun cell =>
              ((r.batch publicInputs t).runTables O).1.equations.getD cell.equation 0
                * r.publicCell publicInputs cell.cell).sum := by
  unfold Relation.batch
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, runTables_bind, runTables_pure, ← Array.forIn_toList,
    runTables_forIn_yield, Array.toList_zip]
  generalize eqTable _ = eq
  generalize hloop : runTables (forIn (r.equations.toList.zip eq.toList) _ _) O = state
  have hstate : state.1.size = r.slots.size ∧ state.2 + wordsValue state.1 slots
      = ((r.equations.toList.zip eq.toList).map fun x =>
          x.2 * (x.1.constant + linearValue x.1.linear slots)).sum := by
    rw [← hloop]
    refine runTables_forIn (O := O)
      (P := fun (passed : List (Relation.Equation × Fp)) (b : Array Fp × Fp) =>
        b.1.size = r.slots.size ∧ b.2 + wordsValue b.1 slots
          = (passed.map fun x => x.2 * (x.1.constant + linearValue x.1.linear slots)).sum)
      _ _ ?_ ?_
    · intro passed a b ⟨hsize, hvalue⟩
      obtain ⟨hsize', hvalue'⟩ := wordsValue_foldl_modify (fun term : Relation.Term => term.slot)
        (fun term x => x + a.2 * term.coefficient) (fun term => a.2 * term.coefficient)
        (fun _ _ => rfl) a.1.linear b.1 (slots := slots) (by rwa [hsize])
      refine ⟨_, by rw [runTables_bind, runTables_forIn_yield, runTables_pure],
        by rw [hsize', hsize], ?_⟩
      rw [hvalue', List.map_append, List.sum_append, ← hvalue, List.map_singleton,
        List.sum_singleton, linearValue]
      have hterms : (a.1.linear.map fun term => a.2 * term.coefficient * slots term.slot).sum
          = a.2 * (a.1.linear.map fun term => term.coefficient * slots term.slot).sum := by
        rw [← List.sum_map_mul_left]
        simp only [mul_assoc]
      rw [hterms]
      ring
    · refine ⟨Array.size_replicate, ?_⟩
      rw [zero_add, wordsValue]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Array.size_replicate] at hi
      simp [Array.getD_eq_getD_getElem?, Finset.mem_range.mp hi]
  obtain ⟨hsize, hvalue⟩ := hstate
  obtain ⟨hsize', hvalue'⟩ := wordsValue_foldl_modify
    (fun product : Relation.BitProduct => product.output)
    (fun product x => x - eq.getD product.equation 0) (fun product => -eq.getD product.equation 0)
    (fun _ _ => sub_eq_add_neg _ _) r.bitProducts.toList state.1 (slots := slots)
    (by rwa [hsize])
  refine ⟨by rw [hsize', hsize], ?_⟩
  rw [foldl_sub_eq, hvalue', sum_map_neg_mul, ← hvalue]
  ring


/-! ## Sums with the weights of the equations -/

/-- A sum over the equations of the entries of a list that go to each, with the equations'
weights, is the sum of the entries with the weights of their equations. -/
theorem sum_getD_mul_filter {α : Type} (weights : Array Fp) (l : List α) (key : α → ℕ)
    (value : α → Fp) :
    ∑ i ∈ Finset.range weights.size,
        weights.getD i 0 * ((l.filter (key · = i)).map value).sum
      = (l.map fun a => weights.getD (key a) 0 * value a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hterm : ∀ i ∈ Finset.range weights.size,
        weights.getD i 0 * (((a :: l).filter (key · = i)).map value).sum
          = (if key a = i then weights.getD i 0 * value a else 0)
            + weights.getD i 0 * ((l.filter (key · = i)).map value).sum := by
      intro i _
      by_cases h : key a = i
      · simp [h, mul_add]
      · simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, List.map_cons,
      List.sum_cons]
    congr 1
    by_cases hkey : key a < weights.size
    · simp only [Finset.mem_range, hkey, ↓reduceIte]
    · simp [Finset.mem_range, hkey, Array.getD_eq_getD_getElem?]

/-- A sum over a list with the weights at the entries' places is a sum over the weights. -/
theorem sum_zip_eq_sum_getD {α : Type} (value : α → Fp) (l : List α) (weights : List Fp)
    (h : l.length ≤ weights.length) :
    ((l.zip weights).map fun x => x.2 * value x.1).sum
      = ∑ i ∈ Finset.range weights.length, weights.getD i 0 * ((l[i]?).map value).getD 0 := by
  induction l generalizing weights with
  | nil => simp
  | cons a l ih =>
    cases weights with
    | nil => simp at h
    | cons w weights =>
      rw [List.length_cons, Finset.sum_range_succ', List.zip_cons_cons, List.map_cons,
        List.sum_cons, ih weights (by simpa using h)]
      simp [add_comm]

/-- The constants and the linear forms of the equations with the weights, as a sum over the
weights. -/
theorem sum_zip_equations (r : Relation) (weights : Array Fp) (value : Relation.Equation → Fp)
    (h : r.equations.size ≤ weights.size) :
    ((r.equations.toList.zip weights.toList).map fun x => x.2 * value x.1).sum
      = ∑ i ∈ Finset.range weights.size,
        weights.getD i 0 * ((r.equations[i]?).map value).getD 0 := by
  rw [sum_zip_eq_sum_getD value _ _ (by simpa using h), Array.length_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end PQZcash.Hinoki.Pallas

module

public import PQZcash.Hinoki.Loops
public import PQZcash.Hinoki.Soundness.Lookup
public import PQZcash.Hinoki.Soundness.Pallas.Batch

@[expose] public section

/-!
# The split lookup: what the stage's projection computes

The gate sumcheck of the masked Pallas reduction ends with three values for each point selection,
and `Pallas.projectSelection` adds to the batch's weights of the slots what makes the three values
claims about the slots (`project` in
`halo2_proofs/src/plonk/hinoki/proof/reductions/pallas_gate_sumcheck/lookup_selection.rs`). This
file proves what it adds. For any values `v` of the slots, the weighted sum of the slots grows by
the stage's three weights times the values, at the point of the gate sumcheck, of three tables of
the selection (`wordsValue_projectSelection`). The sum over the cube of the product of the three
tables is what the selection adds to the batched equations (`sum_tables_eq_sum_added`).

## The three tables

A selection has, on the cube of the gate sumcheck, an index `k` for each pair of a low and a
middle mask and each query: the pair is `k % 64` and the query is `k / 64`. For the values `v` of
the slots, with `group` and `indicators` of `Hinoki/Soundness/Lookup.lean`:

* `lowTable selection v k` is the low group's indicator at the pair's low mask;
* `middleTable selection v k` is the middle group's indicator at the pair's middle mask;
* `highTable selection batch v k` is the sum of the batch's weights of the query's two
  equations, times the sum over the high masks of the high group's indicator and the pair's
  coefficient. The coefficient is `x + mix * (y - x)`, for the coefficients `x` and `y` of the two
  coordinates and the batch's `coordinateMix`.

Each is zero at an index past the last query, and each is linear in `v`. The Lean verifier has no
table of a selection, and they are defined here. halo2's prover holds the tables of an honest
witness in a shorter form (`Prover`), and a test of halo2 compares that form with the tables
written out (`dense` in `shared_rounds_and_projection_match_dense_padded_tables`).

| Here | The Rust |
| --- | --- |
| `mixed` | `mix_coordinates` |
| `lowWeights`, `middleWeights` | `low` and `middle` in `project` |
| `contracted`, `highWeights` | `contracted` in `project`, before and after its last step |
| `bump`, `addGroup`, `addRow` | `update` and the loop over the queries in `project` |
| `lowTable`, `middleTable`, `highTable` | `dense` in the test of `lookup_selection.rs` |
| `added` | the two equations of a query in `split_lookup` |

## What `projectSelection` computes

`wordsValue words v` is the sum, over the slots, of the weight times the value: the sum that
`Output.Holds` has for the stage's output. The value of a table at a point is the sum, over the
cube, of the table's entry times the entry of the point's table (`eqTable`), as in
`Hinoki/Soundness/Pallas/Batch.lean`.

`wordsValue_projectSelection`. Let the slots of the selection's queries be weights of the batch
(`SlotsBelow`), and let the point have at least six coordinates. Then, for every `v`,

```
wordsValue (projectSelection selection point a b c batch).words v
  = wordsValue batch.words v
    + a * ∑ k < 2 ^ point.length, (eqTable point)[k] * lowTable selection v k
    + b * ∑ k < 2 ^ point.length, (eqTable point)[k] * middleTable selection v k
    + c * ∑ k < 2 ^ point.length, (eqTable point)[k] * highTable selection batch v k
```

and `projectSelection` changes nothing else of the batch (`projectSelection_same`). The stage
calls it with the point of the gate sumcheck, and with three powers of its challenge `eta` for
`a`, `b` and `c` (`Pallas.project`). The statement is an identity, and the step samples no
challenge, so no set of challenges is excepted.

## The sum of the product

`sum_tables`. On a cube of `2 ^ n` indices, with `6 ≤ n` and at most `2 ^ (n - 6)` queries, the
sum of the product of the three tables is the sum over the queries of

```
(w e + w (e + 1)) * ((1 - mix) * selected selection v row 0 + mix * selected selection v row 1)
```

where `e` is the query's first equation, `w` the batch's weights of the equations and `mix` its
`coordinateMix`. `selected` is what the query adds to the equation of a coordinate
(`Hinoki/Soundness/Lookup.lean`).

`sum_tables_of_batch`. The batch's weights are the table of a sampled point, and the mix is that
point's first coordinate (`equations_of_batch`). If the first equation of each query is even
(`EvenEquations`), the two weights of a query differ in the first coordinate alone
(`equations_pair`). The sum is then, over the queries, the weight of each of the query's two
equations times what the query adds to that equation. That is the sum, over the equations, of the
weight times what the selection adds to the equation (`added`, `sum_added`,
`sum_tables_eq_sum_added`). So the mix needs no set of challenges of its own: it is the first
coordinate of the batching point, which the lemma of the batch counts.

## What the lemmas need, and what gives it

* `SlotsBelow` and `EquationsBelow`: the slots and the two equations of each query are in range.
  `Relation.parse` checks both (`inRange_of_parse`, `of_inRange`).
* Six coordinates and room for the queries: the gate sumcheck has `r.gateRounds` rounds, which are
  enough for each selection of the relation (`rounds_of_mem`).
* `EvenEquations`: the first equation of each query is even. halo2's compiler makes it so, and
  halo2's verifier does not check it. It stays a hypothesis here. `Relation.parse` refuses a
  query on an odd equation, so a compiled circuit that it returns has it
  (`evenEquations_of_parse` in `PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`).

## What is proved

* `projectSelection_eq`: the stage's loops are folds over the queries and their groups.
* `sum_monomialCoefficients`: monomial coefficients against the values of the subsets are values
  against the indicators of the subsets, which is why the stage's weights of the subsets give the
  tables of the indicators.
* `getD_eqTable_append_append`, `sum_eqTable`, `equations_pair`: the table of a point is a
  product, its entries sum to one, and a pair of neighbouring weights mixes two values.
* `wordsValue_projectSelection`, `projectSelection_same`: what `projectSelection` computes.
* `sum_tables`, `sum_tables_of_batch`, `sum_added`, `sum_tables_eq_sum_added`: the sum of the
  product of the tables is the selection's share of the batched equations.
* `rounds_of_mem`, `inRange_of_parse`, `of_inRange`: what the relation gives of the hypotheses.

Not proved in this file: the lemma of the stage (`Composition.equationsHold_or_pallasWrong`, in
`PQZcash/Hinoki/Soundness/Composition/Verifier/Steps.lean`), which needs these identities for each
selection in the loop of `Pallas.project`, the lemma of the gate sumcheck for the product of the
three tables, and the equations of the relation at the slots, with `added` for the share of a
selection, which are in `PQZcash/Hinoki/Soundness/Pallas/Equations.lean` and `Gate.lean`
(`Pallas.gate_claim_eq_batch`). Nor that the first equation of a query is even, which is about
halo2's compiler.
-/

namespace PQZcash.Hinoki.Pallas

open CompElliptic.Fields.Pasta in
/-- The sum of the slots' values with the weights of a batch: the sum, over the slots, of the
batch's weight of the slot times the slot's value. `Output.Holds` has this sum for the stage's
output. -/
def wordsValue (words : Array Fp) (slots : ℕ → Fp) : Fp :=
  ∑ i ∈ Finset.range words.size, words.getD i 0 * slots i

end PQZcash.Hinoki.Pallas

namespace PQZcash.Hinoki.Pallas.Lookup

open CompElliptic.Fields.Pasta Finset

/-- The Pallas base field, which the slots' values are in. -/
local notation "Fp" => PallasBaseField

/-! ## The weighted sum of the slots -/

/-- A sum over `n * m` indices, block by block: the index `i + n * j` is entry `i` of block `j`. -/
theorem sum_range_mul (f : ℕ → Fp) (n m : ℕ) :
    ∑ k ∈ range (n * m), f k = ∑ j ∈ range m, ∑ i ∈ range n, f (i + n * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [Nat.add_comm])

/-- Add to the weight of a slot of a query, where the query has one (`update` in `project`). -/
def bump (words : Array Fp) (slot : Option ℕ) (weight : Fp) : Array Fp :=
  match slot with
  | some slot => words.modify slot (· + weight)
  | none => words

/-- Adding to a weight keeps the number of weights. -/
theorem size_bump (words : Array Fp) (slot : Option ℕ) (weight : Fp) :
    (bump words slot weight).size = words.size := by
  cases slot <;> simp [bump]

/-- Adding to the weight of a slot adds that much of the slot's value to the sum. -/
theorem wordsValue_modify_add (words : Array Fp) {slot : ℕ} (hslot : slot < words.size)
    (weight : Fp) (v : ℕ → Fp) :
    wordsValue (words.modify slot (· + weight)) v = wordsValue words v + weight * v slot := by
  unfold wordsValue
  have hmem : slot ∈ range words.size := mem_range.mpr hslot
  rw [Array.size_modify, ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
  have hrest : ∀ i ∈ (range words.size).erase slot,
      (words.modify slot (· + weight)).getD i 0 * v i = words.getD i 0 * v i := by
    intro i hi
    have hne : slot ≠ i := fun h => ne_of_mem_erase hi h.symm
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, hne]
  have hat : (words.modify slot (· + weight)).getD slot 0 = words.getD slot 0 + weight := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem_modify, hslot]
  rw [sum_congr rfl hrest, hat]
  ring

/-- The same for a slot of a query, whose value is zero where there is none. -/
theorem wordsValue_bump (words : Array Fp) (slot : Option ℕ) (weight : Fp) (v : ℕ → Fp)
    (h : ∀ s, slot = some s → s < words.size) :
    wordsValue (bump words slot weight) v = wordsValue words v + weight * value v slot := by
  cases slot with
  | none => simp [bump, value]
  | some s => exact wordsValue_modify_add words (h s rfl) weight v

/-- A run of additions keeps the number of weights. -/
theorem size_foldl_bump {α : Type} (l : List α) (slot : α → Option ℕ) (weight : α → Fp)
    (words : Array Fp) :
    (l.foldl (fun words x => bump words (slot x) (weight x)) words).size = words.size := by
  induction l generalizing words with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons, ih, size_bump]

/-- A run of additions adds the sum of what each adds. -/
theorem wordsValue_foldl_bump {α : Type} (l : List α) (slot : α → Option ℕ) (weight : α → Fp)
    (words : Array Fp) (v : ℕ → Fp) (h : ∀ x ∈ l, ∀ s, slot x = some s → s < words.size) :
    wordsValue (l.foldl (fun words x => bump words (slot x) (weight x)) words) v
      = wordsValue words v + (l.map fun x => weight x * value v (slot x)).sum := by
  induction l generalizing words with
  | nil => simp
  | cons head tail ih =>
    have htail : ∀ x ∈ tail, ∀ s, slot x = some s →
        s < (bump words (slot head) (weight head)).size := by
      intro x hx s hs
      rw [size_bump]
      exact h x (List.mem_cons_of_mem _ hx) s hs
    rw [List.foldl_cons, ih _ htail, wordsValue_bump _ _ _ _ (h head (List.mem_cons_self ..)),
      List.map_cons, List.sum_cons]
    ring

/-! ## The stage's loops as folds -/

/-- What the stage does for one group of a query: each subset's slot gets `scale` times the
subset's weight. -/
def addGroup (words : Array Fp) (scale : Fp) (slots : List (Option ℕ)) (weights : List Fp) :
    Array Fp :=
  (slots.zip weights).foldl (fun words x => bump words x.1 (scale * x.2)) words

/-- The coefficient that the stage uses for a pair of masks and a high mask: the two coordinates'
coefficients, mixed by `mix` (`mix_coordinates`). -/
def mixed (selection : Relation.Selection) (mix : Fp) (pair upper : ℕ) : Fp :=
  selection.coefficients.toArray.getD (32 * pair + upper) 0
    + mix * (selection.coefficients.toArray.getD (32 * pair + 16 + upper) 0
      - selection.coefficients.toArray.getD (32 * pair + upper) 0)

/-- The stage's sums over the pairs of masks (`contracted` in `project`): for each high mask, the
sum of each pair's mixed coefficient times the pair's entry of the table of `indices`, the
point's six index coordinates. -/
def contracted (selection : Relation.Selection) (indices : List Fp) (mix : Fp) : Array Fp :=
  (List.range' 0 64).foldl (fun sums pair =>
    (List.range' 0 16).foldl (fun sums upper =>
      sums.modify upper (· + (eqTable indices).getD pair 0 * mixed selection mix pair upper)) sums)
    (Array.replicate 16 0)

/-- The weights of the low group's subsets: the monomial coefficients of the table of the point's
first three coordinates. -/
def lowWeights (point : List Fp) : Array Fp :=
  monomialCoefficients (eqTable ((point.take 6).take 3)) 3

/-- The weights of the middle group's subsets: the same of the next three coordinates. -/
def middleWeights (point : List Fp) : Array Fp :=
  monomialCoefficients (eqTable ((point.take 6).drop 3)) 3

/-- The weights of the high group's subsets: the monomial coefficients of `contracted`. -/
def highWeights (selection : Relation.Selection) (point : List Fp) (mix : Fp) : Array Fp :=
  monomialCoefficients (contracted selection (point.take 6) mix) 4

/-- What the stage does for one query, whose weight at the point is `asked`: the low and the middle
group get their weights with `a` and `b`, and the high group its weights with `c` and the sum of
the weights of the query's two equations. -/
def addRow (selection : Relation.Selection) (point : List Fp) (a b c : Fp) (batch : Batch)
    (words : Array Fp) (row : Relation.SelectionRow) (asked : Fp) : Array Fp :=
  addGroup
    (addGroup (addGroup words (a * asked) row.low (lowWeights point).toList) (b * asked)
      row.middle (middleWeights point).toList)
    (c * asked
      * (batch.equations.getD row.equation 0 + batch.equations.getD (row.equation + 1) 0))
    row.high (highWeights selection point batch.coordinateMix).toList

/-- `projectSelection` is a fold over the queries, each with its entry of the table of the point's
coordinates after the sixth. The lemmas below are about the fold, and the loops are not unfolded
again. -/
theorem projectSelection_eq (selection : Relation.Selection) (point : List Fp) (a b c : Fp)
    (batch : Batch) :
    projectSelection selection point a b c batch
      = { batch with
          words := (selection.rows.zip (eqTable (point.drop 6)).toList).foldl
            (fun words x => addRow selection point a b c batch words x.1 x.2) batch.words } := by
  unfold projectSelection
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, pure_bind]
  rw [forIn_eq_foldl _ _ _ (fun words x => addRow selection point a b c batch words x.1 x.2)]
  · rfl
  · intro x words
    rw [forIn_eq_foldl _ _ _ (fun words (y : Option ℕ × Fp) => bump words y.1 (a * x.2 * y.2))
      (by rintro ⟨_ | slot, w⟩ s <;> rfl), pure_bind,
      forIn_eq_foldl _ _ _ (fun words (y : Option ℕ × Fp) => bump words y.1 (b * x.2 * y.2))
      (by rintro ⟨_ | slot, w⟩ s <;> rfl), pure_bind,
      forIn_eq_foldl _ _ _ (fun words (y : Option ℕ × Fp) => bump words y.1
        (c * x.2 * (batch.equations.getD x.1.equation 0
          + batch.equations.getD (x.1.equation + 1) 0) * y.2))
      (by rintro ⟨_ | slot, w⟩ s <;> rfl)]
    rfl

/-- A group's additions keep the number of weights. -/
theorem size_addGroup (words : Array Fp) (scale : Fp) (slots : List (Option ℕ))
    (weights : List Fp) : (addGroup words scale slots weights).size = words.size :=
  size_foldl_bump _ _ _ _

/-- A query's additions keep the number of weights. -/
theorem size_addRow (selection : Relation.Selection) (point : List Fp) (a b c : Fp)
    (batch : Batch) (words : Array Fp) (row : Relation.SelectionRow) (asked : Fp) :
    (addRow selection point a b c batch words row asked).size = words.size := by
  rw [addRow, size_addGroup, size_addGroup, size_addGroup]

/-- The queries' additions keep the number of weights. -/
theorem size_foldl_addRow (selection : Relation.Selection) (point : List Fp) (a b c : Fp)
    (batch : Batch) (l : List (Relation.SelectionRow × Fp)) (words : Array Fp) :
    (l.foldl (fun words x => addRow selection point a b c batch words x.1 x.2) words).size
      = words.size := by
  induction l generalizing words with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons, ih, size_addRow]

/-- `projectSelection` changes the weights of the slots alone, and not how many there are. -/
theorem projectSelection_same (selection : Relation.Selection) (point : List Fp) (a b c : Fp)
    (batch : Batch) :
    (projectSelection selection point a b c batch).equations = batch.equations
      ∧ (projectSelection selection point a b c batch).coordinateMix = batch.coordinateMix
      ∧ (projectSelection selection point a b c batch).constant = batch.constant
      ∧ (projectSelection selection point a b c batch).words.size = batch.words.size := by
  rw [projectSelection_eq]
  exact ⟨rfl, rfl, rfl, size_foldl_addRow _ _ _ _ _ _ _ _⟩

/-! ## What a query adds -/

/-- The slots of a selection's queries are below `size`. The stage adds to the weight of each slot
of a query, so the batch must have that weight. `Relation.parse` checks it for the number of the
relation's slots (`of_inRange`). -/
def SlotsBelow (selection : Relation.Selection) (size : ℕ) : Prop :=
  ∀ row ∈ selection.rows, ∀ slot,
    some slot ∈ row.low ++ row.middle ++ row.high → slot < size

/-- A group's subsets against weights: the sum of each subset's value times its weight. -/
def pairing (v : ℕ → Fp) (slots : List (Option ℕ)) (weights : List Fp) : Fp :=
  ((slots.zip weights).map fun x => x.2 * value v x.1).sum

/-- A group's additions add `scale` times the pairing of the group with the weights. -/
theorem wordsValue_addGroup (words : Array Fp) (scale : Fp) (slots : List (Option ℕ))
    (weights : List Fp) (v : ℕ → Fp) (h : ∀ slot, some slot ∈ slots → slot < words.size) :
    wordsValue (addGroup words scale slots weights) v
      = wordsValue words v + scale * pairing v slots weights := by
  have hfold := wordsValue_foldl_bump (slots.zip weights) (fun x : Option ℕ × Fp => x.1)
    (fun x : Option ℕ × Fp => scale * x.2) words v
    (fun x hx s hs => h s (hs ▸ (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1))
  rw [addGroup, hfold, pairing]
  simp only [mul_assoc, List.sum_map_mul_left]

/-- What a query adds to the sum, before its weight at the point: the three groups' pairings, with
the stage's three weights, and the high group's with the weights of the query's two equations. -/
def rowForm (selection : Relation.Selection) (point : List Fp) (a b c : Fp) (batch : Batch)
    (v : ℕ → Fp) (row : Relation.SelectionRow) : Fp :=
  a * pairing v row.low (lowWeights point).toList
    + b * pairing v row.middle (middleWeights point).toList
    + c * ((batch.equations.getD row.equation 0 + batch.equations.getD (row.equation + 1) 0)
      * pairing v row.high (highWeights selection point batch.coordinateMix).toList)

/-- A query adds its weight at the point times `rowForm`. -/
theorem wordsValue_addRow (selection : Relation.Selection) (point : List Fp) (a b c : Fp)
    (batch : Batch) (words : Array Fp) (row : Relation.SelectionRow) (asked : Fp) (v : ℕ → Fp)
    (h : ∀ slot, some slot ∈ row.low ++ row.middle ++ row.high → slot < words.size) :
    wordsValue (addRow selection point a b c batch words row asked) v
      = wordsValue words v + asked * rowForm selection point a b c batch v row := by
  have hlow : ∀ slot, some slot ∈ row.low → slot < words.size :=
    fun slot hslot => h slot (by simp [hslot])
  have hmiddle : ∀ slot, some slot ∈ row.middle → slot < words.size :=
    fun slot hslot => h slot (by simp [hslot])
  have hhigh : ∀ slot, some slot ∈ row.high → slot < words.size :=
    fun slot hslot => h slot (by simp [hslot])
  rw [addRow, wordsValue_addGroup _ _ _ _ _ (by simpa only [size_addGroup] using hhigh),
    wordsValue_addGroup _ _ _ _ _ (by simpa only [size_addGroup] using hmiddle),
    wordsValue_addGroup _ _ _ _ _ hlow, rowForm]
  ring

/-- The queries add the sum of what each adds. -/
theorem wordsValue_foldl_addRow (selection : Relation.Selection) (point : List Fp) (a b c : Fp)
    (batch : Batch) (v : ℕ → Fp) (l : List (Relation.SelectionRow × Fp)) (words : Array Fp)
    (h : ∀ x ∈ l, ∀ slot, some slot ∈ x.1.low ++ x.1.middle ++ x.1.high → slot < words.size) :
    wordsValue (l.foldl (fun words x => addRow selection point a b c batch words x.1 x.2) words) v
      = wordsValue words v
        + (l.map fun x => x.2 * rowForm selection point a b c batch v x.1).sum := by
  induction l generalizing words with
  | nil => simp
  | cons head tail ih =>
    have htail : ∀ x ∈ tail, ∀ slot, some slot ∈ x.1.low ++ x.1.middle ++ x.1.high →
        slot < (addRow selection point a b c batch words head.1 head.2).size := by
      intro x hx slot hslot
      rw [size_addRow]
      exact h x (List.mem_cons_of_mem _ hx) slot hslot
    rw [List.foldl_cons, ih _ htail, wordsValue_addRow _ _ _ _ _ _ _ _ _ _
      (h head (List.mem_cons_self ..)), List.map_cons, List.sum_cons]
    ring

/-- A sum over a list that is zipped with weights is a sum over the weights' indices, and an index
past the list adds nothing. -/
theorem sum_zip {α : Type} (F : α → Fp) : ∀ (l : List α) (weights : List Fp),
    ((l.zip weights).map fun x => x.2 * F x.1).sum
      = ∑ i ∈ range weights.length, weights.getD i 0 * (l[i]?).elim 0 F
  | _, [] => by simp
  | [], w :: weights => by simp
  | a :: l, w :: weights => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, sum_range_succ',
      sum_zip F l weights]
    simp [add_comm]

/-- An entry of an array's list is the array's entry. -/
theorem getD_toList (xs : Array Fp) (i : ℕ) : xs.toList.getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- A pairing with an array of weights is the sum, over the array's indices, of the weight times
the subset's value. -/
theorem pairing_eq_sum (v : ℕ → Fp) (slots : List (Option ℕ)) (weights : Array Fp) :
    pairing v slots weights.toList
      = ∑ subset ∈ range weights.size, weights.getD subset 0 * group v slots subset := by
  rw [pairing, sum_zip (value v), Array.length_toList]
  refine sum_congr rfl fun subset _ => ?_
  rw [getD_toList, group, List.getD_eq_getElem?_getD]
  cases slots[subset]? <;> rfl

/-! ## The table of a point -/

/-- An entry past the end of an array is zero. -/
theorem getD_of_size_le (xs : Array Fp) {i : ℕ} (h : xs.size ≤ i) : xs.getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]
  rfl

/-- The table of a point is a product. For two lists of coordinates, the entry
`i + 2 ^ xs.length * j` of the table of both is the entry `i` of the first list's table times
the entry `j` of the second's. -/
theorem getD_eqTable_append_append (xs ys : List Fp) {i : ℕ} (hi : i < 2 ^ xs.length) (j : ℕ) :
    (eqTable (xs ++ ys)).getD (i + 2 ^ xs.length * j) 0
      = (eqTable xs).getD i 0 * (eqTable ys).getD j 0 := by
  induction ys using List.reverseRecOn generalizing j with
  | nil =>
    rw [List.append_nil]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [eqTable]
    · have hle := Nat.le_mul_of_pos_right (2 ^ xs.length) hj
      rw [getD_of_size_le _ (by rw [size_eqTable]; omega),
        getD_of_size_le (eqTable []) (show (eqTable ([] : List Fp)).size ≤ j from hj), mul_zero]
  | append_singleton ys c ih =>
    rw [← List.append_assoc, getD_eqTable_append, getD_eqTable_append, List.length_append,
      pow_add]
    by_cases hj : j < 2 ^ ys.length
    · have hmul := Nat.mul_le_mul_left (2 ^ xs.length) (show j + 1 ≤ 2 ^ ys.length from hj)
      rw [Nat.mul_succ] at hmul
      rw [ite_eq_left (show i + 2 ^ xs.length * j < 2 ^ xs.length * 2 ^ ys.length by omega),
        ite_eq_left hj, ih j]
      ring
    · have hmul := Nat.mul_le_mul_left (2 ^ xs.length) (not_lt.mp hj)
      have hindex : i + 2 ^ xs.length * j - 2 ^ xs.length * 2 ^ ys.length
          = i + 2 ^ xs.length * (j - 2 ^ ys.length) := by
        rw [Nat.mul_sub]
        omega
      rw [ite_eq_right (show ¬i + 2 ^ xs.length * j < 2 ^ xs.length * 2 ^ ys.length by omega),
        ite_eq_right hj, hindex, ih (j - 2 ^ ys.length)]
      ring

/-- The entries of the table of a point sum to one. -/
theorem sum_eqTable (point : List Fp) :
    ∑ k ∈ range (2 ^ point.length), (eqTable point).getD k 0 = 1 := by
  have h : tableAt point (fun _ => 1) = fun _ => 1 := by
    induction point using List.reverseRecOn with
    | nil => exact tableAt_nil _
    | append_singleton point c ih =>
      rw [tableAt_append, ih]
      funext j
      simp [foldAt]
  simpa [tableAt] using congrFun h 0

/-- The entries `2 * j` and `2 * j + 1` of a table are the entry `j` of the table of the later
coordinates, times `1 - c` and `c` for the first coordinate `c`. -/
theorem getD_eqTable_cons (c : Fp) (cs : List Fp) (j : ℕ) :
    (eqTable (c :: cs)).getD (2 * j) 0 = (1 - c) * (eqTable cs).getD j 0
      ∧ (eqTable (c :: cs)).getD (2 * j + 1) 0 = c * (eqTable cs).getD j 0 := by
  have h0 := getD_eqTable_append_append [c] cs (i := 0) (by norm_num) j
  have h1 := getD_eqTable_append_append [c] cs (i := 1) (by norm_num) j
  have e0 : (eqTable [c]).getD 0 0 = 1 - c := by simp [eqTable]
  have e1 : (eqTable [c]).getD 1 0 = c := by simp [eqTable]
  simp only [List.singleton_append, List.length_singleton, pow_one, zero_add] at h0 h1
  exact ⟨by rw [h0, e0], by rw [Nat.add_comm, h1, e1]⟩

/-- **A pair of neighbouring weights mixes two values.** For an even `e`, the sum of the entries `e`
and `e + 1` of a point's table, times the mix of `x` and `y` by the point's first coordinate, is
the entry `e` times `x` plus the entry `e + 1` times `y`. -/
theorem equations_pair (point : List Fp) {e : ℕ} (heven : e % 2 = 0) (x y : Fp) :
    ((eqTable point).getD e 0 + (eqTable point).getD (e + 1) 0)
        * ((1 - (point[0]?).getD 0) * x + (point[0]?).getD 0 * y)
      = (eqTable point).getD e 0 * x + (eqTable point).getD (e + 1) 0 * y := by
  cases point with
  | nil =>
    rw [getD_of_size_le (eqTable []) (show (eqTable ([] : List Fp)).size ≤ e + 1 by
      rw [size_eqTable]; simp)]
    simp
  | cons c cs =>
    obtain ⟨j, rfl⟩ : ∃ j, e = 2 * j := ⟨e / 2, by omega⟩
    obtain ⟨h0, h1⟩ := getD_eqTable_cons c cs j
    rw [h0, h1]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    ring

/-! ## Monomial coefficients and indicators -/

/-- One bit of `monomialCoefficients`: a mask with the bit loses the value of the mask without the
bit. It is the body of the fold there, named so that the fold can be taken a bit at a time. -/
def monomialStep (values : Array Fp) (bit : ℕ) : Array Fp :=
  (Array.range values.size).map fun mask =>
    if mask / 2 ^ bit % 2 = 1 then values.getD mask 0 - values.getD (mask - 2 ^ bit) 0
    else values.getD mask 0

/-- `monomialCoefficients`, one bit at a time. -/
theorem monomialCoefficients_succ (values : Array Fp) (bits : ℕ) :
    monomialCoefficients values (bits + 1)
      = monomialStep (monomialCoefficients values bits) bits := by
  rw [monomialCoefficients, List.range_succ, List.foldl_append]
  rfl

/-- A bit of `monomialCoefficients` keeps the number of values. -/
theorem size_monomialStep (values : Array Fp) (bit : ℕ) :
    (monomialStep values bit).size = values.size := by
  simp [monomialStep]

/-- The monomial coefficients are as many as the values. -/
theorem size_monomialCoefficients (values : Array Fp) (bits : ℕ) :
    (monomialCoefficients values bits).size = values.size := by
  induction bits with
  | zero => rfl
  | succ bits ih => rw [monomialCoefficients_succ, size_monomialStep, ih]

/-- An entry of `monomialStep`. -/
theorem getD_monomialStep (values : Array Fp) (bit : ℕ) {mask : ℕ} (h : mask < values.size) :
    (monomialStep values bit).getD mask 0
      = if mask / 2 ^ bit % 2 = 1 then values.getD mask 0 - values.getD (mask - 2 ^ bit) 0
        else values.getD mask 0 := by
  simp [monomialStep, Array.getD_eq_getD_getElem?, h]

/-- One bit of the duality: `monomialStep` on the weights is `differ` on the subsets' values. -/
theorem sum_monomialStep (values : Array Fp) {bits bit : ℕ} (hsize : values.size = 2 ^ bits)
    (hbit : bit < bits) (u : ℕ → Fp) :
    ∑ mask ∈ range (2 ^ bits), (monomialStep values bit).getD mask 0 * u mask
      = ∑ mask ∈ range (2 ^ bits), values.getD mask 0 * differ bit u mask := by
  have hstep : ∀ mask ∈ range (2 ^ bits), (monomialStep values bit).getD mask 0 * u mask
      = (if mask / 2 ^ bit % 2 = 1 then values.getD mask 0 - values.getD (mask - 2 ^ bit) 0
        else values.getD mask 0) * u mask :=
    fun mask hmask => by
      rw [getD_monomialStep _ _ (by rw [hsize]; exact mem_range.mp hmask)]
  rw [sum_congr rfl hstep]
  obtain ⟨rest, rfl⟩ : ∃ rest, bits = bit + 1 + rest := ⟨bits - bit - 1, by omega⟩
  have hpow : 2 ^ (bit + 1 + rest) = 2 ^ bit * (2 * 2 ^ rest) := by ring
  have hpos : 0 < 2 ^ bit := Nat.two_pow_pos _
  rw [hpow, sum_range_mul, sum_range_mul, sum_range_mul, sum_range_mul]
  refine sum_congr rfl fun h _ => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l < 2 ^ bit := mem_range.mp hl
  have h0 : (l + 2 ^ bit * (2 * h)) / 2 ^ bit % 2 = 0 := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hl']
    omega
  have h1 : (l + 2 ^ bit * (1 + 2 * h)) / 2 ^ bit % 2 = 1 := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hl']
    omega
  have e1 : l + 2 ^ bit * (1 + 2 * h) = l + 2 ^ bit * (2 * h) + 2 ^ bit := by ring
  unfold differ
  rw [h0, h1, e1, Nat.add_sub_cancel]
  simp only [zero_ne_one, ↓reduceIte]
  ring

/-- **Monomial coefficients against subsets are values against indicators.** The sum over the masks
of the monomial coefficients of `values` times the subsets' values `u` is the sum of `values`
times the indicators of `u`. -/
theorem sum_monomialCoefficients (values : Array Fp) {bits : ℕ} (hsize : values.size = 2 ^ bits) :
    ∀ count ≤ bits, ∀ u : ℕ → Fp,
      ∑ mask ∈ range (2 ^ bits), (monomialCoefficients values count).getD mask 0 * u mask
        = ∑ mask ∈ range (2 ^ bits), values.getD mask 0 * indicators count u mask
  | 0, _, _ => rfl
  | count + 1, hcount, u => by
    rw [monomialCoefficients_succ,
      sum_monomialStep _ (by rw [size_monomialCoefficients, hsize]) (by omega),
      sum_monomialCoefficients values hsize count (by omega)]
    rfl

/-! ## The sums over the pairs of masks -/

/-- A sum over a list of the first `n` numbers. -/
theorem sum_map_range' (f : ℕ → Fp) (n : ℕ) :
    ((List.range' 0 n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.range_eq_range']
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, sum_range_succ, ih]

/-- A run of additions to given entries adds the sum of what each adds. -/
theorem wordsValue_foldl_modify_add (l : List ℕ) (weight : ℕ → Fp) (words : Array Fp) (v : ℕ → Fp)
    (h : ∀ i ∈ l, i < words.size) :
    wordsValue (l.foldl (fun words i => words.modify i (· + weight i)) words) v
      = wordsValue words v + (l.map fun i => weight i * v i).sum :=
  wordsValue_foldl_bump l some weight words v fun i hi s hs => by cases hs; exact h i hi

/-- A run of additions to given entries keeps the number of entries. -/
theorem size_foldl_modify (l : List ℕ) (weight : ℕ → Fp) (words : Array Fp) :
    (l.foldl (fun words i => words.modify i (· + weight i)) words).size = words.size :=
  size_foldl_bump l some weight words

/-- Two nested runs of additions add the sum of what each adds, and keep the number of entries. -/
theorem wordsValue_foldl_foldl (outer inner : List ℕ) (weight : ℕ → ℕ → Fp) (words : Array Fp)
    (v : ℕ → Fp) (h : ∀ i ∈ inner, i < words.size) :
    wordsValue (outer.foldl (fun sums a =>
          inner.foldl (fun sums i => sums.modify i (· + weight a i)) sums) words) v
        = wordsValue words v + (outer.map fun a => (inner.map fun i => weight a i * v i).sum).sum
      ∧ (outer.foldl (fun sums a =>
          inner.foldl (fun sums i => sums.modify i (· + weight a i)) sums) words).size
        = words.size := by
  induction outer generalizing words with
  | nil => simp
  | cons a outer ih =>
    have hsize := size_foldl_modify inner (weight a) words
    obtain ⟨hsum, hsize'⟩ := ih (inner.foldl (fun sums i => sums.modify i (· + weight a i)) words)
      (by rw [hsize]; exact h)
    refine ⟨?_, by rw [List.foldl_cons, hsize', hsize]⟩
    rw [List.foldl_cons, hsum, wordsValue_foldl_modify_add inner (weight a) words v h,
      List.map_cons, List.sum_cons]
    ring

/-- An array of zeros sums to zero. -/
theorem wordsValue_replicate (n : ℕ) (v : ℕ → Fp) : wordsValue (Array.replicate n 0) v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h : (Array.replicate n (0 : Fp)).getD i 0 = 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  rw [h, zero_mul]

/-- `contracted` has an entry for each high mask. -/
theorem size_contracted (selection : Relation.Selection) (indices : List Fp) (mix : Fp) :
    (contracted selection indices mix).size = 16 :=
  (wordsValue_foldl_foldl _ _ _ _ (fun _ => 0) (by simp)).2

/-- `contracted` against any `f` is, pair by pair, the pair's entry of the table of the index
coordinates times the pair's mixed coefficients against `f`. -/
theorem sum_contracted (selection : Relation.Selection) (indices : List Fp) (mix : Fp)
    (f : ℕ → Fp) :
    ∑ upper ∈ range 16, (contracted selection indices mix).getD upper 0 * f upper
      = ∑ pair ∈ range 64, (eqTable indices).getD pair 0
          * ∑ upper ∈ range 16, mixed selection mix pair upper * f upper := by
  have h := (wordsValue_foldl_foldl (List.range' 0 64) (List.range' 0 16)
    (fun pair upper => (eqTable indices).getD pair 0 * mixed selection mix pair upper)
    (Array.replicate 16 0) f (by simp)).1
  rw [wordsValue_replicate, zero_add, sum_map_range'] at h
  simp only [sum_map_range'] at h
  have hleft : ∑ upper ∈ range 16, (contracted selection indices mix).getD upper 0 * f upper
      = wordsValue (contracted selection indices mix) f := by
    rw [wordsValue, size_contracted]
  rw [hleft, contracted, h]
  refine sum_congr rfl fun pair _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun upper _ => ?_
  ring

/-! ## The three tables of a selection -/

/-- The low table of a selection. At the index `k` of the cube, the pair of masks is `k % 64` and
the query is `k / 64`. The entry is the query's low group's indicator at the pair's low mask, and
zero past the last query, where the stage's loop over the queries stops. -/
def lowTable (selection : Relation.Selection) (v : ℕ → Fp) (k : ℕ) : Fp :=
  (selection.rows[k / 64]?).elim 0 fun row => indicators 3 (group v row.low) (k % 64 % 8)

/-- The middle table of a selection: the query's middle group's indicator at the pair's middle
mask, and zero past the last query. -/
def middleTable (selection : Relation.Selection) (v : ℕ → Fp) (k : ℕ) : Fp :=
  (selection.rows[k / 64]?).elim 0 fun row => indicators 3 (group v row.middle) (k % 64 / 8)

/-- The high table of a selection: the sum of the weights of the query's two equations, times the
pair's mixed coefficients against the indicators of the query's high group, and zero past the
last query. -/
def highTable (selection : Relation.Selection) (batch : Batch) (v : ℕ → Fp) (k : ℕ) : Fp :=
  (selection.rows[k / 64]?).elim 0 fun row =>
    (batch.equations.getD row.equation 0 + batch.equations.getD (row.equation + 1) 0)
      * ∑ upper ∈ range 16,
        mixed selection batch.coordinateMix (k % 64) upper
          * indicators 4 (group v row.high) upper

/-- The value of a table at the point, as a sum over the queries of a sum over the pairs. -/
theorem sum_eqTable_rows (point : List Fp) (hpoint : 6 ≤ point.length) (G : ℕ → ℕ → Fp) :
    ∑ k ∈ range (2 ^ point.length), (eqTable point).getD k 0 * G (k % 64) (k / 64)
      = ∑ q ∈ range (2 ^ (point.drop 6).length), (eqTable (point.drop 6)).getD q 0
          * ∑ pair ∈ range 64, (eqTable (point.take 6)).getD pair 0 * G pair q := by
  have htake : (point.take 6).length = 6 := by rw [List.length_take]; omega
  have hdrop : (point.drop 6).length = point.length - 6 := List.length_drop
  have hpow : 2 ^ point.length = 64 * 2 ^ (point.drop 6).length := by
    rw [hdrop, show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add]
    congr 1
    omega
  rw [hpow, sum_range_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun pair hpair => ?_
  have hlt : pair < 64 := mem_range.mp hpair
  have hsplit := getD_eqTable_append_append (point.take 6) (point.drop 6) (i := pair)
    (by rw [htake]; exact hlt) q
  rw [List.take_append_drop, htake, show (2 : ℕ) ^ 6 = 64 from rfl] at hsplit
  rw [hsplit, show (pair + 64 * q) % 64 = pair by omega, show (pair + 64 * q) / 64 = q by omega]
  ring

/-- A function of a pair's low mask, against the table of six coordinates, is the function against
the table of the first three. -/
theorem sum_eqTable_low (indices : List Fp) (h : indices.length = 6) (g : ℕ → Fp) :
    ∑ pair ∈ range 64, (eqTable indices).getD pair 0 * g (pair % 8)
      = ∑ low ∈ range 8, (eqTable (indices.take 3)).getD low 0 * g low := by
  have hlow : (indices.take 3).length = 3 := by rw [List.length_take]; omega
  have hmiddle : (indices.drop 3).length = 3 := by rw [List.length_drop]; omega
  have hone := sum_eqTable (indices.drop 3)
  rw [hmiddle, show (2 : ℕ) ^ 3 = 8 from rfl] at hone
  have hright : ∑ low ∈ range 8, (eqTable (indices.take 3)).getD low 0 * g low
      = ∑ middle ∈ range 8, ∑ low ∈ range 8, (eqTable (indices.drop 3)).getD middle 0
          * ((eqTable (indices.take 3)).getD low 0 * g low) := by
    rw [← sum_mul_sum, hone, one_mul]
  rw [hright, show (64 : ℕ) = 8 * 8 from rfl, sum_range_mul]
  refine sum_congr rfl fun middle _ => sum_congr rfl fun low hlow' => ?_
  have hsplit := getD_eqTable_append_append (indices.take 3) (indices.drop 3) (i := low)
    (by rw [hlow]; exact mem_range.mp hlow') middle
  rw [List.take_append_drop, hlow, show (2 : ℕ) ^ 3 = 8 from rfl] at hsplit
  have hlt : low < 8 := mem_range.mp hlow'
  rw [hsplit, show (low + 8 * middle) % 8 = low by omega]
  ring

/-- A function of a pair's middle mask, against the table of six coordinates, is the function
against the table of the last three. -/
theorem sum_eqTable_middle (indices : List Fp) (h : indices.length = 6) (g : ℕ → Fp) :
    ∑ pair ∈ range 64, (eqTable indices).getD pair 0 * g (pair / 8)
      = ∑ middle ∈ range 8, (eqTable (indices.drop 3)).getD middle 0 * g middle := by
  have hlow : (indices.take 3).length = 3 := by rw [List.length_take]; omega
  have hmiddle : (indices.drop 3).length = 3 := by rw [List.length_drop]; omega
  have hone := sum_eqTable (indices.take 3)
  rw [hlow, show (2 : ℕ) ^ 3 = 8 from rfl] at hone
  have hright : ∑ middle ∈ range 8, (eqTable (indices.drop 3)).getD middle 0 * g middle
      = ∑ middle ∈ range 8, ∑ low ∈ range 8, (eqTable (indices.drop 3)).getD middle 0 * g middle
          * (eqTable (indices.take 3)).getD low 0 := by
    rw [← sum_mul_sum, hone, mul_one]
  rw [hright, show (64 : ℕ) = 8 * 8 from rfl, sum_range_mul]
  refine sum_congr rfl fun middle _ => sum_congr rfl fun low hlow' => ?_
  have hsplit := getD_eqTable_append_append (indices.take 3) (indices.drop 3) (i := low)
    (by rw [hlow]; exact mem_range.mp hlow') middle
  rw [List.take_append_drop, hlow, show (2 : ℕ) ^ 3 = 8 from rfl] at hsplit
  have hlt : low < 8 := mem_range.mp hlow'
  rw [hsplit, show (low + 8 * middle) / 8 = middle by omega]
  ring

/-- The low group has eight weights. -/
theorem size_lowWeights (point : List Fp) (hpoint : 6 ≤ point.length) :
    (lowWeights point).size = 8 := by
  rw [lowWeights, size_monomialCoefficients, size_eqTable, List.length_take, List.length_take]
  have : min 3 (min 6 point.length) = 3 := by omega
  rw [this]
  rfl

/-- The middle group has eight weights. -/
theorem size_middleWeights (point : List Fp) (hpoint : 6 ≤ point.length) :
    (middleWeights point).size = 8 := by
  rw [middleWeights, size_monomialCoefficients, size_eqTable, List.length_drop, List.length_take]
  have : min 6 point.length - 3 = 3 := by omega
  rw [this]
  rfl

/-- The high group has sixteen weights. -/
theorem size_highWeights (selection : Relation.Selection) (point : List Fp) (mix : Fp) :
    (highWeights selection point mix).size = 16 := by
  rw [highWeights, size_monomialCoefficients, size_contracted]

/-- The low group's pairing with its weights is the value, at the six index coordinates, of the
group's indicator at a pair's low mask. -/
theorem pairing_lowWeights (point : List Fp) (hpoint : 6 ≤ point.length) (v : ℕ → Fp)
    (slots : List (Option ℕ)) :
    pairing v slots (lowWeights point).toList
      = ∑ pair ∈ range 64, (eqTable (point.take 6)).getD pair 0
          * indicators 3 (group v slots) (pair % 8) := by
  have htake : (point.take 6).length = 6 := by rw [List.length_take]; omega
  have hsize : (eqTable ((point.take 6).take 3)).size = 2 ^ 3 := by
    rw [size_eqTable, List.length_take, htake]
    rfl
  rw [pairing_eq_sum, size_lowWeights point hpoint, sum_eqTable_low _ htake, lowWeights]
  exact sum_monomialCoefficients _ hsize 3 le_rfl _

/-- The middle group's pairing with its weights is the value, at the six index coordinates, of the
group's indicator at a pair's middle mask. -/
theorem pairing_middleWeights (point : List Fp) (hpoint : 6 ≤ point.length) (v : ℕ → Fp)
    (slots : List (Option ℕ)) :
    pairing v slots (middleWeights point).toList
      = ∑ pair ∈ range 64, (eqTable (point.take 6)).getD pair 0
          * indicators 3 (group v slots) (pair / 8) := by
  have htake : (point.take 6).length = 6 := by rw [List.length_take]; omega
  have hsize : (eqTable ((point.take 6).drop 3)).size = 2 ^ 3 := by
    rw [size_eqTable, List.length_drop, htake]
  rw [pairing_eq_sum, size_middleWeights point hpoint, sum_eqTable_middle _ htake,
    middleWeights]
  exact sum_monomialCoefficients _ hsize 3 le_rfl _

/-- The high group's pairing with its weights is the value, at the six index coordinates, of a
pair's mixed coefficients against the group's indicators. -/
theorem pairing_highWeights (selection : Relation.Selection) (point : List Fp) (mix : Fp)
    (v : ℕ → Fp) (slots : List (Option ℕ)) :
    pairing v slots (highWeights selection point mix).toList
      = ∑ pair ∈ range 64, (eqTable (point.take 6)).getD pair 0
          * ∑ upper ∈ range 16,
            mixed selection mix pair upper * indicators 4 (group v slots) upper := by
  rw [pairing_eq_sum, size_highWeights, ← sum_contracted, highWeights]
  exact sum_monomialCoefficients _ (size_contracted _ _ _) 4 le_rfl _

/-- The low table's value at the point, query by query. -/
theorem sum_lowTable (selection : Relation.Selection) (point : List Fp) (v : ℕ → Fp)
    (hpoint : 6 ≤ point.length) :
    ∑ k ∈ range (2 ^ point.length), (eqTable point).getD k 0 * lowTable selection v k
      = ∑ q ∈ range (2 ^ (point.drop 6).length), (eqTable (point.drop 6)).getD q 0
          * (selection.rows[q]?).elim 0 fun row => pairing v row.low (lowWeights point).toList := by
  refine Eq.trans (sum_eqTable_rows point hpoint fun pair q =>
    (selection.rows[q]?).elim 0 fun row => indicators 3 (group v row.low) (pair % 8)) ?_
  refine sum_congr rfl fun q _ => congrArg _ ?_
  cases selection.rows[q]? with
  | none => simp
  | some row => exact (pairing_lowWeights point hpoint v row.low).symm

/-- The middle table's value at the point, query by query. -/
theorem sum_middleTable (selection : Relation.Selection) (point : List Fp) (v : ℕ → Fp)
    (hpoint : 6 ≤ point.length) :
    ∑ k ∈ range (2 ^ point.length), (eqTable point).getD k 0 * middleTable selection v k
      = ∑ q ∈ range (2 ^ (point.drop 6).length), (eqTable (point.drop 6)).getD q 0
          * (selection.rows[q]?).elim 0 fun row =>
            pairing v row.middle (middleWeights point).toList := by
  refine Eq.trans (sum_eqTable_rows point hpoint fun pair q =>
    (selection.rows[q]?).elim 0 fun row => indicators 3 (group v row.middle) (pair / 8)) ?_
  refine sum_congr rfl fun q _ => congrArg _ ?_
  cases selection.rows[q]? with
  | none => simp
  | some row => exact (pairing_middleWeights point hpoint v row.middle).symm

/-- The high table's value at the point, query by query. -/
theorem sum_highTable (selection : Relation.Selection) (point : List Fp) (batch : Batch)
    (v : ℕ → Fp) (hpoint : 6 ≤ point.length) :
    ∑ k ∈ range (2 ^ point.length), (eqTable point).getD k 0 * highTable selection batch v k
      = ∑ q ∈ range (2 ^ (point.drop 6).length), (eqTable (point.drop 6)).getD q 0
          * (selection.rows[q]?).elim 0 fun row =>
            (batch.equations.getD row.equation 0 + batch.equations.getD (row.equation + 1) 0)
              * pairing v row.high (highWeights selection point batch.coordinateMix).toList := by
  refine Eq.trans (sum_eqTable_rows point hpoint fun pair q =>
    (selection.rows[q]?).elim 0 fun row =>
      (batch.equations.getD row.equation 0 + batch.equations.getD (row.equation + 1) 0)
        * ∑ upper ∈ range 16,
          mixed selection batch.coordinateMix pair upper
            * indicators 4 (group v row.high) upper) ?_
  refine sum_congr rfl fun q _ => congrArg _ ?_
  cases selection.rows[q]? with
  | none => simp
  | some row =>
    simp only [Option.elim]
    rw [pairing_highWeights, mul_sum]
    refine sum_congr rfl fun pair _ => ?_
    ring

/-! ## What `projectSelection` computes -/

/-- **What `projectSelection` computes.** For any values `v` of the slots, the weighted sum of the
slots grows by `a`, `b` and `c` times the values, at the point, of the selection's low, middle and
high table. It needs the slots of the queries to be weights of the batch, and a point of at least
six coordinates. -/
theorem wordsValue_projectSelection (selection : Relation.Selection) (point : List Fp)
    (a b c : Fp) (batch : Batch) (v : ℕ → Fp)
    (hslots : SlotsBelow selection batch.words.size) (hpoint : 6 ≤ point.length) :
    wordsValue (projectSelection selection point a b c batch).words v
      = wordsValue batch.words v
        + a * ∑ k ∈ range (2 ^ point.length), (eqTable point).getD k 0 * lowTable selection v k
        + b * ∑ k ∈ range (2 ^ point.length),
            (eqTable point).getD k 0 * middleTable selection v k
        + c * ∑ k ∈ range (2 ^ point.length),
            (eqTable point).getD k 0 * highTable selection batch v k := by
  rw [projectSelection_eq]
  show wordsValue (List.foldl _ _ _) v = _
  rw [wordsValue_foldl_addRow _ _ _ _ _ _ _ _ _
      (fun x hx => hslots x.1 (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1),
    sum_zip (rowForm selection point a b c batch v), Array.length_toList, size_eqTable,
    sum_lowTable _ _ _ hpoint, sum_middleTable _ _ _ hpoint, sum_highTable _ _ _ _ hpoint,
    mul_sum, mul_sum, mul_sum, add_assoc, add_assoc, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [getD_toList]
  cases selection.rows[q]? with
  | none => simp
  | some row =>
    simp only [Option.elim, rowForm]
    ring

/-! ## The sum of the product of the tables -/

/-- An entry of a list's array is the list's entry. -/
theorem getD_toArray (l : List Fp) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- The mixed coefficient is the mix of the two coordinates' coefficients. -/
theorem mixed_eq (selection : Relation.Selection) (mix : Fp) (pair upper : ℕ) :
    mixed selection mix pair upper
      = (1 - mix) * coefficient selection pair 0 upper
        + mix * coefficient selection pair 1 upper := by
  simp only [mixed, coefficient, getD_toArray, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  ring

/-- A sum over indices that cover a list is the sum over the list. -/
theorem sum_range_getElem? {α : Type} (F : α → Fp) : ∀ (l : List α) (n : ℕ), l.length ≤ n →
    ∑ q ∈ range n, (l[q]?).elim 0 F = (l.map F).sum
  | [], n, _ => by simp
  | a :: l, 0, h => by simp at h
  | a :: l, n + 1, h => by
    rw [sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some, List.map_cons,
      List.sum_cons]
    rw [sum_range_getElem? F l n (by simpa using h), add_comm]

/-- **The sum of the product of the three tables.** Over a cube with room for the queries, it is
the sum over the queries of the sum of the weights of the query's two equations, times the mix of
what the query adds to each. -/
theorem sum_tables (selection : Relation.Selection) (batch : Batch) (v : ℕ → Fp) {n : ℕ}
    (hn : 6 ≤ n) (hrows : selection.rows.length ≤ 2 ^ (n - 6)) :
    ∑ k ∈ range (2 ^ n),
        lowTable selection v k * middleTable selection v k * highTable selection batch v k
      = (selection.rows.map fun row =>
          (batch.equations.getD row.equation 0 + batch.equations.getD (row.equation + 1) 0)
            * ((1 - batch.coordinateMix) * selected selection v row 0
              + batch.coordinateMix * selected selection v row 1)).sum := by
  have hpow : 2 ^ n = 64 * 2 ^ (n - 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add]
    congr 1
    omega
  rw [hpow, sum_range_mul, ← sum_range_getElem? _ _ _ hrows]
  refine sum_congr rfl fun q _ => ?_
  have hindex : ∀ pair ∈ range 64,
      lowTable selection v (pair + 64 * q) * middleTable selection v (pair + 64 * q)
          * highTable selection batch v (pair + 64 * q)
        = (selection.rows[q]?).elim 0 fun row =>
          indicators 3 (group v row.low) (pair % 8) * indicators 3 (group v row.middle) (pair / 8)
            * ((batch.equations.getD row.equation 0
                + batch.equations.getD (row.equation + 1) 0)
              * ∑ upper ∈ range 16, mixed selection batch.coordinateMix pair upper
                * indicators 4 (group v row.high) upper) := by
    intro pair hpair
    have hlt : pair < 64 := mem_range.mp hpair
    rw [lowTable, middleTable, highTable, show (pair + 64 * q) / 64 = q by omega,
      show (pair + 64 * q) % 64 = pair by omega]
    cases selection.rows[q]? <;> simp
  rw [sum_congr rfl hindex]
  cases selection.rows[q]? with
  | none => simp
  | some row =>
    have hinner : ∀ pair, ∑ upper ∈ range 16,
        mixed selection batch.coordinateMix pair upper * indicators 4 (group v row.high) upper
          = (1 - batch.coordinateMix) * ∑ upper ∈ range 16,
              coefficient selection pair 0 upper * indicators 4 (group v row.high) upper
            + batch.coordinateMix * ∑ upper ∈ range 16,
              coefficient selection pair 1 upper * indicators 4 (group v row.high) upper := by
      intro pair
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun upper _ => ?_
      rw [mixed_eq]
      ring
    simp only [Option.elim, selected]
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun pair _ => ?_
    rw [hinner]
    ring

/-- **The first equation of each query is even.** A query's two equations are `row.equation` and
the next. The stage gives the pair one weight, the sum of the two, and mixes the two coordinates
by the first coordinate of the batching point. For a pair `2 * j`, `2 * j + 1` that gives each
coordinate the weight of its own equation, because the two weights differ in the first coordinate
alone (`equations_pair`). For another pair it does not. halo2's compiler adds an empty equation
where it must, to give each query such a pair (`split_lookup`). halo2's verifier does not check
it. `Relation.parse` refuses a query on an odd equation. -/
def EvenEquations (selection : Relation.Selection) : Prop :=
  ∀ row ∈ selection.rows, row.equation % 2 = 0

/-- With weights that are the table of a point, the mix that point's first coordinate, and the
first equation of each query even, the sum of the product of the three tables is the sum over the
queries of each of its two equations' weight times what the query adds to that equation. -/
theorem sum_tables_of_batch (selection : Relation.Selection) (batch : Batch) (v : ℕ → Fp)
    {n : ℕ} (hn : 6 ≤ n) (hrows : selection.rows.length ≤ 2 ^ (n - 6)) {weights : List Fp}
    (hequations : batch.equations = eqTable weights)
    (hmix : batch.coordinateMix = (weights[0]?).getD 0)
    (heven : EvenEquations selection) :
    ∑ k ∈ range (2 ^ n),
        lowTable selection v k * middleTable selection v k * highTable selection batch v k
      = (selection.rows.map fun row =>
          batch.equations.getD row.equation 0 * selected selection v row 0
            + batch.equations.getD (row.equation + 1) 0 * selected selection v row 1).sum := by
  rw [sum_tables selection batch v hn hrows]
  refine congrArg List.sum (List.map_congr_left fun row hrow => ?_)
  rw [hequations, hmix]
  exact equations_pair weights (heven row hrow) _ _

/-! ## What a selection adds to the equations -/

/-- The two equations of each query are below `size`. `Relation.parse` checks it for the number
of the relation's equations (`of_inRange`). -/
def EquationsBelow (selection : Relation.Selection) (size : ℕ) : Prop :=
  ∀ row ∈ selection.rows, row.equation + 1 < size

/-- **What a selection adds to an equation**, for the values `v` of the slots: each query adds
what it selects of the first coordinate to its own equation, and of the second to the next
(`split_lookup`, where the two equations are `selected - x = 0` and `selected - y = 0`). -/
def added (selection : Relation.Selection) (v : ℕ → Fp) (equation : ℕ) : Fp :=
  (selection.rows.map fun row =>
    (if row.equation = equation then selected selection v row 0 else 0)
      + (if row.equation + 1 = equation then selected selection v row 1 else 0)).sum

/-- The weighted sum, over the equations, of what a selection adds is the sum over the queries of
each of its two equations' weight times what the query adds to that equation. -/
theorem sum_added (selection : Relation.Selection) (v : ℕ → Fp) (w : ℕ → Fp) {size : ℕ}
    (h : EquationsBelow selection size) :
    ∑ e ∈ range size, w e * added selection v e
      = (selection.rows.map fun row =>
          w row.equation * selected selection v row 0
            + w (row.equation + 1) * selected selection v row 1).sum := by
  have key : ∀ rows : List Relation.SelectionRow, (∀ row ∈ rows, row.equation + 1 < size) →
      ∑ e ∈ range size, w e * (rows.map fun row =>
          (if row.equation = e then selected selection v row 0 else 0)
            + (if row.equation + 1 = e then selected selection v row 1 else 0)).sum
        = (rows.map fun row => w row.equation * selected selection v row 0
            + w (row.equation + 1) * selected selection v row 1).sum := by
    intro rows
    induction rows with
    | nil => intro _; simp
    | cons row rows ih =>
      intro hrows
      have hrow := hrows row (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, mul_ite, mul_zero]
      rw [ih fun row' hrow' => hrows row' (List.mem_cons_of_mem _ hrow'),
        sum_ite_eq (range size) row.equation, sum_ite_eq (range size) (row.equation + 1),
        ite_eq_left (mem_range.mpr (show row.equation < size by omega)),
        ite_eq_left (mem_range.mpr hrow)]
  exact key selection.rows h

/-- **The sum of the product of the three tables is the selection's share of the batched
equations**: the sum, over the equations, of the batch's weight times what the selection adds to
the equation. -/
theorem sum_tables_eq_sum_added (selection : Relation.Selection) (batch : Batch) (v : ℕ → Fp)
    {n size : ℕ} (hn : 6 ≤ n) (hrows : selection.rows.length ≤ 2 ^ (n - 6)) {weights : List Fp}
    (hequations : batch.equations = eqTable weights)
    (hmix : batch.coordinateMix = (weights[0]?).getD 0) (heven : EvenEquations selection)
    (hbelow : EquationsBelow selection size) :
    ∑ k ∈ range (2 ^ n),
        lowTable selection v k * middleTable selection v k * highTable selection batch v k
      = ∑ e ∈ range size, batch.equations.getD e 0 * added selection v e := by
  rw [sum_tables_of_batch selection batch v hn hrows hequations hmix heven,
    sum_added selection v (fun e => batch.equations.getD e 0) hbelow]

/-! ## What the relation gives -/

/-- A running maximum is at least its start and each number of the list. -/
theorem le_foldl_max : ∀ (l : List ℕ) (init : ℕ),
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init
  | [], _ => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, init => by
    obtain ⟨hinit, hrest⟩ := le_foldl_max l (max init a)
    refine ⟨le_trans (le_max_left _ _) hinit, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) hinit
    · exact hrest x hx

/-- The gate sumcheck has the rounds for a selection: six for the pair of masks, and enough for
the queries. -/
theorem rounds_of_mem {r : Relation} {selection : Relation.Selection}
    (h : selection ∈ r.selections) :
    6 ≤ r.gateRounds ∧ selection.rows.length ≤ 2 ^ (r.gateRounds - 6) := by
  have hmem : 6 + arity selection.rows.length
      ∈ r.selections.toList.map fun s => 6 + arity s.rows.length :=
    List.mem_map.mpr ⟨selection, Array.mem_toList_iff.mpr h, rfl⟩
  have hle : 6 + arity selection.rows.length ≤ r.gateRounds :=
    le_trans ((le_foldl_max _ 0).2 _ hmem) (le_max_right _ _)
  have hsize : selection.rows.length ≤ 2 ^ arity selection.rows.length := by
    have := Nat.lt_size_self (selection.rows.length - 1)
    unfold arity
    omega
  exact ⟨by omega, le_trans hsize (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- A compiled circuit that `Relation.parse` returns has its indices in range. -/
theorem inRange_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : r.inRange = true := by
  unfold Relation.parse at h
  cases hread : Relation.read bytes with
  | error message =>
    rw [hread] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok relation =>
    rw [hread] at h
    by_cases hrange : relation.inRange = true
    · by_cases hbytes : relation.encode = bytes
      · have hr : relation = r := by
          simpa [bind, Except.bind, hrange, hbytes, pure, Except.pure] using h
        rw [← hr]
        exact hrange
      · exact absurd h
          (by simp [bind, Except.bind, hrange, hbytes, throw, throwThe, MonadExceptOf.throw])
    · exact absurd h
        (by simp [bind, Except.bind, hrange, throw, throwThe, MonadExceptOf.throw])

/-- What `Relation.parse` checks of a selection: the slots of its queries are slots of the
relation, and the two equations of each query are equations of the relation. -/
theorem of_inRange {r : Relation} (h : r.inRange = true) {selection : Relation.Selection}
    (hselection : selection ∈ r.selections) :
    SlotsBelow selection r.slots.size ∧ EquationsBelow selection r.equations.size := by
  unfold Relation.inRange at h
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true,
    decide_eq_true_eq] at h
  have hrows := h.2 selection hselection
  refine ⟨fun row hrow slot hslot => ?_, fun row hrow => (hrows row hrow).1⟩
  have hall := (hrows row hrow).2 (some slot) hslot
  simpa using hall

end PQZcash.Hinoki.Pallas.Lookup

module

public import PQZcash.Hinoki.Soundness.ProductTree.Leaves

@[expose] public section

/-!
# The product tree: the weights of `Bitz.claim`

`Bitz.claim` turns what the product tree leaves, a claim about the leaves at a point, into a
claim about the bits of the committed message: a target, and a weight for each bit of the
witness and of the pads. It does so with loops, over the leaves of the trees and over the pads.
This file says what the loops compute.

* `claim_eq`: the loops are folds.
* `padsValue_foldl_treeStep`: a leaf of a tree is a constant or is linear in a bit of the pads,
  so it adds to the target or to the weight of its bit. For the bits of a committed message,
  the target and the weights of the pads then have the value that they had, plus the value of
  each leaf plus one, with the weights of its lane and its row.
* `termsWeight_padTerms`: the terms of the claim give a bit of the witness the weight that the
  tables of the witness give it, and a bit of the pads the weight that the leaves give it. The
  tables of the witness give the bits of the pads weights too, which the claim takes away.
* `holds_claim_iff`: the claim holds of a committed message (`Holds`) exactly if what
  `Bitz.tree` leaves has the value 1, plus what the leaves of the witness add (`witnessSum`),
  plus what the leaves of the trees add (`treesSum`).

The last takes two hypotheses: the pads lie in the grid, and every leaf of a tree that is linear
in a bit is linear in a bit of the pads. That those sums are the extension of the leaves at the
tree's point is in `PQZcash/Hinoki/Soundness/ProductTree/Linear.lean`.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields

/-! ## The loops of `Bitz.claim` as folds -/

/-- The weights of the rows at the point that the tree leaves. -/
def rowWeights (grid : Grid) (t : TreeClaim) : Array F128 :=
  eqTable (· * ·) (t.point.toList.drop (grid.logColumns + 2))

/-- The weight of a lane of a block at the point that the tree leaves, for the number of the
lane in the two blocks. -/
def scaleOf (grid : Grid) (t : TreeClaim) (lane : ℕ) : F128 :=
  (#[1 + t.branch, t.branch] : Array F128).getD (lane / (grid.columns * 4)) 0
    * (eqTable (· * ·) (t.point.toList.take (grid.logColumns + 2))).getD
      (lane % (grid.columns * 4)) 0

/-- **The state of the loop over the leaves of a tree**: the target, the weights of the pads,
and the row of the leaf. -/
structure LeafState where
  /-- The target. -/
  target : F128
  /-- The weights of the pads. -/
  padding : Array F128
  /-- The row of the leaf. -/
  row : ℕ

/-- The body of the loop over the leaves of a tree, on the target, the weights of the pads and
the row of the leaf: a leaf that is linear in a bit adds to the weight of its bit, and a
constant leaf adds to the target. -/
def leafStep (firstBit : ℕ) (scale : F128) (rows : Array F128) (st : LeafState)
    (factor : Factor) : LeafState :=
  match factor.bit with
  | some bit =>
    if factor.coefficient ≠ 0 then
      { target := st.target,
        padding := st.padding.modify (bit - firstBit)
          (· + scale * rows.getD st.row 0 * factor.coefficient),
        row := st.row + 1 }
    else { target := st.target, padding := st.padding, row := st.row + 1 }
  | none =>
    if factor.coefficient ≠ 1 then
      { target := st.target + scale * rows.getD st.row 0 * (factor.coefficient + 1),
        padding := st.padding, row := st.row + 1 }
    else { target := st.target, padding := st.padding, row := st.row + 1 }

/-- The body of the loop over the trees, on the target and the weights of the pads. -/
def treeStep (layout : BitzLayout) (t : TreeClaim) (st : F128 × Array F128) (tree : Tree) :
    F128 × Array F128 :=
  ((tree.factors.toList.foldl
      (leafStep layout.firstBit (scaleOf layout.grid t tree.lane) (rowWeights layout.grid t))
      { target := st.1, padding := st.2, row := 0 }).target,
    (tree.factors.toList.foldl
      (leafStep layout.firstBit (scaleOf layout.grid t tree.lane) (rowWeights layout.grid t))
      { target := st.1, padding := st.2, row := 0 }).padding)

/-- The target and the weights of the pads after the leaves of the trees. -/
def leavesState (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) (t : TreeClaim) :
    F128 × Array F128 :=
  (trees (· * ·) p layout x m).toList.foldl (treeStep layout t)
    (t.target, Array.replicate (layout.endWord * 128 - layout.firstBit) 0)

/-- **The weights of the rows of the witness** at the point that the tree leaves: for each
row, its weight at the point times the leaves of the two folds less one, each with the weight
of its fold's lanes in the first block. -/
def rowTable (p : Powers) (layout : BitzLayout) (x : Inputs) (t : TreeClaim) : Array F128 :=
  (Array.range layout.grid.rows).map fun row =>
    (eqTable (· * ·) (t.point.toList.drop (layout.grid.logColumns + 2))).getD row 0
      * ((eqTable (· * ·) ((t.point.toList.drop layout.grid.logColumns).take 2)).getD 0 0
            * (#[1 + t.branch, t.branch] : Array F128).getD 0 0
          * (p.word (· * ·) (x.rowsConstant.getD row 0) + 1)
        + (eqTable (· * ·) ((t.point.toList.drop layout.grid.logColumns).take 2)).getD 1 0
            * (#[1 + t.branch, t.branch] : Array F128).getD 0 0
          * (p.word (· * ·) (x.rowsRoot.getD row 0) + 1))

/-- **The weights of the columns of the witness** at the point that the tree leaves: the weight
of a column that the folds are over, and zero for another. -/
def columnTable (layout : BitzLayout) (t : TreeClaim) : Array F128 :=
  (eqTable (· * ·) (t.point.toList.take layout.grid.logColumns)).mapIdx fun column weight =>
    if column < layout.activeColumns then weight else 0

/-- The body of the loop that takes from the weight of each bit of the pads the weight that
the tables of the witness give it. -/
def correctStep (layout : BitzLayout) (rows columns : Array F128) (st : Array F128 × ℕ) :
    Array F128 × ℕ :=
  (st.1.modify st.2
    (· + rows.getD ((layout.firstBit + st.2) % layout.grid.rows) 0
      * columns.getD ((layout.firstBit + st.2) / layout.grid.rows) 0), st.2 + 1)

/-- **The state of the loop over the columns that the pads are in**: the terms, the column, the
first row of the pads in it, and the number of bits of the pads so far. -/
structure PadState where
  /-- The terms. -/
  terms : Array SumTerm
  /-- The column. -/
  column : ℕ
  /-- The first row of the pads in the column. -/
  row : ℕ
  /-- The number of bits of the pads so far. -/
  done : ℕ

/-- The body of the loop over the columns that the pads are in, on the terms, the column, the
first row of the pads in it, and the number of bits of the pads so far: a term for the weights
of the pads in the column, if bits are left. -/
def padStep (rows columns : ℕ) (padding : Array F128) (st : PadState) : PadState :=
  if st.done < padding.size then
    { terms := st.terms.push
        { rows := Array.replicate st.row (0 : F128)
            ++ padding.extract st.done (st.done + min (rows - st.row) (padding.size - st.done))
            ++ Array.replicate (rows - st.row - min (rows - st.row) (padding.size - st.done)) 0
          columns := (Array.replicate columns (0 : F128)).set! st.column 1 },
      column := st.column + 1, row := 0,
      done := st.done + min (rows - st.row) (padding.size - st.done) }
  else st

/-- The weights of the pads: after the leaves of the trees, less what the tables of the witness
give each bit. -/
def padWeights (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) (t : TreeClaim) :
    Array F128 :=
  ((correctStep layout (rowTable p layout x t) (columnTable layout t))^[
      (leavesState p layout x m t).2.size] ((leavesState p layout x m t).2, 0)).1

/-- The terms of the claim: the tables of the witness, and a term for each column that the
pads are in. -/
def padTerms (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) (t : TreeClaim) :
    Array SumTerm :=
  ((padStep layout.grid.rows layout.grid.columns (padWeights p layout x m t))^[
      layout.grid.columns]
    { terms := #[{ rows := rowTable p layout x t, columns := columnTable layout t }],
      column := layout.firstBit / layout.grid.rows, row := layout.firstBit % layout.grid.rows,
      done := 0 }).terms

/-- **The loops of `Bitz.claim` are folds.** -/
theorem claim_eq (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) :
    claim (· * ·) p layout x m
      = { target := (leavesState p layout x m
            (tree (· * ·) layout.grid (root (· * ·) p layout m) m)).1 + 1
          terms := padTerms p layout x m (tree (· * ·) layout.grid (root (· * ·) p layout m) m)
          maskWeights := (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights } := by
  unfold claim padTerms padWeights leavesState
  simp only [Id.run]
  generalize tree (· * ·) layout.grid (root (· * ·) p layout m) m = t
  generalize trees (· * ·) p layout x m = ts
  rw [← Array.forIn_toList, forIn_eq_foldl (g := treeStep layout t)]
  · simp only [pure_bind]
    rw [forIn_range_eq_iterate
      (g := correctStep layout (rowTable p layout x t) (columnTable layout t))]
    · simp only [pure_bind]
      rw [forIn_range_image_eq_iterate
        (fun st : PadState => (st.terms, st.column, st.row, st.done)) _ ⟨_, _, _, _⟩ _
        (padStep layout.grid.rows layout.grid.columns
          ((correctStep layout (rowTable p layout x t) (columnTable layout t))^[
            (ts.toList.foldl (treeStep layout t)
              (t.target, Array.replicate (layout.endWord * 128 - layout.firstBit) 0)).2.size]
            ((ts.toList.foldl (treeStep layout t)
              (t.target, Array.replicate (layout.endWord * 128 - layout.firstBit) 0)).2, 0)).1)]
      · rfl
      · intro _ st
        unfold padStep
        split <;> rfl
    · intro _ _
      rfl
  · intro tree st
    rw [← Array.forIn_toList, forIn_image_eq_foldl
      (fun st : LeafState => (st.target, st.padding, st.row)) _ ⟨_, _, _⟩ _
      (leafStep layout.firstBit (scaleOf layout.grid t tree.lane) (rowWeights layout.grid t))]
    · rfl
    · intro factor st
      unfold leafStep
      cases factor.bit <;> (simp only []; split <;> rfl)

/-! ## The leaves of the trees -/

/-- A bit of the committed message as a field element: 1 if it is set, and 0 if not. -/
def bitValue (bit : ℕ → Bool) (address : ℕ) : F128 := if bit address then 1 else 0

/-- **The value of a target and of the weights of the pads**, for the bits of a committed
message: the target, plus the weights of the bits of the pads that are set. -/
def padsValue (firstBit : ℕ) (bit : ℕ → Bool) (st : F128 × Array F128) : F128 :=
  st.1 + ∑ offset ∈ Finset.range st.2.size, st.2.getD offset 0 * bitValue bit (firstBit + offset)

/-- A leaf adds its value plus one, times its weight, if its bit is a bit of the pads. -/
theorem padsValue_leafStep (firstBit : ℕ) (scale : F128) (rows : Array F128) (bit : ℕ → Bool)
    (st : LeafState) (factor : Factor)
    (hpad : ∀ b, factor.bit = some b → firstBit ≤ b ∧ b - firstBit < st.padding.size) :
    (leafStep firstBit scale rows st factor).padding.size = st.padding.size
      ∧ (leafStep firstBit scale rows st factor).row = st.row + 1
      ∧ padsValue firstBit bit ((leafStep firstBit scale rows st factor).target,
          (leafStep firstBit scale rows st factor).padding)
        = padsValue firstBit bit (st.target, st.padding)
          + scale * rows.getD st.row 0 * (factor.value bit + 1) := by
  obtain ⟨target, padding, row⟩ := st
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  unfold leafStep Factor.value
  cases hbit : factor.bit with
  | none =>
    simp only
    split
    · refine ⟨rfl, rfl, ?_⟩
      simp only [padsValue]
      ring
    · rename_i hone
      refine ⟨rfl, rfl, ?_⟩
      rw [not_not.mp hone]
      linear_combination (-(scale * rows.getD row 0)) * h2
  | some b =>
    obtain ⟨hle, hlt⟩ := hpad b hbit
    simp only
    split
    · refine ⟨Array.size_modify, rfl, ?_⟩
      simp only [padsValue]
      rw [Array.size_modify, RingSwitch.Gates.sum_modify padding hlt,
        show firstBit + (b - firstBit) = b by omega]
      unfold bitValue
      by_cases hb : bit b = true
      · simp only [hb, ↓reduceIte]
        linear_combination (-(scale * rows.getD row 0)) * h2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        linear_combination (-(scale * rows.getD row 0)) * h2
    · rename_i hzero
      refine ⟨rfl, rfl, ?_⟩
      rw [not_not.mp hzero]
      by_cases hb : bit b = true
      · simp only [hb, ↓reduceIte]
        linear_combination (-(scale * rows.getD row 0)) * h2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        linear_combination (-(scale * rows.getD row 0)) * h2

/-- The leaves of a list add their values plus one, each times the weight of its row. -/
theorem padsValue_foldl_leafStep (firstBit : ℕ) (scale : F128) (rows : Array F128)
    (bit : ℕ → Bool) :
    ∀ (factors : List Factor) (st : LeafState),
      (∀ factor ∈ factors, ∀ b, factor.bit = some b →
        firstBit ≤ b ∧ b - firstBit < st.padding.size) →
      (factors.foldl (leafStep firstBit scale rows) st).padding.size = st.padding.size
        ∧ padsValue firstBit bit ((factors.foldl (leafStep firstBit scale rows) st).target,
            (factors.foldl (leafStep firstBit scale rows) st).padding)
          = padsValue firstBit bit (st.target, st.padding)
            + scale * ∑ j ∈ Finset.range factors.length,
              rows.getD (st.row + j) 0 * (((factors[j]?).map (·.value bit)).getD 1 + 1)
  | [], st, _ => by simp
  | factor :: rest, st, hpad => by
    obtain ⟨hsize, hrow, hvalue⟩ := padsValue_leafStep firstBit scale rows bit st factor
      (hpad factor List.mem_cons_self)
    obtain ⟨hsize', hvalue'⟩ := padsValue_foldl_leafStep firstBit scale rows bit rest
      (leafStep firstBit scale rows st factor) (fun f hf b hb => by
        rw [hsize]
        exact hpad f (List.mem_cons_of_mem _ hf) b hb)
    rw [List.foldl_cons]
    refine ⟨hsize'.trans hsize, ?_⟩
    rw [hvalue', hvalue, hrow, List.length_cons, Finset.sum_range_succ']
    have hnext : ∀ j, st.row + 1 + j = st.row + (j + 1) := fun j => by omega
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, Nat.add_zero, hnext]
    ring

/-- **What the leaves of a tree add**, before the weight of the tree's lane: for each leaf, the
weight of its row times its value plus one. -/
def treeSum (rows : Array F128) (bit : ℕ → Bool) (factors : Array Factor) : F128 :=
  ∑ j ∈ Finset.range factors.size, rows.getD j 0 * (factorAt factors bit j + 1)

/-- A tree adds what its leaves add, times the weight of its lane. -/
theorem padsValue_treeStep (layout : BitzLayout) (t : TreeClaim) (bit : ℕ → Bool)
    (st : F128 × Array F128) (tree : Tree)
    (hpad : ∀ factor ∈ tree.factors, ∀ b, factor.bit = some b →
      layout.firstBit ≤ b ∧ b - layout.firstBit < st.2.size) :
    (treeStep layout t st tree).2.size = st.2.size
      ∧ padsValue layout.firstBit bit (treeStep layout t st tree)
        = padsValue layout.firstBit bit st
          + scaleOf layout.grid t tree.lane
            * treeSum (rowWeights layout.grid t) bit tree.factors := by
  obtain ⟨hsize, hvalue⟩ := padsValue_foldl_leafStep layout.firstBit
    (scaleOf layout.grid t tree.lane) (rowWeights layout.grid t) bit tree.factors.toList
    { target := st.1, padding := st.2, row := 0 }
    (fun factor hmem => hpad factor (Array.mem_toList_iff.mp hmem))
  refine ⟨hsize, ?_⟩
  rw [treeStep, hvalue, treeSum, Array.length_toList]
  simp only [Nat.zero_add, factorAt, Array.getElem?_toList]

/-- The trees of a list add what their leaves add, each times the weight of its lane. -/
theorem padsValue_foldl_treeStep (layout : BitzLayout) (t : TreeClaim) (bit : ℕ → Bool) :
    ∀ (trees : List Tree) (st : F128 × Array F128),
      (∀ tree ∈ trees, ∀ factor ∈ tree.factors, ∀ b, factor.bit = some b →
        layout.firstBit ≤ b ∧ b - layout.firstBit < st.2.size) →
      (trees.foldl (treeStep layout t) st).2.size = st.2.size
        ∧ padsValue layout.firstBit bit (trees.foldl (treeStep layout t) st)
          = padsValue layout.firstBit bit st
            + (trees.map fun tree => scaleOf layout.grid t tree.lane
              * treeSum (rowWeights layout.grid t) bit tree.factors).sum
  | [], st, _ => by simp
  | tree :: rest, st, hpad => by
    obtain ⟨hsize, hvalue⟩ := padsValue_treeStep layout t bit st tree
      (hpad tree List.mem_cons_self)
    obtain ⟨hsize', hvalue'⟩ := padsValue_foldl_treeStep layout t bit rest
      (treeStep layout t st tree) (fun tr hmem factor hf b hb => by
        rw [hsize]
        exact hpad tr (List.mem_cons_of_mem _ hmem) factor hf b hb)
    rw [List.foldl_cons]
    refine ⟨hsize'.trans hsize, ?_⟩
    rw [hvalue', hvalue, List.map_cons, List.sum_cons, add_assoc]

/-! ## The weights of the pads -/

/-- Adding to an entry of a table of weights adds to that entry, if the table has it. -/
theorem getD_modify_add (weights : Array F128) (word : ℕ) (x : F128) (k : ℕ) :
    (weights.modify word (· + x)).getD k 0
      = weights.getD k 0 + if k = word ∧ k < weights.size then x else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : word = k
  · subst hk
    by_cases hlt : word < weights.size
    · simp [hlt]
    · simp [hlt]
  · have hne : ¬ k = word := fun h => hk h.symm
    simp [hk, hne]

/-- The loop that takes away the weights of the tables of the witness, after `n` steps: the
first `n` bits of the pads have the weight that the tables give them added. -/
theorem iterate_correctStep (layout : BitzLayout) (rows columns padding : Array F128) :
    ∀ n : ℕ,
      ((correctStep layout rows columns)^[n] (padding, 0)).2 = n
        ∧ ((correctStep layout rows columns)^[n] (padding, 0)).1.size = padding.size
        ∧ ∀ offset, ((correctStep layout rows columns)^[n] (padding, 0)).1.getD offset 0
            = padding.getD offset 0
              + if offset < n ∧ offset < padding.size then
                  rows.getD ((layout.firstBit + offset) % layout.grid.rows) 0
                    * columns.getD ((layout.firstBit + offset) / layout.grid.rows) 0
                else 0
  | 0 => by simp
  | n + 1 => by
    obtain ⟨hcount, hsize, hget⟩ := iterate_correctStep layout rows columns padding n
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [correctStep, hcount], by rw [correctStep, Array.size_modify, hsize],
      fun offset => ?_⟩
    rw [correctStep, getD_modify_add, hget, hcount, hsize]
    rcases Nat.lt_trichotomy offset n with h | h | h
    · have h1 : ¬ offset = n := by omega
      have h2 : offset < n + 1 := by omega
      simp only [h, h1, h2, true_and, false_and, ↓reduceIte, add_zero]
    · subst h
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte, add_zero, true_and, Nat.lt_succ_self]
    · have h1 : ¬ offset < n := by omega
      have h2 : ¬ offset = n := by omega
      have h3 : ¬ offset < n + 1 := by omega
      simp only [h1, h2, h3, false_and, ↓reduceIte, add_zero]

/-- **The weights of the pads** are those after the leaves of the trees, plus what the tables
of the witness give each bit of the pads. -/
theorem getD_padWeights (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (t : TreeClaim) :
    (padWeights p layout x m t).size = (leavesState p layout x m t).2.size
      ∧ ∀ offset, (padWeights p layout x m t).getD offset 0
        = (leavesState p layout x m t).2.getD offset 0
          + if offset < (leavesState p layout x m t).2.size then
              (rowTable p layout x t).getD ((layout.firstBit + offset) % layout.grid.rows) 0
                * (columnTable layout t).getD ((layout.firstBit + offset) / layout.grid.rows) 0
            else 0 := by
  obtain ⟨-, hsize, hget⟩ := iterate_correctStep layout (rowTable p layout x t)
    (columnTable layout t) (leavesState p layout x m t).2 (leavesState p layout x m t).2.size
  refine ⟨hsize, fun offset => ?_⟩
  simp only [padWeights, hget, and_self]

/-! ## The terms of the pads -/

/-- **The weight that terms give the bit at an address** of the witness grid, which has `rows`
rows: for each term, the weight of the bit's row times the weight of its column. -/
def termsWeight (terms : Array SumTerm) (rows address : ℕ) : F128 :=
  (terms.toList.map fun term =>
    term.rows.getD (address % rows) 0 * term.columns.getD (address / rows) 0).sum

/-- A term more adds its weight. -/
theorem termsWeight_push (terms : Array SumTerm) (term : SumTerm) (rows address : ℕ) :
    termsWeight (terms.push term) rows address
      = termsWeight terms rows address
        + term.rows.getD (address % rows) 0 * term.columns.getD (address / rows) 0 := by
  simp [termsWeight]

/-- The weights of the columns of a term of the pads: 1 for its column, and 0 for another. -/
theorem getD_unit (columns column j : ℕ) :
    ((Array.replicate columns (0 : F128)).set! column 1).getD j 0
      = if j = column ∧ column < columns then 1 else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.getElem?_replicate, Array.size_replicate]
  by_cases hj : column = j
  · subst hj
    by_cases hlt : column < columns
    · simp [hlt]
    · simp [hlt]
  · have hne : ¬ j = column := fun h => hj h.symm
    simp only [hj, hne, false_and, ↓reduceIte]
    split <;> rfl

/-- The weights of the rows of a term of the pads: the weights of `length` bits of the pads
from the bit `done` on, at the rows from `row` on, and 0 at every other row. -/
theorem getD_padRows (padding : Array F128) (row done length tail i : ℕ)
    (h : done + length ≤ padding.size) :
    (Array.replicate row (0 : F128) ++ padding.extract done (done + length)
        ++ Array.replicate tail 0).getD i 0
      = if row ≤ i ∧ i < row + length then padding.getD (done + (i - row)) 0 else 0 := by
  have hsize : (padding.extract done (done + length)).size = length := by
    rw [Array.size_extract]
    omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_append]
  simp only [Array.size_append, Array.size_replicate, hsize]
  by_cases hlow : i < row
  · have h1 : i < row + length := by omega
    have h2 : ¬ row ≤ i := by omega
    simp [hlow, h1, h2]
  · by_cases hmid : i < row + length
    · have h3 : i - row < min (done + length) padding.size - done := by omega
      have h4 : row ≤ i := by omega
      have h5 : done + (i - row) < padding.size := by omega
      simp [hlow, hmid, h4, h3, h5, Array.getD_eq_getD_getElem?]
    · simp only [hmid, and_false, ↓reduceIte]
      rw [← Array.getD_eq_getD_getElem?]
      exact RingSwitch.Gates.getD_replicate_zero _ _

/-- The terms, the column, the first row of the pads in it and the number of bits of the pads
so far, after `n` steps of the loop over the columns that the pads are in. -/
def padState (rows columns firstBit : ℕ) (padding : Array F128) (first : SumTerm) (n : ℕ) :
    PadState :=
  (padStep rows columns padding)^[n]
    { terms := #[first], column := firstBit / rows, row := firstBit % rows, done := 0 }

/-- **The loop over the columns that the pads are in**, after `n` steps. The terms give a bit
of the pads so far its weight more than the first term does, and no other bit more. And either
all the bits of the pads are done, or the next one is at the row and the column of the loop,
which is `n` columns on. -/
theorem padState_spec {rows columns firstBit : ℕ} (padding : Array F128) (first : SumTerm)
    (hrows : 0 < rows) (hgrid : firstBit + padding.size ≤ rows * columns) :
    ∀ n : ℕ,
      (padState rows columns firstBit padding first n).done ≤ padding.size
        ∧ (∀ a, a / rows < columns →
          termsWeight (padState rows columns firstBit padding first n).terms rows a
            = termsWeight #[first] rows a
              + if firstBit ≤ a
                    ∧ a < firstBit + (padState rows columns firstBit padding first n).done then
                  padding.getD (a - firstBit) 0
                else 0)
        ∧ ((padState rows columns firstBit padding first n).done = padding.size
          ∨ (firstBit + (padState rows columns firstBit padding first n).done
                = (padState rows columns firstBit padding first n).column * rows
                  + (padState rows columns firstBit padding first n).row
              ∧ (padState rows columns firstBit padding first n).row < rows
              ∧ firstBit / rows + n ≤ (padState rows columns firstBit padding first n).column))
  | 0 => by
    refine ⟨Nat.zero_le _, fun a _ => ?_, Or.inr ⟨?_, Nat.mod_lt _ hrows, le_refl _⟩⟩
    · have hnone : ¬ (firstBit ≤ a ∧ a < firstBit) := by omega
      simp only [padState, Function.iterate_zero, id, hnone, ↓reduceIte, add_zero]
    · simp only [padState, Function.iterate_zero, id, Nat.add_zero]
      exact (Nat.div_add_mod' firstBit rows).symm
  | n + 1 => by
    obtain ⟨hdone, hweight, hplace⟩ := padState_spec padding first hrows hgrid n
    have hsucc : padState rows columns firstBit padding first (n + 1)
        = padStep rows columns padding (padState rows columns firstBit padding first n) := by
      rw [padState, Function.iterate_succ_apply']
      rfl
    rw [hsucc]
    generalize padState rows columns firstBit padding first n = st at hdone hweight hplace ⊢
    obtain ⟨terms, column, row, done⟩ := st
    simp only at hdone hweight hplace
    by_cases hlt : done < padding.size
    · rcases hplace with hall | ⟨hat, hrow, hcolumn⟩
      · omega
      · have hlength : done + min (rows - row) (padding.size - done) ≤ padding.size := by omega
        have hinside : column < columns := by
          have hmul : rows * column < rows * columns := by
            rw [Nat.mul_comm rows column]
            omega
          exact Nat.lt_of_mul_lt_mul_left hmul
        simp only [padStep, hlt, ↓reduceIte]
        refine ⟨hlength, fun a ha => ?_, ?_⟩
        · rw [termsWeight_push, hweight a ha, getD_unit, getD_padRows _ _ _ _ _ _ hlength]
          have hdiv := Nat.div_add_mod' a rows
          have hmod := Nat.mod_lt a hrows
          by_cases hin : firstBit + done ≤ a
              ∧ a < firstBit + done + min (rows - row) (padding.size - done)
          · have hq : a / rows = column :=
              Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
            rw [hq] at hdiv
            have h1 : row ≤ a % rows
                ∧ a % rows < row + min (rows - row) (padding.size - done) := by omega
            have h2 : ¬ a < firstBit + done := by omega
            have h3 : firstBit ≤ a
                ∧ a < firstBit + (done + min (rows - row) (padding.size - done)) := by omega
            have h4 : done + (a % rows - row) = a - firstBit := by omega
            simp only [hq, hinside, h1, h2, h3, h4, and_self, and_false, ↓reduceIte, mul_one,
              add_zero]
          · have h1 : ¬ (a / rows = column ∧ column < columns)
                ∨ ¬ (row ≤ a % rows
                  ∧ a % rows < row + min (rows - row) (padding.size - done)) := by
              by_contra hcon
              push Not at hcon
              obtain ⟨⟨hq, -⟩, hr⟩ := hcon
              rw [hq] at hdiv
              exact hin (by omega)
            have h2 : (firstBit ≤ a
                  ∧ a < firstBit + (done + min (rows - row) (padding.size - done)))
                ↔ (firstBit ≤ a ∧ a < firstBit + done) := by omega
            rcases h1 with h1 | h1
            · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
            · simp only [h1, h2, ↓reduceIte, zero_mul, add_zero]
        · by_cases hlast : padding.size - done ≤ rows - row
          · left
            omega
          · right
            refine ⟨by rw [Nat.succ_mul]; omega, hrows, by omega⟩
    · simp only [padStep, hlt, ↓reduceIte]
      exact ⟨hdone, hweight, Or.inl (by omega)⟩

/-- The terms of the claim are those of the loop over the columns that the pads are in. -/
theorem padTerms_eq (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (t : TreeClaim) :
    padTerms p layout x m t
      = (padState layout.grid.rows layout.grid.columns layout.firstBit
          (padWeights p layout x m t)
          { rows := rowTable p layout x t, columns := columnTable layout t }
          layout.grid.columns).terms := rfl

/-- **The weight that the terms of the claim give a bit of the grid**: what the tables of the
witness give it, and for a bit of the pads its weight among the pads as well. -/
theorem termsWeight_padTerms (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (t : TreeClaim)
    (hgrid : layout.firstBit + (leavesState p layout x m t).2.size
      ≤ layout.grid.rows * layout.grid.columns)
    {a : ℕ} (ha : a / layout.grid.rows < layout.grid.columns) :
    termsWeight (padTerms p layout x m t) layout.grid.rows a
      = (rowTable p layout x t).getD (a % layout.grid.rows) 0
          * (columnTable layout t).getD (a / layout.grid.rows) 0
        + if layout.firstBit ≤ a
              ∧ a < layout.firstBit + (leavesState p layout x m t).2.size then
            (padWeights p layout x m t).getD (a - layout.firstBit) 0
          else 0 := by
  have hrows : 0 < layout.grid.rows := Nat.pos_of_ne_zero (by simp [Grid.rows])
  obtain ⟨hsize, -⟩ := getD_padWeights p layout x m t
  obtain ⟨hdone, hweight, hplace⟩ := padState_spec (padWeights p layout x m t)
    { rows := rowTable p layout x t, columns := columnTable layout t } hrows
    (firstBit := layout.firstBit) (columns := layout.grid.columns)
    (by rw [hsize]; exact hgrid) layout.grid.columns
  rw [padTerms_eq]
  generalize padState layout.grid.rows layout.grid.columns layout.firstBit
    (padWeights p layout x m t)
    { rows := rowTable p layout x t, columns := columnTable layout t }
    layout.grid.columns = st at hdone hweight hplace ⊢
  obtain ⟨terms, column, row, done⟩ := st
  simp only at hdone hweight hplace ⊢
  have hall : done = (leavesState p layout x m t).2.size := by
    rcases hplace with h | ⟨hat, hrow, hcolumn⟩
    · omega
    · have hmul : layout.grid.rows * layout.grid.columns ≤ column * layout.grid.rows := by
        rw [Nat.mul_comm layout.grid.rows]
        exact Nat.mul_le_mul_right _ (le_trans (Nat.le_add_left _ _) hcolumn)
      omega
  rw [hweight a ha, hall]
  simp [termsWeight]

/-! ## The claim, of a committed message -/

/-- The pads of a layout end after the witness. -/
theorem firstBit_le_endWord (layout : BitzLayout) : layout.firstBit ≤ layout.endWord * 128 := by
  unfold BitzLayout.endWord BitzLayout.quotientStart BitzLayout.pallasStart
    BitzLayout.roundStart BitzLayout.columnStart nextMultiple divCeil
  omega

/-- **What the leaves of the witness add**: for each bit of the witness that is set, the weight
that the tables of the witness give it. -/
def witnessSum (p : Powers) (layout : BitzLayout) (x : Inputs) (t : TreeClaim)
    (bit : ℕ → Bool) : F128 :=
  ∑ address ∈ Finset.range layout.firstBit,
    (rowTable p layout x t).getD (address % layout.grid.rows) 0
      * (columnTable layout t).getD (address / layout.grid.rows) 0 * bitValue bit address

/-- **What the leaves of the trees add**: for each tree, the weight of its lane times what its
leaves add. -/
def treesSum (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) (t : TreeClaim)
    (bit : ℕ → Bool) : F128 :=
  ((trees (· * ·) p layout x m).toList.map fun tree =>
    scaleOf layout.grid t tree.lane * treeSum (rowWeights layout.grid t) bit tree.factors).sum

/-- In characteristic two, what is added twice is not added. -/
theorem add_add_cancel (c l : F128) : c + (l + c) = l := by
  linear_combination c * (CharTwo.two_eq_zero : (2 : F128) = 0)

/-- **The claim of `Bitz.claim`, of a committed message.** The pads lie in the grid, and every
leaf of a tree that is linear in a bit is linear in a bit of the pads. Then the claim holds of
the committed message exactly if what `Bitz.tree` leaves has the value 1, plus what the leaves
of the witness add, plus what the leaves of the trees add. -/
theorem holds_claim_iff (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (bit : ℕ → Bool) (masks : ℕ → F128)
    (hgrid : layout.endWord * 128 ≤ layout.grid.rows * layout.grid.columns)
    (hpads : ∀ tree ∈ trees (· * ·) p layout x m, ∀ factor ∈ tree.factors, ∀ b,
      factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128) :
    Holds (claim (· * ·) p layout x m) layout.grid.rows (layout.endWord * 128) bit masks
      ↔ (tree (· * ·) layout.grid (root (· * ·) p layout m) m).target
          + ∑ word ∈ Finset.range
              (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights.size,
            (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights.getD word 0
              * masks word
        = 1 + witnessSum p layout x (tree (· * ·) layout.grid (root (· * ·) p layout m) m) bit
          + treesSum p layout x m (tree (· * ·) layout.grid (root (· * ·) p layout m) m)
            bit := by
  rw [claim_eq]
  generalize tree (· * ·) layout.grid (root (· * ·) p layout m) m = t
  have hfirst := firstBit_le_endWord layout
  obtain ⟨hsize, hvalue⟩ := padsValue_foldl_treeStep layout t bit
    (trees (· * ·) p layout x m).toList
    (t.target, Array.replicate (layout.endWord * 128 - layout.firstBit) 0)
    (fun tree hmem factor hf b hb => by
      have := hpads tree (Array.mem_toList_iff.mp hmem) factor hf b hb
      simp only [Array.size_replicate]
      omega)
  have hsize' : (leavesState p layout x m t).2.size
      = layout.endWord * 128 - layout.firstBit := by
    rw [leavesState, hsize, Array.size_replicate]
  have hvalue' : (leavesState p layout x m t).1
      + ∑ offset ∈ Finset.range (leavesState p layout x m t).2.size,
        (leavesState p layout x m t).2.getD offset 0 * bitValue bit (layout.firstBit + offset)
      = t.target + treesSum p layout x m t bit := by
    have hinit : padsValue layout.firstBit bit
        (t.target, Array.replicate (layout.endWord * 128 - layout.firstBit) 0) = t.target := by
      simp only [padsValue]
      rw [Finset.sum_eq_zero, add_zero]
      intro offset _
      rw [RingSwitch.Gates.getD_replicate_zero, zero_mul]
    rw [hinit] at hvalue
    exact hvalue
  obtain ⟨-, hpadGet⟩ := getD_padWeights p layout x m t
  have hinside : layout.firstBit + (leavesState p layout x m t).2.size
      ≤ layout.grid.rows * layout.grid.columns := by omega
  have hweights : ∑ address ∈ Finset.range (layout.endWord * 128),
        (if bit address then termsWeight (padTerms p layout x m t) layout.grid.rows address
          else 0)
      = witnessSum p layout x t bit
        + ∑ offset ∈ Finset.range (leavesState p layout x m t).2.size,
          (leavesState p layout x m t).2.getD offset 0
            * bitValue bit (layout.firstBit + offset) := by
    have hsplit : layout.endWord * 128
        = layout.firstBit + (leavesState p layout x m t).2.size := by omega
    rw [hsplit, Finset.sum_range_add, witnessSum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ?_)
      (Finset.sum_congr rfl fun o ho => ?_)
    · have ha' := Finset.mem_range.mp ha
      rw [termsWeight_padTerms p layout x m t hinside
        (Nat.div_lt_of_lt_mul (by omega))]
      have hno : ¬ layout.firstBit ≤ a := by omega
      by_cases hb : bit a = true
      · simp only [hno, false_and, ↓reduceIte, add_zero, bitValue, hb, mul_one]
      · simp only [bitValue, hb, Bool.false_eq_true, ↓reduceIte, mul_zero]
    · have ho' := Finset.mem_range.mp ho
      rw [termsWeight_padTerms p layout x m t hinside
        (Nat.div_lt_of_lt_mul (by omega)), hpadGet]
      have h1 : layout.firstBit ≤ layout.firstBit + o := by omega
      have h2 : layout.firstBit + o < layout.firstBit + (leavesState p layout x m t).2.size := by
        omega
      have h3 : layout.firstBit + o - layout.firstBit = o := by omega
      by_cases hb : bit (layout.firstBit + o) = true
      · simp only [h1, h2, h3, ho', and_self, ↓reduceIte, bitValue, hb, mul_one,
          add_add_cancel]
      · simp only [bitValue, hb, Bool.false_eq_true, ↓reduceIte, mul_zero]
  show (∑ address ∈ Finset.range (layout.endWord * 128),
        (if bit address then termsWeight (padTerms p layout x m t) layout.grid.rows address
          else 0))
      + ∑ word ∈ Finset.range t.maskWeights.size, t.maskWeights.getD word 0 * masks word
      = (leavesState p layout x m t).1 + 1 ↔ _
  rw [hweights]
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h
    linear_combination h - hvalue' + ((leavesState p layout x m t).1
      - witnessSum p layout x t bit - treesSum p layout x m t bit) * h2
  · intro h
    linear_combination h + hvalue' - ((leavesState p layout x m t).1
      - witnessSum p layout x t bit - treesSum p layout x m t bit) * h2

end PQZcash.Hinoki.Bitz.ProductTree

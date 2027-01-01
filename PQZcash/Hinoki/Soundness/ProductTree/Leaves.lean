module

public import PQZcash.Hinoki.Bitz.Congruence
public import PQZcash.Hinoki.Soundness.ProductTree.Root

@[expose] public section

/-!
# The product tree: the leaves of a committed message

The product tree of the BitZ reduction is over the leaves that
`PQZcash/Hinoki/Bitz/Claim.lean` computes for a committed message, laid out in lanes. With `c`
the number of coordinates of a column, there are `4 * 2 ^ c` lanes, in two blocks, and a lane of
a block has a leaf for each row. The leaf at lane `λ`, block `β` and row `k` is entry
`λ + 4 * 2 ^ c * (β + 2 * k)` of one table (`leafTable`):

* **The witness.** The lane `fold * 2 ^ c + column` of the first block, for `fold` 0 or 1 and a
  column that the folds are over, has the leaves of the witness's bits in that column
  (`witnessLeaf`): the image of the row's weight if the bit is set, and 1 if not. A bit of the
  pads has the leaf 1. They are the values of the leaves `witnessFactors`.
* **The folds.** The same lane of the second block has the leaves of the fold's mask
  (`foldFactors`, which are `Bitz.maskLeaves`).
* **The congruences.** The lane `2 * 2 ^ c + index` of the first block has the first leaves of
  the congruence `index` (`congruences`, which are `Bitz.fingerprints` and then
  `Bitz.fp64Congruences`), and the same lane of the second block has the leaves after those.
* Every other leaf is 1.

So the product of the leaves of a fold's lane is the product of the witness's leaves times the
product of the leaves of the fold's mask (`prod_leafTable_fold`), and the product of the leaves
of a congruence's lane is the product of the leaves of the congruence
(`prod_leafTable_congruence`).

`Holds` says what it means for the claim that the reduction leaves to hold of the committed
message.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields

/-! ## The claim, of a committed message -/

/-- **The weight that a claim gives the bit at an address** of the witness grid, which has
`rows` rows: for each term, the weight of the bit's row times the weight of its column. -/
def weight (claim : SumClaim) (rows address : ℕ) : F128 :=
  (claim.terms.toList.map fun term =>
    term.rows.getD (address % rows) 0 * term.columns.getD (address / rows) 0).sum

/-- **A claim holds of the committed message.** The message has `bits` bits of the witness and
of the pads, of which `bit` gives the values, and the words `masks` of the masks of the product
tree. The claim holds if the weights of the bits that are set, and the words of the masks with
their weights, sum to the claim's target. -/
def Holds (claim : SumClaim) (rows bits : ℕ) (bit : ℕ → Bool) (masks : ℕ → F128) : Prop :=
  (∑ address ∈ Finset.range bits, if bit address then weight claim rows address else 0)
      + ∑ word ∈ Finset.range claim.maskWeights.size, claim.maskWeights.getD word 0 * masks word
    = claim.target

/-! ## The leaves -/

/-- The value of leaf `k` of some leaves, and 1 past them. -/
def factorAt (factors : Array Factor) (bit : ℕ → Bool) (k : ℕ) : F128 :=
  ((factors[k]?).map (·.value bit)).getD 1

/-- The values of the entries of a list, with 1 past its end, multiply to the product of the
values. -/
theorem prod_getD_map (f : Factor → F128) :
    ∀ (l : List Factor) (n : ℕ), l.length ≤ n →
      ∏ k ∈ Finset.range n, ((l[k]?).map f).getD 1 = (l.map f).prod
  | [], n, _ => by simp
  | a :: l, 0, h => by simp at h
  | a :: l, n + 1, h => by
    rw [Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm,
      ← prod_getD_map f l n (by simpa using h)]
    simp

/-- The leaves of an array multiply to the product of their values, over as many places as the
array has or more. -/
theorem prod_factorAt (factors : Array Factor) (bit : ℕ → Bool) {n : ℕ} (h : factors.size ≤ n) :
    ∏ k ∈ Finset.range n, factorAt factors bit k = (factors.toList.map (·.value bit)).prod := by
  rw [← prod_getD_map (·.value bit) factors.toList n (by simpa using h)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [factorAt, Array.getElem?_toList]

/-- **A leaf of the witness**, for the fold 0 or 1, a column and a row: the image of the row's
weight for that fold if the bit of the row and the column is a bit of the witness that is set,
and 1 if not. A column that the folds are not over, and a bit of the pads, have the leaf 1. -/
def witnessLeaf (p : Powers) (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool)
    (fold column row : ℕ) : F128 :=
  if column < layout.activeColumns ∧ column * layout.grid.rows + row < layout.firstBit
      ∧ bit (column * layout.grid.rows + row) = true then
    p.word (· * ·) (if fold = 0 then x.rowsConstant.getD row 0 else x.rowsRoot.getD row 0)
  else 1

/-- **The leaves of the witness in the lane of the fold `index`**, as leaves: for each row, the
leaf of the bit of the row in the fold's column, which is the image of the row's weight if the
bit is set and 1 if not. From `firstBit` on the grid holds pads, and the leaf of such a row is
the constant 1. The fold `index` is over the column `index % activeColumns`, with the first
coordinate of the rows' weights for the first `activeColumns` folds and the second for the
rest. -/
def witnessFactors (p : Powers) (layout : BitzLayout) (x : Inputs) (index : ℕ) : Array Factor :=
  (Array.range layout.grid.rows).map fun row =>
    if index % layout.activeColumns * layout.grid.rows + row < layout.firstBit then
      Factor.ofBit (index % layout.activeColumns * layout.grid.rows + row)
        (p.word (· * ·)
          (if index / layout.activeColumns = 0 then x.rowsConstant.getD row 0
            else x.rowsRoot.getD row 0))
    else Factor.constant 1

/-- The product of the values of a function at the numbers below `n`. -/
theorem prod_map_range (g : ℕ → F128) :
    ∀ n : ℕ, ((List.range n).map g).prod = ∏ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by rw [List.prod_range_succ, Finset.prod_range_succ, prod_map_range g n]

/-- The leaves of the witness in the lane of a fold have the values of `witnessLeaf`. -/
theorem prod_witnessFactors (p : Powers) (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool)
    {index : ℕ} (hindex : index % layout.activeColumns < layout.activeColumns) :
    ((witnessFactors p layout x index).toList.map (·.value bit)).prod
      = ∏ row ∈ Finset.range layout.grid.rows,
        witnessLeaf p layout x bit (index / layout.activeColumns)
          (index % layout.activeColumns) row := by
  rw [witnessFactors, Array.toList_map, Array.toList_range, List.map_map, prod_map_range]
  refine Finset.prod_congr rfl fun row _ => ?_
  simp only [Function.comp_apply, witnessLeaf, hindex, true_and]
  by_cases haddress : index % layout.activeColumns * layout.grid.rows + row < layout.firstBit
  · simp only [haddress, ↓reduceIte, true_and]
    rw [Factor.value_ofBit]
  · simp only [haddress, ↓reduceIte, false_and]
    rfl

/-- **The leaves of the mask of the fold `index`**, as `Bitz.trees` has them. -/
def foldFactors (p : Powers) (layout : BitzLayout) (m : Messages) (index : ℕ) : Array Factor :=
  maskLeaves (· * ·) p 1 (layout.firstBit + 128 * index) layout.foldBits (m.folds.getD index 0)

/-- **The congruences**, as `Bitz.trees` lays them out: the three fingerprints of the Pallas
bridge, and the two congruences of the bit sumcheck's terminal. -/
def congruences (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) :
    Array (Array Factor) :=
  fingerprints (· * ·) p layout x m ++ fp64Congruences (· * ·) p layout x m

/-- **The leaves of the product tree**, for a committed message. Entry
`λ + 4 * 2 ^ c * (β + 2 * k)` is the leaf at the lane `λ`, the block `β` and the row `k`. -/
def leafTable (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) (bit : ℕ → Bool)
    (i : ℕ) : F128 :=
  let columns := layout.grid.columns
  let lane := i % (4 * columns)
  let row := i / (4 * columns) / 2
  if i / (4 * columns) % 2 = 0 then
    if lane < 2 * columns then witnessLeaf p layout x bit (lane / columns) (lane % columns) row
    else factorAt ((congruences p layout x m).getD (lane - 2 * columns) #[]) bit row
  else
    if lane < 2 * columns then
      if lane % columns < layout.activeColumns then
        factorAt (foldFactors p layout m
          (lane / columns * layout.activeColumns + lane % columns)) bit row
      else 1
    else
      factorAt ((congruences p layout x m).getD (lane - 2 * columns) #[]) bit
        (layout.grid.rows + row)

/-- The lane and the place in the lane of an entry of the table of leaves. -/
theorem lane_add_mul {width lane : ℕ} (h : lane < width) (k : ℕ) :
    (lane + width * k) % width = lane ∧ (lane + width * k) / width = k := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

/-- The fold and the column of a lane. -/
theorem fold_mul_add {columns column : ℕ} (h : column < columns) (fold : ℕ) :
    (fold * columns + column) / columns = fold ∧ (fold * columns + column) % columns = column := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- **The leaves of a fold's lane**: those of the witness in the first block, and those of the
fold's mask in the second. Their product is the product of the witness's leaves times the
product of the leaves of the mask, which are no more than a lane has rows. -/
theorem prod_leafTable_fold (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (bit : ℕ → Bool) {fold column : ℕ} (hfold : fold < 2)
    (hcolumn : column < layout.activeColumns)
    (hactive : layout.activeColumns ≤ layout.grid.columns)
    (hbits : layout.foldBits ≤ layout.grid.rows) :
    ∏ k ∈ Finset.range (2 * layout.grid.rows),
        leafTable p layout x m bit
          (fold * layout.grid.columns + column + 4 * layout.grid.columns * k)
      = (∏ row ∈ Finset.range layout.grid.rows, witnessLeaf p layout x bit fold column row)
        * ((foldFactors p layout m (fold * layout.activeColumns + column)).toList.map
          (·.value bit)).prod := by
  have hlt : column < layout.grid.columns := lt_of_lt_of_le hcolumn hactive
  have hlane : fold * layout.grid.columns + column < 2 * layout.grid.columns := by
    interval_cases fold <;> omega
  obtain ⟨hdiv, hmod⟩ := fold_mul_add hlt fold
  rw [prod_range_two_mul, Finset.prod_mul_distrib,
    ← prod_factorAt (foldFactors p layout m (fold * layout.activeColumns + column)) bit
      (by simpa [foldFactors, maskLeaves] using hbits)]
  congr 1
  · refine Finset.prod_congr rfl fun row _ => ?_
    obtain ⟨hl, hk⟩ := lane_add_mul (show fold * layout.grid.columns + column
      < 4 * layout.grid.columns by omega) (2 * row)
    simp only [leafTable, hl, hk, Nat.mul_mod_right, ↓reduceIte, hlane, hdiv, hmod]
    rw [Nat.mul_div_cancel_left row (by norm_num)]
  · refine Finset.prod_congr rfl fun row _ => ?_
    obtain ⟨hl, hk⟩ := lane_add_mul (show fold * layout.grid.columns + column
      < 4 * layout.grid.columns by omega) (2 * row + 1)
    have hodd : (2 * row + 1) % 2 = 1 := by omega
    have hhalf : (2 * row + 1) / 2 = row := by omega
    simp [leafTable, hl, hk, hodd, hhalf, hlane, hdiv, hmod, hcolumn]

/-- **The leaves of a congruence's lane**: the first leaves of the congruence in the first
block, and those after them in the second. Their product is the product of the leaves of the
congruence, which are no more than two lanes have rows. -/
theorem prod_leafTable_congruence (p : Powers) (layout : BitzLayout) (x : Inputs)
    (m : Messages) (bit : ℕ → Bool) {index : ℕ} (hindex : index < 2 * layout.grid.columns)
    (hsize : ((congruences p layout x m).getD index #[]).size ≤ 2 * layout.grid.rows) :
    ∏ k ∈ Finset.range (2 * layout.grid.rows),
        leafTable p layout x m bit
          (2 * layout.grid.columns + index + 4 * layout.grid.columns * k)
      = (((congruences p layout x m).getD index #[]).toList.map (·.value bit)).prod := by
  have hlane : ¬ 2 * layout.grid.columns + index < 2 * layout.grid.columns := by omega
  have hsub : 2 * layout.grid.columns + index - 2 * layout.grid.columns = index := by omega
  have hsplit : ∏ k ∈ Finset.range (2 * layout.grid.rows),
      factorAt ((congruences p layout x m).getD index #[]) bit k
      = (∏ row ∈ Finset.range layout.grid.rows,
          factorAt ((congruences p layout x m).getD index #[]) bit row)
        * ∏ row ∈ Finset.range layout.grid.rows,
          factorAt ((congruences p layout x m).getD index #[]) bit (layout.grid.rows + row) := by
    rw [Nat.two_mul, Finset.prod_range_add]
  rw [← prod_factorAt _ bit hsize, hsplit, prod_range_two_mul, Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun row _ => ?_
    obtain ⟨hl, hk⟩ := lane_add_mul (show 2 * layout.grid.columns + index
      < 4 * layout.grid.columns by omega) (2 * row)
    simp only [leafTable, hl, hk, Nat.mul_mod_right, ↓reduceIte, hlane, hsub]
    rw [Nat.mul_div_cancel_left row (by norm_num)]
  · refine Finset.prod_congr rfl fun row _ => ?_
    obtain ⟨hl, hk⟩ := lane_add_mul (show 2 * layout.grid.columns + index
      < 4 * layout.grid.columns by omega) (2 * row + 1)
    have hodd : (2 * row + 1) % 2 = 1 := by omega
    have hhalf : (2 * row + 1) / 2 = row := by omega
    simp [leafTable, hl, hk, hodd, hhalf, hlane, hsub]

/-- The verifier takes the product of the leaves of a fold's lane to be the image of the fold
that the prover sent masked. -/
theorem laneValue_fold (p : Powers) (layout : BitzLayout) (m : Messages) {fold column : ℕ}
    (hfold : fold < 2) (hcolumn : column < layout.activeColumns)
    (hactive : layout.activeColumns ≤ layout.grid.columns) :
    laneValue p layout m (fold * layout.grid.columns + column)
      = p.power (· * ·) (m.folds.getD (fold * layout.activeColumns + column) 0) := by
  obtain ⟨hdiv, hmod⟩ := fold_mul_add (lt_of_lt_of_le hcolumn hactive) fold
  simp [laneValue, hdiv, hmod, hfold, hcolumn]

/-- The verifier takes the product of the leaves of a congruence's lane to be 1. -/
theorem laneValue_congruence (p : Powers) (layout : BitzLayout) (m : Messages) (index : ℕ) :
    laneValue p layout m (2 * layout.grid.columns + index) = 1 := by
  have hpos : 0 < layout.grid.columns := Nat.pos_of_ne_zero (by simp [Grid.columns])
  have hdiv : ¬ (2 * layout.grid.columns + index) / layout.grid.columns < 2 := by
    rw [Nat.not_lt, Nat.le_div_iff_mul_le hpos]
    omega
  simp [laneValue, hdiv]

end PQZcash.Hinoki.Bitz.ProductTree

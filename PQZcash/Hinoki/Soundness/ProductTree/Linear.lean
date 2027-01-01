module

public import PQZcash.Hinoki.Soundness.ProductTree.Weights

@[expose] public section

/-!
# The product tree: the claim of `Bitz.claim` is the claim about the leaves

What `Bitz.tree` leaves is a claim about the leaves of the product tree at a point. This file
shows that `Bitz.claim` computes the same claim about the bits of the committed message.

* `extension_lanes`: the extension of a table of leaves at the tree's point is 1, plus for each
  lane its weight at the point times what its leaves add in the two blocks (`laneSum`): for
  each row, its weight times the leaf plus one.
* `trees_toList`: the trees of `Bitz.trees` are a tree for each fold and the trees of each
  congruence.
* `witness_lanes`, `fold_lanes`, `congruence_lanes`: the lanes of the leaves of a committed
  message (`leafTable`) add what the tables of the witness and the trees add in `Bitz.claim`.
* `extension_leafTable`: so the extension of the leaves at the tree's point is the value that
  `Bitz.claim` gives what the tree leaves (`holds_claim_iff` in
  `PQZcash/Hinoki/Soundness/ProductTree/Weights.lean`).

The hypotheses are about the shape: the tree's point has the coordinates of a lane and of a
row, there is a masked fold for each lane of a fold, and the leaves fit their lanes.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields RingSwitch.Gates

/-! ## Sums -/

/-- A sum over the indices below `width * count`, by the `count` blocks of `width` indices. -/
theorem sum_range_mul (g : ℕ → F128) (width : ℕ) :
    ∀ count : ℕ, ∑ i ∈ Finset.range (width * count), g i
      = ∑ j ∈ Finset.range count, ∑ lane ∈ Finset.range width, g (lane + width * j)
  | 0 => by simp
  | count + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul g width count, Finset.sum_range_succ]
    exact congrArg _ (Finset.sum_congr rfl fun lane _ => by rw [Nat.add_comm])

/-- A sum over the first indices is a sum over more, of the terms of the first. -/
theorem sum_range_of_le (g : ℕ → F128) {n more : ℕ} (hle : n ≤ more) :
    ∑ a ∈ Finset.range n, g a = ∑ a ∈ Finset.range more, if a < n then g a else 0 := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hfirst : ∑ a ∈ Finset.range n, (if a < n then g a else 0) = ∑ a ∈ Finset.range n, g a :=
    Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_range.mp ha)]
  have hrest : ∑ a ∈ Finset.range extra, (if n + a < n then g (n + a) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [ite_eq_right (by omega)]
  rw [Finset.sum_range_add, hfirst, hrest, add_zero]

/-! ## The extension of the leaves at the tree's point -/

/-- The extension of a table is 1 plus the extension of its entries plus one. -/
theorem extension_add_one (table : ℕ → F128) (ys : List F128) :
    extension table ys = 1 + extension (fun i => table i + 1) ys := by
  have h := extension_linear 1 1 table (fun _ => (1 : F128)) ys
  simp only [one_mul] at h
  rw [h, extension_one]
  linear_combination (-1 : F128) * (CharTwo.two_eq_zero : (2 : F128) = 0)

/-- The point that the tree leaves, the last coordinate first: the coordinates of a lane, the
coordinate between the two blocks, and the coordinates of a row. -/
theorem treePoint_eq (grid : Grid) (t : TreeClaim) :
    treePoint grid t
      = (t.point.toList.take (grid.logColumns + 2)
          ++ t.branch :: t.point.toList.drop (grid.logColumns + 2)).reverse := by
  simp [treePoint, revPoint]

/-- **The extension of a table at the point that the tree leaves**, as a sum over the rows and
the lanes: the entry of a lane, a block and a row has the weights of its lane and of its row at
the point, and `1 + branch` for the first block and `branch` for the second. -/
theorem extension_treePoint (table : ℕ → F128) (grid : Grid) (t : TreeClaim)
    (hpoint : t.point.size = grid.logColumns + 2 + grid.logRows) :
    extension table (treePoint grid t)
      = ∑ k ∈ Finset.range grid.rows, ∑ lane ∈ Finset.range (4 * grid.columns),
          (eqAt (t.point.toList.take (grid.logColumns + 2)) lane
              * ((1 + t.branch) * eqAt (t.point.toList.drop (grid.logColumns + 2)) k)
              * table (lane + 4 * grid.columns * (2 * k))
            + eqAt (t.point.toList.take (grid.logColumns + 2)) lane
              * (t.branch * eqAt (t.point.toList.drop (grid.logColumns + 2)) k)
              * table (lane + 4 * grid.columns * (2 * k + 1))) := by
  have htake : (t.point.toList.take (grid.logColumns + 2)).length = grid.logColumns + 2 := by
    rw [List.length_take, Array.length_toList]
    omega
  have hdrop : (t.point.toList.drop (grid.logColumns + 2)).length = grid.logRows := by
    rw [List.length_drop, Array.length_toList]
    omega
  have hwidth : 2 ^ (grid.logColumns + 2) = 4 * grid.columns := by
    rw [Grid.columns, pow_add]
    omega
  have hlength : 2 ^ (t.point.toList.take (grid.logColumns + 2)
      ++ t.branch :: t.point.toList.drop (grid.logColumns + 2)).length
      = 4 * grid.columns * (2 * grid.rows) := by
    rw [List.length_append, List.length_cons, htake, hdrop, pow_add, hwidth, pow_succ, Grid.rows]
    ring
  rw [treePoint_eq, extension_reverse, hlength, sum_range_mul, sum_range_two_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lane hlane => ?_
  have hlt := Finset.mem_range.mp hlane
  rw [eqAt_append, eqAt_append, htake, hwidth, (lane_add_mul hlt (2 * k)).1,
    (lane_add_mul hlt (2 * k)).2, (lane_add_mul hlt (2 * k + 1)).1,
    (lane_add_mul hlt (2 * k + 1)).2, eqAt_cons_even, eqAt_cons_odd]

/-- **What the leaves of a lane of a block add**, before the weight of the lane: for each row,
its weight at the tree's point times the value of its leaf plus one. -/
def laneSum (grid : Grid) (t : TreeClaim) (leaf : ℕ → F128) : F128 :=
  ∑ k ∈ Finset.range grid.rows,
    eqAt (t.point.toList.drop (grid.logColumns + 2)) k * (leaf k + 1)

/-- A lane of leaves that are all 1 adds nothing. -/
theorem laneSum_one (grid : Grid) (t : TreeClaim) : laneSum grid t (fun _ => 1) = 0 :=
  Finset.sum_eq_zero fun k _ => by rw [CharTwo.add_self_eq_zero, mul_zero]

/-- Lanes with the same leaves add the same. -/
theorem laneSum_congr (grid : Grid) (t : TreeClaim) {leaf other : ℕ → F128}
    (h : ∀ k < grid.rows, leaf k = other k) : laneSum grid t leaf = laneSum grid t other :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-- **The extension of a table of leaves at the point that the tree leaves**, lane by lane: 1,
plus for each lane its weight at the point times what its leaves add in the two blocks. -/
theorem extension_lanes (table : ℕ → F128) (grid : Grid) (t : TreeClaim)
    (hpoint : t.point.size = grid.logColumns + 2 + grid.logRows) :
    extension table (treePoint grid t)
      = 1 + ∑ lane ∈ Finset.range (4 * grid.columns),
        eqAt (t.point.toList.take (grid.logColumns + 2)) lane
          * ((1 + t.branch) * laneSum grid t (fun k => table (lane + 4 * grid.columns * (2 * k)))
            + t.branch
              * laneSum grid t (fun k => table (lane + 4 * grid.columns * (2 * k + 1)))) := by
  rw [extension_add_one, extension_treePoint _ grid t hpoint, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun lane _ => ?_)
  rw [laneSum, laneSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## The leaves in their lanes -/

/-- A leaf of the first block. -/
theorem leafTable_first (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (bit : ℕ → Bool) {lane : ℕ} (hlane : lane < 4 * layout.grid.columns) (k : ℕ) :
    leafTable p layout x m bit (lane + 4 * layout.grid.columns * (2 * k))
      = if lane < 2 * layout.grid.columns then
          witnessLeaf p layout x bit (lane / layout.grid.columns) (lane % layout.grid.columns) k
        else factorAt ((congruences p layout x m).getD (lane - 2 * layout.grid.columns) #[]) bit
          k := by
  obtain ⟨hl, hk⟩ := lane_add_mul hlane (2 * k)
  simp only [leafTable, hl, hk, Nat.mul_mod_right, ↓reduceIte]
  rw [Nat.mul_div_cancel_left k (by norm_num)]

/-- A leaf of the second block. -/
theorem leafTable_second (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (bit : ℕ → Bool) {lane : ℕ} (hlane : lane < 4 * layout.grid.columns) (k : ℕ) :
    leafTable p layout x m bit (lane + 4 * layout.grid.columns * (2 * k + 1))
      = if lane < 2 * layout.grid.columns then
          if lane % layout.grid.columns < layout.activeColumns then
            factorAt (foldFactors p layout m
              (lane / layout.grid.columns * layout.activeColumns + lane % layout.grid.columns))
              bit k
          else 1
        else factorAt ((congruences p layout x m).getD (lane - 2 * layout.grid.columns) #[]) bit
          (layout.grid.rows + k) := by
  obtain ⟨hl, hk⟩ := lane_add_mul hlane (2 * k + 1)
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  have hhalf : (2 * k + 1) / 2 = k := by omega
  simp [leafTable, hl, hk, hodd, hhalf]

/-! ## The trees -/

/-- A loop that adds a tree for each entry of a list, and counts the entries. -/
theorem foldl_push_toList {α : Type} (f : ℕ → α → Tree) :
    ∀ (l : List α) (acc : Array Tree) (i : ℕ),
      (l.foldl (fun (st : Array Tree × ℕ) a => (st.1.push (f st.2 a), st.2 + 1)) (acc, i)).1.toList
        = acc.toList ++ (l.zipIdx i).map fun ai => f ai.2 ai.1
  | [], acc, i => by simp
  | a :: l, acc, i => by
    rw [List.foldl_cons, foldl_push_toList f l, List.zipIdx_cons, List.map_cons, Array.toList_push,
      List.append_assoc, List.singleton_append]

/-- A loop that adds trees for each entry of a list, and counts the entries. -/
theorem foldl_append_toList {α : Type} (f : ℕ → α → Array Tree) :
    ∀ (l : List α) (acc : Array Tree) (i : ℕ),
      (l.foldl (fun (st : Array Tree × ℕ) a => (st.1 ++ f st.2 a, st.2 + 1)) (acc, i)).1.toList
        = acc.toList ++ (l.zipIdx i).flatMap fun ai => (f ai.2 ai.1).toList
  | [], acc, i => by simp
  | a :: l, acc, i => by
    rw [List.foldl_cons, foldl_append_toList f l, List.zipIdx_cons, List.flatMap_cons,
      Array.toList_append, List.append_assoc]

/-- **The trees of `Bitz.trees`**: a tree for each fold, and the trees of each congruence. -/
theorem trees_toList (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) :
    (trees (· * ·) p layout x m).toList
      = (m.folds.zipIdx.map fun ai =>
          ({ lane := layout.grid.columns * 4
                + (ai.2 / layout.activeColumns * layout.grid.columns
                  + ai.2 % layout.activeColumns)
             factors := maskLeaves (· * ·) p 1 (layout.firstBit + 128 * ai.2) layout.foldBits
               ai.1 } : Tree))
        ++ (congruences p layout x m).toList.zipIdx.flatMap fun ai =>
          (layOut layout.grid.rows (layout.grid.columns * 4)
            (2 * layout.grid.columns + ai.2) ai.1).toList := by
  unfold trees
  simp only [Id.run]
  rw [forIn_eq_foldl (g := fun (st : Array Tree × ℕ) masked =>
    (st.1.push
      { lane := layout.grid.columns * 4
          + (st.2 / layout.activeColumns * layout.grid.columns + st.2 % layout.activeColumns)
        factors := maskLeaves (· * ·) p 1 (layout.firstBit + 128 * st.2) layout.foldBits
          masked }, st.2 + 1))]
  · simp only [pure_bind]
    rw [← Array.forIn_toList, forIn_eq_foldl (g := fun (st : Array Tree × ℕ) factors =>
      (st.1 ++ layOut layout.grid.rows (layout.grid.columns * 4)
        (2 * layout.grid.columns + st.2) factors, st.2 + 1))]
    · simp only [pure_bind]
      have hfirst := foldl_push_toList (fun index masked =>
        ({ lane := layout.grid.columns * 4
              + (index / layout.activeColumns * layout.grid.columns
                + index % layout.activeColumns)
           factors := maskLeaves (· * ·) p 1 (layout.firstBit + 128 * index) layout.foldBits
             masked } : Tree)) m.folds #[] 0
      have hsecond := foldl_append_toList (fun index factors =>
        layOut layout.grid.rows (layout.grid.columns * 4) (2 * layout.grid.columns + index)
          factors)
      refine (hsecond _ _ 0).trans ?_
      rw [hfirst]
      rfl
    · intro _ _
      rfl
  · intro _ _
    rfl

/-- The sum over the entries of a list with their places is the sum over the places. -/
theorem sum_map_zipIdx {α : Type} (d : α) (g : α × ℕ → F128) :
    ∀ (l : List α) (i : ℕ),
      ((l.zipIdx i).map g).sum = ∑ j ∈ Finset.range l.length, g (l.getD j d, i + j)
  | [], i => by simp
  | a :: l, i => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_map_zipIdx d g l (i + 1),
      List.length_cons, Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
    rw [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 j]

/-- The sum over the trees of lists is the sum of the sums over each list. -/
theorem sum_map_flatMap {α : Type} (g : Tree → F128) (f : α → List Tree) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap g f l,
      List.map_cons, List.sum_cons]

/-- **What the leaves of the trees add**: for each fold what its tree adds, and for each
congruence what its trees add. -/
theorem treesSum_eq (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (t : TreeClaim) (bit : ℕ → Bool) :
    treesSum p layout x m t bit
      = ∑ index ∈ Finset.range m.folds.length,
          scaleOf layout.grid t (layout.grid.columns * 4
              + (index / layout.activeColumns * layout.grid.columns
                + index % layout.activeColumns))
            * treeSum (rowWeights layout.grid t) bit (foldFactors p layout m index)
        + ∑ index ∈ Finset.range (congruences p layout x m).size,
          ((layOut layout.grid.rows (layout.grid.columns * 4) (2 * layout.grid.columns + index)
              ((congruences p layout x m).getD index #[])).toList.map fun tree =>
            scaleOf layout.grid t tree.lane
              * treeSum (rowWeights layout.grid t) bit tree.factors).sum := by
  rw [treesSum, trees_toList, List.map_append, List.sum_append, List.map_map, sum_map_flatMap,
    sum_map_zipIdx 0, sum_map_zipIdx #[], Array.length_toList]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · simp only [Function.comp_apply, Nat.zero_add]
    rfl
  · simp only [Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]

/-! ## What a tree adds, by its lane -/

/-- The weight of a lane of the first block. -/
theorem scaleOf_first (grid : Grid) (t : TreeClaim) {lane : ℕ} (h : lane < 4 * grid.columns) :
    scaleOf grid t lane
      = (1 + t.branch) * eqAt (t.point.toList.take (grid.logColumns + 2)) lane := by
  have hlt : lane < grid.columns * 4 := by omega
  rw [scaleOf, getD_eqTable, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  rfl

/-- The weight of a lane of the second block. -/
theorem scaleOf_second (grid : Grid) (t : TreeClaim) {lane : ℕ} (h : lane < 4 * grid.columns) :
    scaleOf grid t (grid.columns * 4 + lane)
      = t.branch * eqAt (t.point.toList.take (grid.logColumns + 2)) lane := by
  have hlt : lane < grid.columns * 4 := by omega
  rw [scaleOf, getD_eqTable, Nat.add_div_left _ (by omega), Nat.div_eq_of_lt hlt,
    Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  rfl

/-- A leaf past the end of some leaves counts as 1. -/
theorem factorAt_of_le {factors : Array Factor} (bit : ℕ → Bool) {k : ℕ}
    (h : factors.size ≤ k) : factorAt factors bit k = 1 := by
  rw [factorAt, Array.getElem?_eq_none h]
  rfl

/-- The first leaves of some leaves. -/
theorem factorAt_extract_zero (factors : Array Factor) (bit : ℕ → Bool) {rows k : ℕ}
    (hk : k < rows) : factorAt (factors.extract 0 rows) bit k = factorAt factors bit k := by
  rw [factorAt, factorAt, Array.getElem?_extract]
  by_cases h : k < factors.size
  · have hlt : k < min rows factors.size - 0 := by omega
    simp only [hlt, ↓reduceIte, Nat.zero_add]
  · have hlt : ¬ k < min rows factors.size - 0 := by omega
    simp only [hlt, ↓reduceIte, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- The leaves after the first of some leaves. -/
theorem factorAt_extract (factors : Array Factor) (bit : ℕ → Bool) (rows k : ℕ) :
    factorAt (factors.extract rows factors.size) bit k = factorAt factors bit (rows + k) := by
  rw [factorAt, factorAt, Array.getElem?_extract, Nat.min_self]
  by_cases h : rows + k < factors.size
  · have hlt : k < factors.size - rows := by omega
    simp only [hlt, ↓reduceIte]
  · have hlt : ¬ k < factors.size - rows := by omega
    simp only [hlt, ↓reduceIte, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- What the leaves of a tree add is what a lane with those leaves adds, if a lane has a row
for each. -/
theorem treeSum_eq_laneSum (grid : Grid) (t : TreeClaim) (bit : ℕ → Bool)
    {factors : Array Factor} (h : factors.size ≤ grid.rows) :
    treeSum (rowWeights grid t) bit factors = laneSum grid t (factorAt factors bit) := by
  rw [treeSum, laneSum, sum_range_of_le _ h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rowWeights, getD_eqTable]
  split
  · rfl
  · rename_i hj
    rw [factorAt_of_le bit (Nat.le_of_not_lt hj), CharTwo.add_self_eq_zero, mul_zero]

/-- **What the tree of a fold adds**: the weight of the fold's lane in the second block, times
what the leaves of the fold's mask add. -/
theorem foldTree_sum (p : Powers) (layout : BitzLayout) (m : Messages) (t : TreeClaim)
    (bit : ℕ → Bool) {fold column : ℕ} (hfold : fold < 2)
    (hcolumn : column < layout.activeColumns)
    (hactive : layout.activeColumns ≤ layout.grid.columns)
    (hbits : layout.foldBits ≤ layout.grid.rows) :
    scaleOf layout.grid t (layout.grid.columns * 4
          + ((column + layout.activeColumns * fold) / layout.activeColumns * layout.grid.columns
            + (column + layout.activeColumns * fold) % layout.activeColumns))
        * treeSum (rowWeights layout.grid t) bit
          (foldFactors p layout m (column + layout.activeColumns * fold))
      = eqAt (t.point.toList.take (layout.grid.logColumns + 2))
          (column + layout.grid.columns * fold)
        * (t.branch * laneSum layout.grid t
          (factorAt (foldFactors p layout m (fold * layout.activeColumns + column)) bit)) := by
  obtain ⟨hmod, hdiv⟩ := lane_add_mul hcolumn fold
  have hlane : column + layout.grid.columns * fold < 4 * layout.grid.columns := by
    interval_cases fold <;> omega
  rw [hdiv, hmod, show fold * layout.grid.columns + column
      = column + layout.grid.columns * fold by ring, scaleOf_second _ _ hlane,
    treeSum_eq_laneSum _ _ _ (by simpa [foldFactors, maskLeaves] using hbits),
    show column + layout.activeColumns * fold = fold * layout.activeColumns + column by ring]
  ring

/-- **What the trees of a congruence add**: the weight of the congruence's lane, times what its
first leaves add in the first block and what the leaves after them add in the second. -/
theorem layOut_sum (layout : BitzLayout) (t : TreeClaim) (bit : ℕ → Bool) {index : ℕ}
    (hindex : index < 2 * layout.grid.columns) (factors : Array Factor)
    (hsize : factors.size ≤ 2 * layout.grid.rows) :
    ((layOut layout.grid.rows (layout.grid.columns * 4) (2 * layout.grid.columns + index)
        factors).toList.map fun tree =>
      scaleOf layout.grid t tree.lane
        * treeSum (rowWeights layout.grid t) bit tree.factors).sum
      = eqAt (t.point.toList.take (layout.grid.logColumns + 2))
          (2 * layout.grid.columns + index)
        * ((1 + t.branch) * laneSum layout.grid t (fun k => factorAt factors bit k)
          + t.branch * laneSum layout.grid t
            (fun k => factorAt factors bit (layout.grid.rows + k))) := by
  have hlane : 2 * layout.grid.columns + index < 4 * layout.grid.columns := by omega
  have hhead : scaleOf layout.grid t (2 * layout.grid.columns + index)
        * treeSum (rowWeights layout.grid t) bit (factors.extract 0 layout.grid.rows)
      = eqAt (t.point.toList.take (layout.grid.logColumns + 2))
          (2 * layout.grid.columns + index)
        * ((1 + t.branch) * laneSum layout.grid t (fun k => factorAt factors bit k)) := by
    rw [scaleOf_first _ _ hlane,
      treeSum_eq_laneSum _ _ _ (by simp only [Array.size_extract]; omega),
      laneSum_congr layout.grid t (leaf := factorAt (factors.extract 0 layout.grid.rows) bit)
        (other := fun k => factorAt factors bit k)
        (fun k hk => factorAt_extract_zero factors bit hk)]
    ring
  unfold layOut
  split
  · have htail : scaleOf layout.grid t
          (layout.grid.columns * 4 + (2 * layout.grid.columns + index))
          * treeSum (rowWeights layout.grid t) bit
            (factors.extract layout.grid.rows factors.size)
        = eqAt (t.point.toList.take (layout.grid.logColumns + 2))
            (2 * layout.grid.columns + index)
          * (t.branch * laneSum layout.grid t
            (fun k => factorAt factors bit (layout.grid.rows + k))) := by
      rw [scaleOf_second _ _ hlane,
        treeSum_eq_laneSum _ _ _ (by simp only [Array.size_extract]; omega),
        laneSum_congr layout.grid t
          (leaf := factorAt (factors.extract layout.grid.rows factors.size) bit)
          (other := fun k => factorAt factors bit (layout.grid.rows + k))
          (fun k _ => factorAt_extract factors bit layout.grid.rows k)]
      ring
    simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [htail, hhead]
    ring
  · rename_i hshort
    have hones : laneSum layout.grid t (fun k => factorAt factors bit (layout.grid.rows + k))
        = 0 := by
      rw [laneSum_congr layout.grid t (other := fun _ => 1)
        (fun k _ => factorAt_of_le bit (by omega)), laneSum_one]
    simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [hhead, hones]
    simp

/-! ## The lanes of the folds -/

/-- **The lanes of the folds in the second block** add what the trees of the folds add. -/
theorem fold_lanes (p : Powers) (layout : BitzLayout) (m : Messages) (t : TreeClaim)
    (bit : ℕ → Bool) (hfolds : m.folds.length = layout.activeColumns * 2)
    (hactive : layout.activeColumns ≤ layout.grid.columns)
    (hbits : layout.foldBits ≤ layout.grid.rows) :
    ∑ lane ∈ Finset.range (2 * layout.grid.columns),
        eqAt (t.point.toList.take (layout.grid.logColumns + 2)) lane
          * (t.branch * laneSum layout.grid t (fun k =>
            if lane % layout.grid.columns < layout.activeColumns then
              factorAt (foldFactors p layout m
                (lane / layout.grid.columns * layout.activeColumns
                  + lane % layout.grid.columns)) bit k
            else 1))
      = ∑ index ∈ Finset.range m.folds.length,
          scaleOf layout.grid t (layout.grid.columns * 4
              + (index / layout.activeColumns * layout.grid.columns
                + index % layout.activeColumns))
            * treeSum (rowWeights layout.grid t) bit (foldFactors p layout m index) := by
  rw [hfolds, sum_range_mul _ layout.activeColumns 2,
    show 2 * layout.grid.columns = layout.grid.columns * 2 by ring,
    sum_range_mul _ layout.grid.columns 2]
  refine Finset.sum_congr rfl fun fold hfold => ?_
  have hf := Finset.mem_range.mp hfold
  rw [sum_range_of_le _ hactive]
  refine Finset.sum_congr rfl fun column hcolumn => ?_
  have hc := Finset.mem_range.mp hcolumn
  rw [(lane_add_mul hc fold).1, (lane_add_mul hc fold).2]
  by_cases hlt : column < layout.activeColumns
  · simp only [hlt, ↓reduceIte]
    rw [foldTree_sum p layout m t bit hf hlt hactive hbits]
  · simp only [hlt, ↓reduceIte]
    rw [laneSum_one, mul_zero, mul_zero]

/-! ## The lanes of the congruences -/

/-- **The lanes of the congruences** add what the trees of the congruences add. -/
theorem congruence_lanes (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (t : TreeClaim) (bit : ℕ → Bool)
    (hlanes : (congruences p layout x m).size ≤ 2 * layout.grid.columns)
    (hleaves : ∀ factors ∈ congruences p layout x m, factors.size ≤ 2 * layout.grid.rows) :
    ∑ index ∈ Finset.range (2 * layout.grid.columns),
        eqAt (t.point.toList.take (layout.grid.logColumns + 2))
            (2 * layout.grid.columns + index)
          * ((1 + t.branch) * laneSum layout.grid t (fun k =>
              factorAt ((congruences p layout x m).getD index #[]) bit k)
            + t.branch * laneSum layout.grid t (fun k =>
              factorAt ((congruences p layout x m).getD index #[]) bit (layout.grid.rows + k)))
      = ∑ index ∈ Finset.range (congruences p layout x m).size,
          ((layOut layout.grid.rows (layout.grid.columns * 4) (2 * layout.grid.columns + index)
              ((congruences p layout x m).getD index #[])).toList.map fun tree =>
            scaleOf layout.grid t tree.lane
              * treeSum (rowWeights layout.grid t) bit tree.factors).sum := by
  rw [sum_range_of_le _ hlanes]
  refine Finset.sum_congr rfl fun index hindex => ?_
  have hi := Finset.mem_range.mp hindex
  by_cases hlt : index < (congruences p layout x m).size
  · simp only [hlt, ↓reduceIte]
    have hget : (congruences p layout x m).getD index #[] = (congruences p layout x m)[index] := by
      simp only [Array.getD, hlt, ↓reduceDIte]
      rfl
    rw [layOut_sum layout t bit hi _ (by rw [hget]; exact hleaves _ (Array.getElem_mem hlt))]
  · simp only [hlt, ↓reduceIte]
    have hempty : (congruences p layout x m).getD index #[] = #[] := by
      simp only [Array.getD, hlt, ↓reduceDIte]
    rw [hempty, laneSum_congr layout.grid t (other := fun _ => 1)
        (fun k _ => factorAt_of_le bit (Nat.zero_le _)),
      laneSum_congr layout.grid t (leaf := fun k => factorAt #[] bit (layout.grid.rows + k))
        (other := fun _ => 1) (fun k _ => factorAt_of_le bit (Nat.zero_le _)), laneSum_one]
    simp

/-! ## The lanes of the witness -/

/-- The weight of a lane of a fold and a column is the weight of the column times the weight of
the fold. -/
theorem eqAt_lane (grid : Grid) (t : TreeClaim) (hpoint : grid.logColumns + 2 ≤ t.point.size)
    {column : ℕ} (hcolumn : column < grid.columns) (fold : ℕ) :
    eqAt (t.point.toList.take (grid.logColumns + 2)) (column + grid.columns * fold)
      = eqAt (t.point.toList.take grid.logColumns) column
        * eqAt ((t.point.toList.drop grid.logColumns).take 2) fold := by
  have hlen : (t.point.toList.take grid.logColumns).length = grid.logColumns := by
    rw [List.length_take, Array.length_toList]
    omega
  have hC : 2 ^ grid.logColumns = grid.columns := rfl
  rw [List.take_add, eqAt_append, hlen, hC, (lane_add_mul hcolumn fold).1,
    (lane_add_mul hcolumn fold).2]

/-- The weight of a row of the witness. -/
theorem getD_rowTable (p : Powers) (layout : BitzLayout) (x : Inputs) (t : TreeClaim) {k : ℕ}
    (hk : k < layout.grid.rows) :
    (rowTable p layout x t).getD k 0
      = eqAt (t.point.toList.drop (layout.grid.logColumns + 2)) k
        * (eqAt ((t.point.toList.drop layout.grid.logColumns).take 2) 0 * (1 + t.branch)
              * (p.word (· * ·) (x.rowsConstant.getD k 0) + 1)
          + eqAt ((t.point.toList.drop layout.grid.logColumns).take 2) 1 * (1 + t.branch)
              * (p.word (· * ·) (x.rowsRoot.getD k 0) + 1)) := by
  simp only [rowTable, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hk,
    ↓reduceIte, Option.map_some, Option.getD_some]
  simp only [← Array.getD_eq_getD_getElem?, getD_eqTable]
  rfl

/-- The weight of a column of the witness. -/
theorem getD_columnTable (layout : BitzLayout) (t : TreeClaim) (column : ℕ) :
    (columnTable layout t).getD column 0
      = if column < layout.activeColumns then
          eqAt (t.point.toList.take layout.grid.logColumns) column
        else 0 := by
  rw [columnTable, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, ← getD_eqTable,
    Array.getD_eq_getD_getElem?]
  cases (eqTable (· * ·) (t.point.toList.take layout.grid.logColumns))[column]? <;> simp

/-- A leaf of the witness for the first fold, plus one. -/
theorem witnessLeaf_zero_add_one (p : Powers) (layout : BitzLayout) (x : Inputs)
    (bit : ℕ → Bool) (column row : ℕ) :
    witnessLeaf p layout x bit 0 column row + 1
      = if column < layout.activeColumns ∧ column * layout.grid.rows + row < layout.firstBit
            ∧ bit (column * layout.grid.rows + row) = true then
          p.word (· * ·) (x.rowsConstant.getD row 0) + 1
        else 0 := by
  rw [witnessLeaf]
  split
  · rfl
  · exact CharTwo.add_self_eq_zero 1

/-- A leaf of the witness for the second fold, plus one. -/
theorem witnessLeaf_one_add_one (p : Powers) (layout : BitzLayout) (x : Inputs)
    (bit : ℕ → Bool) (column row : ℕ) :
    witnessLeaf p layout x bit 1 column row + 1
      = if column < layout.activeColumns ∧ column * layout.grid.rows + row < layout.firstBit
            ∧ bit (column * layout.grid.rows + row) = true then
          p.word (· * ·) (x.rowsRoot.getD row 0) + 1
        else 0 := by
  rw [witnessLeaf]
  split
  · rfl
  · exact CharTwo.add_self_eq_zero 1

/-- **The lanes of the folds in the first block** add what the leaves of the witness add. -/
theorem witness_lanes (p : Powers) (layout : BitzLayout) (x : Inputs) (t : TreeClaim)
    (bit : ℕ → Bool) (hpoint : layout.grid.logColumns + 2 ≤ t.point.size)
    (hgrid : layout.firstBit ≤ layout.grid.rows * layout.grid.columns) :
    ∑ lane ∈ Finset.range (2 * layout.grid.columns),
        eqAt (t.point.toList.take (layout.grid.logColumns + 2)) lane
          * ((1 + t.branch) * laneSum layout.grid t (fun k =>
            witnessLeaf p layout x bit (lane / layout.grid.columns)
              (lane % layout.grid.columns) k))
      = witnessSum p layout x t bit := by
  rw [witnessSum, sum_range_of_le _ hgrid, sum_range_mul _ layout.grid.rows layout.grid.columns,
    show 2 * layout.grid.columns = layout.grid.columns * 2 by ring,
    sum_range_mul _ layout.grid.columns 2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun column hcolumn => ?_
  have hc := Finset.mem_range.mp hcolumn
  rw [Finset.sum_range_succ, Finset.sum_range_one, (lane_add_mul hc 0).1, (lane_add_mul hc 0).2,
    (lane_add_mul hc 1).1, (lane_add_mul hc 1).2, eqAt_lane _ _ hpoint hc 0,
    eqAt_lane _ _ hpoint hc 1, laneSum, laneSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hr := Finset.mem_range.mp hk
  rw [(lane_add_mul hr column).1, (lane_add_mul hr column).2, getD_rowTable p layout x t hr,
    getD_columnTable, witnessLeaf_zero_add_one, witnessLeaf_one_add_one,
    show column * layout.grid.rows + k = k + layout.grid.rows * column by ring]
  by_cases hcond : column < layout.activeColumns
      ∧ k + layout.grid.rows * column < layout.firstBit
      ∧ bit (k + layout.grid.rows * column) = true
  · obtain ⟨h1, h2, h3⟩ := hcond
    rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left h2, ite_eq_left h1,
      bitValue, ite_eq_left h3]
    ring
  · rw [ite_eq_right hcond, ite_eq_right hcond]
    by_cases h2 : k + layout.grid.rows * column < layout.firstBit
    · by_cases h1 : column < layout.activeColumns
      · have h3 : ¬ bit (k + layout.grid.rows * column) = true := fun h3 => hcond ⟨h1, h2, h3⟩
        rw [ite_eq_left h2, ite_eq_left h1, bitValue, ite_eq_right h3]
        ring
      · rw [ite_eq_left h2, ite_eq_right h1]
        ring
    · rw [ite_eq_right h2]
      ring

/-! ## The claim about the leaves -/

/-- **The extension of the leaves of a committed message at the point that the tree leaves** is
1, plus what the leaves of the witness add, plus what the leaves of the trees add: the value
that `Bitz.claim` gives what the tree leaves (`holds_claim_iff`). -/
theorem extension_leafTable (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (t : TreeClaim) (bit : ℕ → Bool)
    (hpoint : t.point.size = layout.grid.logColumns + 2 + layout.grid.logRows)
    (hfolds : m.folds.length = layout.activeColumns * 2)
    (hactive : layout.activeColumns ≤ layout.grid.columns)
    (hbits : layout.foldBits ≤ layout.grid.rows)
    (hlanes : (congruences p layout x m).size ≤ 2 * layout.grid.columns)
    (hleaves : ∀ factors ∈ congruences p layout x m, factors.size ≤ 2 * layout.grid.rows)
    (hgrid : layout.firstBit ≤ layout.grid.rows * layout.grid.columns) :
    extension (leafTable p layout x m bit) (treePoint layout.grid t)
      = 1 + witnessSum p layout x t bit + treesSum p layout x m t bit := by
  have hsplit : ∀ f : ℕ → F128, ∑ lane ∈ Finset.range (4 * layout.grid.columns), f lane
      = ∑ lane ∈ Finset.range (2 * layout.grid.columns), f lane
        + ∑ index ∈ Finset.range (2 * layout.grid.columns),
          f (2 * layout.grid.columns + index) := fun f => by
    rw [show 4 * layout.grid.columns = 2 * layout.grid.columns + 2 * layout.grid.columns by ring,
      Finset.sum_range_add]
  have hlow : ∀ lane ∈ Finset.range (2 * layout.grid.columns),
      eqAt (t.point.toList.take (layout.grid.logColumns + 2)) lane
          * ((1 + t.branch) * laneSum layout.grid t (fun k =>
              leafTable p layout x m bit (lane + 4 * layout.grid.columns * (2 * k)))
            + t.branch * laneSum layout.grid t (fun k =>
              leafTable p layout x m bit (lane + 4 * layout.grid.columns * (2 * k + 1))))
        = eqAt (t.point.toList.take (layout.grid.logColumns + 2)) lane
            * ((1 + t.branch) * laneSum layout.grid t (fun k =>
              witnessLeaf p layout x bit (lane / layout.grid.columns)
                (lane % layout.grid.columns) k))
          + eqAt (t.point.toList.take (layout.grid.logColumns + 2)) lane
            * (t.branch * laneSum layout.grid t (fun k =>
              if lane % layout.grid.columns < layout.activeColumns then
                factorAt (foldFactors p layout m
                  (lane / layout.grid.columns * layout.activeColumns
                    + lane % layout.grid.columns)) bit k
              else 1)) := by
    intro lane hlane
    have hlt := Finset.mem_range.mp hlane
    rw [laneSum_congr layout.grid t
        (fun k _ => leafTable_first p layout x m bit (by omega) k),
      laneSum_congr layout.grid t
        (fun k _ => leafTable_second p layout x m bit (by omega) k)]
    simp only [hlt, ↓reduceIte]
    ring
  have hhigh : ∀ index ∈ Finset.range (2 * layout.grid.columns),
      eqAt (t.point.toList.take (layout.grid.logColumns + 2))
            (2 * layout.grid.columns + index)
          * ((1 + t.branch) * laneSum layout.grid t (fun k =>
              leafTable p layout x m bit
                (2 * layout.grid.columns + index + 4 * layout.grid.columns * (2 * k)))
            + t.branch * laneSum layout.grid t (fun k =>
              leafTable p layout x m bit
                (2 * layout.grid.columns + index + 4 * layout.grid.columns * (2 * k + 1))))
        = eqAt (t.point.toList.take (layout.grid.logColumns + 2))
            (2 * layout.grid.columns + index)
          * ((1 + t.branch) * laneSum layout.grid t (fun k =>
              factorAt ((congruences p layout x m).getD index #[]) bit k)
            + t.branch * laneSum layout.grid t (fun k =>
              factorAt ((congruences p layout x m).getD index #[]) bit
                (layout.grid.rows + k))) := by
    intro index hindex
    have hlt := Finset.mem_range.mp hindex
    have hno : ¬ 2 * layout.grid.columns + index < 2 * layout.grid.columns := by omega
    rw [laneSum_congr layout.grid t
        (fun k _ => leafTable_first p layout x m bit (by omega) k),
      laneSum_congr layout.grid t
        (fun k _ => leafTable_second p layout x m bit (by omega) k)]
    simp only [hno, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [extension_lanes _ _ _ hpoint, hsplit, Finset.sum_congr rfl hlow,
    Finset.sum_congr rfl hhigh, Finset.sum_add_distrib,
    witness_lanes p layout x t bit (by omega) hgrid,
    fold_lanes p layout m t bit hfolds hactive hbits,
    congruence_lanes p layout x m t bit hlanes hleaves, treesSum_eq]
  ring

end PQZcash.Hinoki.Bitz.ProductTree

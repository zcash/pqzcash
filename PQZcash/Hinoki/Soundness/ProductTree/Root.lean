module

public import PQZcash.Hinoki.Soundness.BinaryGates.Equality
public import PQZcash.Hinoki.Soundness.ProductTree.Replay

@[expose] public section

/-!
# The product tree: the roots of the lanes, batched at the root point

The product tree of the BitZ reduction is a forest: a tree for each lane, over the leaves of
the lane in the two blocks and in every row. The verifier does not take a claim for each root.
It samples a root point, with a coordinate for each coordinate of a lane, and starts
`Bitz.tree` from one value (`Bitz.root`): the values that it takes the roots to be, each with
the weight of its lane at the root point.

* `point_sound`: if the extension of a table at a point is zero, then every entry of the table
  is zero, or a coordinate of the point is in its set (`pointSets`). The set of a coordinate is
  of the table and of the coordinates before it (`pointBad`), and it has at most one element
  (`ncard_pointBad_le`): the one value for which the table, with the earlier coordinates bound,
  goes from not zero to zero.
* `root_eq`: `Bitz.root` is the extension, at the root point, of the values that the verifier
  takes the roots to be (`laneValue`): the image of the announced fold for the lane of a fold,
  and 1 for every other lane.
* `forest_sound`: if what `Bitz.tree` leaves, started from `Bitz.root`, has the value of the
  extension of a table of leaves at the tree's point, then the product of the leaves of each
  lane is the value that the verifier takes it to be, or a challenge is in its set
  (`forestSets`): a coordinate of the root point, a challenge of a layer, or a challenge of the
  last block.

The weights of an equality table are those of `RingSwitch.Gates.eqAt`
(`PQZcash/Hinoki/Soundness/BinaryGates/Equality.lean`). The extension here takes its point with
the last coordinate first, so it is the sum with those weights at the point reversed
(`extension_reverse`).
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields

/-! ## A point, coordinate by coordinate -/

/-- A table with its low coordinates at `low`, the first coordinate first: entry `u` is the
extension, at `low`, of the entries whose high bits are `u`. -/
def slice (table : ℕ → F128) (low : List F128) (u : ℕ) : F128 :=
  extension (fun w => table (w + 2 ^ low.length * u)) low.reverse

/-- With no coordinate the table is as it was. -/
theorem slice_nil (table : ℕ → F128) (u : ℕ) : slice table [] u = table u := by
  simp [slice, extension]

/-- A coordinate more joins the entries `2 u` and `2 u + 1` of the table before it. -/
theorem slice_concat (table : ℕ → F128) (low : List F128) (z : F128) (u : ℕ) :
    slice table (low ++ [z]) u
      = (1 + z) * slice table low (2 * u) + z * slice table low (2 * u + 1) := by
  have hlow : ∀ w, w + 2 ^ (low.length + 1) * u = w + 2 ^ low.length * (2 * u) := fun w => by
    ring
  have hhigh : ∀ w, w + 2 ^ low.length + 2 ^ low.length * (2 * u)
      = w + 2 ^ low.length * (2 * u + 1) := fun w => by ring
  simp only [slice, List.reverse_append, List.reverse_singleton, List.singleton_append,
    extension, List.length_append, List.length_singleton, List.length_reverse, hlow, hhigh]

/-- **The set of a coordinate of a point**, for a table of `2 ^ n` entries and the coordinates
`earlier` before it: if the table with the earlier coordinates bound is not zero, the values of
the coordinate for which it is zero with this coordinate bound too. -/
def pointBad (table : ℕ → F128) (n : ℕ) (earlier : List F128) : Set F128 :=
  {z | (∃ u < 2 ^ (n - earlier.length), slice table earlier u ≠ 0)
    ∧ ∀ u < 2 ^ (n - earlier.length - 1), slice table (earlier ++ [z]) u = 0}

/-- The set of a coordinate of a point has at most one element. -/
theorem ncard_pointBad_le (table : ℕ → F128) (n : ℕ) (earlier : List F128) :
    (pointBad table n earlier).ncard ≤ 1 := by
  rw [Set.ncard_le_one]
  rintro a ⟨⟨u, hu, hne⟩, ha⟩ b ⟨-, hb⟩
  by_contra hab
  have hhalf : u / 2 < 2 ^ (n - earlier.length - 1) := by
    apply Nat.div_lt_of_lt_mul
    refine lt_of_lt_of_le hu ?_
    cases n - earlier.length with
    | zero => norm_num
    | succ d => rw [Nat.add_sub_cancel, pow_succ']
  have ha' := ha (u / 2) hhalf
  have hb' := hb (u / 2) hhalf
  rw [slice_concat] at ha' hb'
  have hmul : (a - b) * (slice table earlier (2 * (u / 2))
      + slice table earlier (2 * (u / 2) + 1)) = 0 := by linear_combination ha' - hb'
  have hsum := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab)
  have heven : slice table earlier (2 * (u / 2)) = 0 := by linear_combination ha' - a * hsum
  have hodd : slice table earlier (2 * (u / 2) + 1) = 0 := by linear_combination hsum - heven
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · rw [show u = 2 * (u / 2) by omega] at hne
    exact hne heven
  · rw [show u = 2 * (u / 2) + 1 by omega] at hne
    exact hne hodd

/-- **The coordinates of a point, each with its set**, in their order, for a table. -/
def pointSets (table : ℕ → F128) (z : List F128) : List (F128 × Set F128) :=
  (List.range z.length).map fun k => (z.getD k 0, pointBad table z.length (z.take k))

/-- **A point.** If the extension of a table at a point is zero, then *either* every entry of
the table is zero, *or* a coordinate of the point is in its set. The point is given with its
first coordinate first, as the transcript has it. -/
theorem point_sound (table : ℕ → F128) (z : List F128)
    (h : extension table z.reverse = 0) :
    (∀ i < 2 ^ z.length, table i = 0) ∨ Hit (pointSets table z) := by
  -- With the first `k` coordinates bound the table is zero, or a coordinate is in its set.
  have hdown : ∀ j ≤ z.length,
      (∀ u < 2 ^ (z.length - (z.length - j)), slice table (z.take (z.length - j)) u = 0)
        ∨ Hit (pointSets table z) := by
    intro j
    induction j with
    | zero =>
      intro _
      left
      intro u hu
      rw [Nat.sub_zero, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hu
      rw [Nat.sub_zero, List.take_length, hu, slice, Nat.mul_zero]
      exact h
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hzero | hhit
      · by_cases hbefore : ∀ u < 2 ^ (z.length - (z.length - (j + 1))),
            slice table (z.take (z.length - (j + 1))) u = 0
        · exact Or.inl hbefore
        · right
          push Not at hbefore
          obtain ⟨u, hu, hne⟩ := hbefore
          have hk : z.length - (j + 1) < z.length := by omega
          have hlength : (z.take (z.length - (j + 1))).length = z.length - (j + 1) := by
            rw [List.length_take]
            omega
          refine ⟨(z.getD (z.length - (j + 1)) 0,
            pointBad table z.length (z.take (z.length - (j + 1)))),
            List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩, ⟨u, by rwa [hlength], hne⟩, ?_⟩
          intro v hv
          rw [hlength] at hv
          have htake : z.take (z.length - j)
              = z.take (z.length - (j + 1)) ++ [z.getD (z.length - (j + 1)) 0] := by
            rw [List.getD_eq_getElem _ _ hk, ← List.take_succ_eq_append_getElem hk]
            congr 1
            omega
          rw [← htake]
          exact hzero v (by
            rw [show z.length - (z.length - j) = z.length - (z.length - (j + 1)) - 1 by omega]
            exact hv)
      · exact Or.inr hhit
  rcases hdown z.length (le_refl _) with hzero | hhit
  · left
    intro i hi
    have := hzero i (by rwa [Nat.sub_self, Nat.sub_zero])
    rwa [Nat.sub_self, List.take_zero, slice_nil] at this
  · exact Or.inr hhit

/-! ## The extension and the equality table -/

/-- **The extension at a point is the sum with the weights of the point's equality table.** The
extension takes its point with the last coordinate first, and the table with the first one
first. -/
theorem extension_reverse (table : ℕ → F128) (point : List F128) :
    extension table point.reverse
      = ∑ k ∈ Finset.range (2 ^ point.length), RingSwitch.Gates.eqAt point k * table k := by
  induction point using List.reverseRecOn generalizing table with
  | nil => simp [extension, RingSwitch.Gates.eqAt]
  | append_singleton point c ih =>
    have hlow : ∑ k ∈ Finset.range (2 ^ point.length),
        RingSwitch.Gates.eqAt (point ++ [c]) k * table k
        = (1 + c) * ∑ k ∈ Finset.range (2 ^ point.length),
          RingSwitch.Gates.eqAt point k * table k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [RingSwitch.Gates.eqAt_concat, ite_eq_left (Finset.mem_range.mp hk)]
      ring
    have hhigh : ∑ k ∈ Finset.range (2 ^ point.length),
        RingSwitch.Gates.eqAt (point ++ [c]) (2 ^ point.length + k)
          * table (2 ^ point.length + k)
        = c * ∑ k ∈ Finset.range (2 ^ point.length),
          RingSwitch.Gates.eqAt point k * table (k + 2 ^ point.length) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [RingSwitch.Gates.eqAt_concat, ite_eq_right (by omega), Nat.add_sub_cancel_left,
        Nat.add_comm]
      ring
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, extension, ih, ih,
      List.length_reverse, List.length_append, List.length_singleton, pow_succ, Nat.mul_two,
      Finset.sum_range_add, hlow, hhigh]

/-! ## The root -/

/-- **The value that the verifier takes the product of the leaves of a lane to be**: the image
of the announced fold for the lane of a fold and a column that the folds are over, and 1 for
every other lane. -/
def laneValue (p : Powers) (layout : BitzLayout) (m : Messages) (lane : ℕ) : F128 :=
  if lane / layout.grid.columns < 2 ∧ lane % layout.grid.columns < layout.activeColumns then
    p.power (· * ·)
      (m.folds.getD (lane / layout.grid.columns * layout.activeColumns
        + lane % layout.grid.columns) 0)
  else 1

/-- A loop that adds a term for each number below `n` adds their sum. -/
theorem foldl_add_range (f : ℕ → F128) (init : F128) :
    ∀ n : ℕ, (List.range' 0 n).foldl (fun sum k => sum + f k) init
      = init + ∑ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by
    rw [List.range'_1_concat, List.foldl_append, foldl_add_range f init n, List.foldl_cons,
      List.foldl_nil, Finset.sum_range_succ, Nat.zero_add, add_assoc]

/-- **`Bitz.root` is the extension, at the root point, of the values that the verifier takes
the roots to be.** -/
theorem root_eq (p : Powers) (layout : BitzLayout) (m : Messages) :
    root (· * ·) p layout m = extension (laneValue p layout m) m.point.reverse := by
  unfold root
  simp only [Id.run]
  rw [forIn_range_eq_foldl (g := fun root lane =>
    root + (eqTable (· * ·) m.point).getD lane 0 * laneValue p layout m lane)]
  · simp only [pure_bind]
    rw [foldl_add_range, zero_add, extension_reverse, RingSwitch.size_eqTable]
    simp only [RingSwitch.Gates.getD_eqTable]
    rfl
  · intro _ _
    rfl

/-! ## The forest -/

/-- **The challenges of the product tree, each with its set**, in the order of the transcript,
for the masks and a table of leaves: the coordinates of the root point, for the table of the
products of the leaves of each lane plus the values that the verifier takes them to be, then
the challenges of the layers and those of the last block (`treeSets`). -/
def forestSets (p : Powers) (layout : BitzLayout) (m : Messages)
    (masks leaves : ℕ → F128) : List (F128 × Set F128) :=
  pointSets
      (fun lane => subtree leaves m.layers.length (layout.grid.logColumns + 2) lane
        + laneValue p layout m lane) m.point
    ++ treeSets layout.grid (root (· * ·) p layout m) m masks leaves

/-- **The forest.** Take messages with the shape of an accepted exchange, and let what
`Bitz.tree` leaves, started from `Bitz.root`, have for value the extension of a table of leaves
at the point that the tree leaves. Then *either* the product of the leaves of each lane is the
value that the verifier takes it to be, *or* a challenge is in its set. A lane has the leaves
`lane + 2 ^ (c + 2) * k` of the table, for the `c + 2` coordinates of a lane. -/
theorem forest_sound {p : Powers} {layout : BitzLayout} {m : Messages} (masks leaves : ℕ → F128)
    (hpoint : m.point.length = layout.grid.logColumns + 2)
    (hshaped : Shaped (layout.grid.logColumns + 2) m.layers) (hne : m.layers ≠ [])
    (hbatch : 4 * m.layers.length ≤ m.batch.length)
    (hclaim : (tree (· * ·) layout.grid (root (· * ·) p layout m) m).target
        + ∑ word ∈ Finset.range (maskWords layout.grid),
          (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights.getD word 0
            * masks word
      = extension leaves
        (treePoint layout.grid (tree (· * ·) layout.grid (root (· * ·) p layout m) m))) :
    (∀ lane < 2 ^ (layout.grid.logColumns + 2),
        ∏ k ∈ Finset.range (2 ^ m.layers.length),
          leaves (lane + 2 ^ (layout.grid.logColumns + 2) * k) = laneValue p layout m lane)
      ∨ Hit (forestSets p layout m masks leaves) := by
  unfold forestSets
  rw [hit_append]
  rcases tree_sound masks leaves hpoint hshaped hne hbatch hclaim with hroot | hhit
  · rw [root_eq] at hroot
    have hzero : extension
        (fun lane => subtree leaves m.layers.length (layout.grid.logColumns + 2) lane
          + laneValue p layout m lane) m.point.reverse = 0 := by
      have hlinear := extension_linear 1 1
        (subtree leaves m.layers.length (layout.grid.logColumns + 2)) (laneValue p layout m)
        m.point.reverse
      simp only [one_mul] at hlinear
      rw [hlinear, ← hroot]
      exact CharTwo.add_self_eq_zero _
    rcases point_sound _ m.point hzero with hlanes | hhit
    · left
      intro lane hlane
      rw [← subtree_eq_prod]
      exact CharTwo.add_eq_zero.mp (hlanes lane (by rwa [hpoint]))
    · exact Or.inr (Or.inl hhit)
  · exact Or.inr (Or.inr hhit)

end PQZcash.Hinoki.Bitz.ProductTree

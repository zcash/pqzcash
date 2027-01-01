module

public import PQZcash.Hinoki.Soundness.BitSumcheck
public import PQZcash.Hinoki.Soundness.Bridge.Terminal
public import PQZcash.Hinoki.Soundness.Bridge.Weights
public import PQZcash.Polynomial.SchwartzZippel

@[expose] public section

/-!
# The BitZ bridge: the data in the terminal, as a multilinear extension

The terminal of the bit sumcheck holds of the committed message with the value `dataAt` of the
bits of the data at the terminal's point (`TerminalHolds`). The verifier's folds give that value
with two tables of the point, one for the rows and one for the columns (`BitWeights.eqTable`).
This file proves that it is the value at the point of the multilinear extension of the bits of
the data, which is the form that the rounds of a sumcheck are proved in.

An entry of a point's table is the weight of a vertex of the cube at the point: the product
over the coordinates of the coordinate if the bit of the entry's index is set, and of one less
the coordinate if not (`eqWeight`, `toField_getD_eqTable`). The weight of a bit of a grid is the
weight of its row times the weight of its column (`eqWeight_add`). So `dataAt` is the sum over
the bits of the grid of the bit of the data times the weight of its vertex (`dataAt_eq_sum`),
which is the value of the extension of the table of those bits (`dataAt_eq_eval`).

## What is proved, and what is not

Proved: for a point with a coordinate for each of the grid's `logBits`, and no more active
columns than the grid has, `dataAt` is the value of the multilinear extension of
`BitSumcheck.dataTable`, the table of the bit sumcheck's rounds
(`PQZcash/Hinoki/Soundness/BitSumcheck.lean`).
So a terminal that holds of the message holds with that value (`TerminalHolds.eval_extension`).
The sum over the bits of the grid of the same bits of the data, each with the weight that the
verifier computes at its vertex, gives the mixed claim of the bridge (`mixedHolds_of_data`), so
the two ends of the rounds of the bit sumcheck are stated over one table.

That the terminal's point has that many coordinates is a hypothesis here.
`Bitz.Join.length_point_of_bitSumcheckWithin` proves it of an accepted bit sumcheck, for a key with
a layout (`PQZcash/Hinoki/Soundness/Join/Bitz/Runs.lean`).
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset PQZcash.Fields.Fp64
open PQZcash.Hinoki.BitWeights (Coordinates vertex)
open PQZcash.Hinoki.BitSumcheck (dot dataBit dataTable)
open PQZcash.Polynomial (extension vertexPolynomial)
open CompElliptic.Fields.Pasta (PallasBaseField)

/-- The Pallas base field. -/
local notation "Fp" => PallasBaseField

set_option quotPrecheck false in
/-- The coordinates of zero. -/
local notation "zero" => ({ constant := 0, root := 0 } : Coordinates)

/-! ## The table of a point -/

/-- **The weight of a vertex of the cube at a point**: for the vertex at address `a` of the
cube of `n` coordinates and the point `x`, the product over the coordinates of `x j` if bit `j`
of `a` is set, and of `1 - x j` if not. -/
def eqWeight (x : ℕ → Fq2) (n a : ℕ) : Fq2 :=
  ∏ j ∈ range n, if a.testBit j then x j else 1 - x j

/-- **The table of a point**: entry `i` is the weight at the point of the vertex at address
`i`, and there are `2 ^ n` entries for a point of `n` coordinates. -/
theorem toField_getD_eqTable (point : List Coordinates) (i : ℕ) :
    ((BitWeights.eqTable point).getD i zero).toField
      = if i < 2 ^ point.length then
          eqWeight (fun j => (point.getD j zero).toField) point.length i
        else 0 := by
  induction point using List.reverseRec generalizing i with
  | nil =>
    rw [List.length_nil, pow_zero]
    by_cases hi : i < 1
    · have hnone : i = 0 := by omega
      rw [ite_eq_left hi, hnone, eqWeight, Finset.range_zero, Finset.prod_empty]
      exact Coordinates.toField_one
    · rw [ite_eq_right hi, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (by rw [BitWeights.size_eqTable, List.length_nil, pow_zero]; omega),
        Option.getD_none]
      exact Coordinates.toField_zero
  | append_singleton l c ih =>
    have hprefix : ∀ a, eqWeight (fun j => ((l ++ [c]).getD j zero).toField) l.length a
        = eqWeight (fun j => (l.getD j zero).toField) l.length a := fun a =>
      Finset.prod_congr rfl fun j hj => by
        simp only [List.getD_append _ _ _ _ (Finset.mem_range.mp hj)]
    have hlast : ((l ++ [c]).getD l.length zero).toField = c.toField := by
      rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero]
    have hsucc : ∀ a, eqWeight (fun j => ((l ++ [c]).getD j zero).toField) (l.length + 1) a
        = eqWeight (fun j => (l.getD j zero).toField) l.length a
          * (if a.testBit l.length then c.toField else 1 - c.toField) := fun a => by
      rw [eqWeight, Finset.prod_range_succ, ← eqWeight, hprefix, hlast]
    rw [toField_getD_eqTable_append, List.length_append, List.length_singleton, hsucc, pow_succ]
    by_cases hi : i < 2 ^ l.length
    · rw [ite_eq_left hi, ite_eq_left (by omega), ih, ite_eq_left hi,
        Nat.testBit_lt_two_pow hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨r, rfl⟩ : ∃ r, i = 2 ^ l.length + r := ⟨i - 2 ^ l.length, by omega⟩
      rw [ite_eq_right hi, Nat.add_sub_cancel_left, ih]
      by_cases hr : r < 2 ^ l.length
      · have hbits : eqWeight (fun j => (l.getD j zero).toField) l.length (2 ^ l.length + r)
            = eqWeight (fun j => (l.getD j zero).toField) l.length r :=
          Finset.prod_congr rfl fun j hj => by
            rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hj)]
        rw [ite_eq_left hr, ite_eq_left (by omega), hbits, Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow hr]
        simp only [Bool.not_false, ↓reduceIte]
      · rw [ite_eq_right hr, ite_eq_right (by omega), zero_mul]

/-- **The weight of a bit of a grid is the weight of its row times the weight of its column**:
the low coordinates are those of the row, and the others those of the column. -/
theorem eqWeight_add (x : ℕ → Fq2) (m k : ℕ) {row : ℕ} (hrow : row < 2 ^ m) (column : ℕ) :
    eqWeight x (m + k) (column * 2 ^ m + row)
      = eqWeight (fun j => x (m + j)) k column * eqWeight x m row := by
  simp only [eqWeight]
  rw [Finset.prod_range_add, mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (Finset.prod_congr rfl fun j hj => ?_)
  · have hhigh : ¬m + j < m := by omega
    rw [Nat.mul_comm column, Nat.testBit_two_pow_mul_add _ hrow, ite_eq_right hhigh,
      Nat.add_sub_cancel_left]
  · rw [Nat.mul_comm column, Nat.testBit_two_pow_mul_add _ hrow,
      ite_eq_left (Finset.mem_range.mp hj)]

/-- The table of the low coordinates of a point: the weights of the rows. -/
theorem toField_getD_eqTable_take (point : List Fq2) {m : ℕ} (hm : m ≤ point.length) {row : ℕ}
    (hrow : row < 2 ^ m) :
    ((BitWeights.eqTable ((point.map Coordinates.ofField).take m)).getD row zero).toField
      = eqWeight (fun j => point.getD j 0) m row := by
  have hlength : ((point.map Coordinates.ofField).take m).length = m := by
    rw [List.length_take, List.length_map, Nat.min_eq_left hm]
  rw [toField_getD_eqTable, hlength, ite_eq_left hrow]
  simp only [eqWeight]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hcoordinate :
      (((point.map Coordinates.ofField).take m).getD j zero).toField = point.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Finset.mem_range.mp hj),
      ← List.getD_eq_getElem?_getD, toField_getD_map_ofField]
  rw [hcoordinate]

/-- The table of the other coordinates of a point: the weights of the columns. -/
theorem toField_getD_eqTable_drop (point : List Fq2) (m : ℕ) {column : ℕ}
    (hcolumn : column < 2 ^ (point.length - m)) :
    ((BitWeights.eqTable ((point.map Coordinates.ofField).drop m)).getD column zero).toField
      = eqWeight (fun j => point.getD (m + j) 0) (point.length - m) column := by
  have hlength : ((point.map Coordinates.ofField).drop m).length = point.length - m := by
    rw [List.length_drop, List.length_map]
  rw [toField_getD_eqTable, hlength, ite_eq_left hcolumn]
  simp only [eqWeight]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcoordinate :
      (((point.map Coordinates.ofField).drop m).getD j zero).toField = point.getD (m + j) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      toField_getD_map_ofField]
  rw [hcoordinate]

/-! ## The data at a point -/

/-- A sum over the bits of a grid, by columns and rows. -/
theorem sum_grid (f : ℕ → Fq2) (columns rows : ℕ) :
    ∑ a ∈ range (columns * rows), f a
      = ∑ column ∈ range columns, ∑ row ∈ range rows, f (column * rows + row) := by
  induction columns
  · simp
  · rename_i c ih
    rw [Nat.add_mul, Nat.one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **The value of the data at a point is a sum over the bits of the grid**: each bit of the
data times the weight of its vertex at the point, for a point with a coordinate for each of the
grid's `logBits` and no more active columns than the grid has. -/
theorem dataAt_eq_sum (layout : BitzLayout) (bit : ℕ → Bool) (point : List Fq2)
    (hpoint : point.length = layout.grid.logBits)
    (hactive : layout.activeColumns ≤ layout.grid.columns) :
    dataAt layout bit point
      = ∑ a ∈ range (2 ^ layout.grid.logBits),
        dataBit layout bit a * eqWeight (fun j => point.getD j 0) layout.grid.logBits a := by
  have hrows : layout.grid.rows = 2 ^ layout.grid.logRows := rfl
  have hcolumns : layout.grid.columns = 2 ^ layout.grid.logColumns := rfl
  have hbits : layout.grid.logBits = layout.grid.logRows + layout.grid.logColumns := rfl
  have hgrid : 2 ^ layout.grid.logBits = layout.grid.columns * layout.grid.rows := by
    rw [hbits, hrows, hcolumns, ← pow_add, Nat.add_comm]
  have hpos : 0 < layout.grid.rows := by rw [hrows]; exact Nat.two_pow_pos _
  have hdiv : ∀ column, ∀ row ∈ range layout.grid.rows,
      (column * layout.grid.rows + row) / layout.grid.rows = column := fun column row hrow => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (Finset.mem_range.mp hrow), Nat.zero_add]
  rw [hgrid, sum_grid, ← Finset.sum_subset (Finset.range_mono hactive) fun column _ hcolumn =>
    Finset.sum_eq_zero fun row hrow => by
      have hout : ¬(column * layout.grid.rows + row < layout.firstBit
          ∧ (column * layout.grid.rows + row) / layout.grid.rows < layout.activeColumns
          ∧ bit (column * layout.grid.rows + row) = true) := fun h => by
        rw [hdiv column row hrow] at h
        exact hcolumn (Finset.mem_range.mpr h.2.1)
      rw [dataBit, ite_eq_right hout, zero_mul]]
  unfold dataAt
  refine Finset.sum_congr rfl fun column hcolumn => Finset.sum_congr rfl fun row hrow => ?_
  have hrow' : row < 2 ^ layout.grid.logRows := by rw [← hrows]; exact Finset.mem_range.mp hrow
  have hcolumn' : column < 2 ^ (point.length - layout.grid.logRows) := by
    have h := Finset.mem_range.mp hcolumn
    rw [hpoint, hbits, Nat.add_sub_cancel_left, ← hcolumns]
    omega
  have hweight := eqWeight_add (fun j => point.getD j 0) layout.grid.logRows
    layout.grid.logColumns hrow' column
  rw [← hrows] at hweight
  rw [toField_getD_eqTable_take point (by rw [hpoint, hbits]; omega) hrow',
    toField_getD_eqTable_drop point layout.grid.logRows hcolumn', hpoint, hbits,
    Nat.add_sub_cancel_left, dataBit, hdiv column row hrow, hweight]
  by_cases hset : column * layout.grid.rows + row < layout.firstBit
      ∧ bit (column * layout.grid.rows + row) = true
  · rw [ite_eq_left hset, ite_eq_left ⟨hset.1, Finset.mem_range.mp hcolumn, hset.2⟩, one_mul]
  · rw [ite_eq_right hset, ite_eq_right fun h => hset ⟨h.1, h.2.2⟩, zero_mul]

/-! ## The multilinear extension -/

/-- **The value of the data at a point is that of the multilinear extension of its bits**, for
a point with a coordinate for each of the grid's `logBits` and no more active columns than the
grid has. -/
theorem dataAt_eq_eval (layout : BitzLayout) (bit : ℕ → Bool) (point : List Fq2)
    (hpoint : point.length = layout.grid.logBits)
    (hactive : layout.activeColumns ≤ layout.grid.columns) :
    dataAt layout bit point
      = MvPolynomial.eval (fun j : Fin layout.grid.logBits => point.getD j 0)
        (extension (dataTable layout bit)) := by
  rw [dataAt_eq_sum layout bit point hpoint hactive]
  simp only [extension, vertexPolynomial, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  rw [← Fin.sum_univ_eq_sum_range (fun a => dataBit layout bit a
    * eqWeight (fun j => point.getD j 0) layout.grid.logBits a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dataTable, Vector.get_ofFn, eqWeight, ← Fin.prod_univ_eq_prod_range (fun j =>
    if i.val.testBit j then point.getD j 0 else 1 - point.getD j 0)]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  by_cases h : i.val.testBit j <;> simp [h]

/-- **The terminal of the bit sumcheck holds of the committed message, with the multilinear
extension of the data.** If the terminal holds of the message, its point has a coordinate for
each of the grid's `logBits`, and the layout has no more active columns than the grid, then the
terminal's value is its weight times the value at its point of the multilinear extension of the
bits of the data, plus the pads of the rounds' coefficients and the differences of the bridge
columns, each with its weight. -/
theorem TerminalHolds.eval_extension {layout : BitzLayout} {bit : ℕ → Bool}
    {t : BitSumcheck.Terminal} {columns : List ℕ} (h : TerminalHolds layout bit t columns)
    (hpoint : t.point.length = layout.grid.logBits)
    (hactive : layout.activeColumns ≤ layout.grid.columns) :
    t.value
      = t.weight * MvPolynomial.eval (fun j : Fin layout.grid.logBits => t.point.getD j 0)
          (extension (dataTable layout bit))
        + ∑ j ∈ range t.roundWeights.length, t.roundWeights.getD j 0 * roundPad layout bit j
        + ∑ k ∈ range (min t.bridgeWeights.length columns.length), t.bridgeWeights.getD k 0
          * (((hiddenColumn layout bit columns k : ℕ) : Fq2) - ((columns.getD k 0 : ℕ) : Fq2)) := by
  rw [← dataAt_eq_eval layout bit t.point hpoint hactive]
  exact h

/-! ## The sum over the bits of the data -/

/-- **The sum over the bits of the data gives the mixed claim.** For 25 mixes, and slots that
are among the bits of the data in the active columns: if the columns that the pads hide, each
times its mix, add up to the sum over the bits of the grid of the bit of the data
(`BitSumcheck.dataBit`) times the weight that the verifier computes at the bit's vertex, then
the mixed claim of the bridge holds of the committed message. The bits are those of
`BitSumcheck.dataTable`, whose extension the terminal is about. -/
theorem mixedHolds_of_data (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (columns : List ℕ) (mixes : List Fq2)
    (hslots : SlotsCounted r layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (hmixes : mixes.length = 25)
    (h : dot mixes ((List.range 25).map fun k => ((hiddenColumn layout bit columns k : ℕ) : Fq2))
      = ∑ p ∈ range (2 ^ layout.grid.logBits),
        dot mixes ((BitWeights.weightColumns r words (vertex layout.grid.logBits p)).toList.map
            (·.toField))
          * dataBit layout bit p) :
    MixedHolds r words layout bit columns mixes := by
  refine mixedHolds_of_vertices r words layout bit columns mixes layout.grid.logBits
    (fun a => a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns) hslots hmixes
    (h.trans (Finset.sum_congr rfl fun p _ => ?_))
  rw [dataBit]
  simp only [and_assoc]

end PQZcash.Hinoki.Bitz.Bridge

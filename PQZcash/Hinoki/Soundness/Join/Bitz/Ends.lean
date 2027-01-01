module

public import PQZcash.Hinoki.Soundness.BitSumcheck
public import PQZcash.Hinoki.Soundness.Bridge.Extension

@[expose] public section

/-!
# The fourth stage, joined: its two ends

The bit sumcheck's lemma goes from the claim that the stage leaves (`BitSumcheck.Terminal.Holds`)
to the claim that its rounds start from (`BitSumcheck.Batched`). The BitZ bridge proves the
first in its own words (`Bridge.TerminalHolds`) and takes the second in its own words (the
hypothesis of `Bridge.mixedHolds_of_data`). This file shows that the words agree.

* **The end that the fifth stage proves** (`holds_of_terminalHolds`). For a terminal whose
  point has a coordinate for each of the grid's `logBits` and whose rounds have at most two
  weights for each, what the bridge proves of the terminal is what the bit sumcheck's lemma
  takes. The two write the same three sums: the bits of the data are one table
  (`BitSumcheck.dataTable`), the pads of the rounds are the same integers (`dot_roundPads`), and
  the integers that the pads of the columns hide are the same (`clearColumns_eq`).
* **The end that the fourth stage proves** (`mixedHolds_of_batched`). For 25 mixes and 25
  announced columns, and slots that are among the bits that the sumcheck counts
  (`Bridge.SlotsCounted`), the claim that the rounds start from is the mixed claim of the
  bridge (`Bridge.MixedHolds`).

Not proved here: that the slots are among the bits that the sumcheck counts, which stays a
hypothesis.
-/

namespace PQZcash.Hinoki.Bitz.Join

open Finset PQZcash.Fields.Fp64
open PQZcash.Hinoki.BitSumcheck (dot)
open CompElliptic.Fields.Pasta (PallasBaseField)

local notation "Fp" => PallasBaseField

/-! ## The same readings -/

/-- **The columns that the pads hide**, as the bit sumcheck lists them, are the hidden columns
of the bridge, for the announced columns as integers. -/
theorem clearColumns_eq (layout : BitzLayout) (bit : ℕ → Bool) (columns : List UInt64) :
    BitSumcheck.clearColumns layout bit columns
      = (List.range columns.length).map fun k =>
        ((Bridge.hiddenColumn layout bit (columns.map (·.toNat)) k : ℕ) : Fq2) := by
  refine List.ext_getElem (by simp [BitSumcheck.clearColumns]) fun k h₁ _ => ?_
  have hk : k < columns.length := by simpa [BitSumcheck.clearColumns] using h₁
  simp only [BitSumcheck.clearColumns, List.getElem_map, List.getElem_zipIdx, List.getElem_range,
    Bridge.hiddenColumn, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]

/-- The announced columns, as the bit sumcheck lists them in the extension. -/
theorem columnValues_eq (columns : List UInt64) :
    BitSumcheck.columnValues columns
      = (List.range columns.length).map fun k =>
        (((columns.map (·.toNat)).getD k 0 : ℕ) : Fq2) := by
  refine List.ext_getElem (by simp [BitSumcheck.columnValues]) fun k h₁ _ => ?_
  have hk : k < columns.length := by simpa [BitSumcheck.columnValues] using h₁
  simp only [BitSumcheck.columnValues, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]

/-- The differences of the hidden columns and the announced ones, as the bit sumcheck lists
them. -/
theorem differences_eq (layout : BitzLayout) (bit : ℕ → Bool) (columns : List UInt64) :
    List.zipWith (· - ·) (BitSumcheck.clearColumns layout bit columns)
        (BitSumcheck.columnValues columns)
      = (List.range columns.length).map fun k =>
        ((Bridge.hiddenColumn layout bit (columns.map (·.toNat)) k : ℕ) : Fq2)
          - (((columns.map (·.toNat)).getD k 0 : ℕ) : Fq2) := by
  rw [clearColumns_eq, columnValues_eq, List.zipWith_map_left, List.zipWith_map_right,
    List.zipWith_self]

/-! ## Sums of weighted lists -/

/-- A list of weights against the first `n` values of a function: the sum over the indices
that both have. -/
theorem dot_map_range (weights : List Fq2) (g : ℕ → Fq2) (n : ℕ) :
    dot weights ((List.range n).map g)
      = ∑ k ∈ range (min weights.length n), weights.getD k 0 * g k := by
  have hsub : range (min weights.length n) ⊆ range weights.length :=
    Finset.range_subset_range.mpr (Nat.min_le_left _ _)
  calc dot weights ((List.range n).map g)
      = ∑ k ∈ range weights.length, weights.getD k 0 * (if k < n then g k else 0) := by
        rw [Bridge.dot_eq_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Bridge.getD_map_range]
    _ = ∑ k ∈ range (min weights.length n), weights.getD k 0 * (if k < n then g k else 0) := by
        refine (Finset.sum_subset hsub fun k hk hnot => ?_).symm
        have hn : ¬k < n := fun hlt =>
          hnot (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hk) hlt))
        rw [ite_eq_right hn, mul_zero]
    _ = ∑ k ∈ range (min weights.length n), weights.getD k 0 * g k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.min_le_right _ _))]

/-- The weights of the rounds against the pads of the rounds, as the bit sumcheck lists them:
the sum over the weights, for no more weights than the pads. -/
theorem dot_roundPads (layout : BitzLayout) (bit : ℕ → Bool) (weights : List Fq2)
    (h : weights.length ≤ 2 * layout.grid.logBits) :
    dot weights (BitSumcheck.roundPads layout bit)
      = ∑ j ∈ range weights.length, weights.getD j 0 * Bridge.roundPad layout bit j := by
  rw [BitSumcheck.roundPads, dot_map_range, Nat.min_eq_left h]
  rfl

/-! ## The end that the fifth stage proves -/

/-- **What the bridge proves of the terminal is what the bit sumcheck's lemma takes.** For a
terminal whose point has a coordinate for each of the grid's `logBits`, whose rounds have at
most two weights for each, and a layout with no more active columns than the grid has: if the
terminal holds of the committed message as the bridge states it, it holds as the bit sumcheck
states it. -/
theorem holds_of_terminalHolds {layout : BitzLayout} {bit : ℕ → Bool}
    {t : BitSumcheck.Terminal} {columns : List UInt64}
    (h : Bridge.TerminalHolds layout bit t (columns.map (·.toNat)))
    (hpoint : t.point.length = layout.grid.logBits)
    (hactive : layout.activeColumns ≤ layout.grid.columns)
    (hrounds : t.roundWeights.length ≤ 2 * layout.grid.logBits) :
    t.Holds layout bit columns := by
  have hvalue := h.eval_extension hpoint hactive
  rw [List.length_map] at hvalue
  unfold BitSumcheck.Terminal.Holds
  rw [dot_roundPads layout bit _ hrounds, differences_eq, dot_map_range]
  exact hvalue

/-! ## The end that the fourth stage proves -/

/-- **The claim that the rounds start from, as the bridge takes it.** For 25 announced columns,
the claim that the rounds of the bit sumcheck start from says that the hidden columns of the
bridge, each times its mix, add up to the sum over the bits of the grid of the bit of the data
times the weight that the verifier computes at the bit's vertex. -/
theorem sum_of_batched {r : Relation} {words : Array Fp} {layout : BitzLayout}
    {bit : ℕ → Bool} {columns : List UInt64} {mixes : List Fq2} (hcolumns : columns.length = 25)
    (h : BitSumcheck.Batched r words layout bit columns mixes) :
    dot mixes ((List.range 25).map fun k =>
        ((Bridge.hiddenColumn layout bit (columns.map (·.toNat)) k : ℕ) : Fq2))
      = ∑ p ∈ range (2 ^ layout.grid.logBits),
        dot mixes ((BitWeights.weightColumns r words
            (BitWeights.vertex layout.grid.logBits p)).toList.map (·.toField))
          * BitSumcheck.dataBit layout bit p := by
  unfold BitSumcheck.Batched at h
  rw [clearColumns_eq, hcolumns] at h
  rw [h, Fin.sum_univ_eq_sum_range (fun p =>
    BitSumcheck.bitWeight r words mixes layout.grid.logBits p
      * BitSumcheck.dataBit layout bit p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [BitSumcheck.bitWeight_eq_dot]

/-- **The claim that the rounds start from is the mixed claim of the bridge.** For 25 mixes and
25 announced columns, and slots that are among the bits that the sumcheck counts
(`Bridge.SlotsCounted`): if the claim that the rounds of the bit sumcheck start from holds of
the committed message, the mixed claim of the bridge holds of it. -/
theorem mixedHolds_of_batched {r : Relation} {words : Array Fp} {layout : BitzLayout}
    {bit : ℕ → Bool} {columns : List UInt64} {mixes : List Fq2}
    (hslots : Bridge.SlotsCounted r layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (hmixes : mixes.length = 25) (hcolumns : columns.length = 25)
    (h : BitSumcheck.Batched r words layout bit columns mixes) :
    Bridge.MixedHolds r words layout bit (columns.map (·.toNat)) mixes :=
  Bridge.mixedHolds_of_data r words layout bit _ mixes hslots hmixes (sum_of_batched hcolumns h)

end PQZcash.Hinoki.Bitz.Join

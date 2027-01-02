module

public import PQZcash.Hinoki.ZK.RelationGate
public import PQZcash.Hinoki.ZK.RelationExtraEval
public import PQZcash.Hinoki.Spec.Keygen.RelationGateRows

@[expose] public section

/-!
# The gate of a relation with bit products and selections

`RelationGate.lean` defines the batched gate `gateOf` of a relation for its products only, and
proves its gate sum for a record with no optional section. This file does the same for every
record: the gate `gateOfExtra` has, besides the rows of the products, one row for each run of
bit products with one right operand, and for each selection one group of degree 3 with 64
rows for each of its rows (`Relation.gateGroups`, `Spec/Keygen/RelationGateRows.lean`).

## The rows are the linear forms of the terminal claim

A `Gate` gives each factor of each row as a linear form in the slots. For the optional
section the Rust has two descriptions of a row. The one that the verifier opens, and that
this file follows, is the terminal claim: `Job::Bits` (`pallas_gate_sumcheck/mod.rs`) and
`project` (`lookup_selection.rs`) in the Rust, `projectExtra` and `projectSide`
(`Spec/Prover/PallasSumcheck.lean`) in the specification.

* A run of bit products: the first factor is the right operand, the second is the sum of the
  left operands with the weights of their equations. The outputs are in the linear part.
* Row `i` of the 64 rows of a selection row: the first factor is inclusion and exclusion on
  all 8 entries of the low side at `i % 8`, the second the same on the middle side at
  `i / 8`, and the third is the sum of the weights of the two equations of the row, times the
  sum over the 16 high indices of the mixed table entry times inclusion and exclusion on all
  16 entries of the high side. The mixed entry is `x + mix * (y - x)` for the two coordinates
  `x`, `y` of the table entry (`mix_coordinates`).

The other description is the tables of the prover (`PallasRun.readExtra` and `subsetBits` in
the specification, `weighted_bit_sum` and `Prover::new` in the Rust), which use only entry 0
and the single-bit entries of a side. This file says nothing about them; see "What is not
claimed".

## What is proved

* `gateSum_gateOfExtra`: if `R` passes `WF`, its first run of products has degree 2 when it
  has bit products (`Relation.bitRowsOk`), and `PallasHoldsExtra R pub v` holds, then for all
  weights `w` and every `mix` with `PairWeights w mix`, the gate sum of `gateOfExtra R pub w
  mix` on `v` over the groups and rounds of the dimensions is minus its constant and its
  linear part. This is `hrel` of the circuit records for this gate.
* `pairWeights_eqWeight`, `gateSum_gateExtra`: the weights `eqWeight e` of an equation point
  with at least one coordinate have the pair property with `mix = e 0`, so the gate sum holds
  for `gateExtra R pub e`. In the Rust the weights are the equality table of the equation
  batching point and `coordinate_mix` is its first coordinate (`Hinoki::batch`,
  `crates/hinoki/src/proof/mod.rs:273` at `2b8f971e4`); in the specification
  `PallasRun.readExtra bat eq (point.getD 0 0)`.
* `gateOfExtra_of_plain`: for a record with no bit product and no selection, `gateOfExtra` is
  `gateOf`.
* `gateShape_eq`: the degrees and the numbers of rows of `Relation.gateGroups` are
  `Relation.groupRows`, which `Relation.dimensions` and the test `wf` use.
* `slot_le_one`, `extraBits_le_one`: a slot of width 1 is 0 or 1 on every grid, and with the
  test `Relation.extraBits` so is every slot that the optional section names.

## The hypotheses of the gate sum, and where each comes from

* **Ranges** (`ExtraFacts`, `FieldFacts`): the equations and slots of the products, the bit
  products and the selection rows exist. From `Relation.fieldOk`, part of `WF`
  (`extraFacts`, `fieldFacts`).
* **An even pair index**: the first equation of a selection row has an even index. From
  `Relation.fieldOk` (`extraFacts`).
* **The pair property of the weights** (`PairWeights`): on an even index `i`,
  `(w i + w (i + 1)) * mix = w (i + 1)`. The third factor of a selection row has the weight
  `w i + w (i + 1)` on the mixed table, and it equals `w i * x + w (i + 1) * y` only with this
  property. So unlike `gateSum_gateOf`, the gate sum does NOT hold for arbitrary weights. A
  theorem for the equality weights (`pairWeights_eqWeight`).
* **Groups and rows** (`gateShape_eq`): the groups of `d` are those of `gateGroups`, and
  every group has at most `2 ^ d.rounds` rows. A theorem, from `R.dimensions = d`, part of
  `WF`.
* **A first group of degree 2 for the bit products** (`Relation.bitRowsOk`): a HYPOTHESIS
  of `gateSum_gateOfExtra`, an executable test of the record that `hinoki-check relation`
  evaluates. `Relation.groupRows` adds the rows of the bit products to the first group
  whatever its degree and drops them when there is no product; the Rust inserts a group of
  degree 2. When the groups of the dimensions start with 2, as at the JS2 profile, it is a
  theorem from `WF` (`bitRowsOk_of_groups`).
* **The order of the rows**: row `r` of group `g` is entry `r` of group `g` of
  `Relation.gateGroups`. This is a definition. That the Rust and `PallasRun` order the rows
  in this way is by reading; the gate sum does not depend on the order within a group.

No hypothesis says that a slot is 0 or 1, that an entry of a side is the product of its index
bits, or that entry 0 is one. The identity is algebra in the entries.

## What is not claimed

That the tables the prover of the specification builds (`PallasRun.readGates`,
`PallasRun.readExtra`) are `Gate.table` of this gate. They are built from fewer slots and
agree with the linear forms only on some witnesses; the three tests `Relation.extraBits`,
`Relation.subsetsOk` and `Relation.unitOk` are meant for that, and the statement is the
proposition `ExtraTablesFromSpec` (`RelationGateTables.lean`), open for a record with such
rows and proved for the others (`RelationTablesPlain.lean`), which `hinoki-check tables`
evaluates on a capture. It is not needed for `hrel`. A comparison of the model prover with
the bytes of the Rust prover needs it, and also that the Rust prover builds the tables of
the specification, which is by reading.

No converse: nothing here says that the gate sum at every point gives `PallasHoldsExtra`
back.

The record `JoinSplit2RelationFacts` is instantiated with `gateExtra` in
`RelationFactsExtra.lean`, and the bounds that use it are
`joinSplit2_rust_publication_finite_security_of_satisfies` and
`joinSplit2_rust_publication_exact_finite_security_of_satisfies`
(`TraceRefinement/Internal/ComposedSatisfiesJs2.lean`). Their model prover computes with the
tables of this gate.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec (Relation Profile Dimensions ceilLg)
open PQZcash.Hinoki.Spec.Relation (GateRow)
open PQZcash.Hinoki.ZK.Checks PQZcash.Hinoki.ZK.Recovery Finset

/-! ## Lists -/

section Lists

variable {α β : Type}

/-- The runs of a mapped list are the mapped runs of the list, for the relation pulled back
along the map. -/
theorem splitBy_map (f : α → β) (r : β → β → Bool) (l : List α) :
    (l.map f).splitBy r = (l.splitBy fun a b => r (f a) (f b)).map (List.map f) := by
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten, List.flatten_splitBy]
  · intro h
    obtain ⟨x, hx, hnil⟩ := List.mem_map.mp h
    rw [List.map_eq_nil_iff.mp hnil] at hx
    exact List.nil_notMem_splitBy _ _ hx
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact (List.isChain_map f).mpr (List.isChain_of_mem_splitBy hx)
  · rw [List.isChain_map]
    refine (List.isChain_getLast_head_splitBy _ l).imp fun a b h => ?_
    obtain ⟨ha, hb, h⟩ := h
    refine ⟨by simpa using ha, by simpa using hb, ?_⟩
    rw [List.getLast_map, List.head_map]
    exact h

/-- A weighted sum over indices of sums over a list is the sum over the list of the weighted
sums. -/
theorem sum_range_mul_list_sum {K : Type} [CommSemiring K] (w : ℕ → K) (n : ℕ)
    (f : ℕ → α → K) : ∀ l : List α,
    ∑ i ∈ range n, w i * (l.map (f i)).sum = (l.map fun a => ∑ i ∈ range n, w i * f i a).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [sum_range_mul_list_sum w n f l]

/-- The sum of differences over a list is the difference of the sums. -/
theorem sum_map_sub {K : Type} [AddCommGroup K] (f g : α → K) : ∀ l : List α,
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_sub f g l]
    abel

/-- The sum over the rows of a list of blocks of `n` rows. -/
theorem sum_map_flatMap_range {K : Type} [AddCommMonoid K] (n : ℕ) (g : α → ℕ → β)
    (F : β → K) : ∀ l : List α,
    ((l.flatMap fun a => (List.range n).map (g a)).map F).sum =
      (l.map fun a => ∑ i ∈ range n, F (g a i)).sum
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap_range n g F l,
      List.map_cons, List.sum_cons, List.map_map, sum_range_eq]
    rfl

/-- The number of rows of a list of blocks of `n` rows. -/
theorem length_flatMap_range (n : ℕ) (g : α → ℕ → β) : ∀ l : List α,
    (l.flatMap fun a => (List.range n).map (g a)).length = n * l.length
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_range n g l, List.length_map,
      List.length_range, List.length_cons, Nat.mul_succ, Nat.add_comm]

end Lists

/-! ## The rows -/

section Rows

variable {K : Type} [CommRing K] (R : Relation)

/-- The coefficient of slot `s` in entry `mask` of one side of a selection row: one when the
entry is the slot, zero otherwise. -/
def sideCoef (side : Array (Option ℕ)) (s mask : ℕ) : K :=
  if side.getD mask none = some s then 1 else 0

/-- The table of a selection at the coordinate mix `mix`: for row `i` of the 64 and the high
index `h`, the first coordinate of the entry plus `mix` times the difference of the second
and the first (`mix_coordinates`, `lookup_selection.rs`). -/
def mixed (table : Array ℕ) (mix : K) (i h : ℕ) : K :=
  ((table.getD (i * 32 + 0 + h) 0 : ℕ) : K) +
    mix * (((table.getD (i * 32 + 16 + h) 0 : ℕ) : K) - ((table.getD (i * 32 + 0 + h) 0 : ℕ) : K))

/-- The coefficient of slot `s` in factor `j` of a row, for the weights `w` of the equations
and the coordinate mix `mix`.

* The row of a product: as in `gateOf`.
* The row of a run of bit products: the first factor is the right operand of the run, the
  second is the sum of the left operands with the weights of their equations (`Job::Bits`,
  `pallas_gate_sumcheck/mod.rs`).
* Row `i` of a selection row: inclusion and exclusion on the entries of the low side at
  `i % 8`, on the entries of the middle side at `i / 8`, and the sum over the high index of
  the mixed table times inclusion and exclusion on the entries of the high side, times the
  sum of the weights of the two equations (`project`, `lookup_selection.rs`). -/
def rowCoef (w : ℕ → K) (mix : K) (row : GateRow) (j s : ℕ) : K :=
  match row with
  | .product P => factorScale R w P j * termsCoef R (P.factors.getD j #[]).toList s
  | .bits run =>
    if j = 0 then (if run.head?.map (·.right) = some s then 1 else 0)
    else if j = 1 then (run.map fun b => if b.left = s then w b.eq else 0).sum
    else 0
  | .select table r i =>
    if j = 0 then indicator 3 (sideCoef r.low s) (i % 8)
    else if j = 1 then indicator 3 (sideCoef r.mid s) (i / 8)
    else if j = 2 then (w r.eq + w (r.eq + 1)) *
      ∑ h ∈ range 16, mixed table mix i h * indicator 4 (sideCoef r.high s) h
    else 0

/-- Factor `j` of a row on the slot values `v`. -/
def rowVal (w : ℕ → K) (mix : K) (v : ℕ → K) (row : GateRow) (j : ℕ) : K :=
  match row with
  | .product P => factorScale R w P j * termsVal R (P.factors.getD j #[]).toList v
  | .bits run =>
    if j = 0 then (run.head?.map fun b => v b.right).getD 0
    else if j = 1 then (run.map fun b => w b.eq * v b.left).sum
    else 0
  | .select table r i =>
    if j = 0 then indicator 3 (sideVal v r.low) (i % 8)
    else if j = 1 then indicator 3 (sideVal v r.mid) (i / 8)
    else if j = 2 then (w r.eq + w (r.eq + 1)) *
      ∑ h ∈ range 16, mixed table mix i h * indicator 4 (sideVal v r.high) h
    else 0

/-- The product of the factors of a row on the slot values `v`. -/
def rowTotal (w : ℕ → K) (mix : K) (v : ℕ → K) (row : GateRow) : K :=
  match row with
  | .product P => w P.eq * productVal R v P
  | .bits run => (run.map fun b => w b.eq * (v b.left * v b.right)).sum
  | .select table r i =>
    indicator 3 (sideVal v r.low) (i % 8) * indicator 3 (sideVal v r.mid) (i / 8) *
      ((w r.eq + w (r.eq + 1)) *
        ∑ h ∈ range 16, mixed table mix i h * indicator 4 (sideVal v r.high) h)

/-- Row `r` of group `g` of the field sumcheck. -/
def gateRow (g r : ℕ) : Option GateRow := (R.gateGroups[g]?).bind (·.2[r]?)

/-- The batch of the equations with the weights `w` and the coordinate mix `mix`, with the
rows of the bit products and of the selections (`Relation.gateGroups`). The outputs of the
bit products are in the linear part, with a minus sign. -/
def gateOfExtra (pub : ℕ → K) (w : ℕ → K) (mix : K) : Gate K where
  words s := (gateOf R pub w).words s -
    (R.bitProducts.toList.map fun b => if b.out = s then w b.eq else 0).sum
  constant := (gateOf R pub w).constant
  coef g j r s := ((gateRow R g r).map fun row => rowCoef R w mix row j s).getD 0

/-- What the rows of the selections need of the weights: on an even index `i`, the weight of
`i + 1` is `mix` times the sum of the weights of `i` and `i + 1`. Then the sum of the two
weights times the mixed table is the first weight times the first coordinate plus the second
weight times the second coordinate. -/
def PairWeights (w : ℕ → K) (mix : K) : Prop :=
  ∀ i, i % 2 = 0 → (w i + w (i + 1)) * mix = w (i + 1)

/-- The batched gate of the relation at the equation point `e`, with the optional section.
The coordinate mix is the first coordinate of the point. -/
def gateExtra {m : ℕ} (pub : ℕ → K) (e : Fin (m + 1) → K) : Gate K :=
  gateOfExtra R pub (eqWeight e) (e 0)

/-- The weights of an equation point have the pair property with its first coordinate. -/
theorem pairWeights_eqWeight {m : ℕ} (e : Fin (m + 1) → K) : PairWeights (eqWeight e) (e 0) := by
  intro i hi
  have h0 : i.testBit 0 = false := by rw [Nat.testBit_zero]; simp [hi]
  have h1 : (i + 1).testBit 0 = true := by rw [Nat.testBit_zero]; simp; omega
  have hk : ∀ k : Fin m, (i + 1).testBit (k.succ : Fin (m + 1)) =
      i.testBit (k.succ : Fin (m + 1)) := by
    intro k
    rw [Fin.val_succ, Nat.testBit_add_one, Nat.testBit_add_one]
    have : (i + 1) / 2 = i / 2 := by omega
    rw [this]
  unfold eqWeight
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.val_zero, h0, h1, hk, Bool.false_eq_true, ↓reduceIte]
  ring

end Rows

/-! ## What the gate sum uses of the field test -/

section Facts

variable {p : Spec.Profile} {R : Relation}

/-- Every entry of a side of a selection row that is a slot is below `n`. -/
def SideOk (n : ℕ) (side : Array (Option ℕ)) : Prop :=
  ∀ mask s, side.getD mask none = some s → s < n

/-- What the gate sum uses of the field test for the optional section. -/
structure ExtraFacts (R : Relation) : Prop where
  /-- The equation and the slots of each bit product exist. -/
  bit : ∀ b ∈ R.bitProducts.toList, b.eq < R.equations.size ∧ b.out < R.slots.size ∧
    b.left < R.slots.size ∧ b.right < R.slots.size
  /-- The pair of equations of each selection row exists and starts at an even index, and the
  slots of its sides exist. -/
  row : ∀ s ∈ R.selections.toList, ∀ r ∈ s.rows.toList, r.eq % 2 = 0 ∧
    r.eq + 1 < R.equations.size ∧ SideOk R.slots.size r.low ∧ SideOk R.slots.size r.mid ∧
    SideOk R.slots.size r.high

/-- An entry of an array that is not the default is a member. -/
theorem mem_of_getD_eq_some {side : Array (Option ℕ)} {mask s : ℕ}
    (h : side.getD mask none = some s) : some s ∈ side := by
  by_cases hm : mask < side.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm, Option.getD_some] at h
    rw [← h]
    exact Array.getElem_mem hm
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hm),
      Option.getD_none] at h
    exact absurd h (by simp)

/-- A relation that passes the field test has the facts above. -/
theorem extraFacts (h : R.fieldOk p = true) : ExtraFacts R := by
  simp only [Relation.fieldOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨-, h8⟩, h9⟩ := h
  refine ⟨fun b hb => ?_, fun s hs r hr => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h8 b (Array.mem_toList_iff.mp hb)
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, h6⟩ :=
      (h9 s (Array.mem_toList_iff.mp hs)).2 r (Array.mem_toList_iff.mp hr)
    have hside : ∀ side : Array (Option ℕ), (∀ o ∈ side, o ∈ r.low ++ r.mid ++ r.high) →
        SideOk R.slots.size side := by
      intro side hsub mask x hx
      have := h6 (some x) (hsub _ (mem_of_getD_eq_some hx))
      simpa using this
    exact ⟨h1, h2, hside _ fun o ho => by simp [ho], hside _ fun o ho => by simp [ho],
      hside _ fun o ho => by simp [ho]⟩

end Facts

/-! ## One row -/

section Row

variable {K : Type} [CommRing K] (R : Relation)

/-- Inclusion and exclusion on one more bit is one more pass. -/
theorem indicator_succ (bits : ℕ) (m : ℕ → K) :
    indicator (bits + 1) m = indStep bits (indicator bits m) := by
  unfold indicator
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Inclusion and exclusion is linear in the entries. -/
theorem indicator_linear (n : ℕ) (c : ℕ → ℕ → K) (v : ℕ → K) : ∀ bits a : ℕ,
    indicator bits (fun mask => ∑ s ∈ range n, c s mask * v s) a =
      ∑ s ∈ range n, indicator bits (c s) a * v s
  | 0, _ => rfl
  | bits + 1, a => by
    have ih := fun a => indicator_linear n c v bits a
    rw [indicator_succ]
    simp only [indicator_succ]
    cases ht : a.testBit bits
    · simp only [indStep, ht, Bool.false_eq_true, ↓reduceIte, ih, sub_mul, sum_sub_distrib]
    · simp only [indStep, ht, ↓reduceIte, ih]

/-- An entry of a side is the linear form of its coefficients. -/
theorem sideVal_eq_sum {n : ℕ} {side : Array (Option ℕ)} (h : SideOk n side) (v : ℕ → K)
    (mask : ℕ) : sideVal v side mask = ∑ s ∈ range n, sideCoef side s mask * v s := by
  unfold sideVal sideCoef
  cases hm : side.getD mask none with
  | none => simp
  | some t =>
    have ht := h mask t hm
    simp only [Option.map_some, Option.getD_some, Option.some.injEq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [mem_range, ht, ↓reduceIte]

/-- Inclusion and exclusion on the entries of a side is the linear form of inclusion and
exclusion on the coefficients. -/
theorem sum_indicator_sideCoef {n : ℕ} {side : Array (Option ℕ)} (h : SideOk n side)
    (v : ℕ → K) (bits a : ℕ) :
    ∑ s ∈ range n, indicator bits (sideCoef side s) a * v s =
      indicator bits (sideVal v side) a := by
  rw [← indicator_linear n (sideCoef side) v bits a]
  exact congrArg (fun m => indicator bits m a) (funext fun mask => (sideVal_eq_sum h v mask).symm)

/-- What the gate sum uses of a row of a group of degree `deg`, with `n` slots.

* A product has `deg` factors, `deg` is positive, and its slots exist.
* A run of bit products is in a group of degree 2, its slots exist, and every bit product of
  the run has the right operand of the first.
* A row of a selection is in a group of degree 3, and the slots of its sides exist. -/
def RowOk (n deg : ℕ) : GateRow → Prop
  | .product P => P.factors.size = deg ∧ 0 < deg ∧
      ∀ j, ∀ t ∈ (P.factors.getD j #[]).toList, t.slot < n
  | .bits run => deg = 2 ∧ (∀ b ∈ run, b.left < n ∧ b.right < n) ∧
      ∀ b ∈ run, b.right = (run.head?.map (·.right)).getD 0
  | .select _ r _ => deg = 3 ∧ SideOk n r.low ∧ SideOk n r.mid ∧ SideOk n r.high

/-- **A factor of a row is the linear form of its coefficients.** -/
theorem sum_rowCoef (w : ℕ → K) (mix : K) (v : ℕ → K) {n deg : ℕ} {row : GateRow}
    (h : RowOk n deg row) (j : ℕ) :
    ∑ s ∈ range n, rowCoef R w mix row j s * v s = rowVal R w mix v row j := by
  cases row with
  | product P =>
    obtain ⟨-, -, hs⟩ := h
    simp only [rowCoef, rowVal, mul_assoc, ← mul_sum]
    rw [termsVal_eq_sum R v _ _ (hs j)]
  | bits run =>
    obtain ⟨-, hs, -⟩ := h
    simp only [rowCoef, rowVal]
    by_cases h0 : j = 0
    · simp only [h0, ↓reduceIte]
      cases run with
      | nil => simp
      | cons a l =>
        have ha := (hs a (List.mem_cons_self ..)).2
        simp only [List.head?_cons, Option.map_some, Option.getD_some, Option.some.injEq,
          ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp only [mem_range, ha, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : j = 1
      · simp only [h1, ↓reduceIte]
        have hsum := sum_range_indicator v (fun b : Relation.BitProduct => b.left)
          (fun b => w b.eq) n run (fun b hb => (hs b hb).1)
        refine (sum_congr rfl fun s _ => mul_comm _ _).trans (hsum.trans ?_)
        exact congrArg List.sum (List.map_congr_left fun b _ => mul_comm _ _)
      · simp only [h1, ↓reduceIte, zero_mul, sum_const_zero]
  | select table r i =>
    obtain ⟨-, hl, hm, hh⟩ := h
    simp only [rowCoef, rowVal]
    by_cases h0 : j = 0
    · simp only [h0, ↓reduceIte]
      exact sum_indicator_sideCoef hl v 3 _
    · simp only [h0, ↓reduceIte]
      by_cases h1 : j = 1
      · simp only [h1, ↓reduceIte]
        exact sum_indicator_sideCoef hm v 3 _
      · simp only [h1, ↓reduceIte]
        by_cases h2 : j = 2
        · simp only [h2, ↓reduceIte, mul_assoc, ← mul_sum]
          refine congrArg (fun x => (w r.eq + w (r.eq + 1)) * x) ?_
          simp only [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [← sum_indicator_sideCoef hh v 4 h, mul_sum]
          exact sum_congr rfl fun s _ => mul_assoc _ _ _
        · simp only [h2, ↓reduceIte, zero_mul, sum_const_zero]

/-- **The product of the factors of a row.** -/
theorem prod_rowVal (w : ℕ → K) (mix : K) (v : ℕ → K) {n deg : ℕ} {row : GateRow}
    (h : RowOk n deg row) :
    ∏ j ∈ range deg, rowVal R w mix v row j = rowTotal R w mix v row := by
  cases row with
  | product P =>
    obtain ⟨hd, hpos, -⟩ := h
    subst hd
    simp only [rowVal, rowTotal]
    rw [prod_mul_distrib, prod_factorScale w P hpos, productVal,
      ← prod_range_getD (fun f : Array Relation.Term => termsVal R f.toList v) #[]
        P.factors.toList]
    simp [mul_comm, mul_assoc]
  | bits run =>
    obtain ⟨hd, -, hr⟩ := h
    subst hd
    rw [prod_range_succ, prod_range_one]
    simp only [rowVal, rowTotal, ↓reduceIte, one_ne_zero]
    cases run with
    | nil => simp
    | cons a l =>
      simp only [List.head?_cons, Option.map_some, Option.getD_some] at hr ⊢
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
      rw [hr b hb]
      ring
  | select table r i =>
    obtain ⟨hd, -, -, -⟩ := h
    subst hd
    rw [prod_range_succ, prod_range_succ, prod_range_one]
    simp only [rowVal, rowTotal, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]

/-- **The 64 rows of a selection row.** With weights that have the pair property and an even
first equation, the products of the rows sum to the first weight times the first coordinate
of what the row adds, plus the second weight times the second coordinate. -/
theorem sum_select {w : ℕ → K} {mix : K} (hw : PairWeights w mix) (v : ℕ → K)
    (table : Array ℕ) (r : Relation.SelectionRow) (he : r.eq % 2 = 0) :
    ∑ i ∈ range 64, rowTotal R w mix v (.select table r i) =
      w r.eq * selVal v table r 0 + w (r.eq + 1) * selVal v table r 16 := by
  have hp := hw r.eq he
  unfold selVal
  simp only [rowTotal, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  unfold mixed
  linear_combination (indicator 3 (sideVal v r.low) (i % 8) *
    indicator 3 (sideVal v r.mid) (i / 8) * indicator 4 (sideVal v r.high) h *
    (((table.getD (i * 32 + 16 + h) 0 : ℕ) : K) - ((table.getD (i * 32 + 0 + h) 0 : ℕ) : K))) * hp

end Row

/-! ## The groups -/

section Groups

variable {K : Type} [CommRing K] {p : Spec.Profile} {d : Dimensions} {R : Relation}

/-- The runs of bit products, in order, are the bit products. -/
theorem bitRuns_flatten (R : Relation) : R.bitRuns.flatten = R.bitProducts.toList :=
  List.flatten_splitBy _ _

/-- A run of bit products is made of bit products of the relation, all with the right operand
of the first. -/
theorem mem_bitRuns {run : List Relation.BitProduct} (h : run ∈ R.bitRuns) :
    (∀ b ∈ run, b ∈ R.bitProducts.toList) ∧
      ∀ b ∈ run, b.right = (run.head?.map (·.right)).getD 0 := by
  have hne := List.ne_nil_of_mem_splitBy h
  have hch := List.isChain_of_mem_splitBy h
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [← bitRuns_flatten]
    exact List.mem_flatten.mpr ⟨run, h, hb⟩
  · cases run with
    | nil => exact absurd rfl hne
    | cons a l =>
      intro b hb
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact chain_const (fun b : Relation.BitProduct => b.right) l a hch b hb

/-- The degree of the group of a run of products: the number of factors of its first. -/
def runDegree (run : List Relation.Product) : ℕ := (run.head?.map (·.factors.size)).getD 0

/-- The groups of the selections. -/
def selectionGroups (R : Relation) : List (ℕ × List GateRow) :=
  R.selections.toList.map fun s =>
    (3, s.rows.toList.flatMap fun row => (List.range 64).map (GateRow.select s.table row))

/-- The groups of a relation with no product. -/
theorem gateGroups_nil (h : R.runs = []) : R.gateGroups = selectionGroups R := by
  unfold Relation.gateGroups selectionGroups
  rw [h]
  rfl

/-- The groups of a relation with products. -/
theorem gateGroups_cons {run : List Relation.Product} {rest : List (List Relation.Product)}
    (h : R.runs = run :: rest) :
    R.gateGroups = ((runDegree run, run.map GateRow.product ++ R.bitRuns.map GateRow.bits) ::
      rest.map fun run => (runDegree run, run.map GateRow.product)) ++ selectionGroups R := by
  unfold Relation.gateGroups selectionGroups
  rw [h]
  rfl

/-- **The groups and the numbers of rows of the gate are those that the record counts.**
`Relation.groupRows` is what `Relation.dimensions` and so the test `wf` compare with the
dimensions of the profile. -/
theorem gateShape_eq (R : Relation) : R.gateShape = R.groupRows := by
  have hb : ((R.bitProducts.toList.map (·.right)).splitBy (· == ·)).length =
      R.bitRuns.length := by
    rw [splitBy_map, List.length_map]
    rfl
  have hsel : (selectionGroups R).map (fun g => (g.1, g.2.length)) =
      R.selections.toList.map fun s => (3, 64 * s.rows.size) := by
    unfold selectionGroups
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, length_flatMap_range, Array.length_toList]
  unfold Relation.gateShape Relation.groupRows
  dsimp only
  rw [hb]
  cases hruns : R.runs with
  | nil =>
    rw [gateGroups_nil hruns, hsel]
    rfl
  | cons run rest =>
    rw [gateGroups_cons hruns, List.map_append, hsel]
    simp only [List.map_cons, List.map_map, List.length_append, List.length_map, runDegree,
      Function.comp_def]

/-- **Every row of the gate has what the gate sum uses.** The relation passes the field test,
and if it has bit products its first run of products has degree 2 (`bitRowsOk`). Then every
group has a positive degree and every row of it is `RowOk` at that degree. -/
theorem gateGroups_ok (F : FieldFacts R) (X : ExtraFacts R) (hbits : R.bitRowsOk = true) :
    ∀ G ∈ R.gateGroups, 0 < G.1 ∧ ∀ row ∈ G.2, RowOk R.slots.size G.1 row := by
  have hprod : ∀ r ∈ R.runs, 0 < runDegree r ∧
      ∀ P ∈ r, RowOk R.slots.size (runDegree r) (.product P) := by
    intro r hr
    obtain ⟨hmem, P₀, hP₀, hhead, hdeg⟩ := mem_runs hr
    have hpos : 0 < P₀.factors.size := by
      have := F.product_degree P₀ (hmem P₀ hP₀)
      omega
    have hrd : runDegree r = P₀.factors.size := by
      unfold runDegree
      rw [hhead]
      rfl
    rw [hrd]
    exact ⟨hpos, fun P hP => ⟨hdeg P hP, hpos, factor_getD_slot F (hmem P hP)⟩⟩
  have hsel : ∀ G ∈ selectionGroups R, 0 < G.1 ∧ ∀ row ∈ G.2, RowOk R.slots.size G.1 row := by
    intro G hG
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hG
    refine ⟨by norm_num, fun row hrow => ?_⟩
    obtain ⟨r, hr, hrow⟩ := List.mem_flatMap.mp hrow
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨-, -, h3, h4, h5⟩ := X.row s hs r hr
    exact ⟨rfl, h3, h4, h5⟩
  intro G hG
  cases hruns : R.runs with
  | nil =>
    rw [gateGroups_nil hruns] at hG
    exact hsel G hG
  | cons run rest =>
    have hmem : ∀ r ∈ run :: rest, r ∈ R.runs := fun r hr => by rw [hruns]; exact hr
    rw [gateGroups_cons hruns] at hG
    rcases List.mem_append.mp hG with hG | hG
    · rcases List.mem_cons.mp hG with rfl | hG
      · obtain ⟨hpos, hP⟩ := hprod run (hmem run (List.mem_cons_self ..))
        refine ⟨hpos, fun row hrow => ?_⟩
        rcases List.mem_append.mp hrow with hrow | hrow
        · obtain ⟨P, hPm, rfl⟩ := List.mem_map.mp hrow
          exact hP P hPm
        · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hrow
          obtain ⟨hb, hright⟩ := mem_bitRuns hbr
          -- There is a bit product, so the first run has degree 2.
          have hne : R.bitProducts.isEmpty = false := by
            cases hbrn : br with
            | nil => exact absurd hbrn (List.ne_nil_of_mem_splitBy hbr)
            | cons b l =>
              have hbm := hb b (by rw [hbrn]; exact List.mem_cons_self ..)
              have hsz := Array.size_pos_of_mem (Array.mem_toList_iff.mp hbm)
              rw [Array.isEmpty_eq_false_iff]
              intro he
              rw [he] at hsz
              exact absurd hsz (by simp)
          have hall : (run.all fun P => P.factors.size == 2) = true := by
            unfold Relation.bitRowsOk at hbits
            rw [hne, hruns, Bool.false_or] at hbits
            exact hbits
          obtain ⟨-, P₀, hP₀, hhead, -⟩ := mem_runs (hmem run (List.mem_cons_self ..))
          have h2 : runDegree run = 2 := by
            unfold runDegree
            rw [hhead]
            have := List.all_eq_true.mp hall P₀ hP₀
            simpa using this
          refine ⟨h2, fun b hbm => ?_, hright⟩
          obtain ⟨-, -, h3, h4⟩ := X.bit b (hb b hbm)
          exact ⟨h3, h4⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hG
        obtain ⟨hpos, hP⟩ := hprod r (hmem r (List.mem_cons_of_mem _ hr))
        refine ⟨hpos, fun row hrow => ?_⟩
        obtain ⟨P, hPm, rfl⟩ := List.mem_map.mp hrow
        exact hP P hPm
    · exact hsel G hG

/-- **If the first group of the dimensions has degree 2, the test `bitRowsOk` holds.** For a
record that passes the test at dimensions whose groups start with 2, there is a first run of
products and it has degree 2: with no product every group would be a selection, of degree 3.
This is the case of the JS2 profile, whose groups are `[2, 3, 4, 5, 3]`. -/
theorem bitRowsOk_of_groups (hwf : R.WF p d) (h : d.groups.head? = some 2) :
    R.bitRowsOk = true := by
  obtain ⟨-, -, hd⟩ := wf_iff.mp hwf
  have hgroups : d.groups = R.gateGroups.map (·.1) := by
    rw [← hd]
    simp only [Relation.dimensions, ← gateShape_eq, Relation.gateShape, List.map_map]
    rfl
  rw [hgroups] at h
  unfold Relation.bitRowsOk
  cases hruns : R.runs with
  | nil =>
    exfalso
    rw [gateGroups_nil hruns] at h
    unfold selectionGroups at h
    rw [List.map_map] at h
    cases hs : R.selections.toList with
    | nil =>
      rw [hs] at h
      exact absurd h (by simp)
    | cons a l =>
      rw [hs] at h
      exact absurd h (by simp)
  | cons run rest =>
    rw [gateGroups_cons hruns] at h
    simp only [List.cons_append, List.map_cons, List.head?_cons, Option.some.injEq] at h
    obtain ⟨-, P₀, -, hhead, hdeg⟩ :=
      mem_runs (show run ∈ R.runs by rw [hruns]; exact List.mem_cons_self ..)
    have h0 : P₀.factors.size = 2 := by
      unfold runDegree at h
      rw [hhead] at h
      exact h
    rw [Bool.or_eq_true]
    refine Or.inr (List.all_eq_true.mpr fun P hP => ?_)
    rw [hdeg P hP, h0]
    rfl

/-- A row of the gate is a row of one of its groups. -/
theorem gateRow_eq_some {g r : ℕ} {row : GateRow} (h : gateRow R g r = some row) :
    ∃ G ∈ R.gateGroups, row ∈ G.2 := by
  unfold gateRow at h
  obtain ⟨G, hG, hr⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨G, List.mem_of_getElem? hG, List.mem_of_getElem? hr⟩

/-- The table of the gate at a row: the factor of the row on the slot values. -/
theorem table_gateOfExtra
    (hok : ∀ G ∈ R.gateGroups, 0 < G.1 ∧ ∀ row ∈ G.2, RowOk R.slots.size G.1 row)
    (pub v w : ℕ → K) (mix : K) (g j r : ℕ) :
    (gateOfExtra R pub w mix).table R.slots.size v g j r =
      ((gateRow R g r).map fun row => rowVal R w mix v row j).getD 0 := by
  unfold Gate.table gateOfExtra
  dsimp only
  cases hrow : gateRow R g r with
  | none => simp
  | some row =>
    obtain ⟨G, hG, hr⟩ := gateRow_eq_some hrow
    simp only [Option.map_some, Option.getD_some]
    exact sum_rowCoef R w mix v ((hok G hG).2 row hr) j

/-- The sum of the products of the rows of all groups: the weighted products, the weighted
products of the operands of the bit products, and the rows of the selections. -/
theorem sum_gateGroups (hbits : R.bitRowsOk = true) (w : ℕ → K) (mix : K) (v : ℕ → K) :
    (R.gateGroups.map fun G => (G.2.map (rowTotal R w mix v)).sum).sum =
      (R.products.toList.map fun P => w P.eq * productVal R v P).sum +
        (R.bitProducts.toList.map fun b => w b.eq * (v b.left * v b.right)).sum +
        (R.selections.toList.map fun s => (s.rows.toList.map fun r =>
          ∑ i ∈ range 64, rowTotal R w mix v (.select s.table r i)).sum).sum := by
  have hsel : ((selectionGroups R).map fun G => (G.2.map (rowTotal R w mix v)).sum).sum =
      (R.selections.toList.map fun s => (s.rows.toList.map fun r =>
        ∑ i ∈ range 64, rowTotal R w mix v (.select s.table r i)).sum).sum := by
    unfold selectionGroups
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    exact sum_map_flatMap_range 64 (GateRow.select s.table) (rowTotal R w mix v) s.rows.toList
  have hrun : ∀ run : List Relation.Product,
      ((run.map GateRow.product).map (rowTotal R w mix v)).sum =
        (run.map fun P => w P.eq * productVal R v P).sum := fun run => by
    rw [List.map_map]
    rfl
  have hbit : ((R.bitRuns.map GateRow.bits).map (rowTotal R w mix v)).sum =
      (R.bitProducts.toList.map fun b => w b.eq * (v b.left * v b.right)).sum := by
    rw [← bitRuns_flatten, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    rfl
  have hflat : R.runs.flatten = R.products.toList := List.flatten_splitBy _ _
  cases hruns : R.runs with
  | nil =>
    rw [hruns, List.flatten_nil] at hflat
    have hb : R.bitProducts.toList = [] := by
      unfold Relation.bitRowsOk at hbits
      rw [hruns, Bool.or_false, Array.isEmpty_iff] at hbits
      rw [hbits]
    rw [gateGroups_nil hruns, hsel, ← hflat, hb]
    simp only [List.map_nil, List.sum_nil, zero_add]
  | cons run rest =>
    rw [hruns, List.flatten_cons] at hflat
    rw [gateGroups_cons hruns, List.map_append, List.sum_append, hsel, ← hflat, List.map_cons,
      List.sum_cons, List.map_append, List.sum_append, hrun, hbit, List.map_append,
      List.sum_append, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    have hrest : (rest.map ((fun G : ℕ × List GateRow => (G.2.map (rowTotal R w mix v)).sum) ∘
        fun run => (runDegree run, run.map GateRow.product))).sum =
        (rest.map (List.sum ∘ List.map fun P => w P.eq * productVal R v P)).sum :=
      congrArg List.sum (List.map_congr_left fun run _ => hrun run)
    rw [hrest]
    ring

/-- The linear part of the gate without the optional section: the weighted linear parts of
the equations. -/
theorem linear_gateOf (F : FieldFacts R) (pub v w : ℕ → K) :
    (gateOf R pub w).linear R.slots.size v =
      ∑ i ∈ range R.equations.size,
        w i * termsVal R (R.equations.getD i default).linear.toList v := by
  unfold Gate.linear gateOf
  dsimp only
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < R.equations.size := mem_range.mp hi
  have hmem : R.equations.getD i default ∈ R.equations.toList := by simp [Array.getD, hi']
  rw [termsVal_eq_sum R v _ _ (F.linear_slot _ hmem), mul_sum]
  exact sum_congr rfl fun s _ => mul_assoc _ _ _

/-- The weighted sum of the equations without the optional section: the constant and the
linear part of the gate, and the weighted products. -/
theorem sum_equationVal (F : FieldFacts R) (pub v w : ℕ → K) :
    ∑ i ∈ range R.equations.size, w i * equationVal R pub v i =
      (gateOf R pub w).constant + (gateOf R pub w).linear R.slots.size v +
        (R.products.toList.map fun P => w P.eq * productVal R v P).sum := by
  have hprod := sum_range_indicator w (fun P : Relation.Product => P.eq) (productVal R v)
    R.equations.size R.products.toList F.product_eq
  have hpub := sum_range_indicator w (fun c : Relation.PublicCell => c.eq) (fun c => pub c.cell)
    R.equations.size R.publics.toList F.public_eq
  have hconst : (gateOf R pub w).constant =
      (∑ i ∈ range R.equations.size, w i * coeff K R (R.equations.getD i default).constant) -
        (R.publics.toList.map fun c => w c.eq * pub c.cell).sum := rfl
  simp only [equationVal, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [hprod, hpub, linear_gateOf F, hconst]
  ring

/-- The weighted sum of what the optional section adds to the equations. -/
theorem sum_extraVal (X : ExtraFacts R) (v w : ℕ → K) :
    ∑ i ∈ range R.equations.size, w i * extraVal R v i =
      (R.bitProducts.toList.map fun b => w b.eq * (v b.left * v b.right)).sum -
        (R.bitProducts.toList.map fun b => w b.eq * v b.out).sum +
        (R.selections.toList.map fun s => (s.rows.toList.map fun r =>
          w r.eq * selVal v s.table r 0 + w (r.eq + 1) * selVal v s.table r 16).sum).sum := by
  have hb1 := sum_range_indicator w (fun b : Relation.BitProduct => b.eq)
    (fun b => v b.left * v b.right) R.equations.size R.bitProducts.toList
    fun b hb => (X.bit b hb).1
  have hb2 := sum_range_indicator w (fun b : Relation.BitProduct => b.eq)
    (fun b => v b.out) R.equations.size R.bitProducts.toList fun b hb => (X.bit b hb).1
  have hbit : ∑ i ∈ range R.equations.size, w i * (R.bitProducts.toList.map fun b =>
      if b.eq = i then v b.left * v b.right - v b.out else 0).sum =
      (R.bitProducts.toList.map fun b => w b.eq * (v b.left * v b.right)).sum -
        (R.bitProducts.toList.map fun b => w b.eq * v b.out).sum := by
    rw [← hb1, ← hb2, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← sum_map_sub]
    refine congrArg (fun l : List K => w i * l.sum) (List.map_congr_left fun b _ => ?_)
    split <;> simp
  have hsel : ∑ i ∈ range R.equations.size, w i * (R.selections.toList.map fun s =>
      (s.rows.toList.map fun row => (if row.eq = i then selVal v s.table row 0 else 0) +
        (if row.eq + 1 = i then selVal v s.table row 16 else 0)).sum).sum =
      (R.selections.toList.map fun s => (s.rows.toList.map fun r =>
        w r.eq * selVal v s.table r 0 + w (r.eq + 1) * selVal v s.table r 16).sum).sum := by
    rw [sum_range_mul_list_sum]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    rw [sum_range_mul_list_sum]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    obtain ⟨-, h1, -⟩ := X.row s hs r hr
    have h0 : r.eq < R.equations.size := Nat.lt_of_succ_lt h1
    simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, Finset.sum_ite_eq, mem_range, h0,
      h1, ↓reduceIte]
  unfold extraVal
  simp only [mul_add, sum_add_distrib]
  rw [hbit, hsel]

/-- The linear part of the gate with the optional section: that of the gate without it, minus
the weighted outputs of the bit products. -/
theorem linear_gateOfExtra (X : ExtraFacts R) (pub v w : ℕ → K) (mix : K) :
    (gateOfExtra R pub w mix).linear R.slots.size v =
      (gateOf R pub w).linear R.slots.size v -
        (R.bitProducts.toList.map fun b => w b.eq * v b.out).sum := by
  have hout := sum_range_indicator v (fun b : Relation.BitProduct => b.out) (fun b => w b.eq)
    R.slots.size R.bitProducts.toList fun b hb => (X.bit b hb).2.1
  unfold Gate.linear gateOfExtra
  dsimp only
  simp only [sub_mul, sum_sub_distrib]
  refine congrArg (fun x => _ - x) ?_
  refine (sum_congr rfl fun s _ => mul_comm _ _).trans (hout.trans ?_)
  exact congrArg List.sum (List.map_congr_left fun b _ => mul_comm _ _)

/-- **The gate sum of the batch, with the optional section.** Let `R` pass the test at the
profile `p` and the dimensions `d`, and let its first run of products have degree 2 if it has
bit products (`bitRowsOk`). If every equation of `R`, with its bit products and its selection
rows, has value zero on the slot values `v` and the public cells `pub`
(`PallasHoldsExtra`), then for all weights `w` that have the pair property with `mix`, the
gate sum of `gateOfExtra R pub w mix` on `v`, over the groups and the rounds of `d`, is minus
its constant and its linear part. This is `hrel` of the circuit records for the gate
`gateOfExtra`.

No hypothesis says that a slot is 0 or 1, or that the entries of a side of a selection row
are the subset monomials of its index bits: the rows are linear forms in every entry, and the
identity is algebra. What the test gives is listed at `ExtraFacts` and `gateShape_eq`. -/
theorem gateSum_gateOfExtra (hwf : R.WF p d) (hbits : R.bitRowsOk = true) {pub v : ℕ → K}
    (hv : PallasHoldsExtra R pub v) {w : ℕ → K} {mix : K} (hw : PairWeights w mix) :
    gateSum d.groups d.rounds ((gateOfExtra R pub w mix).table R.slots.size v) =
      -(gateOfExtra R pub w mix).constant -
        (gateOfExtra R pub w mix).linear R.slots.size v := by
  obtain ⟨hf, -, hd⟩ := wf_iff.mp hwf
  have F := fieldFacts hf
  have X := extraFacts hf
  have hok := gateGroups_ok F X hbits
  have hshape : R.groupRows = R.gateGroups.map fun g => (g.1, g.2.length) :=
    (gateShape_eq R).symm
  have hgroups : d.groups = R.gateGroups.map (·.1) := by
    rw [← hd]
    simp only [Relation.dimensions, hshape, List.map_map]
    rfl
  have hrounds : ∀ G ∈ R.gateGroups, G.2.length ≤ 2 ^ d.rounds := by
    intro G hG
    have hr : d.rounds = R.groupRows.foldl (fun r g => max r (ceilLg g.2)) 0 := by
      rw [← hd]
      rfl
    rw [hr, hshape]
    refine le_trans (le_two_pow_ceilLg _) (Nat.pow_le_pow_right (by norm_num) ?_)
    exact (le_foldl_max (fun g : ℕ × ℕ => ceilLg g.2) _ 0).2 (G.1, G.2.length)
      (List.mem_map.mpr ⟨G, hG, rfl⟩)
  -- The gate sum is the sum of the products of the rows.
  have hgs : gateSum d.groups d.rounds ((gateOfExtra R pub w mix).table R.slots.size v) =
      (R.gateGroups.map fun G => (G.2.map (rowTotal R w mix v)).sum).sum := by
    unfold gateSum
    rw [hgroups, List.length_map,
      ← sum_range_getElem? (fun G : ℕ × List GateRow => (G.2.map (rowTotal R w mix v)).sum)
        R.gateGroups R.gateGroups.length le_rfl]
    refine sum_congr rfl fun g hg => ?_
    have hg' : g < R.gateGroups.length := mem_range.mp hg
    have hget : R.gateGroups[g]? = some R.gateGroups[g] := List.getElem?_eq_getElem hg'
    have hmem : R.gateGroups[g] ∈ R.gateGroups := List.getElem_mem hg'
    have hdeg : (R.gateGroups.map (·.1)).getD g 0 = R.gateGroups[g].1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hget]
      rfl
    rw [hget, hdeg]
    simp only [Option.map_some, Option.getD_some]
    rw [← sum_range_getElem? (rowTotal R w mix v) R.gateGroups[g].2 (2 ^ d.rounds)
      (hrounds _ hmem)]
    refine sum_congr rfl fun i _ => ?_
    have hrow : gateRow R g i = R.gateGroups[g].2[i]? := by
      unfold gateRow
      rw [hget]
      rfl
    simp only [table_gateOfExtra hok, hrow]
    cases hi : R.gateGroups[g].2[i]? with
    | none => exact prod_eq_zero (mem_range.mpr (hok _ hmem).1) (by simp)
    | some row =>
      simp only [Option.map_some, Option.getD_some]
      exact prod_rowVal R w mix v ((hok _ hmem).2 row (List.mem_of_getElem? hi))
  -- The rows of the selections, by pairs of equations.
  have hsel : (R.selections.toList.map fun s => (s.rows.toList.map fun r =>
      ∑ i ∈ range 64, rowTotal R w mix v (.select s.table r i)).sum).sum =
      (R.selections.toList.map fun s => (s.rows.toList.map fun r =>
        w r.eq * selVal v s.table r 0 + w (r.eq + 1) * selVal v s.table r 16).sum).sum :=
    congrArg List.sum (List.map_congr_left fun s hs =>
      congrArg List.sum (List.map_congr_left fun r hr =>
        sum_select R hw v s.table r (X.row s hs r hr).1))
  -- The weighted sum of the equations.
  have hsum : ∑ i ∈ range R.equations.size, w i * equationValExtra R pub v i = 0 :=
    sum_eq_zero fun i hi => by rw [hv i (mem_range.mp hi), mul_zero]
  simp only [equationValExtra, mul_add, sum_add_distrib] at hsum
  rw [sum_equationVal F, sum_extraVal X] at hsum
  have hconst : (gateOfExtra R pub w mix).constant = (gateOf R pub w).constant := rfl
  rw [hgs, sum_gateGroups hbits, hsel, linear_gateOfExtra X, hconst]
  linear_combination hsum

/-- **The gate sum at an equation point, with the optional section.** The weights are those
of the equation point `e` and the coordinate mix is its first coordinate, which have the pair
property (`pairWeights_eqWeight`). -/
theorem gateSum_gateExtra {m : ℕ} (hwf : R.WF p d) (hbits : R.bitRowsOk = true)
    {pub v : ℕ → K} (hv : PallasHoldsExtra R pub v) (e : Fin (m + 1) → K) :
    gateSum d.groups d.rounds ((gateExtra R pub e).table R.slots.size v) =
      -(gateExtra R pub e).constant - (gateExtra R pub e).linear R.slots.size v :=
  gateSum_gateOfExtra hwf hbits hv (pairWeights_eqWeight e)

/-! ## A record with no optional section -/

/-- Without the optional section, the groups are the runs of products. -/
theorem gateGroups_plain (h : R.plain = true) :
    R.gateGroups = R.runs.map fun run => (runDegree run, run.map GateRow.product) := by
  simp only [Relation.plain, Bool.and_eq_true, Array.isEmpty_iff] at h
  have hb : R.bitRuns = [] := by
    unfold Relation.bitRuns
    rw [h.1]
    rfl
  have hs : selectionGroups R = [] := by
    unfold selectionGroups
    rw [h.2]
    rfl
  cases hruns : R.runs with
  | nil =>
    rw [gateGroups_nil hruns, hs]
    rfl
  | cons run rest =>
    rw [gateGroups_cons hruns, hs, hb, List.append_nil, List.map_nil, List.append_nil]
    rfl

/-- Without the optional section, the rows of the gate are the products. -/
theorem gateRow_plain (h : R.plain = true) (g r : ℕ) :
    gateRow R g r = (row R g r).map GateRow.product := by
  unfold gateRow row
  rw [gateGroups_plain h, List.getElem?_map]
  cases R.runs[g]? with
  | none => rfl
  | some run =>
    simp only [Option.map_some, Option.bind_some]
    exact List.getElem?_map

/-- **For a record with no bit product and no selection, the gate with the optional section
is the gate without it**, whatever the coordinate mix. -/
theorem gateOfExtra_of_plain (h : R.plain = true) (pub w : ℕ → K) (mix : K) :
    gateOfExtra R pub w mix = gateOf R pub w := by
  have hb : R.bitProducts.toList = [] := by
    simp only [Relation.plain, Bool.and_eq_true, Array.isEmpty_iff] at h
    rw [h.1]
  have hw : (fun s => (gateOf R pub w).words s -
      (R.bitProducts.toList.map fun b => if b.out = s then w b.eq else 0).sum) =
      (gateOf R pub w).words := by
    funext s
    rw [hb, List.map_nil, List.sum_nil, sub_zero]
  have hc : (fun g j r s => ((gateRow R g r).map fun row => rowCoef R w mix row j s).getD 0) =
      (gateOf R pub w).coef := by
    funext g j r s
    rw [gateRow_plain h, Option.map_map]
    rfl
  unfold gateOfExtra
  rw [hw, hc]

end Groups

/-! ## Slots of width 1 -/

section Width

variable {R : Relation}

/-- **A slot of width 1 has the value 0 or 1 on every grid.** `b` are the bits of the grid;
the value is the integer of the slot as the statements of this directory read it. -/
theorem slot_le_one (b : ℕ → Bool) {s : ℕ} (h : R.slotWidth s = 1) :
    ((R.slots[s]?).map fun x => bitsVal b x.bit x.width).getD 0 ≤ 1 := by
  unfold Relation.slotWidth at h
  cases hs : R.slots[s]? with
  | none => exact Nat.zero_le 1
  | some x =>
    rw [hs] at h
    simp only [Option.map_some, Option.getD_some] at h ⊢
    rw [h, bitsVal_one]
    split
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1

/-- What the test `extraBits` says: the three slots of each bit product and every slot of a
side of a selection row have width 1. -/
theorem extraBits_width (h : R.extraBits = true) :
    (∀ bp ∈ R.bitProducts.toList, R.slotWidth bp.out = 1 ∧ R.slotWidth bp.left = 1 ∧
      R.slotWidth bp.right = 1) ∧
    ∀ s ∈ R.selections.toList, ∀ r ∈ s.rows.toList, ∀ x,
      some x ∈ r.low ++ r.mid ++ r.high → R.slotWidth x = 1 := by
  simp only [Relation.extraBits, Bool.and_eq_true, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at h
  refine ⟨fun bp hbp => ?_, fun s hs r hr x hx => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h.1 bp (Array.mem_toList_iff.mp hbp)
    exact ⟨h1, h2, h3⟩
  · have := h.2 s (Array.mem_toList_iff.mp hs) r (Array.mem_toList_iff.mp hr) (some x) hx
    simpa using this

/-- **With the test `extraBits`, every slot that the optional section names is 0 or 1 on
every grid**: the output and the operands of each bit product, and every entry of a side of a
selection row. -/
theorem extraBits_le_one (h : R.extraBits = true) (b : ℕ → Bool) :
    (∀ bp ∈ R.bitProducts.toList, ∀ s ∈ [bp.out, bp.left, bp.right],
      ((R.slots[s]?).map fun x => bitsVal b x.bit x.width).getD 0 ≤ 1) ∧
    ∀ s ∈ R.selections.toList, ∀ r ∈ s.rows.toList, ∀ x,
      some x ∈ r.low ++ r.mid ++ r.high →
        ((R.slots[x]?).map fun y => bitsVal b y.bit y.width).getD 0 ≤ 1 := by
  obtain ⟨hb, hs⟩ := extraBits_width h
  refine ⟨fun bp hbp s hsm => ?_, fun s hsel r hr x hx => slot_le_one b (hs s hsel r hr x hx)⟩
  obtain ⟨h1, h2, h3⟩ := hb bp hbp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
  rcases hsm with rfl | rfl | rfl
  · exact slot_le_one b h1
  · exact slot_le_one b h2
  · exact slot_le_one b h3

end Width

end PQZcash.Hinoki.ZK.RelationModel

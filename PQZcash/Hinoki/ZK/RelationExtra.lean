module

public import PQZcash.Hinoki.ZK.RelationEval

@[expose] public section

/-!
# The optional section of a relation record: bit products and selections

The record of the key switch relation has an empty optional section. The record of the
join-split relation has bit products and one point selection, and `Relation.evalField`,
`PallasHolds` and `Holds` leave them out. This file has what is stated about them so far.

* `evalFieldExtra_of_plain`: for a record with no bit product and no selection, the evaluator
  with the optional section (`Relation.evalFieldExtra`) is `Relation.evalField`.
* `extraVal`, `equationValExtra`, `PallasHoldsExtra`: the equations with the optional section,
  over a commutative ring. A bit product `(eq, out, left, right)` adds `left * right - out` to
  equation `eq`. A selection row adds to its two equations the two coordinates of a table
  entry, weighted by the indicators of its ten index bits; the indicators come from the
  subset monomials of the bits by inclusion and exclusion (`indStep`, `indicator`).
* `pallasHoldsExtra_iff_of_plain`: for a record with no bit product and no selection,
  `PallasHoldsExtra` is `PallasHolds`.

## What is shown elsewhere, and what is not

`PallasHoldsExtra` was written by reading `FieldRelation.readExtra`,
`FieldRelation.readSelection` and `FieldRelation.indicators`, and so was the evaluator
`Relation.evalFieldExtra`. `RelationExtraEval.lean` proves that the evaluator decides
`PallasHoldsExtra`, and `RelationSatisfiesExtra.lean` that `PallasHoldsExtra` holds on every
witness that `Spec.Satisfies` accepts, for the record of the sections. `PallasHoldsExtra` is
STATEMENT-LEVEL for those theorems and for `gateSum_gateOfExtra`.

The gate for the optional section is not in this file: `gateOf` leaves it out.
`RelationGateExtra.lean` defines `gateOfExtra` and derives its gate sum, `hrel` of the
join-split circuit record, from `PallasHoldsExtra`.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)

/-! ## A record with no optional section -/

/-- With no bit product and no selection, nothing is added to the sums. -/
theorem extraSums_of_plain {R : Relation} (h : R.plain = true) (vals acc : Array ℕ) :
    R.extraSums vals acc = acc := by
  unfold Relation.plain at h
  rw [Bool.and_eq_true, Array.isEmpty_iff, Array.isEmpty_iff] at h
  unfold Relation.extraSums
  rw [h.1, h.2]
  rfl

/-- **For a record with no bit product and no selection, the evaluator with the optional
section is the evaluator without it.** -/
theorem evalFieldExtra_of_plain {R : Relation} (h : R.plain = true) (pub : ℕ → ℕ)
    (grid : ByteArray) : R.evalFieldExtra pub grid = R.evalField pub grid := by
  unfold Relation.evalFieldExtra Relation.evalField
  dsimp +zetaHave only
  rw [extraSums_of_plain h]

/-! ## The optional section in the model -/

variable {K : Type} [CommRing K] (R : Relation)

/-- One pass of inclusion and exclusion, on index bit `b`: an entry whose mask has bit `b`
stays, and an entry whose mask lacks it loses the entry of the mask with the bit. On the
subset monomials of Boolean index bits, after a pass on every bit, entry `a` is the indicator
that the bits are exactly those of `a`. -/
def indStep (b : ℕ) (m : ℕ → K) (mask : ℕ) : K :=
  if mask.testBit b then m mask else m mask - m (mask + 2 ^ b)

/-- The indicators of `bits` index bits from their subset monomials `m`: a pass of
`indStep` on each bit, lowest first (`FieldRelation.indicators`). -/
def indicator (bits : ℕ) (m : ℕ → K) : ℕ → K :=
  (List.range bits).foldl (fun m b => indStep b m) m

/-- Entry `mask` of one side of a selection row on the slot values `v`: the value of its slot,
and zero for an absent entry or outside the side. -/
def sideVal (v : ℕ → K) (side : Array (Option ℕ)) (mask : ℕ) : K :=
  ((side.getD mask none).map v).getD 0

/-- One coordinate of what a selection row adds: the sum over `j < 64` and `h < 16` of the
indicators of the low bits at `j % 8`, of the middle bits at `j / 8` and of the high bits at
`h`, times entry `32 * j + off + h` of the table. `off` is 0 for the first equation of the
pair and 16 for the second. -/
def selVal (v : ℕ → K) (table : Array ℕ) (row : Relation.SelectionRow) (off : ℕ) : K :=
  ∑ j ∈ Finset.range 64, ∑ h ∈ Finset.range 16,
    indicator 3 (sideVal v row.low) (j % 8) * indicator 3 (sideVal v row.mid) (j / 8) *
      indicator 4 (sideVal v row.high) h * ((table.getD (j * 32 + off + h) 0 : ℕ) : K)

/-- What the optional section adds to equation `i` on the slot values `v`: `left * right - out`
for each bit product of the equation, and for each selection row the coordinate of its pair
that is equation `i`. -/
def extraVal (v : ℕ → K) (i : ℕ) : K :=
  (R.bitProducts.toList.map fun b =>
      if b.eq = i then v b.left * v b.right - v b.out else 0).sum +
    (R.selections.toList.map fun s => (s.rows.toList.map fun row =>
      (if row.eq = i then selVal v s.table row 0 else 0) +
        (if row.eq + 1 = i then selVal v s.table row 16 else 0)).sum).sum

/-- The value of equation `i` with the bit products and the selections of the optional
section. -/
def equationValExtra (pub v : ℕ → K) (i : ℕ) : K := equationVal R pub v i + extraVal R v i

/-- Every equation of the relation, with the bit products and the selections of the optional
section, has value zero on the slot values `v` and the public cells `pub`. This is the field
relation that `FieldRelation.check` enforces, as read from `FieldRelation.readExtra`; see the
module documentation for what relates it to the specification.

It is the equations and nothing else. It does not say that an operand of a bit product or an
entry of a selection row is 0 or 1; the Rust compiler gives such a slot width 1, and this
statement has no clause for it. It does not say that the entries of a side of a selection row
are the subset monomials of its index bits, or that entry 0 is one. For an arbitrary record it
is also weaker than the specification in what it ignores: a bit product or a selection row
whose equation is out of range adds nothing, a slot out of range has the value of `v` there
(the theorems use a `v` that is zero there), and a selection row with an odd equation index is
read like one with an even index. The specification and the test `Relation.fieldOk` reject
all three. -/
def PallasHoldsExtra (pub v : ℕ → K) : Prop :=
  ∀ i < R.equations.size, equationValExtra R pub v i = 0

/-- With no bit product and no selection, the optional section adds nothing. -/
theorem extraVal_of_plain (h : R.plain = true) (v : ℕ → K) (i : ℕ) : extraVal R v i = 0 := by
  unfold Relation.plain at h
  rw [Bool.and_eq_true, Array.isEmpty_iff, Array.isEmpty_iff] at h
  unfold extraVal
  rw [h.1, h.2]
  simp

/-- **For a record with no bit product and no selection, `PallasHoldsExtra` is
`PallasHolds`.** -/
theorem pallasHoldsExtra_iff_of_plain (h : R.plain = true) (pub v : ℕ → K) :
    PallasHoldsExtra R pub v ↔ PallasHolds R pub v := by
  unfold PallasHoldsExtra PallasHolds equationValExtra
  refine forall₂_congr fun i _ => ?_
  rw [extraVal_of_plain R h, add_zero]

end PQZcash.Hinoki.ZK.RelationModel

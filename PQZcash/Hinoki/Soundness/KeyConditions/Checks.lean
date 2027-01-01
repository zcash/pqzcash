module

public import PQZcash.Hinoki.Key
meta import PQZcash.Hinoki.Key

@[expose] public section

/-!
# The conditions on a key, as checks

The soundness lemmas of the third and of the fourth stage take three properties of the key as
hypotheses. A compiled circuit of halo2's compiler is meant to have them, and the verifier
checks none. The functions here check them. Each reads the part of the key that it is about
once, so it runs in time linear in that part.

| Here | Whether | The hypothesis |
| --- | --- | --- |
| `Relation.productsHaveForms` | every product has a form | `Pallas.ProductsHaveForms` |
| `Relation.evenEquations` | each query's first equation is even | `Pallas.Lookup.EvenEquations` |
| `Relation.slotsCounted` | the bit sumcheck counts every slot's bits | `Bitz.Bridge.SlotsCounted` |
| `Relation.ownEquations` | no two queries of a selection share one | `Pallas.Lookup.OwnEquations` |

`Key.soundnessConditions` is the first three together, with the key's own layout for the last.
The fourth is a hypothesis of what the two equations of a query mean (`Pallas.Lookup.plain_of_added`
in `PQZcash/Hinoki/Soundness/Lookup/Equations.lean`), and not of the top theorems.

A compiled circuit that `Relation.parse` returns passes the first two: the reader refuses a
product with fewer than two forms and a query on an odd equation
(`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`). `Relation.evenEquations` is defined with
the reader, in `PQZcash/Hinoki/Relation/Bytes.lean`. The third is about the key's layout, and
no reader checks it: halo2's compiler places every slot among the counted bits by the way it
allots them, and no line of it tests that.

Without the third the two verifiers differ as well. For a slot with a limb outside the witness
grid, halo2's indexes its table of weights out of range (`evaluate_weights`,
`proof/reductions/fp64_bit_sumcheck.rs:228`), and the Lean one counts the limb for nothing
(`weightColumns`, in `PQZcash/Hinoki/BitWeights.lean`). A key that passes the check has no such
slot.

This file has the functions and no proof, so that a program which runs them imports none:
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs them on the Recovery key.
`PQZcash/Hinoki/Soundness/KeyConditions.lean` proves that each of the first three holds exactly
when its hypothesis does, and `PQZcash/Hinoki/Soundness/Lookup/Checks.lean` the fourth.

## What is checked

`§ Small cases` evaluates each check, when this file is built, on a compiled circuit that has
the property and on one that does not. Nothing is proved here.
-/

namespace PQZcash.Hinoki

namespace Relation

/-- Whether every product has a form. In halo2 a product has two forms at least, by its type,
and `Relation.parse` refuses a product with fewer (`Relation.productsHaveTwoForms`). -/
def productsHaveForms (r : Relation) : Bool :=
  r.products.all fun product => !product.forms.isEmpty

/-- Whether each number of a list is less than the next one. -/
def increasing : List ℕ → Bool
  | first :: second :: rest => decide (first < second) && increasing (second :: rest)
  | _ => true

/-- Whether each query of a point selection has its own equations: no two queries of one
selection have the same first equation. halo2's compiler gives each query two new equations
(`split_lookup`), and neither `Relation.parse` nor halo2's verifier checks it. It sorts each
selection's first equations and compares each with the next, so it runs in time `n log n` in
the number of queries. -/
def ownEquations (r : Relation) : Bool :=
  r.selections.all fun selection =>
    increasing ((selection.rows.map (·.equation)).mergeSort fun a b => decide (a ≤ b))

end Relation

/-- The number of bits, from the first of the grid, that the bit sumcheck takes from the
witness: the bits of the grid that are before the pads, in the columns that the integer folds
are over. The bit `a` is in the column `a / rows`, so the bits of the first `activeColumns`
columns are those below `activeColumns * rows`. -/
def BitzLayout.countedBits (l : BitzLayout) : ℕ :=
  min (2 ^ l.grid.logBits) (min l.firstBit (l.activeColumns * l.grid.rows))

/-- Whether every bit of every slot is among the bits that the bit sumcheck takes from the
witness (`BitzLayout.countedBits`): a slot with a bit ends at or before the last of them. The
bit sumcheck sums over those bits alone, so it says nothing of a slot's bit elsewhere. -/
def Relation.slotsCounted (r : Relation) (layout : BitzLayout) : Bool :=
  let counted := layout.countedBits
  r.slots.all fun slot => slot.width == 0 || slot.bit + slot.width ≤ counted

namespace Key

/-- Whether the bit sumcheck counts every bit of every slot, for the layout of the key
(`Key.bitz?`). A key without a layout passes: its BitZ reduction leaves no claim, whatever the
proof (`Key.bitzReductionUsing`). -/
def slotsCounted (key : Key) : Bool := key.bitz?.all key.relation.slotsCounted

/-- **Whether a key meets the conditions that the soundness lemmas take of it**: every product
has a form, the first equation of each query of a point selection is even, and the bit sumcheck
counts every bit of every slot. It reads the products, the queries and the slots once each. -/
def soundnessConditions (key : Key) : Bool :=
  key.relation.productsHaveForms && key.relation.evenEquations && key.slotsCounted

end Key

/-! ## Small cases

Each check on a compiled circuit that has its property and on one that does not: `#guard`
evaluates them when this file is built. The circuits are the small one of
`PQZcash/Hinoki/Relation/Bytes.lean` and the one with the numbers of the Recovery circuit of
`PQZcash/Hinoki/Layout.lean`, each changed in one part. These are tests and prove nothing. -/

namespace Relation

-- The small circuit has one product, of three forms, and one query, on the equation 0.
#guard testRelation.productsHaveForms
#guard testRelation.evenEquations

/-- The small circuit with no form in its product. -/
def testFormless : Relation :=
  { testRelation with products := #[{ equation := 0, forms := [], coefficient := 5 }] }

-- A product with no form fails the check.
#guard !testFormless.productsHaveForms

/-- The small circuit with a third equation, and with its query on the equations 1 and 2. -/
def testOdd : Relation :=
  { testRelation with
    equations := testRelation.equations.push { constant := 0, linear := [] }
    selections := testRelation.selections.map fun selection =>
      { selection with rows := selection.rows.map fun row => { row with equation := 1 } } }

-- A query whose first equation is odd fails the check.
#guard !testOdd.evenEquations

-- The small circuit's one query has its own equations.
#guard testRelation.ownEquations

/-- The small circuit with its query twice. -/
def testTwice : Relation :=
  { testRelation with
    selections := testRelation.selections.map fun selection =>
      { selection with rows := selection.rows ++ selection.rows } }

-- Two queries on the same equations fail the check, and two on different ones pass it.
#guard !testTwice.ownEquations
#guard ({ testRelation with
    selections := testRelation.selections.map fun selection =>
      { selection with rows := selection.rows
        ++ selection.rows.map fun row => { row with equation := 2 } } } : Relation).ownEquations
#guard increasing [0, 2, 4] && !increasing [0, 4, 2] && !increasing [2, 2]

/-- A layout on a grid of 8 columns of 128 bits. The witness ends at the bit 512, and the
integer folds are over the first two columns, so the bit sumcheck counts the first 256 bits. -/
def testLayout : BitzLayout where
  grid := { logRows := 7, logColumns := 3 }
  firstBit := 512
  pallas := { messages := 0, products := 0, gateRounds := 0 }
  activeColumns := 2
  columnBits := 1

/-- The small circuit with one slot more. -/
def testWithSlot (bit width : ℕ) : Relation :=
  { testRelation with slots := testRelation.slots.push { bit := bit, width := width } }

-- The two slots of the small circuit are the bits 0 to 11, which are counted. So is a slot that
-- ends with the second column, and a slot without a bit, wherever it is.
#guard testLayout.countedBits = 256
#guard testRelation.slotsCounted testLayout
#guard (testWithSlot 250 6).slotsCounted testLayout
#guard (testWithSlot 5000 0).slotsCounted testLayout

-- A slot with a bit in the third column is refused: the folds are not over it.
#guard !(testWithSlot 250 7).slotsCounted testLayout
#guard !(testWithSlot 256 1).slotsCounted testLayout

-- With folds over every column, a slot is refused if it has a bit of the pads, which are from
-- the bit 512 on.
#guard (testWithSlot 506 6).slotsCounted { testLayout with activeColumns := 8 }
#guard !(testWithSlot 506 7).slotsCounted { testLayout with activeColumns := 8 }

-- A slot is refused if it has a bit past the grid, whatever the layout says of the witness.
#guard !(testWithSlot 1020 5).slotsCounted { testLayout with firstBit := 2048, activeColumns := 16 }

end Relation

namespace Key

/-- The key with the numbers of the Recovery key, with one slot more. -/
def testWithSlot (bit width : ℕ) : Key :=
  { testRecoveryKey with
    relation := { testRecovery with
      slots := testRecovery.slots.push { bit := bit, width := width } } }

-- The key with the numbers of the Recovery key meets the conditions: its slots are the bits 0
-- to 19, its products have two forms or more, and its queries are on the equation 0.
#guard testRecoveryKey.soundnessConditions

-- Its integer folds are over 44 columns of `2 ^ 16` bits, which hold the arithmetic witness. A
-- slot that ends with them is taken, and a slot with a bit of the binary witness, which starts
-- in the next column, is refused.
#guard (testRecoveryKey.bitz?.map (·.countedBits)) = some (44 * 2 ^ 16)
#guard (testWithSlot (44 * 2 ^ 16 - 20) 20).soundnessConditions
#guard !(testWithSlot (44 * 2 ^ 16 - 20) 21).soundnessConditions

-- With a product that has no form, or with a query on the equations 1 and 2, it is refused.
#guard !({ testRecoveryKey with
  relation := { testRecovery with
    products := testRecovery.products.push { equation := 0, forms := [], coefficient := 0 } } }
      : Key).soundnessConditions
#guard !({ testRecoveryKey with
  relation := { testRecovery with
    selections := #[{
      coefficients := []
      rows := [{ equation := 1, low := [], middle := [], high := [] }] }] } }
        : Key).soundnessConditions

-- A key without a layout passes the check of the slots, whatever its slots. Here the slot has
-- a bit of the binary witness, and the key's grid is not the one that key generation gives the
-- circuit.
#guard ({ testWithSlot (44 * 2 ^ 16) 1 with logBits := 23 } : Key).bitz?.isNone
#guard ({ testWithSlot (44 * 2 ^ 16) 1 with logBits := 23 } : Key).slotsCounted

end Key

end PQZcash.Hinoki

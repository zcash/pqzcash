module

public import PQZcash.Hinoki.Soundness.Join.Bitz
public import PQZcash.Hinoki.Soundness.KeyConditions.Checks
public import PQZcash.Hinoki.Soundness.Pallas.Stage

@[expose] public section

/-!
# The conditions on a key

The lemmas of the third and of the fourth stage take three properties of the key as hypotheses.
This file proves that each holds exactly when a check of
`PQZcash/Hinoki/Soundness/KeyConditions/Checks.lean` passes. So a program decides them for a
given key, by reading the key once.

## The three conditions

* `Pallas.ProductsHaveForms`: every product has a form. The third stage's identity of the gate
  claim takes it (`Pallas.gate_claim_eq_batch`). Its check is `Relation.productsHaveForms`.
* `Pallas.Lookup.EvenEquations` of each point selection: the first equation of each query is
  even. The tables of the point selections take it, to fit the batch (`Pallas.fit_of_batch`).
  Its check is `Relation.evenEquations`.
* `Bitz.Bridge.SlotsCounted`: every bit of every slot is in the grid, before the pads, and in a
  column that the integer folds are over. The step of the fourth stage takes it, for the layout
  of the key (`Bitz.Join.pallasClaim_or_mem`). Its check is `Relation.slotsCounted`, which
  compares the end of each slot with the number of those bits, `BitzLayout.countedBits`.

`Key.soundnessConditions` is the three checks together. It holds exactly when the three
hypotheses do, the last for the layout that `Key.bitz?` gives (`Key.soundnessConditions_iff`).
`§ A lemma that takes one` applies the step of the fourth stage to a key that passes.

## What is proved, and what is not

Proved: each check holds exactly when its hypothesis does (`Relation.productsHaveForms_iff`,
`Relation.evenEquations_iff`, `Relation.slotsCounted_iff`, `Key.slotsCounted_iff`,
`Key.soundnessConditions_iff`).

Proved elsewhere: a compiled circuit that `Relation.parse` returns meets the first two
conditions (`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`), so for a key that is read
from its bytes the check is the check of the slots
(`PQZcash/Hinoki/Soundness/KeyConditions/Read.lean`).

Not proved: that a key meets the third. `Relation.parse` compares no slot with a layout. For a
given key the check is computed, as `PQZcash/Hinoki/Fixtures/KeyCheck.lean` computes it for
the Recovery key, and that is a computation and not a theorem.
-/

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta (PallasBaseField)
open PQZcash.Hinoki.Bitz (Bridge.SlotsCounted Bridge.slotAt)

/-! ## The products and the queries -/

namespace Relation

/-- The check of the products holds exactly when every product has a form. -/
theorem productsHaveForms_iff (r : Relation) :
    r.productsHaveForms = true ↔ Pallas.ProductsHaveForms r := by
  rw [productsHaveForms, Array.all_eq_true_iff_forall_mem]
  simp [Pallas.ProductsHaveForms]

/-- The check of the queries holds exactly when the first equation of each query of each point
selection is even. -/
theorem evenEquations_iff (r : Relation) :
    r.evenEquations = true
      ↔ ∀ selection ∈ r.selections.toList, Pallas.Lookup.EvenEquations selection := by
  rw [evenEquations, Array.all_eq_true_iff_forall_mem]
  simp [Pallas.Lookup.EvenEquations]

end Relation

/-! ## The slots -/

/-- A bit is below `countedBits` exactly when it is in the grid, before the pads, and in a
column that the integer folds are over: the bit `a` is in the column `a / rows`. -/
theorem BitzLayout.lt_countedBits_iff (l : BitzLayout) (a : ℕ) :
    a < l.countedBits
      ↔ a < 2 ^ l.grid.logBits ∧ a < l.firstBit ∧ a / l.grid.rows < l.activeColumns := by
  have hrows : 0 < l.grid.rows := Nat.two_pow_pos _
  rw [countedBits, lt_min_iff, lt_min_iff, Nat.div_lt_iff_lt_mul hrows]

/-- The check of the slots, for a layout, holds exactly when the slots are among the bits that
the bit sumcheck counts, as the step of the fourth stage takes it. The three bounds on a bit
grow with the bit, so a slot with a bit has all its bits within them when its last bit is. -/
theorem Relation.slotsCounted_iff (r : Relation) (layout : BitzLayout) :
    r.slotsCounted layout = true
      ↔ Bridge.SlotsCounted r layout.grid.logBits fun a =>
        a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns := by
  have hslot : ∀ slot : Relation.Slot,
      (slot.width = 0 ∨ slot.bit + slot.width ≤ layout.countedBits)
        ↔ ∀ t < slot.width, slot.bit + t < 2 ^ layout.grid.logBits
          ∧ slot.bit + t < layout.firstBit
          ∧ (slot.bit + t) / layout.grid.rows < layout.activeColumns := by
    intro slot
    constructor
    · intro h t ht
      exact (layout.lt_countedBits_iff _).mp (by omega)
    · intro h
      by_cases hwidth : slot.width = 0
      · exact .inl hwidth
      · have := (layout.lt_countedBits_iff _).mpr (h (slot.width - 1) (by omega))
        exact .inr (by omega)
  have hat : ∀ i (hi : i < r.slots.size), Bridge.slotAt r i = r.slots[i] := by
    intro i hi
    rw [Bridge.slotAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Option.getD_some]
  simp only [Relation.slotsCounted, Array.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, hslot, Bridge.SlotsCounted]
  constructor
  · intro h i hi
    rw [hat i hi]
    exact h i hi
  · intro h i hi
    have := h i hi
    rwa [hat i hi] at this

/-! ## The key -/

namespace Key

/-- The check of the slots of a key holds exactly when the slots are among the bits that the
bit sumcheck counts, for the layout of the key if it has one. -/
theorem slotsCounted_iff (key : Key) :
    key.slotsCounted = true
      ↔ ∀ layout, key.bitz? = some layout →
        Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
          a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns := by
  unfold slotsCounted
  cases key.bitz? with
  | none => simp
  | some layout => simp [Relation.slotsCounted_iff]

/-- **A key passes the check exactly when it meets the three conditions**: every product has a
form (`Pallas.ProductsHaveForms`), the first equation of each query of each point selection is
even (`Pallas.Lookup.EvenEquations`), and the slots are among the bits that the bit sumcheck
counts, for the layout of the key (`Bitz.Bridge.SlotsCounted`). Each is in the form in which
the lemma of its stage takes it. -/
theorem soundnessConditions_iff (key : Key) :
    key.soundnessConditions = true
      ↔ Pallas.ProductsHaveForms key.relation
        ∧ (∀ selection ∈ key.relation.selections.toList, Pallas.Lookup.EvenEquations selection)
        ∧ ∀ layout, key.bitz? = some layout →
          Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
            a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns := by
  rw [soundnessConditions, Bool.and_eq_true, Bool.and_eq_true, Relation.productsHaveForms_iff,
    Relation.evenEquations_iff, slotsCounted_iff, and_assoc]

/-- A key that passes the check meets the three conditions (`soundnessConditions_iff`). -/
theorem of_soundnessConditions {key : Key} (h : key.soundnessConditions = true) :
    Pallas.ProductsHaveForms key.relation
      ∧ (∀ selection ∈ key.relation.selections.toList, Pallas.Lookup.EvenEquations selection)
      ∧ ∀ layout, key.bitz? = some layout →
        Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
          a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns :=
  (soundnessConditions_iff key).mp h

/-! ## A lemma that takes one

The step of the fourth stage, for a key that passes the check: it has the check in the place of
its hypothesis about the key. It adds nothing to the lemma, and it fails to build if the lemma
comes to take the condition in another form. -/

/-- The step of the fourth stage, for a key that passes the check. -/
example {O : blake3.Tables} {key : Key} {proof : Proof} {pallas : Pallas.Output}
    {bits : BitSumcheck.Output} {layout : BitzLayout} {c : BitSumcheck.Challenges}
    (hkey : key.soundnessConditions = true) (hlayout : key.bitz? = some layout)
    (hbits : (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O = .ok bits)
    (hexchange : (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits
        key.logBits proof.bits).result O pallas.transcript = .ok (c, bits.transcript))
    (bit : ℕ → Bool)
    (hclaim : Bitz.Join.BitSumcheckClaim layout pallas.claim bits.terminal
      proof.bits.columns.toList bit) :=
  Bitz.Join.pallasClaim_or_mem hlayout hbits hexchange
    ((of_soundnessConditions hkey).2.2 layout hlayout) bit hclaim

end Key

end PQZcash.Hinoki

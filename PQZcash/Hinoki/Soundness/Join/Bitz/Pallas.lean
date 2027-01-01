module

public import PQZcash.Hinoki.Soundness.Bridge.Columns
public import PQZcash.Hinoki.Soundness.Pallas.Reduce

@[expose] public section

/-!
# The third stage's claim, as the bridge proves it

The masked Pallas reduction leaves a claim about the values of the slots and the pads
(`Pallas.Output.Holds`). The BitZ bridge proves it for the slots and the pads of the committed
message, in its own words (`Bridge.PallasHolds`). This file reads the slots and the pads from
the bits of the message and shows that the two say the same.

* `slotValues`: the value of slot `i` of a compiled circuit, in the Pallas base field, for the
  bits of the message. The pads are `Bridge.pallasPad`.
* `holds_iff_pallasHolds`: what the stage leaves holds of those slots and pads exactly if the
  bridge's claim holds of the bits, for the weights of the stage's batch and its claim. The
  bridge sums over the slots and the stage over the weights. The two sums agree whatever the
  two numbers are: a weight past the batch is zero, and so is the value of a slot past the
  circuit's.

Not proved here: that the batch has a weight for each slot, which the equality does not need.
-/

namespace PQZcash.Hinoki.Bitz.Join

open Finset
open CompElliptic.Fields.Pasta (PallasBaseField)

local notation "Fp" => PallasBaseField

/-- **The values of the slots of a compiled circuit**, for the bits of the committed message:
slot `i` holds the integer of its bits, in the Pallas base field. Past the circuit's slots the
value is zero. -/
def slotValues (r : Relation) (bit : ℕ → Bool) (i : ℕ) : Fp :=
  ((Bridge.slotValue bit (Bridge.slotAt r i) : ℕ) : Fp)

/-- Past the slots of the circuit, the value of a slot is zero. -/
theorem slotValues_of_le (r : Relation) (bit : ℕ → Bool) {i : ℕ} (h : r.slots.size ≤ i) :
    slotValues r bit i = 0 := by
  rw [slotValues, Bridge.slotAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h,
    Option.getD_none]
  simp [Bridge.slotValue, Bridge.integerAt, ofBits]

/-- Two sums of a function that is zero from either bound on are equal. -/
theorem sum_range_eq_of_zero (f : ℕ → Fp) {a b : ℕ} (ha : ∀ i, a ≤ i → f i = 0)
    (hb : ∀ i, b ≤ i → f i = 0) : ∑ i ∈ range a, f i = ∑ i ∈ range b, f i := by
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_max_left a b)) fun i _ hi =>
      ha i (by simpa using hi),
    Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_max_right a b)) fun i _ hi =>
      hb i (by simpa using hi)]

/-- **What the third stage leaves is the bridge's claim.** What the masked Pallas reduction
leaves holds of the slots and the pads that the bits of the committed message give exactly if
the claim that the bridge proves holds of the bits, for the weights of the stage's batch and
its claim. -/
theorem holds_iff_pallasHolds (r : Relation) (layout : BitzLayout) (bit : ℕ → Bool)
    (output : Pallas.Output) :
    output.Holds (slotValues r bit) (Bridge.pallasPad layout bit)
      ↔ Bridge.PallasHolds r layout bit output.batch.words output.claim := by
  unfold Pallas.Output.Holds Bridge.PallasHolds
  rw [sum_range_eq_of_zero (fun i => output.batch.words.getD i 0 * slotValues r bit i)
    (a := output.batch.words.size) (b := r.slots.size)
    (fun i hi => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hi, Option.getD_none, zero_mul])
    (fun i hi => by rw [slotValues_of_le r bit hi, mul_zero])]
  rfl

end PQZcash.Hinoki.Bitz.Join

module

public import PQZcash.Hinoki.Soundness.BinaryGates

@[expose] public section

/-!
# Tests of the sets of the binary gates

The classes of the sixth stage are built from sets of challenges (`gateSet`, `roundSet`,
`sacrificeSet`, `joinSet`, `hyperplane`, in `PQZcash/Hinoki/Soundness/BinaryGates.lean` and
`PQZcash/Hinoki/Soundness/BinaryGates/Sumcheck.lean`). Each is a `Finset` filtered from the
`noncomputable` `Fintype` of the field, so membership is not computed by the set. This file gives,
beside each set, a `Bool` test that is computed, and the lemma that it decides membership:
`gateSetTest`, `roundSetTest`, `sacrificeSetTest`, `joinSetTest`, `hyperplaneTest`.

The test of `gateSet` sums over the `2 ^ n` indices of the gates, as the set does: it is a program,
not one to run at the key's sizes.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields Finset

/-- Whether a challenge is in `sacrificeSet masks start`: the first triple is not a product and
its error is the challenge times the error of the second. -/
def sacrificeSetTest (masks : ℕ → F128) (start : ℕ) (tau : F128) : Bool :=
  decide (masks (start + 2) + masks start * masks (start + 1) ≠ 0
    ∧ masks (start + 2) + masks start * masks (start + 1)
        + tau * (masks (start + 5) + masks (start + 3) * masks (start + 4)) = 0)

/-- **The test of the sacrifice decides its set.** -/
theorem sacrificeSetTest_iff (masks : ℕ → F128) (start : ℕ) (tau : F128) :
    sacrificeSetTest masks start tau = true ↔ tau ∈ sacrificeSet masks start := by
  simp [sacrificeSetTest, sacrificeSet]

/-- Whether a challenge is in `joinSet k0 k1 k2`. -/
def joinSetTest (k0 k1 k2 eta : F128) : Bool :=
  decide ((k0 ≠ 0 ∨ k1 ≠ 0 ∨ k2 ≠ 0) ∧ k0 + eta * k1 + eta ^ 2 * k2 = 0)

/-- **The test of the join decides its set.** -/
theorem joinSetTest_iff (k0 k1 k2 eta : F128) :
    joinSetTest k0 k1 k2 eta = true ↔ eta ∈ joinSet k0 k1 k2 := by
  simp [joinSetTest, joinSet]

/-- Whether weights are in `hyperplane d t`: `d` is not zero and the weighted sum is `t`. -/
def hyperplaneTest {n : ℕ} (d : Fin n → F128) (t : F128) (w : Fin n → F128) : Bool :=
  decide (d ≠ 0 ∧ ∑ i, w i * d i = t)

/-- **The test of a hyperplane decides it.** -/
theorem hyperplaneTest_iff {n : ℕ} (d : Fin n → F128) (t : F128) (w : Fin n → F128) :
    hyperplaneTest d t w = true ↔ w ∈ hyperplane d t := by
  simp [hyperplaneTest, hyperplane]

/-- Whether a challenge is in `roundSet f h n v c0 c2`: the claim is wrong and the prover's
polynomial agrees with the tables' at the challenge. It sums over `2 ^ n` entries. -/
def roundSetTest (f h : ℕ → F128) (n : ℕ) (v c0 c2 x : F128) : Bool :=
  decide (v ≠ total f h (n + 1)
    ∧ c0 + (v + c2) * x + c2 * x ^ 2 = total (fold x f) (fold x h) n)

/-- **The test of a round decides its set.** -/
theorem roundSetTest_iff (f h : ℕ → F128) (n : ℕ) (v c0 c2 x : F128) :
    roundSetTest f h n v c0 c2 x = true ↔ x ∈ roundSet f h n v c0 c2 := by
  simp [roundSetTest, roundSet]

/-- Whether a point is in `gateSet c bit`: the gates do not all hold, and their errors batch to
zero at the point. It sums over the `2 ^ n` indices of the gates. -/
def gateSetTest (c : Circuit) (bit : ℕ → F128) (r : Fin (arity c.gates) → F128) : Bool :=
  decide (¬ (∀ gate ∈ gatesAt c bit, gate.error = 0)
    ∧ ∑ i ∈ range (2 ^ arity c.gates), eqAt (List.ofFn r) i * errorAt c bit i = 0)

/-- **The test of the batch of the gates decides its set.** -/
theorem gateSetTest_iff (c : Circuit) (bit : ℕ → F128) (r : Fin (arity c.gates) → F128) :
    gateSetTest c bit r = true ↔ r ∈ gateSet c bit := by
  simp [gateSetTest, gateSet, GatesHold]

end PQZcash.Hinoki.RingSwitch.Gates

module

public import PQZcash.Hinoki.Soundness.RingSwitch.Packing
public import PQZcash.Hinoki.Soundness.RingSwitch.Batch

@[expose] public section

/-!
# Tests of the sets of the ring switch

The classes of the ring switch are built from sets of challenges (`batchSet`, `weightSet`,
`scalarSet`, in `PQZcash/Hinoki/Soundness/RingSwitch/Batch.lean` and
`PQZcash/Hinoki/Soundness/RingSwitch/Packing.lean`). Each is a `Finset` filtered from the
`noncomputable` `Fintype` of the field. This file gives, beside each, a `Bool` test that is
computed, and the lemma that it decides membership: `batchSetTest`, `weightSetTest`,
`scalarSetTest`. The test of a weight checks the gaps of the 128 bits after it.
-/

namespace PQZcash.Hinoki.RingSwitch.Packing

open PQZcash.Fields Finset

/-- Whether a scalar is in `batchSet setup arithmetic binary bit mask`. -/
def batchSetTest (setup : Setup) (arithmetic : Bitz.SumClaim) (binary : Claim)
    (bit mask : ℕ → F128) (beta : F128) : Bool :=
  decide (¬(claimGap setup (Claim.ofArithmetic arithmetic) bit mask = 0
        ∧ claimGap setup binary bit mask = 0)
      ∧ claimGap setup (Claim.ofArithmetic arithmetic) bit mask
        + beta * claimGap setup binary bit mask = 0)

/-- **The test of the batch decides its set.** -/
theorem batchSetTest_iff (setup : Setup) (arithmetic : Bitz.SumClaim) (binary : Claim)
    (bit mask : ℕ → F128) (beta : F128) :
    batchSetTest setup arithmetic binary bit mask beta = true
      ↔ beta ∈ batchSet setup arithmetic binary bit mask := by
  rw [batchSetTest, batchSet, mem_filter, decide_eq_true_iff]
  exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

/-- Whether a scalar is in `scalarSet dual witnessWords terminal maskWeights values delta blinded
word`. -/
def scalarSetTest (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values delta : List F128) (blinded : F128) (word : ℕ → F128)
    (eta : F128) : Bool :=
  decide (blindGap witnessWords terminal maskWeights delta blinded word ≠ 0
    ∧ packedGap dual witnessWords terminal maskWeights values delta blinded eta word = 0)

/-- **The test of the last scalar decides its set.** -/
theorem scalarSetTest_iff (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values delta : List F128) (blinded : F128) (word : ℕ → F128)
    (eta : F128) :
    scalarSetTest dual witnessWords terminal maskWeights values delta blinded word eta = true
      ↔ eta ∈ scalarSet dual witnessWords terminal maskWeights values delta blinded word := by
  simp [scalarSetTest, scalarSet]

/-- Whether a weight is in `weightSet dual witnessWords terminal maskWeights values before word
t`. It checks the gaps of the bits after `t`, below 128. -/
def weightSetTest (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values before : List F128) (word : ℕ → F128) (t : ℕ)
    (y : F128) : Bool :=
  decide (laneGap dual witnessWords terminal maskWeights values word t ≠ 0
    ∧ (∀ s ∈ range 128, t < s →
      laneGap dual witnessWords terminal maskWeights values word s = 0)
    ∧ y * y * laneGap dual witnessWords terminal maskWeights values word t
        + ∑ s ∈ range t, before.getD s 0 * before.getD s 0
          * laneGap dual witnessWords terminal maskWeights values word s
        + squareGap witnessWords terminal maskWeights word = 0)

/-- **The test of a batch weight decides its set.** -/
theorem weightSetTest_iff (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values before : List F128) (word : ℕ → F128) (t : ℕ)
    (y : F128) :
    weightSetTest dual witnessWords terminal maskWeights values before word t y = true
      ↔ y ∈ weightSet dual witnessWords terminal maskWeights values before word t := by
  simp [weightSetTest, weightSet]

end PQZcash.Hinoki.RingSwitch.Packing

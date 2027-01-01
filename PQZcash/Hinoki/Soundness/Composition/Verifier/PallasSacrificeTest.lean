module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatch

@[expose] public section

/-!
# Computed tests of the sets of the third stage's sacrifices

The class of the sacrifice of a product (`ownWay`) and that of the batch's last product
(`batchSacrificeWay`) have one challenge in their set: the quotient of `Pallas.sacrificeSet`, for
the pads of the message that the log gives before the challenge (`bitsAt`). Their tests compare a
challenge with that quotient.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta

/-- The one element of `Pallas.sacrificeSet pads start`. -/
def sacrificeQuotient (pads : ℕ → Fp) (start : ℕ) : Fp :=
  (pads (start + 2) - pads start * pads (start + 1))
    / (pads (start + 5) - pads (start + 3) * pads (start + 4))

/-- A challenge is in the set of a sacrifice exactly if it is its quotient. -/
theorem mem_sacrificeSet_iff (pads : ℕ → Fp) (start : ℕ) (c : Fp) :
    c ∈ Pallas.sacrificeSet pads start ↔ c = sacrificeQuotient pads start := by
  rw [Pallas.sacrificeSet, Finset.mem_singleton]
  rfl

/-- **The test of the sets of the sacrifice of product `j`** (`ownWay`): the challenge is the
quotient of the sacrifice, for the pads that the log's message gives. -/
def ownSetsTest (scales : ℕ) (key : Key) (P : KeyParts key) (j : ℕ) (log : blake3.Log)
    (s : Transcript) (c : Fp) : Bool :=
  c == sacrificeQuotient (Bitz.Bridge.pallasPad P.layout (bitsAt (.original scales) key P.toStageParts log s))
    (key.relation.pallasLayout.productStart j)

/-- **The test decides the sets of the sacrifice of product `j`.** -/
theorem ownSetsTest_iff (scales : ℕ) (key : Key) (P : KeyParts key) (j : ℕ) (log : blake3.Log)
    (s : Transcript) (c : Fp) :
    ownSetsTest scales key P j log s c = true
      ↔ c ∈ ownSets key P.layout j (bitsAt (.original scales) key P.toStageParts log s) := by
  rw [ownSetsTest, beq_iff_eq, ownSets, Finset.mem_coe, mem_sacrificeSet_iff]

/-- **The test of the sets of the sacrifice of the batch's last product**
(`batchSacrificeWay`): the challenge is the quotient of the sacrifice, for the pads that the log's
message gives. -/
def batchSacrificeSetsTest (scales : ℕ) (key : Key) (P : KeyParts key) (log : blake3.Log)
    (s : Transcript) (c : Fp) : Bool :=
  c == sacrificeQuotient (Bitz.Bridge.pallasPad P.layout (bitsAt (.original scales) key P.toStageParts log s))
    (Pallas.batchSacrificeStart key.relation.pallasLayout)

/-- **The test decides the sets of the sacrifice of the batch's last product.** -/
theorem batchSacrificeSetsTest_iff (scales : ℕ) (key : Key) (P : KeyParts key) (log : blake3.Log)
    (s : Transcript) (c : Fp) :
    batchSacrificeSetsTest scales key P log s c = true
      ↔ c ∈ batchSacrificeSets key P.layout (bitsAt (.original scales) key P.toStageParts log s) := by
  rw [batchSacrificeSetsTest, beq_iff_eq, batchSacrificeSets, Finset.mem_coe,
    mem_sacrificeSet_iff]

end PQZcash.Hinoki.Composition

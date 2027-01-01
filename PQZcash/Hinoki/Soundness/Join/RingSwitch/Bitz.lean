module

public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Bits
public import PQZcash.Hinoki.Soundness.ProductTree

@[expose] public section

/-!
# The claim of the BitZ reduction, of the committed message

The sixth stage of Hinoki's verifier takes the claim that the BitZ reduction left. The lemmas of
the ring switch say that it holds of the bits and the masks of a committed message as
`Gates.ClaimHolds` of the stage's own form of the claim (`Claim.ofArithmetic`). The lemmas of
the product tree take it as a sum over every bit of the witness grid, with the weights that
`ProductTree.weight` gives (`ProductTree.products_of_gridSum`).

`BitzHolds` says the second of a message, for a key's layout. It is the first, for what the
stage takes from the key (`bitzHolds_iff_claimHolds`). So what the ring switch concludes is what
the product tree assumes.

Nothing here is about a run of the sixth stage.
-/

namespace PQZcash.Hinoki.RingSwitch.Join

open PQZcash.Fields PQZcash.Oracle
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-- **The claim of the BitZ reduction holds of a committed message**, for a key's layout. The
bits of the witness, with the weights that the claim gives them, are summed over the whole
witness grid, and the masks with theirs, and the sum is the target. The bits are those of the
first `layout.endWord` words of the message, and the masks are the words after them. -/
def BitzHolds (layout : BitzLayout) (claim : Bitz.SumClaim) (message : List F128) : Prop :=
  ∑ address ∈ range (2 ^ layout.grid.logBits),
        Bitz.ProductTree.weight claim layout.grid.rows address
          * bitsOf layout.endWord (wordOf message) address
      + ∑ word ∈ range claim.maskWeights.size,
        claim.maskWeights.getD word 0 * masksOf layout.endWord (wordOf message) word
    = claim.target

/-- **The claim over the grid is the claim that the ring switch takes.** For what the sixth
stage takes from a key, its form of the claim of the BitZ reduction holds of the bits and the
masks of a message exactly if `BitzHolds` does, for the key's layout. -/
theorem bitzHolds_iff_claimHolds {key : Key} {setup : Setup} {layout : BitzLayout}
    (hsetup : key.ringSwitchSetup? = some setup) (hlayout : key.bitz? = some layout)
    (claim : Bitz.SumClaim) (message : List F128) :
    BitzHolds layout claim message
      ↔ ClaimHolds setup (Claim.ofArithmetic claim)
        (bitsOf setup.masks.witnessWords (wordOf message))
        (masksOf setup.masks.witnessWords (wordOf message)) := by
  obtain ⟨hgrid, -, hwords⟩ := setup_of_bitz? hsetup hlayout
  rw [claimHolds_ofArithmetic_iff, hgrid, hwords]
  exact Iff.rfl

end PQZcash.Hinoki.RingSwitch.Join

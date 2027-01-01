module

public import PQZcash.Hinoki.Soundness.RingSwitch.Packing

@[expose] public section

/-!
# The bits of the committed message, as Booleans

The lemmas of the ring switch read the bits of the witness from the committed message as
elements of the field (`Packing.bitsOf`). The lemmas of the product tree take them as Booleans,
next to a function of field elements that is 1 or 0 with them and zero past the witness
(`ProductTree.products_of_gridSum`). This file reads the bits as Booleans (`bitOf`), and proves
that the two readings agree at every address and that both are zero past the words of the
witness. So the reading of the ring switch is the function that the product tree takes.

It also proves that the grid and the masks that the sixth stage takes from a key are those of
the key's layout of the BitZ reduction (`setup_of_bitz?`). So the witness of the ring switch has
the words that the layout counts, and the two stages are about the same grid.

Nothing here is about a run of the verifier.
-/

namespace PQZcash.Hinoki.RingSwitch.Join

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch.Packing

/-! ## The Boolean reading -/

/-- **The bits of the witness in a committed message, as Booleans.** Bit `address` of the
witness grid is bit `address % 128` of word `address / 128` of the message, for the
`witnessWords` words that hold the witness, and `false` after them. -/
def bitOf (witnessWords : ℕ) (message : List F128) (address : ℕ) : Bool :=
  decide (address / 128 < witnessWords)
    && (wordOf message (address / 128)).toBitVec.toNat.testBit (address % 128)

/-- **The two readings of the bits agree.** The bit that the ring switch reads as an element of
the field is 1 where the Boolean is `true`, and 0 where it is `false`. -/
theorem bitsOf_eq_ite (witnessWords : ℕ) (message : List F128) (address : ℕ) :
    bitsOf witnessWords (wordOf message) address
      = if bitOf witnessWords message address then 1 else 0 := by
  unfold bitsOf bitOf bitAt
  by_cases h : address / 128 < witnessWords <;> simp [h]

/-- **Past the words of the witness the bits are zero**, as elements of the field. -/
theorem bitsOf_eq_zero (witnessWords : ℕ) (word : ℕ → F128) {address : ℕ}
    (h : witnessWords * 128 ≤ address) : bitsOf witnessWords word address = 0 := by
  unfold bitsOf
  exact ite_eq_right fun hword => by omega

/-! ## The stage's setup and the key's layout -/

/-- **What the sixth stage takes from a key is of the key's layout of the BitZ reduction**: the
same grid, the masks that the layout gives, and as many words of witness as the layout
counts. -/
theorem setup_of_bitz? {key : Key} {setup : Setup} {layout : BitzLayout}
    (hsetup : key.ringSwitchSetup? = some setup) (hlayout : key.bitz? = some layout) :
    setup.grid = layout.grid
      ∧ setup.masks = BinaryMasks.ofLayout layout key.relation.binaryArity
      ∧ setup.masks.witnessWords = layout.endWord := by
  obtain ⟨found, hfound, hgrid, hmasks⟩ := Key.of_ringSwitchSetup? hsetup
  rw [hlayout, Option.some.injEq] at hfound
  subst hfound
  exact ⟨hgrid, hmasks, by rw [hmasks]; rfl⟩

end PQZcash.Hinoki.RingSwitch.Join

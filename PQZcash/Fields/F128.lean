module

public import CompPoly.Fields.Binary.BF128Ghash.Impl
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# The 128-bit binary field

Hinoki commits to the witness over the field with `2^128` elements, as polynomials over `GF(2)`
modulo `X^128 + X^7 + X^2 + X + 1`. An element is a 128-bit word whose bit `i` is the coefficient
of `X^i`. This is the polynomial of AES-GCM but not its bit order, which is reflected.

CompPoly has this field in the same representation. `F128` is CompPoly's type under Hinoki's name
(`halo2_proofs/src/plonk/hinoki/binary_field.rs`), and its field laws come from there:
`BF128Ghash.toQuot` maps a word to the quotient, and `toQuot_injective`, `toQuot_add` and
`toQuot_mul` show that the arithmetic on words is the arithmetic of the quotient.
-/

namespace PQZcash.Fields

open BF128Ghash

/-- The field `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`, with bit `i` of a word the coefficient
of `X^i`. -/
abbrev F128 : Type := ConcreteBF128Ghash

namespace F128

/-- `X^127 * X = X^7 + X^2 + X + 1`. This pins both the reduction polynomial and the bit order,
and the Rust tests check the same product. -/
theorem reduction : (ofBitVec (1 <<< 127) * ofBitVec 2 : F128) = ofBitVec 0x87 := by
  decide +kernel

-- Noncomputable on purpose. The instance is used only to count points in statements, and a
-- compiled one would be a closed term that enumerates `2^128` elements.
noncomputable instance : Fintype F128 := Fintype.ofFinite F128

/-- The field has `2^128` elements. -/
theorem card : Fintype.card F128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_eq_of_equiv_fin
    (equivBitVec.trans ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩)

end F128

end PQZcash.Fields

module

public import CompPoly.Fields.Extension.Field
public import CompPoly.Fields.PrattCertificate
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

@[expose] public section

/-!
# The fp64 field and its quadratic extension

Hinoki's bit sumcheck runs over `F_q[u] / (u^2 - 2)`, the quadratic extension of the prime field of
order `q = 2^64 - 59`. The extension has close to `2^128` elements, and the challenges of the
sumcheck are sampled from it. This file defines both fields, as `Fq` and `Fq2`, and proves what
makes them fields: `q` is prime, and `2` is not a square modulo `q`.

The extension is CompPoly's generic one, so its arithmetic and its field laws come from there.
`ofCoordinates_mul` gives its product in coordinates, which is the formula that the Rust computes
(`halo2_proofs/src/plonk/hinoki/fp64_field.rs`).
-/

namespace PQZcash.Fields.Fp64

open CompPoly.Extension Polynomial

/-- The order of the base field, `2^64 - 59`. -/
def modulus : ℕ := 2 ^ 64 - 59

/-- `2^64 - 59` is prime. -/
theorem modulus_prime : Nat.Prime modulus := by
  unfold modulus
  pratt

instance : Fact (Nat.Prime modulus) := ⟨modulus_prime⟩

/-- The fp64 field, the integers modulo `2^64 - 59`. -/
abbrev Fq : Type := ZMod modulus

/-- `2` is not a square in `Fq`, because `2^64 - 59` is `5` modulo `8`. -/
theorem two_not_isSquare : ¬IsSquare (2 : Fq) := by
  rw [ZMod.exists_sq_eq_two_iff (by unfold modulus; norm_num)]
  unfold modulus
  norm_num

/-- The parameters of the extension by `X^2 - 2`. -/
def extensionParams : BinomialParams Fq where
  d := 2
  W := 2
  two_le := le_rfl
  q := modulus

instance : Fact (Nat.card Fq = extensionParams.q) := ⟨Nat.card_zmod modulus⟩

/-- `X^2 - 2` is irreducible over `Fq`. -/
theorem extensionParams_poly_irreducible :
    Irreducible extensionParams.toExtensionParams.poly := by
  rw [BinomialParams.toExtensionParams_poly, BinomialParams.poly]
  refine (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mpr fun b hb => ?_
  exact two_not_isSquare ⟨b, by rw [← sq]; exact hb.symm⟩

instance : Fact (Irreducible extensionParams.toExtensionParams.poly) :=
  ⟨extensionParams_poly_irreducible⟩

/-- The quadratic extension `Fq[u] / (u^2 - 2)`, from which the fp64 challenges are sampled. -/
abbrev Fq2 : Type := Ext extensionParams.toExtensionParams

/-- The extension has `q^2` elements. -/
theorem card_Fq2 : Fintype.card Fq2 = modulus ^ 2 := Ext.card_ext

/-- The element `a + b u`. -/
def ofCoordinates (a b : Fq) : Fq2 := Ext.ofFn fun i => if (i : ℕ) = 0 then a else b

/-- The coordinates of `ofCoordinates a b` are `a` and `b`, in that order. -/
theorem coeffs_ofCoordinates (a b : Fq) : (ofCoordinates a b).coeffs.toList = [a, b] := rfl

/-- Every element of the extension is `a + b u`, for its two coordinates `a` and `b`. -/
theorem ofCoordinates_coeff (x : Fq2) :
    ofCoordinates (x.coeff ⟨0, by decide⟩) (x.coeff ⟨1, by decide⟩) = x := by
  refine Ext.ext fun i => ?_
  have hi : (i : ℕ) < 2 := i.isLt
  rw [ofCoordinates, Ext.coeff_ofFn]
  split
  · rename_i h0
    exact congrArg x.coeff (Fin.ext h0.symm)
  · have h1 : (i : ℕ) = 1 := by omega
    exact congrArg x.coeff (Fin.ext h1.symm)

/-- `ofCoordinates a b` is `a + b u` in terms of CompPoly's embedding and generator. -/
theorem ofCoordinates_eq (a b : Fq) :
    ofCoordinates a b = Ext.ofBase a + Ext.ofBase b * Ext.gen := by
  rw [← Ext.algebraMap_eq_ofBase b, ← Algebra.smul_def]
  refine Ext.ext fun i => ?_
  have hi : (i : ℕ) < 2 := i.isLt
  rw [ofCoordinates, Ext.coeff_ofFn, Ext.coeff_add, Ext.coeff_smul, Ext.coeff_ofBase,
    Ext.coeff_gen]
  obtain h | h : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  all_goals simp [h]

/-- The product in coordinates: `(a + b u)(c + d u) = (a c + 2 b d) + (a d + b c) u`. -/
theorem ofCoordinates_mul (a b c d : Fq) :
    ofCoordinates a b * ofCoordinates c d =
      ofCoordinates (a * c + 2 * (b * d)) (a * d + b * c) := by
  have gen_sq : (Ext.gen : Fq2) ^ 2 = Ext.ofBase 2 := Ext.gen_pow_d_binomial extensionParams
  simp only [ofCoordinates_eq, ← Ext.algebraMap_eq_ofBase, map_add, map_mul] at gen_sq ⊢
  rw [← gen_sq]
  ring

end PQZcash.Fields.Fp64

module

public import PQZcash.Hinoki.ZK.Checks
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# A trace-dual basis of a binary field exists

`Checks.DualBasis` is the hypothesis on the basis parameters of trace packing: a basis of the
field over the two-element field, a second family whose traces against a word give its
coordinates, and a word of trace one. This file shows that it is satisfiable: a field with `2 ^ n`
elements has such a basis with `n` lanes, and every dual word is nonzero.

The proof takes any basis and its dual for the trace form, which is nondegenerate. It uses
choice, and the basis is not computed.

## The basis of the Rust

The basis of the Rust (`pcs/ring_switch/trace_packing.rs:16-69`) is the polynomial basis of the
GHASH field, with the dual that the Rust computes by inverting a Gram matrix. This file does not
treat it. `RustBasis.lean` writes that dual out as 128 words and proves `DualBasis` for it
(`RustBasis.dualBasis`). `RustBasisSpec.lean` proves that `Spec.RingSwitch.traceBasis`, the Lean
specification of the Rust function, returns these words. That the specification is the Rust
function is a reading.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Module

variable {B : Type} [Field B] [Fintype B] [CharP B 2] {n : ℕ}

omit [CharP B 2] in
/-- The sum of the Frobenius powers is the trace to the two-element field. -/
theorem tr_eq_algebraMap_trace [Algebra (ZMod 2) B] (hfin : finrank (ZMod 2) B = n) (x : B) :
    Trace.tr n x = algebraMap (ZMod 2) B (Algebra.trace (ZMod 2) B x) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_zmod, Trace.tr]

/-- **A trace-dual basis exists.** A field with `2 ^ n` elements has coordinates, a basis, a dual
family and a word of trace one that make a `DualBasis` with `n` lanes. The coordinate `i` of a
word `x` is the trace of `dual i * x`, and no dual word is zero. -/
theorem exists_dualBasis (hn : Fintype.card B = 2 ^ n) :
    ∃ (basis dual : Fin n → B) (rho : B),
      DualBasis n (fun x i => Trace.tr n (dual i * x)) basis dual rho ∧ ∀ i, dual i ≠ 0 := by
  let _ : Algebra (ZMod 2) B := ZMod.algebra B 2
  have hfin : finrank (ZMod 2) B = n := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := B)
    rw [hn, ZMod.card] at h
    exact (Nat.pow_right_injective (le_refl 2) h).symm
  let b : Basis (Fin n) (ZMod 2) B := finBasisOfFinrankEq (ZMod 2) B hfin
  have hnd := traceForm_nondegenerate (ZMod 2) B
  let d : Basis (Fin n) (ZMod 2) B := (Algebra.traceForm (ZMod 2) B).dualBasis hnd b
  have hdb : ∀ i j, Algebra.trace (ZMod 2) B (d i * b j) = if j = i then 1 else 0 := fun i j => by
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_dualBasis_left hnd b i j
  -- The coordinate of `x` at `a` in the basis `b` is the trace of `d a * x`.
  have hrepr : ∀ x a, Algebra.trace (ZMod 2) B (d a * x) = b.repr x a := fun x a => by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single a]
    · simp only [mul_smul_comm, map_smul, hdb, ↓reduceIte, smul_eq_mul, mul_one]
    · intro j _ hj
      simp only [mul_smul_comm, map_smul, hdb, hj, ↓reduceIte, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.one_lt_card (α := B)
      omega
    · exact h
  refine ⟨b, d, d ⟨0, hpos⟩ * b ⟨0, hpos⟩, ⟨fun _ _ => rfl, ?_, fun x => ?_⟩, fun i => d.ne_zero i⟩
  · simp only [tr_eq_algebraMap_trace hfin, hdb, ↓reduceIte, map_one]
  · conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tr_eq_algebraMap_trace hfin, hrepr, Algebra.smul_def]

end PQZcash.Hinoki.ZK.Checks

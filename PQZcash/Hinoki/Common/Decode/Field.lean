module

public import CompPoly.Univariate.Roots.Shoup.Correctness
public import CompPoly.Bivariate.GuruswamiSudan
public import PQZcash.Hinoki.Soundness.RingSwitch.Dual

@[expose] public section

/-!
# Guruswami–Sudan over the S1 binary field

Use the ring-switch dual basis as the 128 separating coordinates of the
Shoup splitter. Each trace is one bit, so a split needs just two buckets.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields RingSwitch RingSwitch.Packing
open CompPoly.CPolynomial.Roots.FiniteField CompPoly.GuruswamiSudan

theorem trace_power (x : F128) (n : ℕ) :
    conjugateSum (· * ·) x n = tracePowerSum 2 n x := by
  rw [tracePowerSum_eq_sum_range]
  induction n with
  | zero => simp [conjugateSum]
  | succ n ih => rw [conjugateSum_succ, ih, Finset.sum_range_succ]

theorem trace_bit (x : F128) : trace x = 0 ∨ trace x = 1 := by
  have sq (n : ℕ) : conjugateSum (· * ·) x n * conjugateSum (· * ·) x n =
      conjugateSum (· * ·) (x * x) n := by
    induction n with
    | zero => simp [conjugateSum]
    | succ n ih =>
      rw [conjugateSum_succ, CharTwo.add_mul_self, ih, conjugateSum_succ, mul_pow]
  have h : trace x * (trace x - 1) = 0 := by
    rw [mul_sub, mul_one, show trace x * trace x = trace x from
      (sq 128).trans (trace_mul_self x), sub_self]
  exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp

def traceContext : SmallPrimeTraceContext F128 where
  q := 2^128
  finite := inferInstance
  card_eq := by rw [Nat.card_eq_fintype_card, F128.card]
  frobenius_fixed := by
    intro a
    simpa only [F128.card] using FiniteField.pow_card a
  p := 2
  k := 128
  p_prime := Nat.prime_two
  q_eq := rfl
  baseConstants := #[0, 1]
  baseConstants_size := rfl
  basis := dualBasis (· * ·)
  basis_size := Dual.isDual_dualBasis.size
  traceValue := trace
  traceValue_eq_powerSum := fun z => trace_power z 128
  traceValue_mem_base := fun z => by simpa using trace_bit z
  trace_separates := by
    intro a b ne
    by_contra! missing
    apply ne
    apply sub_eq_zero.mp
    apply eq_zero_of_bitAt
    intro i hi
    rw [← trace_dual_mul Dual.isDual_dualBasis hi]
    apply missing
    have h : i < (dualBasis (· * ·)).size := by rw [Dual.isDual_dualBasis.size]; exact hi
    simp [Array.getD, h]

def shoupRoots : FieldRootContext F128 :=
  finiteFieldRootContext F128 traceContext.toFiniteFieldContext
    (shoupLinearFactorProductSplitter traceContext)
    (fun hp => finiteFieldRootProduct_shoupSplitterInput traceContext hp)

/-- Branch only once per field root. The field-root interface guarantees
membership but allows duplicates. Repeating a residual subtree for each
occurrence would invalidate the multiplicity accounting. -/
def roots : FieldRootContext F128 where
  rootsInField p := (shoupRoots.rootsInField p).toList.dedup.toArray
  sound p a h := shoupRoots.sound p a (by simpa using h)
  complete p a hp he := by simpa using shoupRoots.complete p a hp he

def context : GSFilteredCoreContext F128 :=
  filteredCoreContextOfInterpRootContexts (denseInterpContext F128)
    (rothRuckensteinRootContext F128 roots)

end PQZcash.Hinoki.Common.Decode

module

public import PQZcash.Hinoki.Soundness.RingSwitch.Bits

@[expose] public section

/-!
# The traces of the powers of `X`

The dual basis of Hinoki's verifier is computed from the matrix of the traces of the products
`X ^ i * X ^ j`, for `i` and `j` below 128 (`gram` in `PQZcash/Hinoki/RingSwitch/Trace.lean`).
Such a product is `X ^ (i + j)`, and `i + j` is below 255. So the matrix is fixed by the traces
of 255 powers of `X`, and this file has them: `tracePowers` is an integer whose bit `m` is the
trace of `X ^ m`.

## What the kernel checks

* The basis elements are the powers of `X`: 127 products by `X` (`shift_spec`).
* `X ^ 128 = X ^ 7 + X ^ 2 + X + 1`: one product (`reduce_spec`).
* The bits of `tracePowers` from 128 on follow that reduction: bit `r + 128` is the sum of the
  bits `r + 7`, `r + 2`, `r + 1` and `r` (`tracePowers_spec`). This is arithmetic of integers.

The traces of the first 128 powers are those of the basis, which
`PQZcash/Hinoki/RingSwitch/Trace.lean` proves (`trace_basis`). The trace is additive, so the
traces of the powers from 128 on follow from those below them (`trace_pow`).

## What is proved

`trace_basis_mul`: the trace of `X ^ i * X ^ k` is 1 exactly if `tracePowers` has the bit
`i + k`, for `i` and `k` below 128.
-/

namespace PQZcash.Hinoki.RingSwitch.Dual

open PQZcash.Fields

/-- **The traces of the powers of `X`**, as an integer: bit `m` is the trace of `X ^ m`, for
`m` below 255. Seven of them have the trace 1: `X ^ 121` and `X ^ 127`, their squares, and
`X ^ 247`, `X ^ 249` and `X ^ 253`. -/
def tracePowers : ℕ := 0x6284000000000000000000000000000082000000000000000000000000000000

/-- A sum of two bits, as elements of the field: 1 exactly if one of the two is set. -/
theorem ite_xor (a b : Bool) :
    (if (a ^^ b) = true then (1 : F128) else 0)
      = (if a = true then 1 else 0) + if b = true then 1 else 0 := by
  cases a <;> cases b <;> simp
  exact (CharTwo.add_self_eq_zero (1 : F128)).symm

/-! ## The basis elements are the powers of `X` -/

/-- `X ^ i` times `X` is `X ^ (i + 1)`, for `i` below 127: the kernel takes the 127
products. -/
theorem shift_spec :
    ((List.range 127).all fun i =>
      F128.mulFast (fieldOfNat (2 ^ i)) (fieldOfNat 2) == fieldOfNat (2 ^ (i + 1))) = true := by
  decide +kernel

/-- `X ^ 127` times `X` is `X ^ 7 + X ^ 2 + X + 1`: the kernel takes the product. -/
theorem reduce_spec :
    (F128.mulFast (fieldOfNat (2 ^ 127)) (fieldOfNat 2)
      == fieldOfNat (2 ^ 7) + fieldOfNat (2 ^ 2) + fieldOfNat 2 + 1) = true := by
  decide +kernel

/-- The element of the integer 1 is the one of the field. -/
theorem fieldOfNat_one : fieldOfNat 1 = 1 := by decide +kernel

/-- The element of the integer 0 is the zero of the field. -/
theorem fieldOfNat_zero : fieldOfNat 0 = 0 := by decide +kernel

/-- **The basis elements are the powers of `X`**: the element whose only coordinate is at
`X ^ i` is the `i`-th power of `X`, the element of the integer 2. -/
theorem fieldOfNat_two_pow {i : ℕ} (hi : i < 128) : fieldOfNat (2 ^ i) = fieldOfNat 2 ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, fieldOfNat_one]
  | succ i ih =>
    have h := List.all_eq_true.mp shift_spec i (List.mem_range.mpr (by omega))
    rw [beq_iff_eq, F128.mulFast_eq] at h
    rw [← h, ih (by omega), pow_succ]

/-- **The reduction of `X ^ 128`**, by the polynomial of the field:
`X ^ 128 = X ^ 7 + X ^ 2 + X + 1`. -/
theorem pow_128 : fieldOfNat 2 ^ 128 = fieldOfNat 2 ^ 7 + fieldOfNat 2 ^ 2 + fieldOfNat 2 + 1 := by
  have h := reduce_spec
  rw [beq_iff_eq, F128.mulFast_eq, fieldOfNat_two_pow (i := 127) (by norm_num),
    fieldOfNat_two_pow (i := 7) (by norm_num), fieldOfNat_two_pow (i := 2) (by norm_num),
    ← pow_succ] at h
  exact h

/-! ## The traces -/

/-- The low 128 bits of `tracePowers` are the traces of the basis. -/
theorem tracePowers_low : tracePowers % 2 ^ 128 = traceMask := by decide +kernel

/-- The bits of `tracePowers` from 128 on follow the reduction of `X ^ 128`: bit `r + 128` is
the sum of the bits `r + 7`, `r + 2`, `r + 1` and `r`. The kernel computes the 127 cases. -/
theorem tracePowers_spec :
    ∀ r < 127, tracePowers.testBit (r + 128)
      = (tracePowers.testBit (r + 7)
        ^^ (tracePowers.testBit (r + 2) ^^ (tracePowers.testBit (r + 1) ^^ tracePowers.testBit r)))
    := by
  decide +kernel

/-- **The traces of the powers of `X`**: the trace of `X ^ m` is 1 exactly if `tracePowers` has
the bit `m`, for `m` below 255. Below 128 these are the traces of the basis. From 128 on, the
power is a sum of four lower powers, by the reduction of `X ^ 128`, and the trace is additive. -/
theorem trace_pow {m : ℕ} (hm : m < 255) :
    trace (fieldOfNat 2 ^ m) = if tracePowers.testBit m then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hlow : m < 128
    · have hbit : traceMask.testBit m = tracePowers.testBit m := by
        rw [← tracePowers_low, Nat.testBit_mod_two_pow]
        simp [hlow]
      rw [← fieldOfNat_two_pow hlow, trace_basis hlow, hbit]
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 128 := ⟨m - 128, by omega⟩
      have hpow : fieldOfNat 2 ^ (r + 128)
          = fieldOfNat 2 ^ (r + 7) + fieldOfNat 2 ^ (r + 2) + fieldOfNat 2 ^ (r + 1)
            + fieldOfNat 2 ^ r := by
        rw [pow_add, pow_128]
        ring
      rw [hpow, trace_add, trace_add, trace_add, ih (r + 7) (by omega) (by omega),
        ih (r + 2) (by omega) (by omega), ih (r + 1) (by omega) (by omega),
        ih r (by omega) (by omega), tracePowers_spec r (by omega), ite_xor, ite_xor, ite_xor]
      ring

/-- **The trace of a product of two basis elements**: the trace of `X ^ i * X ^ k` is 1 exactly
if `tracePowers` has the bit `i + k`. -/
theorem trace_basis_mul {i k : ℕ} (hi : i < 128) (hk : k < 128) :
    trace (fieldOfNat (2 ^ i) * fieldOfNat (2 ^ k))
      = if tracePowers.testBit (i + k) then 1 else 0 := by
  rw [fieldOfNat_two_pow hi, fieldOfNat_two_pow hk, ← pow_add, trace_pow (by omega)]

end PQZcash.Hinoki.RingSwitch.Dual

module

public import PQZcash.Fields.Binary128Nat
public import PQZcash.Hinoki.ZK.Checks

@[expose] public section

/-!
# The trace-dual basis of the Rust

Trace packing takes a basis of the field with `2 ^ 128` elements over the two-element field, a
second family whose traces against a word give its coordinates, and a word of trace one
(`Checks.DualBasis`). The release theorems take them as parameters. This file gives the ones that
the Rust uses (`pcs/ring_switch/trace_packing.rs`, `TraceBasis::new` and `reduce`) and proves that
they form a `DualBasis`:

* `basis i = X ^ i`, the word with bit `i` set;
* `coord x i` is bit `i` of the word of `x`;
* `dual i` is word `i` of the table `dualWords`, the rows of the inverse of the Gram matrix of
  the trace form on the basis;
* `rho = X ^ 121`, the basis word at the lowest set bit of the trace mask;
* `g = X`, the base of the BitZ powers.

That these are the Rust's is read off `trace_packing.rs`; `RustBasisSpec.traceBasis_eq` relates
them to `Spec.RingSwitch.traceBasis` only.

## What is proved and what is computed

Two facts are evaluated by the kernel, on numbers, with `decide +kernel`:

* `frobOk_eq`: the parity of bits 121 and 127 of `X ^ (2 * a)` is that of `X ^ a`, for
  `a < 128` (254 doublings);
* `gramOk_dualWords`: each word of the table is below `2 ^ 128`, and the parity of bits 121 and
  127 of `dualWords[i] * X ^ j` is one exactly when `i = j`, for `i, j < 128` (16384 doublings).

The length of the table is evaluated the same way (`dualWords_length`), and `X ≠ 0` is decided.
The rest is proof. The parity of bits 121
and 127 is additive and, by the first fact, invariant under squaring, so it vanishes on every
`s ^ 2 + s`. These are the words of trace zero (`Trace.exists_hilbert_eq`), and the parity is one
at `X ^ 121`, so the parity is the trace (`tr_eq_maskHom`). The second fact is then the Gram
identity `tr_dual_mul_basis`, and `dualBasis` follows by expanding a word in the basis.
`dual_unique` shows that the Gram identity determines the dual family.

The table was produced by evaluating `Spec.RingSwitch.traceBasis`. That the specification returns
this table is proved, not evaluated, in `RustBasisSpec.traceBasis_eq`.

`g` has no hypothesis in the release theorems. That the BitZ powers of the specification
(`Spec.BitZ.powers`, `image`) are the powers of `g` is not proved here.
-/

namespace PQZcash.Hinoki.ZK.RustBasis

open PQZcash.Fields Checks Trace

/-! ## The trace as a bit mask -/

/-- The parity of bits 121 and 127 of a word: the parity of the word under the trace mask
`2 ^ 121 + 2 ^ 127`. -/
def maskBit (n : ℕ) : Bool := n.testBit 121 ^^ n.testBit 127

/-- The sum of coordinates 121 and 127, as an additive map. -/
def maskHom : F128 →+ F128 := F128.coordHom 121 + F128.coordHom 127

/-- `maskHom` adds coordinates 121 and 127. -/
theorem maskHom_apply (x : F128) : maskHom x = F128.coord x 121 + F128.coord x 127 := rfl

/-- On a word, `maskHom` is `1` when the mask parity `maskBit` is set and `0` otherwise. -/
theorem maskHom_ofNat (n : ℕ) : maskHom (F128.ofNat n) = if maskBit n then 1 else 0 := by
  rw [maskHom_apply, F128.coord_ofNat n (by norm_num), F128.coord_ofNat n (by norm_num), maskBit]
  cases n.testBit 121 <;> cases n.testBit 127 <;> simp [CharTwo.add_self_eq_zero]

/-- `maskHom` commutes with multiplication by `0` or `1`. -/
theorem maskHom_bit_mul {c : F128} (hc : c = 0 ∨ c = 1) (y : F128) :
    maskHom (c * y) = c * maskHom y := by
  rcases hc with rfl | rfl <;> simp

/-- `scan step want n j d` tests, for `k < n`, that the mask parity of `step^[k] d` is
`want (j + k)`. It is a structural recursion on numbers, so the kernel evaluates it. -/
def scan (step : ℕ → ℕ) (want : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, j, d => (maskBit d == want j) && scan step want n (j + 1) (step d)

/-- A passing `scan` gives its tests: for every `k < n`, the mask parity of `step^[k] d` is
`want (j + k)`. -/
theorem scan_spec {step : ℕ → ℕ} {want : ℕ → Bool} :
    ∀ {n j d : ℕ}, scan step want n j d = true →
      ∀ k < n, maskBit (step^[k] d) = want (j + k)
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, j, d, h, k, hk => by
    rw [scan, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [Function.iterate_succ_apply, scan_spec h.2 k (by omega)]
      congr 1
      omega

/-- The test that the mask parity of `X ^ (2 * a)` is that of `X ^ a`, for `a < 128`. -/
def frobOk : Bool :=
  scan (F128.mulXNat ∘ F128.mulXNat) (fun a => decide (a = 121) ^^ decide (a = 127)) 128 0 1

/-- Computed by the kernel. -/
theorem frobOk_eq : frobOk = true := by decide +kernel

/-- The mask parity of the square of a basis word is that of the basis word. -/
theorem maskHom_X_pow_sq {a : ℕ} (ha : a < 128) :
    maskHom ((F128.X ^ a) ^ 2) = maskHom (F128.X ^ a) := by
  have h := scan_spec frobOk_eq a ha
  have hit : (F128.mulXNat ∘ F128.mulXNat)^[a] 1 = F128.mulXNat^[2 * a] 1 := by
    rw [Function.iterate_mul]
    rfl
  obtain ⟨-, hv⟩ := F128.ofNat_mulXNat_iterate (n := 1) (by norm_num) (2 * a)
  rw [F128.ofNat_one, mul_one] at hv
  rw [← pow_mul, mul_comm a 2, ← hv, maskHom_ofNat, ← hit, h, maskHom_apply,
    F128.coord_X_pow ha, F128.coord_X_pow ha, Nat.zero_add]
  by_cases h1 : a = 121
  · simp [h1]
  · by_cases h2 : a = 127
    · simp [h2]
    · simp [h1, h2, eq_comm]

/-- **The mask parity is invariant under squaring.** -/
theorem maskHom_sq (x : F128) : maskHom (x ^ 2) = maskHom x := by
  conv_lhs => rw [← F128.sum_coord_mul x, CharTwo.sum_sq]
  conv_rhs => rw [← F128.sum_coord_mul x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc := F128.coord_eq_zero_or_one x i
  have hc2 : F128.coord x i ^ 2 = F128.coord x i := by
    rcases hc with h | h <;> simp [h]
  rw [mul_pow, hc2, maskHom_bit_mul hc, maskHom_bit_mul hc,
    maskHom_X_pow_sq (Finset.mem_range.mp hi)]

/-- **The trace is the parity of bits 121 and 127.** The parity vanishes on every `s ^ 2 + s`,
which are the words of trace zero, and it is one at `X ^ 121`. -/
theorem tr_eq_maskHom (x : F128) : tr 128 x = maskHom x := by
  have hz : ∀ z : F128, tr 128 z = 0 → maskHom z = 0 := fun z hz => by
    obtain ⟨s, rfl⟩ := exists_hilbert_eq F128.card hz
    rw [hilbert, map_add, maskHom_sq, CharTwo.add_self_eq_zero]
  have h121 : maskHom (F128.X ^ 121) = 1 := by
    rw [maskHom_apply, F128.coord_X_pow (by norm_num), F128.coord_X_pow (by norm_num)]
    simp
  have ht121 : tr 128 (F128.X ^ 121) = 1 := by
    rcases tr_eq_zero_or_eq_one F128.card (F128.X ^ 121) with h | h
    · rw [hz _ h] at h121
      exact absurd h121 zero_ne_one
    · exact h
  rcases tr_eq_zero_or_eq_one F128.card x with h | h
  · rw [h, hz x h]
  · have h0 : tr 128 (x + F128.X ^ 121) = 0 := by
      rw [tr_add, h, ht121, CharTwo.add_self_eq_zero]
    have h1 := hz _ h0
    rw [map_add, h121] at h1
    rw [h, CharTwo.add_eq_zero.mp h1]

/-- The trace of a word is the parity of its bits 121 and 127. The Rust tests trace zero by this
parity (`TraceBasis::trace_zero`). -/
theorem tr_ofNat (n : ℕ) : tr 128 (F128.ofNat n) = if maskBit n then 1 else 0 := by
  rw [tr_eq_maskHom, maskHom_ofNat]

/-- **The trace mask.** The basis words of trace one are `X ^ 121` and `X ^ 127`. -/
theorem tr_X_pow {k : ℕ} (hk : k < 128) :
    tr 128 (F128.X ^ k) = if k = 121 ∨ k = 127 then 1 else 0 := by
  rw [tr_eq_maskHom, maskHom_apply, F128.coord_X_pow hk, F128.coord_X_pow hk]
  by_cases h1 : k = 121
  · simp [h1]
  · by_cases h2 : k = 127
    · simp [h2]
    · simp [h1, h2, eq_comm]

/-- The trace commutes with multiplication by `0` or `1`. -/
theorem tr_bit_mul {c : F128} (hc : c = 0 ∨ c = 1) (y : F128) :
    tr 128 (c * y) = c * tr 128 y := by
  rcases hc with rfl | rfl <;> simp

/-! ## The basis, its dual and the word of trace one -/

/-- The words of the dual family, in the order of the basis. Word `i` is row `i` of the inverse
of the Gram matrix `tr (X ^ (i + j))`. -/
def dualWords : List ℕ := [
  0x2082082082082082082082082082083, 0x830c30c30c30c30c30c30c30c30c3081,
  0xc38e38e38e38e38e38e38e38e38e3880, 0x61c71c71c71c71c71c71c71c71c71c40,
  0x30e38e38e38e38e38e38e38e38e38e20, 0x1871c71c71c71c71c71c71c71c71c710,
  0xc38e38e38e38e38e38e38e38e38e388, 0x4145145145145145145145145145147,
  0x820a28a28a28a28a28a28a28a28a28e0, 0x41051451451451451451451451451470,
  0x20828a28a28a28a28a28a28a28a28a38, 0x1041451451451451451451451451451c,
  0x820a28a28a28a28a28a28a28a28a28e, 0x4105145145145145145145145145147,
  0x820828a28a28a28a28a28a28a28a28e0, 0x41041451451451451451451451451470,
  0x20820a28a28a28a28a28a28a28a28a38, 0x1041051451451451451451451451451c,
  0x820828a28a28a28a28a28a28a28a28e, 0x4104145145145145145145145145147,
  0x820820a28a28a28a28a28a28a28a28e0, 0x41041051451451451451451451451470,
  0x20820828a28a28a28a28a28a28a28a38, 0x1041041451451451451451451451451c,
  0x820820a28a28a28a28a28a28a28a28e, 0x4104105145145145145145145145147,
  0x820820828a28a28a28a28a28a28a28e0, 0x41041041451451451451451451451470,
  0x20820820a28a28a28a28a28a28a28a38, 0x1041041051451451451451451451451c,
  0x820820828a28a28a28a28a28a28a28e, 0x4104104145145145145145145145147,
  0x820820820a28a28a28a28a28a28a28e0, 0x41041041051451451451451451451470,
  0x20820820828a28a28a28a28a28a28a38, 0x1041041041451451451451451451451c,
  0x820820820a28a28a28a28a28a28a28e, 0x4104104105145145145145145145147,
  0x820820820828a28a28a28a28a28a28e0, 0x41041041041451451451451451451470,
  0x20820820820a28a28a28a28a28a28a38, 0x1041041041051451451451451451451c,
  0x820820820828a28a28a28a28a28a28e, 0x4104104104145145145145145145147,
  0x820820820820a28a28a28a28a28a28e0, 0x41041041041051451451451451451470,
  0x20820820820828a28a28a28a28a28a38, 0x1041041041041451451451451451451c,
  0x820820820820a28a28a28a28a28a28e, 0x4104104104105145145145145145147,
  0x820820820820828a28a28a28a28a28e0, 0x41041041041041451451451451451470,
  0x20820820820820a28a28a28a28a28a38, 0x1041041041041051451451451451451c,
  0x820820820820828a28a28a28a28a28e, 0x4104104104104145145145145145147,
  0x820820820820820a28a28a28a28a28e0, 0x41041041041041051451451451451470,
  0x20820820820820828a28a28a28a28a38, 0x1041041041041041451451451451451c,
  0x820820820820820a28a28a28a28a28e, 0x4104104104104105145145145145147,
  0x820820820820820828a28a28a28a28e0, 0x41041041041041041451451451451470,
  0x20820820820820820a28a28a28a28a38, 0x1041041041041041051451451451451c,
  0x820820820820820828a28a28a28a28e, 0x4104104104104104145145145145147,
  0x820820820820820820a28a28a28a28e0, 0x41041041041041041051451451451470,
  0x20820820820820820828a28a28a28a38, 0x1041041041041041041451451451451c,
  0x820820820820820820a28a28a28a28e, 0x4104104104104104105145145145147,
  0x820820820820820820828a28a28a28e0, 0x41041041041041041041451451451470,
  0x20820820820820820820a28a28a28a38, 0x1041041041041041041051451451451c,
  0x820820820820820820828a28a28a28e, 0x4104104104104104104145145145147,
  0x820820820820820820820a28a28a28e0, 0x41041041041041041041051451451470,
  0x20820820820820820820828a28a28a38, 0x1041041041041041041041451451451c,
  0x820820820820820820820a28a28a28e, 0x4104104104104104104105145145147,
  0x820820820820820820820828a28a28e0, 0x41041041041041041041041451451470,
  0x20820820820820820820820a28a28a38, 0x1041041041041041041041051451451c,
  0x820820820820820820820828a28a28e, 0x4104104104104104104104145145147,
  0x820820820820820820820820a28a28e0, 0x41041041041041041041041051451470,
  0x20820820820820820820820828a28a38, 0x1041041041041041041041041451451c,
  0x820820820820820820820820a28a28e, 0x4104104104104104104104105145147,
  0x820820820820820820820820828a28e0, 0x41041041041041041041041041451470,
  0x20820820820820820820820820a28a38, 0x1041041041041041041041041051451c,
  0x820820820820820820820820828a28e, 0x4104104104104104104104104145147,
  0x820820820820820820820820820a28e0, 0x41041041041041041041041041051470,
  0x20820820820820820820820820828a38, 0x1041041041041041041041041041451c,
  0x820820820820820820820820820a28e, 0x4104104104104104104104104105147,
  0x820820820820820820820820820828e0, 0x41041041041041041041041041041470,
  0x20820820820820820820820820820a38, 0x1041041041041041041041041041051c,
  0x820820820820820820820820820828e, 0x4104104104104104104104104104147,
  0x820820820820820820820820820820e0, 0x41041041041041041041041041041070,
  0x20820820820820820820820820820838, 0x1041041041041041041041041041041c,
  0x820820820820820820820820820820e, 0x4104104104104104104104104104107,
  0x820820820820820820820820820820c0, 0x41041041041041041041041041041060,
  0x20820820820820820820820820820830, 0x10410410410410410410410410410418,
  0x820820820820820820820820820820c, 0x4104104104104104104104104104106]

/-- The test of the Gram identity on words: each word is below `2 ^ 128`, and the mask parity of
word `i` times `X ^ j` is one exactly when `i = j`. -/
def gramOk (words : List ℕ) : Bool :=
  (List.range 128).all fun i =>
    decide (words.getD i 0 < 2 ^ 128) &&
      scan F128.mulXNat (fun j => decide (i = j)) 128 0 (words.getD i 0)

/-- Computed by the kernel. -/
theorem gramOk_dualWords : gramOk dualWords = true := by decide +kernel

/-- The table has 128 words. -/
theorem dualWords_length : dualWords.length = 128 := by decide +kernel

/-- Every word of the table is below `2 ^ 128`, from `gramOk_dualWords`. -/
theorem dualWords_lt {i : ℕ} (hi : i < 128) : dualWords.getD i 0 < 2 ^ 128 := by
  have hall := List.all_eq_true.mp gramOk_dualWords i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, decide_eq_true_iff] at hall
  exact hall.1

/-- Coordinate `i` in the basis of the Rust: bit `i` of the word, as `0` or `1`. -/
def coord (x : F128) (i : Fin 128) : F128 := F128.coord x i

/-- The basis of the Rust: `X ^ i`, the word with bit `i` set. -/
def basis (i : Fin 128) : F128 := F128.X ^ (i : ℕ)

/-- The dual family of the Rust. -/
def dual (i : Fin 128) : F128 := F128.ofNat (dualWords.getD i 0)

/-- The word of trace one of the Rust: the basis word at the lowest set bit of the trace mask. -/
def rho : F128 := F128.X ^ 121

/-- `X` is not zero. -/
theorem X_ne_zero : F128.X ≠ 0 := by decide

/-- The base of the BitZ powers of the Rust: `X`. -/
def g : F128ˣ := Units.mk0 F128.X X_ne_zero

/-- Basis word `i` is the word `2 ^ i`. -/
theorem basis_eq_ofNat (i : Fin 128) : basis i = F128.ofNat (2 ^ (i : ℕ)) :=
  (F128.ofNat_two_pow i.isLt).symm

/-- `rho` is the word `2 ^ 121`. -/
theorem rho_eq_ofNat : rho = F128.ofNat (2 ^ 121) :=
  (F128.ofNat_two_pow (by norm_num)).symm

/-- `g` is the word `2`. -/
theorem g_eq_ofNat : (g : F128) = F128.ofNat 2 := rfl

/-- A field element is the sum of its coordinates times the basis words. -/
theorem sum_coord_mul_basis (x : F128) : ∑ a, coord x a * basis a = x :=
  (Fin.sum_univ_eq_sum_range (fun i => F128.coord x i * F128.X ^ i) 128).trans
    (F128.sum_coord_mul x)

/-- **The Gram identity.** The trace of `dual i * basis j` is one exactly when `i = j`. -/
theorem tr_dual_mul_basis (i j : Fin 128) :
    tr 128 (dual i * basis j) = if i = j then 1 else 0 := by
  have hall := List.all_eq_true.mp gramOk_dualWords i (List.mem_range.mpr i.isLt)
  rw [Bool.and_eq_true, decide_eq_true_iff] at hall
  obtain ⟨-, hv⟩ := F128.ofNat_mulXNat_iterate hall.1 j
  have h := scan_spec hall.2 j j.isLt
  rw [tr_eq_maskHom, dual, basis, mul_comm, ← hv, maskHom_ofNat, h, Nat.zero_add]
  simp [Fin.ext_iff]

/-- A word whose traces against the basis are those of `dual i` extracts coordinate `i`. -/
theorem tr_mul_of_gram {d : F128} {i : Fin 128}
    (h : ∀ j, tr 128 (d * basis j) = if i = j then 1 else 0) (x : F128) :
    tr 128 (d * x) = coord x i := by
  conv_lhs => rw [← sum_coord_mul_basis x, Finset.mul_sum]
  rw [show tr 128 (∑ a, d * (coord x a * basis a)) = ∑ a, tr 128 (d * (coord x a * basis a)) from
    map_sum (trHom 128) _ _]
  rw [Finset.sum_eq_single i]
  · rw [mul_left_comm, tr_bit_mul (c := coord x i) (F128.coord_eq_zero_or_one x i), h]
    simp
  · intro j _ hj
    rw [mul_left_comm, tr_bit_mul (c := coord x j) (F128.coord_eq_zero_or_one x j), h]
    simp [Ne.symm hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **The basis of the Rust is trace-dual.** -/
theorem dualBasis : DualBasis 128 coord basis dual rho where
  tr_dual i x := tr_mul_of_gram (tr_dual_mul_basis i) x
  tr_rho := by
    rw [rho, tr_X_pow (by norm_num)]
    simp
  expand := sum_coord_mul_basis

/-- No dual word is zero. -/
theorem dual_ne_zero (i : Fin 128) : dual i ≠ 0 := fun h => by
  have h1 := tr_dual_mul_basis i i
  rw [h, zero_mul, tr_zero] at h1
  simp at h1

/-- **The Gram identity determines the dual family.** A family whose traces against the basis
are those of `dual` is `dual`. The Rust tests this identity through the trace mask
(`trace_packing.rs`, `trace_dual_extracts_each_coordinate`). -/
theorem dual_unique {dual' : Fin 128 → F128}
    (h : ∀ i j, tr 128 (dual' i * basis j) = if i = j then 1 else 0) : dual' = dual := by
  funext i
  by_contra hne
  have hc : dual' i + dual i ≠ 0 := fun h0 => hne (CharTwo.add_eq_zero.mp h0)
  have h1 : tr 128 ((dual' i + dual i) * ((dual' i + dual i)⁻¹ * rho)) = 1 := by
    rw [mul_inv_cancel_left₀ hc]
    exact dualBasis.tr_rho
  rw [add_mul, tr_add, tr_mul_of_gram (h i), tr_mul_of_gram (tr_dual_mul_basis i),
    CharTwo.add_self_eq_zero] at h1
  exact zero_ne_one h1

end PQZcash.Hinoki.ZK.RustBasis

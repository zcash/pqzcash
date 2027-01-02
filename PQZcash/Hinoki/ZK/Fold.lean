module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Folding: the algebra of `bind_low`

Each round of the opening halves the message and the weight vector: entries `2i` and `2i + 1`
become `(1 + x) u[2i] + x u[2i+1]` for the round's challenge `x`. This file gives that map, its
iterates, and the identities that the coverage argument of `notes/coverage.md` uses. Nothing here
refers to a pad layout.

## Setting

A vector of length `2m` is read as a pair `v : Fin 2 → M` of its halves, `v 0` the entries at even
positions and `v 1` those at odd positions. Here `M` is any module, so a half may itself be a pair
or a table. `foldPair x v = (1 + x) • v 0 + x • v 1` is one fold.

A vector that will be folded `k` times is a table `(Fin k → Fin 2) → M` over its `k` lowest index
bits, and `foldN x` contracts all of them: `foldN x v = ∑ lam, eqTable x lam • v lam`. The weight
`eqTable x lam` is the product over the bits `b` of `1 + x b` or `x b`. `foldLow x` contracts the
lowest `t` bits of a table with more bits.

The Rust has the fold on flat vectors. Position `lam + 2 ^ k * i` of the flat vector is entry `i` of
the table at `lam` (`flatIdx`), and bit `b` of the number `lam` is `lam b`.

Rust references are to `crates/hinoki/src/` of `zakura-core/common` at `aebabca8`.

## Results

* Tables: `sum_eqTable` (the table sums to `1`) and `foldN_replicated` (a replicated value folds to
  itself).
* Order of folds: `foldN_succ`.
* The sumcheck round: `sumcheck_round_bilin`, `sumcheck_round_dual`.
* Multiples of `(1 + x, x)`: `pairDual_decomp`, `pairDual_of_skew_eq_zero`.
* Tensors: `foldPair_pairTensor`, `theta_mul_delta`, `coeffZero_pairTensor`, `coeffTwo_pairTensor`.

## Scalars

`B` is a commutative ring. The statements with `[CharP B 2]` need it: in general
`∑ lam, eqTable x lam = ∏ b, (1 + 2 * x b)`. The Rust works in `GF(2^128)`.
-/

namespace PQZcash.Hinoki.ZK.Fold

open Finset LinearMap Module

variable {B M N : Type*} [CommRing B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-! ## One fold -/

/-- The weights `(1 + x, x)` of one fold with challenge `x`. This is `equality_table` of
`binary_field.rs:334` for a single point. -/
def eqBit (x : B) : Fin 2 → B := ![1 + x, x]

/-- The weight of the even half is `1 + x`. -/
@[simp] theorem eqBit_zero (x : B) : eqBit x 0 = 1 + x := rfl

/-- The weight of the odd half is `x`. -/
@[simp] theorem eqBit_one (x : B) : eqBit x 1 = x := rfl

/-- One fold of a pair of halves: `(1 + x) • v 0 + x • v 1`. With `v 0` the even entries and `v 1`
the odd entries this is `bind_low` of `pcs/beep/mod.rs:714`. -/
def foldPair (x : B) : (Fin 2 → M) →ₗ[B] M :=
  (1 + x) • LinearMap.proj 0 + x • LinearMap.proj 1

/-- One fold, unfolded: `(1 + x) • v 0 + x • v 1`. -/
theorem foldPair_apply (x : B) (v : Fin 2 → M) : foldPair x v = (1 + x) • v 0 + x • v 1 := rfl

/-- A pair with twice the same value folds to that value, for every challenge. -/
theorem foldPair_replicated [CharP B 2] (x : B) {v : Fin 2 → M} {c : M} (h : ∀ b, v b = c) :
    foldPair x v = c := by
  rw [foldPair_apply, h 0, h 1, ← add_smul, add_assoc, CharTwo.add_self_eq_zero, add_zero,
    one_smul]

/-! ## The equality table and `k` folds -/

/-- The equality table at the point `x`: the product over the bits `b` of `1 + x b` if `lam b = 0`
and `x b` if `lam b = 1`. Bit `0` goes with the first challenge, as in `equality_table` of
`binary_field.rs:334`. -/
def eqTable {k : ℕ} (x : Fin k → B) (lam : Fin k → Fin 2) : B :=
  ∏ b, eqBit (x b) (lam b)

/-- `k` folds of a table indexed by the `k` lowest index bits: `∑ lam, eqTable x lam • v lam`.
`foldN_succ` shows that this is `bind_low` applied `k` times, lowest bit first. -/
def foldN {k : ℕ} (x : Fin k → B) : ((Fin k → Fin 2) → M) →ₗ[B] M :=
  ∑ lam, eqTable x lam • LinearMap.proj lam

/-- `k` folds, unfolded: the sum over the lanes of `eqTable x lam • v lam`. Used here and in
`LayoutS.lean` and `ColumnSlices.lean` to compute a fold entry by entry. -/
theorem foldN_apply {k : ℕ} (x : Fin k → B) (v : (Fin k → Fin 2) → M) :
    foldN x v = ∑ lam, eqTable x lam • v lam := by
  simp [foldN]

/-- The table splits off its lowest bit. This is the loop of `equality_table` read backwards. -/
theorem eqTable_cons {k : ℕ} (x : Fin (k + 1) → B) (b : Fin 2) (lam : Fin k → Fin 2) :
    eqTable x (Fin.cons b lam) = eqBit (x 0) b * eqTable (Fin.tail x) lam := by
  simp [eqTable, Fin.prod_univ_succ, Fin.tail]

/-- **The equality table sums to `1`**, for every point. -/
theorem sum_eqTable [CharP B 2] {k : ℕ} (x : Fin k → B) : ∑ lam, eqTable x lam = 1 := by
  have h : ∀ b : Fin k, ∑ c : Fin 2, eqBit (x b) c = 1 := fun b => by
    rw [Fin.sum_univ_two, eqBit_zero, eqBit_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  calc ∑ lam, eqTable x lam = ∏ b, ∑ c : Fin 2, eqBit (x b) c := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; rfl
    _ = 1 := by simp only [h, Finset.prod_const_one]

/-- **A replicated value folds to itself.** If the table holds the same `c` at every `lam`, then
`foldN x v = c` for every point `x`. -/
theorem foldN_replicated [CharP B 2] {k : ℕ} (x : Fin k → B) {v : (Fin k → Fin 2) → M} {c : M}
    (h : ∀ lam, v lam = c) : foldN x v = c := by
  simp only [foldN_apply, h, ← Finset.sum_smul, sum_eqTable, one_smul]

/-- No fold: the table has one entry, and `foldN` returns it. -/
theorem foldN_zero (x : Fin 0 → B) (v : (Fin 0 → Fin 2) → M) : foldN x v = v default := by
  rw [foldN_apply, Fintype.sum_unique]
  simp only [eqTable, univ_eq_empty, prod_empty, one_smul]
  exact congrArg v (Subsingleton.elim _ _)

/-- `k + 1` folds are one fold of the lowest bit with `x 0`, then `k` folds with the other
challenges. This is the order of `bind_low` in the rounds of `pcs/beep/mod.rs`. -/
theorem foldN_succ {k : ℕ} (x : Fin (k + 1) → B) (v : (Fin (k + 1) → Fin 2) → M) :
    foldN x v = foldN (Fin.tail x) fun lam => foldPair (x 0) fun b => v (Fin.cons b lam) := by
  simp only [foldN_apply, foldPair_apply]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Fin 2)
    (fun p => eqTable x (Fin.cons p.1 p.2) • v (Fin.cons p.1 p.2)) _ fun _ => rfl,
    Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam _ => ?_
  simp only [eqTable_cons, eqBit_zero, eqBit_one, smul_add, smul_smul]
  congr 1 <;> rw [mul_comm]

/-- A table on `j + 1` bits as the pair, indexed by the lowest bit, of tables on the other `j`
bits. -/
def unconsTable (j : ℕ) : ((Fin (j + 1) → Fin 2) → M) ≃ₗ[B] (Fin 2 → (Fin j → Fin 2) → M) :=
  (LinearEquiv.funCongrLeft B M (Fin.consEquiv fun _ : Fin (j + 1) => Fin 2)).trans
    (LinearEquiv.curry B M (Fin 2) (Fin j → Fin 2))

/-- Entry `mu` of half `b` of `unconsTable j v` is `v` at the table index `Fin.cons b mu`. -/
@[simp] theorem unconsTable_apply (j : ℕ) (v : (Fin (j + 1) → Fin 2) → M) (b : Fin 2)
    (mu : Fin j → Fin 2) : unconsTable (B := B) j v b mu = v (Fin.cons b mu) := rfl

/-- `foldN_succ` as a composition. The first fold is `foldPair` on a pair of tables. -/
theorem foldN_succ_eq_comp {k : ℕ} (x : Fin (k + 1) → B) :
    (foldN x : ((Fin (k + 1) → Fin 2) → M) →ₗ[B] M) =
      foldN (Fin.tail x) ∘ₗ foldPair (x 0) ∘ₗ (unconsTable k).toLinearMap :=
  LinearMap.ext fun v => foldN_succ x v

/-! ## Functionals of a pair -/

/-- The functional `g ⊗ ψ` of a pair, `v ↦ g 0 * ψ (v 0) + g 1 * ψ (v 1)`. The note writes
`[g; ψ]`. A DEEP value is `pairDual ![1, 0] ψ` or `pairDual ![0, 1] ψ`. -/
def pairDual (g : Fin 2 → B) (ψ : Dual B M) : Dual B (Fin 2 → M) :=
  g 0 • ψ ∘ₗ LinearMap.proj 0 + g 1 • ψ ∘ₗ LinearMap.proj 1

/-- `g ⊗ ψ`, unfolded: `v ↦ g 0 * ψ (v 0) + g 1 * ψ (v 1)`. -/
theorem pairDual_apply (g : Fin 2 → B) (ψ : Dual B M) (v : Fin 2 → M) :
    pairDual g ψ v = g 0 * ψ (v 0) + g 1 * ψ (v 1) := rfl

/-- `g ⊗ ψ` is additive in `g`. With `pairDual_smul` it lets `Level.lean` split a functional
of a pair along `g`. -/
theorem pairDual_add (g g' : Fin 2 → B) (ψ : Dual B M) :
    pairDual (g + g') ψ = pairDual g ψ + pairDual g' ψ := by
  refine LinearMap.ext fun v => ?_
  simp only [pairDual_apply, Pi.add_apply, LinearMap.add_apply]
  ring

/-- `g ⊗ ψ` is homogeneous in `g`. -/
theorem pairDual_smul (c : B) (g : Fin 2 → B) (ψ : Dual B M) :
    pairDual (c • g) ψ = c • pairDual g ψ := by
  refine LinearMap.ext fun v => ?_
  simp only [pairDual_apply, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- `0 ⊗ ψ` is the zero functional. -/
@[simp] theorem pairDual_zero (ψ : Dual B M) : pairDual (0 : Fin 2 → B) ψ = 0 := by
  refine LinearMap.ext fun v => ?_
  simp [pairDual_apply]

/-- `g ⊗ ψ` is additive in `ψ`. -/
theorem pairDual_add_right (g : Fin 2 → B) (ψ ψ' : Dual B M) :
    pairDual g (ψ + ψ') = pairDual g ψ + pairDual g ψ' := by
  refine LinearMap.ext fun v => ?_
  simp only [pairDual_apply, LinearMap.add_apply]
  ring

/-- The sum of the two halves of a pair. -/
def halfSum : (Fin 2 → M) →ₗ[B] M :=
  LinearMap.proj (R := B) (φ := fun _ : Fin 2 => M) 0 + LinearMap.proj 1

/-- The sum of the halves, unfolded. -/
@[simp] theorem halfSum_apply (v : Fin 2 → M) : halfSum (B := B) v = v 0 + v 1 := rfl

/-- How far `g` is from a multiple of `(1 + x, x)`: `x * g 0 + (1 + x) * g 1`. It vanishes on
`eqBit x` in characteristic `2`. -/
def skew (x : B) (g : Fin 2 → B) : B := x * g 0 + (1 + x) * g 1

/-- `skew x` is additive in `g`. With `skew_smul` it computes the skew of a combination of
pairs in `Level0.lean`. -/
theorem skew_add (x : B) (g g' : Fin 2 → B) : skew x (g + g') = skew x g + skew x g' := by
  simp only [skew, Pi.add_apply]
  ring

/-- `skew x` is homogeneous in `g`. -/
theorem skew_smul (x c : B) (g : Fin 2 → B) : skew x (c • g) = c * skew x g := by
  simp only [skew, Pi.smul_apply, smul_eq_mul]
  ring

/-- Splitting a functional of a pair: `g ⊗ ψ` is `g 0 + g 1` times `ψ` of the folded vector,
plus `skew x g` times `ψ` of the sum of the halves. The first part factors through the fold. -/
theorem pairDual_decomp [CharP B 2] (x : B) (g : Fin 2 → B) (ψ : Dual B M) :
    pairDual g ψ = (g 0 + g 1) • ψ ∘ₗ foldPair x + skew x g • ψ ∘ₗ halfSum := by
  refine LinearMap.ext fun v => ?_
  simp only [pairDual_apply, foldPair_apply, skew, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, halfSum_apply, map_add, map_smul, smul_eq_mul]
  linear_combination (-(x * g 0 * ψ (v 0) + x * g 0 * ψ (v 1) + (1 + x) * g 1 * ψ (v 0) +
    x * g 1 * ψ (v 1))) * CharTwo.two_eq_zero (R := B)

/-- If `skew x g = 0` then `g ⊗ ψ` factors through the fold, with factor `g 0 + g 1`. -/
theorem pairDual_of_skew_eq_zero [CharP B 2] {x : B} {g : Fin 2 → B} (h : skew x g = 0)
    (ψ : Dual B M) : pairDual g ψ = (g 0 + g 1) • ψ ∘ₗ foldPair x := by
  rw [pairDual_decomp x, h, zero_smul, add_zero]

/-! ## The sumcheck round -/

/-- **The sumcheck round, for any pairing.** For a bilinear `β`, pairs `v` and `w`, and
`c₀ = β (v 0) (w 0)`, `c₂ = β (v 0 + v 1) (w 0 + w 1)`, `H = β (v 0) (w 0) + β (v 1) (w 1)`:
`β (fold v) (fold w) = c₀ + x * (H + (1 + x) * c₂)`. This is the claim update of
`pcs/beep/mod.rs:845`, with `c₀`, `c₂` the two coefficients computed at `:827`. -/
theorem sumcheck_round_bilin [CharP B 2] (β : M →ₗ[B] N →ₗ[B] B) (x : B) (v : Fin 2 → M)
    (w : Fin 2 → N) :
    β (foldPair x v) (foldPair x w) =
      β (v 0) (w 0) +
        x * ((β (v 0) (w 0) + β (v 1) (w 1)) + (1 + x) * β (v 0 + v 1) (w 0 + w 1)) := by
  simp only [foldPair_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  linear_combination (-(x * β (v 1) (w 1))) * CharTwo.two_eq_zero (R := B)

/-- The first sumcheck coefficient as a functional of the message pair, for weights `w` given as a
pair of functionals: `v ↦ w 0 (v 0)`. -/
def coeffZero (w : Fin 2 → Dual B M) : Dual B (Fin 2 → M) := w 0 ∘ₗ LinearMap.proj 0

/-- The second sumcheck coefficient as a functional of the message pair:
`v ↦ (w 0 + w 1) (v 0 + v 1)`. -/
def coeffTwo (w : Fin 2 → Dual B M) : Dual B (Fin 2 → M) := (w 0 + w 1) ∘ₗ halfSum

/-- The claim before the round as a functional of the message pair: `v ↦ w 0 (v 0) + w 1 (v 1)`. -/
def pairing (w : Fin 2 → Dual B M) : Dual B (Fin 2 → M) :=
  w 0 ∘ₗ LinearMap.proj 0 + w 1 ∘ₗ LinearMap.proj 1

/-- The sumcheck round as an identity of functionals of the message: the folded weights on
the folded message are `c₀ + x (H + (1 + x) c₂)`. -/
theorem sumcheck_round_dual [CharP B 2] (x : B) (w : Fin 2 → Dual B M) :
    foldPair x w ∘ₗ foldPair x =
      coeffZero w + x • (pairing w + (1 + x) • coeffTwo w) := by
  refine LinearMap.ext fun v => ?_
  have h := sumcheck_round_bilin (LinearMap.id : Dual B M →ₗ[B] Dual B M) x w v
  simp only [LinearMap.id_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, coeffZero,
    coeffTwo, pairing, LinearMap.proj_apply, halfSum_apply, smul_eq_mul]
  exact h

/-- The coefficient `c₀` as a functional of a pair: `[1, 0] ⊗ w 0`. With the two lemmas after
it, `Level.lean` writes every sumcheck functional of a round in the `pairDual` form. -/
theorem coeffZero_eq_pairDual (w : Fin 2 → Dual B M) : coeffZero w = pairDual ![1, 0] (w 0) := by
  refine LinearMap.ext fun v => ?_
  simp [coeffZero, pairDual_apply]

/-- The coefficient `c₂` as a functional of a pair: `[1, 1] ⊗ (w 0 + w 1)`. -/
theorem coeffTwo_eq_pairDual (w : Fin 2 → Dual B M) :
    coeffTwo w = pairDual ![1, 1] (w 0 + w 1) := by
  refine LinearMap.ext fun v => ?_
  simp only [coeffTwo, pairDual_apply, LinearMap.comp_apply, halfSum_apply, LinearMap.add_apply,
    map_add, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

/-- The claim before the round as a functional of a pair:
`[1, 0] ⊗ w 0 + [0, 1] ⊗ w 1`. -/
theorem pairing_eq_pairDual (w : Fin 2 → Dual B M) :
    pairing w = pairDual ![1, 0] (w 0) + pairDual ![0, 1] (w 1) := by
  refine LinearMap.ext fun v => ?_
  simp [pairing, pairDual_apply]

/-! ## Tensors -/

/-- The pair `g ⊗ u`, with halves `g 0 • u` and `g 1 • u`. -/
def pairTensor (g : Fin 2 → B) (u : M) : Fin 2 → M := fun b => g b • u

/-- Half `b` of `g ⊗ u` is `g b • u`. -/
@[simp] theorem pairTensor_apply (g : Fin 2 → B) (u : M) (b : Fin 2) :
    pairTensor g u b = g b • u := rfl

/-- `g ⊗ u` folds to a multiple of `u`. The factor is the fold of `g` itself,
`(1 + x) * g 0 + x * g 1`. -/
theorem foldPair_pairTensor (x : B) (g : Fin 2 → B) (u : M) :
    foldPair x (pairTensor g u) = foldPair x g • u := by
  simp only [foldPair_apply, pairTensor_apply, smul_smul, add_smul, smul_eq_mul]

/-- The note's `θ`: the factor by which the evaluation pair `(1, a)` folds. -/
def theta (x a : B) : B := 1 + x + x * a

/-- The note's `δ`: how far the evaluation pair `(1, a)` is from a multiple of `(1 + x, x)`. -/
def delta (x a : B) : B := x + a + x * a

/-- The evaluation pair `(1, a)` folds to `θ`. A step of `foldPair_evalPair`. -/
theorem foldPair_one_cons (x a : B) : foldPair x ![1, a] = theta x a := by
  simp [foldPair_apply, theta]

/-- The skew of the evaluation pair `(1, a)` is `δ`. Used in `Level0.lean`. -/
theorem skew_one_cons (x a : B) : skew x ![1, a] = delta x a := by
  simp only [skew, delta, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- An evaluation vector `(1, a) ⊗ up` folds to `θ • up`. -/
theorem foldPair_evalPair (x a : B) (u : M) :
    foldPair x (pairTensor ![1, a] u) = theta x a • u := by
  rw [foldPair_pairTensor, foldPair_one_cons]

/-- `θ δ = (x² + x) (1 + a)² + a`, in every characteristic. -/
theorem theta_mul_delta (x a : B) :
    theta x a * delta x a = (x ^ 2 + x) * (1 + a) ^ 2 + a := by
  unfold theta delta
  ring

/-- The coefficient `c₀` for weights `g ⊗ ψ` reads the even half through `ψ`, scaled by `g 0`. -/
theorem coeffZero_pairTensor (g : Fin 2 → B) (ψ : Dual B M) :
    coeffZero (pairTensor g ψ) = g 0 • pairDual ![1, 0] ψ := by
  refine LinearMap.ext fun v => ?_
  simp [coeffZero, pairDual_apply]

/-- The coefficient `c₂` for weights `g ⊗ ψ` reads the sum of the halves through `ψ`, scaled by
`g 0 + g 1`. For an evaluation pair `(1, a)` the scale is `1 + a`. -/
theorem coeffTwo_pairTensor (g : Fin 2 → B) (ψ : Dual B M) :
    coeffTwo (pairTensor g ψ) = (g 0 + g 1) • pairDual ![1, 1] ψ := by
  refine LinearMap.ext fun v => ?_
  simp only [coeffTwo, pairDual_apply, pairTensor_apply, LinearMap.comp_apply, halfSum_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  ring

/-! ## Flat vectors -/

section Flat

variable {m : ℕ}

/-- Position `lam + 2 ^ k * i` of a flat vector of length `2 ^ k * m`, where the low part `lam`
has the bits `lam b`. -/
def flatIdx (k m : ℕ) : (Fin k → Fin 2) × Fin m ≃ Fin (2 ^ k * m) :=
  ((Equiv.prodCongr finFunctionFinEquiv (Equiv.refl (Fin m))).trans (Equiv.prodComm _ _)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m (2 ^ k))))

/-- The flat position of `(lam, i)` is the number with bits `lam b`, plus `2 ^ k * i`. Used in
`GoodProbH2Novel.lean` to compare positions by their numbers. -/
theorem flatIdx_val (k m : ℕ) (lam : Fin k → Fin 2) (i : Fin m) :
    (flatIdx k m (lam, i)).val = ∑ b, (lam b).val * 2 ^ b.val + 2 ^ k * i.val := by
  simp [flatIdx]

/-- The low part of a position is below `2 ^ k`. -/
theorem sum_bits_lt {k : ℕ} (lam : Fin k → Fin 2) : ∑ b, (lam b).val * 2 ^ b.val < 2 ^ k := by
  rw [← finFunctionFinEquiv_apply]
  exact (finFunctionFinEquiv lam).isLt

end Flat

end PQZcash.Hinoki.ZK.Fold

module

public import PQZcash.Hinoki.ZK.CoinFreeCantor

@[expose] public section

/-!
# `F128` has a basis equal to its own twist: a Cantor basis

`CoinFreeCantor.lean` proves, for a basis that is `SelfTwisted`, that the pruned public check
has no bad pattern of positions. This file proves that the hypothesis is not empty: `F128` has
a Cantor basis of length `128`, and a Cantor basis is `SelfTwisted`. It is evidence for a
design decision. The code and the other files keep the basis `Novel.beta128`, which is not a
Cantor basis.

## The setting

A Cantor basis is a sequence with `β 0 = 1` and `β (i + 1) ^ 2 + β (i + 1) = β i`. Write
`step z = z ^ 2 + z`. It is additive in characteristic two, and its kernel is `{0, 1}`. The
iterate `step^[2 ^ k]` is `z ↦ z ^ 2 ^ 2 ^ k + z`, which is zero on a field with `2 ^ 2 ^ k`
elements. The iterate `step^[2 ^ k - 1]` is a polynomial of degree `2 ^ (2 ^ k - 1)`, less
than the number of elements, so it is not zero at some `v`. Its value at `v` is in the kernel
of `step` and is not zero, so it is `1`. The basis is `β i = step^[2 ^ k - 1 - i] v`.

No sequence in a finite field satisfies the recursion for all `i`: the lemmas here ask it for
`i < M`, and `M = 2 ^ k - 1` is the largest possible in a field with `2 ^ 2 ^ k` elements.

## Results

* `step_iterate_two_pow`: `step^[2 ^ k] z = z ^ 2 ^ 2 ^ k + z`.
* `exists_cantor`: a field with `2 ^ 2 ^ k` elements has a Cantor basis of length `2 ^ k`.
* `cantor_eval_S_le`, `cantor_twistBasis_eq`: the twisted elements of a Cantor basis are its
  own elements, `twistBasis β k b = β b` for `k + b ≤ M`.
* `selfTwisted_of_cantor`: a Cantor basis is `SelfTwisted β k r` for `k + r ≤ M + 1`.
* `linearIndependent_of_cantor`: its elements are linearly independent over `ZMod 2`.
* `exists_cantor_F128`, `exists_selfTwisted_F128`: the two facts for `F128`, with `M = 127`.
* `exists_basis_recovery_pruned_complete`: some basis of `F128` has no bad pattern at
  Recovery, and the pruned check fails for one header with probability at most
  `(74 + 57 · 2 ^ 15 + 155822) / 2 ^ 128`.

## What is on paper only

A Cantor basis of length `m` exists in the field with `2 ^ n` elements if and only if
`2 ^ k` divides `n`, for the least `k` with `m ≤ 2 ^ k`. This file proves the case `n = 2 ^ k`,
which is the case of `F128`. `notes/cantor.md` has the argument for the general statement.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeCantor

open PQZcash.Oracle PQZcash.Fields LinearMap Module Polynomial Disclosures LayoutS GoodCheck
  NovelCoins Novel GoodProb CoinFreeBound Prune
open scoped ENNReal

/-! ## The map `z ↦ z ^ 2 + z` -/

section Step

variable {B : Type*} [Field B]

/-- The map `z ↦ z ^ 2 + z` of the recursion of a Cantor basis. -/
def step (z : B) : B := z ^ 2 + z

/-- The polynomial whose value at `z` is `step^[j] z`. -/
noncomputable def stepPoly : ℕ → B[X]
  | 0 => X
  | j + 1 => stepPoly j ^ 2 + stepPoly j

/-- `stepPoly j` evaluates to `step^[j]`. With `natDegree_stepPoly` it bounds the roots of
`step^[j]` in `exists_step_iterate_ne_zero`. -/
theorem eval_stepPoly (j : ℕ) (z : B) : (stepPoly j).eval z = step^[j] z := by
  induction j with
  | zero => simp [stepPoly]
  | succ j ih =>
    rw [stepPoly, eval_add, eval_pow, ih, Function.iterate_succ_apply']
    rfl

/-- `stepPoly j` has degree exactly `2 ^ j`, so it is nonzero and has at most `2 ^ j` roots.
Used by `exists_step_iterate_ne_zero`. -/
theorem natDegree_stepPoly (j : ℕ) : (stepPoly (B := B) j).natDegree = 2 ^ j := by
  induction j with
  | zero => simp [stepPoly]
  | succ j ih =>
    have h2 : (stepPoly (B := B) j ^ 2).natDegree = 2 * 2 ^ j := by rw [natDegree_pow, ih]
    have hlt : (stepPoly (B := B) j).natDegree < (stepPoly (B := B) j ^ 2).natDegree := by
      rw [h2, ih]
      have := Nat.two_pow_pos j
      omega
    rw [stepPoly, natDegree_add_eq_left_of_natDegree_lt hlt, h2, pow_succ, mul_comm]

/-- `step` fixes `0`. With `step_add` it makes `step` an additive map in
`linearIndependent_of_cantor`, and `step^[m]` stays at `0` in `step_iterate_cantor_of_lt`. -/
theorem step_zero : step (0 : B) = 0 := by simp [step]

/-- Some point is not a root of `step^[j]`, in a finite field with more than `2 ^ j`
elements: `step^[j]` is a polynomial of degree `2 ^ j`. -/
theorem exists_step_iterate_ne_zero [Fintype B] {j : ℕ} (hj : 2 ^ j < Fintype.card B) :
    ∃ v : B, step^[j] v ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : stepPoly (B := B) j = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ
      (fun z _ => by rw [eval_stepPoly, hall])
      (by rw [natDegree_stepPoly, Finset.card_univ]; exact hj)
  have h1 := natDegree_stepPoly (B := B) j
  rw [h0, natDegree_zero] at h1
  exact (Nat.two_pow_pos j).ne h1

variable [CharP B 2]

/-- In characteristic two `step` is additive: `(y + z) ^ 2 = y ^ 2 + z ^ 2`. This makes
`step^[j]` a `ZMod 2`-linear map in `linearIndependent_of_cantor`. -/
theorem step_add (y z : B) : step (y + z) = step y + step z := by
  simp only [step, CharTwo.add_sq]
  abel

/-- In characteristic two `step 1 = 1 + 1 = 0`: one step past the first element `β 0 = 1` of a
Cantor basis lands at `0` (`step_iterate_cantor_of_lt`). -/
theorem step_one : step (1 : B) = 0 := by
  rw [step, one_pow, CharTwo.add_self_eq_zero]

/-- In characteristic two, `step^[2 ^ k] z = z ^ 2 ^ 2 ^ k + z`. -/
theorem step_iterate_two_pow (k : ℕ) (z : B) : step^[2 ^ k] z = z ^ 2 ^ 2 ^ k + z := by
  induction k generalizing z with
  | zero => simp [step]
  | succ k ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have e : (2 : ℕ) ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by
      rw [← pow_add, ← two_mul, ← pow_succ']
    have hit : step^[2 ^ (k + 1)] z = step^[2 ^ k] (step^[2 ^ k] z) := by
      rw [pow_succ, mul_two, Function.iterate_add_apply]
    rw [hit, ih, ih, add_pow_char_pow, ← pow_mul, ← e, add_assoc,
      ← add_assoc (z ^ 2 ^ 2 ^ k), CharTwo.add_self_eq_zero, zero_add]

/-- On a field with `2 ^ 2 ^ k` elements, `step^[2 ^ k]` is zero. -/
theorem step_iterate_card [Fintype B] {k : ℕ} (hc : Fintype.card B = 2 ^ 2 ^ k) (z : B) :
    step^[2 ^ k] z = 0 := by
  rw [step_iterate_two_pow, ← hc, FiniteField.pow_card, CharTwo.add_self_eq_zero]

/-- **A field with `2 ^ 2 ^ k` elements has a Cantor basis of length `2 ^ k`**: a sequence with
`β 0 = 1` and `β (i + 1) ^ 2 + β (i + 1) = β i` for `i < 2 ^ k - 1`. The module docstring has
the argument. -/
theorem exists_cantor [Fintype B] {k : ℕ} (hc : Fintype.card B = 2 ^ 2 ^ k) :
    ∃ β : ℕ → B, β 0 = 1 ∧ ∀ i < 2 ^ k - 1, β (i + 1) ^ 2 + β (i + 1) = β i := by
  have hpos := Nat.two_pow_pos k
  obtain ⟨v, hv⟩ := exists_step_iterate_ne_zero (B := B) (j := 2 ^ k - 1) (by
    rw [hc]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine ⟨fun i => step^[2 ^ k - 1 - i] v, ?_, fun i hi => ?_⟩
  · -- The value `u` of `step^[2 ^ k - 1]` at `v` is not zero and `step u = 0`, so `u = 1`.
    have e1 : (2 ^ k - 1).succ = 2 ^ k := by omega
    have hu : step (step^[2 ^ k - 1] v) = 0 := by
      rw [← Function.iterate_succ_apply' step, e1, step_iterate_card hc]
    have hmul : step^[2 ^ k - 1] v * (step^[2 ^ k - 1] v + 1) = 0 := by
      rw [mul_add, mul_one, ← sq]
      exact hu
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hv
    · exact CharTwo.add_eq_zero.mp h
  · have e : 2 ^ k - 1 - i = (2 ^ k - 1 - (i + 1)) + 1 := by omega
    change step (step^[2 ^ k - 1 - (i + 1)] v) = step^[2 ^ k - 1 - i] v
    rw [e, Function.iterate_succ_apply']

end Step

/-! ## A Cantor basis is equal to its own twist -/

section Cantor

variable {B : Type*} [Field B] (β : ℕ → B) {M : ℕ}

/-- For a Cantor basis up to index `M`, `S β k (β (k + i)) = β i` when `k + i ≤ M`, and so
every normalizer `S β k (β k)` is `1`. -/
theorem cantor_eval_S_le (h0 : β 0 = 1) (hs : ∀ i < M, β (i + 1) ^ 2 + β (i + 1) = β i)
    (k : ℕ) : ∀ i, k + i ≤ M → (Novel.S β k).eval (β (k + i)) = β i := by
  induction k with
  | zero =>
    intro i _
    simp [S_zero]
  | succ k ih =>
    intro i hi
    have hn : normalizer β k = 1 := by
      rw [normalizer]
      simpa [h0] using ih 0 (by omega)
    rw [eval_S_succ, hn, show k + 1 + i = k + (i + 1) by omega, ih (i + 1) (by omega),
      ← hs i (by omega)]
    ring

/-- **The twisted elements of a Cantor basis are its own elements**: `twistBasis β k b = β b`
for `k + b ≤ M`. -/
theorem cantor_twistBasis_eq (h0 : β 0 = 1) (hs : ∀ i < M, β (i + 1) ^ 2 + β (i + 1) = β i)
    {k b : ℕ} (h : k + b ≤ M) : twistBasis β k b = β b := by
  have hn : normalizer β k = 1 := by
    rw [normalizer]
    simpa [h0] using cantor_eval_S_le β h0 hs k 0 (by omega)
  change (Shat β k).eval (β (k + b)) = β b
  rw [eval_Shat, hn, inv_one, mul_one, cantor_eval_S_le β h0 hs k b h]

/-- A Cantor basis up to index `M` is `SelfTwisted β k r` for `k + r ≤ M + 1`. -/
theorem selfTwisted_of_cantor (h0 : β 0 = 1)
    (hs : ∀ i < M, β (i + 1) ^ 2 + β (i + 1) = β i) {k r : ℕ} (h : k + r ≤ M + 1) :
    SelfTwisted β k r :=
  selfTwisted_of_twistBasis_eq β fun _ hb => cantor_twistBasis_eq β h0 hs (by omega)

/-- `i` steps take the element `β i` of a Cantor basis down to `β 0 = 1`, since each step
maps `β (i + 1)` to `β i`. The nonzero value at `β i` in `linearIndependent_of_cantor`. -/
theorem step_iterate_cantor (h0 : β 0 = 1) (hs : ∀ i < M, β (i + 1) ^ 2 + β (i + 1) = β i) :
    ∀ i ≤ M, step^[i] (β i) = 1
  | 0, _ => h0
  | i + 1, hi => by
    rw [Function.iterate_succ_apply, show step (β (i + 1)) = β i from hs i (by omega)]
    exact step_iterate_cantor h0 hs i (by omega)

variable [CharP B 2]

/-- `step^[j]` is zero at the elements of a Cantor basis of index below `j`. -/
theorem step_iterate_cantor_of_lt (h0 : β 0 = 1)
    (hs : ∀ i < M, β (i + 1) ^ 2 + β (i + 1) = β i) {i j : ℕ} (hi : i ≤ M) (hij : i < j) :
    step^[j] (β i) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + (i + 1) := ⟨j - (i + 1), by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply',
    step_iterate_cantor β h0 hs i hi, step_one, Function.iterate_fixed step_zero]

/-- **The elements `β 0, …, β M` of a Cantor basis are linearly independent over `ZMod 2`.**
`step^[j]` is additive, it is zero at `β i` for `i < j`, and it is `1` at `β j`. So `β j` is
not in the span of the elements before it. -/
theorem linearIndependent_of_cantor [Module (ZMod 2) B] (h0 : β 0 = 1)
    (hs : ∀ i < M, β (i + 1) ^ 2 + β (i + 1) = β i) :
    LinearIndependent (ZMod 2) fun i : Fin (M + 1) => β i := by
  let g : B →ₗ[ZMod 2] B :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := step, map_zero' := step_zero, map_add' := step_add }
  have hg : ∀ (j : ℕ) (x : B), (g ^ j) x = step^[j] x := fun j x => by
    rw [Module.End.pow_apply]
    rfl
  have hall : ∀ j, j ≤ M + 1 → LinearIndependent (ZMod 2) fun i : Fin j => β i := by
    intro j
    induction j with
    | zero => exact fun _ => linearIndependent_empty_type
    | succ j ih =>
      intro hj
      refine linearIndependent_finSucc'.mpr ⟨ih (by omega), fun hmem => ?_⟩
      have hle : Submodule.span (ZMod 2)
          (Set.range (Fin.init fun i : Fin (j + 1) => β i)) ≤ LinearMap.ker (g ^ j) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        refine LinearMap.mem_ker.mpr ?_
        rw [hg]
        exact step_iterate_cantor_of_lt β h0 hs (by have := i.isLt; omega) i.isLt
      have h1 : (g ^ j) (β j) = 0 := LinearMap.mem_ker.mp (hle hmem)
      rw [hg, step_iterate_cantor β h0 hs j (by omega)] at h1
      exact one_ne_zero h1
  exact hall (M + 1) le_rfl

end Cantor

/-! ## `F128` -/

section F128

attribute [local instance] zmodModule128

/-- **`F128` has a Cantor basis of length `128`.** -/
theorem exists_cantor_F128 :
    ∃ β : ℕ → F128, β 0 = 1 ∧ ∀ i < 127, β (i + 1) ^ 2 + β (i + 1) = β i :=
  exists_cantor (B := F128) (k := 7) F128.card

/-- **`F128` has a basis equal to its own twist.** Its first `128` elements are linearly
independent over `ZMod 2`, its twisted elements are its own (`twistBasis β k b = β b` for
`k + b ≤ 127`), and it is `SelfTwisted` at the `3` lane bits of level 1 of Recovery. -/
theorem exists_selfTwisted_F128 :
    ∃ β : ℕ → F128, LinearIndependent (ZMod 2) (fun i : Fin 128 => β i) ∧
      (∀ k b, k + b ≤ 127 → twistBasis β k b = β b) ∧ SelfTwisted β 3 8 := by
  obtain ⟨β, h0, hs⟩ := exists_cantor_F128
  exact ⟨β, linearIndependent_of_cantor β h0 hs, fun _ _ h => cantor_twistBasis_eq β h0 hs h,
    selfTwisted_of_cantor β h0 hs (by norm_num)⟩

/-- **Some basis of `F128` has no bad pattern of positions at Recovery, and with it the pruned
check fails for one header with probability at most
`74 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128`.** The basis is a Cantor basis. This
shows that the hypotheses of
`recovery_goodCheckPruned_fail_pins_selfTwisted_prob_le` can be met. It is not a statement
about `beta128`, and the check is the pruned check without the zero-coin rule of the designed
prover. -/
theorem exists_basis_recovery_pruned_complete :
    ∃ β : ℕ → F128, LinearIndependent (ZMod 2) (fun i : Fin 128 => β i) ∧
      coinFreeBadPruned β recoveryS (2 ^ 17) (2 ^ 16) = ∅ ∧
      ∀ (ℓ' : Dual F128 (Words F128 Geometry.recovery))
        (z : Fin Geometry.recovery.pins → F128),
        ¬ HeaderBad β (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z →
        (coinLawPins β (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
            {raw | goodCheckPruned recoveryS (novelCoins β raw) ℓ' = false} ≤
          74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128) := by
  obtain ⟨β, hβ, -, htw⟩ := exists_selfTwisted_F128
  exact ⟨β, hβ, recovery_coinFreeBadPruned_eq_empty_of_selfTwisted β hβ (by norm_num) htw,
    fun ℓ' z hz =>
      recovery_goodCheckPruned_fail_pins_selfTwisted_prob_le β hβ (by norm_num) htw ℓ' z hz⟩

end F128

end PQZcash.Hinoki.ZK.CoinFreeCantor

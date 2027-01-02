module

public import PQZcash.Hinoki.ZK.RecoveryAtWorkComplete
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The distance of the Recovery endpoint with proofs of work, as a number

The distance of `recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`
(`RecoveryAtWorkComplete.lean`) is
`blake2sSaltSeedBound 17 16 c q₁ q₃ + blake2sOpenWorkBound 17 16 N₁ N₂ N₃ c q₁ q₃ 0`, a sum of
about twenty terms. This file bounds it by one fraction and evaluates it. Every statement here
holds for every head `head`, so in both orders of the transcript ("Both orders of the
transcript", `KeyOpeningRom.lean`).

## Results

* `recovery_work_error_bound_le`: for trees of `2 ^ 17` and `2 ^ 16` columns, stages of
  `N₁`, `N₂`, `N₃` blocks with `T = N₁ + N₂ + N₃`, `c` attempts, and an observer that asks each
  oracle at most `Q₁` times before the proof and `Q₃` times after it, the distance is at most
  `c * X * (2 ^ 21 + 8 * T) / 2 ^ 256` with `X = Q₁ + Q₃ + c * (T + 2 ^ 19)`, if
  `X ≤ 2 ^ 238`.
* `recovery_sites_error_bound_le`: the same at the schedule `recoveryWorkChains`, where
  `T = n₀ + 978 + recoverySearchBlocks cap bb n₀`.

## How the number compares with an estimate of `2 ^ (-164)`

An estimate of about `2 ^ (-164)` at `c = 2 ^ 10` and `2 ^ 64` queries is the term
`c * m * (q₁ + q₃) / 2 ^ 256` of the leaf oracle, with `m = 2 ^ 17 + 2 ^ 16` columns:
`3 / 2 ^ 165`. It is not the distance of the endpoint with proofs of work. The bound
`blake2sOpenWorkBound` has the term `blake2sSeedBound`, about `c * T * q / 2 ^ 256`, which counts
every block of a stage as a possible seed of a search. The searches of the compact proof alone have
more than `2 ^ 24` blocks at the cap `2 ^ 16` of the Rust. With the cap `128` of the model and the
bits `recoveryBits` on the searches of the opening, `T` is about `2 ^ 27.5` and the bound is at most
`1 / 2 ^ 150` (`recovery_final_rom_numeric_successOnly_finite_security`, `RecoveryFinal.lean`). This
is a statement about the bound that is proved; the distance of the two games may be smaller. A seed
term that counts the 414 searches in place of the blocks would be near the estimate; it is not
proved (the module docstring of `Blake2sOpenWork.lean` says so).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

/-! ## The terms of the bound -/

/-- `n.choose 2 ≤ n * n`. -/
theorem choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n * n := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- A number of at most `2 ^ 256` over `2 ^ 512` is at most `1 / 2 ^ 256`. -/
theorem cast_div_pow_512_le {a : ℕ} (ha : a ≤ 2 ^ 256) :
    (a : ℝ≥0∞) / 2 ^ 512 ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h0 : ((2 : ℝ≥0∞) ^ 256) ≠ 0 := by positivity
  have ht : ((2 : ℝ≥0∞) ^ 256) ≠ ⊤ := by finiteness
  have h512 : ((2 : ℝ≥0∞) ^ 512)⁻¹ = ((2 : ℝ≥0∞) ^ 256)⁻¹ * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ← pow_add]
  have hc : (a : ℝ≥0∞) ≤ 2 ^ 256 := by exact_mod_cast ha
  calc (a : ℝ≥0∞) / 2 ^ 512 = a * ((2 : ℝ≥0∞) ^ 256)⁻¹ * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
        rw [div_eq_mul_inv, h512, mul_assoc]
    _ ≤ 2 ^ 256 * ((2 : ℝ≥0∞) ^ 256)⁻¹ * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ := by rw [ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- `rootGuess h n ≤ 2 / 2 ^ 256` for `2 ^ h * (n + 2 ^ h) ≤ 2 ^ 256`. -/
theorem rootGuess_le_two_mul {h n : ℕ} (hn : 2 ^ h * (n + 2 ^ h) ≤ 2 ^ 256) :
    rootGuess h n ≤ 2 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  refine (rootGuess_le h n).trans ?_
  rw [two_mul, one_div]
  exact add_le_add le_rfl (cast_div_pow_512_le hn)

/-- `nodeGuess h n ≤ 1 / 2 ^ 256` for `2 ^ h * (1 + n + 2 ^ h) ≤ 2 ^ 256`. -/
theorem nodeGuess_le_inv {h n : ℕ} (hn : 2 ^ h * (1 + n + 2 ^ h) ≤ 2 ^ 256) :
    nodeGuess h n ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
  (nodeGuess_le h n).trans (cast_div_pow_512_le hn)

/-- `blake2sSeedBound T t ≤ 2 * T * X / 2 ^ 256` for `t ≤ X` and `T ≤ X`. -/
theorem blake2sSeedBound_le_mul {T X t : ℕ} (ht : t ≤ X) (hT : T ≤ X) :
    blake2sSeedBound T t ≤ ((2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
  have h : ((t : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + (T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) ≤
      2 * ((X : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
    rw [two_mul]
    gcongr
  calc blake2sSeedBound T t ≤ (T : ℝ≥0∞) * (2 * ((X : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by
        rw [blake2sSeedBound]
        gcongr
    _ = _ := by push_cast; ring

local notation "δ" => ((2 : ℝ≥0∞) ^ 256)⁻¹

/-- A number within `2 ^ 18` of `X ≤ 2 ^ 238` is at most `2 ^ 239`. -/
theorem le_two_pow_239 {a X : ℕ} (ha : a ≤ X + 2 ^ 18) (hX : X ≤ 2 ^ 238) : a ≤ 2 ^ 239 :=
  ha.trans ((Nat.add_le_add hX (by norm_num : 2 ^ 18 ≤ 2 ^ 238)).trans (by norm_num))

/-- The term `prog` of `blake2sOpenWorkBound` at the heights of Recovery, for a cache with at
most `X` entries of each oracle: at most `(2 + 2 * T + 2 * 196608) * X / 2 ^ 256`, where
`196608 = 2 ^ 17 + 2 ^ 16` is the number of columns of the two trees. -/
theorem workBound_prog_le {T X t n l : ℕ} (ht : t ≤ X) (hn : n ≤ X) (hl : l ≤ X) (hT : T ≤ X)
    (h19 : 2 ^ 19 ≤ X) (hX : X ≤ 2 ^ 238) :
    (t : ℝ≥0∞) * rootGuess 17 n + blake2sSeedBound T t +
        (((2 ^ 17 + 2 ^ 16) * l + (2 ^ 17 + 2 ^ 16).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 + 2 * T + 2 * 196608 : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  have h₁ : (t : ℝ≥0∞) * rootGuess 17 n ≤ 2 * ((X : ℝ≥0∞) * δ) := by
    calc (t : ℝ≥0∞) * rootGuess 17 n ≤ (X : ℝ≥0∞) * (2 * δ) := by
          gcongr
          exact rootGuess_le_two_mul (by
            calc 2 ^ 17 * (n + 2 ^ 17) ≤ 2 ^ 17 * 2 ^ 239 :=
                  Nat.mul_le_mul_left _ (le_two_pow_239 (by linarith) hX)
              _ = 2 ^ 256 := by norm_num)
      _ = _ := by ring
  have h₃ : (((2 ^ 17 + 2 ^ 16) * l + (2 ^ 17 + 2 ^ 16).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 * 196608 : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    rw [div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul]
    gcongr
    have hc := choose_two_le_sq (2 ^ 17 + 2 ^ 16)
    have hm : (2 ^ 17 + 2 ^ 16 : ℕ) = 196608 := by norm_num
    rw [hm] at hc ⊢
    have h1 : 196608 * l ≤ 196608 * X := Nat.mul_le_mul_left _ hl
    have h2 : 196608 * 196608 ≤ 196608 * X := Nat.mul_le_mul_left _ (by omega)
    omega
  calc _ ≤ 2 * ((X : ℝ≥0∞) * δ) + ((2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) +
        ((2 * 196608 : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) :=
        add_le_add (add_le_add h₁ (blake2sSeedBound_le_mul ht hT)) h₃
    _ = _ := by push_cast; ring

/-- The term `junk` of `blake2sOpenWorkBound` at the heights of Recovery, for caches with at
most `X` entries of each oracle: at most `(4 + 2 * 196608 + 2 * T) * X / 2 ^ 256`. -/
theorem workBound_junk_le {T X kt kn kl bn : ℕ} (hkt : kt ≤ X) (hkn : kn ≤ X) (hkl : kl ≤ X)
    (hbn : bn ≤ X) (hT : T ≤ X) (h19 : 2 ^ 19 ≤ X) (hX : X ≤ 2 ^ 238) :
    (kn : ℝ≥0∞) * nodeGuess 17 bn + (kt : ℝ≥0∞) * rootGuess 17 bn +
        ((kn : ℝ≥0∞) * nodeGuess 16 (bn + (2 ^ 17 - 1)) +
          (((2 ^ 17 + 2 ^ 16) * kl + (2 ^ 17 + 2 ^ 16).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        blake2sSeedBound T kt ≤
      ((4 + 2 * 196608 + 2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  have h₁ : (kn : ℝ≥0∞) * nodeGuess 17 bn ≤ (X : ℝ≥0∞) * δ := by
    gcongr
    exact nodeGuess_le_inv (by
      calc 2 ^ 17 * (1 + bn + 2 ^ 17) ≤ 2 ^ 17 * 2 ^ 239 :=
            Nat.mul_le_mul_left _ (le_two_pow_239 (by linarith) hX)
        _ = 2 ^ 256 := by norm_num)
  have h₂ : (kt : ℝ≥0∞) * rootGuess 17 bn ≤ 2 * ((X : ℝ≥0∞) * δ) := by
    calc (kt : ℝ≥0∞) * rootGuess 17 bn ≤ (X : ℝ≥0∞) * (2 * δ) := by
          gcongr
          exact rootGuess_le_two_mul (by
            calc 2 ^ 17 * (bn + 2 ^ 17) ≤ 2 ^ 17 * 2 ^ 239 :=
                  Nat.mul_le_mul_left _ (le_two_pow_239 (by linarith) hX)
              _ = 2 ^ 256 := by norm_num)
      _ = _ := by ring
  have h₃ : (kn : ℝ≥0∞) * nodeGuess 16 (bn + (2 ^ 17 - 1)) ≤ (X : ℝ≥0∞) * δ := by
    gcongr
    exact nodeGuess_le_inv (by
      have hs : 1 + (bn + 131071) + 2 ^ 16 ≤ 2 ^ 239 :=
        le_two_pow_239 (by linarith) hX
      calc 2 ^ 16 * (1 + (bn + (2 ^ 17 - 1)) + 2 ^ 16) ≤ 2 ^ 16 * 2 ^ 239 :=
            Nat.mul_le_mul_left _ hs
        _ ≤ 2 ^ 256 := by norm_num)
  have h₄ : (((2 ^ 17 + 2 ^ 16) * kl + (2 ^ 17 + 2 ^ 16).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 * 196608 : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    rw [div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul]
    gcongr
    have hc := choose_two_le_sq (2 ^ 17 + 2 ^ 16)
    have hm : (2 ^ 17 + 2 ^ 16 : ℕ) = 196608 := by norm_num
    rw [hm] at hc ⊢
    have h1 : 196608 * kl ≤ 196608 * X := Nat.mul_le_mul_left _ hkl
    have h2 : 196608 * 196608 ≤ 196608 * X := Nat.mul_le_mul_left _ (by omega)
    omega
  calc _ ≤ (X : ℝ≥0∞) * δ + 2 * ((X : ℝ≥0∞) * δ) + ((X : ℝ≥0∞) * δ +
          ((2 * 196608 : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ)) +
        ((2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) :=
        add_le_add (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄))
          (blake2sSeedBound_le_mul hkt hT)
    _ = _ := by push_cast; ring

/-! ## The closed form for any heights -/

/-- The term `prog` of `blake2sOpenWorkBound` at any heights, for a cache with at most `X`
entries of each oracle: at most `(2 + 2 * T + 2 * (2 ^ h₁ + 2 ^ h₂)) * X / 2 ^ 256`.
Conditions: the two trees have at most `X` columns, and `2 ^ h₁ * (2 * X) ≤ 2 ^ 256`. -/
theorem workBound_prog_le_of {h₁ h₂ T X t n l : ℕ} (ht : t ≤ X) (hn : n ≤ X) (hl : l ≤ X)
    (hT : T ≤ X) (hnb : 2 ^ h₁ + 2 ^ h₂ ≤ X) (hX : 2 ^ h₁ * (2 * X) ≤ 2 ^ 256) :
    (t : ℝ≥0∞) * rootGuess h₁ n + blake2sSeedBound T t +
        (((2 ^ h₁ + 2 ^ h₂) * l + (2 ^ h₁ + 2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 + 2 * T + 2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  have hp : 0 < 2 ^ h₂ := Nat.two_pow_pos _
  have h₁' : (t : ℝ≥0∞) * rootGuess h₁ n ≤ 2 * ((X : ℝ≥0∞) * δ) := by
    calc (t : ℝ≥0∞) * rootGuess h₁ n ≤ (X : ℝ≥0∞) * (2 * δ) := by
          gcongr
          exact rootGuess_le_two_mul ((Nat.mul_le_mul_left _ (by omega)).trans hX)
      _ = _ := by ring
  have h₃ : (((2 ^ h₁ + 2 ^ h₂) * l + (2 ^ h₁ + 2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    rw [div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul]
    gcongr
    generalize 2 ^ h₁ + 2 ^ h₂ = nb at hnb ⊢
    calc nb * l + nb.choose 2 ≤ nb * X + nb * X :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hl)
            ((choose_two_le_sq nb).trans (Nat.mul_le_mul_left _ hnb))
      _ = 2 * nb * X := by ring
  calc _ ≤ 2 * ((X : ℝ≥0∞) * δ) + ((2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) +
        ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) :=
        add_le_add (add_le_add h₁' (blake2sSeedBound_le_mul ht hT)) h₃
    _ = _ := by push_cast; ring

/-- The term `junk` of `blake2sOpenWorkBound` at any heights, for caches with at most `X`
entries of each oracle: at most `(4 + 2 * (2 ^ h₁ + 2 ^ h₂) + 2 * T) * X / 2 ^ 256`.
Conditions: the two trees have at most `X` columns, and `2 ^ h * (2 * X) ≤ 2 ^ 256` for both
heights. -/
theorem workBound_junk_le_of {h₁ h₂ T X kt kn kl bn : ℕ} (hkt : kt ≤ X) (hkn : kn ≤ X)
    (hkl : kl ≤ X) (hbn : bn ≤ X) (hT : T ≤ X) (hnb : 2 ^ h₁ + 2 ^ h₂ ≤ X)
    (hX₁ : 2 ^ h₁ * (2 * X) ≤ 2 ^ 256) (hX₂ : 2 ^ h₂ * (2 * X) ≤ 2 ^ 256) :
    (kn : ℝ≥0∞) * nodeGuess h₁ bn + (kt : ℝ≥0∞) * rootGuess h₁ bn +
        ((kn : ℝ≥0∞) * nodeGuess h₂ (bn + (2 ^ h₁ - 1)) +
          (((2 ^ h₁ + 2 ^ h₂) * kl + (2 ^ h₁ + 2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        blake2sSeedBound T kt ≤
      ((4 + 2 * (2 ^ h₁ + 2 ^ h₂) + 2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  have hp₁ : 0 < 2 ^ h₁ := Nat.two_pow_pos _
  have hp₂ : 0 < 2 ^ h₂ := Nat.two_pow_pos _
  have h₁' : (kn : ℝ≥0∞) * nodeGuess h₁ bn ≤ (X : ℝ≥0∞) * δ := by
    gcongr
    exact nodeGuess_le_inv ((Nat.mul_le_mul_left _ (by omega)).trans hX₁)
  have h₂' : (kt : ℝ≥0∞) * rootGuess h₁ bn ≤ 2 * ((X : ℝ≥0∞) * δ) := by
    calc (kt : ℝ≥0∞) * rootGuess h₁ bn ≤ (X : ℝ≥0∞) * (2 * δ) := by
          gcongr
          exact rootGuess_le_two_mul ((Nat.mul_le_mul_left _ (by omega)).trans hX₁)
      _ = _ := by ring
  have h₃ : (kn : ℝ≥0∞) * nodeGuess h₂ (bn + (2 ^ h₁ - 1)) ≤ (X : ℝ≥0∞) * δ := by
    gcongr
    exact nodeGuess_le_inv ((Nat.mul_le_mul_left _ (by omega)).trans hX₂)
  have h₄ : (((2 ^ h₁ + 2 ^ h₂) * kl + (2 ^ h₁ + 2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    rw [div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul]
    gcongr
    generalize 2 ^ h₁ + 2 ^ h₂ = nb at hnb ⊢
    calc nb * kl + nb.choose 2 ≤ nb * X + nb * X :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hkl)
            ((choose_two_le_sq nb).trans (Nat.mul_le_mul_left _ hnb))
      _ = 2 * nb * X := by ring
  calc _ ≤ (X : ℝ≥0∞) * δ + 2 * ((X : ℝ≥0∞) * δ) + ((X : ℝ≥0∞) * δ +
          ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ)) +
        ((2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) :=
        add_le_add (add_le_add (add_le_add h₁' h₂') (add_le_add h₃ h₄))
          (blake2sSeedBound_le_mul hkt hT)
    _ = _ := by push_cast; ring

/-- **The distance of the endpoint with proofs of work in closed form, for any heights of the
two trees.** For trees of `2 ^ h₁` and `2 ^ h₂` columns, an observer that asks each oracle at
most `Q₁` times before the proof and `Q₃` times after it, `c` attempts and stages of `N₁`,
`N₂`, `N₃` blocks, with `T = N₁ + N₂ + N₃` and `X = Q₁ + Q₃ + c * (T + M)`:
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ + blake2sOpenWorkBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0 ≤
  c * X * (A + 8 * T) / 2 ^ 256`.
`M` and `A` are any numbers with `2 * (2 ^ h₁ + 2 ^ h₂) ≤ M` and
`9 * (2 ^ h₁ + 2 ^ h₂) + 18 ≤ A`: an attempt makes at most `T` transcript queries and at most
`M` queries of each other oracle. Conditional on `hX`: `2 ^ H * (2 * X) ≤ 2 ^ 256` for a
bound `H` on both heights. The bound is not tight: its constants are rounded up.
`recovery_work_error_bound_le` is this at the heights `17`, `16`, with `M = 2 ^ 19` and
`A = 2 ^ 21`. The bound is that of the game in which both trees have salts; the statement at
`2 ^ 15` words (`RecoveryFinal.lean`) uses it. The game whose first tree has no salts has
`plain_error_bound_le` (`PlainWorkBound.lean`). -/
theorem work_error_bound_le (h₁ h₂ H M A : ℕ) (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 18 ≤ A)
    (N₁ N₂ N₃ c Q₁ Q₃ : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hq₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M))) ≤ 2 ^ 256) :
    blake2sSaltSeedBound h₁ h₂ c q₁ q₃ + blake2sOpenWorkBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0 ≤
      ((c * (Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M)) * (A + 8 * (N₁ + N₂ + N₃)) : ℕ) :
        ℝ≥0∞) / 2 ^ 256 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · unfold blake2sSaltSeedBound blake2sOpenWorkBound
    simp only [Nat.cast_zero, zero_mul, (by decide : Nat.choose 0 2 = 0), add_zero,
      ENNReal.zero_div, le_refl]
  generalize hTd : N₁ + N₂ + N₃ = T at hX ⊢
  generalize hXd : Q₁ + Q₃ + c * (T + M) = X at hX ⊢
  have hX₁ : 2 ^ h₁ * (2 * X) ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hh₁)).trans hX
  have hX₂ : 2 ^ h₂ * (2 * X) ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hh₂)).trans hX
  have hp₁ : 0 < 2 ^ h₁ := Nat.two_pow_pos _
  have hp₂ : 0 < 2 ^ h₂ := Nat.two_pow_pos _
  have hcT : c * (T + M) = c * T + c * M := by ring
  have hT1 : T ≤ c * T := Nat.le_mul_of_pos_left _ hc
  have hM1 : M ≤ c * M := Nat.le_mul_of_pos_left _ hc
  have hTX : T ≤ X := by omega
  have hMX : M ≤ X := by omega
  have hnbX : 2 ^ h₁ + 2 ^ h₂ ≤ X := by omega
  have hc1 : (c - 1) * T ≤ c * T := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hcM : ∀ a, a ≤ M → (c - 1) * a ≤ c * M := fun a ha =>
    Nat.mul_le_mul (Nat.sub_le c 1) ha
  have a₁ := hq₁ .transcript
  have a₂ := hq₁ .merkleNode
  have a₃ := hq₁ .merkleLeaf
  have a₄ := hq₁ .rowSalts
  have b₁ := hq₃ .transcript
  have b₂ := hq₃ .merkleNode
  have b₃ := hq₃ .merkleLeaf
  have b₄ := hq₃ .rowSalts
  -- the salts
  have hsalt : blake2sSaltSeedBound h₁ h₂ c q₁ q₃ ≤
      ((c * 8 : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    have hnb : saltBlocks h₁ + saltBlocks h₂ = 2 ^ h₁ + 2 ^ h₂ := rfl
    have hhit : ((q₁ .rowSalts + (c - 1) * (saltBlocks h₁ + saltBlocks h₂) : ℕ) : ℝ≥0∞) *
        (2 * δ) + δ ≤ 3 * ((X : ℝ≥0∞) * δ) := by
      have h1 : ((q₁ .rowSalts + (c - 1) * (saltBlocks h₁ + saltBlocks h₂) : ℕ) : ℝ≥0∞) ≤
          X := by
        rw [hnb]
        have h := hcM (2 ^ h₁ + 2 ^ h₂) (by omega)
        exact_mod_cast (by omega : q₁ .rowSalts + (c - 1) * (2 ^ h₁ + 2 ^ h₂) ≤ X)
      have h2 : δ ≤ (X : ℝ≥0∞) * δ := by
        have : (1 : ℝ≥0∞) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
        calc δ = 1 * δ := (one_mul _).symm
          _ ≤ _ := by gcongr
      calc _ ≤ (X : ℝ≥0∞) * (2 * δ) + (X : ℝ≥0∞) * δ := by gcongr
        _ = _ := by ring
    have hobs : ((q₁ .rowSalts + q₃ .rowSalts : ℕ) : ℝ≥0∞) * (2 * δ) ≤
        2 * ((X : ℝ≥0∞) * δ) := by
      have h1 : ((q₁ .rowSalts + q₃ .rowSalts : ℕ) : ℝ≥0∞) ≤ X := by
        exact_mod_cast (by omega : q₁ .rowSalts + q₃ .rowSalts ≤ X)
      calc _ ≤ (X : ℝ≥0∞) * (2 * δ) := by gcongr
        _ = _ := by ring
    calc blake2sSaltSeedBound h₁ h₂ c q₁ q₃ ≤ c * (3 * ((X : ℝ≥0∞) * δ)) +
          (c * (3 * ((X : ℝ≥0∞) * δ)) + 0 + c * (2 * ((X : ℝ≥0∞) * δ))) := by
          unfold blake2sSaltSeedBound
          dsimp only
          gcongr
      _ = _ := by push_cast; ring
  have hbt : q₁ .transcript + (c - 1) * T ≤ X := by omega
  have hbn : q₁ .merkleNode + (c - 1) * (2 ^ h₁ - 1 + (2 ^ h₂ - 1)) ≤ X := by
    have h := hcM (2 ^ h₁ - 1 + (2 ^ h₂ - 1)) (by omega)
    omega
  have hbl : q₁ .merkleLeaf + (c - 1) * (2 * (2 ^ h₁ + 2 ^ h₂)) ≤ X := by
    have h := hcM (2 * (2 ^ h₁ + 2 ^ h₂)) hM
    omega
  have hkt : q₁ .transcript + T + q₃ .transcript ≤ X := by omega
  have hkn : q₁ .merkleNode + (2 ^ h₁ - 1 + (2 ^ h₂ - 1)) + q₃ .merkleNode ≤ X := by omega
  have hkl : q₁ .merkleLeaf + 2 * (2 ^ h₁ + 2 ^ h₂) + q₃ .merkleLeaf ≤ X := by
    omega
  have hF : ((c * (2 ^ h₁ + 2 ^ h₂) * (q₁ .merkleLeaf + q₃ .merkleLeaf) +
      (c * (2 ^ h₁ + 2 ^ h₂)).choose 2 +
      c.choose 2 * ((2 ^ h₁ + 2 ^ h₂) * (2 ^ h₁ + 2 ^ h₂)) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((c * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    have hnat : c * (2 ^ h₁ + 2 ^ h₂) * (q₁ .merkleLeaf + q₃ .merkleLeaf) +
        (c * (2 ^ h₁ + 2 ^ h₂)).choose 2 +
        c.choose 2 * ((2 ^ h₁ + 2 ^ h₂) * (2 ^ h₁ + 2 ^ h₂)) ≤ c * (2 ^ h₁ + 2 ^ h₂) * X := by
      have hcM2 : c * (2 * (2 ^ h₁ + 2 ^ h₂)) ≤ c * M := Nat.mul_le_mul_left _ hM
      generalize 2 ^ h₁ + 2 ^ h₂ = nb at hcM2 ⊢
      have e₁ := choose_two_le_sq (c * nb)
      have e₂ : c.choose 2 * (nb * nb) ≤ c * c * (nb * nb) :=
        Nat.mul_le_mul_right _ (choose_two_le_sq c)
      have e₃ : c * (2 * nb) = 2 * c * nb := by ring
      calc c * nb * (q₁ .merkleLeaf + q₃ .merkleLeaf) +
            (c * nb).choose 2 + c.choose 2 * (nb * nb) ≤
            c * nb * (q₁ .merkleLeaf + q₃ .merkleLeaf) +
              c * nb * (c * nb) + c * c * (nb * nb) := by omega
        _ = c * nb * (q₁ .merkleLeaf + q₃ .merkleLeaf + 2 * c * nb) := by
          ring
        _ ≤ c * nb * X := Nat.mul_le_mul_left _ (by omega)
    rw [div_eq_mul_inv]
    calc _ ≤ ((c * (2 ^ h₁ + 2 ^ h₂) * X : ℕ) : ℝ≥0∞) * δ := by gcongr
      _ = _ := by push_cast; ring
  have hwork : blake2sOpenWorkBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0 ≤
      ((c * (9 * (2 ^ h₁ + 2 ^ h₂) + 10 + 8 * T) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    unfold blake2sOpenWorkBound
    dsimp only
    simp only [blake2sOpenFoot_node, blake2sOpenFoot_transcript, blake2sOpenFoot_leaf, hTd]
    refine le_trans (add_le_add (mul_zero _).le (add_le_add
      (add_le_add hF (mul_le_mul' le_rfl (workBound_prog_le_of hbt hbn hbl hTX hnbX hX₁)))
      (add_le_add
        (add_le_add (mul_le_mul' le_rfl (workBound_prog_le_of hbt hbn hbl hTX hnbX hX₁))
          (mul_le_mul' le_rfl (workBound_prog_le_of (a₁.trans (by omega))
            (a₂.trans (by omega)) (a₃.trans (by omega)) hTX hnbX hX₁)))
        (mul_le_mul' le_rfl (workBound_junk_le_of hkt hkn hkl hbn hTX hnbX hX₁ hX₂)))))
      (le_of_eq ?_)
    push_cast
    ring
  calc _ ≤ ((c * 8 : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) +
        ((c * (9 * (2 ^ h₁ + 2 ^ h₂) + 10 + 8 * T) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) :=
        add_le_add hsalt hwork
    _ = ((c * X * (9 * (2 ^ h₁ + 2 ^ h₂) + 18 + 8 * T) : ℕ) : ℝ≥0∞) * δ := by
      push_cast; ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      gcongr

/-! ## The heights of Recovery -/

/-- **The distance of the endpoint with proofs of work, at the heights of Recovery, in closed
form.** For an observer that asks each oracle at most `Q₁` times before the proof and `Q₃`
times after it, `c` attempts and stages of `N₁`, `N₂`, `N₃` blocks, with `T = N₁ + N₂ + N₃`
and `X = Q₁ + Q₃ + c * (T + 2 ^ 19)`:
`blake2sSaltSeedBound 17 16 c q₁ q₃ + blake2sOpenWorkBound 17 16 N₁ N₂ N₃ c q₁ q₃ 0 ≤
  c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`.
`X` bounds the entries of an oracle that the observer and `c` attempts make: an attempt makes
at most `T` transcript queries and fewer than `2 ^ 19` queries of each other oracle.
Conditional on `hX : X ≤ 2 ^ 238`. The bound is not tight: its constants are rounded up. -/
theorem recovery_work_error_bound_le (N₁ N₂ N₃ c Q₁ Q₃ : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hq₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + 2 ^ 19) ≤ 2 ^ 238) :
    blake2sSaltSeedBound 17 16 c q₁ q₃ + blake2sOpenWorkBound 17 16 N₁ N₂ N₃ c q₁ q₃ 0 ≤
      ((c * (Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + 2 ^ 19)) * (2 ^ 21 + 8 * (N₁ + N₂ + N₃)) : ℕ) :
        ℝ≥0∞) / 2 ^ 256 :=
  work_error_bound_le 17 16 17 (2 ^ 19) (2 ^ 21) le_rfl (by norm_num) (by norm_num)
    (by norm_num) N₁ N₂ N₃ c Q₁ Q₃ q₁ q₃ hq₁ hq₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

section Sites

variable (cap : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔏" => recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame

/-- The three stages of `recoveryWorkChains` have `n₀ + 978 + recoverySearchBlocks cap bb n₀`
blocks: `n₀ + 978` blocks of streams, the digests and the roots of the streams, and the blocks
of the searches. -/
theorem recoveryWorkChains_blocks :
    n₀ + 772 + searchBlocks (𝔏).st₁.steps + (66 + searchBlocks (𝔏).st₂.steps) +
        (140 + searchBlocks (𝔏).st₃.steps) = n₀ + 978 + recoverySearchBlocks cap bb n₀ := by
  have h := recoveryWorkChains_searchBlocks_eq cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame
  omega

/-- **The distance of the endpoint at the schedule of the searches of a Recovery proof, in
closed form.** With `T = n₀ + 978 + recoverySearchBlocks cap bb n₀`, the number of blocks of the
three stages, and `X = Q₁ + Q₃ + c * (T + 2 ^ 19)`, the distance of
`recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security` is at most
`c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`, for an observer that asks each oracle at most `Q₁` times
before the proof and `Q₃` times after it. Conditional on `hX : X ≤ 2 ^ 238`. -/
theorem recovery_sites_error_bound_le (c Q₁ Q₃ : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hq₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (n₀ + 978 + recoverySearchBlocks cap bb n₀ + 2 ^ 19) ≤ 2 ^ 238) :
    blake2sSaltSeedBound 17 16 c q₁ q₃ +
        blake2sOpenWorkBound 17 16 (n₀ + 772 + searchBlocks (𝔏).st₁.steps)
          (66 + searchBlocks (𝔏).st₂.steps) (140 + searchBlocks (𝔏).st₃.steps) c q₁ q₃ 0 ≤
      ((c * (Q₁ + Q₃ + c * (n₀ + 978 + recoverySearchBlocks cap bb n₀ + 2 ^ 19)) *
        (2 ^ 21 + 8 * (n₀ + 978 + recoverySearchBlocks cap bb n₀)) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have e := recoveryWorkChains_blocks cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame
  have h := recovery_work_error_bound_le (n₀ + 772 + searchBlocks (𝔏).st₁.steps)
    (66 + searchBlocks (𝔏).st₂.steps) (140 + searchBlocks (𝔏).st₃.steps) c Q₁ Q₃ q₁ q₃ hq₁
    hq₃ (by rw [e]; exact hX)
  rwa [e] at h

end Sites

end Recovery

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.Blake2sPlainBound
public import PQZcash.Hinoki.ZK.RecoveryAtWorkBound

@[expose] public section

/-!
# The distance with the first tree without salts, as a number

`blake2s_plain_seeded_shape_close` (`Blake2sPlainBound.lean`) bounds the distance between the
game in which the first tree has no salts and its simulated game by
`blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ εint δv δp εg`, a
sum of about thirty terms. This file bounds it, at `εint = 0`, in closed form, pricing the
terms as `work_error_bound_le` (`RecoveryAtWorkBound.lean`) does.

## Results

* `plain_error_bound_le`: for trees of `2 ^ h₁` and `2 ^ h₂` columns, stages of `N₁`, `N₂`, `N₃`
  blocks with `T = N₁ + N₂ + N₃`, `c` attempts and an observer that asks each oracle at most
  `Q₁` times before the proof and `Q₃` times after it, the distance is at most
  `c * X * (A + 8 * T) / 2 ^ 256` with `X = Q₁ + Q₃ + c * (T + M)`, for
  `9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A`.

## How the terms are priced

* **The inputs of the first tree, each at most `X / 2 ^ 256` per attempt.** The law of a plain
  leaf input (`2 ^ h₁ * q * δv` and `(2 ^ h₁).choose 2 * δp`, three times, and once in the forget
  step) and the guess of a closed plain column (`εg`). The hypotheses `hv`, `hp`, `hg` ask that each
  is at most `X / 2 ^ 256`; at the keys `δv = δp = 2 ^ -2048` and `εg` is about `X * 2 ^ -998`
  (`PlainColumnKeys.lean`), so they are far below.
* **The salts of the second tree.** One seed per attempt (`blake2sPlainSeedBound`, at most
  `3 * c` units), and the salts of the second tree alone in the terms of a salt hit.
* **The forget step.** A plain column of an attempt can meet a salted column of a later one
  (`c * c * 2 ^ h₂ * 2 ^ h₁`); with the other collisions of columns it stays within
  `c * (2 ^ h₁ + 2 ^ h₂) * X`.

The bound is not tight: its constants are rounded up.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open scoped ENNReal

local notation "δ" => ((2 : ℝ≥0∞) ^ 256)⁻¹

/-- `δ ≤ X * δ` for `1 ≤ X`, so that a term of one `δ` is priced as one unit of `X * δ`. -/
theorem inv_le_mul_inv {X : ℕ} (hX : 1 ≤ X) : δ ≤ (X : ℝ≥0∞) * δ := by
  have : (1 : ℝ≥0∞) ≤ X := by exact_mod_cast hX
  calc δ = 1 * δ := (one_mul _).symm
    _ ≤ _ := by gcongr

/-- The terms of one salt hit of the second tree, as they appear in `blake2sPlainBound`: at most
`2 * (2 ^ h₁ + 2 ^ h₂) * X / 2 ^ 256` for `l ≤ X` leaf entries and `2 ^ h₁ + 2 ^ h₂ ≤ X`. -/
theorem plainBound_salt_le {h₁ h₂ X l : ℕ} (hl : l ≤ X) (hnb : 2 ^ h₁ + 2 ^ h₂ ≤ X) :
    ((2 ^ h₂ * (l + 2 ^ h₁) + (2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  rw [div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul]
  gcongr
  have hc := choose_two_le_sq (2 ^ h₂)
  have h1 : 2 ^ h₂ * l ≤ 2 ^ h₂ * X := Nat.mul_le_mul_left _ hl
  have h2 : 2 ^ h₂ * (2 ^ h₁ + 2 ^ h₂) ≤ 2 ^ h₂ * X := Nat.mul_le_mul_left _ hnb
  have h3 : 2 ^ h₂ * X ≤ (2 ^ h₁ + 2 ^ h₂) * X := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  calc 2 ^ h₂ * (l + 2 ^ h₁) + (2 ^ h₂).choose 2 ≤
        2 ^ h₂ * l + 2 ^ h₂ * (2 ^ h₁ + 2 ^ h₂) := by
        have : 2 ^ h₂ * (l + 2 ^ h₁) = 2 ^ h₂ * l + 2 ^ h₂ * 2 ^ h₁ := by ring
        have e : 2 ^ h₂ * (2 ^ h₁ + 2 ^ h₂) = 2 ^ h₂ * 2 ^ h₁ + 2 ^ h₂ * 2 ^ h₂ := by ring
        omega
    _ ≤ 2 * (2 ^ h₁ + 2 ^ h₂) * X := by
        have : 2 * (2 ^ h₁ + 2 ^ h₂) * X = (2 ^ h₁ + 2 ^ h₂) * X + (2 ^ h₁ + 2 ^ h₂) * X := by
          ring
        omega

/-- The law of the plain leaf inputs, as it appears in `blake2sPlainBound`: at most
`2 * X / 2 ^ 256` for `l ≤ X` leaf entries, `1 ≤ X`, `2 ^ h₁ * δv ≤ 2 ^ -256` and
`2 ^ h₁ * 2 ^ h₁ * δp ≤ 2 ^ -256`. -/
theorem plainBound_leafLaw_le {h₁ X l : ℕ} {δv δp : ℝ≥0∞} (hl : l ≤ X) (hX : 1 ≤ X)
    (hv : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * δv ≤ δ) (hp : ((2 ^ h₁ * 2 ^ h₁ : ℕ) : ℝ≥0∞) * δp ≤ δ) :
    ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (l : ℝ≥0∞) * δv + (((2 ^ h₁).choose 2 : ℕ) : ℝ≥0∞) * δp ≤
      2 * ((X : ℝ≥0∞) * δ) := by
  have h₁' : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (l : ℝ≥0∞) * δv ≤ (X : ℝ≥0∞) * δ := by
    calc ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (l : ℝ≥0∞) * δv = (l : ℝ≥0∞) * (((2 ^ h₁ : ℕ) : ℝ≥0∞) * δv) :=
          by ring
      _ ≤ (X : ℝ≥0∞) * δ := by gcongr
  have h₂' : (((2 ^ h₁).choose 2 : ℕ) : ℝ≥0∞) * δp ≤ (X : ℝ≥0∞) * δ :=
    calc (((2 ^ h₁).choose 2 : ℕ) : ℝ≥0∞) * δp ≤ ((2 ^ h₁ * 2 ^ h₁ : ℕ) : ℝ≥0∞) * δp := by
          gcongr
          exact choose_two_le_sq _
      _ ≤ δ := hp
      _ ≤ _ := inv_le_mul_inv hX
  calc _ ≤ (X : ℝ≥0∞) * δ + (X : ℝ≥0∞) * δ := add_le_add h₁' h₂'
    _ = _ := by ring

/-- The term of one programmed attempt in `blake2sPlainBound`, for a cache with at most `X`
entries of each oracle: at most `(4 + 2 * T + 2 * (2 ^ h₁ + 2 ^ h₂)) * X / 2 ^ 256`. Its terms are
those of `workBound_prog_le_of`, with the law of the plain leaf inputs added and the salt hits of
the second tree alone. -/
theorem plainBound_prog_le {h₁ h₂ T X t n l : ℕ} {δv δp : ℝ≥0∞} (ht : t ≤ X) (hn : n ≤ X)
    (hl : l ≤ X) (hT : T ≤ X) (hnb : 2 ^ h₁ + 2 ^ h₂ ≤ X) (hX : 2 ^ h₁ * (2 * X) ≤ 2 ^ 256)
    (hv : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * δv ≤ δ) (hp : ((2 ^ h₁ * 2 ^ h₁ : ℕ) : ℝ≥0∞) * δp ≤ δ) :
    ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (l : ℝ≥0∞) * δv + (((2 ^ h₁).choose 2 : ℕ) : ℝ≥0∞) * δp +
        ((t : ℝ≥0∞) * rootGuess h₁ n +
          ((2 ^ h₂ * (l + 2 ^ h₁) + (2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
          (T : ℝ≥0∞) * ((t : ℝ≥0∞) * δ + (T : ℝ≥0∞) * δ)) ≤
      ((4 + 2 * T + 2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  have hp₁ : 0 < 2 ^ h₁ := Nat.two_pow_pos _
  have hp₂ : 0 < 2 ^ h₂ := Nat.two_pow_pos _
  have hL := plainBound_leafLaw_le hl (by omega) hv hp
  have hR : (t : ℝ≥0∞) * rootGuess h₁ n ≤ 2 * ((X : ℝ≥0∞) * δ) := by
    calc (t : ℝ≥0∞) * rootGuess h₁ n ≤ (X : ℝ≥0∞) * (2 * δ) := by
          gcongr
          exact rootGuess_le_two_mul ((Nat.mul_le_mul_left _ (by omega)).trans hX)
      _ = _ := by ring
  have hS := blake2sSeedBound_le_mul ht hT
  rw [blake2sSeedBound] at hS
  calc _ ≤ 2 * ((X : ℝ≥0∞) * δ) + (2 * ((X : ℝ≥0∞) * δ) +
        ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) +
        ((2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ)) :=
        add_le_add hL (add_le_add (add_le_add hR (plainBound_salt_le hl hnb)) hS)
    _ = _ := by push_cast; ring

/-- The term of the forget step in `blake2sPlainBound`, for caches with at most `X` entries of
each oracle: at most `(6 + 2 * (2 ^ h₁ + 2 ^ h₂) + 2 * T) * X / 2 ^ 256`. Its terms are those of
`workBound_junk_le_of`, with the guess `εg ≤ X / 2 ^ 256` of a closed plain column and the law of a
plain leaf input added and the salt hits of the second tree alone. -/
theorem plainBound_junk_le {h₁ h₂ T X kt kn kl bn : ℕ} {δv εg : ℝ≥0∞} (hkt : kt ≤ X)
    (hkn : kn ≤ X) (hkl : kl ≤ X) (hbn : bn ≤ X) (hT : T ≤ X) (hnb : 2 ^ h₁ + 2 ^ h₂ ≤ X)
    (hX₁ : 2 ^ h₁ * (2 * X) ≤ 2 ^ 256) (hX₂ : 2 ^ h₂ * (2 * X) ≤ 2 ^ 256)
    (hv : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * δv ≤ δ) (hg : εg ≤ (X : ℝ≥0∞) * δ) :
    εg + (((2 ^ h₁ : ℕ) : ℝ≥0∞) * (kl : ℝ≥0∞) * δv +
        ((kn : ℝ≥0∞) * nodeGuess h₁ bn + (kt : ℝ≥0∞) * rootGuess h₁ bn +
          ((kn : ℝ≥0∞) * nodeGuess h₂ (bn + (2 ^ h₁ - 1)) +
            ((2 ^ h₂ * kl + (2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
          (T : ℝ≥0∞) * ((kt : ℝ≥0∞) * δ + (T : ℝ≥0∞) * δ))) ≤
      ((6 + 2 * (2 ^ h₁ + 2 ^ h₂) + 2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  have hp₁ : 0 < 2 ^ h₁ := Nat.two_pow_pos _
  have hp₂ : 0 < 2 ^ h₂ := Nat.two_pow_pos _
  have hL : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (kl : ℝ≥0∞) * δv ≤ (X : ℝ≥0∞) * δ := by
    calc ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (kl : ℝ≥0∞) * δv =
          (kl : ℝ≥0∞) * (((2 ^ h₁ : ℕ) : ℝ≥0∞) * δv) := by ring
      _ ≤ (X : ℝ≥0∞) * δ := by gcongr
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
  have h₄ : ((2 ^ h₂ * kl + (2 ^ h₂).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    refine le_trans ?_ (plainBound_salt_le (h₁ := h₁) (h₂ := h₂) hkl hnb)
    gcongr
    exact Nat.le_add_right _ _
  have hS := blake2sSeedBound_le_mul hkt hT
  rw [blake2sSeedBound] at hS
  calc _ ≤ (X : ℝ≥0∞) * δ + ((X : ℝ≥0∞) * δ + ((X : ℝ≥0∞) * δ + 2 * ((X : ℝ≥0∞) * δ) +
        ((X : ℝ≥0∞) * δ + ((2 * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ)) +
        ((2 * T : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ))) :=
        add_le_add hg (add_le_add hL
          (add_le_add (add_le_add (add_le_add h₁' h₂') (add_le_add h₃ h₄)) hS))
    _ = _ := by push_cast; ring

/-- The salts of the second tree from one seed per attempt: `blake2sPlainSeedBound h₂ c q₁ q₃` is
at most `3 * c * X / 2 ^ 256` when the stream entries before an attempt and those of the observer
are at most `X`. -/
theorem plainSeedBound_le {h₂ c X : ℕ} {q₁ q₃ : Blake2sOracle → ℕ}
    (h₁ : q₁ .rowSalts + (c - 1) * 2 ^ h₂ ≤ X) (h₂' : q₁ .rowSalts + q₃ .rowSalts ≤ X) :
    blake2sPlainSeedBound h₂ c q₁ q₃ ≤ ((3 * c : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
  have hhit : ((q₁ .rowSalts + (c - 1) * saltBlocks h₂ : ℕ) : ℝ≥0∞) * δ + 0 ≤
      (X : ℝ≥0∞) * δ := by
    rw [add_zero]
    gcongr
    exact_mod_cast h₁
  have hobs : ((q₁ .rowSalts + q₃ .rowSalts : ℕ) : ℝ≥0∞) * δ ≤ (X : ℝ≥0∞) * δ := by
    gcongr
  calc blake2sPlainSeedBound h₂ c q₁ q₃ ≤ c * ((X : ℝ≥0∞) * δ) +
        (c * ((X : ℝ≥0∞) * δ) + 0 + c * ((X : ℝ≥0∞) * δ)) := by
        unfold blake2sPlainSeedBound
        dsimp only
        gcongr
    _ = _ := by push_cast; ring

/-- **The distance with the first tree without salts in closed form, for any heights of the two
trees.** For trees of `2 ^ h₁` and `2 ^ h₂` columns, an observer that asks each oracle at most `Q₁`
times before the proof and `Q₃` times after it, `c` attempts and stages of `N₁`, `N₂`, `N₃` blocks,
with `T = N₁ + N₂ + N₃` and `X = Q₁ + Q₃ + c * (T + M)`: `blake2sPlainSeedBound h₂ c q₁ q₃ +
blake2sPlainBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0 δv δp εg ≤ c * X * (A + 8 * T) / 2 ^ 256`. `M` and `A`
are any numbers with `2 * (2 ^ h₁ + 2 ^ h₂) ≤ M` and `9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A`. Conditional
on `hX` (`2 ^ H * (2 * X) ≤ 2 ^ 256` for a bound `H` on both heights), and on the inputs of the
first tree being small: `hv` and `hp`, the laws `δv`, `δp` of the plain leaf inputs times the
columns, and `hg`, the guess `εg` of a closed plain column when there is an attempt, are at most
`X / 2 ^ 256`. The bound is not tight: its constants are rounded up. -/
theorem plain_error_bound_le (h₁ h₂ H M A : ℕ) (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    (N₁ N₂ N₃ c Q₁ Q₃ : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hq₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M))) ≤ 2 ^ 256) {δv δp εg : ℝ≥0∞}
    (hv : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * δv ≤ δ) (hp : ((2 ^ h₁ * 2 ^ h₁ : ℕ) : ℝ≥0∞) * δp ≤ δ)
    (hg : 0 < c → εg ≤ ((Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M) : ℕ) : ℝ≥0∞) * δ) :
    blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0 δv δp εg ≤
      ((c * (Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M)) * (A + 8 * (N₁ + N₂ + N₃)) : ℕ) :
        ℝ≥0∞) / 2 ^ 256 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · unfold blake2sPlainSeedBound blake2sPlainBound
    simp only [Nat.cast_zero, zero_mul, (by decide : Nat.choose 0 2 = 0), add_zero,
      ENNReal.zero_div, le_refl, mul_zero, zero_add]
  unfold blake2sPlainBound
  dsimp only
  simp only [blake2sPlainFoot, plainFootprint, fsFootprint₃, Function.update_self,
    Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, add_zero,
    zero_add, card_digest]
  generalize hTd : N₁ + N₂ + N₃ = T at hX hg ⊢
  generalize hXd : Q₁ + Q₃ + c * (T + M) = X at hX hg ⊢
  have hX₁ : 2 ^ h₁ * (2 * X) ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hh₁)).trans hX
  have hX₂ : 2 ^ h₂ * (2 * X) ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hh₂)).trans hX
  have hp₁ : 0 < 2 ^ h₁ := Nat.two_pow_pos _
  have hp₂ : 0 < 2 ^ h₂ := Nat.two_pow_pos _
  have hT1 : T ≤ c * T := Nat.le_mul_of_pos_left _ hc
  have hM1 : M ≤ c * M := Nat.le_mul_of_pos_left _ hc
  have hcT : c * (T + M) = c * T + c * M := by ring
  have hTX : T ≤ X := by omega
  have hnbX : 2 ^ h₁ + 2 ^ h₂ ≤ X := by omega
  have hcM : ∀ a, a ≤ M → (c - 1) * a ≤ c * M := fun a ha =>
    Nat.mul_le_mul (Nat.sub_le c 1) ha
  have hc1 : (c - 1) * T ≤ c * T := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have a₁ := hq₁ .transcript
  have a₂ := hq₁ .merkleNode
  have a₃ := hq₁ .merkleLeaf
  have a₄ := hq₁ .rowSalts
  have b₁ := hq₃ .transcript
  have b₂ := hq₃ .merkleNode
  have b₃ := hq₃ .merkleLeaf
  have b₄ := hq₃ .rowSalts
  have hbt : q₁ .transcript + (c - 1) * T ≤ X := by omega
  have hbn : q₁ .merkleNode + (c - 1) * (2 ^ h₁ - 1 + (2 ^ h₂ - 1)) ≤ X := by
    have h := hcM (2 ^ h₁ - 1 + (2 ^ h₂ - 1)) (by omega)
    omega
  have hbl : q₁ .merkleLeaf + (c - 1) * (2 * 2 ^ h₂ + 2 ^ h₁) ≤ X := by
    have h := hcM (2 * 2 ^ h₂ + 2 ^ h₁) (by omega)
    omega
  have hkt : q₁ .transcript + T + q₃ .transcript ≤ X := by omega
  have hkn : q₁ .merkleNode + (2 ^ h₁ - 1 + (2 ^ h₂ - 1)) + q₃ .merkleNode ≤ X := by omega
  have hkl : q₁ .merkleLeaf + (2 * 2 ^ h₂ + 2 ^ h₁) + q₃ .merkleLeaf ≤ X := by omega
  have hseed : blake2sPlainSeedBound h₂ c q₁ q₃ ≤ ((3 * c : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) :=
    plainSeedBound_le (by have h := hcM (2 ^ h₂) (by omega); omega) (by omega)
  have hF : ((c * 2 ^ h₂ * (q₁ .merkleLeaf + q₃ .merkleLeaf) + (c * 2 ^ h₂).choose 2 +
      c.choose 2 * (2 ^ h₂ * 2 ^ h₂) + c * c * 2 ^ h₂ * 2 ^ h₁ : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((c * (2 ^ h₁ + 2 ^ h₂) : ℕ) : ℝ≥0∞) * ((X : ℝ≥0∞) * δ) := by
    have hnat : c * 2 ^ h₂ * (q₁ .merkleLeaf + q₃ .merkleLeaf) + (c * 2 ^ h₂).choose 2 +
        c.choose 2 * (2 ^ h₂ * 2 ^ h₂) + c * c * 2 ^ h₂ * 2 ^ h₁ ≤
          c * (2 ^ h₁ + 2 ^ h₂) * X := by
      have hcM2 : c * (2 * (2 ^ h₁ + 2 ^ h₂)) ≤ c * M := Nat.mul_le_mul_left _ hM
      generalize 2 ^ h₁ = m₁ at hcM2 ⊢
      generalize 2 ^ h₂ = m₂ at hcM2 ⊢
      have e₁ := choose_two_le_sq (c * m₂)
      have e₂ : c.choose 2 * (m₂ * m₂) ≤ c * c * (m₂ * m₂) :=
        Nat.mul_le_mul_right _ (choose_two_le_sq c)
      have e₃ : c * (2 * (m₁ + m₂)) = 2 * c * m₁ + 2 * c * m₂ := by ring
      calc c * m₂ * (q₁ .merkleLeaf + q₃ .merkleLeaf) + (c * m₂).choose 2 +
            c.choose 2 * (m₂ * m₂) + c * c * m₂ * m₁ ≤
            c * m₂ * (q₁ .merkleLeaf + q₃ .merkleLeaf) + c * m₂ * (c * m₂) +
              c * c * (m₂ * m₂) + c * c * m₂ * m₁ := by omega
        _ = c * m₂ * (q₁ .merkleLeaf + q₃ .merkleLeaf + 2 * c * m₂ + c * m₁) := by ring
        _ ≤ c * (m₁ + m₂) * X := by
          have h1 : q₁ .merkleLeaf + q₃ .merkleLeaf + 2 * c * m₂ + c * m₁ ≤ X := by
            have : c * m₁ ≤ 2 * c * m₁ := by
              have : 2 * c * m₁ = c * m₁ + c * m₁ := by ring
              omega
            omega
          calc c * m₂ * (q₁ .merkleLeaf + q₃ .merkleLeaf + 2 * c * m₂ + c * m₁) ≤ c * m₂ * X :=
                Nat.mul_le_mul_left _ h1
            _ ≤ c * (m₁ + m₂) * X :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    rw [div_eq_mul_inv]
    calc _ ≤ ((c * (2 ^ h₁ + 2 ^ h₂) * X : ℕ) : ℝ≥0∞) * δ := by gcongr
      _ = _ := by push_cast; ring
  have hgX : εg ≤ (X : ℝ≥0∞) * δ := hg hc
  have hB := plainBound_prog_le (δv := δv) (δp := δp) hbt hbn hbl hTX hnbX hX₁ hv hp
  have h₁B := plainBound_prog_le (δv := δv) (δp := δp) (h₂ := h₂) (T := T)
    (show q₁ .transcript ≤ X by omega) (show q₁ .merkleNode ≤ X by omega)
    (show q₁ .merkleLeaf ≤ X by omega) hTX hnbX hX₁ hv hp
  have hJ := plainBound_junk_le (δv := δv) hkt hkn hkl hbn hTX hnbX hX₁ hX₂ hv hgX
  refine le_trans (add_le_add hseed (add_le_add (mul_zero _).le
    (add_le_add (add_le_add hF (mul_le_mul' le_rfl hB))
      (add_le_add (add_le_add (mul_le_mul' le_rfl hB) (mul_le_mul' le_rfl h₁B))
        (mul_le_mul' le_rfl hJ))))) ?_
  calc _ = ((c * X * (9 * (2 ^ h₁ + 2 ^ h₂) + 21 + 8 * T) : ℕ) : ℝ≥0∞) * δ := by
        push_cast; ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      gcongr

end Recovery

end PQZcash.Hinoki.ZK

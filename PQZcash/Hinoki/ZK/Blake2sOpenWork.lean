module

public import PQZcash.Hinoki.ZK.OpenWork
public import PQZcash.Hinoki.ZK.Blake2sWorkRetry
public import PQZcash.Hinoki.ZK.Blake2sOpenLayout

@[expose] public section

/-!
# The bound with an early opening and proofs of work, over BLAKE2s

This file has the closed bound of the retry theorem with an early opening for a prover whose
stages have searches as rounds (`OpenWorkChains.lean` has the theorem), and bounds the
probability that a search of Hinoki's schedule reaches its cap.

## The Rust

`grind` (`transcript/mod.rs:109-120`) finalizes the transcript to a digest, hashes the digest,
the bits and the nonce, for the nonces `0, 1, …`, under the label of the work (`:85-94`,
`:96-107`), until the first 8 bytes have `bits` leading zeros, and absorbs the nonce as 8
bytes. The search has no cap below the `2 ^ 64` nonces of a `u64`, where `grind` panics. The
compact proof
writes the nonce as a `u16` and fails if it does not fit (`pcs/mod.rs:550`), which is a cap of
`2 ^ 16` on the 356 searches of `challenge` (`pcs/mod.rs:536-569`). That holds only at a key
with compact opening work, a key with selections (`Relation::compact_opening_work`,
`circuit/relation/mod.rs:1566` at `2e9acf38a`), such as IronwoodJoinSplit with two inputs; the
key switch authorization has none, so its nonces are `u64` and at that key the cap `2 ^ 16` of
the model is the model's alone. The 18 searches of the
BEEP opening (`pcs/beep/mod.rs:663-681`, called at `:772, 832, 851, 908, 953`) and the 40 of
the circuit proof (`proof/prover.rs:66`) write a `u64` and have no cap.

## The model

A search is a run of rounds of a stage. The round before it asks for the digest, and its block is
the seed block. Each round of the search asks `blake2sWorkQuery` on the seed `blockSeed` of that
block, the bits and the nonce, which is the input of `Transcript.checkWork`. The stop rules end the
stage when a search reached its cap. The rejected answers are blocks of the view: the simulator
programs them in a published attempt, and they stay in the cache in a discarded one.

## Results

* `blake2sOpenWorkBound` is `blake2sOpenBound` with `blake2sSeedBound N q` added to each of its
  four programming and junk terms, for `N = N₁ + N₂ + N₃` and `q` the transcript entries of
  the cache at that point: `N * (q + N) / 2 ^ 256`. It bounds the chance that the cache holds
  an input of a search of the attempt, or that two blocks of the attempt have the same seed.
* `blake2s_workReject_pow_le`: `cap` answers of a search with `bits` bits are all rejected with
  probability at most `2 ^ (-k)` if `(2 ^ bits - 1) ^ cap * 2 ^ k ≤ (2 ^ bits) ^ cap`.

## What is not covered

* This file proves the shape `OpenShape` for no layout. It is proved for a layout with several
  chains and both formats of the work hash in `WorkChainsShape.lean` (`WorkChainLayout.openShape`,
  `WorkChainLayout.openShape_weave`). The ROM endpoint of Recovery with the 414 searches of a proof
  is `Recovery.recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`
  (`RecoveryAtWorkComplete.lean`).
* The numbers of bits of the 356 compact searches (`hinokiCompactBits`) are read off the Rust
  by hand (`pcs/mod.rs:536-569`). They are not derived from the Rust in Lean.
* The 58 searches without a cap need a cap in the model, since a tape has a length. With a
  model cap `K` at a site of `bits` bits the model differs from the Rust on an event of
  probability `(1 - 2 ^ (-bits)) ^ K`, which `blake2s_workReject_pow_le` bounds. No cap is
  chosen here.
* The work hash of the circuit proof has another input and tests 4 bytes
  (`Transcript.circuitWorkQuery`). `OpenShape` is generic in the input of a search, and
  `OpenWorkChains.lean` has both inputs (`workQuery₂`).
* The seed term counts every block of the tapes as a possible seed, so it has `N` where the
  number of searches would do.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The bound -/

/-- The error of the retry theorem with an early opening and proofs of work over BLAKE2s, in
closed form. It is `blake2sOpenBound` with the term `blake2sSeedBound (N₁ + N₂ + N₃) q` in `prog`
and in `junk`, for the transcript entries `q` of the cache: the chance that the view of an
attempt is out of order for that cache. `N₁`, `N₂` and `N₃` are the transcript queries of a
stage at most: every round, and the cap of every search. -/
noncomputable def blake2sOpenWorkBound (h₁ h₂ N₁ N₂ N₃ c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (εint : ℝ≥0∞) : ℝ≥0∞ :=
  let m := 2 ^ h₁ + 2 ^ h₂
  let qB : Blake2sOracle → ℕ := fun j => q₁ j + (c - 1) * blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ j
  let qK : Blake2sOracle → ℕ := fun j => q₁ j + blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ j + q₃ j
  let prog : (Blake2sOracle → ℕ) → ℝ≥0∞ := fun q =>
    (q .transcript : ℝ≥0∞) * rootGuess h₁ (q .merkleNode) +
      blake2sSeedBound (N₁ + N₂ + N₃) (q .transcript) +
      ((m * q .merkleLeaf + m.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256
  let junk := (qK .merkleNode : ℝ≥0∞) * nodeGuess h₁ (qB .merkleNode) +
    (qK .transcript : ℝ≥0∞) * rootGuess h₁ (qB .merkleNode) +
    ((qK .merkleNode : ℝ≥0∞) * nodeGuess h₂ (qB .merkleNode + (2 ^ h₁ - 1)) +
      ((m * qK .merkleLeaf + m.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    blake2sSeedBound (N₁ + N₂ + N₃) (qK .transcript)
  c * εint +
    ((((c * m * (q₁ .merkleLeaf + q₃ .merkleLeaf) + (c * m).choose 2 +
        c.choose 2 * (m * m) : ℕ) : ℝ≥0∞) / 2 ^ 256 + c * prog qB) +
      (c * prog qB + c * prog q₁ + c * junk))

/-! ## The probability that a search reaches its cap -/

section Overflow

/-- The searches of a schedule: the test and the cap of each. -/
def workSteps {B : Type} : List (WStep B) → List ((B → Bool) × ℕ)
  | [] => []
  | .coin _ :: rest => workSteps rest
  | .work _ ok cap :: rest => (ok, cap) :: workSteps rest

/-- The overflow bound of a schedule is the sum over its searches of the probability that
`cap` uniform answers are all rejected. -/
theorem overflowBound_eq_sum {B : Type} [Fintype B] [Nonempty B] :
    ∀ steps : List (WStep B),
      overflowBound steps = ((workSteps steps).map fun s => workReject s.1 ^ s.2).sum
  | [] => rfl
  | .coin _ :: rest => by rw [overflowBound, workSteps, overflowBound_eq_sum rest]
  | .work _ ok cap :: rest => by
    rw [overflowBound, workSteps, List.map_cons, List.sum_cons, overflowBound_eq_sum rest]

/-- **A search over BLAKE2s reaches its cap with a probability that is public.** `cap` uniform
work hashes are all rejected by the test of `bits` leading zeros with probability at most
`2 ^ (-k)`, if `(2 ^ bits - 1) ^ cap * 2 ^ k ≤ (2 ^ bits) ^ cap`. The probability is
`(1 - 2 ^ (-bits)) ^ cap`. -/
theorem blake2s_workReject_pow_le {bits cap k : ℕ} (hb : bits ≤ 64)
    (h : (2 ^ bits - 1) ^ cap * 2 ^ k ≤ (2 ^ bits) ^ cap) :
    workReject (blake2sWorkOk bits) ^ cap ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have hD : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
  have hD0 : ((2 ^ bits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hDt : ((2 ^ bits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hacc : workAccept (blake2sWorkOk bits) = ((2 ^ bits : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [blake2s_workAccept hb]
    norm_num
  have hsum : ((2 ^ bits : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ bits - 1 : ℕ) : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) =
      1 := by
    have hnum : (1 : ℝ≥0∞) + ((2 ^ bits - 1 : ℕ) : ℝ≥0∞) = ((2 ^ bits : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (2 ^ bits - 1) = 2 ^ bits by omega]
    rw [← one_div, ← ENNReal.add_div, hnum]
    exact ENNReal.div_self hD0 hDt
  have hr : workReject (blake2sWorkOk bits) =
      ((2 ^ bits - 1 : ℕ) : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
    have h₁ := workAccept_add_workReject (blake2sWorkOk bits)
    rw [hacc] at h₁
    exact (ENNReal.add_right_inj (ENNReal.inv_ne_top.mpr hD0)).mp (h₁.trans hsum.symm)
  have hcast : ((2 ^ bits - 1 : ℕ) : ℝ≥0∞) ^ cap * 2 ^ k ≤ ((2 ^ bits : ℕ) : ℝ≥0∞) ^ cap := by
    exact_mod_cast h
  rw [hr, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le]
  calc ((2 ^ bits - 1 : ℕ) : ℝ≥0∞) ^ cap * (((2 ^ bits : ℕ) : ℝ≥0∞) ^ cap)⁻¹ * 2 ^ k
      = ((2 ^ bits - 1 : ℕ) : ℝ≥0∞) ^ cap * 2 ^ k * (((2 ^ bits : ℕ) : ℝ≥0∞) ^ cap)⁻¹ := by
        ring
    _ ≤ ((2 ^ bits : ℕ) : ℝ≥0∞) ^ cap * (((2 ^ bits : ℕ) : ℝ≥0∞) ^ cap)⁻¹ := by gcongr
    _ = 1 := ENNReal.mul_inv_cancel (pow_ne_zero _ hD0) (ENNReal.pow_ne_top hDt)

/-- The numbers of bits of the 356 searches of the compact proof, whose nonce is a `u16`
(`pcs/mod.rs:536-569`): 351 searches with 2 bits and one each with 4, 5, 6, 8 and 9 bits. The
numbers are read off the Rust by hand, not derived from it in Lean. -/
def hinokiCompactBits : List ℕ := List.replicate 351 2 ++ [4, 5, 6, 8, 9]

end Overflow

end PQZcash.Hinoki.ZK

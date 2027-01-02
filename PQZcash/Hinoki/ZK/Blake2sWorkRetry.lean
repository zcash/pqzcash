module

public import PQZcash.Hinoki.ZK.WorkSchedule
public import PQZcash.Hinoki.ZK.Blake2sTrees
public import PQZcash.Hinoki.ZK.Blake2sWork

@[expose] public section

/-!
# The input of the work hash over BLAKE2s

The searches of a transcript hash `Transcript.workQuery`. This file has their inputs, what an input
determines, and the probability that the seed of a uniform block is a fixed value.

## The input

* The input of a search is `Transcript.workQuery`: the 32 bytes of the digest block, the number
  of bits in 4 bytes, and the nonce in 8 bytes (`blake2sWorkQuery` on the seed of a block). It
  determines the seed, and for bits below `2 ^ 32` and nonces below `2 ^ 64` also the bits and the
  nonce. The seed of a uniform block equals a fixed value with probability `2 ^ (-256)`
  (`blockSeed_prob_le`).
* The search of the circuit proof (`Transcript.circuitWorkQuery`, a 32-byte sample as the seed) is
  not instantiated here.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

/-! ## The input of the work hash -/

/-- The seed of a search: the 32 bytes of the digest block. -/
def blockSeed (b : Block) : List UInt8 := b.toList

/-- The input of the work hash for a seed, the number of bits and the nonce `k.2`. -/
def blake2sWorkQuery (d : List UInt8) (k : ℕ × ℕ) : Context × List UInt8 :=
  (.openingWork, d ++ toListLE 4 k.1 ++ encodeU64 (UInt64.ofNat k.2).toNat)

/-- The bits and the nonce of a search fit their fields. -/
def Blake2sKVal (k : ℕ × ℕ) : Prop := k.1 < 2 ^ 32 ∧ k.2 < UInt64.size

/-- The input of the work hash determines the seed. -/
theorem blake2sWorkQuery_seed {d d' : List UInt8} {k k' : ℕ × ℕ}
    (h : blake2sWorkQuery d k = blake2sWorkQuery d' k') : d = d' := by
  obtain ⟨h, -⟩ := List.append_inj' (Prod.mk.inj h).2 (by simp)
  exact (List.append_inj' h (by simp)).1

/-- For a fixed seed it determines the bits and the nonce, if they fit their fields. -/
theorem blake2sWorkQuery_index {d : List UInt8} {k k' : ℕ × ℕ} (hk : Blake2sKVal k)
    (hk' : Blake2sKVal k') (h : blake2sWorkQuery d k = blake2sWorkQuery d k') : k = k' := by
  obtain ⟨h, hnonce⟩ := List.append_inj' (Prod.mk.inj h).2 (by simp)
  obtain ⟨-, hb⟩ := List.append_inj' h (by simp)
  have h₁ : k.1 = k'.1 := toListLE_inj_of_lt (by exact hk.1) (by exact hk'.1) hb
  have h₂ : (UInt64.ofNat k.2).toNat = (UInt64.ofNat k'.2).toNat :=
    toListLE_inj_of_lt (by exact (UInt64.ofNat k.2).toNat_lt)
      (by exact (UInt64.ofNat k'.2).toNat_lt) hnonce
  rw [UInt64.toNat_ofNat_of_lt' hk.2, UInt64.toNat_ofNat_of_lt' hk'.2] at h₂
  exact Prod.ext h₁ h₂

/-- The seed of a uniform block equals a fixed value with probability at most `2 ^ (-256)`. -/
theorem blockSeed_prob_le (d : List UInt8) :
    (uniform Block).toOuterMeasure {b | blockSeed b = d} ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  -- At most one block has the seed `d`, and there are `2 ^ 256` blocks.
  have hone : {b : Block | blockSeed b = d}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb =>
      Vector.toList_inj.mp (ha.trans hb.symm)
  rw [uniform_apply_set, card_block, div_eq_mul_inv]
  exact mul_le_of_le_one_left zero_le (by exact_mod_cast hone)

/-! ## The format and the bound -/

/-- The chance that the view of an attempt is out of order for a cache with `q` transcript
entries, over BLAKE2s: `N * (q * 2 ^ (-256) + N * 2 ^ (-256))`, with `N` the transcript queries of
one attempt at most. -/
noncomputable def blake2sSeedBound (N q : ℕ) : ℝ≥0∞ :=
  (N : ℝ≥0∞) * ((q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)

end PQZcash.Hinoki.ZK

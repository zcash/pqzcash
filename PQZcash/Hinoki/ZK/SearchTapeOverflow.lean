module

public import PQZcash.Hinoki.ZK.SearchTape

@[expose] public section

/-!
# Completeness with proofs of work: the probability that a search reaches its cap

An attempt of a prover with searches fails if a search reaches its cap. The retry theorems
say nothing about the probability of this: it is part of the probability that an attempt
fails, which is public. This file bounds it.

## Results

* `workReject_pow_mul_le`: a search whose test accepts a uniform answer with probability
  `1 / D` rejects `D * m` uniform answers with probability at most `2 ^ (-m)`. This is the
  cap of the model for a site where the Rust has none: with the cap `D * m` the model differs
  from the Rust on an event of probability at most `2 ^ (-m)` at that site.
  `blake2s_work_modelCap_prob_le` is the case of the work hash of `grind` with `bits` bits
  (`D = 2 ^ bits`), and `circuit_work_modelCap_prob_le` the case of the work hash of the
  circuit proof (`circuitWorkOk`, `D = 2 ^ 10`).
* `hinokiSites` and `hinoki_overflow_prob_le`: for schedules whose searches are, in any order, the
  414 searches of a Recovery proof (the 356 compact searches of `hinokiCompactBits` with the cap
  `2 ^ 16`, 18 searches of the opening with given bits and the model cap `2 ^ bits * m`, and 40
  searches of the circuit proof with the model cap `2 ^ 10 * m`), the sum of their `overflowBound`
  is at most `2 / 2 ^ 184 + 58 / 2 ^ m`.

## The Rust

The list of the searches is read off the Rust by hand: 356 compact searches whose nonce is a `u16`
(`pcs/mod.rs:536-569`; the prover fails on a nonce of `2 ^ 16` or more, `:550`), 18 searches
of the opening (`pcs/beep/mod.rs:663-681`) and 40 of the circuit proof
(`proof/reductions/sumcheck.rs:46-64`), both with a `u64` nonce and no cap below `2 ^ 64`
(`transcript/mod.rs:96-120`). That list is not derived from the Rust in Lean.

## What is elsewhere

`SearchTapeComplete.lean` proves that an attempt of `weaveProver₃` fails only if the attempt
without searches fails or a search reaches its cap, if every stage has a block for the digest
and every answer of each of its searches and its schedule has a `coin` round for each
squeeze, and bounds the probability that it fails.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## A cap of the model -/

section Cap

/-- `(D - 1) ^ D * 2 ≤ D ^ D` for `D ≥ 1`: `D` trials of probability `1 / D` all fail with
probability at most `1 / 2`. -/
theorem pred_pow_mul_two_le {D : ℕ} (hD : 1 ≤ D) : (D - 1) ^ D * 2 ≤ D ^ D := by
  obtain ⟨a, rfl⟩ : ∃ a, D = a + 1 := ⟨D - 1, by omega⟩
  -- Bernoulli: `a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1)`.
  have hB : ∀ n : ℕ, a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc a ^ (n + 2) + (n + 2) * a ^ (n + 1)
          ≤ (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) := by
            have : a ^ (n + 2) + (n + 2) * a ^ (n + 1) + (n + 1) * a ^ n =
                (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) := by ring
            omega
        _ ≤ (a + 1) ^ (n + 1) * (a + 1) := Nat.mul_le_mul_right _ ih
        _ = (a + 1) ^ (n + 2) := by ring
  have h := hB a
  have h' : a ^ (a + 1) ≤ (a + 1) * a ^ a := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ a)
  rw [Nat.add_sub_cancel]
  omega

variable {B : Type} [Fintype B] [Nonempty B]

/-- A search whose test accepts a uniform answer with probability `1 / D` rejects `cap`
uniform answers with probability at most `2 ^ (-k)`, if `(D - 1) ^ cap * 2 ^ k ≤ D ^ cap`.
This is `blake2s_workReject_pow_le` for any test. -/
theorem workReject_pow_le_of_accept (ok : B → Bool) {D cap k : ℕ} (hD : 1 ≤ D)
    (hacc : workAccept ok = ((D : ℕ) : ℝ≥0∞)⁻¹) (h : (D - 1) ^ cap * 2 ^ k ≤ D ^ cap) :
    workReject ok ^ cap ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have hD0 : ((D : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : D ≠ 0 := by omega
    exact_mod_cast this
  have hDt : ((D : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : ((D : ℕ) : ℝ≥0∞)⁻¹ + ((D - 1 : ℕ) : ℝ≥0∞) / ((D : ℕ) : ℝ≥0∞) = 1 := by
    have hnum : (1 : ℝ≥0∞) + ((D - 1 : ℕ) : ℝ≥0∞) = ((D : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (D - 1) = D by omega]
    rw [← one_div, ← ENNReal.add_div, hnum]
    exact ENNReal.div_self hD0 hDt
  have hr : workReject ok = ((D - 1 : ℕ) : ℝ≥0∞) / ((D : ℕ) : ℝ≥0∞) := by
    have h₁ := workAccept_add_workReject ok
    rw [hacc] at h₁
    exact (ENNReal.add_right_inj (ENNReal.inv_ne_top.mpr hD0)).mp (h₁.trans hsum.symm)
  have hcast : ((D - 1 : ℕ) : ℝ≥0∞) ^ cap * 2 ^ k ≤ ((D : ℕ) : ℝ≥0∞) ^ cap := by
    exact_mod_cast h
  rw [hr, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le]
  calc ((D - 1 : ℕ) : ℝ≥0∞) ^ cap * (((D : ℕ) : ℝ≥0∞) ^ cap)⁻¹ * 2 ^ k
      = ((D - 1 : ℕ) : ℝ≥0∞) ^ cap * 2 ^ k * (((D : ℕ) : ℝ≥0∞) ^ cap)⁻¹ := by ring
    _ ≤ ((D : ℕ) : ℝ≥0∞) ^ cap * (((D : ℕ) : ℝ≥0∞) ^ cap)⁻¹ := by gcongr
    _ = 1 := ENNReal.mul_inv_cancel (pow_ne_zero _ hD0) (ENNReal.pow_ne_top hDt)

/-- **A cap of the model for a search without a cap.** A search whose test accepts a uniform
answer with probability `1 / D` rejects `D * m` uniform answers with probability at most
`2 ^ (-m)`. A model with the cap `D * m` at a site where the Rust has no cap differs from the
Rust on an event of at most this probability at that site. -/
theorem workReject_pow_mul_le (ok : B → Bool) {D : ℕ} (hD : 1 ≤ D)
    (hacc : workAccept ok = ((D : ℕ) : ℝ≥0∞)⁻¹) (m : ℕ) :
    workReject ok ^ (D * m) ≤ ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  refine workReject_pow_le_of_accept ok hD hacc ?_
  rw [pow_mul, ← mul_pow, pow_mul]
  exact Nat.pow_le_pow_left (pred_pow_mul_two_le hD) m

/-- The work hash of `grind` with `bits` bits and the model cap `2 ^ bits * m`: all answers
are rejected with probability at most `2 ^ (-m)`. -/
theorem blake2s_work_modelCap_prob_le {bits : ℕ} (hb : bits ≤ 64) (m : ℕ) :
    workReject (blake2sWorkOk bits) ^ (2 ^ bits * m) ≤ ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  refine workReject_pow_mul_le _ Nat.one_le_two_pow ?_ m
  rw [blake2s_workAccept hb]
  norm_num

/-- The test of the work hash of the circuit proof: 10 leading zeros in its first 4 bytes
(`proof/reductions/sumcheck.rs:14`, `:54-57`, `Transcript.checkCircuitWork`). -/
def circuitWorkOk (answer : Block) : Bool :=
  decide (10 ≤ Transcript.leadingZeros 4 answer)

/-- A uniform work hash passes the test of the circuit proof with probability `2 ^ (-10)`. -/
theorem circuit_workAccept : workAccept circuitWorkOk = ((2 : ℝ≥0∞) ^ 10)⁻¹ := by
  rw [workAccept, ← Transcript.leadingZeros_prob (width := 4) (by norm_num) (by norm_num)]
  congr 1
  ext b
  simp [circuitWorkOk]

/-- The work hash of the circuit proof with the model cap `2 ^ 10 * m`: all answers are
rejected with probability at most `2 ^ (-m)`. -/
theorem circuit_work_modelCap_prob_le (m : ℕ) :
    workReject circuitWorkOk ^ (2 ^ 10 * m) ≤ ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  refine workReject_pow_mul_le _ Nat.one_le_two_pow ?_ m
  rw [circuit_workAccept]
  norm_num

end Cap

/-! ## The searches of a Recovery proof -/

section Hinoki

/-- **The searches of a Recovery proof, with their tests and caps.** The 356 compact searches
of `hinokiCompactBits` with the test of `grind` and the cap `2 ^ 16` of the Rust; the 18
searches of the opening, with the test of `grind` at the bits `beepBits` and the model cap
`2 ^ bits * m`; and the 40 searches of the circuit proof, with their test and the model cap
`2 ^ 10 * m`. The counts are those of the list read off the Rust by hand (see the module
docstring). The bits of the opening are a parameter of its policy
(`pcs/beep/mod.rs:306-319`). -/
def hinokiSites (m : ℕ) (beepBits : List ℕ) : List ((Block → Bool) × ℕ) :=
  hinokiCompactBits.map (fun b => (blake2sWorkOk b, 2 ^ 16)) ++
    (beepBits.map (fun b => (blake2sWorkOk b, 2 ^ b * m)) ++
      List.replicate 40 (circuitWorkOk, 2 ^ 10 * m))

/-- The 356 compact searches with the cap `2 ^ 16` are all rejected, summed over the searches, with
probability at most `2 / 2 ^ 184`. -/
theorem hinoki_compact_sum_le :
    ((hinokiCompactBits.map fun b => (blake2sWorkOk b, 2 ^ 16)).map
      fun s : (Block → Bool) × ℕ => workReject s.1 ^ s.2).sum ≤ 2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
  have h2 : workReject (blake2sWorkOk 2) ^ 2 ^ 16 ≤ ((2 : ℝ≥0∞) ^ 370)⁻¹ :=
    blake2s_workReject_pow_le (by norm_num) (by decide +kernel)
  have h4 : workReject (blake2sWorkOk 4) ^ 2 ^ 16 ≤ ((2 : ℝ≥0∞) ^ 370)⁻¹ :=
    blake2s_workReject_pow_le (by norm_num) (by decide +kernel)
  have h5 : workReject (blake2sWorkOk 5) ^ 2 ^ 16 ≤ ((2 : ℝ≥0∞) ^ 370)⁻¹ :=
    blake2s_workReject_pow_le (by norm_num) (by decide +kernel)
  have h6 : workReject (blake2sWorkOk 6) ^ 2 ^ 16 ≤ ((2 : ℝ≥0∞) ^ 370)⁻¹ :=
    blake2s_workReject_pow_le (by norm_num) (by decide +kernel)
  have h8 : workReject (blake2sWorkOk 8) ^ 2 ^ 16 ≤ ((2 : ℝ≥0∞) ^ 370)⁻¹ :=
    blake2s_workReject_pow_le (by norm_num) (by decide +kernel)
  have h9 : workReject (blake2sWorkOk 9) ^ 2 ^ 16 ≤ ((2 : ℝ≥0∞) ^ 184)⁻¹ :=
    blake2s_workReject_pow_le (by norm_num) (by decide +kernel)
  have hsmall : (355 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 370)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
    rw [show (2 : ℝ≥0∞) ^ 370 = 2 ^ 186 * 2 ^ 184 by rw [← pow_add],
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← mul_assoc]
    refine mul_le_of_le_one_left zero_le ?_
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  rw [hinokiCompactBits]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
    List.sum_replicate, List.sum_cons, List.sum_nil, nsmul_eq_mul, add_zero]
  calc (351 : ℕ) * workReject (blake2sWorkOk 2) ^ 2 ^ 16 +
        (workReject (blake2sWorkOk 4) ^ 2 ^ 16 + (workReject (blake2sWorkOk 5) ^ 2 ^ 16 +
          (workReject (blake2sWorkOk 6) ^ 2 ^ 16 + (workReject (blake2sWorkOk 8) ^ 2 ^ 16 +
            workReject (blake2sWorkOk 9) ^ 2 ^ 16))))
      ≤ (351 : ℕ) * ((2 : ℝ≥0∞) ^ 370)⁻¹ + (((2 : ℝ≥0∞) ^ 370)⁻¹ + (((2 : ℝ≥0∞) ^ 370)⁻¹ +
          (((2 : ℝ≥0∞) ^ 370)⁻¹ + (((2 : ℝ≥0∞) ^ 370)⁻¹ + ((2 : ℝ≥0∞) ^ 184)⁻¹)))) := by
        gcongr
    _ = (355 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 370)⁻¹ + ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
        push_cast
        ring
    _ ≤ ((2 : ℝ≥0∞) ^ 184)⁻¹ + ((2 : ℝ≥0∞) ^ 184)⁻¹ := add_le_add hsmall le_rfl
    _ = 2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ := (two_mul _).symm

/-- **The searches of a Recovery proof reach a cap with probability at most
`2 / 2 ^ 184 + 58 / 2 ^ m`.** For schedules of the three stages whose searches are, in any
order, those of `hinokiSites m beepBits`, with 18 searches of the opening of at most 64
bits: the sum over the searches of the probability that all answers are rejected is at most
`2 / 2 ^ 184`, for the 356 compact searches with the cap `2 ^ 16` of the Rust, and
`58 / 2 ^ m`, for the 58 searches with a cap of the model. -/
theorem hinoki_overflow_prob_le (st₁ st₂ st₃ : List (WStep Block)) (m : ℕ)
    (beepBits : List ℕ) (hlen : beepBits.length = 18) (hb : ∀ b ∈ beepBits, b ≤ 64)
    (hsites : (workSteps st₁ ++ (workSteps st₂ ++ workSteps st₃)).Perm
      (hinokiSites m beepBits)) :
    overflowBound st₁ + overflowBound st₂ + overflowBound st₃ ≤
      2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 58 * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  rw [overflowBound_eq_sum, overflowBound_eq_sum, overflowBound_eq_sum, add_assoc,
    ← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    (hsites.map _).sum_eq, hinokiSites, List.map_append, List.map_append, List.sum_append,
    List.sum_append]
  refine add_le_add hinoki_compact_sum_le ?_
  have hbeep : ((beepBits.map fun b => (blake2sWorkOk b, 2 ^ b * m)).map
      fun s : (Block → Bool) × ℕ => workReject s.1 ^ s.2).sum ≤
        18 * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [List.map_map]
    refine (List.sum_le_length_nsmul _ (((2 : ℝ≥0∞) ^ m)⁻¹) fun x hx => ?_).trans_eq ?_
    · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hx
      exact blake2s_work_modelCap_prob_le (hb b hbm) m
    · rw [List.length_map, hlen, nsmul_eq_mul]
      norm_num
  have hcirc : ((List.replicate 40 (circuitWorkOk, 2 ^ 10 * m)).map
      fun s : (Block → Bool) × ℕ => workReject s.1 ^ s.2).sum ≤
        40 * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_ofNat]
    gcongr
    exact circuit_work_modelCap_prob_le m
  calc _ ≤ 18 * ((2 : ℝ≥0∞) ^ m)⁻¹ + 40 * ((2 : ℝ≥0∞) ^ m)⁻¹ := add_le_add hbeep hcirc
    _ = 58 * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
      rw [← add_mul]
      norm_num

/-! ## The searches of a proof, by their sizes -/

/-- **The searches of a proof with given sizes, with their tests and caps.** `cb` lists the bits
of the searches of the compact proof, which have the test of `grind` and the cap `2 ^ 16` of
the Rust; `beepBits` those of the searches of the opening, with the model cap `2 ^ bits * m`;
and `nc` is the number of searches of the circuit proof, with the model cap `2 ^ 10 * m`.
`hinokiSites` is the list at `hinokiCompactBits` and `40` (`hinokiSites_eq`). -/
def searchSites (cb : List ℕ) (nc m : ℕ) (beepBits : List ℕ) : List ((Block → Bool) × ℕ) :=
  cb.map (fun b => (blake2sWorkOk b, 2 ^ 16)) ++
    (beepBits.map (fun b => (blake2sWorkOk b, 2 ^ b * m)) ++
      List.replicate nc (circuitWorkOk, 2 ^ 10 * m))

/-- The searches of a Recovery proof are `searchSites` at the 356 bits `hinokiCompactBits` and
40 searches of the circuit proof. -/
theorem hinokiSites_eq (m : ℕ) (beepBits : List ℕ) :
    hinokiSites m beepBits = searchSites hinokiCompactBits 40 m beepBits := rfl

/-- A search of at most 9 bits with the cap `2 ^ 16` rejects all answers with probability at
most `1 / 2 ^ 184`. -/
theorem blake2s_compact_cap_prob_le {b : ℕ} (hb : b ≤ 9) :
    workReject (blake2sWorkOk b) ^ 2 ^ 16 ≤ ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
  interval_cases b <;> exact blake2s_workReject_pow_le (by norm_num) (by decide +kernel)

/-- Searches of the compact proof of at most 9 bits with the cap `2 ^ 16` are all rejected,
summed over the searches, with probability at most their number over `2 ^ 184`. -/
theorem compact_sum_le (cb : List ℕ) (hcb : ∀ b ∈ cb, b ≤ 9) :
    ((cb.map fun b => (blake2sWorkOk b, 2 ^ 16)).map
      fun s : (Block → Bool) × ℕ => workReject s.1 ^ s.2).sum ≤
        (cb.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ (((2 : ℝ≥0∞) ^ 184)⁻¹) fun x hx => ?_).trans_eq ?_
  · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hx
    exact blake2s_compact_cap_prob_le (hcb b hbm)
  · rw [List.length_map, nsmul_eq_mul]

/-- **The searches of a proof with given sizes reach a cap with probability at most
`cb.length / 2 ^ 184 + (beepBits.length + nc) / 2 ^ m`.** For schedules of the three stages
whose searches are, in any order, those of `searchSites cb nc m beepBits`, with searches of the
compact proof of at most 9 bits and searches of the opening of at most 64 bits. The first
term is for the cap `2 ^ 16` of the Rust on the searches of the compact proof, the second for
the caps of the model on the others. The bound is not tight: `hinoki_overflow_prob_le` has
`2 / 2 ^ 184` in place of `356 / 2 ^ 184` for the sizes of a Recovery proof. -/
theorem search_overflow_prob_le (st₁ st₂ st₃ : List (WStep Block)) (cb : List ℕ) (nc m : ℕ)
    (beepBits : List ℕ) (hcb : ∀ b ∈ cb, b ≤ 9) (hb : ∀ b ∈ beepBits, b ≤ 64)
    (hsites : (workSteps st₁ ++ (workSteps st₂ ++ workSteps st₃)).Perm
      (searchSites cb nc m beepBits)) :
    overflowBound st₁ + overflowBound st₂ + overflowBound st₃ ≤
      (cb.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
        ((beepBits.length + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  rw [overflowBound_eq_sum, overflowBound_eq_sum, overflowBound_eq_sum, add_assoc,
    ← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    (hsites.map _).sum_eq, searchSites, List.map_append, List.map_append, List.sum_append,
    List.sum_append]
  refine add_le_add (compact_sum_le cb hcb) ?_
  have hbeep : ((beepBits.map fun b => (blake2sWorkOk b, 2 ^ b * m)).map
      fun s : (Block → Bool) × ℕ => workReject s.1 ^ s.2).sum ≤
        (beepBits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [List.map_map]
    refine (List.sum_le_length_nsmul _ (((2 : ℝ≥0∞) ^ m)⁻¹) fun x hx => ?_).trans_eq ?_
    · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hx
      exact blake2s_work_modelCap_prob_le (hb b hbm) m
    · rw [List.length_map, nsmul_eq_mul]
  have hcirc : ((List.replicate nc (circuitWorkOk, 2 ^ 10 * m)).map
      fun s : (Block → Bool) × ℕ => workReject s.1 ^ s.2).sum ≤
        (nc : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    gcongr
    exact circuit_work_modelCap_prob_le m
  refine (add_le_add hbeep hcirc).trans_eq ?_
  rw [← add_mul, Nat.cast_add]

end Hinoki

end PQZcash.Hinoki.ZK

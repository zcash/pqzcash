module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.List.GetD
public import PQZcash.Hinoki.Soundness.Beep.Batch

@[expose] public section

/-!
# The zero evaders of the BEEP opening

The opening evaluates a message at sampled points: the committed message at the two binding
points, the folded message at the points of each fold, and the second level's message at the
points that bind it. An evaluation is the sum of the message with weights that the verifier
computes for the point. This file proves that these weights are a zero evader with the error of
the BEEP paper's Lemma 2.5 (Bloemen–Garreta, [BEEP: IOPPs from List Decoding with Better
Elimination of Pretenders](https://eprint.iacr.org/2026/2930)): a message of `2 ^ log` words
that is not zero has the evaluation zero at no more than `2 ^ log - 1` points
(`Beep.ZeroEvader`).

## The argument

The weights of a point are the values there of polynomials, one for each word of the message,
and the polynomial of the word `j` has the degree `j`. So the evaluation of a message is the
value of one polynomial of degree below `2 ^ log`, which is not zero if the message is not, and
which then has no more roots than its degree (`zeroEvader_of_polynomials`).

* For the weights of a point in the basis (`NovelBasis.weights`) the polynomials are the basis
  polynomials, and `Johnson.degree_basisPolynomial` gives their degrees (`zeroEvader_weights`).
* For the weights of one evaluation of a message in rows of `K = 2 ^ lanesLog` lanes
  (`interleavedWeights`), the word in the row `r` and the lane `l` has the polynomial
  `X ^ l * B_r(X ^ K)`, with `B_r` the basis polynomial of the row. Its degree is `r * K + l`,
  the index of the word (`zeroEvader_interleavedWeights`).

## What is proved, and what is not

Proved: the field `evader` of `Beep.RoundByRound` (`evader_of_basis`), for a policy whose
committed message has `2 ^ 128` words at most and rows that are no longer than the message, as
every policy of a key has (`Johnson.basis_of_ofFrame?`). The same error holds of the weights
that the folds and the second level sample points for. With several points, a message that is
not zero has the evaluation zero at all of `m` points for no more than `(2 ^ log - 1) ^ m` of
the lists of `m` points (`encard_samples_le`).

Not proved here: anything about a round of the opening. These are counts of roots, and nothing
is about chance.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding
open _root_.Polynomial

/-! ## Roots -/

/-- A polynomial that is not zero has no more roots than its degree. -/
theorem encard_roots_le {P : F128[X]} (hP : P ≠ 0) {k : ℕ} (hk : P.natDegree ≤ k) :
    {z : F128 | P.eval z = 0}.encard ≤ (k : ℕ∞) := by
  classical
  have hsub : {z : F128 | P.eval z = 0} ⊆ (P.roots.toFinset : Set F128) := by
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP]
    exact hz
  calc {z : F128 | P.eval z = 0}.encard ≤ (P.roots.toFinset : Set F128).encard :=
        Set.encard_le_encard hsub
    _ = (P.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ k := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hk)

/-! ## Weights that are the values of polynomials -/

/-- **Weights that are the values of polynomials whose degrees are their indices are a zero
evader.** If the weight of the word `j` at a point is the value there of a polynomial of degree
`j`, then the sum of a message with the weights is the value of a polynomial of degree below
`2 ^ log`. It is not zero if the message is not, so it vanishes at `2 ^ log - 1` points at
most. -/
theorem zeroEvader_of_polynomials {log : ℕ} {weights : F128 → List F128}
    (B : Fin (2 ^ log) → F128[X]) (hdegree : ∀ j, (B j).degree = ((j : ℕ) : WithBot ℕ))
    (hlength : ∀ z, (weights z).length = 2 ^ log)
    (hvalue : ∀ z (j : Fin (2 ^ log)), (weights z).getD j 0 = (B j).eval z) :
    ZeroEvader weights log := by
  intro message hmessage hne
  set m : Fin (2 ^ log) → F128 := fun j => message.getD j 0 with hm
  have heval : ∀ z, dot (· * ·) (weights z) message = (combination B m).eval z := by
    intro z
    rw [Johnson.dot_eq_sum_range _ _ (2 ^ log) (by rw [hlength]; exact min_le_left _ _),
      Finset.sum_range, combination, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_smul, smul_eq_mul, hvalue, mul_comm]
  have hzero : combination B m ≠ 0 := by
    intro h
    have hm0 : m = 0 := combination_injective (linearIndependent_of_degree_eq hdegree)
      (by rw [h]; simp [combination])
    obtain ⟨word, hword, hwordne⟩ := hne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hword
    have hentry := congrFun hm0 ⟨i, hmessage ▸ hi⟩
    simp only [hm, Pi.zero_apply, List.getD_eq_getElem _ _ hi] at hentry
    exact hwordne hentry
  have hdeg : (combination B m).natDegree ≤ 2 ^ log - 1 := by
    have hlt := degree_combination_lt (b := B) (k := 2 ^ log)
      (fun j => by rw [hdegree]; exact_mod_cast j.isLt) m
    have := (natDegree_lt_iff_degree_lt hzero).mpr hlt
    omega
  simp only [heval]
  exact encard_roots_le hzero hdeg

/-! ## The weights of a point in the basis -/

/-- **The weights of a point in the basis are a zero evader**, over `log` coordinates of a
basis of 128 coordinates at most: a message of `2 ^ log` words that is not zero has the sum
zero with the weights of `2 ^ log - 1` points at most. -/
theorem zeroEvader_weights {size log : ℕ} (hsize : size ≤ 128) (hlog : log ≤ size) :
    ZeroEvader ((NovelBasis.new (· * ·) size).weights (· * ·) log) log :=
  zeroEvader_of_polynomials (Johnson.basisPolynomial (NovelBasis.new (· * ·) size) log)
    (Johnson.degree_basisPolynomial hsize hlog)
    (fun z => NovelBasis.length_weights (· * ·) hlog z)
    (fun z j => by
      rw [Johnson.weights_eq_map_eval, Johnson.basisPolynomial]
      have hzero : (0 : F128) = (fun p : F128[X] => p.eval z) 0 := eval_zero.symm
      conv_lhs => rw [hzero]
      exact List.getD_map ..)

/-! ## The weights of one evaluation of a message in rows of lanes -/

/-- The entry of rows of scaled lanes at a row and a lane is the row's weight times the lane's
entry. -/
theorem getD_flatMap_scaled (lanes : List F128) :
    ∀ (weights : List F128) (row : ℕ) {lane : ℕ}, lane < lanes.length →
      (weights.flatMap fun weight => lanes.map (weight * ·)).getD (row * lanes.length + lane) 0
        = weights.getD row 0 * lanes.getD lane 0
  | [], row, lane, _ => by simp
  | weight :: weights, 0, lane, hlane => by
    rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
      List.getD_append _ _ _ _ (by rw [List.length_map]; exact hlane)]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlane),
      List.getD_eq_getElem _ _ hlane]
    simp
  | weight :: weights, row + 1, lane, hlane => by
    rw [List.flatMap_cons,
      List.getD_append_right _ _ _ _ (by rw [List.length_map]; nlinarith),
      List.length_map,
      show (row + 1) * lanes.length + lane - lanes.length = row * lanes.length + lane by
        rw [Nat.succ_mul]; omega,
      getD_flatMap_scaled lanes weights row hlane]
    simp

/-- The entry `l` of the powers of a point from a power on is the power times the point to
the `l`. -/
theorem getD_powersFrom (z : F128) :
    ∀ (count : ℕ) (power : F128) {l : ℕ}, l < count →
      (powersFrom (· * ·) z count power).getD l 0 = power * z ^ l
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | count + 1, power, 0, _ => by simp [powersFrom]
  | count + 1, power, l + 1, h => by
    rw [powersFrom, List.getD_cons_succ, getD_powersFrom z count (power * z) (by omega)]
    ring

/-- **The weights of one evaluation of a message in rows of lanes are a zero evader**, for a
message of `2 ^ log` words in rows of `2 ^ lanesLog` lanes and a basis of 128 coordinates at
most: a message that is not zero has the evaluation zero at `2 ^ log - 1` points at most. The
weight of the word in the row `r` and the lane `l` is the value of `X ^ l * B_r(X ^ K)`, with
`K` the number of lanes and `B_r` the basis polynomial of the row, and that polynomial has the
degree `r * K + l`. -/
theorem zeroEvader_interleavedWeights {size log lanesLog : ℕ} (hsize : size ≤ 128)
    (hlog : log ≤ size) (hlanes : lanesLog ≤ log) :
    ZeroEvader (interleavedWeights (· * ·) (NovelBasis.new (· * ·) size) log lanesLog) log := by
  set basis := NovelBasis.new (· * ·) size with hbasis
  set K := 2 ^ lanesLog with hK
  have hKpos : 0 < K := Nat.two_pow_pos _
  have hwords : 2 ^ log = 2 ^ (log - lanesLog) * K := by
    rw [hK, ← pow_add]
    congr 1
    omega
  have hrow : ∀ j : Fin (2 ^ log), (j : ℕ) / K < 2 ^ (log - lanesLog) := by
    intro j
    rw [Nat.div_lt_iff_lt_mul hKpos, ← hwords]
    exact j.isLt
  have hd : log - lanesLog ≤ size := (Nat.sub_le _ _).trans hlog
  refine zeroEvader_of_polynomials
    (fun j => X ^ ((j : ℕ) % K)
      * expand F128 K ((Johnson.polynomials basis (log - lanesLog)).getD ((j : ℕ) / K) 0))
    (fun j => ?_) (fun z => Beep.length_interleavedWeights hlanes hlog z) (fun z j => ?_)
  · have hdegree := Johnson.degree_basisPolynomial hsize hd ⟨(j : ℕ) / K, hrow j⟩
    rw [Johnson.basisPolynomial] at hdegree
    have hne : (Johnson.polynomials basis (log - lanesLog)).getD ((j : ℕ) / K) 0 ≠ 0 := by
      intro h
      rw [h, degree_zero] at hdegree
      exact absurd hdegree (by simp)
    have hnat := natDegree_eq_of_degree_eq_some hdegree
    have hexpand : expand F128 K
        ((Johnson.polynomials basis (log - lanesLog)).getD ((j : ℕ) / K) 0) ≠ 0 :=
      fun h => hne ((expand_eq_zero hKpos).mp h)
    rw [degree_eq_iff_natDegree_eq (mul_ne_zero (pow_ne_zero _ X_ne_zero) hexpand),
      natDegree_X_pow_mul _ hexpand, natDegree_expand, hnat]
    exact Nat.div_add_mod' _ _
  · have hlength : (powersFrom (· * ·) z K 1).length = K := Beep.length_powersFrom z K 1
    have hlane : (j : ℕ) % K < (powersFrom (· * ·) z K 1).length := by
      rw [hlength]
      exact Nat.mod_lt _ hKpos
    have hindex : (j : ℕ) = (j : ℕ) / K * (powersFrom (· * ·) z K 1).length + (j : ℕ) % K := by
      rw [hlength]
      exact (Nat.div_add_mod' _ _).symm
    have hentry := getD_flatMap_scaled (powersFrom (· * ·) z K 1)
      (basis.weights (· * ·) (log - lanesLog) ((fun value : F128 => value * value)^[lanesLog] z))
      ((j : ℕ) / K) hlane
    rw [← hindex] at hentry
    have hweight : (basis.weights (· * ·) (log - lanesLog) (z ^ K)).getD ((j : ℕ) / K) 0
        = ((Johnson.polynomials basis (log - lanesLog)).getD ((j : ℕ) / K) 0).eval (z ^ K) := by
      rw [Johnson.weights_eq_map_eval]
      have hzero : (0 : F128) = (fun p : F128[X] => p.eval (z ^ K)) 0 := eval_zero.symm
      conv_lhs => rw [hzero]
      exact List.getD_map ..
    rw [interleavedWeights, hentry, F128.iterate_square, hweight,
      getD_powersFrom z K 1 (Nat.mod_lt _ hKpos), eval_mul, eval_pow, eval_X, expand_eval]
    ring

/-- **The zero evader's error for the binding evaluation**: the field `evader` of
`Beep.RoundByRound`, for a policy whose committed message has `2 ^ 128` words at most and whose
rows are no longer than the message. A committed message that is not zero has the binding
evaluation zero at `2 ^ packedLog - 1` points at most. -/
theorem evader_of_basis {p : Policy} (hsize : p.packedLog ≤ 128)
    (hlanes : p.first.lanesLog ≤ p.packedLog) :
    ZeroEvader
      (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        p.first.lanesLog) p.packedLog :=
  zeroEvader_interleavedWeights hsize le_rfl hlanes

/-! ## Several points -/

/-- **A message that is not zero has the evaluation zero at all of `m` points for few lists of
points.** With the weights of a zero evader on messages of `2 ^ log` words, the lists of `m`
points at each of which the sum of the message with the weights is zero are
`(2 ^ log - 1) ^ m` at most. That is the error of the paper's Lemma 2.5 for `m` samples. -/
theorem encard_samples_le {weights : F128 → List F128} {log : ℕ}
    (hevader : ZeroEvader weights log) {message : List F128}
    (hmessage : message.length = 2 ^ log) (hne : ∃ word ∈ message, word ≠ 0) :
    ∀ m : ℕ, {points : List F128 | points.length = m
        ∧ ∀ z ∈ points, dot (· * ·) (weights z) message = 0}.encard
      ≤ (((2 ^ log - 1) ^ m : ℕ) : ℕ∞)
  | 0 => by
    have hsub : {points : List F128 | points.length = 0
        ∧ ∀ z ∈ points, dot (· * ·) (weights z) message = 0} ⊆ {[]} := by
      rintro points ⟨hlength, -⟩
      exact List.length_eq_zero_iff.mp hlength
    exact (Set.encard_le_encard hsub).trans (by simp)
  | m + 1 => by
    set zeros : Set F128 := {z | dot (· * ·) (weights z) message = 0} with hzeros
    set rest : Set (List F128) := {points : List F128 | points.length = m
        ∧ ∀ z ∈ points, dot (· * ·) (weights z) message = 0} with hrest
    have hsub : {points : List F128 | points.length = m + 1
        ∧ ∀ z ∈ points, dot (· * ·) (weights z) message = 0}
          ⊆ (fun pair : F128 × List F128 => pair.1 :: pair.2) '' (zeros ×ˢ rest) := by
      rintro points ⟨hlength, hall⟩
      obtain ⟨z, tail, rfl⟩ := List.exists_cons_of_length_eq_add_one hlength
      exact ⟨(z, tail), ⟨hall z List.mem_cons_self, by simpa using hlength,
        fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩, rfl⟩
    calc _ ≤ ((fun pair : F128 × List F128 => pair.1 :: pair.2) '' (zeros ×ˢ rest)).encard :=
          Set.encard_le_encard hsub
      _ ≤ (zeros ×ˢ rest).encard := Set.encard_image_le _ _
      _ = zeros.encard * rest.encard := Set.encard_prod
      _ ≤ ((2 ^ log - 1 : ℕ) : ℕ∞) * (((2 ^ log - 1) ^ m : ℕ) : ℕ∞) :=
          mul_le_mul' (hevader message hmessage hne) (encard_samples_le hevader hmessage hne m)
      _ = (((2 ^ log - 1) ^ (m + 1) : ℕ) : ℕ∞) := by rw [pow_succ', Nat.cast_mul]

end PQZcash.Hinoki.Beep.Analysis

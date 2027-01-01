module

public import PQZcash.Hinoki.Soundness.Composition.Limits.Challenge
public import PQZcash.Hinoki.Soundness.Composition.Positions

@[expose] public section

/-!
# The limit on the samples of the positions of a level's queries

The opening samples the positions of a level's queries one after another until `count` of them
are distinct. The model refuses if it has fewer after `Beep.bounds.samples` samples
(`Beep.positions`). The Rust samples until it has them (`Transcript::positions`).

* `shortTest modulus count n found s` is the verifier's sampling as a test: it passes if `n`
  samples from the state `s`, after the positions `found`, leave fewer than `count` distinct
  positions.
* `chance_shortTest_le`: against fresh answers the test passes with probability at most
  `2 ^ n * ((count - 1) / modulus) ^ (n - (count - 1))`. A run that is short has at most
  `count - 1` samples that gave a new position, so `n - (count - 1)` of its samples at least
  each gave one of at most `count - 1` positions that were found before.
* `PositionsLimit modulus count n log`: the log has the answers to such a run of samples, from
  a valid state that does not end with a sample.
* `positionsLimit_prob_le`: a computation ends with such a log with probability at most
  `positionsError modulus count n`, which is that bound, for each of its queries.
* `positionsError_le`: the term is at most a power of two, if `count - 1` positions are a small
  part of all.

## What is proved

The bound, for a number of positions that divides `2 ^ 128` and every computation with a
budget. That a run of the verifier which larger limits decide otherwise leaves such a log is
proved in `PQZcash/Hinoki/Soundness/Composition/Limits/Soundness.lean`.
-/

namespace PQZcash.Hinoki.Composition.Limits

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (insertPosition insertPosition_of_mem pairwise_insertPosition)
open Beep (length_insertPosition_of_notMem lt_of_mem_insertPosition length_le_of_pairwise)
open scoped ENNReal NNRat

/-! ## The test -/

/-- **The test of samples that leave too few positions**: the verifier's sampling
(`Beep.positions`), from the state `s` with the positions `found` so far. Sample 16 bytes at a
time while there are fewer than `count` distinct positions below `modulus`. The test passes if
`n` samples leave fewer, and fails as soon as there are `count`. -/
def shortTest (modulus count : ℕ) : ℕ → List ℕ → Transcript → Blake3Comp Bool
  | 0, found, _ => .pure (decide (found.length < count))
  | n + 1, found, s =>
    if count ≤ found.length then .pure false
    else
      .query .transcript (s.sampleQuery 16) fun block =>
        shortTest modulus count n (insertPosition (positionOf modulus block) found)
          (afterSample s block)

/-- With enough positions the test fails. -/
theorem shortTest_of_le {modulus count : ℕ} {found : List ℕ} (h : count ≤ found.length) (n : ℕ)
    (s : Transcript) : shortTest modulus count n found s = .pure false := by
  cases n with
  | zero => simp only [shortTest, Nat.not_lt.mpr h, decide_false]
  | succ n => simp only [shortTest, h, ↓reduceIte]

/-- With too few positions and no sample left the test passes. -/
theorem shortTest_zero_of_lt {modulus count : ℕ} {found : List ℕ} (h : found.length < count)
    (s : Transcript) : shortTest modulus count 0 found s = .pure true := by
  simp only [shortTest, h, decide_true]

/-- With too few positions the test samples one more. -/
theorem shortTest_succ_of_lt {modulus count : ℕ} {found : List ℕ} (h : found.length < count)
    (n : ℕ) (s : Transcript) :
    shortTest modulus count (n + 1) found s
      = .query .transcript (s.sampleQuery 16) fun block =>
        shortTest modulus count n (insertPosition (positionOf modulus block) found)
          (afterSample s block) := by
  simp only [shortTest, Nat.not_le.mpr h, ↓reduceIte]

/-- A query that the test can make is one of the first `n` samples from its state. -/
theorem inBlock_of_reaches_shortTest {modulus count n : ℕ} {found : List ℕ} {s : Transcript}
    {x : blake3.Query} (h : (shortTest modulus count n found s).Reaches x) : InBlock n s x := by
  induction n generalizing found s with
  | zero =>
    by_cases hlt : found.length < count
    · rw [shortTest_zero_of_lt hlt] at h
      exact absurd h (not_reaches_pure _ _)
    · rw [shortTest_of_le (Nat.not_lt.mp hlt)] at h
      exact absurd h (not_reaches_pure _ _)
  | succ n ih =>
    by_cases hlt : found.length < count
    · rw [shortTest_succ_of_lt hlt] at h
      rcases reaches_query_iff.mp h with rfl | ⟨block, h⟩
      · exact ⟨[], Nat.succ_pos _, rfl⟩
      · obtain ⟨blocks, hlength, hx⟩ := ih h
        exact ⟨block :: blocks, Nat.succ_lt_succ hlength, hx⟩
    · rw [shortTest_of_le (Nat.not_lt.mp hlt)] at h
      exact absurd h (not_reaches_pure _ _)

/-- A sample that the test asked is not asked again: the chance of what follows it is the
chance against fresh answers. -/
theorem chance_shortTest_fresh {modulus count n : ℕ} {found : List ℕ} {s : Transcript}
    (hs : s.Valid) (block : Block) :
    chance (shortTest modulus count n found (afterSample s block))
        [⟨⟨.transcript, s.sampleQuery 16⟩, block⟩]
      = chance (shortTest modulus count n found (afterSample s block)) [] := by
  refine chance_of_untouched _ [] _ fun e he hreach => ?_
  rw [List.mem_singleton.mp he] at hreach
  obtain ⟨blocks, -, hx⟩ := inBlock_of_reaches_shortTest hreach
  have hstate := (Transcript.sampleQuery_inj hs
    (valid_afterSamples (valid_afterSample hs block) blocks) (by norm_num) (by norm_num)
    (eq_of_heq (Sigma.mk.inj hx).2)).1
  have hhistory := congrArg Transcript.history hstate
  rw [history_afterSamples] at hhistory
  have hlength := congrArg List.length hhistory
  simp [afterSample] at hlength

/-! ## The chance of the test -/

/-- The bound on the chance of the test with `f` positions found and `n` samples left, for the
chance `r` of a position that was found before: `2 ^ n * r ^ (n - (count - 1 - f))`, and 0
with `count` positions. -/
noncomputable def shortBound (count : ℕ) (r : ℝ≥0∞) (n f : ℕ) : ℝ≥0∞ :=
  if f < count then 2 ^ n * r ^ (n - (count - 1 - f)) else 0

/-- One more sample: a position that was found, with a chance that is at most `r` and at most
1, keeps the bound of one sample fewer, and a new one has the bound with one more position. -/
theorem shortBound_step {count : ℕ} {r c : ℝ≥0∞} (hcr : c ≤ r) (hc : c ≤ 1) (n : ℕ) {f : ℕ}
    (hf : f < count) :
    c * shortBound count r n f + shortBound count r n (f + 1) ≤ shortBound count r (n + 1) f := by
  rw [shortBound, shortBound, shortBound, ite_eq_left hf, ite_eq_left hf]
  by_cases hlast : f + 1 < count
  · rw [ite_eq_left hlast, show count - 1 - (f + 1) = count - 1 - f - 1 by omega]
    by_cases hn : n < count - 1 - f
    · -- Too few samples are left for the positions that are missing: both bounds are `2 ^ n`.
      rw [Nat.sub_eq_zero_of_le hn.le, show n - (count - 1 - f - 1) = 0 by omega,
        show n + 1 - (count - 1 - f) = 0 by omega, pow_zero, mul_one, mul_one, pow_succ,
        mul_two]
      exact add_le_add_left (mul_le_of_le_one_left' hc) _
    · rw [show n - (count - 1 - f - 1) = n - (count - 1 - f) + 1 by omega,
        show n + 1 - (count - 1 - f) = n - (count - 1 - f) + 1 by omega, pow_succ 2 n, mul_two,
        add_mul]
      refine add_le_add_left ?_ _
      calc c * (2 ^ n * r ^ (n - (count - 1 - f)))
          ≤ r * (2 ^ n * r ^ (n - (count - 1 - f))) := mul_le_mul_left hcr _
        _ = 2 ^ n * r ^ (n - (count - 1 - f) + 1) := by rw [pow_succ]; ring
  · -- One more position is the last: only a position that was found goes on.
    rw [ite_eq_right hlast, add_zero, show count - 1 - f = 0 by omega, Nat.sub_zero, Nat.sub_zero]
    calc c * (2 ^ n * r ^ n) ≤ r * (2 ^ n * r ^ n) := mul_le_mul_left hcr _
      _ = 2 ^ n * r ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (n + 1) * r ^ (n + 1) := by
          gcongr
          · norm_num
          · omega

/-- **The chance of samples that leave too few positions, with `f` of them found.** Against
fresh answers, from a valid state and with positions below the modulus in increasing order, the
test passes with probability at most `shortBound`, for the chance `(count - 1) / modulus` of a
position that was found before. -/
theorem chance_shortTest_le_shortBound {modulus count : ℕ} (hdvd : modulus ∣ 2 ^ 128) (n : ℕ)
    (found : List ℕ) (s : Transcript) (hs : s.Valid) (hsorted : found.Pairwise (· < ·))
    (hbelow : ∀ x ∈ found, x < modulus) :
    chance (shortTest modulus count n found s) []
      ≤ shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n found.length := by
  have hmod : 0 < modulus := Nat.pos_of_dvd_of_pos hdvd (by positivity)
  have hne : ((modulus : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hmod.ne'
  induction n generalizing found s with
  | zero =>
    by_cases hlt : found.length < count
    · rw [shortTest_zero_of_lt hlt, chance_pure, shortBound, ite_eq_left hlt]
      simp
    · rw [shortTest_of_le (Nat.not_lt.mp hlt), chance_pure]
      simp
  | succ n ih =>
    by_cases hlt : found.length < count
    swap
    · rw [shortTest_of_le (Nat.not_lt.mp hlt), chance_pure]
      simp
    rw [shortTest_succ_of_lt hlt]
    -- The bound after one sample, by the position that it gives.
    have hblock : ∀ block : Block,
        chance (shortTest modulus count n (insertPosition (positionOf modulus block) found)
            (afterSample s block)) []
          ≤ if positionOf modulus block ∈ found then
              shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n found.length
            else shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n (found.length + 1) := by
      intro block
      have hnext := ih (insertPosition (positionOf modulus block) found) (afterSample s block)
        (valid_afterSample hs block) (pairwise_insertPosition hsorted)
        (lt_of_mem_insertPosition (positionOf_lt hmod block) hbelow)
      by_cases hmem : positionOf modulus block ∈ found
      · rw [ite_eq_left hmem]
        rw [insertPosition_of_mem hsorted hmem] at hnext ⊢
        exact hnext
      · rw [ite_eq_right hmem]
        rwa [length_insertPosition_of_notMem hmem] at hnext
    -- The positions that were found are `found.length` of the `modulus` at most.
    have hfound : (Finset.univ.filter fun x : Fin modulus => x.val ∈ found).card
        ≤ found.length := by
      refine (Finset.card_le_card_of_injOn (fun x : Fin modulus => x.val)
        (t := found.toFinset) (fun x hx => ?_) (Fin.val_injective.injOn)).trans
        (List.toFinset_card_le found)
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    have hlength : found.length ≤ modulus := length_le_of_pairwise hsorted hbelow
    calc chance (MultiOracleComp.query (spec := blake3) .transcript (s.sampleQuery 16)
            fun block => shortTest modulus count n
              (insertPosition (positionOf modulus block) found) (afterSample s block)) []
        = ∑ block, uniform Block block
            * chance (shortTest modulus count n
                (insertPosition (positionOf modulus block) found) (afterSample s block)) [] := by
          rw [chance_query_of_none (spec := blake3) (i := .transcript) (t := s.sampleQuery 16) _
            (log := []) rfl]
          exact Finset.sum_congr rfl fun block _ =>
            congrArg (fun c => uniform Block block * c) (chance_shortTest_fresh hs block)
      _ ≤ ∑ block, uniform Block block
            * (fun x : Fin modulus => if x.val ∈ found then
                shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n found.length
              else shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n (found.length + 1))
              ⟨positionOf modulus block, positionOf_lt hmod block⟩ :=
          Finset.sum_le_sum fun block _ => mul_le_mul_right (hblock block) _
      _ ≤ (modulus : ℝ≥0∞)⁻¹ * ∑ x : Fin modulus, if x.val ∈ found then
              shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n found.length
            else shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n (found.length + 1) := by
          refine sum_uniform_comp_le
            (fun block : Block => (⟨positionOf modulus block, positionOf_lt hmod block⟩ :
              Fin modulus))
            (fun x : Fin modulus => if x.val ∈ found then
                shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n found.length
              else shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n (found.length + 1))
            fun x => ?_
          have hset : {block : Block |
              (⟨positionOf modulus block, positionOf_lt hmod block⟩ : Fin modulus) = x}
              = {block | positionOf modulus block = x} :=
            Set.ext fun block => Fin.ext_iff
          rw [hset]
          exact uniform_positionOf_le hdvd x
      _ ≤ (modulus : ℝ≥0∞)⁻¹
            * ((found.length : ℝ≥0∞)
                * shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n found.length
              + (modulus : ℝ≥0∞)
                * shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n
                  (found.length + 1)) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          gcongr
          exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      _ = (found.length : ℝ≥0∞) / modulus
              * shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n found.length
            + shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) n (found.length + 1) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc,
            ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top modulus), one_mul]
          congr 2
          exact ENNReal.div_eq_inv_mul.symm
      _ ≤ shortBound count (((count - 1 : ℕ) : ℝ≥0∞) / modulus) (n + 1) found.length := by
          refine shortBound_step (ENNReal.div_le_div_right ?_ _) ?_ n hlt
          · exact_mod_cast Nat.le_sub_one_of_lt hlt
          · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast hlength)

/-- **The chance of samples that leave too few positions.** Against fresh answers and from a
valid state, `n` samples leave fewer than `count` distinct positions with probability at most
`2 ^ n * ((count - 1) / modulus) ^ (n - (count - 1))`, for a modulus that divides `2 ^ 128`. -/
theorem chance_shortTest_le {modulus count : ℕ} (hdvd : modulus ∣ 2 ^ 128) (n : ℕ)
    {s : Transcript} (hs : s.Valid) :
    chance (shortTest modulus count n [] s) []
      ≤ 2 ^ n * (((count - 1 : ℕ) : ℝ≥0∞) / modulus) ^ (n - (count - 1)) := by
  refine (chance_shortTest_le_shortBound hdvd n [] s hs List.Pairwise.nil
    fun x hx => by cases hx).trans ?_
  rw [shortBound, List.length_nil, Nat.sub_zero]
  split
  · exact le_refl _
  · exact zero_le

/-! ## The limit -/

/-- **The term of the limit on the samples of a level's positions**, for `count` positions
among `modulus` and `n` samples: `2 ^ n * ((count - 1) / modulus) ^ (n - (count - 1))`. -/
def positionsError (modulus count n : ℕ) : ℚ≥0 :=
  2 ^ n * (((count - 1 : ℕ) : ℚ≥0) / (modulus : ℚ≥0)) ^ (n - (count - 1))

/-- **The term is at most a power of two.** If `count - 1` positions are at most `1 / 2 ^ k` of
all, and `k` times the `n - (count - 1)` samples that found nothing new is `n + j`, the term is
at most `1 / 2 ^ j`. -/
theorem positionsError_le {modulus count n k j : ℕ} (hmod : modulus ≠ 0)
    (hratio : (count - 1) * 2 ^ k ≤ modulus) (hj : k * (n - (count - 1)) = n + j) :
    positionsError modulus count n ≤ 1 / 2 ^ j := by
  have hpos : (0 : ℚ≥0) < modulus := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmod)
  have hbase : ((count - 1 : ℕ) : ℚ≥0) / (modulus : ℚ≥0) ≤ 1 / 2 ^ k := by
    rw [div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast hratio
  calc positionsError modulus count n
      ≤ 2 ^ n * (1 / 2 ^ k) ^ (n - (count - 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hbase _) zero_le
    _ = 1 / 2 ^ j := by
        rw [one_div_pow, ← pow_mul, hj, pow_add, one_div, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul, one_div]

/-- **The positions of a level met their limit, in a log**: the log has the answers to `n`
samples of 16 bytes, from a valid state that does not end with a sample, which leave fewer than
`count` distinct positions below `modulus`. -/
def PositionsLimit (modulus count n : ℕ) : blake3.Log → Prop :=
  Passed (shortTest modulus count n []) fun s => s.Valid ∧ StartsBlock s

/-- **The chance that the positions of a level meet their limit.** For a number of positions
that divides `2 ^ 128`, a computation with `q i` queries to each oracle `i` ends with `n`
samples that leave fewer than `count` distinct positions in its log with probability at most
the number of its queries times `positionsError modulus count n`. -/
theorem positionsLimit_prob_le {α : Type} {modulus count : ℕ} (hdvd : modulus ∣ 2 ^ 128) (n : ℕ)
    {A : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | PositionsLimit modulus count n y.2}
      ≤ bound ((∑ i, q i : ℕ) * positionsError modulus count n) := by
  have hmod : modulus ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (by positivity)).ne'
  refine (passed_prob_le (shortTest modulus count n []) (InBlock n)
    (fun _ _ _ hx => inBlock_of_reaches_shortTest hx)
    (fun _ _ _ hs hs' h h' => eq_of_inBlock hs.1 hs'.1 hs.2 hs'.2 h h')
    (fun _ hs => chance_shortTest_le hdvd n hs.1) hq).trans_eq ?_
  rw [bound_mul, bound_natCast, positionsError, bound_mul, bound_pow, bound_pow,
    bound_div_natCast _ hmod, show bound 2 = 2 by simp [bound]]

end PQZcash.Hinoki.Composition.Limits

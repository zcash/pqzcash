module

public import PQZcash.Hinoki.Soundness.Composition.Work

@[expose] public section

/-!
# Classes of blocks, by the number of blocks in a set

`Way.ofWorkBlocks` takes the density of a set of blocks as `m / 2 ^ 128`, for a natural
number `m`. A round of the opening has a set of at most `Round.setSize` blocks of
the `(2 ^ 128) ^ k` blocks of `k` elements, and that quotient is not `m / 2 ^ 128` for every
round. This file has the classes with the term that the opening's rounds have.

* `Way.ofBlockSets accept count n` is the class of the blocks of `count` elements, with no
  proof of work, whose sets have at most `n` blocks. Its term is `n / (2 ^ 128) ^ count`, and
  `Way.ofBlockSets_le` bounds its chance. The event is `BlockHit`.
* `Way.ofWorkSets accept bits count n` is the class of the blocks behind a proof of work of
  `bits` bits. Its term is `n / ((2 ^ 128) ^ count * 2 ^ bits)`, and `Way.ofWorkSets_le` bounds
  its chance for sets whose number is a multiple of `(2 ^ 128) ^ (count - 1)`: then the density
  is `m / 2 ^ 128`, and the bound is `Way.ofWorkBlocks_le`. The event is that of
  `Way.ofWorkBlocks`.

## What is proved, and what is not

The two bounds, for every computation with a budget. For a block behind a proof of work whose
set is not such a multiple, the product with the work is not proved here: such a block can be
counted with no work, by `Way.ofBlockSets`.
-/

namespace PQZcash.Hinoki.Composition.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNRat

/-! ## Blocks with no proof of work -/

/-- Charge a block according to its accepted set at its first fresh query. -/
theorem blockHit_charged_of_card
    {accept : blake3.Log → Transcript → List F128 → Bool} {count : ℕ}
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before t x, t.Valid → StartsBlock t → InBlock count t x →
      ({p : Fin count → F128 | accept before t (List.ofFn p) = true}.ncard : ℝ≥0∞) *
        (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count ≤ c before x) :
    Charged (BlockHit accept count) c := by
  refine (tests_charged (fun p : blake3.Log × Transcript => blockTest (accept p.1 p.2) count p.2)
    (blockStarts count) (c := c) (Excl := fun _ => False)
    (fun _ _ h => h) ?_).mono ?_ fun _ _ _ _ => le_rfl
  · intro log x _ _ _
    unfold blockStarts
    split
    · next h =>
      obtain ⟨hs, start, touch, huntouched⟩ := Classical.choose_spec h
      have hchance := chance_of_untouched
        (blockTest (accept log (Classical.choose h)) count (Classical.choose h)) [] log
        fun e he hreach => huntouched e he (inBlock_of_reaches hreach)
      rw [List.nil_append] at hchance
      rw [List.map_singleton, List.sum_singleton, hchance]
      exact (chance_blockTest_le _ count hs).trans (hc _ _ _ hs start touch)
    · exact zero_le
  · rintro log ⟨s, O, after, e, before, hs, hstart, hlog, hx, hbefore, hagrees, hqueries, hacc⟩
    refine ⟨not_false, (before, s), ?_, ?_⟩
    · rw [hlog]
      exact mem_startedBy_append _ after e before (mem_blockStarts hs hstart hx hbefore)
    · change chance (blockTest (accept before s) count s) log = 1
      rw [chance_of_agrees _ O hagrees (by rw [queries_blockTest]; exact hqueries),
        runTables_blockTest, hacc]
      rfl

/-- **The chance of a block in its set, by the number of blocks.** Suppose that, for each log
and state, `accept` holds of at most `n` blocks of `count` elements. Then a computation ends
with a block in its set with probability at most `n / (2 ^ 128) ^ count` for each of its
queries. -/
theorem blockHit_prob_le_of_card {α : Type}
    {accept : blake3.Log → Transcript → List F128 → Bool} {count n : ℕ}
    (hcard : ∀ before s,
      {p : Fin count → F128 | accept before s (List.ofFn p) = true}.ncard ≤ n)
    {A : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | BlockHit accept count y.2}
      ≤ ((∑ i, q i : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count) := by
  refine Charged.queries_prob_le
    (blockHit_charged_of_card
      (c := fun _ _ => (n : ℝ≥0∞) * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count) ?_)
    (fun _ _ => le_rfl) hq
  intro before t x _ _ _
  gcongr
  exact_mod_cast hcard before t

/-- **The class of the blocks of `count` elements, with no proof of work, whose sets have at
most `n` blocks.** The sets are those that `accept` gives for the log before the block and the
state that it is sampled from. -/
def Way.ofBlockSets (accept : blake3.Log → Transcript → List F128 → Bool) (count n : ℕ) : Way :=
  ⟨BlockHit accept count, ⟨n, (2 ^ 128) ^ count, 0⟩⟩

/-- **The chance of a class of blocks, by the number of blocks in a set.** A computation with
`q i` queries to each oracle `i` ends with a block in its set with probability at most the
number of its queries times the term of the class, `n / (2 ^ 128) ^ count`. -/
theorem Way.ofBlockSets_le {α : Type} {accept : blake3.Log → Transcript → List F128 → Bool}
    {count n : ℕ}
    (hcard : ∀ before s,
      {p : Fin count → F128 | accept before s (List.ofFn p) = true}.ncard ≤ n)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (Way.ofBlockSets accept count n).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (Way.ofBlockSets accept count n).term.error) := by
  refine (blockHit_prob_le_of_card hcard hq).trans_eq ?_
  rw [bound_mul, bound_natCast, bound_error _ (by simp [Way.ofBlockSets])]
  change _ = _ * ((n : ℝ≥0∞) / (((2 ^ 128) ^ count * 2 ^ 0 : ℕ) : ℝ≥0∞))
  rw [pow_zero, mul_one, div_eq_mul_inv,
    show (((2 ^ 128) ^ count : ℕ) : ℝ≥0∞) = ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ count from
      Nat.cast_pow _ _, ENNReal.inv_pow]

/-! ## Blocks behind a proof of work -/

/-- **The class of the blocks of `count` elements behind a proof of work of `bits` bits, whose
sets have at most `n` blocks.** The event is that of `Way.ofWorkBlocks`: the work passes, the
block is in its set, and no two digests agree in their first 32 bytes. -/
def Way.ofWorkSets (accept : blake3.Log → Transcript → List F128 → Bool) (bits count n : ℕ) :
    Way :=
  ⟨fun log => WorkHit accept bits count log
    ∧ ¬log.HasProjCollision .transcript Transcript.half, ⟨n, (2 ^ 128) ^ count, bits⟩⟩

/-- The term of a block behind a proof of work, by its density and by the number of blocks in a
set: the two have the same value. -/
theorem error_bytes16_eq (m bits count : ℕ) :
    (Term.bytes16 m bits).error
      = (⟨m * (2 ^ 128) ^ count, (2 ^ 128) ^ (count + 1), bits⟩ : Term).error := by
  have key : ∀ X : ℕ, X ≠ 0 →
      (m : ℚ≥0) / ((X * 2 ^ bits : ℕ) : ℚ≥0)
        = ((m * X ^ count : ℕ) : ℚ≥0) / ((X ^ (count + 1) * 2 ^ bits : ℕ) : ℚ≥0) := by
    intro X hX
    have hne : (X : ℚ≥0) ^ count ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hX)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow X count,
      Nat.cast_pow X (count + 1), pow_succ, mul_comm (m : ℚ≥0), mul_assoc,
      mul_div_mul_left _ _ hne]
  exact key (2 ^ 128) (by positivity)

/-- **The chance of a class of blocks behind a proof of work, by the number of blocks in a
set**, for sets of `m * (2 ^ 128) ^ count` blocks of `count + 1` elements at most. A
computation with `q i` queries to each oracle `i` ends with a passed work and the block behind
it in its set with probability at most the number of its queries times the term of the class,
`m * (2 ^ 128) ^ count / ((2 ^ 128) ^ (count + 1) * 2 ^ bits)`. -/
theorem Way.ofWorkSets_le {α : Type} {accept : blake3.Log → Transcript → List F128 → Bool}
    {bits count m : ℕ} (hbits : bits ≤ 64)
    (hcard : ∀ before s,
      {p : Fin (count + 1) → F128 | accept before s (List.ofFn p) = true}.ncard
        ≤ m * (2 ^ 128) ^ count)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure
        {y | (Way.ofWorkSets accept bits (count + 1) (m * (2 ^ 128) ^ count)).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ)
        * (Way.ofWorkSets accept bits (count + 1) (m * (2 ^ 128) ^ count)).term.error) := by
  have hdensity : ∀ before s,
      {p : Fin (count + 1) → F128 | accept before s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ (count + 1) := fun before s => by
    rw [pow_succ ((2 : ℕ) ^ 128) count, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hcard before s)
  refine (Way.ofWorkBlocks_le hbits hdensity hq).trans_eq ?_
  rw [error_bytes16_eq m bits count]
  rfl

end PQZcash.Hinoki.Composition.Opening

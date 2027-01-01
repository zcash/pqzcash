module

public import PQZcash.Hinoki.Soundness.Bound.Recovery

@[expose] public section

/-!
# The opening at the Recovery key's policy, and where the list bounds enter

The opening has 27 rounds at the Recovery key's policy, and a term of the verifier's error for
each: the round's set over its space, with the bits of its proof of work
(`Counts.opening`, `roundTerm`). This file says which of those terms take the list bounds of
the Johnson analysis (`PQZcash/Hinoki/Soundness/Johnson.lean`), and evaluates them.

## Where the list bounds enter

A level of the opening has a list bound `L` and `b` positions outside its threshold: 4,780 and
114,680 for the first level of the Recovery key, 430 and 61,376 for the second
(`Recovery.thresholds`). They are the numbers for which the codes of the two levels are list
decodable (`Recovery.listDecodable_first`, `Recovery.listDecodable_second`, from
`Beep.Johnson.listDecodable_first` and `Beep.Johnson.listDecodable_second`).

The list bound of a level is in the set of every round but the two of the queries
(`Beep.Round.setSize`). With `F = 2 ^ 128`, and `c = b + 1 + 2 L` for the set of a fold's
challenge:

| Round | Set over space | Work | At the Recovery key |
|---|---|---|---|
| the binding points | `L₁² (2 ^ 15 - 1)² / (2 F²)` | none | at most `1 / 2 ^ 202` |
| a batch, the join | `L / F` | `⌈log₂ L⌉` bits | `4780 / 2 ^ 141`, `430 / 2 ^ 137` |
| a fold's points | `(F L)³ ((2 ^ h - 1) / F) ^ m / (b + 1)²` | none | at most `1 / 2 ^ 192` |
| a fold's challenge | `c / F` | `⌈log₂ c⌉` bits | `124241 / 2 ^ 145`, `62237 / 2 ^ 144` |
| the pin points | `L₂² ((2 ^ 11 - 1) / F)² / 2` | none | at most `1 / 2 ^ 217` |

A batch is the first batch or the batch of a fold, and the join is the batch between the
levels. A fold samples `m` points for a message of `2 ^ h` words.

The list bound enters twice in a batch and in a fold's challenge: in the set, and in the bits
of the proof of work, which the policy takes from the same threshold. For every policy the work
covers the set, so the term is `1 / 2 ^ 128` at most (`error_challenge_le`, `error_batch_le`,
`error_foldBatch_le`, `error_join_le`, from
`Beep.Johnson.outside_add_list_le_two_pow_foldWork` and
`Beep.Johnson.list_le_two_pow_batchWork`). The two rounds of the queries take the positions
outside the threshold, and not the list bound.

## At the Recovery key

* `Recovery.rounds_eq` is the set, the space and the work of each of the 27 rounds, written
  with the four numbers.
* `Recovery.round_errors` bounds each round's term by a power of two.
* `Recovery.error_batches` and `Recovery.error_challenges` are the terms of the batches and of
  the folds' challenges.
* `Recovery.round_error_le`: the largest term is `62237 / 2 ^ 144`, of the challenge of a fold of
  the second level. It is just below `1 / 2 ^ 128`.
* `Recovery.totalError_between`: with no proof of work, the errors of the rounds would sum to
  between `1 / 2 ^ 109` and `1 / 2 ^ 108`. With the proofs of work they sum to less than
  `14 / 2 ^ 128` (`Recovery.sum_opening`).

## What is proved, and what is not

The numbers. That a round's set is no larger than `Beep.Round.setSize` is `Beep.RoundByRound`
of `PQZcash/Hinoki/Soundness/Beep.lean`, which is proved for every policy of a key
(`Beep.Analysis.roundByRound_of_policy?`). Nothing here is a probability.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Coding PQZcash.Fields BF128Ghash
open PQZcash.Hinoki.Beep
open scoped NNRat

/-! ## For every policy: the work covers the set -/

/-- The numbers of a level are those of its code and its slack. -/
theorem tier_security_eq (p : Beep.Policy) (tier : Tier) :
    tier.security p = security (tier.code p) (tier.slack p) p.queryWork := by
  cases tier <;> rfl

/-- A set of `L * F ^ m` of the `F ^ (m + 1)` values, behind `w` bits of work with `L ≤ 2 ^ w`,
has a term of `1 / F` at most, for `F = 2 ^ 128`. -/
theorem error_le_of_le_two_pow {L m w : ℕ} (h : L ≤ 2 ^ w) :
    (⟨L * (2 ^ 128) ^ m, (2 ^ 128) ^ (m + 1), w⟩ : Term).error ≤ 1 / 2 ^ 128 := by
  have hle := Term.error_le (t := ⟨L * (2 ^ 128) ^ m, (2 ^ 128) ^ (m + 1), w⟩) (a := 1) (k := 128)
    (show (2 ^ 128) ^ (m + 1) ≠ 0 from by positivity) (by
      show L * (2 ^ 128) ^ m * 2 ^ 128 ≤ 1 * ((2 ^ 128) ^ (m + 1) * 2 ^ w)
      calc L * (2 ^ 128) ^ m * 2 ^ 128 = (2 ^ 128) ^ (m + 1) * L := by
            rw [pow_succ (2 ^ 128) m, Nat.mul_assoc, Nat.mul_comm L]
        _ ≤ (2 ^ 128) ^ (m + 1) * 2 ^ w := Nat.mul_le_mul_left _ h
        _ = 1 * ((2 ^ 128) ^ (m + 1) * 2 ^ w) := (Nat.one_mul _).symm)
  rwa [Nat.cast_one] at hle

/-- **The work of a fold's challenge covers its set**, for every policy: with its proof of work,
the term of the challenge of a fold is `1 / 2 ^ 128` at most. The set has `b + 1 + 2 * L`
elements, for the `b` positions outside the level's threshold and its list bound `L`. -/
theorem error_challenge_le (p : Beep.Policy) (tier : Tier) (index : ℕ) :
    (roundTerm p (.fold tier index .challenge)).error ≤ 1 / 2 ^ 128 := by
  have h : tier.outside p + 1 + 2 * tier.list p ≤ 2 ^ (tier.security p).foldWork := by
    rw [tier_security_eq]
    exact Johnson.outside_add_list_le_two_pow_foldWork _ _ _
  have hle := error_le_of_le_two_pow (m := 0) h
  rwa [Nat.pow_zero, Nat.mul_one] at hle

/-- **The work of the first batch covers the list bound**, for every policy: with its proof of
work, the term of the first batch is `1 / 2 ^ 128` at most. -/
theorem error_batch_le (p : Beep.Policy) : (roundTerm p .batch).error ≤ 1 / 2 ^ 128 :=
  error_le_of_le_two_pow (m := 2) (Johnson.list_le_two_pow_batchWork _ _ _)

/-- **The work of a fold's batch covers the list bound**, for every policy. -/
theorem error_foldBatch_le (p : Beep.Policy) (tier : Tier) (index : ℕ) :
    (roundTerm p (.fold tier index .batch)).error ≤ 1 / 2 ^ 128 := by
  have h : tier.list p ≤ 2 ^ (tier.security p).batchWork := by
    rw [tier_security_eq]
    exact Johnson.list_le_two_pow_batchWork _ _ _
  exact error_le_of_le_two_pow (m := tier.samples p index) h

/-- **The work of the batch between the levels covers the list bound**, for every policy. -/
theorem error_join_le (p : Beep.Policy) : (roundTerm p .join).error ≤ 1 / 2 ^ 128 := by
  have h := error_le_of_le_two_pow (m := pinSamples p + Tier.first.queries p)
    (Johnson.list_le_two_pow_batchWork (Johnson.secondCode p) (Johnson.secondSlack p) p.queryWork)
  have hlength : 1 + pinSamples p + Tier.first.queries p
      = pinSamples p + Tier.first.queries p + 1 := by omega
  show (⟨Tier.second.list p * (2 ^ 128) ^ (pinSamples p + Tier.first.queries p),
    (2 ^ 128) ^ (1 + pinSamples p + Tier.first.queries p), p.secondSecurity.batchWork⟩ : Term).error
      ≤ _
  rw [hlength]
  exact h

/-- The classes of the opening's rounds with no proof of work: each round once, with its set
and its space. -/
def openingUnworked (p : Beep.Policy) : List Class :=
  (rounds p).map fun round => ⟨1, ⟨round.setSize p, round.space p, 0⟩⟩

/-- **The sum of the errors of the opening's rounds**, `Beep.totalError`, is the sum of their
terms with no proof of work. -/
theorem totalError_eq (p : Beep.Policy) : totalError p = Class.sumError (openingUnworked p) := by
  rw [Class.sumError, Class.sum_error_terms, openingUnworked, List.map_map, totalError]
  refine congrArg List.sum (List.map_congr_left fun round _ => ?_)
  simp [Round.error, Term.error]

namespace Recovery

/-! ## The list bounds of the Recovery key -/

/-- **The thresholds of the two levels of the Recovery key**: 114,680 positions outside and the
list bound 4,780 for the first, and 61,376 and 430 for the second. -/
theorem thresholds :
    Johnson.threshold (Johnson.firstCode policy) (Johnson.firstSlack policy)
        = { outside := 114680, list := 4780 }
      ∧ Johnson.threshold (Johnson.secondCode policy) (Johnson.secondSlack policy)
        = { outside := 61376, list := 430 } := by
  decide +kernel

/-- **The first level of the Recovery key is list decodable with the bound 4,780**: for every
word, at most 4,780 codewords agree with it at `2 ^ 17 - 114680` positions or more, over any
lanes. -/
theorem listDecodable_first (Λ : Type) [DecidableEq (Λ → F128)] :
    ListDecodable (interleaved (Johnson.laneCode (Johnson.firstCode policy)) Λ)
      (2 ^ 17 - 114680) 4780 := by
  have h := Johnson.listDecodable_first ofFrame?_eq Λ
  rw [thresholds.1] at h
  exact h

/-- **The second level of the Recovery key is list decodable with the bound 430**: for every
word, at most 430 codewords agree with it at `2 ^ 16 - 61376` positions or more, over any
lanes. -/
theorem listDecodable_second (Λ : Type) [DecidableEq (Λ → F128)] :
    ListDecodable (interleaved (Johnson.laneCode (Johnson.secondCode policy)) Λ)
      (2 ^ 16 - 61376) 430 := by
  have h := Johnson.listDecodable_second ofFrame?_eq Λ
  rw [thresholds.2] at h
  exact h

/-! ## The rounds -/

/-- **The rounds of the opening at the Recovery key's policy**: the set, the space and the work
of each, in the order in which they are sampled. The first level has the list bound 4,780 and
114,680 positions outside its threshold, and the second 430 and 61,376. -/
theorem rounds_eq :
    (rounds policy).map (fun round => (round.setSize policy, round.space policy, round.work policy))
      = [ -- The binding points, and the first batch.
          (4780 ^ 2 * (2 ^ 15 - 1) ^ 2 / 2, (2 ^ 128) ^ 2, 0),
          (4780 * (2 ^ 128) ^ 2, (2 ^ 128) ^ 3, 13),
          -- The four folds of the first level: the points, the challenge and the batch of each.
          ((2 ^ 128 * 4780) ^ 3 * (2 ^ 14 - 1) ^ 6 / (114680 + 1) ^ 2, (2 ^ 128) ^ 6, 0),
          (114680 + 1 + 2 * 4780, 2 ^ 128, 17),
          (4780 * (2 ^ 128) ^ 6, (2 ^ 128) ^ 7, 13),
          ((2 ^ 128 * 4780) ^ 3 * (2 ^ 13 - 1) ^ 6 / (114680 + 1) ^ 2, (2 ^ 128) ^ 6, 0),
          (114680 + 1 + 2 * 4780, 2 ^ 128, 17),
          (4780 * (2 ^ 128) ^ 6, (2 ^ 128) ^ 7, 13),
          ((2 ^ 128 * 4780) ^ 3 * (2 ^ 12 - 1) ^ 5 / (114680 + 1) ^ 2, (2 ^ 128) ^ 5, 0),
          (114680 + 1 + 2 * 4780, 2 ^ 128, 17),
          (4780 * (2 ^ 128) ^ 5, (2 ^ 128) ^ 6, 13),
          ((2 ^ 128 * 4780) ^ 3 * (2 ^ 11 - 1) ^ 5 / (114680 + 1) ^ 2, (2 ^ 128) ^ 5, 0),
          (114680 + 1 + 2 * 4780, 2 ^ 128, 17),
          (4780 * (2 ^ 128) ^ 5, (2 ^ 128) ^ 6, 13),
          -- The pin points, the 37 queries of the first level, and the batch between the levels.
          (430 ^ 2 * (2 ^ 11 - 1) ^ 2 / 2, (2 ^ 128) ^ 2, 0),
          ((2 ^ 17 - 114680).descFactorial 37, (2 ^ 17).descFactorial 37, 18),
          (430 * (2 ^ 128) ^ 39, (2 ^ 128) ^ 40, 9),
          -- The three folds of the second level.
          ((2 ^ 128 * 430) ^ 3 * (2 ^ 10 - 1) ^ 5 / (61376 + 1) ^ 2, (2 ^ 128) ^ 5, 0),
          (61376 + 1 + 2 * 430, 2 ^ 128, 16),
          (430 * (2 ^ 128) ^ 5, (2 ^ 128) ^ 6, 9),
          ((2 ^ 128 * 430) ^ 3 * (2 ^ 9 - 1) ^ 5 / (61376 + 1) ^ 2, (2 ^ 128) ^ 5, 0),
          (61376 + 1 + 2 * 430, 2 ^ 128, 16),
          (430 * (2 ^ 128) ^ 5, (2 ^ 128) ^ 6, 9),
          ((2 ^ 128 * 430) ^ 3 * (2 ^ 8 - 1) ^ 5 / (61376 + 1) ^ 2, (2 ^ 128) ^ 5, 0),
          (61376 + 1 + 2 * 430, 2 ^ 128, 16),
          (430 * (2 ^ 128) ^ 5, (2 ^ 128) ^ 6, 9),
          -- The 28 queries of the second level.
          ((2 ^ 16 - 61376).descFactorial 28, (2 ^ 16).descFactorial 28, 18) ] := by
  decide +kernel

/-- **The terms of the rounds at the Recovery key's policy**, each at most `1 / 2 ^ k` for the
`k` at its place: 128 for a batch and for a fold's challenge, 129 for the queries of a level,
and 192 or more for sampled points. -/
theorem round_errors :
    ∀ entry ∈ (rounds policy).zip
        [202, 128, 296, 128, 128, 302, 128, 128, 192, 128, 128, 197, 128, 128, 217, 129, 128,
          211, 128, 128, 216, 128, 128, 221, 128, 128, 129],
      (roundTerm policy entry.1).error ≤ 1 / 2 ^ entry.2 := by
  have hall : ∀ entry ∈ (rounds policy).zip
      [202, 128, 296, 128, 128, 302, 128, 128, 192, 128, 128, 197, 128, 128, 217, 129, 128,
        211, 128, 128, 216, 128, 128, 221, 128, 128, 129],
      (roundTerm policy entry.1).space ≠ 0
        ∧ (roundTerm policy entry.1).set * 2 ^ entry.2
          ≤ 1 * (roundTerm policy entry.1).denominator := by
    decide +kernel
  intro entry hentry
  have hle := Term.error_le (t := roundTerm policy entry.1) (a := 1) (k := entry.2)
    (hall entry hentry).1 (hall entry hentry).2
  rwa [Nat.cast_one] at hle

/-- **The terms of the batches**: `4780 / 2 ^ 141` for the first batch and the batch of each
fold of the first level, and `430 / 2 ^ 137` for the batch between the levels and the batch of
each fold of the second. The list bound is over `2 ^ 128`, and the work is 13 and 9 bits. -/
theorem error_batches :
    (roundTerm policy .batch).error = 4780 / 2 ^ 141
      ∧ (∀ index < 4, (roundTerm policy (.fold .first index .batch)).error = 4780 / 2 ^ 141)
      ∧ (roundTerm policy .join).error = 430 / 2 ^ 137
      ∧ ∀ index < 3, (roundTerm policy (.fold .second index .batch)).error = 430 / 2 ^ 137 := by
  have hall : (∀ round ∈ Round.batch :: (List.range 4).map (Round.fold .first · .batch),
        (roundTerm policy round).space ≠ 0
          ∧ (roundTerm policy round).set * 2 ^ 141 = 4780 * (roundTerm policy round).denominator)
      ∧ ∀ round ∈ Round.join :: (List.range 3).map (Round.fold .second · .batch),
        (roundTerm policy round).space ≠ 0
          ∧ (roundTerm policy round).set * 2 ^ 137
            = 430 * (roundTerm policy round).denominator := by
    decide +kernel
  have hfirst : ∀ round ∈ Round.batch :: (List.range 4).map (Round.fold .first · .batch),
      (roundTerm policy round).error = 4780 / 2 ^ 141 := fun round hround =>
    Term.error_eq (t := roundTerm policy round) (a := 4780) (k := 141) (hall.1 round hround).1
      (hall.1 round hround).2
  have hsecond : ∀ round ∈ Round.join :: (List.range 3).map (Round.fold .second · .batch),
      (roundTerm policy round).error = 430 / 2 ^ 137 := fun round hround =>
    Term.error_eq (t := roundTerm policy round) (a := 430) (k := 137) (hall.2 round hround).1
      (hall.2 round hround).2
  refine ⟨hfirst _ List.mem_cons_self, fun index hindex => ?_, hsecond _ List.mem_cons_self,
    fun index hindex => ?_⟩
  · exact hfirst _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨index, List.mem_range.mpr hindex, rfl⟩))
  · exact hsecond _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨index, List.mem_range.mpr hindex, rfl⟩))

/-- **The terms of the folds' challenges**: `124241 / 2 ^ 145` at the first level and
`62237 / 2 ^ 144` at the second. The sets have `b + 1 + 2 * L` elements, which is 124,241 and
62,237, and the work is 17 and 16 bits. -/
theorem error_challenges (index : ℕ) :
    (roundTerm policy (.fold .first index .challenge)).error = 124241 / 2 ^ 145
      ∧ (roundTerm policy (.fold .second index .challenge)).error = 62237 / 2 ^ 144 := by
  have h : ((roundTerm policy (.fold .first 0 .challenge)).space ≠ 0
        ∧ (roundTerm policy (.fold .first 0 .challenge)).set * 2 ^ 145
          = 124241 * (roundTerm policy (.fold .first 0 .challenge)).denominator)
      ∧ (roundTerm policy (.fold .second 0 .challenge)).space ≠ 0
        ∧ (roundTerm policy (.fold .second 0 .challenge)).set * 2 ^ 144
          = 62237 * (roundTerm policy (.fold .second 0 .challenge)).denominator := by
    decide +kernel
  exact ⟨Term.error_eq (t := roundTerm policy (.fold .first 0 .challenge)) (a := 124241)
      (k := 145) h.1.1 h.1.2,
    Term.error_eq (t := roundTerm policy (.fold .second 0 .challenge)) (a := 62237) (k := 144)
      h.2.1 h.2.2⟩

/-- **The round with the largest term**: every round of the opening has `62237 / 2 ^ 144` at
most, which is the term of the challenge of a fold of the second level
(`error_challenges`). -/
theorem round_error_le {round : Round} (h : round ∈ rounds policy) :
    (roundTerm policy round).error ≤ 62237 / 2 ^ 144 := by
  have hall : ∀ round ∈ rounds policy, (roundTerm policy round).space ≠ 0
      ∧ (roundTerm policy round).set * 2 ^ 144 ≤ 62237 * (roundTerm policy round).denominator := by
    decide +kernel
  exact Term.error_le (t := roundTerm policy round) (a := 62237) (k := 144) (hall round h).1
    (hall round h).2

/-- **The opening with no proof of work**: the errors of its 27 rounds would sum to between
`1 / 2 ^ 109` and `1 / 2 ^ 108`. -/
theorem totalError_between :
    1 / 2 ^ 109 < totalError policy ∧ totalError policy ≤ 1 / 2 ^ 108 := by
  have h : Class.Proper (openingUnworked policy)
      ∧ 1 * (Class.quotient (openingUnworked policy)).2
        < (Class.quotient (openingUnworked policy)).1 * 2 ^ 109
      ∧ (Class.quotient (openingUnworked policy)).1 * 2 ^ 108
        ≤ 1 * (Class.quotient (openingUnworked policy)).2 := by
    decide +kernel
  have hlow := Class.lt_sumError (classes := openingUnworked policy) (a := 1) (k := 109) h.1 h.2.1
  have hhigh := Class.sumError_le (classes := openingUnworked policy) (a := 1) (k := 108) h.1 h.2.2
  rw [Nat.cast_one] at hlow hhigh
  rw [totalError_eq policy]
  exact ⟨hlow, hhigh⟩

end Recovery

end PQZcash.Hinoki.Composition

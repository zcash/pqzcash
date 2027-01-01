module

public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.Soundness.Bound.Opening

@[expose] public section

/-!
# A concrete bound at the Recovery key's parameters

The composition bounds the verifier's soundness error by a formula
(`PQZcash/Hinoki/Soundness/Composition.lean`): for a budget of the adversary and the verifier
together,

    epsilon budget terms pairs = budget * (sum of the terms) + pairs * C(budget, 2) / 2 ^ 256.

`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean` gives the terms and the pair events
of Hinoki's verifier as a function of a key. This file evaluates the formula at the numbers of
the Recovery key, `Recovery.counts`.

## What the level is a bound on

The formula charges every unit of the budget with the sum of all the terms. At the Recovery
key's counts the 474 terms sum to at most `1 / 2 ^ 120`, and to more than `1 / 2 ^ 121`
(`Recovery.sum_error_le`, `Recovery.lt_sum_error`). So 120 is the level of the formula's error
for one unit of the budget, and not a choice. It is not the verifier's error: that depends on
the budget.

The budget is not the number of queries. The verifier's budget counts a query to the transcript
oracle three times: it is `(∑ i, q i) + 2 * q .transcript` for `q i` queries to the oracle `i`,
so at most three times the number of the queries. The two more are the queries of the binding
points, which the game of the composition asks first. The classes of the fourth, the fifth and
the sixth stage count only the queries (`Counts.error`), and a query counts for one of the three
stages: a challenge of a stage is sampled in the context of the stage's transcript, which is
not that of the binding points nor that of another stage. Inside the fifth stage a query counts
for one round, one join or the last block of the product tree, which are sampled at different
places of the transcript: the stage charges a query less than 10 units of `1 / 2 ^ 128`
(`Recovery.bitzError_le`), and not the 154 of its sum. The largest of the three stages' charges
is then the fourth stage's sum, `6433 / 2 ^ 136`, a little more than 25 units
(`Recovery.stageError_eq`). The classes of the third stage and of the opening count the budget,
with less than 14 units. So a query costs less than `26 + 3 * 14 = 68` units and the pair
events, which are at most 48 units for a query at `2 ^ 121` queries: the level for a query is
121. It is not 122: with every query to the transcript oracle a query costs more than
`25 + 3 * 13 = 64` units, the 64 that 122 allows.

* `Recovery.query_error_bound_of_pairs`: for every budget up to `2 ^ 120`, the formula is at
  most `budget / 2 ^ 120`, with any number of pair events up to `2 ^ 10` included.
* `Recovery.level_error_bound_of_pairs`: so with a budget of at most `2 ^ q`, for `q` up to 120,
  the formula is at most `1 / 2 ^ (120 - q)`. It is at most `1 / 2 ^ 56` with a budget of
  `2 ^ 64`, and `1 / 2 ^ 40` with a budget of `2 ^ 80`.
* `Recovery.queries_error_bound_of_pairs`: with at most `2 ^ q` queries, for `q` up to 121, and
  a budget of at most three times the queries, the verifier's error is at most
  `1 / 2 ^ (121 - q)`: at most `1 / 2 ^ 57` with `2 ^ 64` queries, and `1 / 2 ^ 41` with
  `2 ^ 80`. `Recovery.error_le_of_pairs` is the error before it is rounded, `116 / 2 ^ 128` for
  a query, and `Recovery.lt_error` says that the level is not 122.
* `Recovery.lt_epsilon`: at a budget of exactly `2 ^ q`, for `q` up to 121, the formula is more
  than `1 / 2 ^ (121 - q)`, whatever the number of pair events.
* `Recovery.terms_eq`: the terms are these for every key whose counts are these,
  `Counts.ofKey? key = some Recovery.counts`. A key has them if it passes `Recovery.hasCounts`
  (`PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean`): the comparison with the Recovery key's
  numbers that the key check runs on the key.
* `Recovery.verify_soundness_prob_le_of_check`
  (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`) is the bound as a probability for Hinoki's
  verifier, with a budget of at most `2 ^ bits`: at most `1 / 2 ^ (120 - bits)`.
  `Recovery.verify_soundness_prob_le_of_queries` is the bound for the number of queries: with at
  most `2 ^ bits` queries in all, for `bits` up to 121, the chance is at most
  `1 / 2 ^ (121 - bits)`.

## Where the level comes from

`PQZcash/Hinoki/Soundness/Bound/Recovery.lean` has the counts and the sum stage by stage, and
`PQZcash/Hinoki/Soundness/Bound/Opening.lean` the rounds of the opening and the list bounds of
the Johnson analysis in them. In units of `1 / 2 ^ 128`, the sum is about 217.5: 154 of the
fifth stage, 25.1 of the fourth, 13.1 of the binary circuit, 11.5 of the ring switch and 13.8
of the opening. The third stage's challenges are of the Pallas base field and add
`1 / 2 ^ 118` of a unit at most.

The largest single term is `1 / 2 ^ 128`, of a mix of the fp64 bit sumcheck. The sum is
between 217 and 218 times that (`Recovery.sum_error_between_largest`), so the sum over the 474
terms costs 8 bits. With a budget of `2 ^ 64` the largest term alone would give `1 / 2 ^ 64`,
and the formula gives between `1 / 2 ^ 57` and `1 / 2 ^ 56`.

## What the bound is, and what it assumes

The bound is the value of the formula. That the verifier's soundness error is at most the
formula is the composition's theorem for the verifier, `verify_soundness_tied_prob_le`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`), from the hypotheses that it
names, none of them about a challenge. `Recovery.verify_soundness_prob_le_of_check` puts it
together with the level.

The terms are what the lemmas of the stages bound. For the opening's rounds, the sets are no
larger than `Beep.Round.setSize`, which is proved for every policy of a key
(`Beep.Analysis.roundByRound_of_policy?`).

## What the terms leave out

* `pairs` counts 8 pair events. The ties of the fifth stage, of the sixth and of the opening
  add one each. Up to `2 ^ 10` of them cost less than one term
  (`Recovery.query_error_bound_of_pairs`).
* The terms of the third stage count no proof of work, though the verifier asks for one in
  front of its challenges (`Pallas.grind`). They are of the Pallas base field, and sum to
  `1 / 2 ^ 246` at most without it (`Recovery.sum_pallas`).
* A round of the fp64 bit sumcheck is charged once for each of the three samples that its
  challenge may take, behind its 10 bits of work: `6 / 2 ^ 138`, and not `2 / 2 ^ 138`.

## What is proved, and what is not

The inequalities above, which are about rational numbers, and that a key which passes
`Recovery.hasCounts` has the counts. That the Recovery key passes is a run of a program and not
a theorem: the key is too large to commit, and the key check
(`PQZcash/Hinoki/Fixtures/KeyCheck.lean`) runs the comparison on it. `Key.testRecoveryKey` has
no counts, as the bytes of its binary circuit are empty. Nothing in this file is a probability.
-/

namespace PQZcash.Hinoki.Composition

open scoped ENNReal NNRat

/-- The rational bound `1 / 2 ^ n`, as a probability, is `1 / 2 ^ n`. -/
theorem bound_one_div_two_pow (n : ℕ) : bound (1 / 2 ^ n) = 1 / 2 ^ n := by
  have h := bound_div_natCast 1 (b := 2 ^ n) (by positivity)
  simpa using h

namespace Recovery

/-! ## The formula at the counts -/

/-- **The error for a unit of the budget, with any pair events up to `2 ^ 10`**: for every
budget up to `2 ^ 120`, the formula is at most `budget / 2 ^ 120`, the pair events included.
The ties of the stages add events to the 8 of `pairs`, which is why the number is free. -/
theorem query_error_bound_of_pairs {budget n : ℕ} (hbudget : budget ≤ 2 ^ 120)
    (hn : n ≤ 2 ^ 10) : epsilon budget counts.terms n ≤ budget / 2 ^ 120 := by
  -- The terms: less than `218 / 2 ^ 128` for each unit of the budget.
  have hterms : (budget : ℚ≥0) * (counts.terms.map Term.error).sum ≤ budget * (218 / 2 ^ 128) :=
    mul_le_mul_of_nonneg_left sum_error_between.2.le zero_le
  -- The pair events: `2 / 2 ^ 128` at most for each unit of the budget.
  have hpairs : (n : ℚ≥0) * pairError budget ≤ budget * (2 / 2 ^ 128) := by
    calc (n : ℚ≥0) * pairError budget
        ≤ 2 ^ 10 * ((budget : ℚ≥0) * (2 ^ 120 : ℕ) / (2 * 2 ^ 256)) :=
          mul_le_mul (by exact_mod_cast hn) (pairError_le hbudget) zero_le zero_le
      _ = budget * (2 ^ 10 * 2 ^ 120 / (2 * 2 ^ 256)) := by push_cast; ring
      _ ≤ budget * (2 / 2 ^ 128) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num
  calc epsilon budget counts.terms n
      ≤ budget * (218 / 2 ^ 128) + budget * (2 / 2 ^ 128) := add_le_add hterms hpairs
    _ = budget * (220 / 2 ^ 128) := by rw [← mul_add, ← add_div]; norm_num
    _ ≤ budget * (1 / 2 ^ 120) :=
        mul_le_mul_of_nonneg_left (div_two_pow_add_le (j := 8) 120 (by norm_num)) zero_le
    _ = budget / 2 ^ 120 := (div_eq_mul_one_div _ _).symm

/-- **The level at the Recovery key's counts, with any pair events up to `2 ^ 10`**: with a
budget of at most `2 ^ q`, for `q` up to 120, the formula is at most `1 / 2 ^ (120 - q)`, the
pair events included. -/
theorem level_error_bound_of_pairs {budget q n : ℕ} (hq : q ≤ 120) (hbudget : budget ≤ 2 ^ q)
    (hn : n ≤ 2 ^ 10) : epsilon budget counts.terms n ≤ 1 / 2 ^ (120 - q) := by
  have hcast : (budget : ℚ≥0) ≤ 2 ^ q := by exact_mod_cast hbudget
  have hsplit : (2 : ℚ≥0) ^ 120 = 2 ^ q * 2 ^ (120 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  calc epsilon budget counts.terms n
      ≤ budget / 2 ^ 120 :=
        query_error_bound_of_pairs (hbudget.trans (Nat.pow_le_pow_right (by decide) hq)) hn
    _ ≤ 2 ^ q / 2 ^ 120 := div_le_div_of_nonneg_right hcast zero_le
    _ = 1 / 2 ^ (120 - q) := by rw [hsplit, ← div_div, div_self (by positivity)]

/-- **The verifier's error for a query, with any pair events up to `2 ^ 10`, before it is
rounded**: for at most `2 ^ 121` queries and a budget of at most three times the queries, the
error (`Counts.error`) is at most `116 / 2 ^ 128` for each query. A query counts for one of the
fourth, the fifth and the sixth stage, and the largest of what they charge it is the fourth
stage's sum, less than 26 of those parts (`stageError_eq`). The terms of the third stage and
of the opening count the budget and are less than 14 parts for each unit of it (`sum_thrice`),
so 42 for a query. The pair events are at most 48 parts (`pairError_le`). -/
theorem error_le_of_pairs {queries budget n : ℕ} (hqueries : queries ≤ 2 ^ 121)
    (hbudget : budget ≤ 3 * queries) (hn : n ≤ 2 ^ 10) :
    counts.error queries budget n ≤ queries * (116 / 2 ^ 128) := by
  have hcast : (budget : ℚ≥0) ≤ 3 * queries := by exact_mod_cast hbudget
  have hmax : budget ≤ 2 ^ 123 :=
    hbudget.trans ((Nat.mul_le_mul (by decide : 3 ≤ 4) hqueries).trans (by norm_num))
  have hstage : counts.stageError ≤ 26 / 2 ^ 128 := by
    rw [stageError_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have hown : (queries : ℚ≥0) * counts.stageError ≤ queries * (26 / 2 ^ 128) :=
    mul_le_mul_of_nonneg_left hstage zero_le
  have hrest : (budget : ℚ≥0) * ((Class.terms counts.thrice).map Term.error).sum
      ≤ queries * (42 / 2 ^ 128) := by
    calc (budget : ℚ≥0) * ((Class.terms counts.thrice).map Term.error).sum
        ≤ 3 * queries * (14 / 2 ^ 128) := mul_le_mul hcast sum_thrice.2.le zero_le zero_le
      _ = queries * (42 / 2 ^ 128) := by ring
  have hpairs : (n : ℚ≥0) * pairError budget ≤ queries * (48 / 2 ^ 128) := by
    calc (n : ℚ≥0) * pairError budget
        ≤ 2 ^ 10 * ((budget : ℚ≥0) * (2 ^ 123 : ℕ) / (2 * 2 ^ 256)) :=
          mul_le_mul (by exact_mod_cast hn) (pairError_le hmax) zero_le zero_le
      _ = budget * (2 ^ 10 * 2 ^ 123 / (2 * 2 ^ 256)) := by push_cast; ring
      _ ≤ 3 * queries * (16 / 2 ^ 128) := by
          refine mul_le_mul hcast ?_ zero_le zero_le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num
      _ = queries * (48 / 2 ^ 128) := by ring
  calc counts.error queries budget n
      ≤ queries * (26 / 2 ^ 128) + (queries * (42 / 2 ^ 128) + queries * (48 / 2 ^ 128)) :=
        add_le_add hown (add_le_add hrest hpairs)
    _ = queries * (116 / 2 ^ 128) := by ring

/-- **The level in queries, with any pair events up to `2 ^ 10`**: with at most `2 ^ q`
queries, for `q` up to 121, and a budget of at most three times the queries, the verifier's
error is at most `1 / 2 ^ (121 - q)`. The verifier's budget counts a query to the transcript
three times, so it is at most three times the number of the queries, and only the classes of
the third stage and of the opening, and the pair events, count it. -/
theorem queries_error_bound_of_pairs {queries budget q n : ℕ} (hq : q ≤ 121)
    (hqueries : queries ≤ 2 ^ q) (hbudget : budget ≤ 3 * queries) (hn : n ≤ 2 ^ 10) :
    counts.error queries budget n ≤ 1 / 2 ^ (121 - q) := by
  have hcast : (queries : ℚ≥0) ≤ 2 ^ q := by exact_mod_cast hqueries
  have hsplit : (2 : ℚ≥0) ^ 121 = 2 ^ q * 2 ^ (121 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  calc counts.error queries budget n
      ≤ queries * (116 / 2 ^ 128) :=
        error_le_of_pairs (hqueries.trans (Nat.pow_le_pow_right (by decide) hq)) hbudget hn
    _ ≤ queries * (1 / 2 ^ 121) :=
        mul_le_mul_of_nonneg_left (div_two_pow_add_le (j := 7) 121 (by norm_num)) zero_le
    _ ≤ 2 ^ q * (1 / 2 ^ 121) := mul_le_mul_of_nonneg_right hcast zero_le
    _ = 1 / 2 ^ (121 - q) := by rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]

/-- **The level in queries is the error's**: at exactly `2 ^ q` queries and a budget of three
times as many, for `q` up to 122, the verifier's error is more than `1 / 2 ^ (122 - q)`,
whatever the number of pair events. The budget is three times the queries when every query is
to the transcript oracle. A query then costs the `6433 / 2 ^ 136` of the fourth stage
(`stageError_eq`) and three times more than `13 / 2 ^ 128` (`sum_thrice`), which is more than
the `64 / 2 ^ 128` that 122 allows. -/
theorem lt_error {q : ℕ} (hq : q ≤ 122) (n : ℕ) :
    1 / 2 ^ (122 - q) < counts.error (2 ^ q) (3 * 2 ^ q) n := by
  have hsplit : (2 : ℚ≥0) ^ 122 = 2 ^ q * 2 ^ (122 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  have hlevel : (1 : ℚ≥0) / 2 ^ 122 ≤ 6433 / 2 ^ 136 + 3 * (13 / 2 ^ 128) := by
    rw [← mul_div_assoc, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have hrest : (3 : ℚ≥0) * 2 ^ q * (13 / 2 ^ 128)
      < 3 * 2 ^ q * ((Class.terms counts.thrice).map Term.error).sum :=
    mul_lt_mul_of_pos_left sum_thrice.1 (by positivity)
  calc (1 : ℚ≥0) / 2 ^ (122 - q) = 2 ^ q * (1 / 2 ^ 122) := by
        rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]
    _ ≤ 2 ^ q * (6433 / 2 ^ 136 + 3 * (13 / 2 ^ 128)) :=
        mul_le_mul_of_nonneg_left hlevel zero_le
    _ = 2 ^ q * counts.stageError + 3 * 2 ^ q * (13 / 2 ^ 128) := by
        rw [stageError_eq]
        ring
    _ < 2 ^ q * counts.stageError
          + 3 * 2 ^ q * ((Class.terms counts.thrice).map Term.error).sum :=
        add_lt_add_of_le_of_lt le_rfl hrest
    _ ≤ counts.error (2 ^ q) (3 * 2 ^ q) n := by
        rw [Counts.error, epsilon, ← add_assoc]
        push_cast
        exact le_self_add

/-- **The level is the formula's**: at a budget of exactly `2 ^ q`, for `q` up to 121, the
formula is more than `1 / 2 ^ (121 - q)`, whatever the number of pair events. -/
theorem lt_epsilon {q : ℕ} (hq : q ≤ 121) (n : ℕ) :
    1 / 2 ^ (121 - q) < epsilon (2 ^ q) counts.terms n := by
  have hsplit : (2 : ℚ≥0) ^ 121 = 2 ^ q * 2 ^ (121 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  calc (1 : ℚ≥0) / 2 ^ (121 - q) = 2 ^ q * (1 / 2 ^ 121) := by
        rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]
    _ < 2 ^ q * (counts.terms.map Term.error).sum :=
        mul_lt_mul_of_pos_left lt_sum_error (by positivity)
    _ ≤ epsilon (2 ^ q) counts.terms n := by
        rw [epsilon, Nat.cast_pow, Nat.cast_ofNat]
        exact le_self_add

/-! ## The sum against the largest term -/

/-- **The sum is between 217 and 218 times the largest term**, which is `1 / 2 ^ 128`
(`error_le_of_mem`, `largest_mem`). -/
theorem sum_error_between_largest :
    217 * (1 / 2 ^ 128) < (counts.terms.map Term.error).sum
      ∧ (counts.terms.map Term.error).sum < 218 * (1 / 2 ^ 128) := by
  rw [mul_one_div, mul_one_div]
  exact sum_error_between

/-! ## For every key with these counts -/

/-- A key with the counts of the Recovery key has the terms of those counts. -/
theorem terms_eq {key : Key} (hcounts : Counts.ofKey? key = some counts) :
    terms key = counts.terms := by
  rw [terms, hcounts]
  rfl

end Recovery

end PQZcash.Hinoki.Composition

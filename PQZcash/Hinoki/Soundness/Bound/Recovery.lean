module

public import PQZcash.Hinoki.Soundness.Bound.KeyNumbers
public import PQZcash.Hinoki.Soundness.Bound.Quotient
meta import PQZcash.Hinoki.Soundness.Bound.KeyNumbers
meta import PQZcash.Hinoki.Soundness.Bound.Quotient

@[expose] public section

/-!
# The terms of the verifier's error at the counts of the Recovery key

`Counts` is what the terms of the verifier's error take from a key
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean`). This file gives the counts of the
Recovery key as explicit numbers, `Recovery.counts`, and evaluates the sum of the errors of their
terms: as a whole, and stage by stage. The kernel checks every number, as an inequality of
natural numbers (`PQZcash/Hinoki/Soundness/Bound/Quotient.lean`).

## The counts

| Count | Value |
|---|---|
| equations of the compiled circuit | 26,696, which take 15 rounds |
| rounds and degree of the gate sumcheck | 15 and 5 |
| products left after the gate sumcheck | 12, checked in one batch |
| factors of the terminal products | 17 |
| witness grid | `2 ^ 16` rows and `2 ^ 6` columns, so `2 ^ 22` bits |
| binary circuit | 1,049,872 gates, 777,994 of them with a product, placed apart |
| policy of the opening | `Recovery.policy`, which the key's frame spells |

`Recovery.policy` is in `PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean`, with the same numbers
as plain values.

They give 51 classes, of 474 challenges and blocks of challenges (`Recovery.length_classes`,
`Recovery.stages`). One class is empty here: no product has a sacrifice of its own, as the 12
are checked in one batch.

## The sum

With `F = 2 ^ 128`, the errors of the 474 terms sum to between `217 / F` and `218 / F`
(`Recovery.sum_error_between`). So the sum is at most `1 / 2 ^ 120`, and more than
`1 / 2 ^ 121` (`Recovery.sum_error_le`, `Recovery.lt_sum_error`). Stage by stage:

| Stage | Challenges | Sum of the errors | Statement |
|---|---|---|---|
| 3, the masked Pallas reduction | 41 | at most `1 / 2 ^ 246` | `Recovery.sum_pallas` |
| 4, the fp64 bit sumcheck | 47 | `6433 / 2 ^ 136`, about `25.1 / F` | `Recovery.sum_bitSumcheck` |
| 5, the BitZ reduction | 309 | between `154 / F` and `155 / F` | `Recovery.sum_bitz` |
| 6, the binary circuit | 26 | `841 / 2 ^ 134`, about `13.1 / F` | `Recovery.sum_binary` |
| 6, the ring switch | 24 | `23 / 2 ^ 129`, which is `11.5 / F` | `Recovery.sum_ringSwitch` |
| 7, the opening | 27 | between `13 / F` and `14 / F` | `Recovery.sum_opening` |

So the level rests on the fifth stage, whose 306 challenges of the layers of the product tree
have `1 / 2 ^ 129` each. In the fourth, the 25 mixes have `1 / F` each, and the 22 rounds,
behind their proofs of work of 10 bits, `6 / (2 ^ 10 * F)` each. The third
stage's challenges are of the Pallas base field, where sets of `n` elements have a term of
`n / 2 ^ 254` at most (`Term.error_pallas_le`): they add nothing that the level sees.

That is the sum, which the formula charges each unit of the budget. A query of the game is
charged less: it counts for one of the fourth, the fifth and the sixth stage, and in the fifth
for one round, one join or the last block of the product tree, which are sampled at different
places of the transcript. So the fifth stage charges a query less than `10 / F`
(`Recovery.bitzError_le`), and the largest of the three stages' charges is the fourth stage's
sum (`Recovery.stageError_eq`).

The largest term is `1 / 2 ^ 128`, of a mix of the fp64 bit sumcheck
(`Recovery.error_le_of_mem`, `Recovery.largest_mem`). The formula sums the 474 terms. The sum
is about 218 times that term, which takes the level from 128 to 120.

## Where the counts come from

The numbers are the Recovery key's. `PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean` has them
as plain values, with `Recovery.hasCounts`, a program that compares them with a key. The key
check (`PQZcash/Hinoki/Fixtures/KeyCheck.lean`) runs it on the Recovery key, which is too large
to commit. A key that passes has these counts (`Recovery.ofKey?_eq_of_hasCounts`, through
`Recovery.ofKey?_eq`).

`Key.testRecoveryKey` (`PQZcash/Hinoki/Key.lean`) has the policy, the grid, the rounds, the
degree, the products and the factors of these counts, and a binary circuit with these gates and
products that is placed apart: `#guard` evaluates that when this file is built. It has no counts
of its own (`Counts.ofKey?` is `none`). The bytes of its binary circuit are empty, so the
circuit does not read (`RingSwitch.Circuit.read?`), and its compiled circuit has no equations,
where the Recovery key has 26,696. Only the rounds that the equations take enter the terms
(`Recovery.terms_eq_of_arity`).

## What is proved, and what is not

The numbers above, for `Recovery.counts`, and that a key which passes the check has these
counts. That the Recovery key passes is a run of a program, the key check, and not a theorem.
Nothing here is a probability.
-/

namespace PQZcash.Hinoki.Composition

open scoped NNRat

/-- **The counts of a key, from what the sixth stage takes from it and from its policy.** -/
theorem Counts.ofKey?_eq_some {key : Key} {setup : RingSwitch.Setup} {policy : Beep.Policy}
    (hsetup : key.ringSwitchSetup? = some setup) (hpolicy : key.policy? = some policy) :
    Counts.ofKey? key = some
      { equations := key.relation.equations.size
        gateRounds := key.relation.gateRounds
        gateDegree := key.relation.gateBound
        products := key.relation.pallasLayout.products
        factors := key.relation.gateDegrees.sum
        grid := setup.grid
        binary := setup.circuit.map fun c =>
          { gates := c.gates, products := c.products, placed := c.placement.isSome }
        policy := policy } := by
  rw [Counts.ofKey?, hsetup, hpolicy]
  rfl

namespace Recovery

/-! ## The counts -/

/-- The frame of the Recovery key spells `policy`, for the `2 ^ 15` words of its grid and the
30,231 words of its witness and masks. -/
theorem ofFrame?_eq :
    Beep.Policy.ofFrame? 15 30231 #v[0xcf, 18, 4, 0x76, 3, 0x38] = some policy := by
  decide +kernel

/-- **The counts of the Recovery key.** The module's head says where each number comes from. -/
def counts : Counts where
  equations := 26696
  gateRounds := 15
  gateDegree := 5
  products := 12
  factors := 17
  grid := { logRows := 16, logColumns := 6 }
  binary := some { gates := 1049872, products := 777994, placed := true }
  policy := policy

-- The test key has the policy, the grid, the rounds, the degree, the products and the factors
-- of the counts. The factors are those of its four groups of products, of 2, 3, 4 and 5 forms,
-- and 3 for its point selection.
#guard Key.testRecoveryKey.policy? = some policy
#guard Key.testRecoveryKey.bitz?.map (·.grid) = some counts.grid
#guard Key.testRecoveryKey.relation.gateRounds = counts.gateRounds
  ∧ Key.testRecoveryKey.relation.gateDegree = counts.gateDegree
  ∧ Key.testRecoveryKey.relation.pallasLayout.products = counts.products
#guard Key.testRecoveryKey.relation.gateDegrees = [2, 3, 4, 5, 3]
  ∧ Key.testRecoveryKey.relation.gateDegrees.sum = counts.factors

-- Its binary circuit has the gates and the products of the counts, and is placed apart.
#guard Key.testRecoveryKey.relation.binary.map (fun b =>
    (b.gates, b.products, b.arithmeticBits.isSome))
  = counts.binary.map (fun b => (b.gates, b.products, b.placed))

-- It has no counts of its own: the bytes of its binary circuit are empty, so the sixth stage
-- takes nothing from it, and its compiled circuit has no equations.
#guard (Counts.ofKey? Key.testRecoveryKey).isNone ∧ Key.testRecoveryKey.ringSwitchSetup?.isNone
  ∧ Key.testRecoveryKey.relation.equations.size = 0

/-- **What a key must have for these counts**: the policy, a setup of the sixth stage with the
grid and with a binary circuit of these gates and products that is placed apart, and the five
numbers of its compiled circuit. -/
theorem ofKey?_eq {key : Key} {setup : RingSwitch.Setup} {c : RingSwitch.Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hpolicy : key.policy? = some policy)
    (hgrid : setup.grid = { logRows := 16, logColumns := 6 })
    (hcircuit : setup.circuit = some c) (hgates : c.gates = 1049872)
    (hproducts : c.products = 777994) (hplaced : c.placement.isSome = true)
    (hequations : key.relation.equations.size = 26696)
    (hrounds : key.relation.gateRounds = 15) (hdegree : key.relation.gateBound = 5)
    (hleft : key.relation.pallasLayout.products = 12)
    (hfactors : key.relation.gateDegrees.sum = 17) :
    Counts.ofKey? key = some counts := by
  rw [Counts.ofKey?_eq_some hsetup hpolicy, hgrid, hcircuit, hequations, hrounds, hdegree, hleft,
    hfactors, Option.map_some, hgates, hproducts, hplaced]
  rfl

/-- **A key that passes the check has these counts.** `hasCounts` compares a key with the
numbers that `PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean` gives, which are the numbers of
`counts`. It is a program, which can be run on a key that is too large for a theorem. -/
theorem ofKey?_eq_of_hasCounts {key : Key} (h : hasCounts key = true) :
    Counts.ofKey? key = some counts := by
  unfold hasCounts at h
  cases hsetup : key.ringSwitchSetup? with
  | none => simp [hsetup] at h
  | some setup =>
    cases hcircuit : setup.circuit with
    | none => simp [hsetup, hcircuit] at h
    | some c =>
      simp only [hsetup, hcircuit, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hequations, hrounds⟩, hdegree⟩, hleft⟩, hfactors⟩, hpolicy⟩, hgrid,
        ⟨hgates, hproducts⟩, hplaced⟩ := h
      exact ofKey?_eq hsetup hpolicy hgrid hcircuit hgates hproducts hplaced hequations hrounds
        hdegree hleft hfactors

/-- **Only the rounds of the equations enter the terms**: counts with another number of
equations that takes 15 rounds, from 16,385 to 32,768, have the same terms. -/
theorem terms_eq_of_arity {c : Counts} (hequations : arity c.equations = 15)
    (hrest : { c with equations := 26696 } = counts) : c.terms = counts.terms := by
  have harity : arity counts.equations = 15 := by decide +kernel
  have hrounds : c.gateRounds = counts.gateRounds :=
    (congrArg Counts.gateRounds hrest :)
  have hdegree : c.gateDegree = counts.gateDegree :=
    (congrArg Counts.gateDegree hrest :)
  have hproducts : c.products = counts.products :=
    (congrArg Counts.products hrest :)
  have hfactors : c.factors = counts.factors :=
    (congrArg Counts.factors hrest :)
  have hgrid : c.grid = counts.grid :=
    (congrArg Counts.grid hrest :)
  have hbinary : c.binary = counts.binary :=
    (congrArg Counts.binary hrest :)
  have hpolicy : c.policy = counts.policy :=
    (congrArg Counts.policy hrest :)
  simp only [Counts.terms, Counts.classes, Counts.pallas, Counts.ownSacrifices,
    Counts.batchRounds, Counts.forms, Counts.batched, Counts.bitSumcheck, Counts.bitz,
    Counts.scalars, Counts.ringSwitch, Counts.opening, hequations, harity, hrounds, hdegree,
    hproducts, hfactors, hgrid, hbinary, hpolicy]
  rfl

/-- What the classes take from the counts: the equations take 15 rounds, the grid has `2 ^ 22`
bits, the 12 products are checked in one batch of 4 rounds, with no sacrifice of their own, and
add 31 forms, and the layers of the product tree have 306 challenges that are sampled one by
one. -/
theorem numbers :
    arity counts.equations = 15 ∧ counts.grid.logBits = 22 ∧ counts.batched = true
      ∧ counts.ownSacrifices = 0 ∧ counts.batchRounds = 4 ∧ counts.forms = 31
      ∧ counts.scalars = 306 := by
  decide +kernel

/-- **The classes of the Recovery key**: 51 classes, of 474 challenges and blocks. -/
theorem length_classes : counts.classes.length = 51 ∧ counts.terms.length = 474 := by
  decide +kernel

/-- **The classes, stage by stage**: the classes of each stage, and its challenges and blocks.
The stages are the third, the fourth, the fifth, the binary circuit, the ring switch and the
opening. -/
theorem stages :
    [counts.pallas, counts.bitSumcheck, counts.bitz, counts.binaryClasses, counts.ringSwitch,
        counts.opening].map (fun classes => (classes.length, (Class.terms classes).length))
      = [(8, 41), (2, 47), (4, 309), (7, 26), (3, 24), (27, 27)] := by
  decide +kernel

/-- No term of the classes has the space 0. -/
theorem proper_classes : Class.Proper counts.classes := by decide +kernel

/-! ## The sum of the terms -/

/-- **The sum of the terms at the Recovery key's counts** is between `217 / 2 ^ 128` and
`218 / 2 ^ 128`. -/
theorem sum_error_between :
    217 / 2 ^ 128 < (counts.terms.map Term.error).sum
      ∧ (counts.terms.map Term.error).sum < 218 / 2 ^ 128 := by
  have h : 217 * (Class.quotient counts.classes).2 < (Class.quotient counts.classes).1 * 2 ^ 128
      ∧ (Class.quotient counts.classes).1 * 2 ^ 128 < 218 * (Class.quotient counts.classes).2 := by
    decide +kernel
  exact ⟨Class.lt_sumError (classes := counts.classes) (a := 217) (k := 128) proper_classes h.1,
    Class.sumError_lt (classes := counts.classes) (a := 218) (k := 128) proper_classes h.2⟩

/-- **The level of the sum**: the errors of the terms sum to `1 / 2 ^ 120` at most. -/
theorem sum_error_le : (counts.terms.map Term.error).sum ≤ 1 / 2 ^ 120 :=
  sum_error_between.2.le.trans (div_two_pow_add_le (j := 8) 120 (by norm_num))

/-- **The level is the formula's**: the errors of the terms sum to more than `1 / 2 ^ 121`. -/
theorem lt_sum_error : 1 / 2 ^ 121 < (counts.terms.map Term.error).sum :=
  lt_of_le_of_lt (le_div_two_pow_add (j := 7) 121 (by norm_num)) sum_error_between.1

/-! ## The sum, stage by stage -/

/-- **The third stage**, the masked Pallas reduction: its 41 terms sum to between `1 / 2 ^ 247`
and `1 / 2 ^ 246`. -/
theorem sum_pallas :
    1 / 2 ^ 247 < Class.sumError counts.pallas ∧ Class.sumError counts.pallas ≤ 1 / 2 ^ 246 := by
  have h : Class.Proper counts.pallas
      ∧ 1 * (Class.quotient counts.pallas).2 < (Class.quotient counts.pallas).1 * 2 ^ 247
      ∧ (Class.quotient counts.pallas).1 * 2 ^ 246 ≤ 1 * (Class.quotient counts.pallas).2 := by
    decide +kernel
  have hlow := Class.lt_sumError (classes := counts.pallas) (a := 1) (k := 247) h.1 h.2.1
  have hhigh := Class.sumError_le (classes := counts.pallas) (a := 1) (k := 246) h.1 h.2.2
  rw [Nat.cast_one] at hlow hhigh
  exact ⟨hlow, hhigh⟩

/-- **The fourth stage**, the fp64 bit sumcheck: its 47 terms sum to `6433 / 2 ^ 136`, which
is between `25 / 2 ^ 128` and `26 / 2 ^ 128`. The 25 mixes have `1 / 2 ^ 128` each, and the 22
rounds, behind their proofs of work of 10 bits, `6 / 2 ^ 138` each. -/
theorem sum_bitSumcheck : Class.sumError counts.bitSumcheck = 6433 / 2 ^ 136 := by
  have h : Class.Proper counts.bitSumcheck
      ∧ (Class.quotient counts.bitSumcheck).1 * 2 ^ 136
        = 6433 * (Class.quotient counts.bitSumcheck).2 := by
    decide +kernel
  exact Class.sumError_eq (classes := counts.bitSumcheck) (a := 6433) (k := 136) h.1 h.2

/-- **The fifth stage**, the BitZ reduction: its 309 terms sum to between `154 / 2 ^ 128` and
`155 / 2 ^ 128`. The 306 challenges of the layers have `1 / 2 ^ 129` each. -/
theorem sum_bitz :
    154 / 2 ^ 128 < Class.sumError counts.bitz ∧ Class.sumError counts.bitz < 155 / 2 ^ 128 := by
  have h : Class.Proper counts.bitz
      ∧ 154 * (Class.quotient counts.bitz).2 < (Class.quotient counts.bitz).1 * 2 ^ 128
      ∧ (Class.quotient counts.bitz).1 * 2 ^ 128 < 155 * (Class.quotient counts.bitz).2 := by
    decide +kernel
  exact ⟨Class.lt_sumError (classes := counts.bitz) (a := 154) (k := 128) h.1 h.2.1,
    Class.sumError_lt (classes := counts.bitz) (a := 155) (k := 128) h.1 h.2.2⟩

/-- **The binary circuit**, in the sixth stage: its 26 terms sum to `841 / 2 ^ 134`, which is
between `13 / 2 ^ 128` and `14 / 2 ^ 128`. -/
theorem sum_binary : Class.sumError counts.binaryClasses = 841 / 2 ^ 134 := by
  have h : Class.Proper counts.binaryClasses
      ∧ (Class.quotient counts.binaryClasses).1 * 2 ^ 134
        = 841 * (Class.quotient counts.binaryClasses).2 := by
    decide +kernel
  exact Class.sumError_eq (classes := counts.binaryClasses) (a := 841) (k := 134) h.1 h.2

/-- **The ring switch**, in the sixth stage: its 24 terms sum to `23 / 2 ^ 129`. -/
theorem sum_ringSwitch : Class.sumError counts.ringSwitch = 23 / 2 ^ 129 := by
  have h : Class.Proper counts.ringSwitch
      ∧ (Class.quotient counts.ringSwitch).1 * 2 ^ 129
        = 23 * (Class.quotient counts.ringSwitch).2 := by
    decide +kernel
  exact Class.sumError_eq (classes := counts.ringSwitch) (a := 23) (k := 129) h.1 h.2

/-- **The opening**: the terms of its 27 rounds sum to between `13 / 2 ^ 128` and
`14 / 2 ^ 128`. -/
theorem sum_opening :
    13 / 2 ^ 128 < Class.sumError counts.opening
      ∧ Class.sumError counts.opening < 14 / 2 ^ 128 := by
  have h : Class.Proper counts.opening
      ∧ 13 * (Class.quotient counts.opening).2 < (Class.quotient counts.opening).1 * 2 ^ 128
      ∧ (Class.quotient counts.opening).1 * 2 ^ 128 < 14 * (Class.quotient counts.opening).2 := by
    decide +kernel
  exact ⟨Class.lt_sumError (classes := counts.opening) (a := 13) (k := 128) h.1 h.2.1,
    Class.sumError_lt (classes := counts.opening) (a := 14) (k := 128) h.1 h.2.2⟩

/-- **The classes that count the budget**, with the queries of the binding points: those of
the third stage and of the opening. Their 68 terms sum to between `13 / 2 ^ 128` and
`14 / 2 ^ 128`. -/
theorem sum_thrice :
    13 / 2 ^ 128 < Class.sumError counts.thrice
      ∧ Class.sumError counts.thrice < 14 / 2 ^ 128 := by
  have h : Class.Proper counts.thrice
      ∧ 13 * (Class.quotient counts.thrice).2 < (Class.quotient counts.thrice).1 * 2 ^ 128
      ∧ (Class.quotient counts.thrice).1 * 2 ^ 128 < 14 * (Class.quotient counts.thrice).2 := by
    decide +kernel
  exact ⟨Class.lt_sumError (classes := counts.thrice) (a := 13) (k := 128) h.1 h.2.1,
    Class.sumError_lt (classes := counts.thrice) (a := 14) (k := 128) h.1 h.2.2⟩

/-- **What the fifth stage charges a query**: `Counts.bitzError` is at most `2441 / 2 ^ 136`,
which is less than `10 / 2 ^ 128`. The primes have less than `1 / 2 ^ 136`, the root point and
each of the 17 sacrifice challenges `1 / 2 ^ 129`, and the last block `136 / 2 ^ 136`, which is
more than the `1 / 2 ^ 129` of a round or a join. The 309 terms of the stage sum to more than
`154 / 2 ^ 128` (`sum_bitz`). -/
theorem bitzError_le : counts.bitzError ≤ 2441 / 2 ^ 136 := by
  have hprimes : Term.primes.error ≤ 1 / 2 ^ 136 := by
    have h := Term.error_le (t := Term.primes) (a := 1) (k := 136) (by decide +kernel)
      (by decide +kernel)
    rwa [Nat.cast_one] at h
  have hroot : (Term.block (counts.grid.logColumns + 2)
      (2 * (counts.grid.logColumns + 2))).error ≤ 128 / 2 ^ 136 := by
    have h := Term.error_le (t := Term.block (counts.grid.logColumns + 2)
      (2 * (counts.grid.logColumns + 2))) (a := 128) (k := 136) (by decide +kernel)
      (by decide +kernel)
    exact_mod_cast h
  have hround : (Term.block 1 2).error ≤ 128 / 2 ^ 136 := by
    have h := Term.error_le (t := Term.block 1 2) (a := 128) (k := 136) (by decide +kernel)
      (by decide +kernel)
    exact_mod_cast h
  have hlast : (Term.block (4 * (counts.grid.logRows + 1))
      (2 * (4 * (counts.grid.logRows + 1)))).error ≤ 136 / 2 ^ 136 := by
    have h := Term.error_le (t := Term.block (4 * (counts.grid.logRows + 1))
      (2 * (4 * (counts.grid.logRows + 1)))) (a := 136) (k := 136) (by decide +kernel)
      (by decide +kernel)
    exact_mod_cast h
  have hlayers : ((Bitz.layerRounds counts.grid).length : ℚ≥0) = 17 := by
    have h : (Bitz.layerRounds counts.grid).length = 17 := by decide +kernel
    rw [h]
    norm_num
  have hlarger : (128 : ℚ≥0) / 2 ^ 136 ≤ 136 / 2 ^ 136 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  unfold Counts.bitzError
  rw [hlayers]
  refine (add_le_add (add_le_add (add_le_add hprimes hroot)
    (mul_le_mul_of_nonneg_left hround zero_le)) (max_le (hround.trans hlarger) hlast)).trans_eq ?_
  ring

/-- **The largest of what the three stages charge a query is the fourth stage's sum**:
`Counts.stageError` is `6433 / 2 ^ 136`, a little more than `25 / 2 ^ 128`. The fifth stage
charges a query `2441 / 2 ^ 136` at most (`bitzError_le`), and the sixth the sum of its terms,
`841 / 2 ^ 134 + 23 / 2 ^ 129`, which is `6308 / 2 ^ 136`. -/
theorem stageError_eq : counts.stageError = 6433 / 2 ^ 136 := by
  have hfifth : counts.bitzError ≤ Class.sumError counts.bitSumcheck := by
    refine bitzError_le.trans ?_
    rw [sum_bitSumcheck, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have hsixth : Class.sumError (counts.binaryClasses ++ counts.ringSwitch)
      ≤ Class.sumError counts.bitSumcheck := by
    rw [Class.sumError_append, sum_binary, sum_ringSwitch, sum_bitSumcheck,
      div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  unfold Counts.stageError
  exact (max_eq_left (hsixth.trans (le_max_left _ _))).trans
    ((max_eq_left hfifth).trans sum_bitSumcheck)

/-! ## The largest term -/

/-- **The largest term**: every term has an error of `1 / 2 ^ 128` at most. -/
theorem error_le_of_mem {t : Term} (h : t ∈ counts.terms) : t.error ≤ 1 / 2 ^ 128 := by
  have hall : ∀ c ∈ counts.classes,
      c.term.space ≠ 0 ∧ c.term.set * 2 ^ 128 ≤ 1 * c.term.denominator := by
    decide +kernel
  obtain ⟨c, hc, -, rfl⟩ := Class.mem_terms.mp h
  have hle := Term.error_le (t := c.term) (a := 1) (k := 128) (hall c hc).1 (hall c hc).2
  rwa [Nat.cast_one] at hle

/-- A mix of the fp64 bit sumcheck has the largest term: `1 / 2 ^ 128`. -/
theorem largest_mem :
    Term.bytes16 1 ∈ counts.terms ∧ (Term.bytes16 1).error = 1 / 2 ^ 128 := by
  refine ⟨Class.mem_terms.mpr ⟨⟨25, Term.bytes16 1⟩, ?_, by decide, rfl⟩, ?_⟩
  · show _ ∈ counts.pallas ++ counts.bitSumcheck ++ counts.bitz ++ _ ++ _ ++ _
    simp [Counts.bitSumcheck]
  · have h := Term.error_eq (t := Term.bytes16 1) (a := 1) (k := 128)
      (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 128)) (by decide +kernel)
    rwa [Nat.cast_one] at h

end Recovery

end PQZcash.Hinoki.Composition

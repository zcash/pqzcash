module

public import Mathlib.Data.NNRat.Defs
public import PQZcash.Hinoki.Soundness.Johnson

@[expose] public section

/-!
# The rounds of the BEEP opening, and their errors

The opening samples its challenges in rounds. This file names each challenge of `Beep.exchange`
(`PQZcash/Hinoki/Beep/Opening.lean`), in the order in which the exchange samples it, says which
round of the BEEP paper it is, and gives the error of the round from the numbers of the policy.
An error is a number here, and nothing is proved about it:
`PQZcash/Hinoki/Soundness/Beep.lean` states the hypothesis that the sets of the rounds are no
larger than these numbers say.

The paper is Bloemen–Garreta, [BEEP: IOPPs from List Decoding with Better Elimination of
Pretenders](https://eprint.iacr.org/2026/2930). Its Construction 4.1 is a fold, in three rounds.
Its Construction 4.5 is a level of the opening: the folds, and then the switch to the code of
the next level, in three rounds more. Its Theorem 4.6 gives an error for each of these rounds.

## The rounds

A level has `n` positions, of which `b` are outside its agreement threshold, a list bound of
`L` and `Q` queries: the first level `n₁`, `b₁`, `L₁`, `Q₁`, and the second `n₂`, `b₂`, `L₂`,
`Q₂`. The field has `F = 2 ^ 128` elements. A sampled point at which a message of `2 ^ h`
words is evaluated has the error `e h = (2 ^ h - 1) / F`, which is the error of the paper's
evader of one point (Lemma 2.5): a message that is not zero has the evaluation zero at no more
than `2 ^ h - 1` points. In the order of the exchange:

| `Round` | The challenge | The paper's round | Error |
|---|---|---|---|
| `binding` | 2 points, on `2 ^ h` words | out-of-domain samples, `κ'₁` | `L₁² (e h)² / 2` |
| `batch` | the first batch, 3 elements | batching, `κ'₃` | `L₁ / F` |
| `fold _ i points` | `m` points, to `2 ^ h` words | DEEP sampling, `κ_{j,1}` | see below |
| `fold _ i challenge` | the fold's challenge | fold and sumcheck, `κ_{j,2}` | `(b + 1 + 2 L) / F` |
| `fold _ i batch` | the batch, `m + 1` elements | batching, `κ_{j,3}` | `L / F` |
| `pin` | `m'` points, on `2 ^ h` words | out-of-domain samples, `κ'₁` | `L₂² (e h) ^ m' / 2` |
| `queries first` | the first level's positions | queries, `κ'₂` | `P(n₁ - b₁, Q₁) / P(n₁, Q₁)` |
| `join` | the batch between the levels | batching, `κ'₃` | `L₂ / F` |
| `queries second` | the second level's positions | queries, `κ'₂` | `P(n₂ - b₂, Q₂) / P(n₂, Q₂)` |

The error of the points of a fold is `(F L)³ (e h) ^ m / (b + 1)²`, with the numbers of the
fold's level. `P(n, Q)` is `n (n - 1) … (n - Q + 1)`, the number of ways to sample `Q` distinct
positions among `n`, one after another. The folds of the first level come between `batch` and
`pin`, and those of the second between `join` and `queries second`.

`Round.setSize` and `Round.space` are the two numbers of an error: the most challenges that the
set of the round has, and the number of values of the challenge. `Round.error` is their
quotient, a rational number that evaluates at a policy, and `totalError` is the sum over the
rounds. `Round.work` is the bits of the proof of work that the exchange asks for in front of the
challenge.

## Where the numbers come from

The positions outside the threshold and the list bound of a level are those of
`Johnson.threshold`, for which `PQZcash/Hinoki/Soundness/Johnson.lean` proves the list bound.
The numbers of points and of queries are the policy's (`Beep.security`). The paper's `M` is
the number of elements of the field, as in the Rust (`minimum_fold_sample_bits`). The codes that
the folds of a level go through have the level's list bound, so the paper's `L_j` are all `L`.

## Where the opening is not the paper's construction

* The paper's construction starts from a claim about a committed message. The opening starts
  from three: the packed claim and the two binding evaluations. So `binding` and `batch` come
  first. They are the first and the third round of a switch of codes that has no queries, to
  the code of the first level.
* The paper samples the positions of a level independently, with the error `(1 - b / n) ^ Q`.
  The exchange samples positions until `Q` of them are distinct. Of the `P(n, Q)` ways to
  sample `Q` distinct positions, `P(n - b, Q)` stay among `n - b` positions. The quotient is the
  product of `(n - b - i) / (n - i)` over `i < Q`, which is what the Rust's `distinct_queries`
  counts, and no more than the paper's error.
* After the folds of the second level the prover sends the folded message itself, and no new
  commitment. So the second level ends with its queries, which are checked against that
  message, and has no samples and no batch after them.

## What is here, and what is not

Definitions, and one check. The definitions say what the hypothesis of
`PQZcash/Hinoki/Soundness/Beep.lean` bounds, and they evaluate: `§ The errors at a policy` has
the kernel check, at the two policies of the Rust's tests, that every round has an error of
`2 ^ work / 2 ^ 128` at most, with the bits of work that the policy asks for in front of it.
That the opening has these errors is proved in `PQZcash/Hinoki/Soundness/Beep/Analysis.lean`.
Nothing here is about the chance of a challenge, which belongs to the composition of the stages.
-/

namespace PQZcash.Hinoki.Beep

/-- One of the two levels of the opening. -/
inductive Tier
  /-- The first level, over the committed message. -/
  | first
  /-- The second level, over the message that the first level folds to. -/
  | second
  deriving DecidableEq

/-- The code of a level. -/
def Tier.code (p : Policy) : Tier → Code
  | .first => Johnson.firstCode p
  | .second => Johnson.secondCode p

/-- The explicit Johnson slack of a level, if the key gives one. -/
def Tier.slack (p : Policy) : Tier → Option ℕ
  | .first => Johnson.firstSlack p
  | .second => Johnson.secondSlack p

/-- What a level takes from its code (`Policy.firstSecurity`, `Policy.secondSecurity`). -/
def Tier.security (p : Policy) : Tier → Security
  | .first => p.firstSecurity
  | .second => p.secondSecurity

/-- The base-two logarithm of the number of words of a level's message, before its folds. -/
def Tier.log (p : Policy) : Tier → ℕ
  | .first => p.packedLog
  | .second => p.secondLog

/-- The number of folds of a level: one for each bit of a lane's index. -/
def Tier.folds (p : Policy) : Tier → ℕ
  | .first => p.first.lanesLog
  | .second => p.second.lanesLog

/-- The number of positions of a level's codewords: the paper's `n`. -/
def Tier.positions (p : Policy) (tier : Tier) : ℕ := (tier.code p).positions

/-- The number of positions outside a level's agreement threshold: the paper's `δ n`. -/
def Tier.outside (p : Policy) (tier : Tier) : ℕ :=
  (Johnson.threshold (tier.code p) (tier.slack p)).outside

/-- The list bound of a level: the paper's `L`. -/
def Tier.list (p : Policy) (tier : Tier) : ℕ :=
  (Johnson.threshold (tier.code p) (tier.slack p)).list

/-- The number of positions at which a word of a level's list agrees with a codeword, at
least. -/
def Tier.agreement (p : Policy) (tier : Tier) : ℕ := tier.positions p - tier.outside p

/-- The number of queries of a level: the paper's `Q`. -/
def Tier.queries (p : Policy) (tier : Tier) : ℕ := (tier.security p).queries

/-- The base-two logarithm of the number of words that the fold `index` of a level folds to. -/
def Tier.halfLog (p : Policy) (tier : Tier) (index : ℕ) : ℕ := tier.log p - 1 - index

/-- The number of points that the fold `index` of a level samples: the paper's `m`. -/
def Tier.samples (p : Policy) (tier : Tier) (index : ℕ) : ℕ :=
  (tier.security p).foldSamples (tier.halfLog p index)

/-- The number of points that bind the second level's message: the paper's `m'`. -/
def pinSamples (p : Policy) : ℕ := p.secondSecurity.bindingSamples p.secondLog

/-- The three challenges of a fold (`Beep.fold`), in the order in which it samples them. -/
inductive Part
  /-- The sampled points: the DEEP sampling of the paper's Construction 4.1. -/
  | points
  /-- The challenge of the fold, which is also that of its sumcheck round. -/
  | challenge
  /-- The challenges that batch the evaluations at the points with the claim. -/
  | batch
  deriving DecidableEq

/-- **A challenge of the opening.** The table of the module's head says which round of the
paper each is. -/
inductive Round
  /-- The two binding points of the committed message. The transcript of the witness binding
  gives them before the exchange starts (`Beep.bindingPoints`). -/
  | binding
  /-- The first batch: a challenge for the target and one for each binding evaluation. -/
  | batch
  /-- One of the three challenges of the fold `index` of a level, counted from 0. -/
  | fold (tier : Tier) (index : ℕ) (part : Part)
  /-- The points that bind the second level's message. -/
  | pin
  /-- The positions of a level's queries. -/
  | queries (tier : Tier)
  /-- The batch between the levels: a challenge for the claim, one for each evaluation that
  binds the second level's message, and one for each queried row. -/
  | join
  deriving DecidableEq

/-- The challenges of the folds of a level, in the order of the exchange. -/
def foldRounds (p : Policy) (tier : Tier) : List Round :=
  (List.range (tier.folds p)).flatMap fun index =>
    [.fold tier index .points, .fold tier index .challenge, .fold tier index .batch]

/-- **The challenges of the opening, in the order in which they are sampled**: the binding
points, and then the challenges of `Beep.exchange`. -/
def rounds (p : Policy) : List Round :=
  .binding :: .batch :: foldRounds p .first
    ++ .pin :: .queries .first :: .join :: foldRounds p .second ++ [.queries .second]

/-- The number of field elements of a round's challenge, and 0 for the positions of a level's
queries, which are not field elements. -/
def Round.length (p : Policy) : Round → ℕ
  | .binding => 2
  | .batch => 3
  | .fold tier index .points => tier.samples p index
  | .fold _ _ .challenge => 1
  | .fold tier index .batch => tier.samples p index + 1
  | .pin => pinSamples p
  | .queries _ => 0
  | .join => 1 + pinSamples p + Tier.first.queries p

/-- **The number of values of a round's challenge.** A challenge of field elements has
`2 ^ 128` values for each of its elements. The positions of a level's queries are `Q` distinct
positions of the `n`, sampled one after another, which has `n (n - 1) … (n - Q + 1)` values. -/
def Round.space (p : Policy) : Round → ℕ
  | .queries tier => (tier.positions p).descFactorial (tier.queries p)
  | round => (2 ^ 128) ^ round.length p

/-- **The most challenges that the set of a round has**: the round's error, times the number of
values of the challenge, and rounded down. The module's head has the errors. -/
def Round.setSize (p : Policy) : Round → ℕ
  | .binding => Tier.first.list p ^ 2 * (2 ^ p.packedLog - 1) ^ 2 / 2
  | .batch => Tier.first.list p * (2 ^ 128) ^ 2
  | .fold tier index .points =>
    (2 ^ 128 * tier.list p) ^ 3 * (2 ^ tier.halfLog p index - 1) ^ tier.samples p index
      / (tier.outside p + 1) ^ 2
  | .fold tier _ .challenge => tier.outside p + 1 + 2 * tier.list p
  | .fold tier index .batch => tier.list p * (2 ^ 128) ^ tier.samples p index
  | .pin => Tier.second.list p ^ 2 * (2 ^ p.secondLog - 1) ^ pinSamples p / 2
  | .queries tier => (tier.agreement p).descFactorial (tier.queries p)
  | .join => Tier.second.list p * (2 ^ 128) ^ (pinSamples p + Tier.first.queries p)

/-- **The error of a round**: the most challenges of its set, over the number of values of the
challenge. -/
def Round.error (p : Policy) (round : Round) : ℚ≥0 :=
  (round.setSize p : ℚ≥0) / (round.space p : ℚ≥0)

/-- **The bits of the proof of work in front of a round's challenge**, and 0 where the exchange
asks for none: before sampled points. -/
def Round.work (p : Policy) : Round → ℕ
  | .binding => 0
  | .batch => p.firstSecurity.batchWork
  | .fold _ _ .points => 0
  | .fold tier _ .challenge => (tier.security p).foldWork
  | .fold tier _ .batch => (tier.security p).batchWork
  | .pin => 0
  | .queries _ => p.queryWork
  | .join => p.secondSecurity.batchWork

/-- **The sum of the errors of the opening's rounds.** -/
def totalError (p : Policy) : ℚ≥0 := ((rounds p).map (Round.error p)).sum

/-! ## The errors at a policy

The numbers of an error evaluate in the kernel. A round's error is `2 ^ work / 2 ^ 128` at most
when its set, times `2 ^ (128 - work)`, is no larger than the number of values of its
challenge. That holds of every round at the two policies of the Rust's tests
(`PQZcash/Hinoki/Beep/Policy.lean`). -/

/-- At the policy of the Recovery key but for its number of words, the opening has 27 rounds,
and each has an error of `2 ^ work / 2 ^ 128` at most. -/
example :
    testPolicy.map (fun p => ((rounds p).length, decide (∀ round ∈ rounds p,
      round.setSize p * 2 ^ (128 - round.work p) ≤ round.space p))) = some (27, true) := by
  decide +kernel

/-- At the policy with the default slack it has 30 rounds, and each has such an error. -/
example :
    testDefaultPolicy.map (fun p => ((rounds p).length, decide (∀ round ∈ rounds p,
      round.setSize p * 2 ^ (128 - round.work p) ≤ round.space p))) = some (30, true) := by
  decide +kernel

end PQZcash.Hinoki.Beep

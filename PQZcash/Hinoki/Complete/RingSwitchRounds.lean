module

public import PQZcash.Hinoki.Soundness.RingSwitch.Sumcheck

@[expose] public section

/-!
# The rounds of a sumcheck over the products of two tables, for an honest prover

The sixth stage of Hinoki's verifier has two sumchecks whose rounds are of one kind: the sumcheck
over the products of the binary circuit's gates, and the opening's sumcheck
(`PQZcash/Hinoki/RingSwitch/Claim.lean`). A round is over two tables. The prover sends the
constant and the leading coefficient of the round's polynomial, each masked by a word of the
committed message, and the verifier samples a challenge, at which both tables are folded.

This file has what an honest prover sends in such rounds (`honestRounds`), as a function of the
two tables, of the words of the masks and of the challenges, and the lemma that the two
sumchecks' completeness takes: if the claim before the rounds is the sum of the products of the
tables, then the claim after them is the product of the two tables folded at the challenges. It
is stated for the verifier's two rules for the claim, `claimAfter` with `Packing.masksAfter`
(`claimAfter_honestRounds`), and `binaryRounds` (`eval_binaryRounds_honestRounds`).

The coefficients are those that the Rust's prover computes (`round` in
`halo2_proofs/src/plonk/hinoki/pcs/ring_switch/mod.rs`): the sum of the products of the entries
at the even indices, and the sum of the products of the sums of the two entries of each pair.
This follows the Rust by reading. No message of the Rust's prover is compared with it here.

## What is proved, and what is not

The two lemmas hold for every challenge: nothing here has a chance. Nothing here is about the
transcript, the proofs of work or the bytes of a proof.
-/

namespace PQZcash.Hinoki.Complete.RingSwitch

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-! ## The polynomial of a round -/

/-- **The constant of a round's polynomial**, for two tables of `2 ^ (n + 1)` entries: the sum
of the products of the entries at the even indices, which is the sum of the products of the
tables folded at zero. -/
def low (f h : ℕ → F128) (n : ℕ) : F128 := ∑ j ∈ range (2 ^ n), f (2 * j) * h (2 * j)

/-- **The leading coefficient of a round's polynomial**, for two tables of `2 ^ (n + 1)` entries:
the sum, over the pairs of entries, of the product of the sums of the two entries. -/
def high (f h : ℕ → F128) (n : ℕ) : F128 :=
  ∑ j ∈ range (2 ^ n), (f (2 * j) + f (2 * j + 1)) * (h (2 * j) + h (2 * j + 1))

/-- **The polynomial of a round, at a challenge.** The sum of the products of two tables folded
at `x` is the value at `x` of the polynomial with the constant `low`, the leading coefficient
`high`, and the sum of the products of the tables for its values at 0 and at 1 together. -/
theorem total_fold (f h : ℕ → F128) (n : ℕ) (x : F128) :
    total (fold x f) (fold x h) n
      = low f h n + (total f h (n + 1) + high f h n) * x + high f h n * x ^ 2 := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  have hfolded : total (fold x f) (fold x h) n
      = ∑ j ∈ range (2 ^ n), fold x f j * fold x h j := rfl
  have htotal : total f h (n + 1)
      = ∑ j ∈ range (2 ^ n), (f (2 * j) * h (2 * j) + f (2 * j + 1) * h (2 * j + 1)) := by
    rw [total, pow_succ', sum_range_two_mul]
  rw [hfolded, htotal, low, high, ← sum_add_distrib, sum_mul, sum_mul, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Gates.fold]
  linear_combination (-(x * f (2 * j + 1) * h (2 * j + 1))) * h2

/-! ## The rounds -/

/-- **The rounds of a sumcheck over the products of two tables, as an honest prover sends
them**, for the challenges of `point`. In a round over tables of `2 ^ (n + 1)` entries the
prover sends the constant and the leading coefficient of the round's polynomial (`low`, `high`),
masked by the words `word` and `word + 1` of the masks. The next round is over the tables folded
at the round's challenge, with the next two words. -/
def honestRounds (masks : ℕ → F128) :
    (ℕ → F128) → (ℕ → F128) → ℕ → List F128 → List Bitz.Round
  | _, _, _, [] => []
  | f, h, word, x :: point =>
    { endpoint := low f h point.length + masks word
      high := high f h point.length + masks (word + 1)
      challenge := x } :: honestRounds masks (fold x f) (fold x h) (word + 2) point

/-- The challenges of an honest prover's rounds are the challenges that they were made for. -/
theorem map_challenge_honestRounds (masks : ℕ → F128) (f h : ℕ → F128) (word : ℕ)
    (point : List F128) : (honestRounds masks f h word point).map (·.challenge) = point := by
  induction point generalizing f h word with
  | nil => rfl
  | cons x point ih => rw [honestRounds, List.map_cons, ih]

/-- An honest prover's rounds are as many as the challenges. -/
theorem length_honestRounds (masks : ℕ → F128) (f h : ℕ → F128) (word : ℕ) (point : List F128) :
    (honestRounds masks f h word point).length = point.length := by
  rw [← List.length_map (f := (·.challenge)), map_challenge_honestRounds]

/-- **The rounds of the opening's sumcheck, with an honest prover's messages.** The verifier's
claim and the value of its masks are the claimed sum of the products of two tables. If they are
that sum before the rounds, then after an honest prover's rounds they are the product of the two
tables folded at the challenges, whatever the challenges are. -/
theorem claimAfter_honestRounds (masks : ℕ → F128) (f h : ℕ → F128) (claim value : F128)
    (word : ℕ) (point : List F128) (hclaim : claim + value = total f h point.length) :
    claimAfter (· * ·) claim (honestRounds masks f h word point)
        + masksAfter masks value (honestRounds masks f h word point) word
      = total (foldAll point f) (foldAll point h) 0 := by
  induction point generalizing f h claim value word with
  | nil => exact hclaim
  | cons x point ih =>
    have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
    rw [honestRounds, claimAfter, List.foldl_cons, ← claimAfter, masksAfter, foldAll,
      List.foldl_cons]
    refine ih (fold x f) (fold x h) _ _ _ ?_
    rw [total_fold]
    rw [List.length_cons] at hclaim
    linear_combination x * hclaim + (masks word + x * (x + 1) * masks (word + 1)) * h2

/-- **The rounds of the sumcheck over the products, with an honest prover's messages.** If the
claim before the rounds stands for the sum of the products of two tables, then after an honest
prover's rounds it stands for the product of the two tables folded at the challenges, whatever
the challenges are. -/
theorem eval_binaryRounds_honestRounds (masks : ℕ → F128) (f h : ℕ → F128) (claim : Bitz.Affine)
    (word : ℕ) (point : List F128) (hclaim : claim.eval masks = total f h point.length) :
    (binaryRounds (· * ·) claim (honestRounds masks f h word point) word).eval masks
      = total (foldAll point f) (foldAll point h) 0 := by
  induction point generalizing f h claim word with
  | nil => exact hclaim
  | cons x point ih =>
    have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
    rw [honestRounds, binaryRounds, foldAll, List.foldl_cons]
    refine ih (fold x f) (fold x h) _ _ ?_
    rw [eval_binaryRound_eq, total_fold]
    rw [List.length_cons] at hclaim
    simp only
    linear_combination x * hclaim + (masks word + (x + x ^ 2) * masks (word + 1)) * h2

end PQZcash.Hinoki.Complete.RingSwitch

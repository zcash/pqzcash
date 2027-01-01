module

public import PQZcash.Hinoki.Soundness.RingSwitch.Batch

@[expose] public section

/-!
# The opening's sumcheck

The second part of the sixth stage of Hinoki's verifier starts with a sumcheck (`switch` in
`PQZcash/Hinoki/RingSwitch/Claim.lean`). A round for each bit of an address in the witness grid
turns a claim about the sum of the bits with their weights into a claim about one value: that of
the multilinear extension of the bits at the point of the challenges. This file proves the
soundness of the rounds, for fixed committed bits and masks, in the form that the reductions
share (`PQZcash/Polynomial/Agreement.lean`).

## The claim before the rounds, and after

Before the rounds the claim holds as `Gates.ClaimHolds` says: the bits with the weights that the
claim gives them, and the words of the masks with theirs, sum to the target.

`TerminalHolds` says what holds after them, of what `switch` ends the rounds with (`terminalOf`).
The value of the claim's weights at the point, times the value there of the extension of the
bits, plus the words of the masks with the weights that `pack` gives them (`sumcheckWeights`),
is the claim after the rounds. The value of the extension is the table of the bits folded at the
point (`Gates.sum_eqAt_mul`).

## The weights, as a table

The verifier does not hold the weights of the bits as a table. It takes their value at the point
(`Claim.value`). The rounds are sound only if that is the value of the extension of the table
that `ClaimHolds` sums the bits with. `IsTable` says so, and it holds of every claim of the
stage: of a claim without weights of the binary circuit (`isTable_of_binary_none`), of the claim
of the binary circuit (`isTable_binaryClaim`, which is `Gates.valueAt_eq_sum_weightAt`), and so
of the batch of the two (`isTable_batch`).

## The rounds

The prover sends two fields in a round, each masked by a word of the committed message. So the
claimed sum is the verifier's claim plus a value of the masks. A round takes both by the same
rule (`claimAfter`, `masksAfter`), and the value of the masks after the rounds is linear in the
words, with the weights that `pack` gives them (`wsum_sumcheckWeights`).

The set of a round is that of a round of the sumcheck over the binary circuit's products
(`Gates.roundSet`), of two elements at most (`Gates.card_roundSet_le`). It is given by the two
tables folded at the challenges before, the claim before the round, and the round's two fields
with their masks. `Gates.RoundHit` says that the challenge of some round is in its set.

## What is proved, and what is not

`claim_of_terminal`: if what the sumcheck ends with holds, then *either* the claim that went into
it holds, *or* the challenge of a round is in its set.

That each challenge is sampled after what its set depends on, and the chance that it is in the
set, belong to the composition of the stages.
-/

namespace PQZcash.Hinoki.RingSwitch.Packing

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch.Gates
open Finset

/-! ## The weights of a claim, as a table -/

/-- **The value of a claim's weights at a point is that of the table of the bits' weights**: the
sum, over the bits of the witness grid, of the weight that the claim gives the bit times the
weight of its place, for tables of the rows and of the columns that are as long as the grid's.
`ClaimHolds` sums the bits with that table, and the opening's sumcheck ends at the value. -/
def IsTable (setup : Setup) (claim : Claim) : Prop :=
  ∀ rows columns : Array F128, rows.size = setup.grid.rows → columns.size = setup.grid.columns →
    valueAt setup claim rows columns
      = ∑ address ∈ range (2 ^ setup.grid.logBits),
        weightAt setup claim address * place rows columns address

/-- The value of the weights of a claim without weights of the binary circuit is the value of
its terms. -/
theorem valueAt_of_binary_none (setup : Setup) {claim : Claim} (h : claim.binary = none)
    (rows columns : Array F128) :
    valueAt setup claim rows columns = termsValue claim.terms rows columns := by
  rw [valueAt, value_eq, h]
  exact add_zero _

/-- The grid has a bit for each row and column. -/
theorem two_pow_logBits (setup : Setup) :
    2 ^ setup.grid.logBits = setup.grid.rows * setup.grid.columns := by
  rw [Grid.rows, Grid.columns, Grid.logBits, pow_add]

/-- **The weight that a claim without weights of the binary circuit gives a bit**: for each
term, the weight of the bit's row times the weight of its column. -/
theorem weightAt_of_binary_none (setup : Setup) {claim : Claim} (h : claim.binary = none)
    {address : ℕ} (haddress : address < 2 ^ setup.grid.logBits) :
    weightAt setup claim address
      = (claim.terms.toList.map fun term =>
          term.rows.getD (address % setup.grid.rows) 0
            * term.columns.getD (address / setup.grid.rows) 0).sum := by
  have hrows : 0 < setup.grid.rows := Nat.two_pow_pos _
  rw [two_pow_logBits] at haddress
  rw [weightAt, valueAt_of_binary_none setup h, termsValue]
  refine congrArg List.sum (List.map_congr_left fun term _ => ?_)
  rw [dot_eq_wsum, dot_eq_wsum, wsum_unit (Nat.mod_lt _ hrows),
    wsum_unit (Nat.div_lt_of_lt_mul haddress)]

/-- **The claim of the BitZ reduction holds** exactly if the bits, each with the sum over the
terms of the weight of its row times the weight of its column, and the words of the masks with
their weights, sum to the target. -/
theorem claimHolds_ofArithmetic_iff (setup : Setup) (arithmetic : Bitz.SumClaim)
    (bit mask : ℕ → F128) :
    ClaimHolds setup (Claim.ofArithmetic arithmetic) bit mask
      ↔ ∑ address ∈ range (2 ^ setup.grid.logBits),
            (arithmetic.terms.toList.map fun term =>
              term.rows.getD (address % setup.grid.rows) 0
                * term.columns.getD (address / setup.grid.rows) 0).sum * bit address
          + ∑ word ∈ range arithmetic.maskWeights.size,
            arithmetic.maskWeights.getD word 0 * mask word
        = arithmetic.target := by
  have hbits : ∑ address ∈ range (2 ^ setup.grid.logBits),
        weightAt setup (Claim.ofArithmetic arithmetic) address * bit address
      = ∑ address ∈ range (2 ^ setup.grid.logBits),
        (arithmetic.terms.toList.map fun term =>
          term.rows.getD (address % setup.grid.rows) 0
            * term.columns.getD (address / setup.grid.rows) 0).sum * bit address :=
    sum_congr rfl fun address haddress => by
      rw [weightAt_of_binary_none setup rfl (mem_range.mp haddress)]
      rfl
  rw [ClaimHolds, hbits]
  rfl

/-- A sum over the grid of a product of a term of the rows and a term of the columns is the
product of the two sums. -/
theorem sum_grid_mul (f g : ℕ → F128) (rows columns : ℕ) (hrows : 0 < rows) :
    ∑ address ∈ range (rows * columns), f (address % rows) * g (address / rows)
      = (∑ r ∈ range rows, f r) * ∑ c ∈ range columns, g c := by
  rw [sum_range_mul, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun r hr => sum_congr rfl fun c _ => ?_
  have hr := mem_range.mp hr
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hrows, Nat.div_eq_of_lt hr, add_zero]

/-- A sum of sums over a list, each term times a factor, is the sum over the list of the
sums. -/
theorem sum_list_sum_mul {α : Type} (list : List α) (f : α → ℕ → F128) (g : ℕ → F128) (n : ℕ) :
    ∑ a ∈ range n, (list.map fun t => f t a).sum * g a
      = (list.map fun t => ∑ a ∈ range n, f t a * g a).sum := by
  induction list with
  | nil => simp
  | cons t list ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih]

/-- **The weights of a claim without weights of the binary circuit are a table.** -/
theorem isTable_of_binary_none (setup : Setup) {claim : Claim} (h : claim.binary = none) :
    IsTable setup claim := by
  intro rows columns hrows hcolumns
  have hpos : 0 < setup.grid.rows := Nat.two_pow_pos _
  have hweight : ∀ address ∈ range (2 ^ setup.grid.logBits),
      weightAt setup claim address * place rows columns address
        = (claim.terms.toList.map fun term =>
            term.rows.getD (address % setup.grid.rows) 0
              * term.columns.getD (address / setup.grid.rows) 0).sum
          * place rows columns address :=
    fun address haddress => by rw [weightAt_of_binary_none setup h (mem_range.mp haddress)]
  rw [valueAt_of_binary_none setup h, sum_congr rfl hweight, sum_list_sum_mul, termsValue]
  refine congrArg List.sum (List.map_congr_left fun term _ => ?_)
  -- A term: the sum over the grid is the product of the sum over the rows and that over the
  -- columns.
  have hterm : ∀ address ∈ range (2 ^ setup.grid.logBits),
      term.rows.getD (address % setup.grid.rows) 0
          * term.columns.getD (address / setup.grid.rows) 0 * place rows columns address
        = rows.getD (address % setup.grid.rows) 0 * term.rows.getD (address % setup.grid.rows) 0
          * (columns.getD (address / setup.grid.rows) 0
            * term.columns.getD (address / setup.grid.rows) 0) := by
    intro address _
    simp only [place, hrows]
    ring
  rw [sum_congr rfl hterm, two_pow_logBits,
    sum_grid_mul (fun r => rows.getD r 0 * term.rows.getD r 0)
      (fun c => columns.getD c 0 * term.columns.getD c 0) _ _ hpos,
    dot_eq_wsum, dot_eq_wsum, wsum, wsum, hrows, hcolumns]

/-- **The weights of the batched claim are a table**, if those of the binary claim are. -/
theorem isTable_batch {setup : Setup} {binary : Claim} (h : IsTable setup binary) (beta : F128)
    (arithmetic : Bitz.SumClaim) : IsTable setup (batch (· * ·) beta arithmetic binary) := by
  intro rows columns hrows hcolumns
  rw [valueAt_batch, isTable_of_binary_none setup rfl rows columns hrows hcolumns,
    h rows columns hrows hcolumns, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun address _ => ?_
  rw [weightAt_batch]
  ring

/-- **The weights of the claim of the binary circuit are a table**, for a circuit that
`Circuit.read?` returns, with all its bits in the witness grid (`valueAt_eq_sum_weightAt`). -/
theorem isTable_binaryClaim {setup : Setup} {c : Circuit} (hcircuit : setup.circuit = some c)
    (hc : WellFormed c) (hstop : c.stop ≤ 2 ^ setup.grid.logBits) (gkrWords : ℕ)
    (m : BinaryMessages) (constant : F128) (weights : Array F128) :
    IsTable setup (binaryClaim (· * ·) c gkrWords m constant weights) :=
  fun rows columns _ _ =>
    valueAt_eq_sum_weightAt hcircuit hc hstop gkrWords m constant weights rows columns

/-- The weight of a place under the equality tables of a point in two parts is the weight of its
address at the point. -/
theorem place_eqTable (p q : List F128) (address : ℕ) :
    place (Bitz.eqTable (· * ·) p) (Bitz.eqTable (· * ·) q) address = eqAt (p ++ q) address := by
  rw [place, size_eqTable, getD_eqTable, getD_eqTable, eqAt_append]

/-- **The value of a claim's weights where the rounds end** is the table of the bits' weights
folded at the point, if the weights are a table. -/
theorem valueAt_eqTable {setup : Setup} {claim : Claim} (htable : IsTable setup claim)
    {point : List F128} (hpoint : point.length = setup.grid.logBits) :
    valueAt setup claim (Bitz.eqTable (· * ·) (point.take setup.grid.logRows))
        (Bitz.eqTable (· * ·) (point.drop setup.grid.logRows))
      = foldAll point (weightAt setup claim) 0 := by
  have hrows : (Bitz.eqTable (· * ·) (point.take setup.grid.logRows)).size = setup.grid.rows := by
    rw [size_eqTable, List.length_take, hpoint, Grid.logBits, Grid.rows,
      Nat.min_eq_left (Nat.le_add_right _ _)]
  have hcolumns : (Bitz.eqTable (· * ·) (point.drop setup.grid.logRows)).size
      = setup.grid.columns := by
    rw [size_eqTable, List.length_drop, hpoint, Grid.logBits, Grid.columns,
      Nat.add_sub_cancel_left]
  rw [htable _ _ hrows hcolumns, ← sum_eqAt_mul, hpoint]
  refine sum_congr rfl fun address _ => ?_
  rw [place_eqTable, List.take_append_drop, mul_comm]

/-! ## The rounds -/

/-- **The value of the masks' part of the claim after the rounds**, from its value before them:
a round takes it as it takes the claim (`claimAfter`), with the two words of the round's masks,
at `word` and `word + 1`, for the round's two fields. -/
def masksAfter (masks : ℕ → F128) : F128 → List Bitz.Round → ℕ → F128
  | value, [], _ => value
  | value, round :: rounds, word =>
    masksAfter masks
      (masks word + round.challenge * (value + (round.challenge + 1) * masks (word + 1)))
      rounds (word + 2)

/-- **The rounds of the opening's sumcheck.** The verifier's claim and the value of its masks
are the claimed sum of the products of two tables. If after the rounds they are the product of
the two tables folded at the challenges, then *either* they were the sum of the products before
the rounds, *or* the challenge of a round is in its set (`RoundHit`). -/
theorem claim_of_claimAfter (masks : ℕ → F128) (f h : ℕ → F128) (claim value : F128)
    (rounds : List Bitz.Round) (word : ℕ)
    (hend : claimAfter (· * ·) claim rounds + masksAfter masks value rounds word
      = total (foldAll (rounds.map (·.challenge)) f) (foldAll (rounds.map (·.challenge)) h) 0) :
    claim + value = total f h rounds.length
      ∨ RoundHit masks f h (claim + value) rounds word := by
  induction rounds generalizing f h claim value word with
  | nil => exact Or.inl hend
  | cons round rounds ih =>
    rw [claimAfter, List.foldl_cons, ← claimAfter, masksAfter, List.map_cons, foldAll,
      List.foldl_cons] at hend
    rw [RoundHit]
    -- The claim and the masks after the round are the value at the challenge of the polynomial
    -- that the round's two fields, with their masks, give for the claim before it.
    have hround : round.endpoint
          + round.challenge * (claim + (round.challenge + 1) * round.high)
          + (masks word + round.challenge * (value + (round.challenge + 1) * masks (word + 1)))
        = round.endpoint + masks word
          + (claim + value + (round.high + masks (word + 1))) * round.challenge
          + (round.high + masks (word + 1)) * round.challenge ^ 2 := by
      ring
    rcases ih (fold round.challenge f) (fold round.challenge h) _ _ _ hend with hnext | hhit
    · rw [hround] at hnext
      by_cases hv : claim + value = total f h (rounds.length + 1)
      · exact Or.inl hv
      · refine Or.inr (Or.inl ?_)
        rw [roundSet, mem_filter]
        exact ⟨mem_univ _, hv, hnext⟩
    · rw [hround] at hhit
      exact Or.inr (Or.inr hhit)

/-- **The value of the masks after the rounds is linear in the words of the masks**: the value
before the rounds times the product of the challenges, plus the words of the rounds' masks with
the weights of `sumcheckMaskWeights`. -/
theorem masksAfter_eq (masks : ℕ → F128) (value : F128) (rounds : List Bitz.Round) (word : ℕ) :
    masksAfter masks value rounds word
      = (rounds.map (·.challenge)).prod * value
        + ∑ j ∈ range (2 * rounds.length),
          (sumcheckMaskWeights (· * ·) (rounds.map (·.challenge))).getD j 0 * masks (word + j) := by
  induction rounds generalizing value word with
  | nil => simp [masksAfter]
  | cons round rounds ih =>
    have hshift : ∀ j ∈ range (2 * rounds.length),
        (sumcheckMaskWeights (· * ·) (rounds.map (·.challenge))).getD j 0
            * masks (word + (j + 1 + 1))
          = (sumcheckMaskWeights (· * ·) (rounds.map (·.challenge))).getD j 0
            * masks (word + 2 + j) :=
      fun j _ => by rw [show word + (j + 1 + 1) = word + 2 + j by omega]
    rw [masksAfter, ih, List.map_cons, sumcheckMaskWeights_cons, List.prod_cons, List.length_cons,
      Nat.mul_succ, sum_range_succ', sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    rw [sum_congr rfl hshift]
    ring

/-! ## What the sumcheck ends with -/

/-- **The weights of the masks after the opening's sumcheck**, as `pack` has them: the masks
before the sumcheck have their weights times the product of the challenges, and the masks of the
rounds follow, with the weights of `sumcheckMaskWeights`. -/
def sumcheckWeights (maskWeights : Array F128) (point : List F128) : Array F128 :=
  maskWeights.map (· * point.foldl (· * ·) 1) ++ (sumcheckMaskWeights (· * ·) point).toArray

/-- **What the opening's sumcheck ends with holds of the committed message**: the value of the
claim's weights at the point, times the value there of the multilinear extension of the bits,
plus the words of the masks with the weights of `sumcheckWeights`, is the claim after the
rounds. The extension's value is the table of the bits folded at the point (`sum_eqAt_mul`). -/
def TerminalHolds (maskWeights : Array F128) (terminal : Terminal) (bit mask : ℕ → F128) : Prop :=
  terminal.weight * foldAll terminal.point bit 0
      + wsum (sumcheckWeights maskWeights terminal.point) mask
    = terminal.target

/-- **What the opening's sumcheck ends with**, as the second part of the stage computes it
(`switch`) from the claim that goes into the sumcheck and the rounds: the challenges, the claim
after the rounds, and the value of the claim's weights at the challenges. -/
def terminalOf (setup : Setup) (claim : Claim) (rounds : List Bitz.Round) : Terminal where
  point := rounds.map (·.challenge)
  target := claimAfter (· * ·) claim.target rounds
  weight :=
    valueAt setup claim
      (Bitz.eqTable (· * ·) ((rounds.map (·.challenge)).take setup.grid.logRows))
      (Bitz.eqTable (· * ·) ((rounds.map (·.challenge)).drop setup.grid.logRows))

/-- The words of the masks with the weights after the sumcheck are the value of the masks after
the rounds. -/
theorem wsum_sumcheckWeights (maskWeights : Array F128) (mask : ℕ → F128)
    (rounds : List Bitz.Round) :
    wsum (sumcheckWeights maskWeights (rounds.map (·.challenge))) mask
      = masksAfter mask (wsum maskWeights mask) rounds maskWeights.size := by
  have hrounds : wsum (sumcheckMaskWeights (· * ·) (rounds.map (·.challenge))).toArray
        (fun k => mask (maskWeights.size + k))
      = ∑ j ∈ range (2 * rounds.length),
        (sumcheckMaskWeights (· * ·) (rounds.map (·.challenge))).getD j 0
          * mask (maskWeights.size + j) := by
    rw [wsum, List.size_toArray, length_sumcheckMaskWeights, List.length_map]
    exact sum_congr rfl fun j _ => by rw [getD_toArray]
  rw [sumcheckWeights, wsum_append, wsum_map_mul, Array.size_map, hrounds, masksAfter_eq,
    ← List.prod_eq_foldl]

/-- **The opening's sumcheck.** Fix the committed bits and masks, and a claim whose weights are
a table (`IsTable`). If what the sumcheck ends with holds of them, then *either* the claim that
went into the sumcheck holds, *or* the challenge of a round is in its set (`RoundHit`), which
has two elements at most (`card_roundSet_le`).

The rounds are over the table of the bits' weights and the table of the bits. The claimed sum is
the claim's target plus the words of its masks, and the two masks of a round are the next two
words after those of the claim. -/
theorem claim_of_terminal {setup : Setup} {claim : Claim} {bit mask : ℕ → F128}
    {rounds : List Bitz.Round} (hlength : rounds.length = setup.grid.logBits)
    (htable : IsTable setup claim)
    (hterminal : TerminalHolds claim.maskWeights (terminalOf setup claim rounds) bit mask) :
    ClaimHolds setup claim bit mask
      ∨ RoundHit mask (weightAt setup claim) bit (claim.target + wsum claim.maskWeights mask)
        rounds claim.maskWeights.size := by
  have hpoint : (rounds.map (·.challenge)).length = setup.grid.logBits := by
    rw [List.length_map, hlength]
  have hend : claimAfter (· * ·) claim.target rounds
        + masksAfter mask (wsum claim.maskWeights mask) rounds claim.maskWeights.size
      = total (foldAll (rounds.map (·.challenge)) (weightAt setup claim))
        (foldAll (rounds.map (·.challenge)) bit) 0 := by
    have hweight : (terminalOf setup claim rounds).weight
        = foldAll (rounds.map (·.challenge)) (weightAt setup claim) 0 :=
      valueAt_eqTable htable hpoint
    have hat : (terminalOf setup claim rounds).point = rounds.map (·.challenge) := rfl
    have htarget : (terminalOf setup claim rounds).target
        = claimAfter (· * ·) claim.target rounds := rfl
    rw [TerminalHolds, hweight, hat, htarget, wsum_sumcheckWeights] at hterminal
    rw [total, pow_zero, sum_range_one]
    exact (CharTwo.add_eq_iff_eq_add.mp hterminal).symm
  rcases claim_of_claimAfter mask _ _ _ _ rounds _ hend with hclaim | hhit
  · refine Or.inl ?_
    rw [hlength] at hclaim
    exact (CharTwo.add_eq_iff_eq_add.mp hclaim).symm
  · exact Or.inr hhit

end PQZcash.Hinoki.RingSwitch.Packing

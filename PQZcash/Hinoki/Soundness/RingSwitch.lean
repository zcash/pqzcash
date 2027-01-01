module

public import PQZcash.Hinoki.Soundness.RingSwitch.Packing

@[expose] public section

/-!
# The soundness of the ring switch and the trace packing

The sixth stage of Hinoki's verifier (`PQZcash/Hinoki/RingSwitch/Claim.lean`) takes the claim of
the BitZ reduction, a sum of the bits of the witness with weights, and leaves the packed claim:
one sum of the words of the committed message with weights, which BEEP opens. This file is
about the soundness of the stage, for a fixed committed message, in the form that the
reductions share (`PQZcash/Polynomial/Agreement.lean`): if the packed claim holds of the
message, then *either* the claims that the stage took hold of the message, *or* a challenge of
the stage is in a set that what goes through the transcript before the challenge fixes. It
names the three steps, and has the first two as one lemma.

## The committed message

The message is a list of words of the field of 128 bits. `bitsOf` gives the bits of the witness
in its first words, and `masksOf` the masks, which are the words after them
(`PQZcash/Hinoki/Soundness/RingSwitch/Packing.lean`).

* `Gates.ClaimHolds` says that a claim of the stage holds of the bits and the masks: the bits
  with the weights that the claim gives them, and the masks with theirs, sum to the target. It
  is said of the claim of the BitZ reduction (`claimHolds_ofArithmetic_iff` has its weights), of
  the claim of the binary circuit, and of the batch of the two.
* `TerminalHolds` says that what the opening's sumcheck ended with holds: a claim about the
  value at a point of the multilinear extension of the bits.
* `PackedHolds` says that the packed claim holds of the message: the sum of the weights times
  the words is the target.

## The three steps

From the packed claim back to the claims that the stage took:

1. **The trace packing** (`terminal_of_packed`). If the packed claim holds, then what the
   opening's sumcheck ended with holds, or one of the 128 batch weights is in its `weightSet`,
   or the last scalar is in its `scalarSet`. Each of these sets has one element at most.
2. **The opening's sumcheck** (`claim_of_terminal`). If what the sumcheck ended with holds, then
   the batched claim holds, or the challenge of a round is in its `Gates.roundSet`, of two
   elements at most. There is a round for each bit of an address in the witness grid.
3. **The batch** (`claims_of_batch`). If the batched claim holds, then the claim of the BitZ
   reduction and the claim of the binary circuit hold, or the scalar of the batch is in its
   `batchSet`, of one element at most. Without a binary circuit there is no batch.

## What is proved, and what is not

`claim_of_packed` is the first two steps together, for a setup that fits (`Fits`). If the packed
claim holds of the message, then *either* the claim that went into the opening's sumcheck holds
of the bits and the masks of the message, *or* a challenge of the sumcheck or of the trace
packing is in its set (`SwitchHit`). What the stage takes from a key fits
(`fits_of_ringSwitchSetup?`). The three steps are joined into one lemma of the stage in
`PQZcash/Hinoki/Soundness/Join/RingSwitch.lean` (`RingSwitch.Join.claims_of_ran`). The claim of the
binary circuit is said to hold as `Gates.gates_of_binaryClaim` takes it.

`claim_of_packed` takes `IsDual` of the dual basis as a hypothesis. That the dual basis which
the verifier computes is dual is proved in `PQZcash/Hinoki/Soundness/RingSwitch/Dual.lean`.

`claim_of_packed` is about rounds of which what the sumcheck ended with is `terminalOf`. That
these went through the transcript is not said here. That each challenge is sampled after what
its set depends on, and the chance that it is in the set, belong to the composition of the
stages.
-/

namespace PQZcash.Hinoki.RingSwitch.Packing

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch.Gates
open Finset

/-! ## The grid of a key -/

/-- A layout that the widening of a valid grid returns is on a valid grid. -/
theorem valid_of_widen {witnessBits : ℕ} {pallas : PallasLayout} {columnBits : ℕ}
    {arithmeticBits : Option ℕ} {fuel : ℕ} {grid : Grid} {layout : BitzLayout}
    (hgrid : grid.valid = true)
    (h : BitzLayout.widen witnessBits pallas columnBits arithmeticBits fuel grid = some layout) :
    layout.grid.valid = true := by
  induction fuel generalizing grid with
  | zero => exact absurd h (by simp [BitzLayout.widen])
  | succ fuel ih =>
    rw [BitzLayout.widen] at h
    dsimp only at h
    split at h
    · rw [Option.some.injEq] at h
      rw [← h]
      exact hgrid
    · split at h
      · rename_i hwider
        exact ih hwider h
      · exact absurd h (by simp)

/-- The layout of a key is on a valid grid. -/
theorem valid_of_bitz? {key : Key} {layout : BitzLayout} (h : key.bitz? = some layout) :
    layout.grid.valid = true := by
  unfold Key.bitz? at h
  dsimp only at h
  split at h
  · obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨grid, hfirst, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    have hgrid : grid.valid = true := by
      unfold Key.firstGrid? at hfirst
      dsimp only at hfirst
      split at hfirst
      · rename_i hvalid
        rw [Option.some.injEq] at hfirst
        rw [← hfirst]
        exact hvalid.2
      · exact absurd hfirst (by simp)
    exact valid_of_widen hgrid h
  · exact absurd h (by simp)

/-- **What the trace packing takes of the grid and the witness.** The trace packing is sound for
a setup of which this holds, and it holds of what the stage takes from a key
(`fits_of_ringSwitchSetup?`). -/
structure Fits (setup : Setup) : Prop where
  /-- An address in the grid has seven bits at least: those of a bit's place in its word. -/
  logBits : 7 ≤ setup.grid.logBits
  /-- The words that hold the witness are within the words of the grid. -/
  witnessWords : setup.masks.witnessWords ≤ 2 ^ (setup.grid.logBits - 7)

/-- **What the stage takes from a key fits**: the key's grid is valid, and the witness and the
pads of its layout are within the words of the grid. -/
theorem fits_of_ringSwitchSetup? {key : Key} {setup : Setup}
    (h : key.ringSwitchSetup? = some setup) : Fits setup := by
  obtain ⟨layout, hlayout, hgrid, hmasks⟩ := Key.of_ringSwitchSetup? h
  have hvalid := valid_of_bitz? hlayout
  have hwords := Key.endWord_le_of_bitz? hlayout
  simp only [Grid.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  refine ⟨?_, ?_⟩
  · rw [hgrid, Grid.logBits]
    omega
  · rw [hmasks, hgrid]
    exact hwords

/-! ## The second part of the stage -/

/-- **A challenge of the second part of the stage is in its set**, for the claim that went into
the opening's sumcheck, its rounds, and what the trace packing read and sampled. -/
inductive SwitchHit (dual : Array F128) (setup : Setup) (claim : Claim)
    (rounds : List Bitz.Round) (m : TraceMessages) (message : List F128) : Prop
  /-- The challenge of a round of the opening's sumcheck is in its `roundSet`. The tables are
  the weights that the claim gives the bits, and the bits. -/
  | round
    (h : RoundHit (masksOf setup.masks.witnessWords (wordOf message)) (weightAt setup claim)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (claim.target + wsum claim.maskWeights (masksOf setup.masks.witnessWords (wordOf message)))
      rounds claim.maskWeights.size)
  /-- A batch weight of the trace packing is in its `weightSet`, or the last scalar in its
  `scalarSet`. -/
  | trace
    (h : TraceHit dual setup.masks.witnessWords (terminalOf setup claim rounds)
      claim.maskWeights m (wordOf message))

/-- **The second part of the stage, on what it read.** Fix the committed message. If the packed
claim holds of the message, then *either* the claim that went into the opening's sumcheck holds
of the bits and the masks of the message, *or* a challenge of the sumcheck or of the trace
packing is in its set (`SwitchHit`). -/
theorem claim_of_packed {setup : Setup} (hfits : Fits setup) {dual : Array F128}
    (hdual : IsDual dual) {claim : Claim} (htable : IsTable setup claim)
    {rounds : List Bitz.Round} (hlength : rounds.length = setup.grid.logBits)
    {m : TraceMessages} (hm : TraceRead m) {message : List F128}
    (hpacked : PackedHolds
      (pack (· * ·) dual setup.masks.witnessWords (terminalOf setup claim rounds)
        claim.maskWeights m).weights
      (pack (· * ·) dual setup.masks.witnessWords (terminalOf setup claim rounds)
        claim.maskWeights m).target message) :
    ClaimHolds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
        (masksOf setup.masks.witnessWords (wordOf message))
      ∨ SwitchHit dual setup claim rounds m message := by
  have hpoint : (terminalOf setup claim rounds).point.length = setup.grid.logBits := by
    rw [terminalOf, List.length_map, hlength]
  rcases terminal_of_packed hdual hm (by rw [hpoint]; exact hfits.logBits)
    (by rw [hpoint]; exact hfits.witnessWords) hpacked with hterminal | hhit
  · rcases claim_of_terminal hlength htable hterminal with hclaim | hhit
    · exact Or.inl hclaim
    · exact Or.inr (SwitchHit.round hhit)
  · exact Or.inr (SwitchHit.trace hhit)

end PQZcash.Hinoki.RingSwitch.Packing

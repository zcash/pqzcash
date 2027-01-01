module

public import PQZcash.Hinoki.Soundness.Join.Bitz.Ends
public import PQZcash.Hinoki.Soundness.Join.Bitz.Leaves
public import PQZcash.Hinoki.Soundness.Join.Bitz.Pallas
public import PQZcash.Hinoki.Soundness.Join.Bitz.Runs

@[expose] public section

/-!
# The fifth and fourth stages, joined

The verifier runs the masked Pallas reduction, then the fp64 bit sumcheck on the weights and
from the transcript that the reduction left, then the BitZ reduction on the claims that the two
left (`Key.bitSumcheckOfBytes`, `Key.bitzOfBytesUsing`). This file has the two steps back
through the last two, for a fixed committed message: from the claim that the BitZ reduction
leaves to what it establishes about the bit sumcheck, and from that to the claim that the
masked Pallas reduction left, with every challenge on the way named and in a set with a bound.

## The three claims

Each is a property of the bits of the committed message, `bit : ℕ → Bool`.

* `BitzClaim`: the claim that the BitZ reduction leaves, as a sum over every bit of the witness
  grid and over the words of the masks of the product tree. This is the form that
  `ProductTree.products_of_gridSum` takes.
* `BitSumcheckClaim`: what the BitZ reduction establishes about the stage before it. The
  terminal of the bit sumcheck holds of the message (`BitSumcheck.Terminal.Holds`), and the 25
  integers that the pads of the announced columns hide recompose the Pallas claim
  (`Bridge.Recomposes`).
* `PallasClaim`: what the masked Pallas reduction left holds of the slots and the pads that the
  bits give (`Pallas.Output.Holds`, with `slotValues` and `Bridge.pallasPad`).

## The two steps

* `bitSumcheckClaim_or_mem` (the fifth stage). If `BitzClaim` holds, then *either*
  `BitSumcheckClaim` holds, *or* a challenge of the product tree is in its set
  (`ProductTree.Hit` of `ProductTree.forestSets`, each set of at most two elements), *or* each
  of the three primes is in `Bridge.primeSet` of the residual of the bridge, which has at most
  four elements (`Bridge.ncard_primeSet_residual_le`).
* `pallasClaim_or_mem` (the fourth stage). If `BitSumcheckClaim` holds, then *either*
  `PallasClaim` holds, *or* the challenge of a round is in `BitSumcheck.roundSet`, which has at
  most two elements (`BitSumcheck.card_roundSet_le`), *or* one of the 25 mixes is in
  `Bridge.mixSet`, which has at most one (`Bridge.ncard_mixSet_le`).

The challenges of the product tree and the primes are parts of the exchange that the BitZ
reduction leaves (`reduction.exchange.messages`). The mixes and the point of the bit sumcheck
are the challenges `c` of its exchange (`BitSumcheck.exchange`), which the hypothesis
`hexchange` names. An accepted stage has them (`Key.exchange_of_bitSumcheckWithin`).

## What is not proved

* That the seven bases of the test of primality are enough (`Bitz.BasesSuffice`), and that the slots
  are among the bits that the sumcheck counts (`Bridge.SlotsCounted`). Both stay hypotheses.
* The chance that a challenge is in its set, which is the composition's.

That an accepted `Key.verify` gives the three runs of the hypotheses is
`Composition.stages_of_verify` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Stages.lean`).
-/

namespace PQZcash.Hinoki.Bitz.Join

open PQZcash.Fields PQZcash.Fields.Fp64 PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta (PallasBaseField)

/-! ## The claims -/

/-- **The claim that the BitZ reduction leaves holds of the committed message.** The message
has the bits `bit`, with the values `value` in the field, and the words `masks` of the masks of
the product tree. The values are those of the bits before the end of the pads, and zero from
there to the end of the grid. The claim holds if the values, each with the weight that the
claim gives its address, and the words of the masks with their weights, sum to the claim's
target. -/
structure BitzClaim (layout : BitzLayout) (claim : SumClaim) (bit : ℕ → Bool)
    (value masks : ℕ → F128) : Prop where
  /-- Before the end of the pads, the value at an address is that of its bit. -/
  values : ∀ address < layout.endWord * 128, value address = if bit address then 1 else 0
  /-- From the end of the pads to the end of the grid, the value is zero. -/
  clear : ∀ address, layout.endWord * 128 ≤ address → address < 2 ^ layout.grid.logBits →
    value address = 0
  /-- The weighted values and the weighted words of the masks sum to the target. -/
  sum : ∑ address ∈ Finset.range (2 ^ layout.grid.logBits),
        ProductTree.weight claim layout.grid.rows address * value address
      + ∑ word ∈ Finset.range claim.maskWeights.size, claim.maskWeights.getD word 0 * masks word
    = claim.target

/-- **What the BitZ reduction establishes about the bit sumcheck.** The terminal that the bit
sumcheck left holds of the committed message, and the 25 integers that the pads of the
announced columns hide recompose the claim that the masked Pallas reduction left. -/
structure BitSumcheckClaim (layout : BitzLayout) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (columns : List UInt64) (bit : ℕ → Bool) : Prop where
  /-- The terminal holds of the message. -/
  terminal : terminal.Holds layout bit columns
  /-- The hidden columns recompose the Pallas claim. -/
  recomposes : Bridge.Recomposes layout bit pallas (columns.map (·.toNat))

/-- **The claim that the masked Pallas reduction left holds of the committed message**: of the
values of the slots and of the pads that the bits of the message give. -/
def PallasClaim (r : Relation) (layout : BitzLayout) (output : Pallas.Output)
    (bit : ℕ → Bool) : Prop :=
  output.Holds (slotValues r bit) (Bridge.pallasPad layout bit)

/-! ## The fifth stage -/

/-- **The fifth stage.** Fix the committed message. Suppose that the three stages accept, as the
verifier chains them, and that the seven bases of the test of primality are enough. If the claim
that the BitZ reduction leaves holds of the message, then *either* what the reduction establishes
about the bit sumcheck holds of it, *or* a challenge of the product tree is in its set, *or* each of
the three primes is in `Bridge.primeSet` of the residual of the bridge. -/
theorem bitSumcheckClaim_or_mem (htest : BasesSuffice) {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {t : Transcript}
    {pallas : Pallas.Output} {bits : BitSumcheck.Output} {layout : BitzLayout}
    {reduction : Reduction} (hlayout : key.bitz? = some layout)
    (hpallas : (key.pallasReduction publicInputs proof t).runTables O = .ok pallas)
    (hbits : (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O = .ok bits)
    (hreduction : (key.bitzReduction pallas.claim bits.terminal proof bits.transcript).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) (value masks : ℕ → F128)
    (hclaim : BitzClaim layout reduction.claim bit value masks) :
    BitSumcheckClaim layout pallas.claim bits.terminal proof.bits.columns.toList bit
      ∨ ProductTree.Hit (ProductTree.forestSets (Powers.new (· * ·)) layout
        reduction.exchange.messages masks
        (ProductTree.leafTable (Powers.new (· * ·)) layout
          (Inputs.of layout.grid pallas.claim bits.terminal proof.bits)
          reduction.exchange.messages bit))
      ∨ ∀ prime ∈ reduction.exchange.messages.primes,
        prime ∈ Bridge.primeSet (Bridge.residual bit
          (pallasBridge layout (Inputs.of layout.grid pallas.claim bits.terminal proof.bits))
          layout.quotientStart reduction.exchange.messages.bridgeQuotient) := by
  have hsized := sized_of_runs hlayout hpallas hbits
  rcases leafProducts_or_hit hlayout hreduction bit value masks hsized hclaim.values
    hclaim.clear hclaim.sum with hleaves | hhit
  · obtain ⟨hterminal, hrecomposes | hprimes⟩ :=
      Bridge.bridge_sound htest hlayout hbits hreduction bit hleaves
    · refine .inl ⟨holds_of_terminalHolds hterminal
        (length_point_of_bitSumcheckWithin hlayout hbits)
        (Bridge.keyLayout_of_bitz? hlayout).activeColumns_le ?_, hrecomposes⟩
      rw [Nat.mul_comm]
      exact hsized.rounds
    · exact .inr (.inr hprimes)
  · exact .inr (.inl hhit)

/-! ## The fourth stage -/

/-- **The fourth stage.** Fix the committed message. Suppose that the bit sumcheck accepts, with
the challenges `c` of its exchange, and that the slots are among the bits that the sumcheck
counts. If what the BitZ reduction establishes about the bit sumcheck holds of the message,
then *either* the claim that the masked Pallas reduction left holds of it, *or* the challenge
of a round is in the set of that round, *or* one of the 25 mixes is in its `Bridge.mixSet`. The
set of a round is fixed by the message, the proof, the mixes and the challenges before it, and
the set of a mix by the message, the announced columns and the mixes before it. -/
theorem pallasClaim_or_mem {O : blake3.Tables} {key : Key} {proof : Proof}
    {pallas : Pallas.Output} {bits : BitSumcheck.Output} {layout : BitzLayout}
    {c : BitSumcheck.Challenges} (hlayout : key.bitz? = some layout)
    (hbits : (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O = .ok bits)
    (hexchange : (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits
        key.logBits proof.bits).result O pallas.transcript = .ok (c, bits.transcript))
    (hslots : Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (bit : ℕ → Bool)
    (hclaim : BitSumcheckClaim layout pallas.claim bits.terminal proof.bits.columns.toList bit) :
    PallasClaim key.relation layout pallas bit
      ∨ (∃ (i : ℕ) (hi : i < c.point.length),
        c.point[i] ∈ BitSumcheck.roundSet key.relation pallas.batch.words layout bit proof.bits
          c.mixes (c.point.take i))
      ∨ ∃ j < 25, c.mixes.getD j 0 ∈ Bridge.mixSet
        (Bridge.columnErrors key.relation pallas.batch.words layout bit
          (proof.bits.columns.toList.map (·.toNat)))
        (c.mixes.take j) := by
  obtain ⟨found, hfound, -, hsound⟩ :=
    Key.batched_or_mem_of_bitSumcheck hbits (Key.logBits_of_bitz? hlayout)
  rw [hexchange, Except.ok.injEq, Prod.mk.injEq] at hfound
  obtain ⟨rfl, -⟩ := hfound
  obtain ⟨-, hmixes, hcolumns⟩ := facts_of_exchange hlayout hexchange
  rcases hsound bit hclaim.terminal with hbatched | hround
  · rcases Bridge.pallasHolds_or_mem_mixSet (Bridge.keyLayout_of_bitz? hlayout) hmixes
      hclaim.recomposes (mixedHolds_of_batched hslots hmixes hcolumns hbatched) with hholds | hmix
    · exact .inl ((holds_iff_pallasHolds _ _ _ _).mpr hholds)
    · exact .inr (.inr hmix)
  · exact .inr (.inl hround)

end PQZcash.Hinoki.Bitz.Join

module

public import PQZcash.Hinoki.Soundness.Bridge.Primes
public import PQZcash.Hinoki.Soundness.Bridge.Terminal

@[expose] public section

/-!
# The soundness of the BitZ bridge

The masked Pallas reduction leaves a claim in the Pallas base field, and the bit sumcheck a
claim in the extension of the fp64 field. The BitZ reduction turns both into products of
leaves, which a product tree checks. This file puts together what the files of
`PQZcash/Hinoki/Soundness/Bridge/` prove about that step, for a fixed committed message.

The product tree is not here. That the products of the leaves are what the verifier takes them
to be is the hypothesis `LeafProducts`.

* **The terminal** (`Terminal.lean`, `Extension.lean`). Under the hypothesis, the terminal of
  the bit sumcheck holds of the committed message (`TerminalHolds`). No challenge is in this
  step. The value of the data in it is that of the multilinear extension of the bits of the
  data, for a point with a coordinate for each of the grid's `logBits`
  (`TerminalHolds.eval_extension`).
* **The three primes** (`Primes.lean`). Under the hypothesis, *either* the 25 columns that the
  pads hide recompose the Pallas claim (`Recomposes`), *or* each of the three primes is in
  `primeSet` of the residual of the bridge, which has at most four elements and is fixed before
  the primes are sampled. That a prime of the stage is a prime rests on the hypothesis that the
  seven bases of the test of primality are enough (`Bitz.BasesSuffice`).
* **The 25 mixes** (`Columns.lean`). If the claim that the rounds of the bit sumcheck start
  from holds of the message, as a sum of columns (`MixedHolds`), then *either* each hidden
  column is the true one, so the claim of the masked Pallas reduction holds of the message
  (`PallasHolds`), *or* the mix of the last wrong column is in `mixSet`, which has at most one
  element and is fixed before that mix is sampled.
* **The weights** (`Weights.lean`). The claim that the rounds start from is a sum over the bits
  of the grid, each with the weight that the verifier computes at the bit's vertex
  (`BitWeights.weightColumns`). If the slots are among the bits that the sumcheck counts
  (`SlotsCounted`), then that sum is the sum of columns, so `MixedHolds` holds.

`bridge_sound` is the first two together. The third is `pallasHolds_or_mem_mixSet` and the
fourth `mixedHolds_of_vertices`, each in its file.

## What is not proved

* The product tree: `LeafProducts` is a hypothesis here. `Bitz.Join.leafProducts_or_hit` gives it
  for an accepted BitZ reduction whose claim holds of the message, or a challenge of the product
  tree is in its set (`PQZcash/Hinoki/Soundness/Join/Bitz/Leaves.lean`).
* The rounds of the bit sumcheck, which lead from `TerminalHolds` to the claim that they start
  from. That claim is a hypothesis of `mixedHolds_of_vertices`, and that the terminal's point
  has a coordinate for each of the grid's `logBits` is one of `TerminalHolds.eval_extension`.
  `Bitz.Join.pallasClaim_or_mem` follows the rounds (`PQZcash/Hinoki/Soundness/Join/Bitz.lean`), and
  `Bitz.Join.length_point_of_bitSumcheckWithin` gives the point its length
  (`PQZcash/Hinoki/Soundness/Join/Bitz/Runs.lean`).
* That the slots are among the bits that the sumcheck counts: `SlotsCounted` is a hypothesis,
  which neither the compiled circuit nor `Key.bitz?` tests.
* How the three primes and the mixes come out of the transcript, and so the probability that one of
  them is in its set. The composition has both: `Composition.bitSumcheckTies` for the mixes and
  `Composition.BitzTie.bitzStageTies` for the primes.
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open PQZcash.Fields.Fp64 PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta (PallasBaseField)

/-- **Soundness of the BitZ bridge, from the products of the leaves.** Fix the committed
message. Suppose that the bit sumcheck and the BitZ reduction accept, that the seven bases of the
test of primality are enough, and that the products of the leaves are what the verifier takes them
to be (`LeafProducts`). Then the terminal of the bit sumcheck holds of the message, and *either* the
hidden columns recompose the Pallas claim *or* each of the three primes is in `primeSet` of the
residual of the bridge. The residual is fixed before the primes are sampled, and the set has at
most four elements (`ncard_primeSet_residual_le`). -/
theorem bridge_sound (htest : BasesSuffice) {O : blake3.Tables} {key : Key}
    {attempts tries : ℕ} {words : Array PallasBaseField} {t : Transcript}
    {output : BitSumcheck.Output} {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal}
    {proof : Proof} {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (hbits : (key.bitSumcheckWithin tries words proof t).runTables O = .ok output)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool)
    (hleaves : LeafProducts layout (Inputs.of layout.grid pallas terminal proof.bits)
      reduction.exchange.messages bit) :
    TerminalHolds layout bit terminal (proof.bits.columns.toList.map (·.toNat))
      ∧ (Recomposes layout bit pallas (proof.bits.columns.toList.map (·.toNat))
        ∨ ∀ prime ∈ reduction.exchange.messages.primes,
          prime ∈ primeSet (residual bit
            (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
            layout.quotientStart reduction.exchange.messages.bridgeQuotient)) := by
  have hcolumns : ∀ column ∈ proof.bits.columns.toList,
      column.toNat < 2 ^ layout.columnBits := by
    rw [(keyLayout_of_bitz? hlayout).columnBits_eq]
    exact columns_lt_of_bitSumcheckWithin hbits
  exact ⟨terminalHolds_of_leafProducts hlayout h bit hcolumns hleaves,
    recomposes_or_mem_primeSet htest hlayout h bit hcolumns fun leaves hmem =>
      hleaves.congruences leaves (Array.mem_append_left _ hmem)⟩

end PQZcash.Hinoki.Bitz.Bridge

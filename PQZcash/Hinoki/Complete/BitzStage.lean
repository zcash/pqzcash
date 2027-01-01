module

public import PQZcash.Hinoki.Complete.BitzExchange
public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Bitz

@[expose] public section

/-!
# Completeness of the BitZ reduction: the stage

The fifth stage of Hinoki's verifier, the BitZ reduction (`Key.bitzReduction`), for an honest
prover. It takes what the bit sumcheck leaves holding of the committed message
(`Bitz.Join.BitSumcheckClaim`) and leaves a claim that holds of the message as the ring switch
takes it (`RingSwitch.Join.BitzHolds`, which `Complete.RingSwitch.packed_of_holds` takes).

* `bitzHolds_of_holds`: the claim of the product tree over the bits before the end of the pads
  (`ProductTree.Holds`) is the claim over the whole grid, for the bits and the masks of the
  message.
* `bitzReduction_complete`: the honest exchange (`BitzExchange.honestExchange`) either stops
  where an honest prover can be stopped (`BitzExchange.BitzStuck`), or the stage, on the proof
  with the bytes that the prover sent as its reduction stream, accepts with the prover's
  messages and leaves a claim that holds of the message.

The masks of the message must have right triples at the end of each layer of the product tree
(`Bitz.TriplesHold`), which an honest prover puts there when it commits to the message.

## What is not proved here

The join with the stages before and after, into `Key.verify`.
-/

namespace PQZcash.Hinoki.Complete
open CompPoly CompPoly.Bytes PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz PQZcash.Hinoki.Bitz.ProductTree
open BitzExchange

/-- **The claim over the bits before the end of the pads is the claim over the whole grid.** The
bits of the message are zero past its witness words, so the claim of the product tree
(`ProductTree.Holds`) for the bits and the masks of a message is `RingSwitch.Join.BitzHolds`. -/
theorem bitzHolds_of_holds {layout : BitzLayout} {claim : SumClaim} {message : List F128}
    (hgrid : layout.endWord * 128 ≤ layout.grid.rows * layout.grid.columns)
    (h : Holds claim layout.grid.rows (layout.endWord * 128)
      (RingSwitch.Join.bitOf layout.endWord message)
      (RingSwitch.Packing.masksOf layout.endWord (RingSwitch.Packing.wordOf message))) :
    RingSwitch.Join.BitzHolds layout claim message := by
  have hle : layout.endWord * 128 ≤ 2 ^ layout.grid.logBits := by
    rwa [Grid.logBits, pow_add]
  unfold RingSwitch.Join.BitzHolds
  rw [Holds] at h
  rw [← h]
  congr 1
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hle) (fun address htotal hbits => by
    rw [RingSwitch.Join.bitsOf_eq_zero _ _ (by simpa using hbits), mul_zero])]
  refine Finset.sum_congr rfl fun address _ => ?_
  rw [RingSwitch.Join.bitsOf_eq_ite]
  split <;> simp

/-- **The state that the honest prover starts from**: the reduction's transcript after its header,
for the context that the circuit transcript samples, and nothing sent yet. -/
def honestStart (O : blake3.Tables) (key : Key) (layout : BitzLayout) (proof : Proof)
    (circuit : Transcript) : Exchange :=
  match (circuit.sample 32).runTables O with
  | (context, _) =>
    { transcript := (Transcript.new .fp64Reduction).absorbAll
        (header context proof layout.grid key.frame key.relation.compactWork)
      bytes := []
      compactWork := key.relation.compactWork }

/-- **The BitZ reduction is complete.** Fix a key with a layout, the claims that the masked Pallas
reduction and the bit sumcheck left, with no more weights than the layout has pads for, and a
committed message whose bits make what the bit sumcheck leaves hold (`BitSumcheckClaim`) and
whose masks have right triples. Then the honest prover either stops where an honest prover can
be stopped (`BitzStuck`), or it sends bytes on which the stage accepts, with the prover's
messages, and leaves a claim that holds of the message (`RingSwitch.Join.BitzHolds`). -/
theorem bitzReduction_complete (O : blake3.Tables) {key : Key} {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (proof : Proof) (circuit : Transcript)
    (message : List F128)
    (hsized : ProductTree.Sized layout pallas terminal)
    (hpoint : terminal.point.length = layout.grid.logBits)
    (hcolumns : ∀ column ∈ proof.bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (hclaim : Join.BitSumcheckClaim layout pallas terminal proof.bits.columns.toList
      (RingSwitch.Join.bitOf layout.endWord message))
    (htriples : ∀ k < layout.grid.logRows + 1,
      TriplesHold (clip (maskWords layout.grid)
          (RingSwitch.Packing.masksOf layout.endWord (RingSwitch.Packing.wordOf message)))
        (2 * (layerRounds layout.grid).sum + 6 * k)) :
    (∃ m last, (honestExchange O primeAttempts layout
          (Bitz.fits layout (Inputs.of layout.grid pallas terminal proof.bits))
          (Inputs.of layout.grid pallas terminal proof.bits)
          (RingSwitch.Join.bitOf layout.endWord message)
          (RingSwitch.Packing.masksOf layout.endWord (RingSwitch.Packing.wordOf message))).result O
            (honestStart O key layout proof circuit) = .ok (m, last)
      ∧ ∃ reduction : Reduction,
        (key.bitzReduction pallas terminal { proof with reduction := last.bytes }
            circuit).runTables O
            = some (.ok reduction)
          ∧ reduction.exchange.messages = m
          ∧ RingSwitch.Join.BitzHolds layout reduction.claim message)
      ∨ ∃ s, (honestExchange O primeAttempts layout
          (Bitz.fits layout (Inputs.of layout.grid pallas terminal proof.bits))
          (Inputs.of layout.grid pallas terminal proof.bits)
          (RingSwitch.Join.bitOf layout.endWord message)
          (RingSwitch.Packing.masksOf layout.endWord (RingSwitch.Packing.wordOf message))).result O
            (honestStart O key layout proof circuit) = .error s ∧ BitzStuck O s := by
  set x := Inputs.of layout.grid pallas terminal proof.bits with hx
  set bit := RingSwitch.Join.bitOf layout.endWord message with hbit
  set masks := RingSwitch.Packing.masksOf layout.endWord (RingSwitch.Packing.wordOf message)
    with hmasks
  have hfits := fits_honest hlayout pallas terminal proof.bits bit hsized
  rcases Outcome.exchange O layout (Bitz.fits layout x) x bit masks hfits
      (honestStart O key layout proof circuit) with ⟨m, last, hrun, hm⟩ | ⟨s, hs, hstuck⟩
  · refine .inl ⟨m, last, hrun, ?_⟩
    obtain ⟨sent, hbytes, hverifier⟩ := MirrorLast.exchange O primeAttempts layout
      (Bitz.fits layout x) x bit masks _ m last hrun
    have hsent : last.bytes = sent := by rw [hbytes]; rfl
    obtain ⟨⟨context, sampled⟩, hcs⟩ : ∃ p, (circuit.sample 32).runTables O = p := ⟨_, rfl⟩
    have hstartEq : honestStart O key layout proof circuit
        = { transcript := (Transcript.new .fp64Reduction).absorbAll
              (header context proof layout.grid key.frame key.relation.compactWork)
            bytes := []
            compactWork := key.relation.compactWork } := by
      unfold honestStart
      rw [hcs]
    set proof' : Proof := { proof with reduction := last.bytes } with hproof'
    have hexchange : (runExchange primeAttempts layout (Bitz.fits layout x) key.frame
        key.relation.compactWork proof' circuit).runTables O
        = .ok { context := context
                circuit := sampled
                messages := m
                transcript := last.transcript } := by
      rw [runTables_runExchange, hcs]
      have hstart : Exchange.mk ((Transcript.new .fp64Reduction).absorbAll
            (header context proof' layout.grid key.frame key.relation.compactWork))
            proof'.reduction key.relation.compactWork
          = { honestStart O key layout proof circuit with bytes := sent } := by
        rw [hstartEq, hproof', hsent]; rfl
      dsimp only
      rw [hstart, hverifier]
    have hreduction : (key.bitzReduction pallas terminal proof' circuit).runTables O
        = some (.ok { exchange := { context := context
                                    circuit := sampled
                                    messages := m
                                    transcript := last.transcript }
                      claim := claimOf layout x m }) := by
      unfold Key.bitzReduction
      rw [Key.runTables_bitzReductionWithin O hlayout, hexchange]
      rfl
    refine ⟨_, hreduction, rfl, ?_⟩
    have hshape := ProductTree.shape_of_bitzReductionWithin hlayout hreduction
    have hfit := ProductTree.Fits.of_bitzReductionWithin (Powers.new (· * ·)) hlayout
      hreduction hsized
    have hproducts := products_of_key hlayout pallas terminal proof.bits bit m hsized hpoint
      hcolumns hclaim hm.folds hm.bridgeQuotient hm.quotients hm.primes_length hm.primes
    have hlen : (layerChallenges m.layers).length = layout.grid.logRows + 1 := by
      rw [layerChallenges, List.length_map]
      exact hshape.length_layers
    have hholds := claim_complete layout x m bit masks (layerChallenges m.layers) hshape hfit
      hproducts hm.challenges hm.layers (fun k hk => htriples k (by rwa [hlen] at hk))
    show RingSwitch.Join.BitzHolds layout (claimOf layout x m) message
    rw [claimOf_eq]
    exact bitzHolds_of_holds hfit.grid hholds
  · exact .inr ⟨s, hs, hstuck⟩

end PQZcash.Hinoki.Complete

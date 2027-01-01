module

public import PQZcash.Hinoki.Complete.Opening
public import PQZcash.Hinoki.Complete.OpeningMask

@[expose] public section

/-!
# The opening, for an honest prover, as one stage

The seventh stage of Hinoki's verifier takes the packed claim that the ring switch leaves. This
file joins the parts of its completeness (`PQZcash/Hinoki/Complete/Opening.lean`,
`OpeningMask.lean`) into one lemma (`checks_of_packedHolds`), for the messages that the opening
reads and the challenges and positions that it samples.

The claim that the stage takes is the ring switch's: `RingSwitch.Packing.PackedHolds` of the
claim's weights and target, of the data words that the honest prover holds. It is the predicate
of the soundness side's `Beep.Join.packedHolds_or_wrong` and `Beep.Join.packedHolds_iff_holdsOf`,
there of `dataOf` of the committed message. Here the committed message is the one that hides the
data words under the prover's pads (`honestMessage`), and `dataOf` of it is the data words
(`dataOf_honestMessage`).

## What the prover sends

The committed message `honestMessage p claim.mixerSeed pad data`, and of it: the rows of the
code with their salts and the root of their tree (`firstRoot`), the rows of the code of the
message that the first level folds to with their salts and the root of their tree
(`secondRoot`), the binding evaluations, the honest openings at the sampled positions of the two
levels, and the field elements of `Beep.Folded.honest`.

## The conditions

Of the claim: its weights extend (`Beep.Mask.extend`, which the verifier tests of every proof),
its root and binding evaluations are the honest prover's, and the ring switch's claim holds of
the data words. Of the policy: its folds leave a message. Of what the verifier samples: the
exchange has the policy's numbers of folds, and the positions of each level increase, are rows of
the table and are not none.

## What is proved, and what is not

For any functions of the hashes and any challenges, all four checks of the opening pass on an
honest prover's messages: the Merkle check of the first level, the final test, the rebuilding of
the rows of the second level, and the Merkle check of the second level. Nothing here is about the
transcript, the proofs of work, the sampling of the positions or the bytes of a proof.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle PQZcash.Hinoki.Beep PQZcash.Hinoki.Beep.Join
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds)

/-- **The opening, with an honest prover's messages.** Fix the functions of the hashes. Let the
ring switch's claim hold of the data words that the prover holds (`PackedHolds`), as many as the
policy has, and let the claim's weights extend. The prover commits to the data hidden under its
pads; the claim's root, its binding evaluations and the second root of the exchange are the
honest prover's, and so are the openings of the two levels at the sampled positions. Then, with
`f'` the honest prover's messages `Folded.honest`, for every challenge:

* the Merkle check of the first level accepts against the claim's root;
* the final test passes (`Folded.opens`);
* the rows of the second level that the verifier rebuilds from the final message are the honest
  rows, for the lane that the fold weights leave out;
* the Merkle check of the second level accepts against the second root. -/
theorem checks_of_packedHolds (O : blake3.Tables) {p : Policy}
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog) {claim : PackedClaim}
    {extended : Array F128}
    (hextend : Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) bounds.scales
      claim.weights = .ok extended)
    (pad : ℕ → F128) {data : List F128} (hdata : data.length = p.dataWords)
    (hpacked : PackedHolds claim.weights claim.target data) {bindingPoints : List F128}
    (hbinding : evaluationsAt p bindingPoints (honestMessage p claim.mixerSeed pad data)
      = bindingClaims claim.bindingValues)
    {firstSalt : ℕ → Digest} {firstHeight : ℕ}
    (hfirstRoot : claim.root
      = firstRoot O p firstSalt (honestMessage p claim.mixerSeed pad data) firstHeight)
    {firstPositions : List ℕ} (hfirstNe : firstPositions ≠ [])
    (hfirstInc : firstPositions.Pairwise (· < ·))
    (hfirstLt : ∀ position ∈ firstPositions, position < 2 ^ firstHeight) {f : Folded}
    (hfirst : f.first.length = p.first.lanesLog) (hsecond : f.second.length = p.second.lanesLog)
    (hopening : f.opening = honestOpening O firstSalt
      (firstRow p (honestMessage p claim.mixerSeed pad data)) firstHeight firstPositions)
    {secondSalt : ℕ → Digest} {secondHeight : ℕ}
    (hsecondRoot : f.root
      = secondRoot O p f secondSalt (honestMessage p claim.mixerSeed pad data) secondHeight)
    {secondPositions : List ℕ} (hsecondNe : secondPositions ≠ [])
    (hsecondInc : secondPositions.Pairwise (· < ·))
    (hsecondLt : ∀ position ∈ secondPositions, position < 2 ^ secondHeight) :
    ((f.honest (· * ·) p extended.toList bindingPoints
          (honestMessage p claim.mixerSeed pad data)).opening.verify claim.root
        firstHeight).runTables O = true
      ∧ (f.honest (· * ·) p extended.toList bindingPoints
          (honestMessage p claim.mixerSeed pad data)).opens (· * ·) p claim extended.toList
        bindingPoints = true
      ∧ ∃ omitted, omittedLane (Bitz.eqTable (· * ·)
            (foldPoint (f.honest (· * ·) p extended.toList bindingPoints
              (honestMessage p claim.mixerSeed pad data)).second)).toList = some omitted
        ∧ List.zipWith
            (reconstruct (· * ·) (Bitz.eqTable (· * ·)
              (foldPoint (f.honest (· * ·) p extended.toList bindingPoints
                (honestMessage p claim.mixerSeed pad data)).second)).toList omitted)
            (secondPositions.map fun position =>
              dot (· * ·) (f.honest (· * ·) p extended.toList bindingPoints
                  (honestMessage p claim.mixerSeed pad data)).final
                ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
                  (fieldOfNat position)))
            (secondPositions.map fun position =>
              (secondRow p f (honestMessage p claim.mixerSeed pad data) position).eraseIdx
                omitted)
          = secondPositions.map (secondRow p f (honestMessage p claim.mixerSeed pad data))
        ∧ ((honestOpening O secondSalt (secondRow p f (honestMessage p claim.mixerSeed pad data))
              secondHeight secondPositions).verify
            (f.honest (· * ·) p extended.toList bindingPoints
              (honestMessage p claim.mixerSeed pad data)).root secondHeight).runTables O
          = true := by
  obtain ⟨hlength, hholds⟩ := holdsOf_honestMessage hextend pad hdata hpacked
  have hextended : extended.toList.length = 2 ^ p.packedLog := by
    rw [Array.length_toList, Mask.size_extend hextend]
    rfl
  obtain ⟨hcheck, hopens⟩ := firstLevel_honest O hfolds hextended hlength hholds hbinding
    hfirstRoot hfirstNe hfirstInc hfirstLt hfirst hsecond hopening
  exact ⟨hcheck, hopens, secondLevel_honest O hfolds extended.toList bindingPoints hlength hfirst
    hsecond hsecondRoot hsecondNe hsecondInc hsecondLt⟩

end PQZcash.Hinoki.Complete.Opening

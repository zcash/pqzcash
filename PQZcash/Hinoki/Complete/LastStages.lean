module

public import PQZcash.Hinoki.Complete.OpeningConditions
public import PQZcash.Hinoki.Complete.RingSwitchStream

@[expose] public section

/-!
# The last two stages, for an honest prover

`Key.verify` runs the ring switch (`Key.ringSwitch`) on the proof's opening stream, from what the
BitZ reduction left, and then the opening (`Key.beepOpening`) on the packed claim and the bytes
that the ring switch left. This file joins the completeness of the two
(`Complete.RingSwitch.Key.ringSwitch_accepts`, `Complete.Opening.Key.beepOpening_accepts`).

## The honest stream

The honest prover of the ring switch writes first (`ringSwitchSent`), from the transcript at the
start of the stage. The packed claim of its run (`honestPacked`) has the proof's root, seed and
binding values, and the weights, target and context that the run computed. The honest prover of
the opening then writes for that claim (`openingSent`), for the committed message that hides the
ring switch's message under its pads. The opening stream of the proof is the two, one after the
other.

## What is proved, and what is not

`Key.lastStages_accept`: if the claims that the ring switch takes hold of the message (the claim of
the BitZ reduction, and the gates and bindings of the binary circuit), both stages accept the
honest stream, under the conditions of the two runs and what the two theorems take of the key and
of the committed masks. Nothing here is about the stages before the ring switch.
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-- **What the honest prover of the ring switch sends**, for a key's setup, from the transcript
at the start of the stage, which absorbs the proof's header and reduction stream. -/
def ringSwitchSent (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (key : Key)
    (setup : Setup) (reduction : Bitz.Reduction) (message : List F128) (proof : Proof) :
    Stream.Sent (Reduced × Switched) :=
  RingSwitch.Prover.ringSwitch O key.relation.compactWork nonce setup reduction.claim message
    (start reduction.exchange.context proof setup.grid key.frame
      key.relation.compactWork).transcript

/-- **The packed claim of the honest prover's run of the ring switch**: the proof's root, seed and
binding values, and what the run computed. -/
def honestPacked (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (key : Key)
    (setup : Setup) (reduction : Bitz.Reduction) (message : List F128) (proof : Proof) :
    PackedClaim :=
  RingSwitch.packedOf proof (ringSwitchSent O nonce key setup reduction message proof).value.2

/-- The packed claim of the honest run has the proof's root, seed and binding values. -/
theorem honestPacked_fields (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (key : Key)
    (setup : Setup) (reduction : Bitz.Reduction) (message : List F128) (proof : Proof) :
    (honestPacked O nonce key setup reduction message proof).root = proof.root
      ∧ (honestPacked O nonce key setup reduction message proof).mixerSeed = proof.mixerSeed
      ∧ (honestPacked O nonce key setup reduction message proof).bindingValues
        = proof.bindingValues :=
  ⟨rfl, rfl, rfl⟩

/-- **What the honest prover of the opening sends** for a packed claim and its extended weights,
for the committed message and the salts of the rows of the two levels, from the state after the
opening's header, for the binding points that the witness binding samples. -/
def openingSent (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (p : Beep.Policy)
    (claim : PackedClaim) (extended : Array F128) (message : List F128)
    (firstSalt secondSalt : ℕ → Digest) : BeepStream.Sent Beep.Messages :=
  Opening.Prover.exchange O nonce Beep.bounds.samples p p.firstSecurity p.secondSecurity claim
    extended.toList ((Beep.bindingPoints p claim).runTables O).points message firstSalt secondSalt
    (Opening.startOf p claim extended.toList)

/-- **The last two stages accept an honest prover's stream.** Fix the oracles, the honest prover's
nonces, a key with a setup for the ring switch and a policy for the opening that passes the check
of its levels, what the BitZ reduction left, and the committed message.

* Let the claims that the ring switch takes hold of the message, with what
  `Key.ringSwitch_accepts` takes of the setup and of the committed masks, and let the message have
  the policy's number of data words.
* Let the weights of the honest run's packed claim extend, its binding values be the evaluations
  of the committed message (the message hidden under the pads) at the binding points, and the
  proof's root the honest commitment to the rows of the code of that message.
* Let the proof's opening stream be what the honest prover of the ring switch writes, and then what
  the honest prover of the opening writes for the packed claim, and let the conditions of the two
  runs hold.

Then the ring switch for the key accepts, and the opening for the key accepts the packed claim and
the bytes that it leaves. -/
theorem Key.lastStages_accept (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) {key : Key}
    {setup : Setup} (hsetup : key.ringSwitchSetup? = some setup) {p : Beep.Policy}
    (hpolicy : key.policy? = some p) (hlevels : p.levelsCheck = true)
    (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    {reduction : Bitz.Reduction}
    (harithmetic : reduction.claim.maskWeights.size = setup.masks.gkr.words)
    {message : List F128} (hdata : message.length = p.dataWords)
    (hclaim : ClaimHolds setup (Claim.ofArithmetic reduction.claim)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)))
    (hbinary : RingSwitch.Join.BinaryHolds setup.circuit setup.masks.witnessWords message)
    (htriples : ∀ c, setup.circuit = some c →
      Bitz.TriplesHold
        (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : Complete.RingSwitch.BlindSquared setup message) (pad : ℕ → F128) {proof : Proof}
    {extended : Array F128}
    (hextend : Beep.Mask.extend (· * ·) p.maskLayout (Beep.blake3Mixer proof.mixerSeed)
      Beep.bounds.scales (honestPacked O nonce key setup reduction message proof).weights
      = .ok extended)
    (hbinding : Beep.evaluationsAt p ((Beep.bindingPoints p
        (honestPacked O nonce key setup reduction message proof)).runTables O).points
      (Opening.honestMessage p proof.mixerSeed pad message)
      = Beep.bindingClaims proof.bindingValues)
    {firstSalt secondSalt : ℕ → Digest}
    (hroot : proof.root = Opening.tree O (Opening.rowLeaf O firstSalt
      (Opening.firstRow p (Opening.honestMessage p proof.mixerSeed pad message)))
      p.firstSecurity.positions.log2 0)
    (hopening : proof.opening = (ringSwitchSent O nonce key setup reduction message proof).bytes
      ++ (openingSent O nonce p (honestPacked O nonce key setup reduction message proof) extended
        (Opening.honestMessage p proof.mixerSeed pad message) firstSalt secondSalt).bytes)
    (hok : (ringSwitchSent O nonce key setup reduction message proof).ok
      ∧ (openingSent O nonce p (honestPacked O nonce key setup reduction message proof) extended
        (Opening.honestMessage p proof.mixerSeed pad message) firstSalt secondSalt).ok) :
    ∃ output opening, (key.ringSwitch reduction proof).runTables O = some (.ok output)
      ∧ (key.beepOpening output.packed output.rest).runTables O = some (.ok opening) := by
  obtain ⟨hroot', hseed, hvalues⟩ := honestPacked_fields O nonce key setup reduction message proof
  obtain ⟨output, hrun, hrest, hpackedEq, hholds⟩ :=
    RingSwitch.Key.ringSwitch_accepts (nonce := nonce) hsetup hstop harithmetic hclaim
      hbinary htriples hsquare hopening hok.1
  have hpacked : output.packed = honestPacked O nonce key setup reduction message proof := by
    rw [hpackedEq]
    rfl
  generalize honestPacked O nonce key setup reduction message proof = claim at *
  rw [← hseed] at hextend hbinding hroot hok hrest
  rw [← hvalues] at hbinding
  rw [← hroot'] at hroot
  rw [hpacked] at hholds
  obtain ⟨-, hopeningOk⟩ := hok
  unfold openingSent at hopeningOk hrest
  obtain ⟨opening, hopen⟩ := Opening.Key.beepOpening_accepts O nonce hpolicy hlevels hextend pad
    hdata hholds hbinding hroot (stream := output.rest) hrest hopeningOk
  exact ⟨output, opening, hrun, by rw [hpacked]; exact hopen⟩

end PQZcash.Hinoki.Complete

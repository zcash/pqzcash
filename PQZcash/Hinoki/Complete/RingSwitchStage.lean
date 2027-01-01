module

public import PQZcash.Hinoki.Complete.RingSwitchBinary
public import PQZcash.Hinoki.Complete.RingSwitchPacking
public import PQZcash.Hinoki.Soundness.Join.RingSwitch

@[expose] public section

/-!
# The ring switch, for an honest prover

The sixth stage of Hinoki's verifier takes the claim of the BitZ reduction about the committed
message, runs the sumcheck over the products of the binary circuit if the key has one, batches
the two claims (`reduce` in `PQZcash/Hinoki/RingSwitch/Claim.lean`), and then reduces the batched
claim to the packed claim that BEEP opens (`switch`). This file joins the completeness of the two
parts (`PQZcash/Hinoki/Complete/RingSwitchBinary.lean`, `RingSwitchPacking.lean`) into one
lemma of the stage, for what it reads and samples (`packed_of_holds`).

The claims are those of the soundness side's lemma of the stage (`RingSwitch.Join.claims_of_ran`).
The stage takes that the claim of the BitZ reduction holds of the bits and the masks of the
message (`Gates.ClaimHolds` of `Claim.ofArithmetic`), and that the gates and the bindings of the
key's binary circuit hold of the bits (`RingSwitch.Join.BinaryHolds`). It leaves the packed claim
(`Packing.PackedHolds`), which the opening takes.

## The messages

`honestBatched` is the claim that the first part leaves for an honest prover's messages of the
sumcheck over the products (`honestBinary`), for the challenges of the part
(`BinaryChallenges`). The messages of the second part are `switchRounds` and `switchTrace` for
that claim.

## The conditions

Of the setup, what the soundness side takes: the setup fits, the dual basis is dual, and the
circuit is well formed and has its bits in the witness grid (which the first part tests). Two
more about the numbers of masks, which the second part tests before its first round: the claim
of the BitZ reduction has a weight for each mask of its transcript (`harithmetic`), and the masks
of the sumcheck over the products are those of a layer of the circuit's rounds (`hlayout`), as
`BinaryMasks.ofLayout` makes them for a key.

Of the committed message, what an honest prover commits to: the two triples of the masks of the
sumcheck over the products are triples of a product (`Bitz.TriplesHold`), and the second blind of
the trace packing is the square of the first (`BlindSquared`).

Of the challenges, what the verifier samples or refuses: the point and the rounds have their
lengths, the sacrifice challenge is not zero, and four challenges batch the forms of the end. A
sacrifice challenge of zero is the one way that the stage refuses an honest prover.

## What is proved, and what is not

Completeness is perfect apart from a sacrifice challenge of zero. It is about what the stage
reads and samples: nothing here is about the transcript, the proofs of work, the weights of the
bound bits that an oracle expands, or the bytes of a proof.
-/

namespace PQZcash.Hinoki.Complete.RingSwitch

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-- **What the first part of the stage samples**, for an honest prover's messages: the point
that batches the gates, the challenges of the rounds, the sacrifice challenge, the challenge that
joins the children, the four challenges of the last block, the weights of the bound bits, and the
scalar of the batch. -/
structure BinaryChallenges where
  /-- The point that batches the gates. -/
  point : List F128
  /-- The challenges of the rounds of the sumcheck over the products. -/
  rounds : List F128
  /-- The challenge of the sacrifice. -/
  tau : F128
  /-- The challenge that joins the two children with the linear term. -/
  join : F128
  /-- The four challenges that batch the forms of the end. -/
  batch : List F128
  /-- The weights of the bound bits. -/
  weights : Array F128
  /-- The scalar that batches the two claims. -/
  beta : F128

/-- **The challenges of the first part fit the circuit**: a coordinate of the point for each bit
of the index of a gate, a round for each bit of the index of a product, a sacrifice challenge
that is not zero, and four challenges of the last block. -/
structure BinaryChallenges.Fit (x : BinaryChallenges) (c : Circuit) : Prop where
  /-- The point has a coordinate for each bit of the index of a gate. -/
  point_length : x.point.length = arity c.gates
  /-- There is a round for each bit of the index of a product. -/
  rounds_length : x.rounds.length = arity c.products
  /-- The sacrifice challenge is not zero. -/
  tau_ne_zero : x.tau ≠ 0
  /-- Four challenges batch the forms of the end. -/
  batch_length : x.batch.length = 4

/-- **An honest prover's messages of the sumcheck over the products of a circuit**, for the
committed message and the challenges of the first part. The masks are the words after those of
the BitZ reduction. -/
def stageBinary (setup : Setup) (c : Circuit) (message : List F128) (x : BinaryChallenges) :
    BinaryMessages :=
  honestBinary c (bitsOf setup.masks.witnessWords (wordOf message))
    (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
    x.point x.rounds x.tau x.join x.batch

/-- **The claim that the first part of the stage leaves for an honest prover**: the claim of the
BitZ reduction without a binary circuit, and with one the batch of it with the claim of the
binary circuit for an honest prover's messages. -/
def honestBatched (setup : Setup) (arithmetic : Bitz.SumClaim) (message : List F128)
    (x : BinaryChallenges) : Claim :=
  match setup.circuit with
  | none => Claim.ofArithmetic arithmetic
  | some c =>
    batch (· * ·) x.beta arithmetic
      (binaryClaim (· * ·) c setup.masks.gkr.words (stageBinary setup c message x)
        (c.constant (Scale.of (· * ·) (projectionOf (· * ·) (stageBinary setup c message x)))
          (projectionOf (· * ·) (stageBinary setup c message x)))
        x.weights)

/-- The masks of the sumcheck over the products are a word for each mask of its rounds and six
for its end. -/
theorem size_maskWeights_binarySumcheck (m : BinaryMessages) (hbatch : m.batch.length = 4) :
    (binarySumcheck (· * ·) m).maskWeights.size = 1 + 2 * m.layer.rounds.length + 6 := by
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3, m.batch = [b0, b1, b2, b3] := by
    match m.batch, hbatch with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨hsize, -⟩ := sum_foldl_modify (batchedForm m b0 b1 b2 b3).terms.toList
    (Array.replicate (1 + 2 * m.layer.rounds.length + 6) 0) (fun _ => 0) (by
      rw [Array.size_replicate]
      exact below_batchedForm m b0 b1 b2 b3)
  rw [binarySumcheck_eq m hb, hsize, Array.size_replicate]

/-- **The ring switch, with an honest prover's messages.** Fix the committed message. Let the
claim of the BitZ reduction hold of the bits and the masks of the message, and the gates and the
bindings of the key's binary circuit hold of the bits (the claims that the soundness side's
`RingSwitch.Join.claims_of_ran` gives back). Let the committed masks be an honest prover's: the
triples of the sumcheck over the products, and the blinds of the trace packing. Then for every
challenge of the stage but a sacrifice challenge of zero, with an honest prover's messages:

* the messages of the sumcheck over the products are read as an accepted exchange reads them;
* the claim that the first part leaves has a weight for each mask of the two transcripts, which
  is the test that the second part makes before its first round;
* there is a round of the opening's sumcheck for each bit of an address in the witness grid, and
  the trace packing reads 128 values of trace zero;
* the packed claim that the stage computes holds of the message (`Packing.PackedHolds`). -/
theorem packed_of_holds {setup : Setup} (hfits : Fits setup) {dual : Array F128}
    (hdual : IsDual dual) (hwell : ∀ c, setup.circuit = some c → WellFormed c)
    (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    (hlayout : setup.masks.circuit
      = setup.circuit.map fun c => MaskLayout.forCircuit (arity c.products))
    {arithmetic : Bitz.SumClaim} (harithmetic : arithmetic.maskWeights.size = setup.masks.gkr.words)
    {message : List F128}
    (hclaim : ClaimHolds setup (Claim.ofArithmetic arithmetic)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)))
    (hbinary : RingSwitch.Join.BinaryHolds setup.circuit setup.masks.witnessWords message)
    (htriples : ∀ c, setup.circuit = some c →
      Bitz.TriplesHold
        (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : BlindSquared setup message) {x : BinaryChallenges}
    (hx : ∀ c, setup.circuit = some c → x.Fit c) {point : List F128}
    (hpoint : point.length = setup.grid.logBits) {delta : List F128}
    (hdelta : delta.length = 128) (eta : F128) :
    (∀ c, setup.circuit = some c →
        BinaryRead c.gates c.products (stageBinary setup c message x))
      ∧ (honestBatched setup arithmetic message x).maskWeights.size = setup.masks.affineWords
      ∧ (switchRounds setup (honestBatched setup arithmetic message x)
          (bitsOf setup.masks.witnessWords (wordOf message))
          (masksOf setup.masks.witnessWords (wordOf message)) point).length = setup.grid.logBits
      ∧ TraceRead
        (switchTrace dual setup (honestBatched setup arithmetic message x) message
          (switchRounds setup (honestBatched setup arithmetic message x)
            (bitsOf setup.masks.witnessWords (wordOf message))
            (masksOf setup.masks.witnessWords (wordOf message)) point) delta eta)
      ∧ PackedHolds
        (pack (· * ·) dual setup.masks.witnessWords
          (terminalOf setup (honestBatched setup arithmetic message x)
            (switchRounds setup (honestBatched setup arithmetic message x)
              (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point))
          (honestBatched setup arithmetic message x).maskWeights
          (switchTrace dual setup (honestBatched setup arithmetic message x) message
            (switchRounds setup (honestBatched setup arithmetic message x)
              (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point) delta eta)).weights
        (pack (· * ·) dual setup.masks.witnessWords
          (terminalOf setup (honestBatched setup arithmetic message x)
            (switchRounds setup (honestBatched setup arithmetic message x)
              (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point))
          (honestBatched setup arithmetic message x).maskWeights
          (switchTrace dual setup (honestBatched setup arithmetic message x) message
            (switchRounds setup (honestBatched setup arithmetic message x)
              (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point) delta eta)).target
        message := by
  -- The first part: the claim that it leaves holds, is a table, and has its masks.
  have hfirst : (∀ c, setup.circuit = some c →
        BinaryRead c.gates c.products (stageBinary setup c message x))
      ∧ IsTable setup (honestBatched setup arithmetic message x)
      ∧ (honestBatched setup arithmetic message x).maskWeights.size = setup.masks.affineWords
      ∧ ClaimHolds setup (honestBatched setup arithmetic message x)
        (bitsOf setup.masks.witnessWords (wordOf message))
        (masksOf setup.masks.witnessWords (wordOf message)) := by
    cases hcircuit : setup.circuit with
    | none =>
      have hbatched : honestBatched setup arithmetic message x = Claim.ofArithmetic arithmetic := by
        rw [honestBatched, hcircuit]
      rw [hbatched]
      refine ⟨fun c hc => absurd hc (by simp), isTable_of_binary_none setup rfl, ?_, hclaim⟩
      rw [BinaryMasks.affineWords, hlayout, hcircuit]
      simpa [Claim.ofArithmetic] using harithmetic
    | some c =>
      have hbatched : honestBatched setup arithmetic message x
          = batch (· * ·) x.beta arithmetic
            (binaryClaim (· * ·) c setup.masks.gkr.words (stageBinary setup c message x)
              (c.constant (Scale.of (· * ·) (projectionOf (· * ·) (stageBinary setup c message x)))
                (projectionOf (· * ·) (stageBinary setup c message x)))
              x.weights) := by
        rw [honestBatched, hcircuit]
      have hfit := hx c hcircuit
      obtain ⟨hgates, hbindings⟩ := hbinary c hcircuit
      obtain ⟨hread, hholds⟩ := claimHolds_honestBinary (setup := setup)
        setup.masks.gkr.words hcircuit (hwell c hcircuit) (hstop c hcircuit) hgates hbindings
        (htriples c hcircuit) hfit.point_length hfit.rounds_length hfit.tau_ne_zero x.join
        hfit.batch_length x.weights
      refine ⟨fun c' hc' => ?_, ?_, ?_, ?_⟩
      · obtain rfl := Option.some.inj hc'
        exact hread
      · rw [hbatched]
        exact isTable_batch
          (isTable_binaryClaim hcircuit (hwell c hcircuit) (hstop c hcircuit) _ _ _ _) _ _
      · have hsumcheck := size_maskWeights_binarySumcheck (stageBinary setup c message x)
          hfit.batch_length
        have hrounds : (stageBinary setup c message x).layer.rounds.length = arity c.products := by
          rw [stageBinary, honestBinary, honestLayer, length_honestRounds, hfit.rounds_length]
        rw [hbatched, BinaryMasks.affineWords, hlayout, hcircuit]
        simp only [batch, Array.size_map, Array.size_range, binaryClaim, Array.size_append,
          Array.size_replicate, hsumcheck, hrounds, harithmetic, Option.map_some, Option.getD_some,
          MaskLayout.words, MaskLayout.forCircuit]
        omega
      · rw [hbatched]
        exact claimHolds_batch hclaim hholds x.beta
  obtain ⟨hread, htable, hmasks, hholds⟩ := hfirst
  exact ⟨hread, hmasks,
    packed_of_claim hfits hdual htable hmasks hholds hsquare hpoint hdelta eta⟩

end PQZcash.Hinoki.Complete.RingSwitch

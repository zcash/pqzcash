module

public import PQZcash.Hinoki.Beep.Opening

@[expose] public section

/-!
# The verifier within limits on its samples

The Rust samples in four places until a sample will do, with no limit: a challenge of the fp64
bit sumcheck (`Fq2::sample`), a prime of the BitZ reduction (`sample` in
`prime_fingerprints.rs`), the positions of a level's queries (`Transcript::positions`), and a
scale of the compact mask (`Layout::visit`). A computation here is finite, so the model puts a
limit on each, and the verifier refuses a proof that meets one. The stages take their limits as
parameters. `Key.verify` fixes them: `BitSumcheck.sampleAttempts`, `Bitz.primeAttempts` and
`Beep.bounds`.

This file has the verifier with the limits as a parameter, so that the model can be compared
with a verifier that gives up later.

* `SamplingLimits` holds the four limits, and `SamplingLimits.verifier` is the model's.
* `Key.verifyWithin limits` is the verifier within the limits: the seven stages as
  `Key.verify` runs them, on the bytes of a proof, where each stage that samples takes its
  limit from `limits`.
* `Key.verify_eq_verifyWithin`: `Key.verify` is the verifier within the model's limits.
* `SamplingLimits.reading scales` is the model's limits with `scales` reads for a scale, and
  `Key.verifyWithin_reading_iff` and `Key.of_verifyWithin` say what an accepted verifier
  within them opened (`Key.Accepted`). The soundness theorems are stated for every such limit.
* `Key.FindsScalesOf key bytes`: the stream of the verifier's mixer has no scale of the key's
  mask past the model's limit, for the seed of the proof that the bytes decode to. The honest
  prover's lemmas take it (`PQZcash/Hinoki/Complete/`); no soundness theorem does.

## What is proved

The equation, by unfolding. That larger limits change no decision but with a small chance is in
`PQZcash/Hinoki/Soundness/Composition/Limits/`.
-/

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The limits that the model puts on the verifier's samples**, where the Rust has none. -/
structure SamplingLimits where
  /-- The number of samples that a challenge of the bit sumcheck may take. -/
  challenge : ℕ
  /-- The number of candidates that a prime of the BitZ reduction may take. -/
  prime : ℕ
  /-- The bounds of the opening: the samples that the positions of a level's queries may take,
  and the reads that a scale of the mask may take. -/
  opening : Beep.Bounds

namespace SamplingLimits

/-- **The model's limits**: 3 samples for a challenge, 4,500 candidates for a prime, 2,048
samples for the positions of a level, and 4 reads for a scale. -/
def verifier : SamplingLimits :=
  { challenge := BitSumcheck.sampleAttempts, prime := Bitz.primeAttempts, opening := Beep.bounds }

/-- **The model's limits with another limit on the reads of a scale**: the model's limits on a
challenge, a prime and the positions of a level, and `scales` reads for a scale of the mask.
At the model's own limit they are the model's (`reading_bounds`). -/
def reading (scales : ℕ) : SamplingLimits :=
  { verifier with opening := { Beep.bounds with scales := scales } }

/-- At the model's limit on the reads of a scale, the limits are the model's. -/
theorem reading_bounds : reading Beep.bounds.scales = verifier := rfl

/-- The limit on the reads of a scale is the one given. -/
theorem reading_scales (scales : ℕ) : (reading scales).opening.scales = scales := rfl

/-- **Limits that are at least other limits on the three samples from an oracle**, one by one: a
challenge of the bit sumcheck, a prime of the BitZ reduction and the positions of a level. The
limit on the reads of a scale is not compared: the comparison of two verifiers takes the model
at the other's limit on the scales (`SamplingLimits.reading`). -/
def Within (few many : SamplingLimits) : Prop :=
  few.challenge ≤ many.challenge ∧ few.prime ≤ many.prime
    ∧ few.opening.samples ≤ many.opening.samples

end SamplingLimits

/-- **The verifier through the fp64 bit sumcheck, within limits**: as `Key.bitSumcheckOfBytes`,
where a challenge takes `limits.challenge` samples at most. -/
def Key.bitSumcheckOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange BitSumcheck.Run)) :=
  key.pallasOfBytes publicInputs bytes >>= fun
    | some (.ok (proof, pallas)) =>
      key.bitSumcheckWithin limits.challenge pallas.batch.words proof pallas.transcript
        >>= fun bits => Pure.pure (some (.ok { proof := proof, pallas := pallas, bits := bits }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier through the BitZ reduction, within limits**: as `Key.bitzOfBytes`, where a
prime takes `limits.prime` candidates at most. -/
def Key.bitzOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange Bitz.Run)) :=
  key.bitSumcheckOfBytesWithin limits publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.bits with
      | .ok bits =>
        key.bitzReductionUsing Bitz.claimOf limits.prime through.pallas.claim bits.terminal
            through.proof bits.transcript
          >>= fun reduction =>
            Pure.pure (some (.ok { through := through, reduction := reduction }))
      | .error _ => Pure.pure (some (.ok { through := through, reduction := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier through the ring switch, within limits**: as `Key.ringSwitchOfBytes`, after
the stages within the limits. The ring switch itself has no limit. -/
def Key.ringSwitchOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange RingSwitch.Run)) :=
  key.bitzOfBytesWithin limits publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.reduction with
      | some (.ok reduction) =>
        key.ringSwitchUsing RingSwitch.Circuit.answer reduction through.through.proof
          >>= fun switch => Pure.pure (some (.ok { through := through, switch := switch }))
      | _ => Pure.pure (some (.ok { through := through, switch := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier, on the bytes of a proof, within limits**: as `Key.beepOfBytes`, where the
opening takes the bounds `limits.opening`. -/
def Key.beepOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange Beep.Run)) :=
  key.ringSwitchOfBytesWithin limits publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.switch with
      | some (.ok switched) =>
        key.beepOpeningWithin limits.opening switched.packed switched.rest >>= fun opening =>
          Pure.pure (some (.ok { through := through, opening := opening }))
      | _ => Pure.pure (some (.ok { through := through, opening := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **Whether the verifier within limits accepts the bytes of a proof**: the seven stages run
on the bytes, each within its limit, and the last one accepts. With limits that no run meets,
this is the Rust's `verify`. -/
def Key.verifyWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp Bool :=
  key.beepOfBytesWithin limits publicInputs bytes >>= fun result =>
    Pure.pure (Beep.accepted result)

/-- **The verifier is the verifier within the model's limits.** -/
theorem Key.verify_eq_verifyWithin (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    key.verify publicInputs bytes
      = key.verifyWithin SamplingLimits.verifier publicInputs bytes := rfl

/-! ## The verifier with another limit on the reads of a scale

The verifier within `SamplingLimits.reading scales` is `Key.verify` with the opening within
`scales` reads for a scale. Its stages before the opening are those of `Key.verify`. -/

/-- **The verifier with another limit on the scales accepts exactly if it gets to the opening
and the opening accepts.** The verifier through the ring switch leaves a packed claim and bytes
of the opening stream, and the opening within those limits accepts that claim on those
bytes. -/
theorem Key.verifyWithin_reading_iff (O : blake3.Tables) (key : Key) (scales : ℕ)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    (key.verifyWithin (SamplingLimits.reading scales) publicInputs bytes).runTables O = true
      ↔ ∃ through switched output,
        (key.ringSwitchOfBytes publicInputs bytes).runTables O = some (.ok through)
          ∧ through.switch = some (.ok switched)
          ∧ (key.beepOpeningWithin (SamplingLimits.reading scales).opening switched.packed
              switched.rest).runTables O = some (.ok output) := by
  change ((key.ringSwitchOfBytes publicInputs bytes >>= fun
      | some (.ok through) =>
        match through.switch with
        | some (.ok switched) =>
          key.beepOpeningWithin (SamplingLimits.reading scales).opening switched.packed
              switched.rest >>= fun opening =>
            Pure.pure (some (.ok { through := through, opening := opening }))
        | _ => Pure.pure (some (.ok { through := through, opening := none }))
      | some (.error exchange) => Pure.pure (some (.error exchange))
      | none => Pure.pure none) >>= fun result => Pure.pure (Beep.accepted result) :
    Blake3Comp Bool).runTables O = true ↔ _
  rw [runTables_bind, runTables_bind]
  cases (key.ringSwitchOfBytes publicInputs bytes).runTables O with
  | none => simp [Beep.accepted]
  | some result =>
    cases result with
    | error exchange => simp [Beep.accepted]
    | ok through =>
      cases hswitched : through.switch with
      | none => simp [Beep.accepted, hswitched]
      | some switched =>
        cases switched with
        | error refusal => simp [Beep.accepted, hswitched]
        | ok switched =>
          simp only [hswitched, runTables_bind, runTables_pure, Option.some.injEq,
            Except.ok.injEq, exists_and_left, exists_eq_left']
          cases (key.beepOpeningWithin (SamplingLimits.reading scales).opening switched.packed
              switched.rest).runTables O with
          | none => simp [Beep.accepted]
          | some opened =>
            cases opened with
            | error refusal => simp [Beep.accepted]
            | ok output => simp [Beep.accepted]

/-- **What an accepted verifier opened**, against the oracles `O`, for a key, the limit `scales`
on the reads of a scale, the public inputs and the bytes of a proof: the proof that the bytes
decode to, what the ring switch left, the key's policy, the weights that the opening extended,
and what the opening left. -/
structure Key.Accepted (O : blake3.Tables) (key : Key) (scales : ℕ)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8)
    (proof : Proof) (switched : RingSwitch.Output) (policy : Beep.Policy)
    (extended : Array Fields.F128) (output : Beep.Output) : Prop where
  /-- The bytes decode for the key to the proof. -/
  decodes : key.decodeProof? bytes = some proof
  /-- The key takes the public inputs. -/
  takes : key.relation.acceptsInstance publicInputs = true
  /-- The verifier got to the ring switch, which accepted and left `switched`. -/
  switches : ∃ through,
    (key.ringSwitchOfBytes publicInputs bytes).runTables O = some (.ok through)
      ∧ through.switch = some (.ok switched)
  /-- The packed claim has the root of the proof's commitment. -/
  root : switched.packed.root = proof.root
  /-- It has the seed of the proof's mixer. -/
  mixerSeed : switched.packed.mixerSeed = proof.mixerSeed
  /-- It has the proof's binding evaluations. -/
  bindingValues : switched.packed.bindingValues = proof.bindingValues
  /-- The key has the policy. -/
  policy_eq : key.policy? = some policy
  /-- The packed claim has a weight for each data word of the policy, no more and no fewer. -/
  weights_size : switched.packed.weights.size = policy.dataWords
  /-- Those weights extended to the committed message, with the product of the field, within
  `scales` reads for a scale. -/
  extend_eq : Beep.Mask.extend (· * ·) policy.maskLayout
    (Beep.blake3Mixer switched.packed.mixerSeed) scales switched.packed.weights
      = .ok extended
  /-- The opening read what `Beep.Read` says of the packed claim, with the extended weights. -/
  read : Beep.Read (· * ·) O policy policy.firstSecurity policy.secondSecurity switched.packed
    extended.toList output.binding.points output.messages
  /-- The opening used up the bytes that the ring switch left. -/
  used : output.exchange.bytes = []

/-- **What an accepted verifier opened**, for any limit on the reads of a scale. If the verifier
within `SamplingLimits.reading scales` accepts the bytes of a proof, the bytes decode for the
key and the key takes the public inputs. The ring switch left a packed claim of that proof's
commitment, with a weight for each data word of the key's policy. The opening extended those
weights within `scales` reads for a scale and read what `Beep.Read` says with them, to the end
of the bytes that the ring switch left. -/
theorem Key.of_verifyWithin {O : blake3.Tables} {key : Key} {scales : ℕ}
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    (h : (key.verifyWithin (SamplingLimits.reading scales) publicInputs bytes).runTables O
      = true) :
    ∃ proof switched policy extended output,
      key.Accepted O scales publicInputs bytes proof switched policy extended output := by
  obtain ⟨through, switched, output, hrun, hswitched, hopening⟩ :=
    (Key.verifyWithin_reading_iff O key scales publicInputs bytes).mp h
  obtain ⟨hdecode, htakes, reduction, hstage⟩ := Key.of_ringSwitchOfBytes hrun hswitched
  obtain ⟨hroot, hseed, hvalues⟩ := Key.packed_of_ringSwitchUsing hstage
  have hwords := Key.dataWords?_of_ringSwitchUsing hstage
  cases hpolicy : key.policy? with
  | none =>
    unfold Key.beepOpeningWithin at hopening
    rw [hpolicy] at hopening
    exact absurd hopening (by simp [runTables_pure])
  | some policy =>
    obtain ⟨extended, hextended, hread, hbytes⟩ := Key.of_beepOpeningWithin hpolicy hopening
    rw [Key.dataWords?_of_policy? hpolicy, Option.some.injEq] at hwords
    exact ⟨through.through.through.proof, switched, policy, extended, output,
      { decodes := hdecode
        takes := htakes
        switches := ⟨through, hrun, hswitched⟩
        root := hroot
        mixerSeed := hseed
        bindingValues := hvalues
        policy_eq := hpolicy
        weights_size := hwords.symm
        extend_eq := hextended
        read := hread
        used := hbytes }⟩

/-- **That the seed of a proof finds every scale of the key's mask**, within the model's limit
on the reads of a scale: for the proof that the bytes decode to, the stream that the verifier's
mixer derives from the proof's seed never meets the bound on the reads of a scale. The proof
carries the seed, and the prover chose it. Bytes that are no proof have the property, and so
has every proof for a key with no policy.

It is a statement about BLAKE3 at one seed, which the honest prover's lemmas take of the honest
proof (`PQZcash/Hinoki/Complete/`). It is in no soundness theorem: those hold for every limit on
the reads of a scale. -/
def Key.FindsScalesOf (key : Key) (bytes : List UInt8) : Prop :=
  ∀ policy proof, key.policy? = some policy → key.decodeProof? bytes = some proof →
    Beep.Mask.visit policy.maskLayout (Beep.blake3Mixer proof.mixerSeed) Beep.bounds.scales
      ≠ .error .bound

end PQZcash.Hinoki

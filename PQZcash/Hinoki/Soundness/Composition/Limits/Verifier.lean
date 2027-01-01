module

public import PQZcash.Hinoki.Beep.Limits
public import PQZcash.Hinoki.Soundness.Composition.Limits.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Limits.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Limits.Opening
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStage

@[expose] public section

/-!
# A run that meets no limit is decided alike within any larger limits

The model's verifier refuses a proof that meets one of its four limits on a sample, where the
Rust samples on. This file says what such a run asks, and proves that nothing else separates
the model from a verifier that gives up later.

## The event

`MeetsLimit key O asked` says that a limit is met among the queries `asked`, against the
oracles `O`. It has a part for each loop whose samples come from an oracle:

* a challenge of the bit sumcheck: 3 samples in a row, from a valid state that starts a run,
  of which none is an element of the field;
* a prime of the BitZ reduction: 4,500 candidates in a row, from such a state, of which none
  is a prime that the last two absorbed messages do not hold;
* the positions of a level of the opening, for the first and for the second level of the
  key's policy: 2,048 samples from a valid state that starts a block, which leave fewer
  distinct positions than the level has queries.

The fourth loop reads a scale of the mask from the mixer's stream, which is not an oracle. It
has no part in the event: the verifier within larger limits is compared with the model at its
own limit on the reads of a scale (`SamplingLimits.reading`), and the two read the mask alike.

## The lemma

`verifyWithin_eq_verify_of_not_meetsLimit`: take any oracles `O`, a key with a short domain, and
limits that are at least the model's on the three samples from an oracle. If no limit is met among
the queries of the model at the same limit on the reads of a scale, the verifier within those limits
decides as that model does, and asks the same queries. The Rust's verifier is the one within limits
that its run does not meet, so on such a run it decides as the model does.

Nothing here is about a chance. The chance of the event in the game is in
`PQZcash/Hinoki/Soundness/Composition/Limits/Soundness.lean`.
-/

namespace PQZcash.Hinoki.Composition.Limits

open CompPoly PQZcash.Fields
open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **A limit is met among some queries**, against the oracles `O`: among `asked` there are 3
samples in a row of which none is a challenge of the bit sumcheck, or 4,500 candidates in a row
of which none will do for a prime, or 2,048 samples that leave a level of the key's opening
fewer positions than it has queries. Each run starts from a valid state. -/
def MeetsLimit (key : Key) (O : blake3.Tables) (asked : List blake3.Query) : Prop :=
  UnusableAmong notElement 16 (by decide) BitSumcheck.sampleAttempts O asked
    ∨ UnusableAmong notNewPrime 8 (by decide) Bitz.primeAttempts O asked
    ∨ ∃ policy, key.policy? = some policy
      ∧ ShortAmong policy.firstSecurity policy.secondSecurity Beep.bounds.samples O asked

/-- More queries keep a limit that is met. -/
theorem keptByMore_meetsLimit (key : Key) (O : blake3.Tables) : KeptByMore (MeetsLimit key O) := by
  rintro asked asked' (h | h | ⟨policy, hpolicy, h⟩) hsub
  · exact .inl (PassedAmong.mono h hsub)
  · exact .inr (.inl (PassedAmong.mono h hsub))
  · exact .inr (.inr ⟨policy, hpolicy, keptByMore_shortAmong _ _ _ O _ _ h hsub⟩)

/-- **The masked Pallas reduction leaves a valid transcript**, on the bytes of a proof and for
a key whose domain is shorter than `2 ^ 64` bytes. -/
theorem valid_of_pallasOfBytes {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {proof : Proof} {pallas : Pallas.Output}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (h : (key.pallasOfBytes publicInputs bytes).runTables O = some (.ok (proof, pallas))) :
    pallas.transcript.Valid := by
  rw [Key.runTables_pallasOfBytes, Option.map_eq_some_iff] at h
  obtain ⟨⟨decoded, start⟩, hstart, h⟩ := h
  obtain ⟨-, -, hstarted⟩ := Key.of_startOfBytes hstart
  dsimp only at h
  cases hreduction : (key.pallasReduction publicInputs decoded start).runTables O with
  | error exchange =>
    rw [hreduction] at h
    exact absurd h (by simp [Except.map])
  | ok output =>
    rw [hreduction] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact valid_of_pallasReduction hdomain hstarted hreduction

variable {key : Key} {O : blake3.Tables} {limits : SamplingLimits}

/-- The verifier through the bit sumcheck agrees with the one within larger limits, unless a
limit is met. -/
theorem bitSumcheckOfBytesWithin_agrees (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits) (publicInputs : List (List Fp))
    (bytes : List UInt8) :
    AgreeUnless O (MeetsLimit key O)
      (key.bitSumcheckOfBytesWithin (.reading limits.opening.scales) publicInputs bytes)
      (key.bitSumcheckOfBytesWithin limits publicInputs bytes) := by
  unfold Key.bitSumcheckOfBytesWithin
  refine AgreeUnless.bind (keptByMore_meetsLimit key O) (AgreeUnless.refl _ _ _) ?_
  cases hpallas : (key.pallasOfBytes publicInputs bytes).runTables O with
  | none => exact AgreeUnless.refl _ _ _
  | some result =>
    cases result with
    | error exchange => exact AgreeUnless.refl _ _ _
    | ok reduced =>
      obtain ⟨proof, pallas⟩ := reduced
      exact AgreeUnless.bind (keptByMore_meetsLimit key O)
        ((bitSumcheckWithin_agrees O key (by decide) hle.1 _ _
          (valid_of_pallasOfBytes hdomain hpallas)).of_hit_imp fun _ hhit => .inl hhit)
        (AgreeUnless.refl _ _ _)

/-- The verifier through the BitZ reduction agrees with the one within larger limits, unless a
limit is met. -/
theorem bitzOfBytesWithin_agrees (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits) (publicInputs : List (List Fp))
    (bytes : List UInt8) :
    AgreeUnless O (MeetsLimit key O) (key.bitzOfBytesWithin (.reading limits.opening.scales)
        publicInputs bytes)
      (key.bitzOfBytesWithin limits publicInputs bytes) := by
  unfold Key.bitzOfBytesWithin
  refine AgreeUnless.bind (keptByMore_meetsLimit key O)
    (bitSumcheckOfBytesWithin_agrees hdomain hle publicInputs bytes) ?_
  cases (key.bitSumcheckOfBytesWithin (.reading limits.opening.scales) publicInputs
      bytes).runTables O with
  | none => exact AgreeUnless.refl _ _ _
  | some result =>
    cases result with
    | error exchange => exact AgreeUnless.refl _ _ _
    | ok through =>
      dsimp only
      cases through.bits with
      | error stopped => exact AgreeUnless.refl _ _ _
      | ok bits =>
        exact AgreeUnless.bind (keptByMore_meetsLimit key O)
          ((bitzReductionUsing_agrees O key Bitz.claimOf (by decide) hle.2.1 _ _ _ _).of_hit_imp
            fun _ hhit => .inr (.inl hhit))
          (AgreeUnless.refl _ _ _)

/-- The verifier through the ring switch agrees with the one within larger limits, unless a
limit is met. -/
theorem ringSwitchOfBytesWithin_agrees (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits) (publicInputs : List (List Fp))
    (bytes : List UInt8) :
    AgreeUnless O (MeetsLimit key O) (key.ringSwitchOfBytesWithin (.reading limits.opening.scales)
        publicInputs bytes)
      (key.ringSwitchOfBytesWithin limits publicInputs bytes) := by
  unfold Key.ringSwitchOfBytesWithin
  exact AgreeUnless.bind (keptByMore_meetsLimit key O)
    (bitzOfBytesWithin_agrees hdomain hle publicInputs bytes) (AgreeUnless.refl _ _ _)

/-- The verifier through the opening agrees with the one within larger limits, unless a limit
is met. -/
theorem beepOfBytesWithin_agrees (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits) (publicInputs : List (List Fp))
    (bytes : List UInt8) :
    AgreeUnless O (MeetsLimit key O) (key.beepOfBytesWithin (.reading limits.opening.scales)
        publicInputs bytes)
      (key.beepOfBytesWithin limits publicInputs bytes) := by
  unfold Key.beepOfBytesWithin
  refine AgreeUnless.bind (keptByMore_meetsLimit key O)
    (ringSwitchOfBytesWithin_agrees hdomain hle publicInputs bytes) ?_
  cases hrun : (key.ringSwitchOfBytesWithin (.reading limits.opening.scales) publicInputs
      bytes).runTables O with
  | none => exact AgreeUnless.refl _ _ _
  | some result =>
    cases result with
    | error exchange => exact AgreeUnless.refl _ _ _
    | ok through =>
      dsimp only
      cases hswitch : through.switch with
      | none => exact AgreeUnless.refl _ _ _
      | some switch =>
        cases switch with
        | error refusal => exact AgreeUnless.refl _ _ _
        | ok switched =>
          cases hpolicy : key.policy? with
          | none =>
            unfold Key.beepOpeningWithin
            rw [hpolicy]
            exact AgreeUnless.refl _ _ _
          | some policy =>
            exact AgreeUnless.bind (keptByMore_meetsLimit key O)
              ((beepOpeningWithin_agrees O key hpolicy
                (few := (SamplingLimits.reading limits.opening.scales).opening)
                (show 0 < Beep.bounds.samples by decide) hle.2.2 rfl _ _).of_hit_imp
                fun _ hhit => .inr (.inr ⟨policy, hpolicy, hhit⟩))
              (AgreeUnless.refl _ _ _)

/-- **The verifier agrees with the verifier within larger limits, unless a limit is met.**
Against fixed oracles, for a key with a short domain, the verifier within limits that are at
least the model's on the three samples from an oracle decides as the model at the same limit on
the reads of a scale (`SamplingLimits.reading`) does, and asks the same queries, unless a limit
is met among the queries of the model. -/
theorem verifyWithin_agrees (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits) (publicInputs : List (List Fp))
    (bytes : List UInt8) :
    AgreeUnless O (MeetsLimit key O)
      (key.verifyWithin (.reading limits.opening.scales) publicInputs bytes)
      (key.verifyWithin limits publicInputs bytes) := by
  unfold Key.verifyWithin
  exact AgreeUnless.bind (keptByMore_meetsLimit key O)
    (beepOfBytesWithin_agrees hdomain hle publicInputs bytes) (AgreeUnless.refl _ _ _)

/-- **A run that meets no limit is decided alike within any larger limits.** Take any oracles,
a key with a short domain, and limits that are at least the model's on the three samples from an
oracle. If no limit is met among the queries that the model asks at the same limit on the reads
of a scale, then the verifier within those limits gives the model's decision, and asks the same
queries in the same order.

The limits are all that the model adds to the Rust's verifier, so this covers what the Rust can
do differently: a run on which they differ meets a limit on a sample from an oracle. -/
theorem verifyWithin_eq_verify_of_not_meetsLimit (hdomain : key.header.domain.length < 2 ^ 64)
    (hle : SamplingLimits.verifier.Within limits) (publicInputs : List (List Fp))
    (bytes : List UInt8)
    (hnone : ¬MeetsLimit key O
      ((key.verifyWithin (.reading limits.opening.scales) publicInputs bytes).queries O)) :
    (key.verifyWithin limits publicInputs bytes).runTables O
        = (key.verifyWithin (.reading limits.opening.scales) publicInputs bytes).runTables O
      ∧ (key.verifyWithin limits publicInputs bytes).queries O
        = (key.verifyWithin (.reading limits.opening.scales) publicInputs bytes).queries O :=
  (verifyWithin_agrees hdomain hle publicInputs bytes).resolve_right hnone

end PQZcash.Hinoki.Composition.Limits

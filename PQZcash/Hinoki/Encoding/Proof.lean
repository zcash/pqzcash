module

public import PQZcash.Hinoki.Encoding.Opening

@[expose] public section

/-!
# A proof that the verifier accepts has one encoding

`Key.verify` decodes the frame of a proof (`Key.decodeProof?`) and then runs its stages on the
three streams of the proof. Each stage absorbs what it decodes into its transcript, which keeps a
log of every step. This file puts together the theorems of the stages
(`PQZcash/Hinoki/Encoding/`): two proofs that the verifier accepts for the same statement,
against the same oracles, that decode to the same frame and whose stages absorbed the same, are
the same bytes.

* `Decoded`, `decodedOf`: what a run of the verifier decoded: the frame of the proof, and the
  transcripts that the four stages which read a stream leave.
* `of_verify`: an accepted run, stage by stage.
* `eq_of_verify`: **two accepted runs that decoded the same were on the same bytes.**

## What is proved, and what is not

Proved: the statements above, for any key and any oracles. Not said: anything about two proofs
that decode to different values, for which the verifier may accept both.
-/

namespace PQZcash.Hinoki.Encoding

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **An accepted run of the verifier, stage by stage**: the decoded proof, the circuit
transcript after the first proof of work, what the masked Pallas reduction, the bit sumcheck, the
BitZ reduction and the ring switch left, the key's policy, and what the opening left, which used
its stream up. -/
theorem of_verify {O : blake3.Tables} {key : Key}
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    (h : (key.verify publicInputs bytes).runTables O = true) :
    ∃ (proof : Proof) (t : Transcript) (pallas : Pallas.Output) (bits : BitSumcheck.Output)
      (reduction : Bitz.Reduction) (switched : RingSwitch.Output) (policy : Beep.Policy)
      (output : Beep.Output),
      key.decodeProof? bytes = some proof
      ∧ (Verifier.start key.header publicInputs proof).runTables O = some t
      ∧ (key.pallasReduction publicInputs proof t).runTables O = .ok pallas
      ∧ (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O = .ok bits
      ∧ (key.bitzReduction pallas.claim bits.terminal proof bits.transcript).runTables O
        = some (.ok reduction)
      ∧ (key.ringSwitch reduction proof).runTables O = some (.ok switched)
      ∧ key.policy? = some policy
      ∧ (Beep.runExchange Fields.F128.mulFast Beep.blake3Mixer Beep.bounds policy
          policy.firstSecurity policy.secondSecurity switched.packed switched.rest).runTables O
        = .ok output
      ∧ output.exchange.bytes = []
      ∧ (key.beepOfBytes publicInputs bytes).runTables O
        = some (.ok { through := { through := { through := { proof := proof, pallas := pallas
                                                             bits := .ok bits }
                                                reduction := some (.ok reduction) }
                                   switch := some (.ok switched) }
                      opening := some (.ok output) }) := by
  rw [Key.runTables_verify] at h
  cases hrun : (key.beepOfBytes publicInputs bytes).runTables O with
  | none => rw [hrun] at h; exact absurd h (by simp [Beep.accepted])
  | some result =>
    cases result with
    | error exchange => rw [hrun] at h; exact absurd h (by simp [Beep.accepted])
    | ok run =>
      rw [hrun] at h
      cases hopening : run.opening with
      | none => simp [Beep.accepted, hopening] at h
      | some opened =>
        cases opened with
        | error refusal => simp [Beep.accepted, hopening] at h
        | ok output =>
          rw [Key.runTables_beepOfBytes, Option.map_eq_some_iff] at hrun
          obtain ⟨result, hswitchRun, hresult⟩ := hrun
          cases result with
          | error exchange => exact absurd hresult (by simp [Except.map])
          | ok through =>
            simp only [Except.map, Except.ok.injEq] at hresult
            subst hresult
            dsimp only at hopening
            cases hswitch : through.switch with
            | none => rw [hswitch] at hopening; exact absurd hopening (by simp)
            | some switchResult =>
              cases switchResult with
              | error refusal => rw [hswitch] at hopening; exact absurd hopening (by simp)
              | ok switched =>
                rw [hswitch] at hopening
                dsimp only at hopening
                cases hpolicy : key.policy? with
                | none =>
                  unfold Key.beepOpening Key.beepOpeningWithin at hopening
                  rw [hpolicy] at hopening
                  exact absurd hopening (by simp [runTables_pure])
                | some policy =>
                  have hopening₀ := hopening
                  unfold Key.beepOpening at hopening
                  rw [Key.runTables_beepOpeningWithin O hpolicy, Option.some.injEq] at hopening
                  -- the stages up to the ring switch
                  rw [Key.runTables_ringSwitchOfBytes, Option.map_eq_some_iff] at hswitchRun
                  obtain ⟨result, hbitz, hthrough⟩ := hswitchRun
                  cases result with
                  | error exchange => exact absurd hthrough (by simp [Except.map])
                  | ok bz =>
                    simp only [Except.map, Except.ok.injEq] at hthrough
                    subst hthrough
                    dsimp only at hswitch
                    cases hreduction : bz.reduction with
                    | none => rw [hreduction] at hswitch; exact absurd hswitch (by simp)
                    | some reductionResult =>
                      cases reductionResult with
                      | error refusal =>
                        rw [hreduction] at hswitch; exact absurd hswitch (by simp)
                      | ok reduction =>
                        rw [hreduction] at hswitch
                        dsimp only at hswitch
                        rw [Key.runTables_bitzOfBytes, Option.map_eq_some_iff] at hbitz
                        obtain ⟨result, hbits, hbz⟩ := hbitz
                        cases result with
                        | error exchange => exact absurd hbz (by simp [Except.map])
                        | ok bs =>
                          simp only [Except.map, Except.ok.injEq] at hbz
                          subst hbz
                          dsimp only at hreduction hswitch
                          cases hbitsResult : bs.bits with
                          | error t =>
                            rw [hbitsResult] at hreduction
                            exact absurd hreduction (by simp)
                          | ok bitsOut =>
                            rw [hbitsResult] at hreduction
                            dsimp only at hreduction
                            rw [Key.runTables_bitSumcheckOfBytes, Option.map_eq_some_iff] at hbits
                            obtain ⟨result, hpallas, hbs⟩ := hbits
                            cases result with
                            | error exchange => exact absurd hbs (by simp [Except.map])
                            | ok left =>
                              obtain ⟨proof, pallas⟩ := left
                              simp only [Except.map, Except.ok.injEq] at hbs
                              subst hbs
                              dsimp only at hreduction hswitch hbitsResult
                              rw [Key.runTables_pallasOfBytes, Option.map_eq_some_iff] at hpallas
                              obtain ⟨⟨decoded, t⟩, hstart, hpallas⟩ := hpallas
                              obtain ⟨hdecode, -, hstartRun⟩ := Key.of_startOfBytes hstart
                              dsimp only at hpallas
                              cases hpr :
                                  (key.pallasReduction publicInputs decoded t).runTables O with
                              | error exchange =>
                                rw [hpr] at hpallas; exact absurd hpallas (by simp [Except.map])
                              | ok pallas' =>
                                rw [hpr] at hpallas
                                simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hpallas
                                obtain ⟨rfl, rfl⟩ := hpallas
                                refine ⟨decoded, t, pallas', bitsOut, reduction, switched, policy,
                                  output, hdecode, hstartRun, hpr, hbitsResult, hreduction,
                                  hswitch, rfl, hopening, ?_, ?_⟩
                                · obtain ⟨-, -, -, -, hused⟩ := Beep.of_runExchange hopening
                                  exact hused
                                · dsimp only
                                  simp only [hbitsResult, hreduction, hswitch, hopening₀]

/-! ## What a run decoded -/

/-- **What a run of the verifier decoded**: the frame of the proof, which is decoded as it is,
and for each of the four stages that read a stream, the transcript that it leaves. A transcript
is the log of what its stage absorbed and sampled, and against fixed oracles what it sampled is
fixed by what it absorbed before; so two equal transcripts are two runs that absorbed the same
values, in the same order. -/
structure Decoded where
  /-- The Merkle root of the witness commitment. -/
  root : Vector UInt8 32
  /-- The seed of the mask mixer. -/
  mixerSeed : Vector UInt8 32
  /-- The two binding evaluations. -/
  bindingValues : Vector UInt8 32
  /-- The nonce of the first proof of work. -/
  nonce : UInt64
  /-- The fp64 bit sumcheck. -/
  bits : BitSumcheckProof
  /-- The circuit transcript after the masked Pallas reduction: what it read of the Pallas
  stream. -/
  pallas : Transcript
  /-- The transcript of the BitZ reduction: what it read of the reduction stream. -/
  reduction : Transcript
  /-- The transcript of the ring switch: what it read of the opening stream. -/
  ringSwitch : Transcript
  /-- The transcript of the opening: what it read of the rest of the opening stream. -/
  opening : Transcript

/-- What a run of the verifier that got through every stage decoded, and `none` for a run that
was refused. -/
def decodedOfRun (run : Beep.Run) : Option Decoded :=
  match run.through.through.reduction, run.through.switch, run.opening with
  | some (.ok reduction), some (.ok switched), some (.ok output) =>
    some { root := run.through.through.through.proof.root
           mixerSeed := run.through.through.through.proof.mixerSeed
           bindingValues := run.through.through.through.proof.bindingValues
           nonce := run.through.through.through.proof.nonce
           bits := run.through.through.through.proof.bits
           pallas := run.through.through.through.pallas.transcript
           reduction := reduction.exchange.transcript
           ringSwitch := switched.transcript
           opening := output.exchange.transcript }
  | _, _, _ => none

/-- **What the verifier decoded from the bytes of a proof**, against the oracles `O`, for a key
and the public inputs; `none` if a stage refused. -/
def decodedOf (O : blake3.Tables) (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Option Decoded :=
  match (key.beepOfBytes publicInputs bytes).runTables O with
  | some (.ok run) => decodedOfRun run
  | _ => none

/-- What the ring switch of a key that accepted ran: the stage on the key's setup. -/
theorem of_ringSwitch {O : blake3.Tables} {key : Key} {reduction : Bitz.Reduction}
    {proof : Proof} {switched : RingSwitch.Output}
    (h : (key.ringSwitch reduction proof).runTables O = some (.ok switched)) :
    ∃ setup : RingSwitch.Setup, key.ringSwitchSetup? = some setup
      ∧ (RingSwitch.run Fields.F128.mulFast setup (setup.answers RingSwitch.Circuit.answer)
          key.frame key.relation.compactWork proof reduction.exchange.context
          reduction.claim).runTables O = .ok switched := by
  unfold Key.ringSwitch Key.ringSwitchUsing at h
  cases hsetup : key.ringSwitchSetup? with
  | none =>
    rw [hsetup] at h
    exact absurd h (by simp [runTables_pure])
  | some setup =>
    rw [hsetup] at h
    dsimp only at h
    rw [runTables_bind, runTables_pure, Option.some.injEq] at h
    exact ⟨setup, rfl, h⟩

/-- What the BitZ reduction of a key that accepted ran: the exchange on the key's layout, and the
claim from what it read. -/
theorem of_bitzReduction {O : blake3.Tables} {key : Key} {pallas : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {proof : Proof} {circuit : Transcript}
    {reduction : Bitz.Reduction}
    (h : (key.bitzReduction pallas terminal proof circuit).runTables O = some (.ok reduction)) :
    ∃ layout : BitzLayout, key.bitz? = some layout
      ∧ (Bitz.runExchange Bitz.primeAttempts layout
          (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)) key.frame
          key.relation.compactWork proof circuit).runTables O = .ok reduction.exchange
      ∧ reduction.claim
        = Bitz.claimOf layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)
          reduction.exchange.messages := by
  cases hlayout : key.bitz? with
  | none =>
    unfold Key.bitzReduction Key.bitzReductionWithin Key.bitzReductionUsing at h
    rw [hlayout] at h
    exact absurd h (by simp [runTables_pure])
  | some layout =>
    unfold Key.bitzReduction at h
    rw [Key.runTables_bitzReductionWithin O hlayout, Option.some.injEq] at h
    cases hrun : (Bitz.runExchange Bitz.primeAttempts layout
        (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)) key.frame
        key.relation.compactWork proof circuit).runTables O with
    | error refusal =>
      rw [hrun] at h
      exact absurd h (by simp [Except.map])
    | ok output =>
      rw [hrun] at h
      simp only [Except.map, Except.ok.injEq] at h
      rw [← h]
      exact ⟨layout, rfl, hrun, rfl⟩

/-- **A proof that the verifier accepts has one encoding.** Take two byte strings that
`Key.verify` accepts for the same key and the same public inputs, against the same oracles. If
the verifier decoded the same from both (`decodedOf`), the two strings are the same bytes.

What is the same in the two runs:
* the statement (the key and the public inputs) and the oracles, since the verifier and what it
  samples depend on them;
* the frame of the proof (the root, the mixer seed, the binding evaluations, the nonce and the
  bit sumcheck), which is decoded as it is and is the input of every stage;
* the transcript that each of the four stages that read a stream leaves: that the two runs
  absorbed the same values, in the same order. A stage reads its stream into values that it
  absorbs (the Pallas elements and nonces of the third stage, the integers, elements and nonces
  of the fifth, the elements and nonces of the ring switch and the opening, and the rows of the
  final level, which the opening absorbs with the lane that the stream leaves out put back), so
  this is that the stages decoded the same values. The values themselves are not returned by
  the stages, so the transcripts stand for them.

From these, each stage starts from the same input in the two runs, consumed the same bytes of its
stream, and used it up.

Some of these equalities follow from others: the circuit transcript after the third stage has
absorbed the root, the mixer seed, the binding evaluations and the nonce, and the ring switch's
transcript has absorbed the whole reduction stream. They are kept, so that the hypothesis is that
the verifier decoded the same values, each where it decodes it. -/
theorem eq_of_verify {O : blake3.Tables} {key : Key}
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes bytes' : List UInt8}
    (h : (key.verify publicInputs bytes).runTables O = true)
    (h' : (key.verify publicInputs bytes').runTables O = true)
    (hdecoded : decodedOf O key publicInputs bytes = decodedOf O key publicInputs bytes') :
    bytes = bytes' := by
  obtain ⟨proof, t, pallas, bits, reduction, switched, policy, output, hdecode, hstart, hpallas,
    hbits, hreduction, hswitch, hpolicy, hopening, hused, hrun⟩ := of_verify h
  obtain ⟨proof', t', pallas', bits', reduction', switched', policy', output', hdecode', hstart',
    hpallas', hbits', hreduction', hswitch', hpolicy', hopening', hused', hrun'⟩ := of_verify h'
  rw [decodedOf, decodedOf, hrun, hrun'] at hdecoded
  simp only [decodedOfRun, Option.some.injEq, Decoded.mk.injEq] at hdecoded
  obtain ⟨hroot, hseed, hvalues, hnonce, hbitsEq, hpallasT, hreductionT, hswitchT, hopeningT⟩ :=
    hdecoded
  rw [hpolicy, Option.some.injEq] at hpolicy'
  subst hpolicy'
  -- The start: the circuit transcript after the first proof of work.
  have hstartEq : Verifier.start key.header publicInputs proof
      = Verifier.start key.header publicInputs proof' := by
    simp only [Verifier.start, Verifier.circuitTranscript, Verifier.header, hroot, hseed,
      hvalues, hnonce]
  rw [← hstartEq, hstart, Option.some.injEq] at hstart'
  subst hstart'
  -- The masked Pallas reduction.
  have hpallasStream := pallas_eq_of_pallasReduction hpallas hpallas' hpallasT
  have hpallasEq : key.pallasReduction publicInputs proof t
      = key.pallasReduction publicInputs proof' t := by
    unfold Key.pallasReduction
    rw [hpallasStream]
  rw [← hpallasEq, hpallas, Except.ok.injEq] at hpallas'
  subst hpallas'
  -- The bit sumcheck.
  have hbitsRun : (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O
      = (key.bitSumcheck pallas.batch.words proof' pallas.transcript).runTables O := by
    rw [Key.bitSumcheck, Key.bitSumcheck, Key.runTables_bitSumcheckWithin,
      Key.runTables_bitSumcheckWithin, hbitsEq]
  rw [← hbitsRun, hbits, Except.ok.injEq] at hbits'
  subst hbits'
  -- The BitZ reduction.
  obtain ⟨layout, hlayout, hexchange, hclaim⟩ := of_bitzReduction hreduction
  obtain ⟨layout', hlayout', hexchange', hclaim'⟩ := of_bitzReduction hreduction'
  rw [hlayout, Option.some.injEq] at hlayout'
  subst hlayout'
  rw [← hbitsEq] at hexchange' hclaim'
  have hreductionStream := reduction_eq_of_runExchange hexchange hexchange' hroot hseed hvalues
    hreductionT
  have hexchangeEq : Bitz.runExchange Bitz.primeAttempts layout
      (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas.claim bits.terminal proof.bits))
      key.frame key.relation.compactWork proof bits.transcript
      = Bitz.runExchange Bitz.primeAttempts layout
      (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas.claim bits.terminal proof.bits))
      key.frame key.relation.compactWork proof' bits.transcript := by
    unfold Bitz.runExchange Bitz.header
    rw [hroot, hseed, hvalues, hreductionStream]
  rw [← hexchangeEq, hexchange, Except.ok.injEq] at hexchange'
  have hreductionEq : reduction = reduction' := by
    cases reduction
    cases reduction'
    simp only at hexchange' hclaim hclaim'
    subst hexchange'
    rw [hclaim, hclaim']
  subst hreductionEq
  -- The ring switch.
  obtain ⟨setup, hsetup, hswitchRun⟩ := of_ringSwitch hswitch
  obtain ⟨setup', hsetup', hswitchRun'⟩ := of_ringSwitch hswitch'
  rw [hsetup, Option.some.injEq] at hsetup'
  subst hsetup'
  obtain ⟨hpacked, c, hc, hc'⟩ := opening_of_ringSwitchRun hswitchRun hswitchRun' hroot hseed
    hvalues hreductionStream hswitchT
  -- The opening.
  rw [← hpacked] at hopening'
  have hrest := rest_eq_of_runExchange hopening hopening' hused hused' hopeningT
  have hopeningStream : proof.opening = proof'.opening := by rw [hc, hc', hrest]
  -- The proof, and its bytes.
  have hproof : proof = proof' := by
    cases proof
    cases proof'
    rw [Proof.mk.injEq]
    exact ⟨hroot, hseed, hvalues, hnonce, hpallasStream, hbitsEq, hreductionStream,
      hopeningStream⟩
  subst hproof
  obtain ⟨-, -, hbytes, -⟩ := Key.decodeProof?_eq_some_iff.mp hdecode
  obtain ⟨-, -, hbytes', -⟩ := Key.decodeProof?_eq_some_iff.mp hdecode'
  rw [hbytes, hbytes']

end PQZcash.Hinoki.Encoding

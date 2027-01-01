module

public import PQZcash.Hinoki.Complete.BitSumcheck
public import PQZcash.Hinoki.Complete.KeySetup
public import PQZcash.Hinoki.Complete.LastStages
public import PQZcash.Hinoki.Complete.PallasStage
public import PQZcash.Hinoki.Complete.Start
public import PQZcash.Hinoki.Soundness.Composition.Verifier
public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Bitz

@[expose] public section

/-!
# The verifier accepts an honest prover, from its fifth stage on

`Key.verify` runs seven stages on the bytes of a proof. This file joins the completeness of the
last two (`Complete.Key.lastStages_accept`) to the verifier's own run of the stages before them,
with the fifth stage, the BitZ reduction, as one named hypothesis (`BitzStageAccepts`), in the form
that the completeness of that stage has: from what the bit sumcheck left, the verifier's
`Key.bitzReduction` accepts the proof's reduction stream, and the claim that it leaves holds of the
committed message (`RingSwitch.Join.BitzHolds`). `Complete.Key.verify_accepts_honest`
(`HonestProof.lean`) discharges it for the honest proof from `bitzReduction_complete`.

* `Key.verify_of_stages`: the verifier accepts if its stages do, one after another, on what each
  left.
* `Key.verify_accepts_of_bitSumcheck`: for bytes on which the verifier's run through the bit
  sumcheck accepts, if the fifth stage accepts with a claim that holds of the committed message,
  and the proof's opening stream is the honest prover's for what the fifth stage left
  (`OpeningHonest`), the verifier accepts.
* `Key.verify_accepts_of_start`: the same from the verifier's start on. The third and the fourth
  stage are `complete-front`'s (`Complete.pallasReduction_complete`,
  `Complete.bitSumcheck_complete`): if the proof's Pallas stream and bit sumcheck are what their
  honest provers send and those provers are not stopped, the verifier's run through the bit
  sumcheck accepts, with the claim that the fifth stage takes (`Bitz.Join.BitSumcheckClaim`).
* `Key.verify_accepts`: the whole verifier, on the bytes of the honest proof (`Proof.encode`), for
  a committed message of which the key's relation holds (`Composition.relationOf`, the relation of
  the soundness theorems). The first two stages are `complete-front`'s
  (`Complete.Key.startOfBytes_complete`): the proof decodes from its bytes if it has the key's
  shape, and the start accepts if the key takes the public inputs and the nonce passes.

## The conditions of the run

The final statement takes every condition of the honest prover's runs as a hypothesis: for the
last two stages, the conditions that their provers collect (`Stream.Sent.ok`, `BeepStream.Sent.ok`:
each nonce passes at the transcript that the run reaches, the sacrifice challenge of the ring
switch and the first fold challenge of the opening are not zero, and the positions of each level
are found within the limit on samples); for the fifth stage, that it accepts. This is the form of
the last two stages, and the form "accepts, or the honest prover stopped at a state of a list" of
the stages before converts to it: their honest prover stops only at such a state, so that it does
not is a condition of its run.

## What is not proved here

* The fifth stage: `BitzStageAccepts` is a hypothesis here, for what the fourth stage leaves;
  `Key.verify_accepts_honest` discharges it for the honest proof.
* That the honest streams have the key's lengths (`Proof.HasShape`, `Proof.Encodable`): a
  hypothesis of `Key.verify_accepts`, which counting the bytes that each honest prover writes would
  discharge.
* That bytes exist on which all the hypotheses hold at once: the proof's streams are defined from
  the transcripts of the stages before them, which do not read those streams, but that the
  verifier's stages do not read the later streams is not proved here.
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-- **The verifier accepts if its stages do**: if the verifier's run through the bit sumcheck
accepts the bytes, the BitZ reduction accepts what it left, the ring switch accepts what the
reduction left, and the opening accepts the packed claim and the bytes that the ring switch
left, then `Key.verify` accepts the bytes. -/
theorem Key.verify_of_stages (O : blake3.Tables) {key : Key}
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    {through : BitSumcheck.Run} {bits : BitSumcheck.Output} {reduction : Bitz.Reduction}
    {output : Output} {opening : Beep.Output}
    (hbits : (key.bitSumcheckOfBytes publicInputs bytes).runTables O = some (.ok through))
    (hbitsOk : through.bits = .ok bits)
    (hreduction : (key.bitzReduction through.pallas.claim bits.terminal through.proof
      bits.transcript).runTables O = some (.ok reduction))
    (hswitch : (key.ringSwitch reduction through.proof).runTables O = some (.ok output))
    (hopening : (key.beepOpening output.packed output.rest).runTables O = some (.ok opening)) :
    (key.verify publicInputs bytes).runTables O = true := by
  unfold PQZcash.Hinoki.Key.verify
  rw [runTables_bind, Key.runTables_beepOfBytes, Key.runTables_ringSwitchOfBytes,
    Key.runTables_bitzOfBytes, hbits]
  simp only [Option.map_some, Except.map]
  rw [hbitsOk]
  simp only [hreduction, hswitch, hopening, runTables_pure, Beep.accepted]

/-- **The fifth stage accepts the honest prover**, for what the verifier's run through the bit
sumcheck left: the verifier's BitZ reduction (`Key.bitzReduction`) accepts the proof's reduction
stream with a reduction whose claim holds of the committed message for the key's layout
(`RingSwitch.Join.BitzHolds`). The completeness of
the fifth stage gives it, for the honest prover's reduction stream and from the claim that the bit
sumcheck leaves (`Bitz.Join.BitSumcheckClaim`), where that prover is not stopped. -/
structure BitzStageAccepts (O : blake3.Tables) (key : Key) (layout : BitzLayout)
    (message : List F128) (through : BitSumcheck.Run) (bits : BitSumcheck.Output) where
  /-- What the fifth stage leaves. -/
  reduction : Bitz.Reduction
  /-- The verifier's fifth stage accepts with it. -/
  accepts : (key.bitzReduction through.pallas.claim bits.terminal through.proof
    bits.transcript).runTables O = some (.ok reduction)
  /-- Its claim holds of the committed message, for the key's layout. -/
  holds : RingSwitch.Join.BitzHolds layout reduction.claim message

/-- **The proof's opening stream is the honest prover's**, for what the fifth stage left, with what
the last two stages take of it (`Key.lastStages_accept`): the weights of the packed claim of the
ring switch's honest run extend, the proof's binding values are the evaluations of the committed
message hidden under the pads at the binding points, the proof's root is the honest commitment to
the rows of the code of that message, the opening stream is the honest prover of the ring switch's
and then the honest prover of the opening's, and the conditions of the two runs hold. -/
structure OpeningHonest (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (key : Key)
    (setup : Setup) (p : Beep.Policy) (message : List F128) (pad : ℕ → F128) (proof : Proof)
    (reduction : Bitz.Reduction) where
  /-- The packed claim's weights, extended to the committed message. -/
  extended : Array F128
  /-- The salts of the rows of the first level. -/
  firstSalt : ℕ → Digest
  /-- The salts of the rows of the second level. -/
  secondSalt : ℕ → Digest
  /-- The weights extend. -/
  extend : Beep.Mask.extend (· * ·) p.maskLayout (Beep.blake3Mixer proof.mixerSeed)
    Beep.bounds.scales (honestPacked O nonce key setup reduction message proof).weights
    = .ok extended
  /-- The binding values are the committed message's evaluations at the binding points. -/
  binding : Beep.evaluationsAt p ((Beep.bindingPoints p
      (honestPacked O nonce key setup reduction message proof)).runTables O).points
    (Opening.honestMessage p proof.mixerSeed pad message) = Beep.bindingClaims proof.bindingValues
  /-- The root is the honest commitment. -/
  root : proof.root = Opening.tree O (Opening.rowLeaf O firstSalt
    (Opening.firstRow p (Opening.honestMessage p proof.mixerSeed pad message)))
    p.firstSecurity.positions.log2 0
  /-- The opening stream is the two honest provers'. -/
  opening : proof.opening = (ringSwitchSent O nonce key setup reduction message proof).bytes
    ++ (openingSent O nonce p (honestPacked O nonce key setup reduction message proof) extended
      (Opening.honestMessage p proof.mixerSeed pad message) firstSalt secondSalt).bytes
  /-- The conditions of the two runs hold. -/
  ok : (ringSwitchSent O nonce key setup reduction message proof).ok
    ∧ (openingSent O nonce p (honestPacked O nonce key setup reduction message proof) extended
      (Opening.honestMessage p proof.mixerSeed pad message) firstSalt secondSalt).ok

/-- **The verifier accepts an honest prover, from its fifth stage on.** Fix the oracles, the honest
prover's nonces, a key with a layout of the BitZ reduction, a setup for the ring switch and a policy
that passes the check of its levels, and the committed message. Let the verifier's run through the
bit sumcheck accept the bytes of a proof, and the fifth stage accept the honest prover with a claim
that holds of the message (`BitzStageAccepts`). Let the proof's opening stream be the honest
prover's for what the fifth stage left, under the conditions of the last two stages
(`OpeningHonest`). Then `Key.verify` accepts the bytes. -/
theorem Key.verify_accepts_of_bitSumcheck (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    {key : Key} {layout : BitzLayout} (hlayoutKey : key.bitz? = some layout) {setup : Setup}
    (hsetup : key.ringSwitchSetup? = some setup) {p : Beep.Policy}
    (hpolicy : key.policy? = some p) (hlevels : p.levelsCheck = true)
    (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    {message : List F128} (hdata : message.length = p.dataWords)
    (hbinary : RingSwitch.Join.BinaryHolds setup.circuit setup.masks.witnessWords message)
    (htriples : ∀ c, setup.circuit = some c →
      Bitz.TriplesHold
        (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : Complete.RingSwitch.BlindSquared setup message) (pad : ℕ → F128)
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    {through : BitSumcheck.Run} {bits : BitSumcheck.Output}
    (hbits : (key.bitSumcheckOfBytes publicInputs bytes).runTables O = some (.ok through))
    (hbitsOk : through.bits = .ok bits)
    (h5 : BitzStageAccepts O key layout message through bits)
    (hopening : OpeningHonest O nonce key setup p message pad through.proof h5.reduction) :
    (key.verify publicInputs bytes).runTables O = true := by
  have hclaim := (RingSwitch.Join.bitzHolds_iff_claimHolds hsetup hlayoutKey h5.reduction.claim
    message).mp h5.holds
  have harithmetic : h5.reduction.claim.maskWeights.size = setup.masks.gkr.words := by
    obtain ⟨layout', hlayout', -, hmasks⟩ := Key.of_ringSwitchSetup? hsetup
    rw [hlayoutKey, Option.some.injEq] at hlayout'
    subst hlayout'
    rw [hmasks]
    exact Key.masks_of_bitzReduction hlayoutKey h5.accepts
  obtain ⟨output, opening, hswitch, hopen⟩ := Key.lastStages_accept O nonce hsetup hpolicy hlevels
    hstop harithmetic hdata hclaim hbinary htriples hsquare pad hopening.extend
    hopening.binding hopening.root hopening.opening hopening.ok
  exact Key.verify_of_stages O hbits hbitsOk h5.accepts hswitch hopen

/-- **The verifier accepts an honest prover, from its third stage on.** Fix the oracles, the honest
prover's nonces, a key with a layout of the BitZ reduction, a setup for the ring switch and a policy
that passes the check of its levels, the committed bits and the committed message. Let the
verifier's start accept the bytes of a proof, with the proof and a transcript. Then:

* the third stage (the masked Pallas reduction) takes what `Complete.pallasReduction_complete`
  takes: the key's relation has a form for every product, its indices in range and its point
  selections even, the slots of the committed bits satisfy the relation's equations
  (`Pallas.EquationsHold`), and the triples of the pads are right; and the honest prover of the
  stage is not stopped, and the proof's Pallas stream is what it writes;
* the fourth stage (the bit sumcheck) takes what `Complete.bitSumcheck_complete` takes (the slots
  among the bits that it counts); and for what the third stage leaves, the honest prover of the
  stage is not stopped, and the proof's bit sumcheck is what it sends;
* the fifth stage accepts the honest prover, from what the fourth stage leaves
  (`BitzStageAccepts`, which `Key.verify_accepts_honest` discharges for the honest proof);
* the opening stream is the honest prover's for what the fifth stage leaves (`OpeningHonest`),
  with what the last two stages take of the key and of the committed message.

Then `Key.verify` accepts the bytes. -/
theorem Key.verify_accepts_of_start (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    {key : Key} {layout : BitzLayout} (hlayoutKey : key.bitz? = some layout) {setup : Setup}
    (hsetup : key.ringSwitchSetup? = some setup) {p : Beep.Policy}
    (hpolicy : key.policy? = some p) (hlevels : p.levelsCheck = true)
    (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    {proof : Proof} {t : Transcript}
    (hstart : (key.startOfBytes publicInputs bytes).runTables O = some (proof, t))
    {bit : ℕ → Bool} (hforms : Pallas.ProductsHaveForms key.relation)
    (hrange : key.relation.inRange = true)
    (heven : ∀ selection ∈ key.relation.selections.toList,
      Pallas.Lookup.EvenEquations selection)
    (hequations : Pallas.EquationsHold key.relation publicInputs
      (Bitz.Join.slotValues key.relation bit))
    (hpads : PallasTriples key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bit))
    (hpallas : ∃ result e', (honestPallasReduction O key publicInputs t
        (Bitz.Join.slotValues key.relation bit) (Bitz.Bridge.pallasPad layout bit)).result O
        (honestPallasStart key ((key.relation.batch publicInputs t).runTables O).2)
        = .ok (result, e') ∧ proof.pallas = e'.bytes)
    (hslots : Bitz.Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (hbitsStream : ∀ pallasOut : Pallas.Output,
      (key.pallasReduction publicInputs proof t).runTables O = .ok pallasOut →
      ∃ sent t', (honestBitSumcheck O key pallasOut.batch.words layout bit).result O
          pallasOut.transcript = .ok (sent, t')
        ∧ proof.bits = honestBits key.relation pallasOut.batch.words layout bit sent.rounds)
    {message : List F128} (hdata : message.length = p.dataWords)
    (hbinary : RingSwitch.Join.BinaryHolds setup.circuit setup.masks.witnessWords message)
    (htriples : ∀ c, setup.circuit = some c →
      Bitz.TriplesHold
        (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : Complete.RingSwitch.BlindSquared setup message) (pad : ℕ → F128)
    (h5 : ∀ (through : BitSumcheck.Run) (bits : BitSumcheck.Output),
      (key.bitSumcheckOfBytes publicInputs bytes).runTables O = some (.ok through) →
      through.bits = .ok bits →
      Bitz.Join.BitSumcheckClaim layout through.pallas.claim bits.terminal
        (honestColumns key.relation through.pallas.batch.words layout bit).toList bit →
      BitzStageAccepts O key layout message through bits)
    (hopening : ∀ (through : BitSumcheck.Run) (bits : BitSumcheck.Output),
      (key.bitSumcheckOfBytes publicInputs bytes).runTables O = some (.ok through) →
      through.bits = .ok bits → ∀ stage : BitzStageAccepts O key layout message through bits,
      OpeningHonest O nonce key setup p message pad through.proof stage.reduction) :
    (key.verify publicInputs bytes).runTables O = true := by
  -- The third stage.
  obtain ⟨result, e', hhonest, hstream⟩ := hpallas
  obtain ⟨pallasOut, hpallasRun, hclaim⟩ : ∃ pallasOut,
      (key.pallasReduction publicInputs proof t).runTables O = .ok pallasOut
        ∧ Bitz.Join.PallasClaim key.relation layout pallasOut bit := by
    rcases pallasReduction_complete O key publicInputs proof t layout bit hforms hrange heven
        hequations hpads with ⟨result', e'', out, hhonest', hrun, hclaim⟩ | ⟨s, hhonest', -⟩
    · have heq := hhonest.symm.trans hhonest'
      simp only [Except.ok.injEq, Prod.mk.injEq] at heq
      have hproof : ({ proof with pallas := e''.bytes } : Proof) = proof := by
        rw [← heq.2, ← hstream]
      rw [hproof] at hrun
      exact ⟨out, hrun, hclaim⟩
    · rw [hhonest] at hhonest'
      exact absurd hhonest' (by simp)
  -- The fourth stage.
  obtain ⟨sent, t', hbitsHonest, hbitsEq⟩ := hbitsStream pallasOut hpallasRun
  obtain ⟨bitsOut, hbitsRun, hbitsClaim⟩ : ∃ bitsOut,
      (key.bitSumcheck pallasOut.batch.words proof pallasOut.transcript).runTables O = .ok bitsOut
        ∧ Bitz.Join.BitSumcheckClaim layout pallasOut.claim bitsOut.terminal
          (honestColumns key.relation pallasOut.batch.words layout bit).toList bit := by
    rcases bitSumcheck_complete O key layout bit pallasOut proof hlayoutKey hslots hclaim with
      ⟨mixes, rounds, point, t'', out, hhonest', hrun, hclaim'⟩ | ⟨s, hhonest', -⟩
    · have heq := hbitsHonest.symm.trans hhonest'
      simp only [Except.ok.injEq, Prod.mk.injEq] at heq
      obtain ⟨sentBits, hsentBits⟩ : ∃ sentBits,
          sentBits = honestBits key.relation pallasOut.batch.words layout bit rounds := ⟨_, rfl⟩
      rw [← hsentBits] at hrun
      have hproof : ({ proof with bits := sentBits } : Proof) = proof := by
        rw [heq.1] at hbitsEq
        rw [hsentBits, ← hbitsEq]
      rw [hproof] at hrun
      exact ⟨out, hrun, hclaim'⟩
    · rw [hbitsHonest] at hhonest'
      exact absurd hhonest' (by simp)
  -- The verifier through the fourth stage.
  have hthrough : (key.bitSumcheckOfBytes publicInputs bytes).runTables O
      = some (.ok { proof := proof, pallas := pallasOut, bits := .ok bitsOut }) := by
    rw [Key.runTables_bitSumcheckOfBytes, Key.runTables_pallasOfBytes, hstart]
    simp only [Option.map_some, hpallasRun, Except.map, hbitsRun]
  have stage := h5 _ bitsOut hthrough rfl hbitsClaim
  exact Key.verify_accepts_of_bitSumcheck O nonce hlayoutKey hsetup hpolicy hlevels hstop
    hdata hbinary htriples hsquare pad hthrough rfl stage (hopening _ _ hthrough rfl stage)

/-- **The transcript that the verifier's start leaves** for a proof, against the oracles: the
circuit transcript after its header, the seed that it samples, and the proof's nonce. -/
def startTranscript (O : blake3.Tables) (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (proof : Proof) : Transcript :=
  (((Verifier.circuitTranscript key.header publicInputs proof).sample 32).runTables O).2.absorb
    (CompPoly.DelimitedCodec.encodeU64 proof.nonce.toNat)

/-- **Hinoki's verifier accepts an honest prover's proof.** Fix the oracles, the honest prover's
nonces, a key with its parts (`Composition.KeyParts`: its layout, setup and policy), public inputs
that the key takes, and a committed message of which the key's relation holds
(`Composition.relationOf`, the relation of the soundness theorems). Let the key meet what the
stages take of it (the third stage's conditions on the relation, the fourth's on the slots, the
policy's levels, the circuit's bits in the grid), and the committed message have an
honest prover's masks (the Pallas reduction's triples, the binary circuit's triples, the blinds of
the trace packing) and the policy's number of data words. Let `proof` be the honest proof: it has
the key's shape and its streams fit their lengths, its nonce passes the first proof of work, its
Pallas stream and bit sumcheck are what the honest provers of those stages send and those provers
are not stopped, the fifth stage accepts it (`BitzStageAccepts`), and its opening
stream is the honest prover's (`OpeningHonest`). Then the verifier accepts the proof's bytes. -/
theorem Key.verify_accepts (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) {key : Key}
    (P : Composition.KeyParts key) (hlevels : P.policy.levelsCheck = true)
    (hstop : ∀ c, P.setup.circuit = some c → c.stop ≤ 2 ^ P.setup.grid.logBits)
    (hforms : Pallas.ProductsHaveForms key.relation) (hrange : key.relation.inRange = true)
    (heven : ∀ selection ∈ key.relation.selections.toList,
      Pallas.Lookup.EvenEquations selection)
    (hslots : Bitz.Bridge.SlotsCounted key.relation P.layout.grid.logBits fun a =>
      a < P.layout.firstBit ∧ a / P.layout.grid.rows < P.layout.activeColumns)
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)}
    (htakes : key.relation.acceptsInstance publicInputs = true)
    {message : List F128} (hrel : Composition.relationOf key P publicInputs message)
    (hdata : message.length = P.policy.dataWords)
    (hpads : PallasTriples key.relation.pallasLayout
      (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message)))
    (htriples : ∀ c, P.setup.circuit = some c →
      Bitz.TriplesHold
        (fun k => masksOf P.setup.masks.witnessWords (wordOf message) (P.setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : Complete.RingSwitch.BlindSquared P.setup message) (pad : ℕ → F128)
    {proof : Proof} {shape : ProofShape} (hshape : key.proofShape? = some shape)
    (hhas : proof.HasShape shape) (hfits : proof.Encodable)
    (hwork : 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      (((Verifier.circuitTranscript key.header publicInputs proof).sample 32).runTables O).1
      proof.nonce)))
    (hpallas : ∃ result e', (honestPallasReduction O key publicInputs
        (startTranscript O key publicInputs proof)
        (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message))
        (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message))).result O
        (honestPallasStart key ((key.relation.batch publicInputs
          (startTranscript O key publicInputs proof)).runTables O).2)
        = .ok (result, e') ∧ proof.pallas = e'.bytes)
    (hbitsStream : ∀ pallasOut : Pallas.Output,
      (key.pallasReduction publicInputs proof (startTranscript O key publicInputs proof)).runTables
        O = .ok pallasOut →
      ∃ sent t', (honestBitSumcheck O key pallasOut.batch.words P.layout
          (Composition.bitsOfMessage P message)).result O pallasOut.transcript = .ok (sent, t')
        ∧ proof.bits = honestBits key.relation pallasOut.batch.words P.layout
          (Composition.bitsOfMessage P message) sent.rounds)
    (h5 : ∀ (through : BitSumcheck.Run) (bits : BitSumcheck.Output),
      (key.bitSumcheckOfBytes publicInputs proof.encode).runTables O = some (.ok through) →
      through.bits = .ok bits →
      Bitz.Join.BitSumcheckClaim P.layout through.pallas.claim bits.terminal
        (honestColumns key.relation through.pallas.batch.words P.layout
          (Composition.bitsOfMessage P message)).toList (Composition.bitsOfMessage P message) →
      BitzStageAccepts O key P.layout message through bits)
    (hopening : ∀ (through : BitSumcheck.Run) (bits : BitSumcheck.Output),
      (key.bitSumcheckOfBytes publicInputs proof.encode).runTables O = some (.ok through) →
      through.bits = .ok bits → ∀ stage : BitzStageAccepts O key P.layout message through bits,
      OpeningHonest O nonce key P.setup P.policy message pad through.proof stage.reduction) :
    (key.verify publicInputs proof.encode).runTables O = true := by
  have hstart := Complete.Key.startOfBytes_complete hshape hhas hfits htakes hwork
  have hwitness : P.setup.masks.witnessWords = P.layout.endWord := by
    obtain ⟨layout', hlayout', -, hmasks⟩ := Key.of_ringSwitchSetup? P.setup_eq
    rw [P.layout_eq, Option.some.injEq] at hlayout'
    subst hlayout'
    rw [hmasks]
    rfl
  have hbinary :
      RingSwitch.Join.BinaryHolds P.setup.circuit P.setup.masks.witnessWords message := by
    rw [hwitness]
    exact hrel.2
  exact Key.verify_accepts_of_start O nonce P.layout_eq P.setup_eq P.policy_eq hlevels hstop
    hstart hforms hrange heven hrel.1 hpads hpallas hslots hbitsStream hdata hbinary
    htriples hsquare pad h5 hopening

end PQZcash.Hinoki.Complete

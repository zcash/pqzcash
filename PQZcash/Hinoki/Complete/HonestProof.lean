module

public import PQZcash.Hinoki.Complete.BitzLength
public import PQZcash.Hinoki.Complete.BitzStage
public import PQZcash.Hinoki.Complete.OpeningLength
public import PQZcash.Hinoki.Complete.PallasLength
public import PQZcash.Hinoki.Complete.StreamLength
public import PQZcash.Hinoki.Complete.Verifier
public import PQZcash.Hinoki.Soundness.KeyConditions

@[expose] public section

/-!
# The honest prover's proof

`Complete.Key.verify_accepts` (`PQZcash/Hinoki/Complete/Verifier.lean`) takes a proof whose
streams are the honest provers' for what the stages before them leave. This file builds that proof
as one value (`honestProof`), as a function of the oracles' tables: the header (the commitment's
root, the mixer's seed, the binding evaluations, the start's nonce), and then each stream in the
verifier's order, from the transcript that the stages before it leave.

* the Pallas stream: what `honestPallasReduction` writes from the start's transcript;
* the bit sumcheck: `honestBits` of the rounds that `honestBitSumcheck` sends, for what the
  verifier's third stage left;
* the reduction stream: what the fifth stage's honest prover (`BitzExchange.honestExchange`, run by
  `bitzSent`) writes, for what the verifier's third and fourth stages left;
* the opening stream: what the honest provers of the ring switch and of the opening write, for what
  the verifier's fifth stage left.

Each stream is put into the proof after the ones before it (`withPallas`, `withBits`,
`withReduction`, `withOpening`), and a stage of the verifier reads only its own stream and the
fields before it, so the stages before a stream return on the whole proof what they return on the
proof without it (`pallasReduction_congr`, `bitSumcheck_congr`, `bitzReduction_congr`,
`ringSwitchSent_congr`, `startTranscript_congr`). That is what makes the streams one proof.

## The theorem

`Key.verify_accepts_honest`: for a key that passes the checks of what the stages take of it
(`Key.soundnessConditions`, `Relation.inRange`, `Policy.levelsCheck`, and `Setup.circuitCheck`:
the binary circuit's bits are in the grid), public inputs that it takes and a message of which its relation holds (`Composition.relationOf`),
the verifier accepts the bytes of the honest proof, under the conditions of the honest prover's
run. No stage is a hypothesis: the fifth stage's (`BitzStageAccepts`) comes from its completeness
(`bitzReduction_complete`), where its honest prover is not stopped. Nor is the honest proof's
shape: `honestProof_hasShape` counts each stream (`length_honestPallasReduction`,
`BitzExchange.length_honestExchange`, `length_ringSwitchSent`, `Opening.takes_exchange`, and the
rounds of the fourth stage's run), and the key's check `shapeFits` bounds them below `2 ^ 32`.

## What is not proved here

* That the key's streams fit their 4 bytes of length: a computed check of the key's shape
  (`shapeFits`), which the small key meets (`smallKey_shapeFits`). That the honest proof has the
  key's shape is proved (`honestProof_hasShape`): each honest prover's stream is counted.
* That the conditions of the run hold for some tables.
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-- **What an honest prover chooses**: the nonce of the start for the circuit transcript, the
nonces of the later proofs of work, the mixer's seed, the pads of the mask, the salts of the rows of
the two levels of the opening. -/
structure Choices where
  /-- The nonce of the start, for the circuit transcript after its header. -/
  startNonce : Transcript → UInt64
  /-- The nonces of the later proofs of work, for the transcript and the number of bits. -/
  nonce : Transcript → ℕ → UInt64
  /-- The seed of the mask mixer. -/
  seed : Vector UInt8 32
  /-- The pads of the compact mask. -/
  pad : ℕ → F128
  /-- The salts of the rows of the opening's first level. -/
  firstSalt : ℕ → Digest
  /-- The salts of the rows of the opening's second level. -/
  secondSalt : ℕ → Digest

/-- A packed claim with only a root and a seed, which is all that the binding points read. -/
def bindingStub (root seed : Vector UInt8 32) : PackedClaim where
  root := root
  mixerSeed := seed
  bindingValues := Vector.replicate 32 0
  context := Vector.replicate 32 0
  weights := #[]
  target := 0

/-- **The root of the honest commitment**: the tree of the salted rows of the code of the message
that hides the committed message under the pads. -/
def honestRoot (O : blake3.Tables) (p : Beep.Policy) (message : List F128) (c : Choices) :
    Vector UInt8 32 :=
  Opening.tree O (Opening.rowLeaf O c.firstSalt
    (Opening.firstRow p (Opening.honestMessage p c.seed c.pad message)))
    p.firstSecurity.positions.log2 0

/-- **The honest binding evaluations**: the evaluations of the committed message at the binding
points that the witness binding samples, as two field elements in 32 bytes. -/
def honestBindingValues (O : blake3.Tables) (p : Beep.Policy) (message : List F128)
    (c : Choices) : Vector UInt8 32 :=
  Beep.bindingBytes
    ((Beep.evaluationsAt p ((Beep.bindingPoints p
      (bindingStub (honestRoot O p message c) c.seed)).runTables O).points
      (Opening.honestMessage p c.seed c.pad message)).getD 0 0)
    ((Beep.evaluationsAt p ((Beep.bindingPoints p
      (bindingStub (honestRoot O p message c) c.seed)).runTables O).points
      (Opening.honestMessage p c.seed c.pad message)).getD 1 0)

/-- The header of the honest proof without its nonce, and with empty streams. -/
def headerProof (O : blake3.Tables) (p : Beep.Policy) (message : List F128) (c : Choices) :
    Proof where
  root := honestRoot O p message c
  mixerSeed := c.seed
  bindingValues := honestBindingValues O p message c
  nonce := 0
  pallas := []
  bits := { columns := Vector.replicate 25 0, rounds := [] }
  reduction := []
  opening := []

/-- **The header of the honest proof**, with the nonce of the start for its circuit transcript. -/
def startProof (O : blake3.Tables) (key : Key) (publicInputs : List (List CompElliptic.Fields.Pasta.Fp))
    (p : Beep.Policy) (message : List F128) (c : Choices) : Proof :=
  { headerProof O p message c with
    nonce := c.startNonce
      (Verifier.circuitTranscript key.header publicInputs (headerProof O p message c)) }

/-- **The fifth stage's honest prover on a proof**: the exchange of `bitzReduction_complete`, for
the claims that the third and the fourth stage left, the proof's bit sumcheck, and the bits and
masks of the committed message, from the reduction's transcript after its header. -/
noncomputable def bitzSent (O : blake3.Tables) (key : Key) (layout : BitzLayout)
    (message : List F128) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal) (q : Proof)
    (circuit : Transcript) :=
  (BitzExchange.honestExchange O Bitz.primeAttempts layout
      (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal q.bits))
      (Bitz.Inputs.of layout.grid pallas terminal q.bits)
      (RingSwitch.Join.bitOf layout.endWord message)
      (masksOf layout.endWord (wordOf message))).result O (honestStart O key layout q circuit)

/-- **The fifth stage's honest prover reads the header and the bit sumcheck** of the proof. -/
theorem bitzSent_congr (O : blake3.Tables) (key : Key) (layout : BitzLayout)
    (message : List F128) {p q : Proof} (hroot : p.root = q.root)
    (hseed : p.mixerSeed = q.mixerSeed) (hvalues : p.bindingValues = q.bindingValues)
    (hbits : p.bits = q.bits) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal)
    (circuit : Transcript) :
    bitzSent O key layout message pallas terminal p circuit
      = bitzSent O key layout message pallas terminal q circuit := by
  unfold bitzSent honestStart Bitz.header
  rw [hroot, hseed, hvalues, hbits]

section Streams

variable (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
  (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128) (c : Choices)

/-- **The proof with the honest Pallas stream**: what the honest prover of the third stage writes
from the transcript that the start leaves, for the slots of the message's bits and the pads of the
Pallas reduction. It is empty where that prover is stopped. -/
noncomputable def withPallas (q : Proof) : Proof :=
  { q with
    pallas :=
      match (honestPallasReduction O key publicInputs (startTranscript O key publicInputs q)
          (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message))
          (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message))).result O
          (honestPallasStart key ((key.relation.batch publicInputs
            (startTranscript O key publicInputs q)).runTables O).2) with
      | .ok (_, e') => e'.bytes
      | .error _ => [] }

/-- **The proof with the honest bit sumcheck**: the honest prover's columns and rounds, for what
the verifier's third stage left. It is the proof's where that stage refuses or that prover is
stopped. -/
noncomputable def withBits (q : Proof) : Proof :=
  { q with
    bits :=
      match (key.pallasReduction publicInputs q (startTranscript O key publicInputs q)).runTables
          O with
      | .ok out =>
        match (honestBitSumcheck O key out.batch.words P.layout
            (Composition.bitsOfMessage P message)).result O out.transcript with
        | .ok (sent, _) =>
          honestBits key.relation out.batch.words P.layout (Composition.bitsOfMessage P message)
            sent.rounds
        | .error _ => q.bits
      | .error _ => q.bits }

/-- **The proof with the honest reduction stream**: what the fifth stage's honest prover writes
(`bitzSent`), for what the verifier's third and fourth stages left. It is empty where those stages
refuse or that prover is stopped. -/
noncomputable def withReduction (q : Proof) : Proof :=
  { q with
    reduction :=
      match (key.pallasReduction publicInputs q (startTranscript O key publicInputs q)).runTables
          O with
      | .ok out =>
        match (key.bitSumcheck out.batch.words q out.transcript).runTables O with
        | .ok bits =>
          match bitzSent O key P.layout message out.claim bits.terminal q bits.transcript with
          | .ok (_, last) => last.bytes
          | .error _ => []
        | .error _ => []
      | .error _ => [] }

/-- **What the verifier's fifth stage leaves** on a proof, from its start: the reduction, if the
stages through the fifth accept. -/
def reductionOf (q : Proof) : Option Bitz.Reduction :=
  match (key.pallasReduction publicInputs q (startTranscript O key publicInputs q)).runTables O with
  | .ok out =>
    match (key.bitSumcheck out.batch.words q out.transcript).runTables O with
    | .ok bits =>
      match (key.bitzReduction out.claim bits.terminal q bits.transcript).runTables O with
      | some (.ok reduction) => some reduction
      | _ => none
    | .error _ => none
  | .error _ => none

/-- **The proof with the honest opening stream**: what the honest provers of the ring switch and of
the opening write, for what the verifier's fifth stage left and the extended weights of the packed
claim of the ring switch's honest run. It is empty where the fifth stage refuses or the weights do
not extend. -/
def withOpening (q : Proof) : Proof :=
  { q with
    opening :=
      match reductionOf O key publicInputs q with
      | some reduction =>
        match Beep.Mask.extend (· * ·) P.policy.maskLayout (Beep.blake3Mixer q.mixerSeed)
            Beep.bounds.scales (honestPacked O c.nonce key P.setup reduction message q).weights with
        | .ok extended =>
          (ringSwitchSent O c.nonce key P.setup reduction message q).bytes
            ++ (openingSent O c.nonce P.policy (honestPacked O c.nonce key P.setup reduction message q)
              extended (Opening.honestMessage P.policy q.mixerSeed c.pad message) c.firstSalt
              c.secondSalt).bytes
        | .error _ => []
      | none => [] }

/-- **The honest prover's proof**: the header, and then the four streams in the verifier's order,
each from what the stages before it leave. -/
noncomputable def honestProof : Proof :=
  withOpening O key P publicInputs message c
    (withReduction O key P publicInputs message (withBits O key P publicInputs message
      (withPallas O key P publicInputs message (startProof O key publicInputs P.policy message c))))

end Streams

/-! ## The stages read only what comes before -/

/-- The start reads only the header, so its transcript is the same on the honest proof. -/
theorem startTranscript_honestProof (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128)
    (c : Choices) :
    startTranscript O key publicInputs (honestProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
  rfl

section Reads

variable (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
  (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128) (c : Choices)

/-- The proof through its Pallas stream. -/
noncomputable def pallasProof : Proof :=
  withPallas O key P publicInputs message (startProof O key publicInputs P.policy message c)

/-- The proof through its bit sumcheck. -/
noncomputable def bitsProof : Proof :=
  withBits O key P publicInputs message (pallasProof O key P publicInputs message c)

/-- The proof through its reduction stream. -/
noncomputable def reductionProof : Proof :=
  withReduction O key P publicInputs message (bitsProof O key P publicInputs message c)

/-- **The third stage reads only the Pallas stream.** -/
theorem pallasReduction_congr {p q : Proof} (h : p.pallas = q.pallas) (t : Transcript) :
    key.pallasReduction publicInputs p t = key.pallasReduction publicInputs q t := by
  unfold Key.pallasReduction
  rw [h]

/-- **The fourth stage reads only the bit sumcheck.** -/
theorem bitSumcheck_congr {p q : Proof} (h : p.bits = q.bits)
    (words : Array CompElliptic.Fields.Pasta.Fp) (t : Transcript) :
    key.bitSumcheck words p t = key.bitSumcheck words q t := by
  unfold Key.bitSumcheck Key.bitSumcheckWithin
  rw [h]

/-- **The fifth stage reads the header, the bit sumcheck and the reduction stream.** -/
theorem bitzReduction_congr {p q : Proof} (hroot : p.root = q.root)
    (hseed : p.mixerSeed = q.mixerSeed) (hvalues : p.bindingValues = q.bindingValues)
    (hbits : p.bits = q.bits) (hreduction : p.reduction = q.reduction) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (t : Transcript) :
    key.bitzReduction pallas terminal p t = key.bitzReduction pallas terminal q t := by
  unfold Key.bitzReduction Key.bitzReductionWithin Key.bitzReductionUsing Bitz.runExchange
    Bitz.header
  rw [hroot, hseed, hvalues, hbits, hreduction]

/-- **The honest prover of the ring switch starts from the header and the reduction stream.** -/
theorem ringSwitchSent_congr {p q : Proof} (hroot : p.root = q.root)
    (hseed : p.mixerSeed = q.mixerSeed) (hvalues : p.bindingValues = q.bindingValues)
    (hreduction : p.reduction = q.reduction) (nonce : Transcript → ℕ → UInt64) (setup : Setup)
    (reduction : Bitz.Reduction) :
    ringSwitchSent O nonce key setup reduction message p
      = ringSwitchSent O nonce key setup reduction message q := by
  unfold ringSwitchSent RingSwitch.start Bitz.header
  rw [hroot, hseed, hvalues, hreduction]

/-- The packed claim of the ring switch's honest run reads the same of the proof. -/
theorem honestPacked_congr {p q : Proof} (hroot : p.root = q.root)
    (hseed : p.mixerSeed = q.mixerSeed) (hvalues : p.bindingValues = q.bindingValues)
    (hreduction : p.reduction = q.reduction) (nonce : Transcript → ℕ → UInt64) (setup : Setup)
    (reduction : Bitz.Reduction) :
    honestPacked O nonce key setup reduction message p
      = honestPacked O nonce key setup reduction message q := by
  unfold honestPacked
  rw [ringSwitchSent_congr O key message hroot hseed hvalues hreduction]
  unfold Complete.RingSwitch.packedOf
  rw [hroot, hseed, hvalues]

end Reads

/-! ## What the header reads -/

/-- **The circuit transcript reads only the proof's root, seed and binding values.** -/
theorem circuitTranscript_congr (key : Verifier.KeyHeader)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) {p q : Proof}
    (hroot : p.root = q.root) (hseed : p.mixerSeed = q.mixerSeed)
    (hvalues : p.bindingValues = q.bindingValues) :
    Verifier.circuitTranscript key publicInputs p = Verifier.circuitTranscript key publicInputs q := by
  unfold Verifier.circuitTranscript Verifier.header
  rw [hroot, hseed, hvalues]

/-- **The binding points read only the claim's root and seed.** -/
theorem bindingPoints_congr (p : Beep.Policy) {claim claim' : PackedClaim}
    (hroot : claim.root = claim'.root) (hseed : claim.mixerSeed = claim'.mixerSeed) :
    Beep.bindingPoints p claim = Beep.bindingPoints p claim' := by
  unfold Beep.bindingPoints Beep.policyHeader
  rw [hroot, hseed]

/-- The evaluations at the two binding points are two. -/
theorem evaluationsAt_bindingPoints (O : blake3.Tables) (p : Beep.Policy) (claim : PackedClaim)
    (message : List F128) :
    Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message
      = [(Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message).getD 0 0,
        (Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message).getD 1 0]
    := by
  have hlen : (Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points
      message).length = 2 := by
    rw [Beep.evaluationsAt, List.length_map]
    exact Beep.Join.length_points_samplePoints O 2 _
  match h : Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message,
    hlen with
  | [a, b], _ => rfl

/-! ## The fields of the honest proof -/

section Fields

variable (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
  (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128) (c : Choices)

/-- The header of the honest proof. -/
theorem honestProof_header :
    (honestProof O key P publicInputs message c).root = honestRoot O P.policy message c
      ∧ (honestProof O key P publicInputs message c).mixerSeed = c.seed
      ∧ (honestProof O key P publicInputs message c).bindingValues
        = honestBindingValues O P.policy message c
      ∧ (honestProof O key P publicInputs message c).nonce
        = c.startNonce (Verifier.circuitTranscript key.header publicInputs
          (headerProof O P.policy message c)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The honest proof's streams before the opening are those of the proofs through the reduction
stream, through the bit sumcheck and through the Pallas stream. -/
theorem honestProof_streams :
    (honestProof O key P publicInputs message c).pallas
        = (pallasProof O key P publicInputs message c).pallas
      ∧ (honestProof O key P publicInputs message c).bits
        = (reductionProof O key P publicInputs message c).bits
      ∧ (honestProof O key P publicInputs message c).reduction
        = (reductionProof O key P publicInputs message c).reduction
      ∧ (reductionProof O key P publicInputs message c).pallas
        = (pallasProof O key P publicInputs message c).pallas
      ∧ (reductionProof O key P publicInputs message c).bits
        = (bitsProof O key P publicInputs message c).bits
      ∧ (bitsProof O key P publicInputs message c).pallas
        = (pallasProof O key P publicInputs message c).pallas := by
  simp only [honestProof, withOpening, withReduction, withBits, reductionProof, bitsProof,
    pallasProof, and_self]

/-- The honest proof is the proof through the reduction stream with the honest opening stream. -/
theorem honestProof_eq :
    honestProof O key P publicInputs message c
      = withOpening O key P publicInputs message c
        (reductionProof O key P publicInputs message c) := by
  unfold honestProof reductionProof bitsProof pallasProof
  rfl

/-- The header of the proof through the reduction stream is the honest proof's. -/
theorem reductionProof_header :
    (reductionProof O key P publicInputs message c).root
        = (honestProof O key P publicInputs message c).root
      ∧ (reductionProof O key P publicInputs message c).mixerSeed
        = (honestProof O key P publicInputs message c).mixerSeed
      ∧ (reductionProof O key P publicInputs message c).bindingValues
        = (honestProof O key P publicInputs message c).bindingValues := by
  simp only [honestProof, withOpening, reductionProof, withReduction, bitsProof, withBits,
    pallasProof, and_self]

end Fields

/-- **The start's transcript reads only the header and the nonce.** -/
theorem startTranscript_congr (O : blake3.Tables) (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) {p q : Proof}
    (hroot : p.root = q.root) (hseed : p.mixerSeed = q.mixerSeed)
    (hvalues : p.bindingValues = q.bindingValues) (hnonce : p.nonce = q.nonce) :
    startTranscript O key publicInputs p = startTranscript O key publicInputs q := by
  unfold startTranscript
  rw [circuitTranscript_congr key.header publicInputs hroot hseed hvalues, hnonce]

/-! ## The checks of a key -/

/-- **The binary circuit of a setup fits the stage**: its bits are in the witness grid. -/
def _root_.PQZcash.Hinoki.RingSwitch.Setup.circuitCheck (setup : Setup) : Bool :=
  setup.circuit.all fun circuit => decide (circuit.stop ≤ 2 ^ setup.grid.logBits)

/-- **What the check of a setup's circuit says.** -/
theorem _root_.PQZcash.Hinoki.RingSwitch.Setup.circuitCheck_iff (setup : Setup) :
    setup.circuitCheck = true ↔
      ∀ circuit, setup.circuit = some circuit → circuit.stop ≤ 2 ^ setup.grid.logBits := by
  unfold Setup.circuitCheck
  cases setup.circuit with
  | none => simp
  | some circuit => simp

/-- **The honest prover's columns fit the layout's bits**: each is below `2 ^ columnBits`. -/
theorem honestColumns_lt {key : Key} {layout : BitzLayout} (hlayout : key.bitz? = some layout)
    (words : Array CompElliptic.Fields.Pasta.Fp) (bit : ℕ → Bool) :
    ∀ column ∈ (honestColumns key.relation words layout bit).toList,
      column.toNat < 2 ^ layout.columnBits := by
  intro column hcolumn
  have hmem : column.toNat ∈ (honestColumns key.relation words layout bit).toList.map (·.toNat) :=
    List.mem_map_of_mem hcolumn
  rw [toNat_honestColumns _ _ layout bit (Bitz.Bridge.keyLayout_of_bitz? hlayout).columnBits_le,
    List.mem_map] at hmem
  obtain ⟨k, -, hk⟩ := hmem
  rw [← hk]
  exact honestColumn_lt _ _ layout bit k

/-! ## The honest proof's shape -/

/-- **The shape that a key fixes**, for its parts: the rounds of the bit sumcheck, the lengths of
the Pallas stream and of the reduction stream, and the opening's lengths after the ring switch. -/
theorem Key.proofShape_of_parts {key : Key} (P : Composition.KeyParts key) {shape : ProofShape}
    (hshape : key.proofShape? = some shape) :
    shape = { rounds := key.logBits
              pallas := key.relation.pallasLayout.proofLength
              reduction := ((BinaryMasks.ofLayout P.layout key.relation.binaryArity).proofLengths
                P.layout key.relation.binaryGates key.relation.compactWork).reduction
              opening := P.policy.openingLengths
                ((BinaryMasks.ofLayout P.layout key.relation.binaryArity).proofLengths
                  P.layout key.relation.binaryGates key.relation.compactWork).openingPrefix } := by
  have hpolicy := P.policy_eq
  unfold Key.policy? at hpolicy
  unfold Key.proofShape? at hshape
  rw [P.layout_eq] at hpolicy hshape
  simp only [Option.bind_some] at hpolicy hshape
  rw [hpolicy, Option.map_some, Option.some.injEq] at hshape
  exact hshape.symm

/-- **The honest proof has the key's shape.** Under the conditions of the honest prover's run
that `Key.verify_accepts_honest` takes, each stream of the honest proof has the length that the key
fixes (`Key.proofShape?`): the bit sumcheck has a round for each coordinate of a bit
(`BitSumcheck.length_rounds_of_exchange`, on the fourth stage's run on the honest proof), the
Pallas stream and the reduction stream are what their honest provers write
(`length_honestPallasReduction`, `BitzExchange.length_honestExchange`), and the opening stream is
the ring switch's (`length_ringSwitchSent`) and then a length that the policy takes
(`Opening.takes_exchange`). -/
theorem honestProof_hasShape (O : blake3.Tables) {key : Key} (P : Composition.KeyParts key)
    (c : Choices) (hconditions : key.soundnessConditions = true)
    (hrange : key.relation.inRange = true) (hlevels : P.policy.levelsCheck = true)
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)}
    {message : List F128} (hrel : Composition.relationOf key P publicInputs message)
    (hpads : PallasTriples key.relation.pallasLayout
      (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message)))
    (hbitzTriples : ∀ k < P.layout.grid.logRows + 1,
      Bitz.TriplesHold (Bitz.ProductTree.clip (Bitz.ProductTree.maskWords P.layout.grid)
          (masksOf P.layout.endWord (wordOf message)))
        (2 * (Bitz.layerRounds P.layout.grid).sum + 6 * k)) {shape : ProofShape}
    (hshape : key.proofShape? = some shape)
    (hpallasRun : ∃ result e', (honestPallasReduction O key publicInputs
        (startTranscript O key publicInputs (startProof O key publicInputs P.policy message c))
        (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message))
        (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message))).result O
        (honestPallasStart key ((key.relation.batch publicInputs (startTranscript O key publicInputs
          (startProof O key publicInputs P.policy message c))).runTables O).2)
        = .ok (result, e'))
    (hbitsRun : ∀ out : Pallas.Output,
      (key.pallasReduction publicInputs (pallasProof O key P publicInputs message c)
        (startTranscript O key publicInputs (pallasProof O key P publicInputs message c))).runTables
        O = .ok out →
      ∃ sent t', (honestBitSumcheck O key out.batch.words P.layout
        (Composition.bitsOfMessage P message)).result O out.transcript = .ok (sent, t'))
    (hbitzRun : ∀ (out : Pallas.Output) (bits : BitSumcheck.Output),
      (key.pallasReduction publicInputs (pallasProof O key P publicInputs message c)
        (startTranscript O key publicInputs (pallasProof O key P publicInputs message c))).runTables
        O = .ok out →
      (key.bitSumcheck out.batch.words (bitsProof O key P publicInputs message c)
        out.transcript).runTables O = .ok bits →
      ∃ sent last, bitzSent O key P.layout message out.claim bits.terminal
        (bitsProof O key P publicInputs message c) bits.transcript = .ok (sent, last))
    (hextend : ∀ reduction, reductionOf O key publicInputs
        (reductionProof O key P publicInputs message c) = some reduction →
      ∃ extended, Beep.Mask.extend (· * ·) P.policy.maskLayout (Beep.blake3Mixer c.seed)
        Beep.bounds.scales (honestPacked O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)).weights = .ok extended)
    (hlast : ∀ reduction, reductionOf O key publicInputs
        (reductionProof O key P publicInputs message c) = some reduction →
      ∀ extended, Beep.Mask.extend (· * ·) P.policy.maskLayout (Beep.blake3Mixer c.seed)
        Beep.bounds.scales (honestPacked O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)).weights = .ok extended →
      (ringSwitchSent O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)).ok
        ∧ (openingSent O c.nonce P.policy (honestPacked O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)) extended
          (Opening.honestMessage P.policy c.seed c.pad message) c.firstSalt c.secondSalt).ok) :
    (honestProof O key P publicInputs message c).HasShape shape := by
  obtain ⟨hforms, heven, hslotsKey⟩ := Key.of_soundnessConditions hconditions
  have hslots := hslotsKey P.layout P.layout_eq
  set H := honestProof O key P publicInputs message c with hH
  obtain ⟨hroot, hseed, hvalues, hnonce⟩ := honestProof_header O key P publicInputs message c
  obtain ⟨hpallasField, hbitsField, hreductionField, hpallasR, hbitsR, hpallasB⟩ :=
    honestProof_streams O key P publicInputs message c
  obtain ⟨hrootR, hseedR, hvaluesR⟩ := reductionProof_header O key P publicInputs message c
  have hstartH : startTranscript O key publicInputs H
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
    startTranscript_honestProof O key P publicInputs message c
  have hstartP1 : startTranscript O key publicInputs (pallasProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
    startTranscript_congr O key publicInputs rfl rfl rfl rfl
  have hstartB : startTranscript O key publicInputs (bitsProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
    startTranscript_congr O key publicInputs rfl rfl rfl rfl
  have hstartR : startTranscript O key publicInputs (reductionProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
    startTranscript_congr O key publicInputs rfl rfl rfl rfl
  rw [Key.proofShape_of_parts P hshape]
  -- The Pallas stream.
  obtain ⟨result, e', hrun⟩ := hpallasRun
  have hpallasEq : H.pallas = e'.bytes := by
    rw [hpallasField]
    simp only [pallasProof, withPallas, hrun]
  have hpallasLen : H.pallas.length = key.relation.pallasLayout.proofLength := by
    rw [hpallasEq]
    exact length_honestPallasReduction O key publicInputs _ _ _ _ hrun
  -- The third stage on the honest proof.
  obtain ⟨out, hp, hclaim3⟩ : ∃ out,
      (key.pallasReduction publicInputs H (startTranscript O key publicInputs H)).runTables O
        = .ok out ∧ Bitz.Join.PallasClaim key.relation P.layout out (Composition.bitsOfMessage P message) := by
    rcases pallasReduction_complete O key publicInputs H (startTranscript O key publicInputs H)
        P.layout (Composition.bitsOfMessage P message) hforms hrange heven hrel.1 hpads with
      ⟨result', e'', out, hhonest', hrun', hclaim⟩ | ⟨s, hhonest', -⟩
    · rw [hstartH] at hhonest'
      have heq := hrun.symm.trans hhonest'
      simp only [Except.ok.injEq, Prod.mk.injEq] at heq
      have hproof : ({ H with pallas := e''.bytes } : Proof) = H := by
        rw [← heq.2, ← hpallasEq]
      rw [hproof] at hrun'
      exact ⟨out, hrun', hclaim⟩
    · rw [hstartH, hrun] at hhonest'
      exact absurd hhonest' (by simp)
  have hpP : (key.pallasReduction publicInputs (pallasProof O key P publicInputs message c)
      (startTranscript O key publicInputs (pallasProof O key P publicInputs message c))).runTables
      O = .ok out := by
    rw [← hp, pallasReduction_congr key publicInputs hpallasField.symm, hstartP1, hstartH]
  have hpB : (key.pallasReduction publicInputs (bitsProof O key P publicInputs message c)
      (startTranscript O key publicInputs (bitsProof O key P publicInputs message c))).runTables
      O = .ok out := by
    rw [pallasReduction_congr key publicInputs hpallasB, hstartB, ← hstartP1]
    exact hpP
  have hpR : (key.pallasReduction publicInputs (reductionProof O key P publicInputs message c)
      (startTranscript O key publicInputs (reductionProof O key P publicInputs message c))).runTables
      O = .ok out := by
    rw [← hp, pallasReduction_congr key publicInputs (hpallasField.trans hpallasR.symm), hstartR,
      hstartH]
  -- The fourth stage on the honest proof.
  obtain ⟨sent, t', hb⟩ := hbitsRun out hpP
  have hbitsH : H.bits = honestBits key.relation out.batch.words P.layout
      (Composition.bitsOfMessage P message) sent.rounds := by
    rw [hbitsField, hbitsR]
    simp only [bitsProof, withBits, hpP, hb]
  obtain ⟨bitsOut, hbitsRun', hclaim4⟩ : ∃ bitsOut,
      (key.bitSumcheck out.batch.words H out.transcript).runTables O = .ok bitsOut
        ∧ Bitz.Join.BitSumcheckClaim P.layout out.claim bitsOut.terminal
          (honestColumns key.relation out.batch.words P.layout (Composition.bitsOfMessage P message)).toList (Composition.bitsOfMessage P message) := by
    rcases bitSumcheck_complete O key P.layout (Composition.bitsOfMessage P message) out H P.layout_eq hslots hclaim3 with
      ⟨mixes, rounds, point, t'', bo, hhonest', hrun', hclaim'⟩ | ⟨s, hhonest', -⟩
    · have heq := hb.symm.trans hhonest'
      simp only [Except.ok.injEq, Prod.mk.injEq] at heq
      generalize hHb : honestBits key.relation out.batch.words P.layout
          (Composition.bitsOfMessage P message) rounds = Hb at hrun'
      have hbitsEq : Hb = H.bits := by
        rw [← hHb, hbitsH, heq.1]
      have hproof : ({ H with bits := Hb } : Proof) = H := by
        rw [hbitsEq]
      rw [hproof] at hrun'
      exact ⟨bo, hrun', hclaim'⟩
    · rw [hb] at hhonest'
      exact absurd hhonest' (by simp)
  have hroundsLen : H.bits.rounds.length = key.logBits := by
    obtain ⟨ch, hex, -⟩ := Key.exchange_of_bitSumcheckWithin hbitsRun'
    exact BitSumcheck.length_rounds_of_exchange hex
  -- The fifth stage: the honest reduction stream and its length.
  have hbB : (key.bitSumcheck out.batch.words (bitsProof O key P publicInputs message c)
      out.transcript).runTables O = .ok bitsOut := by
    rw [bitSumcheck_congr key (hbitsField.trans hbitsR).symm]
    exact hbitsRun'
  have hbR : (key.bitSumcheck out.batch.words (reductionProof O key P publicInputs message c)
      out.transcript).runTables O = .ok bitsOut := by
    rw [bitSumcheck_congr key hbitsField.symm]
    exact hbitsRun'
  obtain ⟨sentZ, last, hz⟩ := hbitzRun out bitsOut hpP hbB
  have hzH : bitzSent O key P.layout message out.claim bitsOut.terminal H bitsOut.transcript
      = .ok (sentZ, last) := by
    rw [bitzSent_congr O key P.layout message (p := H)
      (q := bitsProof O key P publicInputs message c) hrootR.symm hseedR.symm hvaluesR.symm
      (hbitsField.trans hbitsR)]
    exact hz
  have hred : H.reduction = last.bytes := by
    rw [hreductionField, reductionProof]
    unfold withReduction
    dsimp only
    rw [hpB]
    dsimp only
    rw [hbB]
    dsimp only
    rw [hz]
  have hredLen : H.reduction.length
      = ((BinaryMasks.ofLayout P.layout key.relation.binaryArity).proofLengths P.layout
        key.relation.binaryGates key.relation.compactWork).reduction := by
    rw [hred]
    unfold bitzSent at hz
    exact BitzExchange.length_honestExchange O key P.layout _ _ _ _ _ _ _ hz
  -- The fifth stage accepts the honest proof.
  have hsized := Bitz.Join.sized_of_runs P.layout_eq hp hbitsRun'
  have hpoint := Bitz.Join.length_point_of_bitSumcheckWithin P.layout_eq hbitsRun'
  have hcolumnsEq : H.bits.columns = honestColumns key.relation out.batch.words P.layout
      (Composition.bitsOfMessage P message) := by
    rw [hbitsH]
    rfl
  have hcolumns : ∀ column ∈ H.bits.columns.toList, column.toNat < 2 ^ P.layout.columnBits := by
    rw [hcolumnsEq]
    exact honestColumns_lt P.layout_eq _ _
  obtain ⟨reduction, haccepts⟩ : ∃ reduction : Bitz.Reduction,
      (key.bitzReduction out.claim bitsOut.terminal H bitsOut.transcript).runTables O
        = some (.ok reduction) := by
    rcases bitzReduction_complete O P.layout_eq out.claim bitsOut.terminal H bitsOut.transcript
        message hsized hpoint hcolumns (by rw [hcolumnsEq]; exact hclaim4) hbitzTriples with
      ⟨m, last', hex, reduction, haccepts, -, -⟩ | ⟨s, hex, -⟩
    · unfold bitzSent at hzH
      rw [hzH, Except.ok.injEq, Prod.mk.injEq] at hex
      rw [← hex.2, ← hred] at haccepts
      exact ⟨reduction, haccepts⟩
    · unfold bitzSent at hzH
      rw [hzH] at hex
      exact absurd hex (by simp)
  have hzR : (key.bitzReduction out.claim bitsOut.terminal
      (reductionProof O key P publicInputs message c) bitsOut.transcript).runTables O
      = some (.ok reduction) := by
    rw [bitzReduction_congr key hrootR hseedR hvaluesR hbitsField.symm hreductionField.symm]
    exact haccepts
  have hredOf : reductionOf O key publicInputs (reductionProof O key P publicInputs message c)
      = some reduction := by
    unfold reductionOf
    rw [hpR]
    dsimp only
    rw [hbR]
    dsimp only
    rw [hzR]
  -- The opening stream.
  obtain ⟨extended, hext⟩ := hextend reduction hredOf
  obtain ⟨-, hos⟩ := hlast reduction hredOf extended hext
  have hopeningEq : H.opening
      = (ringSwitchSent O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)).bytes
        ++ (openingSent O c.nonce P.policy (honestPacked O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)) extended
          (Opening.honestMessage P.policy c.seed c.pad message) c.firstSalt c.secondSalt).bytes := by
    rw [show H.opening = (withOpening O key P publicInputs message c
        (reductionProof O key P publicInputs message c)).opening from
      congrArg Proof.opening (honestProof_eq O key P publicInputs message c)]
    unfold withOpening
    dsimp only
    rw [hredOf]
    dsimp only
    rw [hseedR, hseed, hext]
  have hmessage : (Opening.honestMessage P.policy c.seed c.pad message).length
      = 2 ^ P.policy.packedLog := Opening.length_maskedOf _ _ _ _
  have htakes := Opening.takes_exchange O c.nonce Beep.bounds.samples
    (Key.lanesLog_add_le_of_policy? P.policy_eq) hlevels _ _ _ _ hmessage c.firstSalt c.secondSalt
    _ ((BinaryMasks.ofLayout P.layout key.relation.binaryArity).proofLengths P.layout
        key.relation.binaryGates key.relation.compactWork).openingPrefix hos
  refine ⟨hroundsLen, hpallasLen, hredLen, ?_⟩
  rw [hopeningEq, List.length_append, length_ringSwitchSent O c.nonce P.setup_eq P.layout_eq]
  exact htakes

/-- **The streams of a shape fit their 4 bytes of length**: the Pallas stream, the reduction
stream, and the longest opening stream are below `2 ^ 32` bytes. A computed check of the key's
shape, which `Composition.Witness.smallKey` meets (`smallKey_shapeFits`). -/
def shapeFits (s : ProofShape) : Bool :=
  decide (s.pallas < 2 ^ 32) && decide (s.reduction < 2 ^ 32)
    && decide (s.opening.fixed + 32 * s.opening.maxHashes < 2 ^ 32)

/-- **A proof with a shape that fits can be encoded**: each of its streams is below `2 ^ 32`
bytes. -/
theorem encodable_of_shape {p : Proof} {s : ProofShape} (h : p.HasShape s)
    (hfits : shapeFits s = true) : p.Encodable := by
  obtain ⟨-, hpallas, hreduction, htakes⟩ := h
  simp only [shapeFits, Bool.and_eq_true, decide_eq_true_eq] at hfits
  obtain ⟨⟨h1, h2⟩, h3⟩ := hfits
  obtain ⟨hashes, -, hmax, hlen⟩ := (OpeningLengths.takes_iff _ _).mp htakes
  refine ⟨by rw [hpallas]; exact h1, by rw [hreduction]; exact h2, ?_⟩
  rw [hlen]
  omega

/-! ## The verifier accepts the honest proof -/

/-- **Hinoki's verifier accepts the honest prover's proof.** Fix the oracles, a key with its parts,
public inputs that the key takes, a committed message of which the key's relation holds
(`Composition.relationOf`), and the honest prover's choices. Let the key pass the checks of what
the stages take of it (`Key.soundnessConditions`, `Relation.inRange`, `Policy.levelsCheck`,
`Setup.circuitCheck`), the message have an honest prover's masks, as in `Key.verify_accepts`, and
the right triples of the fifth stage's masks at the end of each layer of its product tree
(`hbitzTriples`), and the key's shape fit the 4 bytes of each stream's length (`shapeFits`). Then,
under the conditions of the honest prover's run, the verifier accepts the bytes of the honest proof
(`honestProof`), which has the key's shape (`honestProof_hasShape`). The conditions are:

* the start's nonce passes the first proof of work;
* the honest provers of the third, the fourth and the fifth stage are not stopped (no nonce passes
  a proof of work, a sacrifice challenge of zero, a challenge that meets its limit of samples);
* the weights of the ring switch's packed claim extend, and the conditions of the last two stages'
  runs hold: each nonce passes, the sacrifice challenge of the ring switch and the first fold
  challenge of the opening are not zero, and the positions of each level are found within the
  limit on samples. -/
theorem Key.verify_accepts_honest (O : blake3.Tables) {key : Key} (P : Composition.KeyParts key)
    (c : Choices) (hconditions : key.soundnessConditions = true)
    (hrange : key.relation.inRange = true) (hlevels : P.policy.levelsCheck = true)
    (hcircuit : P.setup.circuitCheck = true)
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)}
    (htakes : key.relation.acceptsInstance publicInputs = true)
    {message : List F128} (hrel : Composition.relationOf key P publicInputs message)
    (hdata : message.length = P.policy.dataWords)
    (hpads : PallasTriples key.relation.pallasLayout
      (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message)))
    (htriples : ∀ circuit, P.setup.circuit = some circuit →
      Bitz.TriplesHold
        (fun k => masksOf P.setup.masks.witnessWords (wordOf message) (P.setup.masks.gkr.words + k))
        (1 + 2 * arity circuit.products))
    (hsquare : Complete.RingSwitch.BlindSquared P.setup message)
    (hbitzTriples : ∀ k < P.layout.grid.logRows + 1,
      Bitz.TriplesHold (Bitz.ProductTree.clip (Bitz.ProductTree.maskWords P.layout.grid)
          (masksOf P.layout.endWord (wordOf message)))
        (2 * (Bitz.layerRounds P.layout.grid).sum + 6 * k)) {shape : ProofShape}
    (hshape : key.proofShape? = some shape) (hshapeFits : shapeFits shape = true)
    (hwork : 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      (((Verifier.circuitTranscript key.header publicInputs
        (headerProof O P.policy message c)).sample 32).runTables O).1
      (c.startNonce (Verifier.circuitTranscript key.header publicInputs
        (headerProof O P.policy message c))))))
    (hpallasRun : ∃ result e', (honestPallasReduction O key publicInputs
        (startTranscript O key publicInputs (startProof O key publicInputs P.policy message c))
        (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message))
        (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message))).result O
        (honestPallasStart key ((key.relation.batch publicInputs (startTranscript O key publicInputs
          (startProof O key publicInputs P.policy message c))).runTables O).2)
        = .ok (result, e'))
    (hbitsRun : ∀ out : Pallas.Output,
      (key.pallasReduction publicInputs (pallasProof O key P publicInputs message c)
        (startTranscript O key publicInputs (pallasProof O key P publicInputs message c))).runTables
        O = .ok out →
      ∃ sent t', (honestBitSumcheck O key out.batch.words P.layout
        (Composition.bitsOfMessage P message)).result O out.transcript = .ok (sent, t'))
    (hbitzRun : ∀ (out : Pallas.Output) (bits : BitSumcheck.Output),
      (key.pallasReduction publicInputs (pallasProof O key P publicInputs message c)
        (startTranscript O key publicInputs (pallasProof O key P publicInputs message c))).runTables
        O = .ok out →
      (key.bitSumcheck out.batch.words (bitsProof O key P publicInputs message c)
        out.transcript).runTables O = .ok bits →
      ∃ sent last, bitzSent O key P.layout message out.claim bits.terminal
        (bitsProof O key P publicInputs message c) bits.transcript = .ok (sent, last))
    (hextend : ∀ reduction, reductionOf O key publicInputs
        (reductionProof O key P publicInputs message c) = some reduction →
      ∃ extended, Beep.Mask.extend (· * ·) P.policy.maskLayout (Beep.blake3Mixer c.seed)
        Beep.bounds.scales (honestPacked O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)).weights = .ok extended)
    (hlast : ∀ reduction, reductionOf O key publicInputs
        (reductionProof O key P publicInputs message c) = some reduction →
      ∀ extended, Beep.Mask.extend (· * ·) P.policy.maskLayout (Beep.blake3Mixer c.seed)
        Beep.bounds.scales (honestPacked O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)).weights = .ok extended →
      (ringSwitchSent O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)).ok
        ∧ (openingSent O c.nonce P.policy (honestPacked O c.nonce key P.setup reduction message
          (reductionProof O key P publicInputs message c)) extended
          (Opening.honestMessage P.policy c.seed c.pad message) c.firstSalt c.secondSalt).ok) :
    (key.verify publicInputs (honestProof O key P publicInputs message c).encode).runTables O
      = true := by
  -- The honest proof has the key's shape, and its streams fit their lengths.
  have hhas := honestProof_hasShape O P c hconditions hrange hlevels hrel hpads hbitzTriples hshape
    hpallasRun hbitsRun hbitzRun hextend hlast
  have hfits := encodable_of_shape hhas hshapeFits
  obtain ⟨hforms, heven, hslotsKey⟩ := Key.of_soundnessConditions hconditions
  have hslots := hslotsKey P.layout P.layout_eq
  have hstop := (Setup.circuitCheck_iff P.setup).mp hcircuit
  -- The fields of the honest proof that the stages read.
  obtain ⟨hroot, hseed, hvalues, hnonce⟩ := honestProof_header O key P publicInputs message c
  obtain ⟨hpallasField, hbitsField, hreductionField, hpallasR, hbitsR, hpallasB⟩ :=
    honestProof_streams O key P publicInputs message c
  obtain ⟨hrootR, hseedR, hvaluesR⟩ := reductionProof_header O key P publicInputs message c
  have hstartH : startTranscript O key publicInputs (honestProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
    startTranscript_honestProof O key P publicInputs message c
  have hstartP1 : startTranscript O key publicInputs (pallasProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
    startTranscript_congr O key publicInputs rfl rfl rfl rfl
  have hstartR : startTranscript O key publicInputs (reductionProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
    startTranscript_congr O key publicInputs rfl rfl rfl rfl
  -- The start.
  have hworkH : 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      (((Verifier.circuitTranscript key.header publicInputs
        (honestProof O key P publicInputs message c)).sample 32).runTables O).1
      (honestProof O key P publicInputs message c).nonce)) := by
    rw [circuitTranscript_congr key.header publicInputs (q := headerProof O P.policy message c)
      hroot hseed hvalues, hnonce]
    exact hwork
  -- The Pallas stream.
  obtain ⟨result, e', hrun⟩ := hpallasRun
  have hpallas : ∃ result e', (honestPallasReduction O key publicInputs
        (startTranscript O key publicInputs (honestProof O key P publicInputs message c))
        (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message))
        (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message))).result O
        (honestPallasStart key ((key.relation.batch publicInputs (startTranscript O key publicInputs
          (honestProof O key P publicInputs message c))).runTables O).2)
        = .ok (result, e') ∧ (honestProof O key P publicInputs message c).pallas = e'.bytes := by
    refine ⟨result, e', by rw [hstartH]; exact hrun, ?_⟩
    rw [hpallasField]
    simp only [pallasProof, withPallas, hrun]
  -- The bit sumcheck.
  have hbits : ∀ pallasOut : Pallas.Output,
      (key.pallasReduction publicInputs (honestProof O key P publicInputs message c)
        (startTranscript O key publicInputs (honestProof O key P publicInputs message c))).runTables
        O = .ok pallasOut →
      ∃ sent t', (honestBitSumcheck O key pallasOut.batch.words P.layout
          (Composition.bitsOfMessage P message)).result O pallasOut.transcript = .ok (sent, t')
        ∧ (honestProof O key P publicInputs message c).bits = honestBits key.relation
          pallasOut.batch.words P.layout (Composition.bitsOfMessage P message) sent.rounds := by
    intro pallasOut hout
    rw [pallasReduction_congr key publicInputs hpallasField, hstartH, ← hstartP1] at hout
    obtain ⟨sent, t', hb⟩ := hbitsRun pallasOut hout
    refine ⟨sent, t', hb, ?_⟩
    rw [hbitsField, hbitsR]
    simp only [bitsProof, withBits, hout, hb]
  -- The opening stream.
  have hstart := Complete.Key.startOfBytes_complete hshape hhas hfits htakes hworkH
  -- The fifth stage: its completeness, for the honest reduction stream.
  have h5 : ∀ (through : BitSumcheck.Run) (bits : BitSumcheck.Output),
      (key.bitSumcheckOfBytes publicInputs
        (honestProof O key P publicInputs message c).encode).runTables O = some (.ok through) →
      through.bits = .ok bits →
      Bitz.Join.BitSumcheckClaim P.layout through.pallas.claim bits.terminal
        (honestColumns key.relation through.pallas.batch.words P.layout
          (Composition.bitsOfMessage P message)).toList (Composition.bitsOfMessage P message) →
      BitzStageAccepts O key P.layout message through bits := by
    intro through bits hthrough hbitsEq hclaim
    rw [Key.runTables_bitSumcheckOfBytes, Key.runTables_pallasOfBytes] at hthrough
    have hstart' : (key.startOfBytes publicInputs
        (honestProof O key P publicInputs message c).encode).runTables O
        = some (honestProof O key P publicInputs message c,
          startTranscript O key publicInputs (honestProof O key P publicInputs message c)) := hstart
    rw [hstart'] at hthrough
    simp only [Option.map_some, Option.some.injEq] at hthrough
    cases hp : (key.pallasReduction publicInputs (honestProof O key P publicInputs message c)
      (startTranscript O key publicInputs (honestProof O key P publicInputs message c))).runTables
      O with
    | error _ =>
      rw [hp] at hthrough
      exact absurd hthrough (by simp [Except.map])
    | ok out =>
      rw [hp] at hthrough
      simp only [Except.map, Except.ok.injEq] at hthrough
      subst hthrough
      simp only at hbitsEq hclaim ⊢
      suffices hex5 : ∃ reduction : Bitz.Reduction, (key.bitzReduction out.claim bits.terminal
          (honestProof O key P publicInputs message c) bits.transcript).runTables O
          = some (.ok reduction) ∧ RingSwitch.Join.BitzHolds P.layout reduction.claim message from
        { reduction := Classical.choose hex5, accepts := (Classical.choose_spec hex5).1,
          holds := (Classical.choose_spec hex5).2 }
      -- The runs on the proofs through the Pallas stream and through the bit sumcheck.
      have hpP : (key.pallasReduction publicInputs (pallasProof O key P publicInputs message c)
          (startTranscript O key publicInputs (pallasProof O key P publicInputs message c))).runTables
          O = .ok out := by
        rw [← hp, pallasReduction_congr key publicInputs hpallasField.symm, hstartP1, hstartH]
      have hstartB : startTranscript O key publicInputs (bitsProof O key P publicInputs message c)
          = startTranscript O key publicInputs (pallasProof O key P publicInputs message c) :=
        startTranscript_congr O key publicInputs rfl rfl rfl rfl
      have hpB : (key.pallasReduction publicInputs (bitsProof O key P publicInputs message c)
          (startTranscript O key publicInputs (bitsProof O key P publicInputs message c))).runTables
          O = .ok out := by
        rw [pallasReduction_congr key publicInputs hpallasB, hstartB]
        exact hpP
      have hbB : (key.bitSumcheck out.batch.words (bitsProof O key P publicInputs message c)
          out.transcript).runTables O = .ok bits := by
        rw [bitSumcheck_congr key (hbitsField.trans hbitsR).symm]
        exact hbitsEq
      obtain ⟨sent, last, hz⟩ := hbitzRun out bits hpP hbB
      have hzH : bitzSent O key P.layout message out.claim bits.terminal
          (honestProof O key P publicInputs message c) bits.transcript = .ok (sent, last) := by
        rw [bitzSent_congr O key P.layout message
          (p := honestProof O key P publicInputs message c)
          (q := bitsProof O key P publicInputs message c) hrootR.symm hseedR.symm hvaluesR.symm
          (hbitsField.trans hbitsR)]
        exact hz
      -- The honest proof's reduction stream is what that prover writes.
      have hred : (honestProof O key P publicInputs message c).reduction = last.bytes := by
        rw [hreductionField, reductionProof]
        unfold withReduction
        dsimp only
        rw [hpB]
        dsimp only
        rw [hbB]
        dsimp only
        rw [hz]
      -- What the fifth stage's completeness takes.
      have hsized := Bitz.Join.sized_of_runs P.layout_eq hp hbitsEq
      have hpoint := Bitz.Join.length_point_of_bitSumcheckWithin P.layout_eq hbitsEq
      obtain ⟨sent', t', -, hbitsH⟩ := hbits out hp
      have hcolumnsEq : (honestProof O key P publicInputs message c).bits.columns
          = honestColumns key.relation out.batch.words P.layout
            (Composition.bitsOfMessage P message) := by
        rw [hbitsH]
        rfl
      have hcolumns : ∀ column ∈ (honestProof O key P publicInputs message c).bits.columns.toList,
          column.toNat < 2 ^ P.layout.columnBits := by
        rw [hcolumnsEq]
        exact honestColumns_lt P.layout_eq _ _
      rcases bitzReduction_complete O P.layout_eq out.claim bits.terminal
          (honestProof O key P publicInputs message c) bits.transcript message hsized hpoint hcolumns
          (by rw [hcolumnsEq]; exact hclaim) hbitzTriples with
        ⟨m, last', hex, reduction, haccepts, -, hholds⟩ | ⟨s, hex, -⟩
      · unfold bitzSent at hzH
        rw [hzH, Except.ok.injEq, Prod.mk.injEq] at hex
        rw [← hex.2, ← hred] at haccepts
        exact ⟨reduction, haccepts, hholds⟩
      · unfold bitzSent at hzH
        rw [hzH] at hex
        exact absurd hex (by simp)
  have hopening : ∀ (through : BitSumcheck.Run) (bits : BitSumcheck.Output),
      (key.bitSumcheckOfBytes publicInputs
        (honestProof O key P publicInputs message c).encode).runTables O = some (.ok through) →
      through.bits = .ok bits → ∀ stage : BitzStageAccepts O key P.layout message through bits,
      OpeningHonest O c.nonce key P.setup P.policy message c.pad through.proof stage.reduction := by
    intro through bits hthrough hbitsEq stage
    -- The run's proof is the honest proof.
    rw [Key.runTables_bitSumcheckOfBytes, Key.runTables_pallasOfBytes] at hthrough
    have hstart' : (key.startOfBytes publicInputs
        (honestProof O key P publicInputs message c).encode).runTables O
        = some (honestProof O key P publicInputs message c,
          startTranscript O key publicInputs (honestProof O key P publicInputs message c)) := hstart
    rw [hstart'] at hthrough
    simp only [Option.map_some, Option.some.injEq] at hthrough
    cases hp : (key.pallasReduction publicInputs (honestProof O key P publicInputs message c)
      (startTranscript O key publicInputs (honestProof O key P publicInputs message c))).runTables
      O with
    | error _ =>
      rw [hp] at hthrough
      exact absurd hthrough (by simp [Except.map])
    | ok out =>
      rw [hp] at hthrough
      simp only [Except.map, Except.ok.injEq] at hthrough
      subst hthrough
      simp only at hbitsEq stage ⊢
      -- What the fifth stage left is what it leaves on the proof through the reduction stream.
      have hpR : (key.pallasReduction publicInputs (reductionProof O key P publicInputs message c)
          (startTranscript O key publicInputs (reductionProof O key P publicInputs message c))).runTables
          O = .ok out := by
        rw [← hp, pallasReduction_congr key publicInputs (hpallasField.trans hpallasR.symm), hstartR,
          hstartH]
      have hbR : (key.bitSumcheck out.batch.words (reductionProof O key P publicInputs message c)
          out.transcript).runTables O = .ok bits := by
        rw [bitSumcheck_congr key hbitsField.symm]
        exact hbitsEq
      have hzR : (key.bitzReduction out.claim bits.terminal
          (reductionProof O key P publicInputs message c) bits.transcript).runTables O
          = some (.ok stage.reduction) := by
        rw [bitzReduction_congr key hrootR hseedR hvaluesR hbitsField.symm hreductionField.symm]
        exact stage.accepts
      have hred : reductionOf O key publicInputs (reductionProof O key P publicInputs message c)
          = some stage.reduction := by
        unfold reductionOf
        rw [hpR]
        dsimp only
        rw [hbR]
        dsimp only
        rw [hzR]
      have hext := Classical.choose_spec (hextend stage.reduction hred)
      generalize Classical.choose (hextend stage.reduction hred) = extended at hext
      have hpacked : honestPacked O c.nonce key P.setup stage.reduction message
          (honestProof O key P publicInputs message c)
          = honestPacked O c.nonce key P.setup stage.reduction message
            (reductionProof O key P publicInputs message c) :=
        honestPacked_congr O key message hrootR.symm hseedR.symm hvaluesR.symm hreductionField _ _ _
      have hsent : ringSwitchSent O c.nonce key P.setup stage.reduction message
          (honestProof O key P publicInputs message c)
          = ringSwitchSent O c.nonce key P.setup stage.reduction message
            (reductionProof O key P publicInputs message c) :=
        ringSwitchSent_congr O key message hrootR.symm hseedR.symm hvaluesR.symm hreductionField
          _ _ _
      refine { extended := extended, firstSalt := c.firstSalt, secondSalt := c.secondSalt,
               extend := ?_, binding := ?_, root := ?_, opening := ?_, ok := ?_ }
      · rw [hpacked, hseed]
        exact hext
      · rw [bindingPoints_congr P.policy (claim' := bindingStub (honestRoot O P.policy message c)
          c.seed) (by rw [(honestPacked_fields O c.nonce key P.setup stage.reduction message
            (honestProof O key P publicInputs message c)).1, hroot]; rfl)
          (by rw [(honestPacked_fields O c.nonce key P.setup stage.reduction message
            (honestProof O key P publicInputs message c)).2.1, hseed]; rfl),
          hvalues, hseed, honestBindingValues, Beep.bindingClaims_bindingBytes]
        exact evaluationsAt_bindingPoints O P.policy _ _
      · rw [hroot, hseed]
        rfl
      · rw [hpacked, hsent, hseed]
        rw [show (honestProof O key P publicInputs message c).opening
            = (withOpening O key P publicInputs message c
              (reductionProof O key P publicInputs message c)).opening from
          congrArg Proof.opening (honestProof_eq O key P publicInputs message c)]
        unfold withOpening
        dsimp only
        rw [hred]
        dsimp only
        rw [hseedR, hseed, hext]
      · rw [hpacked, hsent, hseed]
        exact hlast stage.reduction hred extended hext
  exact Key.verify_accepts O c.nonce P hlevels hstop hforms hrange heven hslots htakes hrel
    hdata hpads htriples hsquare c.pad hshape hhas hfits hworkH hpallas hbits h5 hopening


end PQZcash.Hinoki.Complete

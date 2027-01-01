module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatched
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Stages
public import PQZcash.Hinoki.Soundness.Join.Bitz
public import PQZcash.Hinoki.Soundness.Join.RingSwitch
public import PQZcash.Hinoki.Soundness.Pallas.Stage

@[expose] public section

/-!
# The steps of the chain, for the stages of an accepted verifier

Each stage from the third to the sixth has a lemma of one form, for a fixed committed message:
the claim that the stage leaves holds of the message only if the claim that it took holds, or a
challenge of the stage is in its set. The lemmas are stated for the runs of the stages, with
their own readings of the message. This file states them for the stages of an accepted
verifier (`Stages.Run`) and one message, a list of field elements, and names what "a challenge
is in its set" is for each stage, so that the tie of the stage's challenges to the log can be
said in one line.

* `PallasWrong`, `BitSumcheckWrong`, `BitzWrong`, `RingSwitchWrong`: a challenge of the stage
  is in its set, for the message. Each is the alternative of the stage's own lemma, with what
  that lemma names of the run. For the third stage it is in two parts: `PointWrong`, for the
  point that batches the equations, which is the point that the transcript samples, and
  `PallasRestWrong`, for the challenges of the exchange, one alternative for each kind of
  class (`GateWrong`, `OwnWrong`, `EtaWrong`, `BatchWrong`, `FormsWrong`). `PallasRan` names
  the steps of an accepted exchange, each with the state that it ran from.
* `equationsHold_or_pallasWrong` (third stage, from `gate_claim_or_round_of_reduce` and
  `zero_or_mem_of_sampled_batch`), `pallasClaim_or_wrong` (fourth,
  `Bitz.Join.pallasClaim_or_mem`), `bitSumcheckClaim_or_wrong` (fifth,
  `Bitz.Join.bitSumcheckClaim_or_mem`) and `bitzHolds_or_wrong` (sixth,
  `RingSwitch.Join.bitz_of_packed`): the stage's claim-out holds of the message only if its
  claim-in does, or the stage is wrong.

## What is proved, and what is not

The four statements, under the hypotheses of the stages' lemmas, which stay named: the seven bases
of the test of primality are enough, the slots are among the bits that the bit sumcheck counts,
every product of the relation has a form, the indices of the relation are in range, and the first
equation of each query of a point selection is even. Nothing here is a chance, and no challenge is
tied to a query: that is what turns `…Wrong` into a property of the log.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked)

/-- The reductions that both verifier versions run. The decoder and the
opening depend on the protocol version and are checked separately. -/
structure Stages.Reductions (O : blake3.Tables) (key : Key) (inputs : List (List Fp))
    (s : Stages) : Prop where
  pallas : (key.pallasReduction inputs s.proof s.start).runTables O = .ok s.pallas
  bits : (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).runTables O
    = .ok s.bits
  reduction : (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
    s.bits.transcript).runTables O = some (.ok s.reduction)
  switched : (key.ringSwitch s.reduction s.proof).runTables O = some (.ok s.switched)

theorem Stages.Run.reductions {O : blake3.Tables} {key : Key} {inputs : List (List Fp)}
    {scales : ℕ} {bytes : List UInt8} {s : Stages} (h : s.Run O key scales inputs bytes) :
    s.Reductions O key inputs :=
  ⟨h.pallas, h.bits, h.reduction, h.switched⟩

/-! ## The third stage -/

open Pallas in
/-- **A coordinate of the point that batches the equations is in its set**, for the values of
the slots: the challenge that the answer to the coordinate's sample gives is in the set of
`Pallas.zeroBelow_or_mem_of_batch` for the values of the equations and the coordinates before.
The point is the one that the transcript `t` samples against the oracles. -/
def PointWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (t : Transcript)
    (slots : ℕ → Fp) : Prop :=
  ∃ i < arity key.relation.equations.size,
    pallasOfBlock (O .transcript ((pointState O t i).sampleQuery 64))
      ∈ foldSet (arity key.relation.equations.size - i - 1)
        (tableAt ((challengeBlocks O t i).map pallasOfBlock)
          (equationValue key.relation publicInputs slots))

/-- **What an accepted third stage read and sampled**, by name, with the states of the
exchange between its steps. -/
structure PallasNames where
  /-- The masked sum of the slots' values, the stage's first message. -/
  linear : Pallas.Affine
  /-- The challenges of the rounds of the gate sumcheck. -/
  point : List Fp
  /-- The masked values of the forms at the point. -/
  factors : Array Pallas.Affine
  /-- The challenge of the projection. -/
  eta : Fp
  /-- The challenge of the batch of the forms. -/
  final : Fp
  /-- The exchange after the first message. -/
  afterMessage : Pallas.Exchange
  /-- The exchange after the gate sumcheck. -/
  afterGate : Pallas.Exchange
  /-- The exchange after the challenge of the projection. -/
  afterProjection : Pallas.Exchange
  /-- The exchange before the last challenge. -/
  before : Pallas.Exchange
  /-- The exchange at the end. -/
  last : Pallas.Exchange

open Pallas in
/-- **The names are those of an accepted third stage**, from the transcript `t`: each step of
`Pallas.reduce` ran from the state that the step before left, and gave what the names say.
The last step, `Pallas.finish`, is cut before its challenge (`finishPrefix`). -/
structure PallasRan (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (t : Transcript) (output : Pallas.Output) (n : PallasNames) : Prop where
  /-- The first message. -/
  message : message.result O
      (startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
    = .ok (n.linear, n.afterMessage)
  /-- The gate sumcheck. -/
  gate : (gateRounds key.relation ((Affine.public
      (-((key.relation.batch publicInputs t).runTables O).1.constant)).addScaled n.linear
      (-1))).result O n.afterMessage = .ok ((n.point, n.factors), n.afterGate)
  /-- The challenge of the projection, behind its proof of work. -/
  projection : grind.result O n.afterGate = .ok (n.eta, n.afterProjection)
  /-- The end of the exchange, before its last challenge. -/
  ending : finishPrefix.result O n.afterProjection = .ok ((), n.before)
  /-- The challenge of the batch of the forms, behind its proof of work. -/
  final : grind.result O n.before = .ok (n.final, n.last)
  /-- The batch that the stage leaves is the projected one. -/
  batch : output.batch = (project key.relation n.point n.eta
    ((key.relation.batch publicInputs t).runTables O).1 n.factors n.linear).1
  /-- The transcript that the stage leaves is the one at the end. -/
  transcript : output.transcript = n.last.transcript
  /-- The forms that the last challenge batches are as many as the layout says. -/
  forms : n.before.checks.size = formCount key.relation.pallasLayout

open Pallas in
/-- The challenge of a round of the gate sumcheck is in its set. The round is one that the
exchange ran (`GateRoundRan`), from the state after the first message: the claim before the
round, the challenges before it and its masked coefficients are what the exchange had and read,
and the challenge is the one that the state after them gives. -/
def GateWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof)
    (t : Transcript) (output : Pallas.Output) (slots pads : ℕ → Fp) : Prop :=
  ∃ n : PallasNames, PallasRan key O publicInputs proof t output n
    ∧ ∃ i < key.relation.gateRounds, ∃ (state : Affine × Array Fp) (masked : Array Affine)
        (x : Fp),
      GateRoundRan key.relation
          ((Affine.public (-((key.relation.batch publicInputs t).runTables O).1.constant)).addScaled
            n.linear (-1))
          O n.afterMessage n.afterGate
          (asked (gateRounds key.relation ((Affine.public
            (-((key.relation.batch publicInputs t).runTables O).1.constant)).addScaled n.linear
            (-1))) O n.afterMessage)
          i state masked x
        ∧ key.relation.gateCoordinate x ∈ gateRoundSetAt key.relation ((key.relation.batch publicInputs t).runTables O).1
          (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots)
          slots pads state.1 state.2.toList masked

open Pallas in
/-- The challenge of a product's own sacrifice is in its set, for a layout without a batch of
products. The challenge is one that the gate sumcheck sampled (`SampledBetween`), from the
state after the first message. -/
def OwnWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof)
    (t : Transcript) (output : Pallas.Output) (pads : ℕ → Fp) : Prop :=
  ∃ n : PallasNames, PallasRan key O publicInputs proof t output n
    ∧ key.relation.pallasLayout.batched = false
    ∧ ∃ j < key.relation.pallasLayout.products, ∃ tau : Fp,
      SampledBetween O n.afterMessage n.afterGate
          (asked (gateRounds key.relation ((Affine.public
            (-((key.relation.batch publicInputs t).runTables O).1.constant)).addScaled n.linear
            (-1))) O n.afterMessage) tau
        ∧ tau ∈ sacrificeSet pads (key.relation.pallasLayout.productStart j)

/-- A coordinate of the mix of the batch of the products is in its set, for a layout with a
batch. The coordinate is one that the check of the products sampled (`BatchMixHit`), from the
state after the challenge of the projection. -/
def BatchMixWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (t : Transcript) (output : Pallas.Output) (pads : ℕ → Fp) : Prop :=
  ∃ n : PallasNames, PallasRan key O publicInputs proof t output n
    ∧ key.relation.pallasLayout.batched = true
    ∧ BatchMixHit O key.relation.pallasLayout n.afterProjection n.before pads

/-- The challenge of a round of the sumcheck of the batch of the products is in its set, for a
layout with a batch. The challenge is one that the check of the products sampled
(`BatchRoundHit`). -/
def BatchRoundWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (t : Transcript) (output : Pallas.Output) (pads : ℕ → Fp) : Prop :=
  ∃ n : PallasNames, PallasRan key O publicInputs proof t output n
    ∧ key.relation.pallasLayout.batched = true
    ∧ BatchRoundHit O key.relation.pallasLayout n.afterProjection n.before pads

/-- The challenge of the sacrifice of the last product of the batch is in its set, for a
layout with a batch. The challenge is one that the check of the products sampled
(`BatchSacrificeHit`). -/
def BatchSacrificeWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (t : Transcript) (output : Pallas.Output) (pads : ℕ → Fp) : Prop :=
  ∃ n : PallasNames, PallasRan key O publicInputs proof t output n
    ∧ key.relation.pallasLayout.batched = true
    ∧ BatchSacrificeHit O key.relation.pallasLayout n.afterProjection n.before pads

/-- A challenge of the check of the products in one batch is in its set: a coordinate of the
mix, a round, or the sacrifice. -/
def BatchWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof)
    (t : Transcript) (output : Pallas.Output) (pads : ℕ → Fp) : Prop :=
  BatchMixWrong key O publicInputs proof t output pads
    ∨ BatchRoundWrong key O publicInputs proof t output pads
    ∨ BatchSacrificeWrong key O publicInputs proof t output pads

open Pallas in
/-- The challenge of the projection is in its set. -/
def EtaWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof)
    (t : Transcript) (output : Pallas.Output) (slots pads : ℕ → Fp) : Prop :=
  ∃ n : PallasNames, PallasRan key O publicInputs proof t output n
    ∧ n.eta ∈ projectionSet (n.linear.eval pads)
      (sentValues n.factors pads key.relation.gateDegrees.sum)
      (wordsValue ((key.relation.batch publicInputs t).runTables O).1.words slots)
      (tableValues key.relation
        ((key.relation.batch publicInputs t).runTables O).1.equations
        (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots)
        slots n.point)

open Pallas in
/-- The challenge of the batch of the forms is in its set. -/
def FormsWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof)
    (t : Transcript) (output : Pallas.Output) (slots pads : ℕ → Fp) : Prop :=
  ∃ n : PallasNames, PallasRan key O publicInputs proof t output n
    ∧ n.final ∈ batchSet pads (wordsValue output.batch.words slots)
      (project key.relation n.point n.eta
        ((key.relation.batch publicInputs t).runTables O).1 n.factors n.linear).2
      n.before.checks.toList

/-- **A challenge of the third stage's exchange is in its set**, for the values of the slots
and the pads, in the order of the stage's classes: a round of the gate sumcheck, a product's
own sacrifice, the projection, the check of the products in one batch, or the batch of the
forms. They are the alternatives of `gate_claim_or_round_of_reduce`. -/
def PallasRestWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (t : Transcript) (output : Pallas.Output) (slots pads : ℕ → Fp) : Prop :=
  GateWrong key O publicInputs proof t output slots pads
    ∨ OwnWrong key O publicInputs proof t output pads
    ∨ EtaWrong key O publicInputs proof t output slots pads
    ∨ BatchWrong key O publicInputs proof t output pads
    ∨ FormsWrong key O publicInputs proof t output slots pads

/-- **A challenge of the third stage is in its set**, for the values of the slots and the
pads: a coordinate of the point that batches the equations (`PointWrong`), or a challenge of
the exchange (`PallasRestWrong`). -/
def PallasWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof)
    (t : Transcript) (output : Pallas.Output) (slots pads : ℕ → Fp) : Prop :=
  PointWrong key O publicInputs t slots
    ∨ PallasRestWrong key O publicInputs proof t output slots pads

open Pallas in
/-- **The third stage, for one message.** Take a key whose relation has a form for every
product, its indices in range, and the first equation of each query of a point selection even.
When its masked Pallas reduction accepts, fix values of the slots, zero past the relation's
slots, and the pads. If what the stage leaves holds of them, then *either* the equations of the
relation hold of the slots' values and the public inputs, *or* a challenge of the stage is in
its set. The point that batches the equations is the one that the transcript samples
(`zero_or_mem_of_sampled_batch`), and the steps of the exchange are named
(`gate_claim_or_round_of_reduce`). -/
theorem equationsHold_or_pallasWrong {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript} {output : Pallas.Output}
    (h : (key.pallasReduction publicInputs proof t).runTables O = .ok output)
    (hforms : ProductsHaveForms key.relation) (hrange : key.relation.inRange = true)
    (heven : ∀ selection ∈ key.relation.selections.toList, Lookup.EvenEquations selection)
    (slots pads : ℕ → Fp) (hzero : ∀ i, key.relation.slots.size ≤ i → slots i = 0)
    (hholds : output.Holds slots pads) :
    EquationsHold key.relation publicInputs slots
      ∨ PallasWrong key O publicInputs proof t output slots pads := by
  obtain ⟨last, hreduce, -, htranscript⟩ := reduce_of_pallasReduction h
  obtain ⟨linear, point, factors, eta, final, before, e1, e2, e3, hbatch, hpoint, hfactors,
    hmessage, hgate, hgrind, hending, hfinal, hcount, hsound⟩ :=
    gate_claim_or_round_of_reduce hreduce hforms
  have hforms' : before.checks.size = formCount key.relation.pallasLayout := by
    simpa [startOf, formCount] using hcount
  have hran : PallasRan key O publicInputs proof t output
      ⟨linear, point, factors, eta, final, e1, e2, e3, before, last⟩ :=
    ⟨hmessage, hgate, hgrind, hending, hfinal, hbatch, htranscript, hforms'⟩
  have hwords := (constant_add_wordsValue_of_batch (O := O) (slots := fun _ => 0) key.relation
    publicInputs t (fun _ _ => rfl)).1
  have hfit := fit_of_batch (O := O) key.relation publicInputs t slots hrange heven
  rcases hsound (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots)
      slots pads (by rw [hwords]; exact hzero) hfit (Eq.symm hholds)
    with hclaim | hround | hown | hhit | heta | hlast
  · rcases zero_or_mem_of_sampled_batch O key.relation publicInputs t
        (equationValue key.relation publicInputs slots) (by
          rw [← gate_claim_eq_batch key.relation publicInputs t _ hzero hforms hfit, ← hclaim]
          ring) with hall | hmem
    · exact .inl hall
    · exact .inr (.inl hmem)
  · exact .inr (.inr (.inl ⟨_, hran, hround⟩))
  · obtain ⟨hbatched, j, -, hj, tau, hsampled, hmem⟩ := hown
    exact .inr (.inr (.inr (.inl ⟨_, hran, hbatched, j, hj, tau, hsampled, hmem⟩)))
  · obtain ⟨hbatched, hmix | hround | hsacrifice⟩ := hhit
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨_, hran, hbatched, hmix⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl ⟨_, hran, hbatched, hround⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl
        (.inr (.inr ⟨_, hran, hbatched, hsacrifice⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, hran, heta⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, hran, hlast⟩)))))

/-! ## The fourth stage -/

open Bitz Bitz.Join in
/-- **A challenge of the fourth stage is in its set**, for the bits of the message: the
exchange of the bit sumcheck gave challenges of which a round's is in its set, or one of the 25
mixes is. The alternative of `Bitz.Join.pallasClaim_or_mem`. -/
def BitSumcheckWrong (key : Key) (layout : BitzLayout) (O : blake3.Tables) (s : Stages)
    (bit : ℕ → Bool) : Prop :=
  ∃ c : BitSumcheck.Challenges,
    (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits key.logBits
        s.proof.bits).result O s.pallas.transcript = .ok (c, s.bits.transcript)
      ∧ ((∃ (i : ℕ) (hi : i < c.point.length),
          c.point[i] ∈ BitSumcheck.roundSet key.relation s.pallas.batch.words layout bit
            s.proof.bits c.mixes (c.point.take i))
        ∨ ∃ j < 25, c.mixes.getD j 0 ∈ Bridge.mixSet
          (Bridge.columnErrors key.relation s.pallas.batch.words layout bit
            (s.proof.bits.columns.toList.map (·.toNat)))
          (c.mixes.take j))

open Bitz Bitz.Join in
/-- **The fourth stage, for the stages of an accepted verifier.** If what the BitZ reduction
establishes about the bit sumcheck holds of the bits of the message, then *either* the claim
that the masked Pallas reduction left holds of them, *or* a challenge of the stage is in its
set. The slots are taken to be among the bits that the sumcheck counts. -/
theorem pallasClaim_or_wrong {O : blake3.Tables} {key : Key} {publicInputs : List (List Fp)}
    {s : Stages} (hrun : s.Reductions O key publicInputs)
    {layout : BitzLayout} (hlayout : key.bitz? = some layout)
    (hslots : Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (bit : ℕ → Bool)
    (hclaim : BitSumcheckClaim layout s.pallas.claim s.bits.terminal
      s.proof.bits.columns.toList bit) :
    PallasClaim key.relation layout s.pallas bit ∨ BitSumcheckWrong key layout O s bit := by
  obtain ⟨c, hexchange, -⟩ := Key.exchange_of_bitSumcheckWithin hrun.bits
  rcases pallasClaim_or_mem hlayout hrun.bits hexchange hslots bit hclaim with h | h | h
  · exact .inl h
  · exact .inr ⟨c, hexchange, .inl h⟩
  · exact .inr ⟨c, hexchange, .inr h⟩

/-! ## The fifth stage -/

open Bitz Bitz.Join in
/-- **A challenge of the fifth stage is in its set**, for the bits, their values and the masks
of the message: a challenge of the product tree is in its set, or each of the three primes is
in the set of the bridge's residual. The alternative of `Bitz.Join.bitSumcheckClaim_or_mem`. -/
def BitzWrong (layout : BitzLayout) (s : Stages) (bit : ℕ → Bool) (masks : ℕ → F128) : Prop :=
  ProductTree.Hit (ProductTree.forestSets (Powers.new (· * ·)) layout
      s.reduction.exchange.messages masks
      (ProductTree.leafTable (Powers.new (· * ·)) layout
        (Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits)
        s.reduction.exchange.messages bit))
    ∨ ∀ prime ∈ s.reduction.exchange.messages.primes,
      prime ∈ Bridge.primeSet (Bridge.residual bit
        (pallasBridge layout (Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits))
        layout.quotientStart s.reduction.exchange.messages.bridgeQuotient)

open Bitz Bitz.Join RingSwitch.Join RingSwitch.Packing in
/-- **The fifth stage, for the stages of an accepted verifier and a message.** If the claim of
the BitZ reduction holds of the message, as the sum over the witness grid
(`RingSwitch.Join.BitzHolds`), then *either* what the reduction establishes about the bit
sumcheck holds of the message's bits, *or* a challenge of the stage is in its set. The seven bases
of the test of primality are taken to be enough. -/
theorem bitSumcheckClaim_or_wrong (htest : BasesSuffice) {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {s : Stages}
    (hrun : s.Reductions O key publicInputs) {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) {message : List F128}
    (hclaim : BitzHolds layout s.reduction.claim message) :
    BitSumcheckClaim layout s.pallas.claim s.bits.terminal s.proof.bits.columns.toList
        (bitOf layout.endWord message)
      ∨ BitzWrong layout s (bitOf layout.endWord message)
        (masksOf layout.endWord (wordOf message)) := by
  obtain ⟨hvalues, hclear, hsum⟩ := gridSum_of_bitzHolds hclaim
  rcases bitSumcheckClaim_or_mem htest hlayout hrun.pallas hrun.bits hrun.reduction
      (bitOf layout.endWord message) (bitsOf layout.endWord (wordOf message))
      (masksOf layout.endWord (wordOf message)) ⟨hvalues, hclear, hsum⟩ with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## The sixth stage -/

open RingSwitch RingSwitch.Join RingSwitch.Packing in
/-- **A challenge of the sixth stage is in its set**, for the message: the stage ran its steps
from the exchange at its start, and a challenge of them is in its set
(`RingSwitch.Join.Hit`). The alternative of `RingSwitch.Join.bitz_of_packed`. -/
def RingSwitchWrong (key : Key) (setup : Setup) (O : blake3.Tables) (s : Stages)
    (message : List F128) : Prop :=
  ∃ steps : Steps,
    Ran O setup s.reduction.claim
        (start s.reduction.exchange.context s.proof setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ Hit (dualBasis (· * ·)) setup s.reduction.claim s.switched steps message

open RingSwitch RingSwitch.Join RingSwitch.Packing in
/-- **The sixth stage, for the stages of an accepted verifier and a message.** If the packed
claim that the stage leaves holds of the message, then *either* the claim of the BitZ reduction
holds of it, as the sum over the witness grid, and the gates and the bindings of the key's
binary circuit hold of its bits, *or* a challenge of the stage is in its set. -/
theorem bitzHolds_or_wrong {O : blake3.Tables} {key : Key} {publicInputs : List (List Fp)}
    {s : Stages} (hrun : s.Reductions O key publicInputs) {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) {setup : Setup}
    (hsetup : key.ringSwitchSetup? = some setup) {message : List F128}
    (hpacked : PackedHolds s.switched.packed.weights s.switched.packed.target message) :
    (BitzHolds layout s.reduction.claim message
        ∧ BinaryHolds setup.circuit layout.endWord message)
      ∨ RingSwitchWrong key setup O s message := by
  obtain ⟨setup', steps, hsetup', hran, hall⟩ := bitz_of_packed hlayout hrun.switched
  obtain rfl : setup' = setup := Option.some.inj (hsetup'.symm.trans hsetup)
  rcases hall message hpacked with h | h
  · exact .inl h
  · exact .inr ⟨steps, hran, h⟩

end PQZcash.Hinoki.Composition

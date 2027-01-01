module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Switch
import all Init.Data.String.Defs

@[expose] public section

/-!
# The classes of the binary circuit

The first part of the sixth stage of Hinoki's verifier, for a key with a binary circuit, has
seven classes of challenges (`BinaryCounts.classes` in
`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean`). This file gives six of them as
families of blocks (`Blocks`), with the bound on their sets, and ties the lemma of the binary
circuit (`Gates.gates_of_binaryClaim`) and the lemma of the batch (`Packing.claims_of_batch`) to
the log of a run.

## The classes

Five are behind a proof of work, inside the sumcheck over the products. Their sets take the
committed message and nothing else that the transcript does not hold, so their reading is the
message alone.

* `gatesBlocks`: the point that batches the gates, in `Gates.gateSet`, of density
  `arity gates / 2 ^ 128`.
* `productBlocks j`: the challenge of round `j` over the products, in its `Gates.roundSet`. Two
  elements at most.
* `tauBlocks`: the challenge of the sacrifice, in `Gates.sacrificeSet`. One element at most.
* `joinBlocks`: the challenge that joins the children, in `Gates.joinSet`. Two at most.
* `fourBlocks`: the block of four, in a `Gates.hyperplane`, of density `1 / 2 ^ 128`.

The sixth has no proof of work:

* `betaBlocks`: the scalar that batches the two claims, in `Packing.batchSet`. One element at
  most. Its set takes the claim of the BitZ reduction and the weights of the bound bits too.

## The ties

`bad_of_gatesHit`: a challenge of the sumcheck over the products in its set (`Gates.Hit`) makes
the log of a run bad in one of the five classes, *or* it is the weights of the bound bits that
are in their hyperplane, *or* one of the two pair events holds. `bad_of_batchHit` is the tie of
the scalar of the batch.

## What is proved, and what is not

The bounds on the sets and the two ties. The class of the weights of the bound bits is not
tied here: they are answers of the keyed oracle to a seed, and not a block of the transcript.
`bad_of_gatesHit` leaves their case as it is, and `Verifier/RingSwitch/Weights.lean` ties it.
`Blocks.Fixed` of the six families is a hypothesis of the bounds on the chance, and
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Fixed.lean` proves it.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open Bitz (fieldBytes length_fieldBytes)
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Composition.BitzTie (Runs)
open PQZcash.Hinoki.Step (asked)
open scoped ENNReal NNReal NNRat

variable {α : Type} {O : blake3.Tables} {Q : List blake3.Query}

/-! ## Sets of points -/

/-- A coordinate of the list of a point is the coordinate of the point. -/
theorem getD_ofFn {count : ℕ} (p : Fin count → F128) (i : Fin count) :
    (List.ofFn p).getD i 0 = p i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- **A set of points is thin**, if the points of its blocks are in a finite set that is. -/
theorem dense_points {count m : ℕ} (S : Finset (Fin count → F128))
    (hS : S.card * 2 ^ 128 ≤ m * (2 ^ 128) ^ count) {P : List F128 → Prop}
    (h : ∀ p : Fin count → F128, P (List.ofFn p) → p ∈ S) :
    {p : Fin count → F128 | P (List.ofFn p)}.ncard * 2 ^ 128 ≤ m * (2 ^ 128) ^ count := by
  have hle : {p : Fin count → F128 | P (List.ofFn p)}.ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun p hp => h p hp) (Finset.finite_toSet _)
  exact (Nat.mul_le_mul_right _ hle).trans hS

/-! ## The sumcheck over the products, at its challenges -/

/-- **The sumcheck over the products, at each of its challenges.** If it runs, the tag is
absorbed, the point that batches the gates runs after it, the linear term is read, the rounds
run, the two children are read, the sacrifice runs, the two differences are read, the join runs,
and the block of four runs after the layer. -/
theorem parts_of_binaryExchange {gates products : ℕ} {e last : Bitz.Exchange}
    {m : BinaryMessages} (h : Runs (binaryExchange gates products) O Q e m last) :
    ∃ tagged pointed lined rounded lefted righted taued firsted seconded layered : Bitz.Exchange,
      (RingSwitch.absorb "masked binary gate sumcheck v1".toUTF8.toList).result O e
          = .ok ((), tagged)
        ∧ Runs (Bitz.challenge (arity gates)) O Q tagged m.point pointed
        ∧ Bitz.field.result O pointed = .ok (m.linear, lined)
        ∧ Runs (Bitz.rounds (arity products)) O Q lined m.layer.rounds rounded
        ∧ Bitz.field.result O rounded = .ok (m.layer.left, lefted)
        ∧ Bitz.field.result O lefted = .ok (m.layer.right, righted)
        ∧ Runs Bitz.scalar O Q righted m.layer.tau taued
        ∧ Bitz.field.result O taued = .ok (m.layer.first, firsted)
        ∧ Bitz.field.result O firsted = .ok (m.layer.second, seconded)
        ∧ Runs Bitz.scalar O Q seconded m.layer.join layered
        ∧ (Bitz.layer (arity products)).result O lined = .ok (m.layer, layered)
        ∧ Runs (Bitz.challenge 4) O Q layered m.batch last := by
  rw [binaryExchange] at h
  obtain ⟨u, tagged, htag, h⟩ := h.of_bind
  obtain ⟨point, pointed, hpoint, h⟩ := h.of_bind
  obtain ⟨linear, lined, hlinear, h⟩ := h.of_bind
  obtain ⟨layer, layered, hlayer, h⟩ := h.of_bind
  obtain ⟨batch, final, hbatch, h⟩ := h.of_bind
  obtain ⟨hm, hlast⟩ := h.of_pure
  rw [hlast] at hbatch
  have hwhole := hlayer.1
  rw [Bitz.layer] at hlayer
  obtain ⟨rounds, rounded, hrounds, hlayer⟩ := hlayer.of_bind
  obtain ⟨left, lefted, hleft, hlayer⟩ := hlayer.of_bind
  obtain ⟨right, righted, hright, hlayer⟩ := hlayer.of_bind
  obtain ⟨tau, taued, htau, hlayer⟩ := hlayer.of_bind
  split at hlayer
  · exact absurd hlayer Runs.not_refuse
  · obtain ⟨first, firsted, hfirst, hlayer⟩ := hlayer.of_bind
    obtain ⟨second, seconded, hsecond, hlayer⟩ := hlayer.of_bind
    obtain ⟨join, joined, hjoin, hlayer⟩ := hlayer.of_bind
    obtain ⟨hlayerEq, hjoined⟩ := hlayer.of_pure
    rw [hjoined] at hjoin
    subst hlayerEq
    subst hm
    exact ⟨tagged, pointed, lined, rounded, lefted, righted, taued, firsted, seconded, layered,
      htag.1, hpoint, hlinear.1, hrounds, hleft.1, hright.1, htau, hfirst.1, hsecond.1, hjoin,
      hwhole, hbatch⟩

/-! ## What leads to each challenge -/

/-- What leads to the point that batches the gates: the tag. -/
def gatesLead (_ : Unit) : Bitz.Step Unit :=
  RingSwitch.absorb "masked binary gate sumcheck v1".toUTF8.toList

/-- **The data of the lead of a round over the products**: the point that batches the gates, the
linear term, the rounds before the round, and the two masked fields of the round. -/
structure ProductData where
  /-- The point that batches the gates. -/
  point : List F128
  /-- The masked linear term. -/
  linear : F128
  /-- The rounds before the round, and the two masked fields of the round. -/
  round : RoundLeadData

/-- What leads to the challenge of round `j` over the products: the point, the linear term, the
rounds before round `j`, and the two masked fields of the round. -/
def productLead (c : Circuit) (j : ℕ) (_ : Unit) : Bitz.Step ProductData :=
  RingSwitch.absorb "masked binary gate sumcheck v1".toUTF8.toList >>= fun _ =>
    Bitz.challenge (arity c.gates) >>= fun point =>
      Bitz.field >>= fun linear =>
        roundLead j >>= fun d => Pure.pure { point := point, linear := linear, round := d }

/-- **The data of the lead of the sacrifice, and of the lead of the join**: the point that
batches the gates, the linear term, the rounds, and the two masked children. -/
structure ChildrenData where
  /-- The point that batches the gates. -/
  point : List F128
  /-- The masked linear term. -/
  linear : F128
  /-- The rounds over the products. -/
  rounds : List Bitz.Round
  /-- The masked left child. -/
  left : F128
  /-- The masked right child. -/
  right : F128

/-- What leads to the challenge of the sacrifice: the point, the linear term, the rounds, and
the two masked children. -/
def tauLead (c : Circuit) (_ : Unit) : Bitz.Step ChildrenData :=
  RingSwitch.absorb "masked binary gate sumcheck v1".toUTF8.toList >>= fun _ =>
    Bitz.challenge (arity c.gates) >>= fun point =>
      Bitz.field >>= fun linear =>
        Bitz.rounds (arity c.products) >>= fun rounds =>
          Bitz.field >>= fun left =>
            Bitz.field >>= fun right =>
              Pure.pure
                { point := point, linear := linear, rounds := rounds, left := left,
                  right := right }

/-- What leads to the challenge that joins the children: what leads to the sacrifice, its
challenge, and the two differences. It returns what the set of the join takes. -/
def joinLead (c : Circuit) (_ : Unit) : Bitz.Step ChildrenData :=
  tauLead c () >>= fun d =>
    Bitz.scalar >>= fun _ => Bitz.field >>= fun _ => Bitz.field >>= fun _ => Pure.pure d

/-- **The data of the lead of the block of four**: the point that batches the gates, the linear
term, and the layer. -/
structure FourData where
  /-- The point that batches the gates. -/
  point : List F128
  /-- The masked linear term. -/
  linear : F128
  /-- The layer: the rounds, the two masked children, the sacrifice, and the challenge that
  joins the children. -/
  layer : Bitz.Layer

/-- What leads to the block of four: the point, the linear term and the layer. -/
def fourLead (c : Circuit) (_ : Unit) : Bitz.Step FourData :=
  RingSwitch.absorb "masked binary gate sumcheck v1".toUTF8.toList >>= fun _ =>
    Bitz.challenge (arity c.gates) >>= fun point =>
      Bitz.field >>= fun linear =>
        Bitz.layer (arity c.products) >>= fun layer =>
          Pure.pure { point := point, linear := linear, layer := layer }

/-- What leads to the scalar of the batch: the sumcheck over the products, the weights of the
bound bits, and the two targets, which the transcript absorbs. It returns the messages of the
sumcheck. -/
def betaLead (setup : Setup) (c : Circuit) (arithmetic : Bitz.SumClaim) :
    Bitz.Step BinaryMessages :=
  binaryExchange c.gates c.products >>= fun m =>
    bindingStep c >>= fun weights =>
      RingSwitch.absorb (fieldBytes arithmetic.target) >>= fun _ =>
        RingSwitch.absorb (fieldBytes
          (binaryClaim (· * ·) c setup.masks.gkr.words m
            (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m))
            weights).target) >>= fun _ => Pure.pure m

/-- The tag keeps the transcript. -/
theorem keeps_gatesLead : Keeps (gatesLead ()) := keeps_absorb (by decide +kernel)

/-- What leads to a round over the products keeps the transcript. -/
theorem keeps_productLead (c : Circuit) (j : ℕ) : Keeps (productLead c j ()) :=
  Keeps.bind (keeps_absorb (by decide +kernel)) fun _ => Keeps.bind (keeps_challenge _) fun _ =>
    Keeps.bind keeps_field fun _ => Keeps.bind (keeps_roundLead j) fun _ => Keeps.pure _

/-- What leads to the sacrifice keeps the transcript. -/
theorem keeps_tauLead (c : Circuit) : Keeps (tauLead c ()) :=
  Keeps.bind (keeps_absorb (by decide +kernel)) fun _ => Keeps.bind (keeps_challenge _) fun _ =>
    Keeps.bind keeps_field fun _ => Keeps.bind (keeps_rounds _) fun _ =>
      Keeps.bind keeps_field fun _ => Keeps.bind keeps_field fun _ => Keeps.pure _

/-- What leads to the join keeps the transcript. -/
theorem keeps_joinLead (c : Circuit) : Keeps (joinLead c ()) :=
  Keeps.bind (keeps_tauLead c) fun _ => Keeps.bind keeps_scalar fun _ =>
    Keeps.bind keeps_field fun _ => Keeps.bind keeps_field fun _ => Keeps.pure _

/-- What leads to the block of four keeps the transcript. -/
theorem keeps_fourLead (c : Circuit) : Keeps (fourLead c ()) :=
  Keeps.bind (keeps_absorb (by decide +kernel)) fun _ => Keeps.bind (keeps_challenge _) fun _ =>
    Keeps.bind keeps_field fun _ => Keeps.bind (keeps_layer _) fun _ => Keeps.pure _

/-- What leads to the scalar of the batch keeps the transcript. -/
theorem keeps_betaLead (setup : Setup) (c : Circuit) (arithmetic : Bitz.SumClaim) :
    Keeps (betaLead setup c arithmetic) :=
  Keeps.bind (keeps_binaryExchange _ _) fun _ => Keeps.bind (keeps_bindingStep c) fun _ =>
    Keeps.bind (keeps_absorb (by rw [length_fieldBytes]; norm_num)) fun _ =>
      Keeps.bind (keeps_absorb (by rw [length_fieldBytes]; norm_num)) fun _ => Keeps.pure _

/-! ## The six classes -/

/-- The masks of the sumcheck over the products in a message: the words after those of the
product tree's masks. -/
def binaryMasks (setup : Setup) (message : List F128) (k : ℕ) : F128 :=
  masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k)

/-- **The point that batches the gates is in its set**, for a message. -/
def GatesMem (setup : Setup) (c : Circuit) (_ : Unit) (message : List F128)
    (block : List F128) : Prop :=
  (fun i : Fin (arity c.gates) => block.getD i 0)
    ∈ gateSet c (bitsOf setup.masks.witnessWords (wordOf message))

/-- **The challenge of round `j` over the products is in its set**, for the data of its lead
and a message. -/
def ProductMem (setup : Setup) (c : Circuit) (j : ℕ) (d : ProductData) (message : List F128)
    (block : List F128) : Prop :=
  block.headD 0 ∈ roundSetAfter (binaryMasks setup message)
    (leftAt c (bitsOf setup.masks.witnessWords (wordOf message)))
    (rightAt c (bitsOf setup.masks.witnessWords (wordOf message)) d.point)
    (d.linear + binaryMasks setup message 0) d.round.before 1 (arity c.products - j - 1)
    d.round.endpoint d.round.high

/-- **The challenge of the sacrifice is in its set**, for a message. -/
def TauMem (setup : Setup) (c : Circuit) (_ : ChildrenData) (message : List F128)
    (block : List F128) : Prop :=
  block.headD 0 ∈ sacrificeSet (binaryMasks setup message) (1 + 2 * arity c.products)

/-- **The challenge that joins the children is in its set**, for the data of its lead and a
message. -/
def JoinMem (setup : Setup) (c : Circuit) (d : ChildrenData) (message : List F128)
    (block : List F128) : Prop :=
  block.headD 0
    ∈ joinSet
      (linearGap c (bitsOf setup.masks.witnessWords (wordOf message))
        (binaryMasks setup message) d.point d.linear)
      (leftGap c (bitsOf setup.masks.witnessWords (wordOf message))
        (binaryMasks setup message) d.rounds d.left)
      (rightGap c (bitsOf setup.masks.witnessWords (wordOf message))
        (binaryMasks setup message) d.point d.rounds d.right)

/-- **The block of four is in its hyperplane**, for the data of its lead and a message. -/
def FourMem (setup : Setup) (c : Circuit) (d : FourData) (message : List F128)
    (block : List F128) : Prop :=
  (fun i : Fin 4 => block.getD i 0)
    ∈ hyperplane (checkValues d.linear d.layer (binaryMasks setup message))
      (joinedGap c (bitsOf setup.masks.witnessWords (wordOf message))
        (binaryMasks setup message) d.point d.linear d.layer)

/-- **The scalar of the batch is in its set**, for the messages of the sumcheck over the
products and a reading. -/
def BetaMem (setup : Setup) (c : Circuit) (m : BinaryMessages) (r : Reading)
    (block : List F128) : Prop :=
  block.headD 0
    ∈ batchSet setup r.claim
      (binaryClaim (· * ·) c setup.masks.gkr.words m
        (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m))
        r.weights)
      (bitsOf setup.masks.witnessWords (wordOf r.message))
      (masksOf setup.masks.witnessWords (wordOf r.message))

/-- The class of the point that batches the gates. -/
def gatesBlocks (setup : Setup) (c : Circuit) : Blocks (List F128) :=
  Blocks.ofWork (arity c.gates) gatesLead (GatesMem setup c)

/-- The class of round `j` over the products. -/
def productBlocks (setup : Setup) (c : Circuit) (j : ℕ) : Blocks (List F128) :=
  Blocks.ofWork 1 (productLead c j) (ProductMem setup c j)

/-- The class of the sacrifice. -/
def tauBlocks (setup : Setup) (c : Circuit) : Blocks (List F128) :=
  Blocks.ofWork 1 (tauLead c) (TauMem setup c)

/-- The class of the join. -/
def joinBlocks (setup : Setup) (c : Circuit) : Blocks (List F128) :=
  Blocks.ofWork 1 (joinLead c) (JoinMem setup c)

/-- The class of the block of four. -/
def fourBlocks (setup : Setup) (c : Circuit) : Blocks (List F128) :=
  Blocks.ofWork 4 (fourLead c) (FourMem setup c)

/-- The class of the scalar of the batch, which has no proof of work. -/
def betaBlocks (setup : Setup) (c : Circuit) : Blocks Reading :=
  Blocks.ofPlain (betaLead setup c) (BetaMem setup c)

/-- The sets of the point that batches the gates have density `arity gates / 2 ^ 128`. -/
theorem dense_gatesBlocks (setup : Setup) (c : Circuit) :
    (gatesBlocks setup c).Dense (arity c.gates) (arity c.gates) :=
  Blocks.dense_ofWork _ fun _ message =>
    dense_points (gateSet c (bitsOf setup.masks.witnessWords (wordOf message)))
      (by
        have h := card_gateSet_mul_le c (bitsOf setup.masks.witnessWords (wordOf message))
        rwa [F128.card] at h)
      fun p hp => by
        have hfun : (fun i : Fin (arity c.gates) => (List.ofFn p).getD i 0) = p :=
          funext fun i => getD_ofFn p i
        rw [GatesMem, hfun] at hp
        exact hp

/-- The sets of a round over the products have two elements at most. -/
theorem dense_productBlocks (setup : Setup) (c : Circuit) (j : ℕ) :
    (productBlocks setup c j).Dense 1 2 :=
  Blocks.dense_ofWork _ fun _ _ => dense_one _ (card_roundSetAfter_le _ _ _ _ _ _ _ _ _)
    fun _ h => h

/-- The sets of the sacrifice have one element at most. -/
theorem dense_tauBlocks (setup : Setup) (c : Circuit) : (tauBlocks setup c).Dense 1 1 :=
  Blocks.dense_ofWork _ fun _ _ => dense_one _ (card_sacrificeSet_le _ _) fun _ h => h

/-- The sets of the join have two elements at most. -/
theorem dense_joinBlocks (setup : Setup) (c : Circuit) : (joinBlocks setup c).Dense 1 2 :=
  Blocks.dense_ofWork _ fun _ _ => dense_one _ (card_joinSet_le _ _ _) fun _ h => h

/-- The sets of the block of four have density `1 / 2 ^ 128`. -/
theorem dense_fourBlocks (setup : Setup) (c : Circuit) : (fourBlocks setup c).Dense 4 1 :=
  Blocks.dense_ofWork _ fun d message =>
    dense_points
      (hyperplane (checkValues d.linear d.layer (binaryMasks setup message))
        (joinedGap c (bitsOf setup.masks.witnessWords (wordOf message))
          (binaryMasks setup message) d.point d.linear d.layer))
      (by
        have h := card_hyperplane_mul_le (checkValues d.linear d.layer (binaryMasks setup message))
          (joinedGap c (bitsOf setup.masks.witnessWords (wordOf message))
            (binaryMasks setup message) d.point d.linear d.layer)
        rwa [F128.card, ← Nat.one_mul ((2 ^ 128) ^ 4)] at h)
      fun p hp => by
        have hfun : (fun i : Fin 4 => (List.ofFn p).getD i 0) = p :=
          funext fun i => getD_ofFn p i
        rw [FourMem, hfun] at hp
        exact hp

/-- The sets of the scalar of the batch have one element at most. -/
theorem dense_betaBlocks (setup : Setup) (c : Circuit) : (betaBlocks setup c).Dense 1 1 :=
  Blocks.dense_ofPlain _ fun _ _ => dense_one _ (card_batchSet_le _ _ _ _ _) fun _ h => h

/-! ## The ties -/

/-- A transcript that has just absorbed a message can start a block. -/
theorem startsBlock_absorb (t : Transcript) (message : List UInt8) :
    StartsBlock (t.absorb message) := by
  intro output h
  simp [Transcript.absorb] at h

/-- **A challenge of the sumcheck over the products in its set makes the log bad.** Take the
steps of an accepted stage for a key with a binary circuit, whose queries are queries of a
computation `G`, from a transcript that is valid and in the context of the ring switch, and a
reading of the message that is right where a block of the stage is first touched. If a challenge
of the sumcheck over the products is in its set (`Gates.Hit`), then *either* the log of `G` is
bad in the class of the point that batches the gates, which then has a coordinate, of a round,
of the sacrifice, of the join or of the block of four, *or* the weights of the bound bits are in
their hyperplane, *or* a work in the log was asked before its digest, *or* two digests in it
agree in their first 32 bytes. -/
theorem bad_of_gatesHit {G : Blake3Comp α} {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first : Bitz.Exchange} {output : Output} {steps : Steps}
    (hasks : Asks O Q setup arithmetic first output steps) (hQ : ∀ x ∈ Q, x ∈ G.queries O)
    (hvalid : first.transcript.Valid) (hcontext : first.transcript.context = .ringSwitch)
    (reading : blake3.Log → Transcript → Blake3Comp (List F128)) {message : List F128}
    (hreads : Reads G O reading first.transcript message) {b : BinarySteps}
    (hb : steps.binary = some b)
    (hhit : Gates.Hit b.circuit (bitsOf setup.masks.witnessWords (wordOf message))
      (binaryMasks setup message) b.messages b.weights) :
    (arity b.circuit.gates ≠ 0
        ∧ ((gatesBlocks setup b.circuit).workWay reading (arity b.circuit.gates)
          (arity b.circuit.gates)).Bad (G.logFrom O []))
      ∨ (∃ j < arity b.circuit.products,
        ((productBlocks setup b.circuit j).workWay reading 1 2).Bad (G.logFrom O []))
      ∨ ((tauBlocks setup b.circuit).workWay reading 1 1).Bad (G.logFrom O [])
      ∨ ((joinBlocks setup b.circuit).workWay reading 1 2).Bad (G.logFrom O [])
      ∨ ((fourBlocks setup b.circuit).workWay reading 4 1).Bad (G.logFrom O [])
      ∨ (fun t : Fin (boundList b.circuit).length => b.weights.getD t 0)
        ∈ hyperplane
          (differences b.circuit (bitsOf setup.masks.witnessWords (wordOf message)))
          (joinedGap b.circuit (bitsOf setup.masks.witnessWords (wordOf message))
              (binaryMasks setup message) b.messages.point b.messages.linear b.messages.layer
            + ∑ i : Fin 4, b.messages.batch.getD i 0
              * checkValues b.messages.linear b.messages.layer (binaryMasks setup message) i)
      ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  have hran := hasks.ran.binaryRan hb
  have hread := RingSwitch.of_binaryExchange hran.sumcheck
  obtain ⟨tagged, pointed, lined, rounded, lefted, righted, taued, firsted, seconded, layered,
    htag, hpoint, hlinear, hrounds, hleft, hright, htau, hfirst, hsecond, hjoin, hlayer,
    hbatch⟩ := parts_of_binaryExchange (Q := Q) ⟨hran.sumcheck, hasks.sumcheck b hb⟩
  -- What leads to the sacrifice, which the join's lead starts with.
  have htauReach : (tauLead b.circuit ()).result O first
      = .ok ({ point := b.messages.point, linear := b.messages.linear,
               rounds := b.messages.layer.rounds, left := b.messages.layer.left,
               right := b.messages.layer.right }, righted) :=
    (result_bind_of htag).trans ((result_bind_of hpoint.1).trans ((result_bind_of hlinear).trans
      ((result_bind_of hrounds.1).trans ((result_bind_of hleft).trans
        ((result_bind_of hright).trans rfl)))))
  cases hhit with
  | gates h =>
    by_cases hzero : arity b.circuit.gates = 0
    · -- With no coordinate the set of the point is empty.
      exfalso
      have hcard := card_gateSet_mul_le b.circuit
        (bitsOf setup.masks.witnessWords (wordOf message))
      have hright : arity b.circuit.gates * Fintype.card F128 ^ arity b.circuit.gates = 0 := by
        rw [hzero, Nat.zero_mul]
      rw [hright, F128.card] at hcard
      have hempty : (gateSet b.circuit
          (bitsOf setup.masks.witnessWords (wordOf message))).card = 0 := by
        omega
      rw [Finset.card_eq_zero.mp hempty] at h
      exact absurd h (Finset.notMem_empty _)
    · have hkept := keeps_gatesLead O first _ tagged htag
      rcases bad_of_challenge (m := arity b.circuit.gates) hzero gatesLead
        (GatesMem setup b.circuit) reading G (param := ()) htag (hpoint.mono hQ)
        (hkept.valid hvalid) (by rw [hkept.context]; exact hcontext) (r := message) h
        (fun nonce after x before' hlog htouch => hreads.work tagged.transcript nonce _
        (hkept.valid hvalid)
        hkept.context hkept.history after x before' hlog htouch) with
        hbad | hguess | hcollision
      · exact Or.inl ⟨hzero, hbad⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hguess))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcollision))))))
  | round h =>
    obtain ⟨j, round, hget, hmem⟩ := exists_of_roundHit h
    have hj : j < arity b.circuit.products := by
      rw [← hread.rounds_length]
      exact (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨round', before, after, hget', hlead, hscalar⟩ := scalar_of_rounds hrounds hj
    rw [hget, Option.some.injEq] at hget'
    subst hget'
    have hreach : (productLead b.circuit j ()).result O first
        = .ok ({ point := b.messages.point, linear := b.messages.linear,
                 round := { before := b.messages.layer.rounds.take j,
                            endpoint := round.endpoint, high := round.high } }, before) :=
      (result_bind_of htag).trans ((result_bind_of hpoint.1).trans
        ((result_bind_of hlinear).trans ((result_bind_of hlead).trans rfl)))
    have hkept := keeps_productLead b.circuit j O first _ before hreach
    rw [Bitz.scalar] at hscalar
    obtain ⟨block, state, hblock, hpure⟩ := hscalar.of_bind
    obtain ⟨hhead, -⟩ := hpure.of_pure
    have hmem' : ProductMem setup b.circuit j
        { point := b.messages.point, linear := b.messages.linear,
          round := { before := b.messages.layer.rounds.take j, endpoint := round.endpoint,
                     high := round.high } } message block := by
      simp only [ProductMem]
      rw [hhead, ← hread.rounds_length]
      exact hmem
    rcases bad_of_challenge (m := 2) one_ne_zero (productLead b.circuit j)
      (ProductMem setup b.circuit j) reading G (param := ()) hreach (hblock.mono hQ)
      (hkept.valid hvalid) (by rw [hkept.context]; exact hcontext) hmem'
      (fun nonce after x before' hlog htouch => hreads.work before.transcript nonce 1
        (hkept.valid hvalid)
        hkept.context hkept.history after x before' hlog htouch) with
      hbad | hguess | hcollision
    · exact Or.inr (Or.inl ⟨j, hj, hbad⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hguess))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcollision))))))
  | sacrifice h =>
    have hkept := keeps_tauLead b.circuit O first _ righted htauReach
    rw [Bitz.scalar] at htau
    obtain ⟨block, state, hblock, hpure⟩ := htau.of_bind
    obtain ⟨hhead, -⟩ := hpure.of_pure
    have hmem' : TauMem setup b.circuit
        { point := b.messages.point, linear := b.messages.linear,
          rounds := b.messages.layer.rounds, left := b.messages.layer.left,
          right := b.messages.layer.right } message block := by
      simp only [TauMem]
      rw [hhead, ← hread.rounds_length]
      exact h
    rcases bad_of_challenge (m := 1) one_ne_zero (tauLead b.circuit) (TauMem setup b.circuit)
      reading G (param := ()) htauReach (hblock.mono hQ) (hkept.valid hvalid)
      (by rw [hkept.context]; exact hcontext) hmem'
      (fun nonce after x before' hlog htouch => hreads.work righted.transcript nonce 1
        (hkept.valid hvalid)
        hkept.context hkept.history after x before' hlog htouch) with
      hbad | hguess | hcollision
    · exact Or.inr (Or.inr (Or.inl hbad))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hguess))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcollision))))))
  | join h =>
    have hreach : (joinLead b.circuit ()).result O first
        = .ok ({ point := b.messages.point, linear := b.messages.linear,
                 rounds := b.messages.layer.rounds, left := b.messages.layer.left,
                 right := b.messages.layer.right }, seconded) :=
      (result_bind_of htauReach).trans ((result_bind_of htau.1).trans
        ((result_bind_of hfirst).trans ((result_bind_of hsecond).trans rfl)))
    have hkept := keeps_joinLead b.circuit O first _ seconded hreach
    rw [Bitz.scalar] at hjoin
    obtain ⟨block, state, hblock, hpure⟩ := hjoin.of_bind
    obtain ⟨hhead, -⟩ := hpure.of_pure
    have hmem' : JoinMem setup b.circuit
        { point := b.messages.point, linear := b.messages.linear,
          rounds := b.messages.layer.rounds, left := b.messages.layer.left,
          right := b.messages.layer.right } message block := by
      simp only [JoinMem]
      rw [hhead]
      exact h
    rcases bad_of_challenge (m := 2) one_ne_zero (joinLead b.circuit) (JoinMem setup b.circuit)
      reading G (param := ()) hreach (hblock.mono hQ) (hkept.valid hvalid)
      (by rw [hkept.context]; exact hcontext) hmem'
      (fun nonce after x before' hlog htouch => hreads.work seconded.transcript nonce 1
        (hkept.valid hvalid)
        hkept.context hkept.history after x before' hlog htouch) with
      hbad | hguess | hcollision
    · exact Or.inr (Or.inr (Or.inr (Or.inl hbad)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hguess))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcollision))))))
  | batch h =>
    have hreach : (fourLead b.circuit ()).result O first
        = .ok ({ point := b.messages.point, linear := b.messages.linear,
                 layer := b.messages.layer }, layered) :=
      (result_bind_of htag).trans ((result_bind_of hpoint.1).trans
        ((result_bind_of hlinear).trans ((result_bind_of hlayer).trans rfl)))
    have hkept := keeps_fourLead b.circuit O first _ layered hreach
    rcases bad_of_challenge (m := 1) (by norm_num) (fourLead b.circuit)
      (FourMem setup b.circuit) reading G (param := ()) hreach (hbatch.mono hQ)
      (hkept.valid hvalid) (by rw [hkept.context]; exact hcontext) (r := message) h
      (fun nonce after x before' hlog htouch => hreads.work layered.transcript nonce 4
        (hkept.valid hvalid)
        hkept.context hkept.history after x before' hlog htouch) with
      hbad | hguess | hcollision
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbad))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hguess))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcollision))))))
  | bindings h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- **The scalar of the batch in its set makes the log bad.** Take the steps of an accepted
stage for a key with a binary circuit, whose queries are queries of a computation `G`, from a
transcript that is valid and in the context of the ring switch, and a reading that is right
before the first query of a block after the weights of the bound bits. If the scalar that
batches the two claims is in its `Packing.batchSet`, the log of `G` is bad in the class of the
scalar. -/
theorem bad_of_batchHit {G : Blake3Comp α} {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first : Bitz.Exchange} {output : Output} {steps : Steps}
    (hasks : Asks O Q setup arithmetic first output steps) (hQ : ∀ x ∈ Q, x ∈ G.queries O)
    (hvalid : first.transcript.Valid) (hcontext : first.transcript.context = .ringSwitch)
    (reading : blake3.Log → Transcript → Blake3Comp Reading)
    {message : List F128} {b : BinarySteps} (hb : steps.binary = some b)
    (hreads : Reads G O reading b.weighed.transcript ⟨message, arithmetic, b.weights⟩)
    (hhit : b.beta ∈ batchSet setup arithmetic (b.claim setup.masks.gkr.words)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message))) :
    ((betaBlocks setup b.circuit).plainWay reading 1 1).Bad (G.logFrom O []) := by
  have hran := hasks.ran.binaryRan hb
  have hscalar : Runs (batchExchange arithmetic.target (b.claim setup.masks.gkr.words).target)
      O Q b.weighed b.beta steps.batched := ⟨hran.scalar, hasks.scalar b hb⟩
  rw [batchExchange] at hscalar
  obtain ⟨u₁, e₁, hfirst, hscalar⟩ := hscalar.of_bind
  obtain ⟨u₂, e₂, hsecond, hscalar⟩ := hscalar.of_bind
  obtain ⟨sampled, e₃, hfields, hscalar⟩ := hscalar.of_bind
  obtain ⟨hhead, -⟩ := hscalar.of_pure
  -- The block is what the samples give, and its queries are those of the samples.
  have hblock := hfields.1
  rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at hblock
  have hqueries := hfields.2
  rw [BitzTie.asked_fields] at hqueries
  have hreach : (betaLead setup b.circuit arithmetic).result O first = .ok (b.messages, e₂) :=
    (result_bind_of hran.sumcheck).trans ((result_bind_of hran.bindings).trans
      ((result_bind_of hfirst.1).trans ((result_bind_of hsecond.1).trans rfl)))
  have hkept := keeps_betaLead setup b.circuit arithmetic O first _ e₂ hreach
  have hsince : Kept b.weighed e₂ :=
    (keeps_absorb (by rw [length_fieldBytes]; norm_num) O _ _ _ hfirst.1).trans
      (keeps_absorb (by rw [length_fieldBytes]; norm_num) O _ _ _ hsecond.1)
  have hstarts : StartsBlock e₂.transcript := by
    have habsorbed : (RingSwitch.absorb (fieldBytes
          (b.claim setup.masks.gkr.words).target)).result O e₁
        = .ok ((), { e₁ with transcript :=
          e₁.transcript.absorb (fieldBytes (b.claim setup.masks.gkr.words).target) }) := rfl
    have he₂ := hsecond.1
    rw [habsorbed, Except.ok.injEq, Prod.mk.injEq] at he₂
    rw [← he₂.2]
    exact startsBlock_absorb _ _
  have hmem : BetaMem setup b.circuit b.messages ⟨message, arithmetic, b.weights⟩
      (blockOf O e₂.transcript 1) := by
    simp only [BetaMem]
    rw [hblock.1, hhead]
    exact hhit
  exact bad_of_fields (m := 1) one_ne_zero (betaLead setup b.circuit)
    (BetaMem setup b.circuit) reading G hreach (fun x hx => hQ x (hqueries x hx))
    (hkept.valid hvalid) (by rw [hkept.context]; exact hcontext) hstarts hmem
    (fun after x before hlog hx => hreads.plain e₂.transcript 1 (hkept.valid hvalid)
      hsince.context hsince.history after x before hlog hx)

end PQZcash.Hinoki.Composition.RingSwitchTie

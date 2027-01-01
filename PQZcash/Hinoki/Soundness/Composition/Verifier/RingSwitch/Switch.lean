module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Steps

@[expose] public section

/-!
# The classes of the ring switch: the opening's sumcheck and the trace packing

The second part of the sixth stage of Hinoki's verifier has three classes of challenges
(`Counts.ringSwitch` in `PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean`): a round of
the opening's sumcheck, for each bit of an address in the witness grid, the block of the 128
weights of the trace packing, and its last scalar. Each is behind a proof of work. This file
gives each class as a family of blocks (`Blocks`), with the bound on its sets, and ties the
lemma of the second part of the stage (`Packing.claim_of_packed`) to the log of a run.

## What the transcript does not hold

A set of the second part depends on the committed message, on the claim of the BitZ reduction,
and, for a key with a binary circuit, on the weights of the bound bits. The transcript of the
sixth stage holds none of these: the message is committed by a root in its header, the claim is
what the fifth stage computed on a transcript of its own, and the weights are answers of the
keyed oracle to a seed. `Reading` is the three together, and a class takes a computation that
reads them, for the log before a block and the state of the block: it may ask the oracles
(`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Blocks.lean`). What the stage itself
read and sampled is in the transcript, and is the data of the lead: the messages of the sumcheck
over the products and the scalar of the batch, the rounds, and the values of the trace packing.
`batchedOf` is the claim that goes into the opening's sumcheck, from a reading and that data.

## The classes

* `roundBlocks setup j`: the challenge of round `j` of the opening's sumcheck, in its
  `Gates.roundSet` for the tables folded at the challenges before (`roundSetAfter`,
  `exists_of_roundHit`). Two elements at most.
* `deltaBlocks setup`: the block of 128 weights, one of which is in its `Packing.weightSet` for
  the weights before it. Each such set has one element at most, so the blocks have density
  `128 / 2 ^ 128` (`dense_chain`).
* `etaBlocks setup`: the last scalar, in its `Packing.scalarSet`. One element at most.

`roundWay_stage`, `deltaWay_stage` and `etaWay_stage` give the charge of each class: its term in
`Terms.lean` for a query of the sixth stage and nothing for another, if the state fixes the set
(`Blocks.Fixed`) and the reading makes no query of a block (`Apart`).

## The tie

`bad_of_switchHit`: take the steps of an accepted stage, with their queries among those of a
computation `G`, and a reading that is right where a block after the first part of the stage is
first touched (`Reads`). If a challenge of the second part is in its set (`Packing.SwitchHit`),
then *either* the log of `G` is bad in one of the three classes, *or* a work in it was asked
before its digest, *or* two digests in it agree in their first 32 bytes.

## What is proved, and what is not

The bounds on the sets, and the tie. `Blocks.Fixed` of the three families and `Apart` of the reading
are hypotheses of the three bounds on the chance:
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Fixed.lean` proves the first, and
`apart_sixthReading` the second for the reading of the stage
(`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch.lean`). `Reads` is a hypothesis of the
tie: `reads_sixthReading` proves it for the reading `sixthReading`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch.lean`).
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Composition.BitzTie (Runs)
open PQZcash.Hinoki.Step (asked)
open scoped ENNReal NNReal NNRat

variable {α : Type} {O : blake3.Tables} {Q : List blake3.Query}

/-! ## What the transcript does not hold -/

/-- **What the sets of the sixth stage take that its transcript does not hold**: the committed
message, the claim of the BitZ reduction, and the weights of the bound bits of the binary
circuit. -/
structure Reading where
  /-- The committed message. -/
  message : List F128
  /-- The claim of the BitZ reduction. -/
  claim : Bitz.SumClaim
  /-- The weights of the bound bits, which the keyed oracle expands from a seed. -/
  weights : Array F128

/-- **The claim that goes into the opening's sumcheck**, from a reading and from what the first
part of the stage read and sampled for the binary circuit: the batch of the claim of the BitZ
reduction with the claim of the binary circuit, or the first alone for a key without one. -/
def batchedOf (setup : Setup) (r : Reading) (binary : Option (BinaryMessages × F128)) : Claim :=
  match setup.circuit, binary with
  | some c, some (m, beta) =>
    batch (· * ·) beta r.claim
      (binaryClaim (· * ·) c setup.masks.gkr.words m
        (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m))
        r.weights)
  | _, _ => Claim.ofArithmetic r.claim

/-- The weights of the bound bits that the steps of a stage read, and none for a key without a
binary circuit. -/
def weightsOf (binary : Option BinarySteps) : Array F128 := (binary.map (·.weights)).getD #[]

/-- **The batched claim of an accepted first part is `batchedOf`** of the claim that it took,
the weights that it read, and the messages and the scalar of its steps. -/
theorem batched_of_reduces {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first last : Bitz.Exchange} {reduced : Reduced} {binary : Option BinarySteps}
    (h : Reduces O setup arithmetic first last reduced binary) (message : List F128) :
    reduced.batched
      = batchedOf setup ⟨message, arithmetic, weightsOf binary⟩
        (binary.map fun b => (b.messages, b.beta)) := by
  cases binary with
  | none =>
    obtain ⟨hnone, -, -, hbatched⟩ := h
    rw [hbatched]
    simp [batchedOf]
  | some b =>
    have hran : BinaryRan O setup arithmetic first last reduced b := h
    rw [hran.batched]
    simp [batchedOf, hran.circuit, weightsOf, BinarySteps.claim]

/-- **The reading is right where a block is first touched.** For every valid transcript that
extends `start`: `reading` returns `r`, and asks only queries of `G` (`Answers`), for the log of
`G` before the first entry that touches a block behind a proof of work of that transcript, and
before the first query of a block with no proof of work from it. A tie takes this for the
transcript that its blocks come after. `RingSwitchTie.reads_sixthReading` proves it for the reading
of the sixth stage (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch.lean`). -/
structure Reads {ρ : Type} (G : Blake3Comp α) (O : blake3.Tables)
    (reading : blake3.Log → Transcript → Blake3Comp ρ) (start : Transcript) (r : ρ) : Prop where
  /-- Before a block behind a proof of work is touched. -/
  work : ∀ (t : Transcript) (nonce : UInt64) (count : ℕ), t.Valid →
    t.context = start.context → start.history <+: t.history →
    ∀ (after : blake3.Log) (x : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
      G.logFrom O [] = after ++ x :: before →
      TouchesWork (arity (3 * count)) count before (t, nonce) x.1 →
        Answers G O (reading before (afterWork t nonce)) r
  /-- Before the first query of a block with no proof of work. -/
  plain : ∀ (s : Transcript) (count : ℕ), s.Valid → s.context = start.context →
    start.history <+: s.history →
    ∀ (after : blake3.Log) (x : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
      G.logFrom O [] = after ++ x :: before → InBlock count s x.1 →
        Answers G O (reading before s) r

/-! ## The rounds of a sumcheck, at one round -/

/-- **What the set of a round of a sumcheck takes from the rounds before it**: the two tables
folded at their challenges, and the claim that they leave. -/
structure SumcheckState where
  /-- The first table. -/
  first : ℕ → F128
  /-- The second table. -/
  second : ℕ → F128
  /-- The claim about the sum of the products of the two tables. -/
  claim : F128

/-- The two tables and the claim of a sumcheck after the rounds `rounds`, whose masks are from
the word `word` on: each round folds the tables at its challenge, and leaves the value of its
polynomial at the challenge as the claim. -/
def afterRounds (masks : ℕ → F128) :
    (ℕ → F128) → (ℕ → F128) → F128 → List Bitz.Round → ℕ → SumcheckState
  | f, h, v, [], _ => { first := f, second := h, claim := v }
  | f, h, v, first :: rest, word =>
    afterRounds masks (fold first.challenge f) (fold first.challenge h)
      (first.endpoint + masks word + (v + (first.high + masks (word + 1))) * first.challenge
        + (first.high + masks (word + 1)) * first.challenge ^ 2)
      rest (word + 2)

/-- **The set of the challenge of the round after the rounds `before`**, with `left` rounds
after it: `Gates.roundSet` of the tables and the claim that the rounds before leave, and of the
two masked fields of the round. -/
noncomputable def roundSetAfter (masks f h : ℕ → F128) (v : F128) (before : List Bitz.Round)
    (word left : ℕ) (endpoint high : F128) : Finset F128 :=
  roundSet (afterRounds masks f h v before word).first (afterRounds masks f h v before word).second
    left (afterRounds masks f h v before word).claim
    (endpoint + masks (word + 2 * before.length)) (high + masks (word + 2 * before.length + 1))

/-- The set of the challenge of a round has two elements at most. -/
theorem card_roundSetAfter_le (masks f h : ℕ → F128) (v : F128) (before : List Bitz.Round)
    (word left : ℕ) (endpoint high : F128) :
    (roundSetAfter masks f h v before word left endpoint high).card ≤ 2 :=
  card_roundSet_le _ _ _ _ _ _

/-- **A challenge of the rounds in its set is the challenge of one round in its set**: round
`j`, for the tables folded at the challenges of the rounds before it. -/
theorem exists_of_roundHit {masks f h : ℕ → F128} {v : F128} {rounds : List Bitz.Round}
    {word : ℕ} (hit : RoundHit masks f h v rounds word) :
    ∃ (j : ℕ) (round : Bitz.Round), rounds[j]? = some round
      ∧ round.challenge ∈ roundSetAfter masks f h v (rounds.take j) word
        (rounds.length - j - 1) round.endpoint round.high := by
  induction rounds generalizing f h v word with
  | nil => exact absurd hit (by simp [RoundHit])
  | cons first rest ih =>
    rw [RoundHit] at hit
    rcases hit with hfirst | hrest
    · refine ⟨0, first, rfl, ?_⟩
      simpa [roundSetAfter, afterRounds] using hfirst
    · obtain ⟨j, round, hget, hmem⟩ := ih hrest
      refine ⟨j + 1, round, by simpa using hget, ?_⟩
      have hlength : (first :: rest).length - (j + 1) - 1 = rest.length - j - 1 := by
        rw [List.length_cons]
        omega
      rw [hlength]
      simp only [roundSetAfter, List.take_succ_cons, afterRounds, List.length_cons] at hmem ⊢
      have hword : ∀ k, word + 2 * (k + 1) = word + 2 + 2 * k := fun k => by omega
      rw [hword]
      exact hmem

/-! ## A block with one coordinate in a set that the coordinates before it give -/

/-- **A chain of sets is thin.** Take, for each coordinate `t` of a block of `count` elements, a
set of at most one element that the coordinates before `t` give. The blocks with some
coordinate in its set have density `count / 2 ^ 128`. For each `t`, the block is fixed by its
other coordinates. -/
theorem dense_chain (count : ℕ) (W : ℕ → List F128 → Finset F128)
    (hW : ∀ t before, (W t before).card ≤ 1) :
    {p : Fin count → F128 |
        ∃ t < count, (List.ofFn p).getD t 0 ∈ W t ((List.ofFn p).take t)}.ncard * 2 ^ 128
      ≤ count * (2 ^ 128) ^ count := by
  classical
  -- The blocks whose coordinate `t` is in its set.
  let A : Fin count → Finset (Fin count → F128) := fun t =>
    Finset.univ.filter fun p => p t ∈ W t ((List.ofFn p).take t)
  have hA : ∀ t : Fin count, (A t).card * 2 ^ 128 ≤ (2 ^ 128) ^ count := by
    intro t
    have hinj : Set.InjOn (fun px : (Fin count → F128) × F128 => Function.update px.1 t px.2)
        ↑(A t ×ˢ (Finset.univ : Finset F128)) := by
      rintro ⟨p, x⟩ hp ⟨p', x'⟩ hp' heq
      have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hp' := (Finset.mem_filter.mp (Finset.mem_product.mp hp').1).2
      dsimp only at heq
      have hx : x = x' := by
        have h := congrFun heq t
        rwa [Function.update_self, Function.update_self] at h
      have hoff : ∀ i, i ≠ t → p i = p' i := by
        intro i hi
        have h := congrFun heq i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h
      have htake : (List.ofFn p).take t = (List.ofFn p').take t := by
        refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
        have hi : i < t.val := by
          rw [List.length_take] at h₁
          omega
        rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
        exact hoff _ (by
          intro h
          have := congrArg Fin.val h
          dsimp only at this
          omega)
      rw [← htake] at hp'
      have ht : p t = p' t := Finset.card_le_one.mp (hW _ _) _ hp _ hp'
      have hpp : p = p' := by
        funext i
        by_cases hi : i = t
        · rw [hi]
          exact ht
        · exact hoff i hi
      rw [hpp, hx]
    have hcard := Finset.card_le_card_of_injOn _ (fun px _ => Finset.mem_univ _) hinj
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, F128.card,
      Fintype.card_pi_const, F128.card] at hcard
    exact hcard
  have hsub : {p : Fin count → F128 |
      ∃ t < count, (List.ofFn p).getD t 0 ∈ W t ((List.ofFn p).take t)}
      ⊆ ↑(Finset.univ.biUnion A) := by
    rintro p ⟨t, ht, hmem⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨⟨t, ht⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_ofFn] at hmem
    exact hmem
  have hle : {p : Fin count → F128 |
      ∃ t < count, (List.ofFn p).getD t 0 ∈ W t ((List.ofFn p).take t)}.ncard
      ≤ ∑ t : Fin count, (A t).card :=
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset]; exact Finset.card_biUnion_le)
  calc _ ≤ (∑ t : Fin count, (A t).card) * 2 ^ 128 := Nat.mul_le_mul_right _ hle
    _ = ∑ t : Fin count, (A t).card * 2 ^ 128 := Finset.sum_mul _ _ _
    _ ≤ ∑ _t : Fin count, (2 ^ 128) ^ count := Finset.sum_le_sum fun t _ => hA t
    _ = count * (2 ^ 128) ^ count := by simp

/-! ## The three classes -/

/-- **The data of the lead of a round of the opening's sumcheck**: what the first part of the
stage read and sampled for the binary circuit, the rounds before the round, and the two masked
fields of the round. -/
structure OpeningRoundData where
  /-- The messages of the sumcheck over the products and the scalar of the batch, and none for a
  key without a binary circuit. -/
  binary : Option (BinaryMessages × F128)
  /-- The rounds before the round, and the two masked fields of the round. -/
  round : RoundLeadData

/-- What leads to the challenge of round `j` of the opening's sumcheck: the first part of the
stage, the rounds before round `j`, and the two masked fields of the round. -/
def openingRoundLead (setup : Setup) (j : ℕ) (arithmetic : Bitz.SumClaim) :
    Bitz.Step OpeningRoundData :=
  firstLead setup arithmetic >>= fun binary =>
    roundLead j >>= fun d => Pure.pure { binary := binary, round := d }

/-- **The data of the lead of the block of 128 weights of the trace packing**: what the first
part of the stage read and sampled for the binary circuit, the rounds of the opening's sumcheck,
and the 128 values. -/
structure DeltaData where
  /-- The messages of the sumcheck over the products and the scalar of the batch, and none for a
  key without a binary circuit. -/
  binary : Option (BinaryMessages × F128)
  /-- The rounds of the opening's sumcheck. -/
  rounds : List Bitz.Round
  /-- The 128 values of the trace packing. -/
  values : List F128

/-- What leads to the block of 128 weights of the trace packing: the first part of the stage,
the rounds of the opening's sumcheck, and the 128 values. -/
def deltaLead (setup : Setup) (arithmetic : Bitz.SumClaim) : Bitz.Step DeltaData :=
  firstLead setup arithmetic >>= fun binary =>
    Bitz.rounds setup.grid.logBits >>= fun rounds =>
      traceValues 128 >>= fun values =>
        Pure.pure { binary := binary, rounds := rounds, values := values }

/-- **The data of the lead of the last scalar of the trace packing**: what the first part of the
stage read and sampled for the binary circuit, the rounds of the opening's sumcheck, the 128
values, the block of 128 weights, and the blinded combination. -/
structure EtaData where
  /-- The messages of the sumcheck over the products and the scalar of the batch, and none for a
  key without a binary circuit. -/
  binary : Option (BinaryMessages × F128)
  /-- The rounds of the opening's sumcheck. -/
  rounds : List Bitz.Round
  /-- The 128 values of the trace packing. -/
  values : List F128
  /-- The block of 128 weights. -/
  delta : List F128
  /-- The blinded combination. -/
  blinded : F128

/-- What leads to the last scalar of the trace packing: what leads to the block of 128 weights,
that block, and the blinded combination. -/
def etaLead (setup : Setup) (arithmetic : Bitz.SumClaim) : Bitz.Step EtaData :=
  firstLead setup arithmetic >>= fun binary =>
    Bitz.rounds setup.grid.logBits >>= fun rounds =>
      traceValues 128 >>= fun values =>
        Bitz.challenge 128 >>= fun delta =>
          Bitz.field >>= fun blinded =>
            Pure.pure
              { binary := binary, rounds := rounds, values := values, delta := delta,
                blinded := blinded }

/-- What leads to a round of the opening's sumcheck keeps the transcript. -/
theorem keeps_openingRoundLead (setup : Setup) (j : ℕ) (arithmetic : Bitz.SumClaim) :
    Keeps (openingRoundLead setup j arithmetic) :=
  Keeps.bind (keeps_firstLead _ _) fun _ => Keeps.bind (keeps_roundLead j) fun _ => Keeps.pure _

/-- What leads to the block of 128 weights keeps the transcript. -/
theorem keeps_deltaLead (setup : Setup) (arithmetic : Bitz.SumClaim) :
    Keeps (deltaLead setup arithmetic) :=
  Keeps.bind (keeps_firstLead _ _) fun _ => Keeps.bind (keeps_rounds _) fun _ =>
    Keeps.bind (keeps_traceValues _) fun _ => Keeps.pure _

/-- What leads to the last scalar keeps the transcript. -/
theorem keeps_etaLead (setup : Setup) (arithmetic : Bitz.SumClaim) :
    Keeps (etaLead setup arithmetic) :=
  Keeps.bind (keeps_firstLead _ _) fun _ => Keeps.bind (keeps_rounds _) fun _ =>
    Keeps.bind (keeps_traceValues _) fun _ => Keeps.bind (keeps_challenge _) fun _ =>
      Keeps.bind keeps_field fun _ => Keeps.pure _

/-- **The challenge of round `j` of the opening's sumcheck is in its set**, for the data of its
lead and a reading: the set of the round after the rounds before it, over the weights that the
batched claim gives the bits, and the bits of the message. -/
def RoundMem (setup : Setup) (j : ℕ) (d : OpeningRoundData) (r : Reading)
    (block : List F128) : Prop :=
  block.headD 0 ∈ roundSetAfter (masksOf setup.masks.witnessWords (wordOf r.message))
    (weightAt setup (batchedOf setup r d.binary))
    (bitsOf setup.masks.witnessWords (wordOf r.message))
    ((batchedOf setup r d.binary).target
      + wsum (batchedOf setup r d.binary).maskWeights
        (masksOf setup.masks.witnessWords (wordOf r.message)))
    d.round.before (batchedOf setup r d.binary).maskWeights.size (setup.grid.logBits - j - 1)
    d.round.endpoint d.round.high

/-- **A weight of the block of 128 is in its set**, for the data of its lead and a reading:
some weight `t` is in its `Packing.weightSet`, for the weights before it. -/
def DeltaMem (setup : Setup) (d : DeltaData) (r : Reading) (block : List F128) : Prop :=
  ∃ t < 128, block.getD t 0
    ∈ weightSet (dualBasis (· * ·)) setup.masks.witnessWords
      (terminalOf setup (batchedOf setup r d.binary) d.rounds)
      (batchedOf setup r d.binary).maskWeights d.values (block.take t) (wordOf r.message) t

/-- **The last scalar is in its set**, for the data of its lead and a reading: its
`Packing.scalarSet`. -/
def EtaMem (setup : Setup) (d : EtaData) (r : Reading) (block : List F128) : Prop :=
  block.headD 0
    ∈ scalarSet (dualBasis (· * ·)) setup.masks.witnessWords
      (terminalOf setup (batchedOf setup r d.binary) d.rounds)
      (batchedOf setup r d.binary).maskWeights d.values d.delta d.blinded (wordOf r.message)

/-- **The class of round `j` of the opening's sumcheck**, as a family of blocks of one. -/
def roundBlocks (setup : Setup) (j : ℕ) : Blocks Reading :=
  Blocks.ofWork 1 (openingRoundLead setup j) (RoundMem setup j)

/-- **The class of the 128 weights of the trace packing**, as a family of blocks of 128. -/
def deltaBlocks (setup : Setup) : Blocks Reading :=
  Blocks.ofWork 128 (deltaLead setup) (DeltaMem setup)

/-- **The class of the last scalar of the trace packing**, as a family of blocks of one. -/
def etaBlocks (setup : Setup) : Blocks Reading :=
  Blocks.ofWork 1 (etaLead setup) (EtaMem setup)

/-- The sets of a round have two elements at most. -/
theorem dense_roundBlocks (setup : Setup) (j : ℕ) : (roundBlocks setup j).Dense 1 2 :=
  Blocks.dense_ofWork _ fun _ _ => dense_one _ (card_roundSetAfter_le _ _ _ _ _ _ _ _ _)
    fun _ h => h

/-- The sets of the 128 weights have density `128 / 2 ^ 128`. -/
theorem dense_deltaBlocks (setup : Setup) : (deltaBlocks setup).Dense 128 128 :=
  Blocks.dense_ofWork _ fun d r =>
    dense_chain 128
      (fun t before => weightSet (dualBasis (· * ·)) setup.masks.witnessWords
        (terminalOf setup (batchedOf setup r d.binary) d.rounds)
        (batchedOf setup r d.binary).maskWeights d.values before (wordOf r.message) t)
      fun _ _ => card_weightSet_le _ _ _ _ _ _ _ _

/-- The sets of the last scalar have one element at most. -/
theorem dense_etaBlocks (setup : Setup) : (etaBlocks setup).Dense 1 1 :=
  Blocks.dense_ofWork _ fun _ _ => dense_one _ (card_scalarSet_le _ _ _ _ _ _ _ _) fun _ h => h

/-- **The class of a round of the opening's sumcheck charges the queries of the sixth stage**:
`Term.block 1 2` for a query of that stage and nothing for another, if the state fixes the set
and the reading makes no query of a block. -/
theorem roundWay_stage {setup : Setup} {j : ℕ} (hfixed : (roundBlocks setup j).Fixed)
    {reading : blake3.Log → Transcript → Blake3Comp Reading} (hapart : Apart reading) :
    ((roundBlocks setup j).workWay reading 1 2).OfStage .ringSwitch :=
  Blocks.workWay_stage hfixed (dense_roundBlocks setup j) (by decide) hapart
    (Blocks.stage_ofWork _ _ _)

/-- **The class of the 128 weights charges the queries of the sixth stage**:
`Term.block 128 128` for a query of that stage and nothing for another, if the state fixes the
set and the reading makes no query of a block. -/
theorem deltaWay_stage {setup : Setup} (hfixed : (deltaBlocks setup).Fixed)
    {reading : blake3.Log → Transcript → Blake3Comp Reading} (hapart : Apart reading) :
    ((deltaBlocks setup).workWay reading 128 128).OfStage .ringSwitch :=
  Blocks.workWay_stage hfixed (dense_deltaBlocks setup) (by decide) hapart
    (Blocks.stage_ofWork _ _ _)

/-- **The class of the last scalar charges the queries of the sixth stage**: `Term.block 1 1`
for a query of that stage and nothing for another, if the state fixes the set and the reading
makes no query of a block. -/
theorem etaWay_stage {setup : Setup} (hfixed : (etaBlocks setup).Fixed)
    {reading : blake3.Log → Transcript → Blake3Comp Reading} (hapart : Apart reading) :
    ((etaBlocks setup).workWay reading 1 1).OfStage .ringSwitch :=
  Blocks.workWay_stage hfixed (dense_etaBlocks setup) (by decide) hapart
    (Blocks.stage_ofWork _ _ _)

/-! ## The tie -/

/-- **A challenge of the second part in its set makes the log bad.** Take the steps of an
accepted stage, whose queries are queries of a computation `G`, from a transcript that is valid
and in the context of the ring switch, and a reading that is right where a block after the first
part of the stage is first touched. If a challenge of the opening's sumcheck or of the trace
packing is in its set
(`Packing.SwitchHit`), then *either* the log of `G` is bad in the class of a round of that
sumcheck, of the 128 weights of the trace packing, or of its last scalar, *or* a work in the log
was asked before its digest, *or* two digests in it agree in their first 32 bytes. -/
theorem bad_of_switchHit {G : Blake3Comp α} {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first : Bitz.Exchange} {output : Output} {steps : Steps}
    (hasks : Asks O Q setup arithmetic first output steps) (hQ : ∀ x ∈ Q, x ∈ G.queries O)
    (hvalid : first.transcript.Valid) (hcontext : first.transcript.context = .ringSwitch)
    (reading : blake3.Log → Transcript → Blake3Comp Reading) {message : List F128}
    (hreads : Reads G O reading steps.batched.transcript
      ⟨message, arithmetic, weightsOf steps.binary⟩)
    (hhit : SwitchHit (dualBasis (· * ·)) setup output.reduced.batched steps.rounds
      output.trace message) :
    (∃ j < setup.grid.logBits,
        ((roundBlocks setup j).workWay reading 1 2).Bad (G.logFrom O []))
      ∨ ((deltaBlocks setup).workWay reading 128 128).Bad (G.logFrom O [])
      ∨ ((etaBlocks setup).workWay reading 1 1).Bad (G.logFrom O [])
      ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  have hran := hasks.ran
  have hbatched := batched_of_reduces hran.reduces message
  have hfirst := firstLead_of_reduces hran.reduces
  cases hhit with
  | round hround =>
    -- A round of the opening's sumcheck: the round, what leads to it, and its scalar.
    obtain ⟨j, round, hget, hmem⟩ := exists_of_roundHit hround
    have hj : j < setup.grid.logBits := by
      rw [← Bitz.length_of_rounds hran.rounds]
      exact (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨round', before, after, hget', hlead, hscalar⟩ :=
      scalar_of_rounds (Q := Q) ⟨hran.rounds, hasks.rounds⟩ hj
    rw [hget, Option.some.injEq] at hget'
    subst hget'
    have hreach : (openingRoundLead setup j arithmetic).result O first
        = .ok ({ binary := steps.binary.map fun b => (b.messages, b.beta),
                 round := { before := steps.rounds.take j, endpoint := round.endpoint,
                            high := round.high } }, before) :=
      (result_bind_of hfirst).trans ((result_bind_of hlead).trans rfl)
    have hkept := keeps_openingRoundLead setup j arithmetic O first _ before hreach
    have hsince := keeps_roundLead j O steps.batched _ before hlead
    rw [Bitz.scalar] at hscalar
    obtain ⟨block, state, hblock, hpure⟩ := hscalar.of_bind
    obtain ⟨hhead, -⟩ := hpure.of_pure
    have hmem' : RoundMem setup j
        { binary := steps.binary.map fun b => (b.messages, b.beta),
          round := { before := steps.rounds.take j, endpoint := round.endpoint,
                     high := round.high } }
        ⟨message, arithmetic, weightsOf steps.binary⟩ block := by
      simp only [RoundMem]
      rw [← hbatched, hhead, ← Bitz.length_of_rounds hran.rounds]
      exact hmem
    rcases bad_of_challenge (m := 2) one_ne_zero (openingRoundLead setup j) (RoundMem setup j)
      reading G hreach (hblock.mono hQ) (hkept.valid hvalid)
      (by rw [hkept.context]; exact hcontext) hmem'
      (fun nonce after x before' hlog htouch => hreads.work before.transcript nonce 1
        (hkept.valid hvalid)
        hsince.context hsince.history after x before' hlog htouch) with hbad | hguess | hcollision
    · exact Or.inl ⟨j, hj, hbad⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl hguess)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hcollision)))
  | trace htrace =>
    obtain ⟨valued, sampled, blinded, hvalues, hdelta, hblinded, heta⟩ :=
      of_traceExchange (Q := Q) ⟨hran.trace, hasks.trace⟩
    have hvalued : Kept steps.batched valued :=
      (keeps_rounds _ O _ _ _ hran.rounds).trans (keeps_traceValues 128 O _ _ _ hvalues)
    cases htrace with
    | weight t ht hmem =>
      -- A weight of the block of 128.
      have hreach : (deltaLead setup arithmetic).result O first
          = .ok ({ binary := steps.binary.map fun b => (b.messages, b.beta),
                   rounds := steps.rounds, values := output.trace.values }, valued) :=
        (result_bind_of hfirst).trans
          ((result_bind_of hran.rounds).trans ((result_bind_of hvalues).trans rfl))
      have hkept := keeps_deltaLead setup arithmetic O first _ valued hreach
      have hmem' : DeltaMem setup
          { binary := steps.binary.map fun b => (b.messages, b.beta),
            rounds := steps.rounds, values := output.trace.values }
          ⟨message, arithmetic, weightsOf steps.binary⟩ output.trace.delta := by
        refine ⟨t, ht, ?_⟩
        dsimp only
        rw [← hbatched]
        exact hmem
      rcases bad_of_challenge (m := 128) (by norm_num) (deltaLead setup) (DeltaMem setup)
        reading G hreach (hdelta.mono hQ) (hkept.valid hvalid)
        (by rw [hkept.context]; exact hcontext) hmem'
        (fun nonce after x before' hlog htouch => hreads.work valued.transcript nonce 128
        (hkept.valid hvalid)
        hvalued.context hvalued.history after x before' hlog htouch) with
        hbad | hguess | hcollision
      · exact Or.inr (Or.inl hbad)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hguess)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hcollision)))
    | scalar hmem =>
      -- The last scalar.
      have hreach : (etaLead setup arithmetic).result O first
          = .ok ({ binary := steps.binary.map fun b => (b.messages, b.beta),
                   rounds := steps.rounds, values := output.trace.values,
                   delta := output.trace.delta, blinded := output.trace.blinded }, blinded) :=
        (result_bind_of hfirst).trans
          ((result_bind_of hran.rounds).trans ((result_bind_of hvalues).trans
            ((result_bind_of hdelta.1).trans ((result_bind_of hblinded).trans rfl))))
      have hkept := keeps_etaLead setup arithmetic O first _ blinded hreach
      have hsince : Kept steps.batched blinded :=
        hvalued.trans ((keeps_challenge 128 O _ _ _ hdelta.1).trans
          (keeps_field O _ _ _ hblinded))
      rw [Bitz.scalar] at heta
      obtain ⟨block, state, hblock, hpure⟩ := heta.of_bind
      obtain ⟨hhead, -⟩ := hpure.of_pure
      have hmem' : EtaMem setup
          { binary := steps.binary.map fun b => (b.messages, b.beta),
            rounds := steps.rounds, values := output.trace.values,
            delta := output.trace.delta, blinded := output.trace.blinded }
          ⟨message, arithmetic, weightsOf steps.binary⟩ block := by
        simp only [EtaMem]
        rw [← hbatched, hhead]
        exact hmem
      rcases bad_of_challenge (m := 1) one_ne_zero (etaLead setup) (EtaMem setup) reading G
        hreach (hblock.mono hQ) (hkept.valid hvalid) (by rw [hkept.context]; exact hcontext)
        hmem'
        (fun nonce after x before' hlog htouch => hreads.work blinded.transcript nonce 1
        (hkept.valid hvalid)
        hsince.context hsince.history after x before' hlog htouch) with
        hbad | hguess | hcollision
      · exact Or.inr (Or.inr (Or.inl hbad))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hguess)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hcollision)))

end PQZcash.Hinoki.Composition.RingSwitchTie

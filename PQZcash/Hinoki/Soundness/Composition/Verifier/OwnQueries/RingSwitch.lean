module

public import PQZcash.Hinoki.RingSwitch.Claim
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Bitz

@[expose] public section

/-!
# The queries of the binary circuit and the ring switch

The sixth stage asks the transcript oracle and, for a binary circuit that is placed apart, the
oracle of the binding weights: one query for the weight of each bound bit.

* `RingSwitch.within_binaryExchange`: the sumcheck over the products of a binary circuit is its
  blocks of challenges and its layer.
* `RingSwitch.reduceQueries` and `RingSwitch.within_reduce`: the first part of the stage, for a
  setup: nothing without a binary circuit, and with one, its sumcheck, the seed and the weights
  of its bound bits, and the challenge that batches the two claims.
* `RingSwitch.within_switch`: the second part, a round for each bit of an address in the witness
  grid, the trace packing and the context.
* `ringSwitchQueries key` and `queryBound_ringSwitchUsing`: the stage for a key, for any function
  that answers for the binary circuit.

## What is proved

The bound, for every key, every input and every path of the oracles' answers. A binary circuit
that is placed apart is counted with the weights of its bound bits whether or not the stage gets
to them.
-/

namespace PQZcash.Hinoki.OwnQueries

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace RingSwitch

open _root_.PQZcash.Hinoki.OwnQueries.Bitz
  (Any within_field within_scalar within_challenge within_fields)

/-- Absorbing a message makes no query. -/
theorem within_absorb (message : List UInt8) :
    Within Any (Hinoki.RingSwitch.absorb message) 0 fun _ => True :=
  within_modify fun _ _ => trivial

/-- The sample of a context is one query. -/
theorem within_sampleContext :
    Within Any Hinoki.RingSwitch.sampleContext (only .transcript 1) fun _ => True := by
  unfold Hinoki.RingSwitch.sampleContext
  apply Within.weaken
  · apply within_bind within_get
    intro _ _
    apply within_bind (within_liftM (queryBound_sample _ _ _))
    rintro ⟨bytes, sampled⟩ _
    exact within_bind (within_set (I := Any) trivial) fun _ _ => within_ret
  · budget

/-- **The sumcheck over the products of a binary circuit** of `gates` gates of which `products`
have a product: the block that batches the gates, the layer of its rounds, and the block that
batches the masks. -/
theorem within_binaryExchange (gates products : ℕ) :
    Within Any (Hinoki.RingSwitch.binaryExchange gates products)
      (only .transcript ((2 + arity gates) + (3 * arity products + 6) + 6)) fun _ => True := by
  unfold Hinoki.RingSwitch.binaryExchange
  apply Within.weaken
  · apply within_bind (within_absorb _)
    intro _ _
    apply within_bind (within_challenge _)
    intro _ _
    apply within_bind within_field
    intro _ _
    apply within_bind (Bitz.within_layer _)
    intro _ _
    apply within_bind (within_challenge 4)
    intro _ _
    exact within_ret
  · budget

/-- The weights of `count` bound bits are `count` queries to the oracle of the binding
weights. -/
theorem queryBound_weightsFrom (seed : Digest) (count index : ℕ) (found : Array Fields.F128) :
    (Hinoki.RingSwitch.weightsFrom seed count index found).QueryBound
      (only .bindingWeights count) := by
  induction count generalizing index found with
  | zero =>
    rw [Hinoki.RingSwitch.weightsFrom]
    exact queryBound_mono (queryBound_pure _) (by budget)
  | succ count ih =>
    rw [Hinoki.RingSwitch.weightsFrom]
    have hbytes : (bindingWeightBytes seed index).QueryBound (only .bindingWeights 1) := by
      unfold bindingWeightBytes bindingWeightsBlock
      have h : (ask (spec := blake3) Blake3Oracle.bindingWeights (seed, index / 4)).QueryBound
          (Function.update 0 .bindingWeights ((0 : Blake3Oracle → ℕ) .bindingWeights + 1)) :=
        QueryBound.query fun r => QueryBound.pure r 0
      refine queryBound_mono (queryBound_bind h fun _ => queryBound_pure _) ?_
      intro j
      cases j <;> simp [only, Function.update]
    exact queryBound_mono (queryBound_bind hbytes fun _ => ih _ _) (by budget)

/-- **The weights of `count` bound bits**: the seed, and a query to the oracle of the binding
weights for each. -/
theorem within_bindingExchange (count : ℕ) :
    Within Any (Hinoki.RingSwitch.bindingExchange count)
      (only .transcript 1 + only .bindingWeights count) fun _ => True := by
  unfold Hinoki.RingSwitch.bindingExchange
  apply Within.weaken
  · apply within_bind (within_absorb _)
    intro _ _
    apply within_bind within_sampleContext
    intro _ _
    apply within_bind (within_liftM (queryBound_weightsFrom _ _ _ _))
    intro _ _
    exact within_ret
  · budget

/-- The challenge that batches the two claims is one sample. -/
theorem within_batchExchange (arithmetic binary : Fields.F128) :
    Within Any (Hinoki.RingSwitch.batchExchange arithmetic binary) (only .transcript 1)
      fun _ => True := by
  unfold Hinoki.RingSwitch.batchExchange
  exact (within_bind (within_absorb _) fun _ _ => within_bind (within_absorb _) fun _ _ =>
    within_bind (within_fields 1) fun _ _ => within_ret).weaken (by budget)

/-- **The queries of the first part of the stage**, for a setup: none without a binary circuit,
and with one, its sumcheck, the seed and the weights of its bound bits, and the batch. -/
def reduceQueries (setup : Hinoki.RingSwitch.Setup) : Blake3Oracle → ℕ :=
  match setup.circuit with
  | none => 0
  | some c =>
    only .transcript ((2 + arity c.gates) + (3 * arity c.products + 6) + 6 + 1 + 1)
      + only .bindingWeights c.boundBits

/-- **The first part of the stage is within its count**, for every state. -/
theorem within_reduce (mul : Fields.F128 → Fields.F128 → Fields.F128)
    (setup : Hinoki.RingSwitch.Setup)
    (answer : Hinoki.RingSwitch.Query → Fields.F128) (arithmetic : Hinoki.Bitz.SumClaim) :
    Within Any (Hinoki.RingSwitch.reduce mul setup answer arithmetic) (reduceQueries setup)
      fun _ => True := by
  unfold Hinoki.RingSwitch.reduce reduceQueries
  cases setup.circuit with
  | none => exact within_ret
  | some c =>
    dsimp only
    apply Within.weaken
    · apply within_bind (within_binaryExchange _ _)
      intro _ _
      show Within _ _ (only .transcript 1 + only .bindingWeights c.boundBits + only .transcript 1) _
      split
      · exact within_refuse
      · apply within_bind (q₁ := only .transcript 1 + only .bindingWeights c.boundBits)
        · show Within _ _ _ _
          split
          · exact (within_bind (within_bindingExchange _) fun _ _ => within_ret).weaken
              (by budget)
          · exact within_ret.weaken (by budget)
        · intro _ _
          exact (within_bind (within_batchExchange _ _) fun _ _ => within_ret).weaken
            (by budget)
    · budget

/-- Reading values that have to pass the test of their trace makes no query. -/
theorem within_traceValues (count : ℕ) :
    Within Any (Hinoki.RingSwitch.traceValues count) 0 fun _ => True := by
  induction count with
  | zero =>
    rw [Hinoki.RingSwitch.traceValues]
    exact within_ret
  | succ count ih =>
    rw [Hinoki.RingSwitch.traceValues]
    apply Within.weaken
    · apply within_bind within_field
      intro _ _
      show Within _ _ 0 _
      split
      · exact (within_bind ih fun _ _ => within_ret).weaken (by budget)
      · exact within_refuse
    · budget

/-- The trace packing is a block of 128 challenges and one more challenge. -/
theorem within_traceExchange :
    Within Any Hinoki.RingSwitch.traceExchange (only .transcript (130 + 3)) fun _ => True := by
  unfold Hinoki.RingSwitch.traceExchange
  exact (within_bind (within_traceValues 128) fun _ _ => within_bind (within_challenge 128)
    fun _ _ => within_bind within_field fun _ _ => within_bind within_scalar fun _ _ =>
      within_ret).weaken (by budget)

/-- **The second part of the stage**: a round for each bit of an address in the witness grid,
the trace packing, and the context. -/
theorem within_switch (mul : Fields.F128 → Fields.F128 → Fields.F128)
    (setup : Hinoki.RingSwitch.Setup)
    (answer : Hinoki.RingSwitch.Query → Fields.F128) (dual : Array Fields.F128)
    (claim : Hinoki.RingSwitch.Claim) :
    Within Any (Hinoki.RingSwitch.switch mul setup answer dual claim)
      (only .transcript (3 * setup.grid.logBits + 133 + 1)) fun _ => True := by
  unfold Hinoki.RingSwitch.switch
  split
  · exact within_refuse
  · apply Within.weaken
    · apply within_bind (Bitz.within_rounds _)
      intro _ _
      dsimp only
      apply within_bind within_traceExchange
      intro _ _
      apply within_bind within_sampleContext
      intro _ _
      exact within_ret
    · budget

/-- **The queries of the stage** for a setup: its two parts. -/
def runQueries (setup : Hinoki.RingSwitch.Setup) : Blake3Oracle → ℕ :=
  reduceQueries setup + only .transcript (3 * setup.grid.logBits + 133 + 1)

/-- **The stage is within its count**, for every input. -/
theorem queryBound_run (mul : Fields.F128 → Fields.F128 → Fields.F128)
    (setup : Hinoki.RingSwitch.Setup)
    (answer : Hinoki.RingSwitch.Query → Fields.F128) (frame : Vector UInt8 6) (compactWork : Bool)
    (proof : Proof) (context : Vector UInt8 32) (arithmetic : Hinoki.Bitz.SumClaim) :
    (Hinoki.RingSwitch.run mul setup answer frame compactWork proof context
      arithmetic).QueryBound (runQueries setup) := by
  unfold Hinoki.RingSwitch.run runQueries
  refine queryBound_bind (q₂ := only .transcript (3 * setup.grid.logBits + 133 + 1))
    ((within_reduce mul setup answer arithmetic).queryBound trivial) fun r => ?_
  split
  · exact queryBound_mono (queryBound_pure _) (by budget)
  · refine queryBound_mono (queryBound_bind (q₂ := 0)
      ((within_switch _ _ _ _ _).queryBound trivial) fun r => ?_) (by budget)
    split <;> exact queryBound_pure _

end RingSwitch

/-- **The queries of the ring switch for a key**: none for a key without a setup of the stage,
and the stage's for one with it. -/
def ringSwitchQueries (key : Key) : Blake3Oracle → ℕ :=
  match key.ringSwitchSetup? with
  | none => 0
  | some setup => RingSwitch.runQueries setup

/-- **The ring switch for a key is within its count**, for every input and every function that
answers for the binary circuit. -/
theorem queryBound_ringSwitchUsing (key : Key)
    (answer : Hinoki.RingSwitch.Circuit → Hinoki.RingSwitch.Query → Fields.F128)
    (reduction : Hinoki.Bitz.Reduction) (proof : Proof) :
    (key.ringSwitchUsing answer reduction proof).QueryBound (ringSwitchQueries key) := by
  unfold Key.ringSwitchUsing ringSwitchQueries
  cases key.ringSwitchSetup? with
  | none => exact queryBound_pure _
  | some setup =>
    dsimp only
    exact queryBound_mono (queryBound_bind (RingSwitch.queryBound_run _ _ _ _ _ _ _ _) fun _ =>
      queryBound_pure _) (by simp)

end PQZcash.Hinoki.OwnQueries

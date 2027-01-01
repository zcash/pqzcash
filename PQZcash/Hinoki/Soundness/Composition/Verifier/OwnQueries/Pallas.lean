module

public import PQZcash.Hinoki.Pallas
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Basic

@[expose] public section

/-!
# The queries of the start and of the masked Pallas reduction

The first two stages of the verifier ask only the transcript oracle. This file counts their
queries, for every input, from the key alone.

* `queryBound_startOfBytes`: the start is two queries, the proof of work of the circuit proof.
* `Pallas.Keeps L`: the state of the exchange has the layout `L`. Every step of the exchange
  keeps it, and the batch of the products, whose number of rounds the state's layout gives, is
  bounded from such a state (`Pallas.within_checkBatchedProducts`).
* `Pallas.reduceQueries r L` and `Pallas.within_reduce`: the exchange is a proof of work with its
  challenge for each round of the gate sumcheck, at most one challenge for each factor of a
  terminal product (a sacrifice, when the products are not batched), a proof of work with its
  challenge at the end of the sumcheck and another at the end of the exchange, and the batch of
  the products, counted whether the layout has it or not.
* `pallasReductionQueries key` and `queryBound_pallasReduction`: the reduction for a key, with
  the samples of the batch of its equations. `queryBound_pallasOfBytes`: the verifier through
  the reduction, on the bytes of a proof.

## What is proved

The bounds, for every key, every input and every path of the oracles' answers. They are worst
cases: a step that is refused, or a branch that the key does not take, is counted as if it ran.
-/

namespace PQZcash.Hinoki.OwnQueries

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- Sampling is one query to the transcript oracle. -/
theorem queryBound_sample (t : Transcript) (n : ℕ) (hn : n ≤ 64) :
    (t.sample n hn).QueryBound (only .transcript 1) := by
  unfold Transcript.sample
  exact queryBound_mono (queryBound_bind (queryBound_hashInContext _) fun _ =>
    queryBound_pure _) (by intro j; simp)

/-- The proof of work of the circuit proof is two queries to the transcript oracle. -/
theorem queryBound_checkCircuitWork (t : Transcript) (nonce : UInt64) :
    (t.checkCircuitWork nonce).QueryBound (only .transcript 2) := by
  unfold Transcript.checkCircuitWork
  refine queryBound_mono (queryBound_bind (queryBound_sample t 32 (by decide)) fun p =>
    queryBound_bind (queryBound_hashInContext _) fun _ => queryBound_pure _) ?_
  rw [add_zero, only_add]

namespace Pallas

/-- The state of the exchange keeps the layout `L`. -/
def Keeps (L : PallasLayout) (e : Hinoki.Pallas.Exchange) : Prop := e.layout = L

variable {L : PallasLayout}

/-- Reading a message makes no query. -/
theorem within_read : Within (Keeps L) Hinoki.Pallas.read 0 fun _ => True := by
  unfold Hinoki.Pallas.read
  apply Within.weaken
  · apply within_bind within_get
    intro e he
    split
    · split
      · exact within_bind (within_set (by exact he)) fun _ _ => within_ret
      · exact within_refuse
    · exact within_refuse
  · budget

/-- Reading a masked message makes no query. -/
theorem within_maskAt (index : ℕ) :
    Within (Keeps L) (Hinoki.Pallas.maskAt index) 0 fun _ => True := by
  unfold Hinoki.Pallas.maskAt
  apply Within.weaken
  · exact within_bind within_read fun _ _ => within_ret
  · budget

/-- Reading a message of the gate sumcheck makes no query. -/
theorem within_message : Within (Keeps L) Hinoki.Pallas.message 0 fun _ => True := by
  unfold Hinoki.Pallas.message
  apply Within.weaken
  · apply within_bind within_get
    intro e he
    dsimp only
    show Within _ _ 0 _
    split
    · exact within_refuse_bind
    · apply Within.weaken
      · exact within_bind (within_set (by exact he)) fun _ _ => within_maskAt _
      · budget
  · budget

/-- A challenge is one sample. -/
theorem within_challenge :
    Within (Keeps L) Hinoki.Pallas.challenge (only .transcript 1) fun _ => True := by
  unfold Hinoki.Pallas.challenge
  apply Within.weaken
  · apply within_bind within_get
    intro e he
    apply within_bind (within_lift' (queryBound_sample _ _ _))
    rintro ⟨bytes, t⟩ -
    exact within_bind (within_set (by exact he)) fun _ _ => within_ret
  · budget

/-- A proof of work and its challenge are three queries: the seed and the hash of the work,
and the challenge, or the seed again where the work is refused. -/
theorem within_grind :
    Within (Keeps L) Hinoki.Pallas.grind (only .transcript 3) fun _ => True := by
  unfold Hinoki.Pallas.grind
  apply Within.weaken
  · apply within_bind within_get
    intro e he
    dsimp only
    split
    · apply within_bind (within_lift' (queryBound_checkCircuitWork _ _))
      intro r _
      show Within _ _ (only .transcript 1) _
      split
      · apply Within.weaken
        · exact within_bind (within_set (by exact he)) fun _ _ => within_challenge
        · budget
      · apply Within.weaken
        · apply within_bind (within_lift' (queryBound_sample _ _ _))
          rintro ⟨bytes, t⟩ -
          exact within_throw (q := 0)
        · budget
    · exact within_refuse
  · budget

/-- Adding a form that has to be zero makes no query. -/
theorem within_constrain (value : Hinoki.Pallas.Affine) :
    Within (Keeps L) (Hinoki.Pallas.constrain value) 0 fun _ => True := by
  unfold Hinoki.Pallas.constrain
  exact within_modify fun _ h => h

/-- A product from a triple makes no query. -/
theorem within_maskedProduct (left right : Hinoki.Pallas.Affine) (start : ℕ) :
    Within (Keeps L) (Hinoki.Pallas.maskedProduct left right start) 0 fun _ => True := by
  unfold Hinoki.Pallas.maskedProduct
  apply Within.weaken
  · apply within_bind within_read
    intro _ _
    apply within_bind within_read
    intro _ _
    apply within_bind (within_constrain _)
    intro _ _
    apply within_bind (within_constrain _)
    intro _ _
    exact within_ret
  · budget

/-- A sacrifice is one challenge. -/
theorem within_sacrifice (start : ℕ) :
    Within (Keeps L) (Hinoki.Pallas.sacrifice start) (only .transcript 1) fun _ => True := by
  unfold Hinoki.Pallas.sacrifice
  apply Within.weaken
  · apply within_bind within_challenge
    intro tau _
    dsimp only
    show Within _ _ 0 _
    split
    · exact within_refuse_bind
    · apply Within.weaken
      · apply within_bind within_read
        intro _ _
        apply within_bind within_read
        intro _ _
        apply within_bind (within_forIn_zero _ _ _ ?_)
        · intro _ _
          exact within_ret
        · intro _ _
          exact within_bind (within_constrain _) fun _ _ => within_ret
      · budget
  · budget

/-- A product is at most one challenge, its sacrifice's. -/
theorem within_mul (left right : Hinoki.Pallas.Affine) :
    Within (Keeps L) (Hinoki.Pallas.mul left right) (only .transcript 1) fun _ => True := by
  unfold Hinoki.Pallas.mul
  apply Within.weaken
  · apply within_bind within_get
    intro e he
    dsimp only
    show Within _ _ (only .transcript 1) _
    split
    · exact within_refuse_bind
    · refine (within_bind (q₂ := only .transcript 1) (within_set (by exact he))
        fun _ _ => ?_).weaken (by budget)
      refine (within_bind (q₂ := only .transcript 1) (within_maskedProduct _ _ _)
        fun _ _ => ?_).weaken (by budget)
      split
      · exact within_bind (within_sacrifice _) fun _ _ => within_ret
      · apply Within.weaken
        · exact within_ret
        · budget
  · budget

/-- **The batch of the products**, from a state with the layout `L`: a challenge for each of its
rounds to mix the products, one for each round of its sumcheck, and the sacrifice. -/
theorem within_checkBatchedProducts :
    Within (Keeps L) Hinoki.Pallas.checkBatchedProducts
      (only .transcript (2 * arity L.products + 1)) fun _ => True := by
  unfold Hinoki.Pallas.checkBatchedProducts
  apply Within.weaken
  · apply within_bind within_get
    intro e he
    have hl : e.layout = L := he
    simp only [hl]
    apply within_bind (within_forIn_range (q := only .transcript 1) _ _ _ ?_)
    · intro _ _
      apply within_bind (within_forIn_range (q := only .transcript 1) _ _ _ ?_)
      · intro _ _
        apply within_bind (within_maskedProduct _ _ _)
        intro _ _
        apply within_bind (within_sacrifice _)
        intro _ _
        exact within_constrain _
      · intro _ _
        apply Within.weaken
        · apply within_bind (within_maskAt _)
          intro _ _
          apply within_bind (within_maskAt _)
          intro _ _
          apply within_bind within_challenge
          intro _ _
          exact within_ret
        · budget
    · intro _ _
      apply Within.weaken
      · apply within_bind within_challenge
        intro _ _
        exact within_ret
      · budget
  · budget

/-- The last challenge of the exchange is a proof of work with its challenge. -/
theorem within_batchChecks (value : Hinoki.Pallas.Affine) (words : ℕ) :
    Within (Keeps L) (Hinoki.Pallas.batchChecks value words) (only .transcript 3)
      fun _ => True := by
  unfold Hinoki.Pallas.batchChecks
  apply Within.weaken
  · apply within_bind within_grind
    intro _ _
    apply within_bind within_get
    intro _ _
    show Within _ _ 0 _
    split
    · exact within_ret
    · exact within_refuse
  · budget

/-- **The end of the exchange**, from a state with the layout `L`: the batch of the products if
the layout has one, and the last challenge. -/
theorem within_finish (value : Hinoki.Pallas.Affine) :
    Within (Keeps L) (Hinoki.Pallas.finish value)
      (only .transcript (2 * arity L.products + 4)) fun _ => True := by
  unfold Hinoki.Pallas.finish
  apply Within.weaken
  · apply within_bind within_get
    intro e he
    dsimp only
    show Within _ _ (only .transcript (2 * arity L.products + 4)) _
    split
    · exact within_refuse_bind
    · split
      · apply Within.weaken
        · exact within_bind within_checkBatchedProducts fun _ _ => within_batchChecks _ _
        · budget
      · exact (within_batchChecks _ _).weaken (by budget)
  · budget

/-- **The rounds of the gate sumcheck**: a proof of work with its challenge for each round, and
at most one challenge for each factor of each terminal product. -/
theorem within_gateRounds (r : Relation) (claim : Hinoki.Pallas.Affine) :
    Within (Keeps L) (Hinoki.Pallas.gateRounds r claim)
      (only .transcript (3 * r.gateRounds + r.gateDegrees.sum)) fun _ => True := by
  unfold Hinoki.Pallas.gateRounds
  apply Within.weaken
  · apply within_bind (within_forIn_range (q := only .transcript 3) _ _ _ ?_)
    · intro _ _
      apply within_bind (within_forIn_sum _ _ _ (fun degree => only .transcript degree) ?_)
      · intro _ _
        apply within_bind (within_constrain _)
        intro _ _
        exact within_ret
      · intro degree _
        apply Within.weaken
        · apply within_bind within_message
          intro _ _
          apply within_bind (within_forIn_range (q := only .transcript 1) _ _ _ ?_)
          · intro _ _
            exact within_ret
          · intro _ _
            apply Within.weaken
            · apply within_bind within_message
              intro _ _
              apply within_bind (within_mul _ _)
              intro _ _
              exact within_ret
            · budget
        · budget
    · intro _ _
      apply Within.weaken
      · apply within_bind (within_forIn_range (q := 0) _ _ _ ?_)
        · intro _ _
          apply within_bind within_grind
          intro _ _
          apply within_bind (within_forIn_zero _ _ _ ?_)
          · intro _ _
            exact within_ret
          · intro _ _
            exact within_ret
        · intro _ _
          dsimp only
          apply Within.weaken
          · apply within_bind within_message
            intro _ _
            exact within_ret
          · budget
      · budget
  · rw [sum_map_only]
    budget

/-- The queries of the masked reduction on a relation, for the layout `L` of its exchange. -/
def reduceQueries (r : Relation) (L : PallasLayout) : ℕ :=
  3 * r.gateRounds + r.gateDegrees.sum + 3 + (2 * arity L.products + 4)

/-- **The masked reduction**, from a state with the layout `L`, is within its count. -/
theorem within_reduce (r : Relation) (batch : Hinoki.Pallas.Batch) :
    Within (Keeps L) (Hinoki.Pallas.reduce r batch) (only .transcript (reduceQueries r L))
      fun _ => True := by
  unfold Hinoki.Pallas.reduce
  apply Within.weaken
  · apply within_bind within_message
    intro _ _
    apply within_bind (within_gateRounds _ _)
    rintro ⟨point, factors⟩ _
    apply within_bind within_grind
    intro _ _
    dsimp only
    apply within_bind (within_finish _)
    intro _ _
    exact within_ret
  · unfold reduceQueries
    budget

end Pallas

/-- **The queries of the batch of the equations**: a sample for each coordinate of its point. -/
theorem queryBound_batch (r : Relation)
    (publicInputs : List (List CompElliptic.Fields.Pasta.PallasBaseField))
    (t : Transcript) :
    (r.batch publicInputs t).QueryBound (only .transcript (arity r.equations.size)) := by
  unfold Relation.batch
  dsimp only
  refine queryBound_mono (queryBound_bind (q₂ := 0) (queryBound_forIn_range _ _ _
    (q := only .transcript 1) fun _ _ => ?_) fun _ => ?_) ?_
  · exact queryBound_mono (queryBound_bind (queryBound_sample _ _ _) fun _ => queryBound_pure _)
      (by budget)
  · qzero
  · budget

/-- **The queries of the masked Pallas reduction for a key**: the samples of the batch of its
equations, and those of the exchange (`Pallas.reduceQueries`). -/
def pallasReductionQueries (key : Key) : ℕ :=
  arity key.relation.equations.size
    + Pallas.reduceQueries key.relation key.relation.pallasLayout

/-- **The masked Pallas reduction for a key is within its count**, for every input. -/
theorem queryBound_pallasReduction (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.PallasBaseField)) (proof : Proof)
    (t : Transcript) :
    (key.pallasReduction publicInputs proof t).QueryBound
      (only .transcript (pallasReductionQueries key)) := by
  unfold Key.pallasReduction
  refine queryBound_mono (queryBound_bind
    (q₂ := only .transcript (Pallas.reduceQueries key.relation key.relation.pallasLayout))
    (queryBound_batch _ _ _) fun bt => ?_) ?_
  · obtain ⟨batch, t⟩ := bt
    refine queryBound_mono (queryBound_bind (q₂ := 0)
      ((Pallas.within_reduce (L := key.relation.pallasLayout) _ _).queryBound rfl)
      fun r => ?_) (by budget)
    qzero
  · unfold pallasReductionQueries
    budget

/-- The start of the verifier is two queries: the proof of work of the circuit proof. -/
theorem queryBound_startOfBytes (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.PallasBaseField)) (bytes : List UInt8) :
    (key.startOfBytes publicInputs bytes).QueryBound (only .transcript 2) := by
  unfold Key.startOfBytes
  split
  · refine queryBound_mono (queryBound_bind (q₁ := only .transcript 2) (q₂ := 0) ?_
      fun _ => queryBound_pure _) (by budget)
    unfold Key.start
    split
    · exact queryBound_checkCircuitWork _ _
    · exact queryBound_mono (queryBound_pure _) (by budget)
  · exact queryBound_mono (queryBound_pure _) (by budget)

/-- **The verifier through the masked Pallas reduction is within its count**: the start, and
the reduction. -/
theorem queryBound_pallasOfBytes (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.PallasBaseField)) (bytes : List UInt8) :
    (key.pallasOfBytes publicInputs bytes).QueryBound
      (only .transcript (2 + pallasReductionQueries key)) := by
  unfold Key.pallasOfBytes
  refine queryBound_mono (queryBound_bind (queryBound_startOfBytes _ _ _) fun r => ?_)
    (le_of_eq (only_add _ _ _))
  split
  · exact queryBound_mono (queryBound_bind (queryBound_pallasReduction _ _ _ _) fun _ =>
      queryBound_pure _) (by budget)
  · exact queryBound_mono (queryBound_pure _) (by budget)

end PQZcash.Hinoki.OwnQueries

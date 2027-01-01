module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasSplit
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStates

@[expose] public section

/-!
# The ties of the projection and of the batch of the forms

Two challenges of the third stage's exchange are sampled once each, behind a proof of work:
the challenge of the projection onto the slots, and the last one, which batches the forms.
This file ties both to the log of the game that asks for the binding points first.

* `projectionPrefix` and `formsPrefix` are the parts of the exchange before the two
  challenges, and the transcript records them (`recorded_projectionPrefix`,
  `recorded_formsPrefix`). An accepted exchange ran them (`PallasRan.result_projectionPrefix`,
  `PallasRan.result_formsPrefix`).
* `projectionSets` and `formsSets` are the sets of the stage's lemma, for a datum at a state
  (`PallasAt`) and the bits of the message. They have at most as many elements as the terminal
  products have factors, and as there are forms. `projectionWay` and `formsWay` are the
  classes.
* `projection_breaks` and `forms_breaks`: in an accepted run, the challenge in its set, for
  the committed message of the run, makes the log bad in its class, or one of the eight events
  of two queries happened.
* `projectionTies` and `formsTies` are the `StageTies` of the two classes.

## What is proved, and what is not

The two classes are tied for every key whose domain is shorter than `2 ^ 64` bytes, every
adversary and all oracles, and they add no event of two queries. Nothing here is about the
other classes of the exchange.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange)

variable {M : StageModel}

/-! ## The parts of the exchange before the two challenges -/

/-- **What the exchange has before the challenge of the projection**: the masked sum of the
slots' values, and the point and the masked values that the gate sumcheck ended with. -/
structure ProjectionData where
  /-- The masked sum of the slots' values. -/
  linear : Pallas.Affine
  /-- The point of the gate sumcheck. -/
  point : List Fp
  /-- The masked values of the forms, which the gate sumcheck ended with. -/
  factors : Array Pallas.Affine

/-- **What the exchange has before its last challenge**: what it has before the challenge of
the projection, and that challenge. -/
structure FormsData where
  /-- The sum, the point and the masked values before the challenge of the projection. -/
  projection : ProjectionData
  /-- The challenge of the projection. -/
  eta : Fp

/-- **The exchange before the challenge of the projection**: the masked sum of the slots'
values, and the gate sumcheck. It returns the sum, the point and the masked values of the
forms. -/
def projectionPrefix (r : Relation) (batch : Pallas.Batch) : Pallas.Step ProjectionData :=
  Pallas.message >>= fun linear =>
    Pallas.gateRounds r ((Pallas.Affine.public (-batch.constant)).addScaled linear (-1))
      >>= fun found => Pure.pure { linear := linear, point := found.1, factors := found.2 }

/-- The exchange before the challenge of the projection is recorded. -/
theorem recorded_projectionPrefix (r : Relation) (batch : Pallas.Batch) :
    pallasFrame.Recorded (projectionPrefix r batch) :=
  recorded_pallasMessage.bind fun _ =>
    (recorded_pallasGateRounds r _).bind fun _ => Frame.Recorded.pure _

/-- **The exchange before its last challenge**: the part before the projection, the challenge
of the projection, and the end of the exchange up to the batch of the forms. It returns what
the first part does, with the challenge of the projection. -/
def formsPrefix (r : Relation) (batch : Pallas.Batch) : Pallas.Step FormsData :=
  projectionPrefix r batch >>= fun found =>
    Pallas.grind >>= fun eta =>
      finishPrefix >>= fun _ => Pure.pure { projection := found, eta := eta }

/-- The exchange before its last challenge is recorded. -/
theorem recorded_formsPrefix (r : Relation) (batch : Pallas.Batch) :
    pallasFrame.Recorded (formsPrefix r batch) :=
  (recorded_projectionPrefix r batch).bind fun _ =>
    recorded_pallasGrind.bind fun _ =>
      recorded_pallasFinishPrefix.bind fun _ => Frame.Recorded.pure _

section Ran

variable {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)} {proof : Proof}
  {t : Transcript} {output : Pallas.Output} {n : PallasNames}

/-- An accepted exchange ran the part before the challenge of the projection. -/
theorem PallasRan.result_projectionPrefix (h : PallasRan key O publicInputs proof t output n) :
    (projectionPrefix key.relation ((key.relation.batch publicInputs t).runTables O).1).result O
        (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
      = .ok ({ linear := n.linear, point := n.point, factors := n.factors }, n.afterGate) := by
  unfold projectionPrefix
  rw [Step.result_bind, h.message]
  dsimp only
  rw [Step.result_bind, h.gate]
  rfl

/-- An accepted exchange ran the part before its last challenge. -/
theorem PallasRan.result_formsPrefix (h : PallasRan key O publicInputs proof t output n) :
    (formsPrefix key.relation ((key.relation.batch publicInputs t).runTables O).1).result O
        (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
      = .ok
        ({ projection := { linear := n.linear, point := n.point, factors := n.factors },
           eta := n.eta }, n.before) := by
  unfold formsPrefix
  rw [Step.result_bind, h.result_projectionPrefix]
  dsimp only
  rw [Step.result_bind, h.projection]
  dsimp only
  rw [Step.result_bind, h.ending]
  rfl

/-- A query of the challenge of the projection is a query of the exchange. -/
theorem PallasRan.mem_asked_projection (h : PallasRan key O publicInputs proof t output n)
    {x : blake3.Query} (hx : x ∈ asked Pallas.grind O n.afterGate) :
    x ∈ asked (Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1) O
      (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2) := by
  unfold Pallas.reduce
  exact mem_asked_bind_right h.message (mem_asked_bind_right h.gate (mem_asked_bind_left hx))

/-- A query of the last challenge is a query of the end of the exchange. -/
theorem mem_asked_finish {value : Pallas.Affine} {e before : Exchange}
    (hprefix : finishPrefix.result O e = .ok ((), before)) {x : blake3.Query}
    (hx : x ∈ asked Pallas.grind O before) : x ∈ asked (Pallas.finish value) O e := by
  unfold finishPrefix at hprefix
  rw [Step.result_bind, Step.result_get] at hprefix
  dsimp only at hprefix
  unfold Pallas.finish
  rw [asked_get_bind]
  dsimp only
  split at hprefix
  · rw [Step.result_refuse] at hprefix
    exact absurd hprefix (by simp)
  · rename_i hcounts
    simp only [hcounts, ↓reduceIte]
    split at hprefix
    · rename_i hbatched
      simp only [hbatched]
      exact mem_asked_bind_right hprefix (mem_asked_bind_left hx)
    · rename_i hbatched
      simp only [hbatched]
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hprefix
      rw [hprefix.2]
      exact mem_asked_bind_left hx

/-- A query of the last challenge is a query of the exchange. -/
theorem PallasRan.mem_asked_forms (h : PallasRan key O publicInputs proof t output n)
    {x : blake3.Query} (hx : x ∈ asked Pallas.grind O n.before) :
    x ∈ asked (Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1) O
      (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2) := by
  unfold Pallas.reduce
  exact mem_asked_bind_right h.message (mem_asked_bind_right h.gate
    (mem_asked_bind_right h.projection (mem_asked_bind_left (mem_asked_finish h.ending hx))))

/-- The history of the exchange after the challenge of the projection is a start of the
history that the stage leaves. -/
theorem PallasRan.prefix_afterProjection (h : PallasRan key O publicInputs proof t output n) :
    n.afterProjection.transcript.history <+: output.transcript.history := by
  rw [h.transcript]
  exact (recorded_pallasFinishPrefix.grows O _ _ _ h.ending).2.trans
    (recorded_pallasGrind.grows O _ _ _ h.final).2

end Ran

/-! ## The sets and the classes -/

/-- **The set of the challenge of the projection**, for the bits of the message and a datum:
the set of the stage's lemma (`Pallas.projectionSet`), for the slots and the pads that the
bits give, and the sum, the point and the masked values of the datum. -/
def projectionSets (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ProjectionData) : Set Fp :=
  ↑(Pallas.projectionSet (d.result.linear.eval (Bitz.Bridge.pallasPad layout bits))
    (Pallas.sentValues d.result.factors (Bitz.Bridge.pallasPad layout bits)
      key.relation.gateDegrees.sum)
    (Pallas.wordsValue d.batch.words (Bitz.Join.slotValues key.relation bits))
    (Pallas.tableValues key.relation d.batch.equations
      (Pallas.selectionTables d.batch (Bitz.Join.slotValues key.relation bits))
      (Bitz.Join.slotValues key.relation bits) d.result.point))

/-- The set of the projection has at most as many elements as the terminal products have
factors. -/
theorem ncard_projectionSets_le (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ProjectionData) :
    (projectionSets key layout bits d).ncard ≤ key.relation.gateDegrees.sum := by
  unfold projectionSets
  rw [Set.ncard_coe_finset]
  exact Pallas.card_projectionSet_le_gateDegrees _ _ _ _ _ _ _ _ _

/-- **The set of the challenge of the batch of the forms**, for the bits of the message and a
datum: the set of the stage's lemma (`Pallas.batchSet`), for the slots and the pads that the
bits give, the projected claim and weights, and the forms of the datum. It is empty for a
datum whose forms are not as many as the layout says. -/
def formsSets (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData FormsData) : Set Fp :=
  {c | d.checks.size = Pallas.formCount key.relation.pallasLayout
    ∧ c ∈ Pallas.batchSet (Bitz.Bridge.pallasPad layout bits)
      (Pallas.wordsValue (Pallas.project key.relation d.result.projection.point d.result.eta
        d.batch d.result.projection.factors d.result.projection.linear).1.words
        (Bitz.Join.slotValues key.relation bits))
      (Pallas.project key.relation d.result.projection.point d.result.eta d.batch
        d.result.projection.factors d.result.projection.linear).2
      d.checks.toList}

/-- The set of the batch of the forms has at most as many elements as there are forms. -/
theorem ncard_formsSets_le (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData FormsData) :
    (formsSets key layout bits d).ncard ≤ Pallas.formCount key.relation.pallasLayout := by
  by_cases hsize : d.checks.size = Pallas.formCount key.relation.pallasLayout
  · have hset : formsSets key layout bits d
        = ↑(Pallas.batchSet (Bitz.Bridge.pallasPad layout bits)
          (Pallas.wordsValue (Pallas.project key.relation d.result.projection.point
            d.result.eta d.batch d.result.projection.factors
            d.result.projection.linear).1.words (Bitz.Join.slotValues key.relation bits))
          (Pallas.project key.relation d.result.projection.point d.result.eta d.batch
            d.result.projection.factors d.result.projection.linear).2
          d.checks.toList) := by
      ext c
      exact ⟨fun h => h.2, fun h => ⟨hsize, h⟩⟩
    rw [hset, Set.ncard_coe_finset]
    exact Pallas.card_batchSet_le_of_size _ _ _ hsize
  · have hempty : formsSets key layout bits d = ∅ :=
      Set.eq_empty_of_forall_notMem fun c hc => hsize hc.1
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

variable {key : Key} {A : Adversary}

/-- **The class of the challenge of the projection.** -/
def projectionWay (M : StageModel) (key : Key) (P : StageParts key) : Way :=
  pallasWay key (projectionPrefix key.relation) 2 (projectionSets key P.layout)
    (bitsAt M key P) P.counts.factors

/-- **The class of the challenge of the batch of the forms.** -/
def formsWay (M : StageModel) (key : Key) (P : StageParts key) : Way :=
  pallasWay key (formsPrefix key.relation) 2 (formsSets key P.layout) (bitsAt M key P)
    P.counts.forms

/-! ## The ties -/

/-- **The challenge of the projection in its set makes the run go wrong.** In an accepted
run, if the challenge of the projection is in the set of the stage's lemma for the committed
message of the run, then *either* the log of the game that asks for the binding points first
is bad in the class of the projection, *or* one of the eight events of two queries
happened. -/
theorem projection_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : etaWrongOf M key A P O s) :
    (projectionWay M key P).Bad (M.log key A O) ∨ ∃ B ∈ pairEvents, B (M.log
        key A O) := by
  obtain ⟨n, hran, hmem⟩ := hwrong
  obtain ⟨entries, t, hlength, ht, hx, hto, hquery⟩ := pallasGrind_state hran.projection
  have h := pallas_breaks P hdomain hrun (recorded_projectionPrefix key.relation)
    hran.result_projectionPrefix ht (hto.trans hran.prefix_afterProjection)
    (hran.mem_asked_projection hquery) (S := projectionSets key P.layout) P.counts.factors
    (by rw [← hx]; exact Finset.mem_coe.mpr hmem)
  rw [hlength] at h
  exact h

/-- **The last challenge in its set makes the run go wrong.** In an accepted run, if the
challenge of the batch of the forms is in the set of the stage's lemma for the committed
message of the run, then *either* the log of the game that asks for the binding points first
is bad in the class of that challenge, *or* one of the eight events of two queries
happened. -/
theorem forms_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : formsWrongOf M key A P O s) :
    (formsWay M key P).Bad (M.log key A O) ∨ ∃ B ∈ pairEvents, B (M.log key A
        O) := by
  obtain ⟨n, hran, hmem⟩ := hwrong
  obtain ⟨entries, t, hlength, ht, hx, hto, hquery⟩ := pallasGrind_state hran.final
  have hend : t.history <+: s.pallas.transcript.history := by
    rw [hran.transcript]
    exact hto
  have h := pallas_breaks P hdomain hrun (recorded_formsPrefix key.relation)
    hran.result_formsPrefix ht hend (hran.mem_asked_forms hquery)
    (S := formsSets key P.layout) P.counts.forms (by
      refine ⟨hran.forms, ?_⟩
      rw [← hx]
      have hbatch := hran.batch
      dsimp only
      rw [← hbatch]
      exact hmem)
  rw [hlength] at h
  exact h

/-- **The ties of the challenge of the projection**: the `StageTies` of its class, for a key
whose domain is shorter than `2 ^ 64` bytes. No event of two queries is added. -/
def projectionTies (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (projectionClasses P.counts) (etaWrongOf M key A P) where
  ways := [projectionWay M key P]
  terms_eq := rfl
  le w hw q hq := by
    rw [List.mem_singleton.mp hw]
    exact pallasWay_le (recorded_projectionPrefix key.relation)
      (fun bits _ d _ => ncard_projectionSets_le key P.layout bits d) (bitsAt M key P) hq
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    rcases projection_breaks P hdomain hrun hwrong with hbad | ⟨B, hB, hevent⟩
    · exact .inl ⟨_, List.mem_singleton_self _, hbad⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

/-- **The ties of the challenge of the batch of the forms**: the `StageTies` of its class, for
a key whose domain is shorter than `2 ^ 64` bytes. No event of two queries is added. -/
def formsTies (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (formsClasses P.counts) (formsWrongOf M key A P) where
  ways := [formsWay M key P]
  terms_eq := rfl
  le w hw q hq := by
    rw [List.mem_singleton.mp hw]
    refine pallasWay_le (recorded_formsPrefix key.relation) (fun bits _ d _ => ?_)
      (bitsAt M key P) hq
    rw [P.forms]
    exact ncard_formsSets_le key P.layout bits d
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    rcases forms_breaks P hdomain hrun hwrong with hbad | ⟨B, hB, hevent⟩
    · exact .inl ⟨_, List.mem_singleton_self _, hbad⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

end PQZcash.Hinoki.Composition

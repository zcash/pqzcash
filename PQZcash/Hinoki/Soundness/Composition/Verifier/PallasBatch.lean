module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasOwn

@[expose] public section

/-!
# The ties of the check of the products in one batch

A layout with four products or more checks the triples of all its products at the end of the
third stage's exchange, in one batch: a mix, a sumcheck over the products, and a last product
with a sacrifice of its own. None of its challenges has a proof of work. This file ties the
three classes of the check to the log of the game that asks for the binding points first.

* `batchPrefix` is the exchange before the check, and then a part of the check. The transcript
  records it (`recorded_batchPrefix`), and an accepted exchange whose check ran the part ran
  it (`PallasRan.result_batchPrefix`).
* `batchMixSets` is the set of a coordinate of the mix (`Pallas.foldSet`), for the coordinates
  before it. It has at most one element. `batchMixWay` is the class of a coordinate, and
  `batchMix_breaks` its tie.
* `batchRoundSets` is the set of a round (`batchRoundSetAt`), for the mix, the claim before the
  round, the challenges before it and the round's two masked coefficients. It has at most 2
  elements. `batchRoundWay` is the class of a round, and `batchRound_breaks` its tie.
* `batchSacrificeSets` is the set of the sacrifice of the last product
  (`Pallas.sacrificeSet`), which the pads fix. `batchSacrificeWay` is its class, and
  `batchSacrifice_breaks` its tie.
* `batchMixTies`, `batchRoundTies` and `batchSacrificeTies` are the `StageTies` of the three
  classes.

## What is proved, and what is not

The three classes of the check of the products in one batch are tied for every key whose
domain is shorter than `2 ^ 64` bytes, every adversary and all oracles, and they add no event
of two queries.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange Affine)

variable {M : StageModel}

/-! ## The exchange before a challenge of the check -/

/-- **The exchange before the check of the products in one batch, and then a part of the
check**: the masked sum of the slots' values, the gate sumcheck, the challenge of the
projection, and the part. -/
def batchPrefix {α : Type} (r : Relation) (part : Pallas.Step α) (batch : Pallas.Batch) :
    Pallas.Step α :=
  Pallas.message >>= fun linear =>
    Pallas.gateRounds r ((Affine.public (-batch.constant)).addScaled linear (-1)) >>= fun _ =>
      Pallas.grind >>= fun _ => part

/-- The exchange before the check and a part of the check that is recorded are recorded. -/
theorem recorded_batchPrefix {α : Type} (r : Relation) {part : Pallas.Step α}
    (hpart : pallasFrame.Recorded part) (batch : Pallas.Batch) :
    pallasFrame.Recorded (batchPrefix r part batch) :=
  recorded_pallasMessage.bind fun _ => (recorded_pallasGateRounds r _).bind fun _ =>
    recorded_pallasGrind.bind fun _ => hpart

/-- **What the check of the products in one batch has before the challenge of a round of its
sumcheck**: the mix, and what the sumcheck has before the challenge (`BatchRoundData`). -/
structure BatchCheckData where
  /-- The mix of the batch. -/
  mix : Array Fp
  /-- The claim before the round, the challenges before it and the round's two masked
  coefficients. -/
  round : BatchRoundData

/-- **The exchange of the check before the challenge of round `i` of its sumcheck**: the mix,
the rounds before, and the round's two masked coefficients. It returns the mix, the claim
before the round with the challenges before it, and the coefficients. -/
def batchRoundPart (layout : PallasLayout) (i : ℕ) : Pallas.Step BatchCheckData :=
  batchMix (arity layout.products) >>= fun mix =>
    batchRoundPrefix layout (Pallas.batchClaim layout mix.toList) i >>= fun data =>
      Pure.pure { mix := mix, round := data }

/-- The exchange of the check before the challenge of a round is recorded. -/
theorem recorded_batchRoundPart (layout : PallasLayout) (i : ℕ) :
    pallasFrame.Recorded (batchRoundPart layout i) :=
  (recorded_batchMix _).bind fun _ => (recorded_batchRoundPrefix _ _ _).bind fun _ =>
    Frame.Recorded.pure _

section Ran

variable {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)} {proof : Proof}
  {t : Transcript} {output : Pallas.Output} {n : PallasNames}

/-- An accepted exchange whose check of the products ran a part ran the exchange up to
there. -/
theorem PallasRan.result_batchPrefix (h : PallasRan key O publicInputs proof t output n)
    {α : Type} {part : Pallas.Step α} {a : α} {mid : Exchange}
    (hpart : part.result O n.afterProjection = .ok (a, mid)) :
    (batchPrefix key.relation part ((key.relation.batch publicInputs t).runTables O).1).result O
        (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
      = .ok (a, mid) := by
  unfold batchPrefix
  rw [Step.result_bind, h.message]
  dsimp only
  rw [Step.result_bind, h.gate]
  dsimp only
  rw [Step.result_bind, h.projection]
  exact hpart

/-- The exchange has the key's layout after the challenge of the projection. -/
theorem PallasRan.layout_afterProjection (h : PallasRan key O publicInputs proof t output n) :
    n.afterProjection.layout = key.relation.pallasLayout := by
  rw [(Pallas.reads_of_grind h.projection).layout, (Pallas.size_checks_of_gateRounds h.gate).1,
    (Pallas.reads_of_message h.message).layout]
  rfl

/-- The transcript after the challenge of the projection has the context of the transcript
that the exchange starts with, and a history that starts with that one's. -/
theorem PallasRan.grows_afterProjection (h : PallasRan key O publicInputs proof t output n) :
    n.afterProjection.transcript.context
        = (Pallas.startOf key proof
          ((key.relation.batch publicInputs t).runTables O).2).transcript.context
      ∧ (Pallas.startOf key proof
          ((key.relation.batch publicInputs t).runTables O).2).transcript.history
        <+: n.afterProjection.transcript.history := by
  obtain ⟨hc1, hh1⟩ := recorded_pallasMessage.grows O _ _ _ h.message
  obtain ⟨hc2, hh2⟩ := (recorded_pallasGateRounds _ _).grows O _ _ _ h.gate
  obtain ⟨hc3, hh3⟩ := recorded_pallasGrind.grows O _ _ _ h.projection
  exact ⟨hc3.trans (hc2.trans hc1), (hh1.trans hh2).trans hh3⟩

/-- The history of the exchange before its last challenge is a start of the history that the
stage leaves. -/
theorem PallasRan.prefix_before (h : PallasRan key O publicInputs proof t output n) :
    n.before.transcript.history <+: output.transcript.history := by
  rw [h.transcript]
  exact (recorded_pallasGrind.grows O _ _ _ h.final).2

/-- A query of the check of the products in one batch is a query of the exchange, for a layout
with a batch. -/
theorem PallasRan.mem_asked_batch (h : PallasRan key O publicInputs proof t output n)
    (hbatched : key.relation.pallasLayout.batched = true) {x : blake3.Query}
    (hx : x ∈ asked Pallas.checkBatchedProducts O n.afterProjection) :
    x ∈ asked (Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1) O
      (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2) := by
  unfold Pallas.reduce
  refine mem_asked_bind_right h.message (mem_asked_bind_right h.gate
    (mem_asked_bind_right h.projection (mem_asked_bind_left ?_)))
  have hprefix := h.ending
  have hlayout : n.afterProjection.layout.batched = true := by
    rw [h.layout_afterProjection]
    exact hbatched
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
    simp only [hcounts, ↓reduceIte, hlayout]
    exact mem_asked_bind_left hx

end Ran

/-! ## The sets and the classes -/

/-- **The set of a coordinate of the mix of the batch**, for the bits of the message and a
datum: the set of the stage's lemma (`Pallas.foldSet`), for the errors of the triples at the
pads that the bits give, and the coordinates before of the datum. -/
def batchMixSets (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData (Array Fp)) : Set Fp :=
  ↑(Pallas.foldSet (arity key.relation.pallasLayout.products - d.result.size - 1)
    (Pallas.tableAt d.result.toList
      (Pallas.tripleErrors key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bits))))

/-- The set of a coordinate of the mix has at most one element. -/
theorem ncard_batchMixSets_le (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData (Array Fp)) : (batchMixSets key layout bits d).ncard ≤ 1 := by
  unfold batchMixSets
  rw [Set.ncard_coe_finset]
  exact Pallas.card_foldSet_le_one _ _

/-- **The set of the challenge of a round of the batch's sumcheck**, for the bits of the
message and a datum: the round's set (`batchRoundSetAt`), for the pads that the bits give, and
the mix, the claim before the round, the challenges before it and the round's two masked
coefficients of the datum. It is empty for a datum with as many challenges before the round as
the mix has coordinates. -/
def batchRoundSets (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData BatchCheckData) : Set Fp :=
  {c | d.result.round.earlier.size < d.result.mix.size
    ∧ c ∈ batchRoundSetAt key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bits)
      d.result.mix.toList d.result.round.claim d.result.round.earlier.toList
      d.result.round.constant d.result.round.quadratic}

/-- The set of a round of the batch's sumcheck has at most 2 elements. -/
theorem ncard_batchRoundSets_le (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData BatchCheckData) :
    (batchRoundSets key layout bits d).ncard ≤ 2 := by
  by_cases hsize : d.result.round.earlier.size < d.result.mix.size
  · have hset : batchRoundSets key layout bits d
        = ↑(batchRoundSetAt key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bits)
          d.result.mix.toList d.result.round.claim d.result.round.earlier.toList
          d.result.round.constant d.result.round.quadratic) := by
      ext c
      exact ⟨fun h => h.2, fun h => ⟨hsize, h⟩⟩
    rw [hset, Set.ncard_coe_finset]
    exact card_batchRoundSetAt_le _ _ _
      (by rw [Array.length_toList, Array.length_toList]; exact hsize) _ _
  · have hempty : batchRoundSets key layout bits d = ∅ :=
      Set.eq_empty_of_forall_notMem fun c hc => hsize hc.1
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

/-- **The set of the challenge of the sacrifice of the batch's last product**, for the bits of
the message: the set of the stage's lemma (`Pallas.sacrificeSet`), for the pads that the bits
give and the last product's triple. -/
def batchSacrificeSets (key : Key) (layout : BitzLayout) (bits : ℕ → Bool) :
    Set Fp :=
  ↑(Pallas.sacrificeSet (Bitz.Bridge.pallasPad layout bits)
    (Pallas.batchSacrificeStart key.relation.pallasLayout))

/-- The set of the sacrifice of the batch's last product has one element. -/
theorem ncard_batchSacrificeSets (key : Key) (layout : BitzLayout) (bits : ℕ → Bool) :
    (batchSacrificeSets key layout bits).ncard = 1 := by
  unfold batchSacrificeSets
  rw [Set.ncard_coe_finset]
  exact Pallas.card_sacrificeSet _ _

variable {key : Key} {A : Adversary}

/-- **The class of coordinate `i` of the mix of the batch.** -/
def batchMixWay (M : StageModel) (key : Key) (P : StageParts key) (i : ℕ) : Way :=
  pallasWay key (batchPrefix key.relation (batchMix i)) 0 (batchMixSets key P.layout)
    (bitsAt M key P) 1

/-- **The class of the challenge of round `i` of the batch's sumcheck.** -/
def batchRoundWay (M : StageModel) (key : Key) (P : StageParts key) (i : ℕ) : Way :=
  pallasWay key (batchPrefix key.relation (batchRoundPart key.relation.pallasLayout i)) 0
    (batchRoundSets key P.layout) (bitsAt M key P) 2

/-- **The class of the challenge of the sacrifice of the batch's last product.** -/
def batchSacrificeWay (M : StageModel) (key : Key) (P : StageParts key) : Way :=
  Way.ofPallasStates (circuitPallas fun log state =>
    batchSacrificeSets key P.layout (bitsAt M key P log state)) 1

/-! ## The ties -/

/-- The counts of a key with a batch of the products have as many rounds of the batch as its
layout says. -/
theorem batchRounds_of_batched (P : StageParts key)
    (hbatched : key.relation.pallasLayout.batched = true) :
    P.counts.batchRounds = arity key.relation.pallasLayout.products := by
  obtain ⟨hproducts, hsame⟩ := P.batched
  unfold Counts.batchRounds
  rw [hsame, hbatched, hproducts]
  rfl

/-- **A coordinate of the mix of the batch in its set makes the run go wrong.** In an accepted
run, if a coordinate of the mix that the check of the products sampled is in the set of the
stage's lemma for the committed message of the run, then *either* the log of the game that
asks for the binding points first is bad in the class of the coordinate, *or* one of the eight
events of two queries happened. -/
theorem batchMix_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : batchMixWrongOf M key A P O s) :
    (∃ i < P.counts.batchRounds, (batchMixWay M key P i).Bad (M.log key A O))
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨n, hran, hbatched, i, hi, before, x,
    ⟨mid, after, hpart, hchallenge, hafter, hasked⟩, hsize, hmem⟩ := hwrong
  obtain ⟨hx, hto, hquery⟩ := pallasChallenge_state O hchallenge
  subst hsize
  have h := pallas_breaks P hdomain hrun
    (fun batch => recorded_batchPrefix key.relation (recorded_batchMix before.size) batch)
    (hran.result_batchPrefix hpart) (entries := []) (t := mid.transcript)
    (by rw [List.append_nil]) ((hto.trans hafter).trans hran.prefix_before)
    (hran.mem_asked_batch hbatched (hasked _ hquery)) (S := batchMixSets key P.layout) 1
    (by rw [← hx]; exact Finset.mem_coe.mpr hmem)
  rcases h with hbad | hpair
  · exact .inl ⟨before.size, by rw [batchRounds_of_batched P hbatched]; exact hi, hbad⟩
  · exact .inr hpair

/-- **The challenge of a round of the batch's sumcheck in its set makes the run go wrong.** In
an accepted run, if the challenge of a round that the check of the products sampled is in the
round's set for the committed message of the run, then *either* the log of the game that asks
for the binding points first is bad in the class of the round, *or* one of the eight events of
two queries happened. -/
theorem batchRound_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : batchRoundWrongOf M key A P O s) :
    (∃ i < P.counts.batchRounds, (batchRoundWay M key P i).Bad (M.log key A O))
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨n, hran, hbatched, mix, mixed, hmix, hmixSize, i, hi, data, x,
    ⟨mid, after, hpart, hchallenge, hafter, hasked⟩, hdata, hmem⟩ := hwrong
  obtain ⟨hx, hto, hquery⟩ := pallasChallenge_state O hchallenge
  have hwhole : (batchRoundPart key.relation.pallasLayout i).result O n.afterProjection
      = .ok ({ mix := mix, round := data }, mid) := by
    unfold batchRoundPart
    rw [Step.result_bind, hmix]
    dsimp only
    rw [Step.result_bind, hpart]
    rfl
  have h := pallas_breaks P hdomain hrun
    (fun batch => recorded_batchPrefix key.relation
      (recorded_batchRoundPart key.relation.pallasLayout i) batch)
    (hran.result_batchPrefix hwhole) (entries := []) (t := mid.transcript)
    (by rw [List.append_nil]) ((hto.trans hafter).trans hran.prefix_before)
    (hran.mem_asked_batch hbatched (hasked _ hquery)) (S := batchRoundSets key P.layout) 2
    (by
      rw [← hx]
      exact ⟨by rw [hdata, hmixSize]; exact hi, hmem⟩)
  rcases h with hbad | hpair
  · exact .inl ⟨i, by rw [batchRounds_of_batched P hbatched]; exact hi, hbad⟩
  · exact .inr hpair

/-- **The challenge of the sacrifice of the batch's last product in its set makes the run go
wrong.** In an accepted run, if the challenge of the sacrifice that the check of the products
sampled is in the set of the stage's lemma for the committed message of the run, then *either*
the log of the game that asks for the binding points first is bad in the class of the
sacrifice, *or* one of the eight events of two queries happened. -/
theorem batchSacrifice_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : batchSacrificeWrongOf M key A P O s) :
    (P.counts.batched = true ∧ (batchSacrificeWay M key P).Bad (M.log key A O))
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨n, hran, hbatched, tau, ⟨t, hcontext, hfrom, hto, hasked, hx⟩, hmem⟩ := hwrong
  obtain ⟨hstartContext, hstartGrows⟩ := grows_startOf key O (A.runTables O).1 s.proof s.start
  obtain ⟨hprojectionContext, hprojectionGrows⟩ := hran.grows_afterProjection
  rcases pallasState_breaks P hdomain hrun
      (hcontext.trans (hprojectionContext.trans hstartContext))
      ((hstartGrows.trans hprojectionGrows).trans hfrom) (hto.trans hran.prefix_before)
      (hran.mem_asked_batch hbatched hasked) (S := batchSacrificeSets key P.layout) 1
      (by rw [← hx]; exact Finset.mem_coe.mpr hmem) with hbad | hpair
  · exact .inl ⟨by rw [(P.batched).2, hbatched], hbad⟩
  · exact .inr hpair

/-- **The ties of the coordinates of the mix of the batch**: the `StageTies` of their class,
for a key whose domain is shorter than `2 ^ 64` bytes. No event of two queries is added. -/
def batchMixTies (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (batchMixClasses P.counts) (batchMixWrongOf M key A P) where
  ways := (List.range P.counts.batchRounds).map (batchMixWay M key P)
  terms_eq := by
    rw [List.map_map]
    change (List.range P.counts.batchRounds).map (fun _ => Term.pallas 1) = _
    rw [List.map_const', List.length_range]
    simp [Class.terms, batchMixClasses]
  le w hw q hq := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact pallasWay_le
      (fun batch => recorded_batchPrefix key.relation (recorded_batchMix i) batch)
      (fun bits _ d _ => ncard_batchMixSets_le key P.layout bits d) (bitsAt M key P) hq
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    rcases batchMix_breaks P hdomain hrun hwrong with ⟨i, hi, hbad⟩ | ⟨B, hB, hevent⟩
    · exact .inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hbad⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

/-- **The ties of the rounds of the batch's sumcheck**: the `StageTies` of their class, for a
key whose domain is shorter than `2 ^ 64` bytes. No event of two queries is added. -/
def batchRoundTies (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (batchRoundClasses P.counts) (batchRoundWrongOf M key A P) where
  ways := (List.range P.counts.batchRounds).map (batchRoundWay M key P)
  terms_eq := by
    rw [List.map_map]
    change (List.range P.counts.batchRounds).map (fun _ => Term.pallas 2) = _
    rw [List.map_const', List.length_range]
    simp [Class.terms, batchRoundClasses]
  le w hw q hq := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact pallasWay_le
      (fun batch => recorded_batchPrefix key.relation
        (recorded_batchRoundPart key.relation.pallasLayout i) batch)
      (fun bits _ d _ => ncard_batchRoundSets_le key P.layout bits d) (bitsAt M key P) hq
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    rcases batchRound_breaks P hdomain hrun hwrong with ⟨i, hi, hbad⟩ | ⟨B, hB, hevent⟩
    · exact .inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hbad⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

/-- **The ties of the sacrifice of the batch's last product**: the `StageTies` of its class,
for a key whose domain is shorter than `2 ^ 64` bytes. No event of two queries is added. -/
def batchSacrificeTies (P : StageParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (batchSacrificeClasses P.counts) (batchSacrificeWrongOf M key A P)
        where
  ways := (List.range (if P.counts.batched then 1 else 0)).map fun _ => batchSacrificeWay M
      key P
  terms_eq := by
    rw [List.map_map]
    change (List.range (if P.counts.batched then 1 else 0)).map (fun _ => Term.pallas 1) = _
    rw [List.map_const', List.length_range]
    simp [Class.terms, batchSacrificeClasses]
  le w hw q hq := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact Way.ofPallasStates_le (ncard_circuitPallas_le
      (fun log state => (ncard_batchSacrificeSets key P.layout _).le)) hq
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    rcases batchSacrifice_breaks P hdomain hrun hwrong with ⟨hbatched, hbad⟩ | ⟨B, hB, hevent⟩
    · exact .inl ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by rw [hbatched]; norm_num),
        rfl⟩, hbad⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

end PQZcash.Hinoki.Composition

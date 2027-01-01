module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasEnds

@[expose] public section

/-!
# The ties of the rounds of the gate sumcheck

A round of the third stage's gate sumcheck samples its challenge behind a proof of work, after
the round's masked coefficients. This file ties the challenge of each round to the log of the
game that asks for the binding points first.

* `gatePrefix` is the part of the exchange before the challenge of a round: the first
  message, the rounds before, and the round's masked coefficients. The transcript records it
  (`recorded_gatePrefix`), and an accepted exchange that ran the round ran it
  (`PallasRan.result_gatePrefix`).
* `gateSets` is the set of the stage's lemma (`gateRoundSetAt`), for a datum at a state
  (`PallasAt`) and the bits of the message. It has at most as many elements as the degree of
  the gate sumcheck (`ncard_gateSets_le`). `gateWay` is the class of a round.
* `gate_breaks`: in an accepted run, the challenge of a round in its set, for the committed
  message of the run, makes the log bad in the round's class, or one of the eight events of two
  queries happened.
* `gateTies` is the `StageTies` of the class of the rounds.

## What is proved, and what is not

The class of the rounds of the gate sumcheck is tied for every key whose domain is shorter
than `2 ^ 64` bytes, every adversary and all oracles, and it adds no event of two queries. The
term has no factor for the proof of work. The checks of the products' triples are tied in
`PallasOwn.lean` and `PallasBatch.lean`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange)

variable {M : StageModel}

/-! ## The part of the exchange before the challenge of a round -/

/-- **The exchange before the challenge of round `i` of the gate sumcheck**: the masked sum of
the slots' values, the rounds before, and the round's masked coefficients. It returns the claim
before the round with the challenges before it, and the coefficients. -/
def gatePrefix (r : Relation) (i : ℕ) (batch : Pallas.Batch) :
    Pallas.Step ((Pallas.Affine × Array Fp) × Array Pallas.Affine) :=
  Pallas.message >>= fun linear =>
    gateRoundPrefix r ((Pallas.Affine.public (-batch.constant)).addScaled linear (-1)) i

/-- The exchange before the challenge of a round is recorded. -/
theorem recorded_gatePrefix (r : Relation) (i : ℕ) (batch : Pallas.Batch) :
    pallasFrame.Recorded (gatePrefix r i batch) :=
  recorded_pallasMessage.bind fun _ => recorded_gateRoundPrefix r _ i

section Ran

variable {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)} {proof : Proof}
  {t : Transcript} {output : Pallas.Output} {n : PallasNames}

/-- An accepted exchange whose gate sumcheck ran the part before the challenge of a round ran
the exchange up to there. -/
theorem PallasRan.result_gatePrefix (h : PallasRan key O publicInputs proof t output n) {i : ℕ}
    {found : (Pallas.Affine × Array Fp) × Array Pallas.Affine} {mid : Exchange}
    (hprefix : (gateRoundPrefix key.relation ((Pallas.Affine.public
        (-((key.relation.batch publicInputs t).runTables O).1.constant)).addScaled n.linear
        (-1)) i).result O n.afterMessage = .ok (found, mid)) :
    (gatePrefix key.relation i ((key.relation.batch publicInputs t).runTables O).1).result O
        (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
      = .ok (found, mid) := by
  unfold gatePrefix
  rw [Step.result_bind, h.message]
  exact hprefix

/-- A query of the gate sumcheck is a query of the exchange. -/
theorem PallasRan.mem_asked_gate (h : PallasRan key O publicInputs proof t output n)
    {x : blake3.Query}
    (hx : x ∈ asked (Pallas.gateRounds key.relation ((Pallas.Affine.public
      (-((key.relation.batch publicInputs t).runTables O).1.constant)).addScaled n.linear
      (-1))) O n.afterMessage) :
    x ∈ asked (Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1) O
      (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2) := by
  unfold Pallas.reduce
  exact mem_asked_bind_right h.message (mem_asked_bind_left hx)

/-- The history of the exchange after the gate sumcheck is a start of the history that the
stage leaves. -/
theorem PallasRan.prefix_afterGate (h : PallasRan key O publicInputs proof t output n) :
    n.afterGate.transcript.history <+: output.transcript.history :=
  (recorded_pallasGrind.grows O _ _ _ h.projection).2.trans h.prefix_afterProjection

end Ran

/-! ## The sets and the class -/

/-- **The set of the challenge of a round of the gate sumcheck**, for the bits of the message
and a datum: the set of the stage's lemma (`gateRoundSetAt`), for the slots and the pads that
the bits give, and the claim before the round, the challenges before it and the round's masked
coefficients of the datum. It is empty for a datum with all the challenges of the sumcheck
before it, or with more coefficients than the degree. -/
def gateSets (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ((Pallas.Affine × Array Fp) × Array Pallas.Affine)) : Set Fp :=
  {c | d.result.1.2.size < key.relation.gateRounds
    ∧ d.result.2.size ≤ key.relation.gateDegree
    ∧ key.relation.gateCoordinate c ∈ gateRoundSetAt key.relation d.batch
      (Pallas.selectionTables d.batch (Bitz.Join.slotValues key.relation bits))
      (Bitz.Join.slotValues key.relation bits) (Bitz.Bridge.pallasPad layout bits)
      d.result.1.1 d.result.1.2.toList d.result.2}

private theorem ncard_by_quotient (g : Fp → Fp) (q : Fp → ℕ) (s : Finset Fp) (k : ℕ)
    (inj : Function.Injective (fun x => (g x, q x))) (upper : ∀ x, q x < k) :
    {x | g x ∈ s}.ncard ≤ s.card * k := by
  have sub : Set.MapsTo (fun x => (g x, q x)) {x | g x ∈ s}
      (↑(s ×ˢ Finset.range k) : Set (Fp × ℕ)) := fun x hx =>
    Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr (upper x)⟩
  refine (Set.ncard_le_ncard_of_injOn _ sub inj.injOn (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

/-- The gate challenge and the quotient discarded by the 126-bit
projection determine the original field element. Count the preimages
before applying the field-sampling bound shared with the other stages. -/
theorem ncard_gate_preimage (r : Relation) (s : Finset Fp) :
    {x | r.gateCoordinate x ∈ s}.ncard ≤ s.card * r.gateMultiplicity := by
  classical
  by_cases h : (r.upperLimbs && r.gateDegree ≤ 256) = true <;>
    simp only [Relation.gateMultiplicity, Relation.gateCoordinate, h, ↓reduceIte, Bool.false_eq_true]
  · let q := fun x : Fp => x.val / 2^126
    let f := fun x : Fp => (((x.val % 2^126 : ℕ) : Fp) / 2^128, q x)
    have inj : Function.Injective f := by
      intro x y he
      dsimp only [f] at he
      have h := (Prod.mk.inj he).1
      have scale : (2 : Fp)^128 ≠ 0 := pow_ne_zero _ (by decide)
      have hc := (div_left_inj' scale).mp h
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
      have hx : x.val % 2^126 < PALLAS_BASE_CARD :=
        lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      have hy : y.val % 2^126 < PALLAS_BASE_CARD :=
        lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
      have hq : x.val / 2^126 = y.val / 2^126 := (Prod.mk.inj he).2
      apply ZMod.val_injective
      omega
    have upper : ∀ x : Fp, q x < 2^129 := fun x =>
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (lt_trans x.val_lt (by decide))
    exact ncard_by_quotient (fun x => (((x.val % 2^126 : ℕ) : Fp) / 2^128)) q s _ inj upper
  · simp

/-- Bound the exceptional raw samples, including the upper-limb projection. -/
theorem ncard_gateSets_le (key : Key) (layout : BitzLayout) (bits : ℕ → Bool)
    (d : PallasData ((Pallas.Affine × Array Fp) × Array Pallas.Affine)) :
    (gateSets key layout bits d).ncard ≤ key.relation.gateBound := by
  by_cases hsize : d.result.1.2.size < key.relation.gateRounds
      ∧ d.result.2.size ≤ key.relation.gateDegree
  · have hset : gateSets key layout bits d
        = {c | key.relation.gateCoordinate c ∈ gateRoundSetAt key.relation d.batch
          (Pallas.selectionTables d.batch (Bitz.Join.slotValues key.relation bits))
          (Bitz.Join.slotValues key.relation bits) (Bitz.Bridge.pallasPad layout bits)
          d.result.1.1 d.result.1.2.toList d.result.2} := by
      ext c
      exact ⟨fun h => h.2.2, fun h => ⟨hsize.1, hsize.2, h⟩⟩
    rw [hset]
    refine (ncard_gate_preimage _ _).trans (Nat.mul_le_mul_right _ ?_)
    exact card_gateRoundSetAt_le _ _ _ _ _ _ (by rw [Array.length_toList]; exact hsize.1)
      hsize.2
  · have hempty : gateSets key layout bits d = ∅ :=
      Set.eq_empty_of_forall_notMem fun c hc => hsize ⟨hc.1, hc.2.1⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

variable {key : Key} {A : Adversary}

/-- **The class of the challenge of round `i` of the gate sumcheck.** -/
def gateWay (M : StageModel) (key : Key) (P : StageParts key) (i : ℕ) : Way :=
  pallasWay key (gatePrefix key.relation i) 2 (gateSets key P.layout) (bitsAt M key P)
    P.counts.gateDegree

/-! ## The ties -/

/-- **The challenge of a round of the gate sumcheck in its set makes the run go wrong.** In an
accepted run, if the challenge of a round that the exchange ran is in the set of the stage's
lemma for the committed message of the run, then *either* the log of the game that asks for
the binding points first is bad in the class of the round, *or* one of the eight events of two
queries happened. -/
theorem gate_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : gateWrongOf M key A P O s) :
    (∃ i < key.relation.gateRounds, (gateWay M key P i).Bad (M.log key A O))
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨n, hran, i, hi, state, masked, x,
    ⟨mid, after, hprefix, hgrind, hafter, hasked, hsize, hmasked⟩, hmem⟩ := hwrong
  obtain ⟨entries, t, hlength, ht, hx, hto, hquery⟩ := pallasGrind_state hgrind
  have h := pallas_breaks P hdomain hrun (recorded_gatePrefix key.relation i)
    (hran.result_gatePrefix hprefix) ht ((hto.trans hafter).trans hran.prefix_afterGate)
    (hran.mem_asked_gate (hasked _ hquery)) (S := gateSets key P.layout) P.counts.gateDegree
    (by
      rw [← hx]
      exact ⟨by rw [hsize]; exact hi, hmasked.le, hmem⟩)
  rw [hlength] at h
  rcases h with hbad | hpair
  · exact .inl ⟨i, hi, hbad⟩
  · exact .inr hpair

/-- **The ties of the rounds of the gate sumcheck**: the `StageTies` of their class, for a key
whose domain is shorter than `2 ^ 64` bytes. No event of two queries is added. -/
def gateTies (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (gateClasses P.counts) (gateWrongOf M key A P) where
  ways := (List.range key.relation.gateRounds).map (gateWay M key P)
  terms_eq := by
    rw [List.map_map]
    change (List.range key.relation.gateRounds).map (fun _ => Term.pallas P.counts.gateDegree)
      = _
    rw [List.map_const', List.length_range]
    simp [Class.terms, gateClasses, StageParts.counts]
  le w hw q hq := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact pallasWay_le (recorded_gatePrefix key.relation i)
      (fun bits _ d _ => ncard_gateSets_le key P.layout bits d) (bitsAt M key P) hq
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    rcases gate_breaks P hdomain hrun hwrong with ⟨i, hi, hbad⟩ | ⟨B, hB, hevent⟩
    · exact .inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hbad⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

end PQZcash.Hinoki.Composition

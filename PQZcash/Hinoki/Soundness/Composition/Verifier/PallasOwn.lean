module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasGate

@[expose] public section

/-!
# The ties of the products' own sacrifices

Without a batch of the products, each product of the third stage's exchange has a sacrifice of
its own. The challenge of a sacrifice has no proof of work, and its set is fixed by the pads
and the product. This file ties the challenge of each sacrifice to the log of the game that
asks for the binding points first.

* `ownSets` is the set of the stage's lemma (`Pallas.sacrificeSet`), for the pads that the bits
  of the message give and a product. It has one element (`ncard_ownSets`). `ownWay` is the
  class of the sacrifice of a product.
* `own_breaks`: in an accepted run, the challenge of a product's sacrifice in its set, for the
  committed message of the run, makes the log bad in the product's class, or one of the eight
  events of two queries happened.
* `ownTies` is the `StageTies` of the class of the sacrifices.

## What is proved, and what is not

The class of the products' own sacrifices is tied for every key whose domain is shorter than
`2 ^ 64` bytes, every adversary and all oracles, and it adds no event of two queries. The set
of a sacrifice does not depend on the state that its challenge is sampled from, so no datum of
the state is needed. The check of the products in one batch is tied in `PallasBatch.lean`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange)

variable {M : StageModel}

/-! ## The sets and the class -/

/-- **The set of the challenge of the sacrifice of product `j`**, for the bits of the message:
the set of the stage's lemma (`Pallas.sacrificeSet`), for the pads that the bits give and the
product's triple. -/
def ownSets (key : Key) (layout : BitzLayout) (j : ℕ) (bits : ℕ → Bool) : Set Fp :=
  ↑(Pallas.sacrificeSet (Bitz.Bridge.pallasPad layout bits)
    (key.relation.pallasLayout.productStart j))

/-- The set of a sacrifice has one element. -/
theorem ncard_ownSets (key : Key) (layout : BitzLayout) (j : ℕ) (bits : ℕ → Bool) :
    (ownSets key layout j bits).ncard = 1 := by
  unfold ownSets
  rw [Set.ncard_coe_finset]
  exact Pallas.card_sacrificeSet _ _

variable {key : Key} {A : Adversary}

/-- **The class of the challenge of the sacrifice of product `j`.** -/
def ownWay (M : StageModel) (key : Key) (P : StageParts key) (j : ℕ) : Way :=
  Way.ofPallasStates (circuitPallas fun log state =>
    ownSets key P.layout j (bitsAt M key P log state)) 1

/-! ## The ties -/

/-- **The challenge of a product's own sacrifice in its set makes the run go wrong.** In an
accepted run, if the challenge of a sacrifice that the gate sumcheck sampled is in the set of
the stage's lemma for the committed message of the run, then *either* the log of the game that
asks for the binding points first is bad in the class of the product's sacrifice, *or* one of
the eight events of two queries happened. -/
theorem own_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : ownWrongOf M key A P O s) :
    (∃ j < P.counts.ownSacrifices, (ownWay M key P j).Bad (M.log key A O))
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨n, hran, hbatched, j, hj, tau, ⟨t, hcontext, hfrom, hto, hasked, hx⟩, hmem⟩ := hwrong
  obtain ⟨hstartContext, hstartGrows⟩ := grows_startOf key O (A.runTables O).1 s.proof s.start
  obtain ⟨hmessageContext, hmessageGrows⟩ :=
    recorded_pallasMessage.grows O _ _ _ hran.message
  have hcount : j < P.counts.ownSacrifices := by
    obtain ⟨hproducts, hsame⟩ := P.batched
    unfold Counts.ownSacrifices
    rw [hsame, hbatched, hproducts]
    exact hj
  rcases pallasState_breaks P hdomain hrun (hcontext.trans (hmessageContext.trans hstartContext))
      ((hstartGrows.trans hmessageGrows).trans hfrom) (hto.trans hran.prefix_afterGate)
      (hran.mem_asked_gate hasked) (S := ownSets key P.layout j) 1
      (by rw [← hx]; exact Finset.mem_coe.mpr hmem) with hbad | hpair
  · exact .inl ⟨j, hcount, hbad⟩
  · exact .inr hpair

/-- **The ties of the products' own sacrifices**: the `StageTies` of their class, for a key
whose domain is shorter than `2 ^ 64` bytes. No event of two queries is added. -/
def ownTies (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (ownClasses P.counts) (ownWrongOf M key A P) where
  ways := (List.range P.counts.ownSacrifices).map (ownWay M key P)
  terms_eq := by
    rw [List.map_map]
    change (List.range P.counts.ownSacrifices).map (fun _ => Term.pallas 1) = _
    rw [List.map_const', List.length_range]
    simp [Class.terms, ownClasses]
  le w hw q hq := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
    exact Way.ofPallasStates_le (ncard_circuitPallas_le
      (fun log state => (ncard_ownSets key P.layout j _).le)) hq
  extra := []
  extra_le B hB := absurd hB (by simp)
  bad O s hrun hwrong := by
    rcases own_breaks P hdomain hrun hwrong with ⟨j, hj, hbad⟩ | ⟨B, hB, hevent⟩
    · exact .inl ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, hbad⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩

end PQZcash.Hinoki.Composition

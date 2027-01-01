module

public import PQZcash.Hinoki.Soundness.BitSumcheck
public import PQZcash.Hinoki.Soundness.Bridge
public import PQZcash.Hinoki.Soundness.Pallas.Reduce
public import PQZcash.Hinoki.Soundness.ProductTree

@[expose] public section

/-!
# The fifth stage, joined: what the runs before it give

The lemmas of the BitZ bridge and of the product tree take facts about the two stages before
the BitZ reduction as hypotheses. This file proves them from the accepted runs of those stages,
as the verifier chains them (`Key.bitSumcheckOfBytes`, `Key.bitzOfBytesUsing`): the bit
sumcheck runs on the weights and from the transcript that the masked Pallas reduction left, and
the BitZ reduction on the claims that the two left.

* **The fourth stage's exchange** (`facts_of_exchange`). The challenges of an accepted exchange
  are 25 mixes and a point with a coordinate for each of the grid's `logBits`, and a proof
  announces 25 columns. The terminal that the stage leaves has that point
  (`length_point_of_bitSumcheckWithin`).
* **The third stage's claim** (`claim?_of_pallasReduction`). The claim that an accepted masked
  Pallas reduction leaves is one that `Pallas.Affine.claim?` makes for the pads of the key's
  layout.
* **The sizes that the product tree needs** (`sized_of_runs`): `ProductTree.Sized`, for the
  claims that the two stages left.

Not proved here: that the verifier's run on the bytes of a proof gives these runs, which is the
composition's.
-/

namespace PQZcash.Hinoki.Bitz.Join

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta (PallasBaseField)

variable {O : blake3.Tables}

/-- A proof announces 25 columns. -/
theorem length_columns (proof : BitSumcheckProof) : proof.columns.toList.length = 25 :=
  Vector.length_toList

/-- **What the bridge needs of the fourth stage's exchange.** If the exchange of the bit
sumcheck accepts for a key with a layout, its challenges are a point with a coordinate for each
of the grid's `logBits` and 25 mixes, and the proof announces 25 columns. -/
theorem facts_of_exchange {key : Key} {layout : BitzLayout} {attempts : ℕ} {proof : Proof}
    {t last : Transcript} {c : BitSumcheck.Challenges} (hlayout : key.bitz? = some layout)
    (h : (BitSumcheck.exchange attempts key.relation.columnBits key.logBits proof.bits).result O t
      = .ok (c, last)) :
    c.point.length = layout.grid.logBits ∧ c.mixes.length = 25
      ∧ proof.bits.columns.toList.length = 25 :=
  ⟨(BitSumcheck.lengths_of_exchange h).2.trans
      ((BitSumcheck.length_rounds_of_exchange h).trans (Key.logBits_of_bitz? hlayout).symm),
    (BitSumcheck.lengths_of_exchange h).1, length_columns proof.bits⟩

/-- **The terminal's point.** The terminal that an accepted bit sumcheck leaves, for a key with
a layout, has a point with a coordinate for each of the grid's `logBits`. -/
theorem length_point_of_bitSumcheckWithin {key : Key} {layout : BitzLayout} {attempts : ℕ}
    {words : Array PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output} (hlayout : key.bitz? = some layout)
    (h : (key.bitSumcheckWithin attempts words proof t).runTables O = .ok output) :
    output.terminal.point.length = layout.grid.logBits := by
  obtain ⟨c, hexchange, hterminal⟩ := Key.exchange_of_bitSumcheckWithin h
  rw [hterminal]
  exact (facts_of_exchange hlayout hexchange).1

/-- **The third stage's claim is one for the pads of the key's layout.** The claim that an
accepted masked Pallas reduction leaves is what `Pallas.Affine.claim?` makes of a form, for the
number of pads of the key's Pallas layout. -/
theorem claim?_of_pallasReduction {key : Key} {publicInputs : List (List PallasBaseField)}
    {proof : Proof} {t : Transcript} {output : Pallas.Output}
    (h : (key.pallasReduction publicInputs proof t).runTables O = .ok output) :
    ∃ form : Pallas.Affine, form.claim? key.relation.pallasLayout.words = some output.claim := by
  obtain ⟨last, hreduce, -, -⟩ := Pallas.reduce_of_pallasReduction h
  obtain ⟨linear, point, factors, eta, e1, e2, e3, hmessage, hgate, hgrind, hfinish, -⟩ :=
    Pallas.of_reduce hreduce
  obtain ⟨final, hclaim⟩ := Pallas.claim?_of_finish hfinish
  have hlayout : e3.layout = key.relation.pallasLayout := by
    rw [(Pallas.reads_of_grind hgrind).layout, (Pallas.size_checks_of_gateRounds hgate).1,
      (Pallas.reads_of_message hmessage).layout]
    rfl
  rw [hlayout] at hclaim
  exact ⟨_, hclaim⟩

/-- **The sizes that the product tree needs, from the runs.** For a key with a layout, the
claims that an accepted masked Pallas reduction and an accepted bit sumcheck leave have the
sizes that the product tree's lemma takes (`ProductTree.Sized`): the terminal's rounds have at
most two weights for each of the grid's `logBits`, and the Pallas claim has no more weights
than the layout has pads. -/
theorem sized_of_runs {key : Key} {layout : BitzLayout}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {t : Transcript}
    {pallas : Pallas.Output} {attempts : ℕ} {words : Array PallasBaseField} {given : Proof}
    {circuit : Transcript} {bits : BitSumcheck.Output} (hlayout : key.bitz? = some layout)
    (hpallas : (key.pallasReduction publicInputs proof t).runTables O = .ok pallas)
    (hbits : (key.bitSumcheckWithin attempts words given circuit).runTables O = .ok bits) :
    ProductTree.Sized layout pallas.claim bits.terminal := by
  obtain ⟨c, hexchange, hterminal⟩ := Key.exchange_of_bitSumcheckWithin hbits
  obtain ⟨form, hform⟩ := claim?_of_pallasReduction hpallas
  rw [hterminal]
  refine ProductTree.Sized.of_claims (form := form) _ _ _ ?_
    (facts_of_exchange hlayout hexchange).1
  rw [(Bridge.keyLayout_of_bitz? hlayout).pallas_eq]
  exact hform

end PQZcash.Hinoki.Bitz.Join

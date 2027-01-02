module

public import PQZcash.Hinoki.ZK.GoodProbExtra
public import PQZcash.Hinoki.ZK.GoodProbHeader

@[expose] public section

/-!
# The completeness bound for the public check, assembled over the header

`GoodProbHeader` bounds the events of the header, and `PruneComplete.lean` bounds how often
the public check `Prune.goodCheckPruned` fails for one header. This file joins the two for
the check `CompactS.checkOf` of the assembled game, with the bound for one header as a
hypothesis. It is completeness of the retry policy: how often the public check rejects an
honest attempt. It says nothing about hiding.

## Results

* `Recovery.checkOf_fail_close_prob_le`: the check of the game fails with probability at most
  `(pins ^ 2 + 1 + pins · N₀) / 2 ^ 128 + ε + δ`, for a decoder whose coins are `δ`-close on
  events to the model law `coinLawPins`, and a bound `ε` for one header.
* `Recovery.check_fail_close_prob_le`: the same for any check that fails only on a given set
  of coins.
* `Recovery.Decoder.good_fail_close_prob_le`: the check `Decoder.good` of the hashed prover,
  which also rejects a zero fold challenge or batching scalar, fails with probability at most
  `(pins ^ 2 + 1 + pins · N₀) / 2 ^ 128 + (ε + h0ExtraCount G / 2 ^ 128) + δ`.

## What is assumed

* `hpins`: for binding points outside `HeaderBad`, the pruned check fails under `coinLawPins`
  with probability at most `ε`. `PruneComplete.lean` and `PruneStruct.lean` prove it at
  Recovery with their numbers.
* `hdec`: the coins that the frame reads are `δ`-close on events to the model law. Equality
  (`δ = 0`) is impossible for a challenge type whose cardinality is a power of `2`.
* `hzlaw`: the binding points are uniform under the law of the header coins.
-/

/-! ## The assembled game, for a decoder close to the model law -/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS GoodCheck
  NovelCoins GoodProb Novel
open scoped ENNReal

attribute [local instance] zmodModule128

section Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {OC : Type*} {p : Profile} {words : ℕ}
  {G : Geometry} {S : Placement G}
  (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
  (ν : Laws (sorts Fp Fq2) HC) (D : LayoutS.DataLayout S (DataIdx p words))
  (F : Frame F128 G Hd OC) (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)

/-- **A check that fails only on a set of coins, for coins `δ`-close to the model law.** The
check `good` fails at a public state `pub` only when the coins that the frame reads are in
`Bad pub` (`hgood`). For every header the law of those coins is `δ`-close on events to the law
of `novelCoins β` under `coinLawPins` at the binding points of the header (`hdec`), and for
binding points outside `HeaderBad` that law puts the coins in `Bad pub` with probability at
most `ε` (`hpins`). Then `good` fails in the game with probability at most
`(pins ^ 2 + 1 + pins · N₀) / 2 ^ 128 + ε + δ`: the first term is for the headers with binding
points in `HeaderBad`. Conditional on `hzlaw`, `hdec` and `hpins`. This is completeness. -/
theorem check_fail_close_prob_le (x : Stmt) (β : ℕ → F128) (N₀ N₁ : ℕ)
    (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁)
    (z : Hd → Fin G.pins → F128)
    (hzlaw : ν.header.map (fun hc => z (R.header x hc)) = uniform (Fin G.pins → F128))
    {δ ε : ℝ≥0∞}
    (hdec : ∀ hd, EventClose (ν'.map (F.coins hd))
      ((coinLawPins β N₀ N₁ hN₀ hN₁ (z hd)).map (novelCoins β)) δ)
    (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool)
    (Bad : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) → Set (Coins F128 G))
    (hgood : ∀ hd pins pub oc, good hd pins (hd, pub, oc) = false → F.coins hd oc ∈ Bad pub)
    (hpins : ∀ hd pub, ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ (z hd) →
      (coinLawPins β N₀ N₁ hN₀ hN₁ (z hd)).toOuterMeasure {raw | novelCoins β raw ∈ Bad pub} ≤
        ε) :
    checkFailProb R ν D F piv ν' good x ≤
      ((G.pins * G.pins + 1 + G.pins * N₀ : ℕ) : ℝ≥0∞) / 2 ^ 128 + ε + δ := by
  refine (checkFailure_withCoins_header_le _ _ _ ν' _ x
    {hc | HeaderBad β N₀ G.lanes₀ i₀ i₁ (z (R.header x hc))} (ε := ε + δ)
    fun hc hbad pins pub => ?_).trans ?_
  · have hbad' : ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ (z (R.header x hc)) := hbad
    refine (prob_mono (t := F.coins (R.header x hc) ⁻¹' Bad pub) _
      fun oc hoc => hgood _ pins pub oc hoc).trans ?_
    rw [← PMF.toOuterMeasure_map_apply]
    refine ((hdec (R.header x hc) _).1).trans (add_le_add ?_ le_rfl)
    rw [PMF.toOuterMeasure_map_apply]
    exact hpins (R.header x hc) pub hbad'
  · have hset : {hc | HeaderBad β N₀ G.lanes₀ i₀ i₁ (z (R.header x hc))} =
        (fun hc => z (R.header x hc)) ⁻¹' {z | HeaderBad β N₀ G.lanes₀ i₀ i₁ z} := rfl
    rw [← add_assoc]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    change ν.header.toOuterMeasure _ ≤ _
    rw [hset, ← PMF.toOuterMeasure_map_apply, hzlaw]
    exact (headerBad_prob_le β N₀ G.lanes₀ i₀ i₁ hi).trans_eq (mul_inv_card_F128 _)

/-- **The public check of the assembled game, for coins `δ`-close to the model law.** The check
`checkOf` is the pruned check `Prune.goodCheckPruned` at the coins that the frame reads. For
every header the law of those coins is `δ`-close on events to the law of `novelCoins β` under
`coinLawPins` at the binding points of the header (`hdec`), and for binding points outside
`HeaderBad` the pruned check fails under that law with probability at most `ε` (`hpins`). Then
the check of the game fails with probability at most
`(pins ^ 2 + 1 + pins · N₀) / 2 ^ 128 + ε + δ`: the first term is for the headers with binding
points in `HeaderBad`. It is `check_fail_close_prob_le` for the coins at which the pruned
check fails. Conditional on `hzlaw`, `hdec` and `hpins`. This is completeness. -/
theorem checkOf_fail_close_prob_le (x : Stmt) (β : ℕ → F128) (N₀ N₁ : ℕ)
    (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁)
    (z : Hd → Fin G.pins → F128)
    (hzlaw : ν.header.map (fun hc => z (R.header x hc)) = uniform (Fin G.pins → F128))
    {δ ε : ℝ≥0∞}
    (hdec : ∀ hd, EventClose (ν'.map (F.coins hd))
      ((coinLawPins β N₀ N₁ hN₀ hN₁ (z hd)).map (novelCoins β)) δ)
    (hpins : ∀ hd pub, ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ (z hd) →
      (coinLawPins β N₀ N₁ hN₀ hN₁ (z hd)).toOuterMeasure
        {raw | Prune.goodCheckPruned S (novelCoins β raw) (D.extend (R.query pub)) = false} ≤
          ε) :
    checkFailProb R ν D F piv ν' (checkOf D F R.query) x ≤
      ((G.pins * G.pins + 1 + G.pins * N₀ : ℕ) : ℝ≥0∞) / 2 ^ 128 + ε + δ :=
  check_fail_close_prob_le R ν D F piv ν' x β N₀ N₁ hN₀ hN₁ i₀ i₁ hi z hzlaw hdec _
    (fun pub => {κ | Prune.goodCheckPruned S κ (D.extend (R.query pub)) = false})
    (fun _ _ _ _ h => h) hpins

end Sim

/-! ## The check of the hashed prover, with the reject of zero coins -/

section Rom

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

/-- **The check of the hashed prover, for coins `δ`-close to the model law.** The check
`Decoder.good` is the pruned check `Prune.goodCheckPruned` and the test of `H0` at the coins
that the frame reads (`Decoder.good_eq_checkOf`). Under the hypotheses of
`checkOf_fail_close_prob_le`, with the same bound `ε` for the pruned check alone (`hpins`), it
fails with probability at most
`(pins ^ 2 + 1 + pins · N₀) / 2 ^ 128 + (ε + h0ExtraCount G / 2 ^ 128) + δ`. The term
`h0ExtraCount G / 2 ^ 128` is for a zero among the coins of `H0` outside `H0'`
(`Prune.goodCheckPruned_h0_fail_pins_prob_le`). Conditional on `hzlaw`, `hdec` and
`hpins`. This is completeness. -/
theorem Decoder.good_fail_close_prob_le (piv : Fin G.pins → S.PadIdx) (x : Stmt) (β : ℕ → F128)
    (N₀ N₁ : ℕ) (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) (z : Hd → Fin G.pins → F128)
    (hzlaw : E.laws.header.map (fun hc => z ((replay (Why := Why) P header).header x hc)) =
      uniform (Fin G.pins → F128)) {δ ε : ℝ≥0∞}
    (hdec : ∀ hd, EventClose ((uniform (Fin G.groups → C)).map (E.frame.coins hd))
      ((coinLawPins β N₀ N₁ hN₀ hN₁ (z hd)).map (novelCoins β)) δ)
    (hpins : ∀ hd pub, ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ (z hd) →
      (coinLawPins β N₀ N₁ hN₀ hN₁ (z hd)).toOuterMeasure
        {raw | Prune.goodCheckPruned S (novelCoins β raw)
          (D.extend ((replay (Why := Why) P header).query pub)) = false} ≤ ε) :
    checkFailProb (replay (Why := Why) P header) E.laws D E.frame piv
        (uniform (Fin G.groups → C)) (E.good (Why := Why) D) x ≤
      ((G.pins * G.pins + 1 + G.pins * N₀ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
        (ε + (h0ExtraCount G : ℝ≥0∞) / 2 ^ 128) + δ := by
  refine check_fail_close_prob_le _ E.laws D E.frame piv _ x β N₀ N₁ hN₀ hN₁ i₀ i₁ hi z hzlaw
    hdec _
    (fun pub => {κ | Prune.goodCheckPruned S κ
      (D.extend ((replay (Why := Why) P header).query pub)) = false ∨ ¬ H0 κ})
    (fun hd pins pub oc hg => ?_) fun hd pub hbad => ?_
  · by_contra hc
    rw [Set.mem_ofPred_eq, not_or, Bool.not_eq_false, not_not] at hc
    exact absurd ((E.good_eq_checkOf D).mpr hc) (by rw [hg]; exact Bool.false_ne_true)
  · refine (Prune.goodCheckPruned_h0_fail_pins_prob_le β N₀ N₁ hN₀ hN₁ S _ (z hd)).trans
      (add_le_add (hpins hd pub hbad) (mul_inv_card_F128 _).le)

end Rom

end PQZcash.Hinoki.ZK.Recovery

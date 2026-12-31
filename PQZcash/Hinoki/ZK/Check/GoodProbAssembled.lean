module

public import PQZcash.Hinoki.ZK.GoodProbAssembled
public import PQZcash.Hinoki.ZK.RecoveryRom

@[expose] public section

/-!
# How often the check of a `PublicCheck` fails

`GoodProbAssembled.lean` bounds the failure of `Decoder.good` from a bound on the pruned test
under the model law of the coins. This file does the same for `Decoder.goodChk`. The bound on
the test is the hypothesis `CheckFailsRare`.

* `CheckFailsRare D β N₀ N₁ h₀ h₁ i₀ i₁ ε`: for every weight functional and all binding points
  outside `HeaderBad`, under `coinLawPins` the test fails or `H0'` fails with probability at
  most `ε`. `H0'` says that the fold challenges and the weight scalars of level 0, and the scalar
  of the weights at the switch, are nonzero.
* `CheckFailsRare.of_pruned`: a check that passes whenever the pruned test does inherits every
  bound on the pruned test. The exact check is one (`CheckFailsRare.exact_of_pruned`).
* `ExactCoverageRare`: the statement on exact coverage, for each pattern of opened positions.
  It is proved at the key switch (`Check/KeySwitchFree.lean`) and open at the other profiles.
  `ExactCoverageRare.checkFailsRare` turns it into `CheckFailsRare` for the exact check.
* `Decoder.goodChk_fail_close_chk_prob_le`: the failure of `Decoder.goodChk` in the game.

These are statements about how often an attempt is rejected. None is a hiding statement.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS GoodCheck
  NovelCoins GoodProb Novel
open scoped ENNReal

attribute [local instance] zmodModule128

/-! ## The test under the model law of the coins -/

section Rare

variable {G : Geometry} {S : Placement G} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The test of a `PublicCheck` rarely fails: for every weight functional `ℓ` and all binding
points `z` outside `HeaderBad`, under the model law `coinLawPins` of the coins of an opening,
the test fails or `H0'` fails with probability at most `ε`. A hypothesis of the completeness
statements under `Check/`. -/
def CheckFailsRare [chk : PublicCheck S] (D : LayoutS.DataLayout S ι) (β : ℕ → F128)
    (N₀ N₁ : ℕ) (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins)
    (ε : ℝ≥0∞) : Prop :=
  ∀ (ℓ : Module.Dual F128 (ι → F128)) (z : Fin G.pins → F128),
    ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ z →
      (coinLawPins β N₀ N₁ hN₀ hN₁ z).toOuterMeasure
        {raw | PublicCheck.chk D (novelCoins β raw) ℓ = false ∨ ¬ H0' (novelCoins β raw)} ≤ ε

/-- A bound `CheckFailsRare` holds for every larger `ε`. -/
theorem CheckFailsRare.mono [chk : PublicCheck S] {D : LayoutS.DataLayout S ι} {β : ℕ → F128}
    {N₀ N₁ : ℕ} {hN₀ : G.queries₀ ≤ N₀} {hN₁ : G.queries₁ ≤ N₁} {i₀ i₁ : Fin G.pins}
    {ε ε' : ℝ≥0∞} (h : CheckFailsRare D β N₀ N₁ hN₀ hN₁ i₀ i₁ ε) (hε : ε ≤ ε') :
    CheckFailsRare D β N₀ N₁ hN₀ hN₁ i₀ i₁ ε' :=
  fun ℓ z hz => (h ℓ z hz).trans hε

/-- **A check that passes whenever the pruned test does fails at most as often.** If
`Prune.goodCheckPruned` passing implies that the test of the `PublicCheck` passes (`hle`), every
bound `ε` on the failure of the pruned test under `coinLawPins` (`hpruned`) is a bound
`CheckFailsRare`. The pruned test implies `H0'`, so that part of the event costs nothing. -/
theorem CheckFailsRare.of_pruned [chk : PublicCheck S] (D : LayoutS.DataLayout S ι)
    (β : ℕ → F128) (N₀ N₁ : ℕ) (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁)
    (i₀ i₁ : Fin G.pins) {ε : ℝ≥0∞}
    (hle : ∀ κ ℓ, Prune.goodCheckPruned S κ (D.extend ℓ) = true →
      PublicCheck.chk D κ ℓ = true)
    (hpruned : ∀ (ℓ' : Module.Dual F128 (Disclosures.Words F128 G)) (z : Fin G.pins → F128),
      ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ z →
        (coinLawPins β N₀ N₁ hN₀ hN₁ z).toOuterMeasure
          {raw | Prune.goodCheckPruned S (novelCoins β raw) ℓ' = false} ≤ ε) :
    CheckFailsRare D β N₀ N₁ hN₀ hN₁ i₀ i₁ ε := by
  intro ℓ z hz
  refine (prob_mono _ fun raw hraw => ?_).trans (hpruned (D.extend ℓ) z hz)
  cases hck : Prune.goodCheckPruned S (novelCoins β raw) (D.extend ℓ) with
  | false => exact hck
  | true =>
    rcases hraw with hraw | hraw
    · exact absurd (hraw.symm.trans (hle _ _ hck)) Bool.false_ne_true
    · exact absurd (Prune.goodSPruned_of_goodCheckPruned S _ _ hck).1 hraw

/-- **The exact check fails at most as often as the pruned test.** Every bound on the failure
of the pruned test under `coinLawPins` is a bound `CheckFailsRare` for `PublicCheck.exact`. -/
theorem CheckFailsRare.exact_of_pruned (D : LayoutS.DataLayout S ι) (β : ℕ → F128)
    (N₀ N₁ : ℕ) (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins)
    {ε : ℝ≥0∞}
    (hpruned : ∀ (ℓ' : Module.Dual F128 (Disclosures.Words F128 G)) (z : Fin G.pins → F128),
      ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ z →
        (coinLawPins β N₀ N₁ hN₀ hN₁ z).toOuterMeasure
          {raw | Prune.goodCheckPruned S (novelCoins β raw) ℓ' = false} ≤ ε) :
    CheckFailsRare (chk := PublicCheck.exact S) D β N₀ N₁ hN₀ hN₁ i₀ i₁ ε :=
  CheckFailsRare.of_pruned (chk := PublicCheck.exact S) D β N₀ N₁ hN₀ hN₁ i₀ i₁
    (fun κ ℓ h => (PublicCheck.pruned S).chk_le_exact D κ ℓ h) hpruned

/-- **A STATEMENT, PROVED AT THE KEY SWITCH AND OPEN AT THE OTHER PROFILES, assumed by no
theorem unless it is a named hypothesis there. Exact coverage holds for every pattern of opened
positions outside a small event of the field coins.** For every weight functional `ℓ`, all
binding points `z` outside `HeaderBad` and every pair `s` of sets of opened positions outside
`Struct`: over the uniform field coins of the opening, with probability at most `η` the pads
fail to cover the data or `H0'` fails. `H0'` says that the fold challenges and the weight
scalars of level 0, and the scalar of the weights at the switch, are nonzero. With `Struct = ∅`
it says that no pattern of positions breaks coverage.

It is proved for one production geometry, the key switch authorization, with `Struct = ∅` and
`η = 57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128` (`Release.keySwitch_exactCoverageRare`,
`Check/KeySwitchFree.lean`). The proof is for every placement with no block-pad block
(`exactCoverageRare_lanePads`, `Check/LanePads.lean`). The four other profiles have block-pad
blocks, and nothing proves it for them with a small `η` and a small `Struct`: there
`CheckFailsRare.exact_of_pruned` gives the bounds already proved for the pruned test, which
are not small. -/
def ExactCoverageRare (D : LayoutS.DataLayout S ι) (β : ℕ → F128) (N₀ N₁ : ℕ) (i₀ i₁ : Fin G.pins)
    (Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁)) (η : ℝ≥0∞) : Prop :=
  ∀ (ℓ : Module.Dual F128 (ι → F128)) (z : Fin G.pins → F128),
    ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ z → ∀ s, s ∉ Struct →
      (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | ¬ Covers ℓ D.E (P S)
              ((J (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))).prod
                (Lmap (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
                  (D.extend ℓ))) ∨
            ¬ H0' (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))} ≤ η

/-- **From `ExactCoverageRare` to the failure of the exact check.** If `ExactCoverageRare`
holds with `η` outside `Struct`, and the positions are in `Struct` with probability at most
`pS`, the exact check fails or `H0'` fails with probability at most `pS + η` under
`coinLawPins`. -/
theorem ExactCoverageRare.checkFailsRare {D : LayoutS.DataLayout S ι} {β : ℕ → F128}
    {N₀ N₁ : ℕ} (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁) {i₀ i₁ : Fin G.pins}
    {Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁)} {η pS : ℝ≥0∞}
    (h : ExactCoverageRare D β N₀ N₁ i₀ i₁ Struct η)
    (hstruct : (patternLaw N₀ N₁ hN₀ hN₁).toOuterMeasure Struct ≤ pS) :
    CheckFailsRare (chk := PublicCheck.exact S) D β N₀ N₁ hN₀ hN₁ i₀ i₁ (pS + η) := by
  intro ℓ z hz
  refine (coinLawPins_prob_le β N₀ N₁ hN₀ hN₁ z _ Struct fun s hs => ?_).trans
    (add_le_add hstruct le_rfl)
  refine (prob_mono _ fun f hf => ?_).trans (h ℓ z hz s hs)
  rcases hf with hf | hf
  · exact Or.inl fun hc =>
      absurd (hf.symm.trans ((PublicCheck.exact_chk_iff S D _ ℓ).mpr hc)) Bool.false_ne_true
  · exact Or.inr hf

end Rare

/-! ## The check of the hashed prover -/

section Rom

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

variable [chk : PublicCheck S]

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- `Decoder.goodChk` passes exactly when the test passes at the coins that the frame reads and
those coins satisfy `H0`. It is `Decoder.good_eq_checkOf` for a `PublicCheck`. -/
theorem Decoder.goodChk_iff {hd hd' : Hd} {h : Fin G.pins → F128}
    {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)} {oc : Fin G.groups → C} :
    E.goodChk (Why := Why) D hd h (hd', pub, oc) = true ↔
      PublicCheck.chk D (E.frame.coins hd oc) ((replay (Why := Why) P header).query pub) = true ∧
        H0 (E.frame.coins hd oc) := by
  change (PublicCheck.chk D (E.frame.coins hd oc) ((replay (Why := Why) P header).query pub) &&
    !(List.finRange G.groups).any fun i => zeroBad E.rd hd i (oc i)) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', zeroBad_any_eq_false_iff E.pinDir E.pinMid]
  rfl

/-- **The check `Decoder.goodChk` in the game, for coins `δ`-close to the model law.** Under the
hypotheses `hzlaw` and `hdec` of `Decoder.good_fail_close_prob_le` and a bound
`CheckFailsRare` with `ε` (`hrare`), it fails with probability at most
`(pins ^ 2 + 1 + pins · N₀) / 2 ^ 128 + (ε + h0ExtraCount G / 2 ^ 128) + δ`. The term
`h0ExtraCount G / 2 ^ 128` is for a zero among the coins of `H0` outside `H0'`. This is
completeness. -/
theorem Decoder.goodChk_fail_close_chk_prob_le (piv : Fin G.pins → S.PadIdx) (x : Stmt)
    (β : ℕ → F128) (N₀ N₁ : ℕ) (hN₀ : G.queries₀ ≤ N₀) (hN₁ : G.queries₁ ≤ N₁)
    (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) (z : Hd → Fin G.pins → F128)
    (hzlaw : E.laws.header.map (fun hc => z ((replay (Why := Why) P header).header x hc)) =
      uniform (Fin G.pins → F128)) {δ ε : ℝ≥0∞}
    (hdec : ∀ hd, EventClose ((uniform (Fin G.groups → C)).map (E.frame.coins hd))
      ((coinLawPins β N₀ N₁ hN₀ hN₁ (z hd)).map (novelCoins β)) δ)
    (hrare : CheckFailsRare D β N₀ N₁ hN₀ hN₁ i₀ i₁ ε) :
    checkFailProb (replay (Why := Why) P header) E.laws D E.frame piv
        (uniform (Fin G.groups → C)) (E.goodChk (Why := Why) D) x ≤
      ((G.pins * G.pins + 1 + G.pins * N₀ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
        (ε + (h0ExtraCount G : ℝ≥0∞) / 2 ^ 128) + δ := by
  refine check_fail_close_prob_le _ E.laws D E.frame piv _ x β N₀ N₁ hN₀ hN₁ i₀ i₁ hi z hzlaw
    hdec _
    (fun pub => {κ | PublicCheck.chk D κ ((replay (Why := Why) P header).query pub) = false ∨
      ¬ H0 κ})
    (fun hd pins pub oc hg => ?_) fun hd pub hbad => ?_
  · by_contra hc
    rw [Set.mem_ofPred_eq, not_or, Bool.not_eq_false, not_not] at hc
    exact absurd ((E.goodChk_iff D).mpr hc) (by rw [hg]; exact Bool.false_ne_true)
  · -- Split by `H0'`: the test or `H0'` fails, or `H0'` holds and a further coin of `H0` is zero.
    have hsub : {raw : Raw F128 G | novelCoins β raw ∈
          {κ | PublicCheck.chk D κ ((replay (Why := Why) P header).query pub) = false ∨
            ¬ H0 κ}} ⊆
        {raw | PublicCheck.chk D (novelCoins β raw)
            ((replay (Why := Why) P header).query pub) = false ∨ ¬ H0' (novelCoins β raw)} ∪
          {raw | H0' (novelCoins β raw) ∧ ¬ H0 (novelCoins β raw)} := by
      intro raw hraw
      by_cases h0 : H0' (novelCoins β raw)
      · rcases hraw with hraw | hraw
        · exact Or.inl (Or.inl hraw)
        · exact Or.inr ⟨h0, hraw⟩
      · exact Or.inl (Or.inr h0)
    refine (prob_mono _ hsub).trans (prob_union_le_add _ (hrare _ (z hd) hbad) ?_)
    have h := coinLawPins_prob_le β N₀ N₁ hN₀ hN₁ (z hd)
      {raw | H0' (novelCoins β raw) ∧ ¬ H0 (novelCoins β raw)} ∅
      fun s _ => h0_fail_pins_prob_le β (z hd) (posOf β s.1) (posOf β s.2)
    rw [MeasureTheory.measure_empty, zero_add] at h
    exact h.trans (mul_inv_card_F128 _).le

end Rom

end PQZcash.Hinoki.ZK.Recovery

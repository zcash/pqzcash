module

public import PQZcash.Hinoki.ZK.PlainColumnKeys
public import PQZcash.Hinoki.ZK.Check.PlainColumnKey
public import PQZcash.Hinoki.ZK.Check.KeyPlainRom

@[expose] public section

/-!
# `PlainColumnKeys.lean` for the check of a `PublicCheck`

Copies of declarations of `PlainColumnKeys.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafView LeafRank Novel BlockField Fold Peel Level NovelCoins

open scoped ENNReal

attribute [local instance] zmodModule128

section Generic

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- The decoder of the endpoints. -/
local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The layout of the chains of the endpoints. -/
local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
/-- The widths of the first stage. -/
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

/-- The widths of the second stage. -/
local notation "𝔚₂" => stage₂ G K₀

/-- The widths of the third stage. -/
local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
/-- The blocks of the searches of the first stage. -/
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the second stage. -/
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the third stage. -/
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S]

/-- `key_plainLeafLaw` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem key_plainLeafLaw_chk (L : LeafRoom G S) (hh₁ : h₁ ≤ 128)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    KeyPlainLeafLawChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
      stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16)
      (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16) := by
  -- The word of a state, and a column as the map of `columnAt` over the lanes.
  have hrow : ∀ (s : ProverTape (sorts Fp Fq2) (kind p) (schedule p)) (pd : S.PadIdx → F128)
      (j : Fin (2 ^ h₁)),
      wideRows₁ (header := withPointsHeader header G.pins) Why D Src Cm M₀
          (rustCode (Hd := Hd × (Fin G.pins → F128)) (G := G) Novel.beta128 k h₁ h₂ K₀ K₁ hq₀
            hq₁) x w (s, pd) j =
        (lanesC G.lanes₀).map (columnAt Novel.beta128 (bitsPoint Novel.beta128 j)
          (D.E ((game (tableModel P Cm Src M₀)
            (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).data x w s) +
            LayoutS.P S pd)) :=
    fun s pd j => column₀_eq_map_columnAt Novel.beta128 _ (fun j => bitsPoint Novel.beta128 j)
      (rustCode_ev₀ Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁) _ j
  refine ⟨fun j y => ?_, fun i j hij => ?_⟩
  · rw [PMF.toOuterMeasure_map_apply]
    unfold prodLaw
    refine toOuterMeasure_bind_le fun s _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono fun pd hpd => ?_).trans
      (L.leaf_value_prob_le (bitsPoint Novel.beta128 j) (D.E ((game (tableModel P Cm Src M₀)
        (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).data x w s))
        (Function.invFun (fun t : Tab G.lanes₀ F128 => (lanesC G.lanes₀).map t)
          (Function.invFun plainLeafBytes y)))
    change plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins) Why D Src Cm M₀
      _ x w (s, pd) j) = y at hpd
    rw [hrow] at hpd
    change _ = _
    rw [← hpd, Function.leftInverse_invFun plainLeafBytes_injective,
      Function.leftInverse_invFun (map_lanesC_injective G.lanes₀)]
  · rw [PMF.toOuterMeasure_map_apply]
    unfold prodLaw
    refine toOuterMeasure_bind_le fun s _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hxx : bitsPoint Novel.beta128 i ≠ bitsPoint Novel.beta128 j := fun h =>
      hij (bitsPoint_fin_injective Novel.beta128 h₁ linearIndependent_beta128 hh₁ h)
    refine (MeasureTheory.measure_mono fun pd hpd => ?_).trans
      (L.leaf_pair_prob_le hxx (D.E ((game (tableModel P Cm Src M₀)
        (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).data x w s)))
    change plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins) Why D Src Cm M₀
      _ x w (s, pd) i) = plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins)
        Why D Src Cm M₀ _ x w (s, pd) j) at hpd
    rw [hrow, hrow] at hpd
    exact map_lanesC_injective G.lanes₀ (plainLeafBytes_injective hpd)

/-- `key_plainColumnGuess_holds` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem key_plainColumnGuess_holds_chk (L : LeafRoom G S) (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀)
    (hk₀ : (k₀ : ℕ) = 0) (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuessChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb
      stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃
      ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) *
        ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
          ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  have h := key_plainColumnGuess_chk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
      Src
    Cm M₀ Sat (𝔏).plainRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps 𝔍₁ 𝔍₂ 𝔍₃ x w 𝔚₁ 𝔚₂ 𝔚₃
    (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO (rustCode (Hd := Hd × (Fin G.pins → F128)) (G := G) Novel.beta128 k h₁ h₂
        K₀ K₁ hq₀ hq₁) 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w))
    rfl rfl (fun v j hj h => hj ((mem_plainOpened_iff _ _ _ v j).mpr (Or.inl h))) plainLeafBytes
    plainLeafBytes_injective L hh₁ k₀ hk₀ hkw hq rfl rfl rfl
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j)
  rwa [blake2sPlainFoot_merkleLeaf] at h

end Generic

end Recovery

end PQZcash.Hinoki.ZK

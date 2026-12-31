module

public import PQZcash.Hinoki.ZK.KeyPlainRom
public import PQZcash.Hinoki.ZK.Check.RecoveryPlainRom
public import PQZcash.Hinoki.ZK.Check.RecoveryComplete

@[expose] public section

/-!
# `KeyPlainRom.lean` for the check of a `PublicCheck`

Copies of declarations of `KeyPlainRom.lean` with `Decoder.goodChk`, the check of a `PublicCheck`
(`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are the originals
with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb

open scoped ENNReal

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
  {Aux γ : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S]

/-- `keyPlainRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def keyPlainRealGameChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
    (saltBlocks h₂) (plainSaltExpand h₂)
    (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w))
    (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

/-- `keyPlainSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def keyPlainSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSimGame (blake2sPlainLayoutFormat₃ ((𝔏).plainRules.layout h₁ h₂) paths₁ paths₂)
    plainLeafBytes c
    ((uniform _).map (workSimViewChk₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps
      (𝔏).st₂.steps (𝔏).st₃.steps
      (wideSlices (P := P) ℰ Why D
        (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
      (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)) pre post

/-- `KeyPlainLeafLaw` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
def KeyPlainLeafLawChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (δv δp : ℝ≥0∞) : Prop :=
  (∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w).rows₁ ω j) =
          y} ≤ δv) ∧
    ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
      (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w).rows₁ ω i) =
        plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
          paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w).rows₁ ω
            j)} ≤ δp

/-- `KeyPlainColumnGuess` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
def KeyPlainColumnGuessChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) (εg : ℝ≥0∞) : Prop :=
  PlainColumnGuess plainLeafBytes
    (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w))
    (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃)
    (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂))
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j) εg

/-- `key_plain_rom_close_of_columnGuess` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem key_plain_rom_close_of_columnGuess_chk
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLawChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuessChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁ hdrO₂ frame
        (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) := by
  have hN := (key_blocks_le (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁
    hdrO₂ frame (p := p) hO hT).trans hTt
  have hu : UInt64.size = 2 ^ 64 := rfl
  exact recovery_rust_plain_rom_close_of_columnGuess_chk (P := P) R₀.withPoints fq2 Novel.beta128 k
      h₁
    h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO 𝔏
    (keyWorkChains_valid cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hT.good hO hbb hstmt hhead
      hhdr hhdrO₁ hhdrO₂ hframe) Cm M₀ Sat TF (withPoints_hall R₀ hall₀) hq hser hserO hO.width
    𝔍₁ 𝔍₂ 𝔍₃ (by omega) (by omega) (by omega) hw c hleaf.1 hleaf.2 hrow hpre hpost

end Generic

end Recovery

end PQZcash.Hinoki.ZK

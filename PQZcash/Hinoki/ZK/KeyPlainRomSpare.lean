module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPlain

@[expose] public section

/-!
# Zero knowledge at a key opening, with blocks of the game that no coin reads

The transcript of the Rust samples values that are no challenge of the protocol. At the end of
the ring switch it samples 32 bytes, the context that the opening then absorbs
(`crates/hinoki/src/pcs/mod.rs:719-723`, called at `:445`, at the Rust revision `2aba31a01`).
In the games of `KeyPlainRom.lean` every block of the game of a round of the step list is a
coin of the decoder, so such a sample has no place.

Here a round `j` of the step list squeezes `1 + sp j` blocks for a function `sp` (`singles`,
`RustDecoder.lean`): its first block, which the decoder reads as before, and `sp j` *spare
blocks*. A spare block is a block of the game, drawn by the random oracle as the others, that no
coin reads; the transcript hashes it as a squeeze, and the headers of a later transcript may
read it (`gateCut`). The first stage is `stage₁Of G K₀ K₁ (singles k sp nh np)` for
`stage₁ G K₀ K₁ (nh + np)`.

This file restates, for any `sp`, the definitions and the statements of the generic layer at a
key opening for any entries of the first opening: the games and the two inputs of
`KeyPlainRom.lean`, the two inputs proved in `PlainColumnKeys.lean`, and the closed form of
`KeyOpeningRomPlain.lean`. Each declaration names the one it restates. The text of these
declarations was generated from the text of those and is maintained by hand from here on.

With no spare block the first stage is `stage₁` (`stage₁Of_singles_zero`), so a definition of
this file at `fun _ => 0` unfolds to the definition it restates with the widths rewritten by
that equation; this is not stated as a theorem on the games.

Not claimed. Which block of the transcript of the Rust is a spare block: `sp` is a parameter
here. That the prover of the Rust is the prover of these games. Nothing on completeness, on
soundness, or on a concrete hash.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafView LeafRank Novel BlockField Fold Peel Level NovelCoins
open scoped ENNReal

section Games

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

local notation "𝔏" => L

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁Of G K₀ K₁ (singles k sp R₀.withPoints.nh (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
/-- `keyPlainEncRealGameAtChk` with spare blocks: the same definition with the first stage `stage₁Of
G K₀ K₁ (singles k sp …)` for `stage₁`, so that round `j` of the step list squeezes `1 + sp j`
blocks, of which no coin reads the last `sp j` (`singles`). The definition claims nothing. -/
noncomputable def keyPlainSpareRealGameAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
    (saltBlocks h₂) (plainSaltExpand h₂)
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
        paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    (weaveRulesAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGoodAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum
        𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

variable [chk : PublicCheck S] in
/-- `keyPlainEncSimGameAtChk` with spare blocks: the same definition with the first stage `stage₁Of
G K₀ K₁ (singles k sp …)` for `stage₁`, so that round `j` of the step list squeezes `1 + sp j`
blocks, of which no coin reads the last `sp j` (`singles`). Neither a witness, nor a relation, nor
the source of the tables is an argument. The definition claims nothing. -/
noncomputable def keyPlainSpareSimGameAtChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSimGame (blake2sPlainLayoutFormat₃ (((𝔏).plainRulesEnc enc).layout h₁ h₂) paths₁ paths₂)
    plainLeafBytes c
    ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps
      (𝔏).st₂.steps (𝔏).st₃.steps
      (wideSlices (P := P) ℰ Why D
        (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
      due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)) pre post

variable [chk : PublicCheck S] in
/-- `KeyPlainEncLeafLawAtChk` with spare blocks: the same definition with the first stage `stage₁Of
G K₀ K₁ (singles k sp …)` for `stage₁`, so that round `j` of the step list squeezes `1 + sp j`
blocks, of which no coin reads the last `sp j` (`singles`). The definition claims nothing. -/
def KeyPlainSpareLeafLawAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (δv δp : ℝ≥0∞) : Prop :=
  (∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc
          enc)
          paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
            w).rows₁ ω j) =
          y} ≤ δv) ∧
    ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
      (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc
          enc)
          paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
            w).rows₁ ω i) =
        plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
            paths₁
          paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
              w).rows₁ ω
            j)} ≤ δp

variable [chk : PublicCheck S] in
/-- `KeyPlainEncColumnGuessAtChk` with spare blocks: the same definition with the first stage
`stage₁Of G K₀ K₁ (singles k sp …)` for `stage₁`, so that round `j` of the step list squeezes `1 +
sp j` blocks, of which no coin reads the last `sp j` (`singles`). The definition claims nothing. -/
def KeyPlainSpareColumnGuessAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) (εg : ℝ≥0∞) : Prop :=
  PlainColumnGuess plainLeafBytes
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
        paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    (weaveRulesAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃)
    (workGoodAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum
        𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂))
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j) εg

/-- `keyPlainBoundAt` with spare blocks: the same formula at the numbers of squeezes of the first
stage `stage₁Of G K₀ K₁ (singles k sp …)`. -/
noncomputable def keyPlainBoundAtSpare (c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (δv δp εg : ℝ≥0∞) :
    ℝ≥0∞ :=
  blake2sPlainSeedBound h₂ c q₁ q₃ +
    blake2sPlainBound h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) c q₁ q₃ 0 δv δp εg

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge at a key opening with the first tree without salts, given the two inputs that
are left, with spare blocks.** The statement of `key_plainEnc_rom_close_of_columnGuessAt_chk` for
the games, the two inputs and the bound with the spare blocks `sp`: `keyPlainSpareRealGameAtChk` and
`keyPlainSpareSimGameAtChk` are within `keyPlainBoundAtSpare`, given `KeyPlainSpareLeafLawAtChk` and
`KeyPlainSpareColumnGuessAtChk`. It is `recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk_of`
with the header of a key opening, at the widths `singles` (`singles_singles`).

The hypotheses are those of that statement, with the squeezes of this first stage in `hN₁`. Not
claimed: that the prover of the Rust is this prover; which block of the transcript of the Rust is a
spare block; anything about the probability that an attempt passes. -/
theorem key_plainSpare_rom_close_of_columnGuessAt_chk (hL : L.Valid)
    (hD₁ : DueLaws L.st₁.steps due₁) (hD₂ : DueLaws L.st₂.steps due₂)
    (hD₃ : DueLaws L.st₃.steps due₃)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hN₁ : (𝔚₁).sum + 𝔍₁ ≤ 2 ^ 64) (hN₂ : (𝔚₂).sum + 𝔍₂ ≤ 2 ^ 64)
    (hN₃ : (𝔚₃).sum + 𝔍₃ ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainSpareLeafLawAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
        serO
        Src
      cnt dec L due₁ due₂ due₃ Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainSpareColumnGuessAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
        ser
        serO Src
      cnt dec L due₁ due₂ due₃ Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainSpareRealGameAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          Src
          cnt dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre post)
      (keyPlainSpareSimGameAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          cnt dec
          L
        due₁ due₂ due₃ x c pre post)
      (keyPlainBoundAtSpare sp R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec L (Fp := Fp) (p := p) c q₁ q₃ δv δp
        εg) := by
  have hu : UInt64.size = 2 ^ 64 := rfl
  exact recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk_of enc henc (P := P) R₀.withPoints
      Novel.beta128 k
    h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO cnt dec L hL due₁ due₂ due₃ hD₁ hD₂ hD₃
    Cm M₀ Sat TF (withPoints_hall R₀ hall₀) hq hser hserO hk
    (singles_singles (NeZero.one_le (n := k)) sp R₀.withPoints.nh _) 𝔍₁ 𝔍₂ 𝔍₃ (by omega) (by omega)
    (by omega) hw c hleaf.1 hleaf.2 hrow hpre hpost

end Games

section Inputs

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

/-- The decoder, for any codes. -/
local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

/-- The layout of the chains. -/
local notation "𝔏" => L

set_option quotPrecheck false in
/-- The widths of the first stage, with the spare blocks `sp`. -/
local notation "𝔚₁" => stage₁Of G K₀ K₁ (singles k sp R₀.withPoints.nh (ℰ).np)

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

variable [chk : PublicCheck S] in
/-- **The leaf inputs of the plain columns are spread at a key opening, with spare blocks.**
`KeyPlainSpareLeafLawAtChk` with `δv = δp = |F128| ^ -16`: the statement and the proof of
`key_plainEncLeafLawAt_chk`. The columns of the first tree are the encoding of the committed word,
which does not depend on the squeezes. Conditional on `Lr` and `hh₁`. -/
theorem key_plainSpareLeafLawAt_chk (Lr : LeafRoom G S) (hh₁ : h₁ ≤ 128)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    KeyPlainSpareLeafLawAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        cnt
        dec L
      due₁ due₂ due₃ Cm M₀ Sat x w (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16)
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
      (Lr.leaf_value_prob_le (bitsPoint Novel.beta128 j) (D.E ((game (tableModel P Cm Src M₀)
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
      (Lr.leaf_pair_prob_le hxx (D.E ((game (tableModel P Cm Src M₀)
        (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).data x w s)))
    change plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins) Why D Src Cm M₀
      _ x w (s, pd) i) = plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins)
        Why D Src Cm M₀ _ x w (s, pd) j) at hpd
    rw [hrow, hrow] at hpd
    exact map_lanesC_injective G.lanes₀ (plainLeafBytes_injective hpd)

variable [chk : PublicCheck S] in
/-- **A closed plain column is hard to guess from the view at a key opening, with spare blocks.**
`KeyPlainSpareColumnGuessAtChk` at every budget `q₁`, `q₃` of the observer, with the number of
`key_plainEncColumnGuessAt_holds_chk`, which does not depend on the spare blocks: the hit coins are
still distinct blocks of the game (`hitCoins_regroup_uniform_of`). It is
`key_plainColumnGuessAt_chk_of` at the widths `singles`. Conditional on the hypotheses of
`key_plainEncColumnGuessAt_holds_chk`. -/
theorem key_plainSpareColumnGuessAt_holds_chk (hD₁ : DueLaws L.st₁.steps due₁)
    (hD₂ : DueLaws L.st₂.steps due₂) (hD₃ : DueLaws L.st₃.steps due₃) (Lr : LeafRoom G S)
    (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainSpareColumnGuessAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src
        cnt dec
      L due₁ due₂ due₃ Cm M₀ Sat x w q₁ q₃
      ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) *
        ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
          ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  have h := key_plainColumnGuessAt_chk_of R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
    Src Cm M₀ Sat ((𝔏).plainRulesEnc enc) (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps 𝔍₁ 𝔍₂ 𝔍₃ x w 𝔚₁
        𝔚₂ 𝔚₃
    cnt dec due₁ due₂ due₃ hD₁ hD₂ hD₃
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
        paths₁
      paths₂ ser serO (rustCode (Hd := Hd × (Fin G.pins → F128)) (G := G) Novel.beta128 k h₁ h₂
        K₀ K₁ hq₀ hq₁) 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    rfl rfl (fun v j hj h => hj ((mem_plainOpened_iff _ _ _ v j).mpr (Or.inl h))) plainLeafBytes
    plainLeafBytes_injective Lr hh₁ k₀ hk₀ hkw hq
    (singles_singles (NeZero.one_le (n := k)) sp R₀.withPoints.nh _) rfl rfl rfl
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j)
  rwa [blake2sPlainFoot_merkleLeaf] at h

end Inputs

section Security

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

/-- The decoder, for any codes. -/
local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

/-- The layout of the chains. -/
local notation "𝔏" => L

set_option quotPrecheck false in
/-- The widths of the squeezes of the first stage, with the spare blocks `sp`. -/
local notation "𝔚₁" => stage₁Of G K₀ K₁ (singles k sp R₀.withPoints.nh (ℰ).np)

/-- The widths of the squeezes of the second stage. -/
local notation "𝔚₂" => stage₂ G K₀

/-- The widths of the squeezes of the third stage. -/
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

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge of the designed prover in the random-oracle model at a key opening, with spare
blocks.** The statement of `key_enc_rom_successOnlyAt_chk_finite_security` for the games
`keyPlainSpareRealGameAtChk` and `keyPlainSpareSimGameAtChk`: every event has probabilities that
differ by at most `c * X * (A + 8 * Tt) / 2 ^ 256`, with `X = Q₁ + Q₃ + c * (Tt + M)`. The formula
is the same; `Tt` bounds the blocks of an attempt (`hN`), which now count the spare blocks. A spare
block adds no term: it is a uniform block of the game that no coin reads.

The hypotheses are those of that statement. Not claimed: that the prover of the Rust is this prover;
which block of the transcript of the Rust is a spare block; anything about the probability that an
attempt passes.

A reader may conclude only what the statement named above gives, for games with spare blocks:
success-only zero knowledge of the designed prover of these games, with the check of a
`PublicCheck`. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem key_spare_rom_successOnlyAt_chk_finite_security (hL : L.Valid)
    (hD₁ : DueLaws L.st₁.steps due₁) (hD₂ : DueLaws L.st₂.steps due₂)
    (hD₃ : DueLaws L.st₃.steps due₃)
    (Lr : LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {Tt : ℕ}
    (hN : (𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainSpareRealGameAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          Src
          cnt dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre post)
      (keyPlainSpareSimGameAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          cnt dec
          L
        due₁ due₂ due₃ x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have key := key_plainSpare_rom_close_of_columnGuessAt_chk sp enc henc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁
      Why D
      piv paths₁
    paths₂ ser serO Src cnt dec L due₁ due₂ due₃ hL hD₁ hD₂ hD₃ Cm M₀ Sat TF hall₀ hq hser hserO
    hkw (by omega) (by omega) (by omega) hw c
    (key_plainSpareLeafLawAt_chk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src cnt dec L
      due₁ due₂ due₃ Lr h128 Cm M₀ Sat x w)
    (key_plainSpareColumnGuessAt_holds_chk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
        ser serO
      Src cnt dec L due₁ due₂ due₃ hD₁ hD₂ hD₃ Lr h128 k₀ hk₀ hkw hq Cm M₀ Sat x w q₁ q₃) hpre
    hpost
  refine key.mono ?_
  unfold keyPlainBoundAtSpare
  exact plain_key_error_bound_le h128 hg hN hh₁ hh₂ hM hA c Q₁ Q₃ q₁ q₃ hQ₁ hQ₃ hX

end Security

end Recovery

end PQZcash.Hinoki.ZK

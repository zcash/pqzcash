module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPlain
public import PQZcash.Hinoki.ZK.Check.PlainColumnKeys

@[expose] public section

/-!
# `KeyOpeningRomPlain.lean` for the check of a `PublicCheck`

Copies of declarations of `KeyOpeningRomPlain.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank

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

/-- The decoder of the endpoints. -/
local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The layout of the chains of the endpoints. -/
local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
/-- The widths of the squeezes of the first stage. -/
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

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

variable [chk : PublicCheck S]

/-- `key_rom_successOnly_finite_security` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem key_rom_successOnly_chk_finite_security
    (L : LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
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
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hN := (key_blocks_le (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁
    hdrO₂ frame (p := p) hO hT).trans hTt
  have key := key_plain_rom_close_of_columnGuess_chk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
    paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ hq hser hserO
    hO hT hbb hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c
    (key_plainLeafLaw_chk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
      stmt head hdr hdrO₁ hdrO₂ frame L h128 Cm M₀ Sat x w)
    (key_plainColumnGuess_holds_chk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame L h128 k₀ hk₀ hkw hq Cm M₀ Sat x w q₁ q₃) hpre hpost
  refine key.mono ?_
  unfold keyPlainBound
  exact plain_key_error_bound_le h128 hg hN hh₁ hh₂ hM hA c Q₁ Q₃ q₁ q₃ hQ₁ hQ₃ hX

end Generic

section Sizes

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

section JoinSplit2

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128))

variable [chk : PublicCheck joinSplit2S]

/-- `joinSplit2RealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def joinSplit2RealGameChk
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGameChk R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T
    128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- `joinSplit2SimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def joinSplit2SimGameChk
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGameChk R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO T 128
    joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- `joinSplit2_rom_successOnly_finite_security` for the check of a `PublicCheck`: the same
statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem joinSplit2_rom_successOnly_chk_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 joinSplit2Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (joinSplit2RealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.joinSplit2.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      119 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222 := by
    have h2 : Geometry.joinSplit2.pins = 2 := rfl
    omega
  exact key_rom_successOnly_chk_finite_security R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 joinSplit2Bits stmt head hdr
    hdrO₁ hdrO₂ frame joinSplit2_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (joinSplit2_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀ (by decide)
    hser hserO joinSplit2_openSized hT
    (fun i => (joinSplit2Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- `joinSplit2_rom_numeric_successOnly_finite_security_of_le` for the check of a `PublicCheck`: the
same statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2RealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 joinSplit2Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222) ≤ 130811017 := by
    refine ((keyBlocks_mono 18 128 joinSplit2Bits hcb hnc le_rfl).trans_eq
      (joinSplit2_keyBlocks _)).trans ?_
    omega
  exact (joinSplit2_rom_successOnly_chk_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

end JoinSplit2

section KeySwitch

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))

variable [chk : PublicCheck keySwitchS]

/-- `keySwitchRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def keySwitchRealGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGameChk R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- `keySwitchSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def keySwitchSimGameChk (hwords : dataWords p P.witnessWords ≤ 3712) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGameChk R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- `keySwitch_rom_successOnly_finite_security` for the check of a `PublicCheck`: the same statement
and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem keySwitch_rom_successOnly_chk_finite_security
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 15) ≤ 2 ^ 242) :
    EventClose
      (keySwitchRealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          hwords x
        c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 15)) * (2 ^ 18 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.keySwitch.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 130 +
      203 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370 := by
    have h2 : Geometry.keySwitch.pins = 2 := rfl
    omega
  exact key_rom_successOnly_chk_finite_security R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchBits stmt head hdr hdrO₁
    hdrO₂ frame keySwitch_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (keySwitch_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀ (by decide) hser
    hserO keySwitch_openSized hT
    (fun i => (keySwitchBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 13) (M := 2 ^ 15) (A := 2 ^ 18) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- `keySwitch_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`: the same
statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem keySwitch_rom_numeric_successOnly_chk_finite_security
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchRealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          hwords x
        c pre post)
      (1 / 2 ^ 152) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370) ≤ 33097210 := by
    refine ((keyBlocks_mono 18 128 keySwitchBits hcb hnc le_rfl).trans_eq
      (keySwitch_keyBlocks _)).trans ?_
    omega
  exact (keySwitch_rom_successOnly_chk_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 104) (by norm_num) (by norm_num))

end KeySwitch

end Sizes

end Recovery

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPallas
public import PQZcash.Hinoki.ZK.Check.KeyOpeningRomPlain

@[expose] public section

/-!
# `KeyOpeningRomPallas.lean` for the check of a `PublicCheck`

Copies of declarations of `KeyOpeningRomPallas.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune

open scoped ENNReal

section Sizes

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {header : Stmt → HC → Hd}

section JoinSplit2

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins →
        F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck joinSplit2S]

/-- `joinSplit2PallasRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def joinSplit2PallasRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2RealGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
      𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- `joinSplit2PallasSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def joinSplit2PallasSimGameChk (hblocks : (dataWords p words + 127) / 128 = 242) (x :
    Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2SimGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hblocks x
    c pre post

/-- `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` for the check of a
`PublicCheck`: the same statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le_chk
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 242)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2PallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit2PallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk (P := 𝒫) fq2 Why T stmt head hdr
      hdrO₁
    hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- `joinSplit2_pallas_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`:
the same statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem joinSplit2_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 30916)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 40)
    (hcb : cbits.length = 357)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2PallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (congrArg (fun n => (n + 127) / 128) hdata) x w c pre
          post)
      (joinSplit2PallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le_chk R₀ fq2 Why Ad words packingLog
    coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128)
      hdata) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    hcb.le le_rfl hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost
    hQ₁ hQ₃

end JoinSplit2

section KeySwitch

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck keySwitchS]

/-- `keySwitchPallasRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def keySwitchPallasRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hwords : dataWords p words ≤ 3712) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchRealGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
      𝒮
    hwords (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- `keySwitchPallasSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def keySwitchPallasSimGameChk (hwords : dataWords p words ≤ 3712) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchSimGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hwords x c pre post

/-- `keySwitch_pallas_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`: the
same statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem keySwitch_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hwords : dataWords p words ≤ 3712)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchPallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c pre post)
      (keySwitchPallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hwords x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_rom_numeric_successOnly_chk_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO 𝒮 hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- `keySwitchKey_pallas_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`:
the same statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem keySwitchKey_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 3692)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 34)
    (hcb : cbits.length = 300)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchPallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data
          C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (hdata.trans_le (by norm_num)) x w c pre post)
      (keySwitchPallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (hdata.trans_le (by norm_num)) x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_pallas_rom_numeric_successOnly_chk_finite_security R₀ fq2 Why Ad words packingLog coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (hdata.trans_le (by norm_num)) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    (hcb.trans_le (by norm_num)) (by norm_num) hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre
    hpost hQ₁ hQ₃

end KeySwitch

end Sizes

end Recovery

end PQZcash.Hinoki.ZK

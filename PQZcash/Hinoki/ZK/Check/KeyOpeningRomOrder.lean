module

public import PQZcash.Hinoki.ZK.KeyOpeningRomOrder
public import PQZcash.Hinoki.ZK.Check.KeyOpeningRomPallasComplete

@[expose] public section

/-!
# `KeyOpeningRomOrder.lean` for the check of a `PublicCheck`

Copies of the IronwoodJoinSplit-with-two-inputs section of `KeyOpeningRomOrder.lean` with
`Decoder.goodChk`, the check of a `PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`.
The hiding statement and the proofs are the originals with the new names. The statement of
completeness takes a bound `CheckFailsRare` on the test (`Check/GoodProbAssembled.lean`) where the
original uses the bound proved for the pruned check. Each docstring names its original.

The other keys of `KeyOpeningRomOrder.lean` are not copied; the release theorems of `Check/` are
for JoinSplit2 and the key switch only, and at the key switch the Rust's order is the order of the
draws (`keySwitchKey_rustOrder`).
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

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
  (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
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
  (PadAddresses.pallasAt Ad O p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins →
        F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g fq2Quadratic active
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

section Chk

variable [chk : PublicCheck joinSplit2S]

/-- `joinSplit2PallasOrderRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place
of `Decoder.good`. -/
noncomputable def joinSplit2PallasOrderRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2RealGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    𝒮 hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- `joinSplit2PallasOrderSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place
of `Decoder.good`. -/
noncomputable def joinSplit2PallasOrderSimGameChk
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2SimGameChk (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
    hblocks x c pre post

/-- `joinSplit2_order_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`:
the same statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem joinSplit2_order_rom_numeric_successOnly_chk_finite_security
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
      (joinSplit2PallasOrderRealGameChk R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (joinSplit2PallasOrderSimGameChk R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk (P := 𝒫) fq2 Why T stmt head hdr
    hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at IronwoodJoinSplit with two inputs for every order of the
pad words and the check of a `PublicCheck`, from a bound on the test.** Under `hrare`, which is
`CheckFailsRare` with `pS` plus the terms of the field coins, in `joinSplit2PallasOrderRealGameChk`
the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The other hypotheses are those of
`joinSplit2_order_rom_exhaustion_tier2_prob_le`, which is the case of the pruned check with
`pS = 100 / 10 ^ 6`. This is not hiding. -/
theorem joinSplit2_order_rom_exhaustion_chk_prob_le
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
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (joinSplit2Layout p words hblocks) Novel.beta128
      (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le joinSplit2_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128))))
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2PallasOrderRealGameChk R₀ fq2 Why Ad O words packingLog coord basis dual rho g
      active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_rom_exhaustion_chk_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hrare q
    hK hlo hhi hc hpre hQ₁

/-- `joinSplit2PallasOrderRealGame_draws` for the check of a `PublicCheck`: at the order of the
draws the real game is `joinSplit2PallasRealGameChk`. -/
theorem joinSplit2PallasOrderRealGameChk_draws (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 242) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasOrderRealGameChk R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
        dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post =
      joinSplit2PallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

/-- `joinSplit2PallasOrderSimGame_draws` for the check of a `PublicCheck`: at the order of the
draws the simulated game is `joinSplit2PallasSimGameChk`. -/
theorem joinSplit2PallasOrderSimGameChk_draws (hblocks : (dataWords p words + 127) / 128 = 242)
    (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2PallasOrderSimGameChk R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord basis
        dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post =
      joinSplit2PallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post :=
  rfl

end Chk

end JoinSplit2

end Sizes

end Recovery

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.KeyOpeningRomOrder
public import PQZcash.Hinoki.ZK.KeySwitchValidity.RomPallas

@[expose] public section

/-!
# The games at the opening of the key switch validity, for any order of the Pallas pad words

`KeyOpeningRomOrder.lean` states the theorems of `KeyOpeningRomPallas.lean` with the order of
the pad words of the Pallas reduction as a parameter, at four keys of `KeyOpening.lean`. This
file states them at the opening of the key switch validity (`KeySwitchValidity/Opening.lean`),
with the same numbers as `KeySwitchValidity/RomPallas.lean`: `1 / 2 ^ 149` and
`(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. No proof of a general theorem is repeated.

The statements hold for every order, so they say nothing on which order the Rust has: that is
`rustOrder` in `PallasOrder.lean`, a reading. The profile `p` is a parameter; the hypotheses
are those of `KeySwitchValidity/RomPallas.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder

open scoped ENNReal

section Sizes

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {header : Stmt → HC → Hd}

section KeySwitchValidity

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
  (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallasAt Ad O p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitchValidity.pins
          →
        F128))
        (Fin Geometry.keySwitchValidity.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitchValidity.pins →
        F128))
      (Fin Geometry.keySwitchValidity.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128
      →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game at the key switch validity for the order `O` of the pad words.**
`keySwitchValidityRealGame` for the prover built at pad addresses with the order `O`
(`PadAddresses.pallasCompiledAt`, `pallasSourceAt`, and the rows of `Pallas.bridge`).
`keySwitchValidityPallasRealGame` is the case `PadOrder.draws`. -/
noncomputable def keySwitchValidityPallasOrderRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 255) / 256 = 451) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchValidityRealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO 𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at the key switch validity for the order `O` of the pad words.**
`keySwitchValiditySimGame` for the compiled relation `PadAddresses.pallasCompiledAt`. Neither a
witness nor the relation `Satisfies` is an argument. The order is public: it is in the addresses and
in the order of the terms of the Pallas congruence, so in the order of their leaves in the trees of
its three fingerprints. The real game `keySwitchValidityPallasOrderRealGame` has the same compiled
relation, so the same leaves in the same order. -/
noncomputable def keySwitchValidityPallasOrderSimGame (hblocks : (dataWords p words + 255) / 256 =
    451) (x
    : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchValiditySimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO
    hblocks x
    c pre post

/-- **Zero knowledge at the key switch validity for every order of the pad words: the
real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts, `2 ^ 64`
queries to each oracle before and after the proof, at most `395` searches of the compact proof and
`44` of the circuit transcript, and at most `2 ^ 16` samples of the header reading and the step
list.

This is statement 3 of three. It is
`keySwitchValidity_pallas_rom_numeric_successOnly_finite_security_of_le` with the order `O` as a
parameter: the hypotheses are the same, word for word, and the number is the same. The facts on the
compiled circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki, and `hT` is
a hypothesis. -/
theorem keySwitchValidity_order_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 255) / 256 = 451)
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
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
    (hcb : cbits.length ≤ 395) (hnc : nc ≤ 44)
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
      (keySwitchValidityPallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
          active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (keySwitchValidityPallasOrderSimGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
          active
        data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  keySwitchValidity_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr
      hdrO₁
    hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the key switch validity for every order of the pad
words**: in the real game `keySwitchValidityPallasOrderRealGame` the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most `(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149`,
with no hypothesis on the positions.

This is statement 2 of three; it is not hiding. It is
`keySwitchValidity_pallas_rom_exhaustion_tier2_prob_le` with the order `O` as a parameter and the
same hypotheses. -/
theorem keySwitchValidity_order_rom_exhaustion_tier2_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 255) / 256 = 451)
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
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
    (hcb : cbits.length ≤ 395) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchValidityPallasOrderRealGame R₀ fq2 Why Ad O words packingLog coord basis dual rho g
        active
      data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (183 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  keySwitchValidity_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
      R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallasAt_tableFacts_of_data Ad O words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- At the order of the draws the real game is `keySwitchValidityPallasRealGame`. -/
theorem keySwitchValidityPallasOrderRealGame_draws (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 255) / 256 = 451) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchValidityPallasOrderRealGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord
        basis dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post =
      keySwitchValidityPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post :=
  rfl

/-- At the order of the draws the simulated game is `keySwitchValidityPallasSimGame`. -/
theorem keySwitchValidityPallasOrderSimGame_draws (hblocks : (dataWords p words + 255) / 256 = 451)
    (x :
    Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchValidityPallasOrderSimGame R₀ fq2 Why Ad (PadOrder.draws _) words packingLog coord
        basis
        dual
        rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post =
      keySwitchValidityPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO T stmt head hdr hdrO₁ hdrO₂ frame hblocks x c pre post :=
  rfl

end KeySwitchValidity

end Sizes

end Recovery

end PQZcash.Hinoki.ZK

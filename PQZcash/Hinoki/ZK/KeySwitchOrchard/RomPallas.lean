module

public import PQZcash.Hinoki.ZK.KeySwitchOrchard.RomComplete
public import PQZcash.Hinoki.ZK.KeyOpeningRomPallas

@[expose] public section

/-!
# The games at the opening of the Orchard key switch, from facts on the compiled circuit

`KeyOpeningRomPallas.lean` builds the prover of the games at pad addresses and proves the
hypothesis `TF` of the statements of `KeyOpeningRomPlain.lean` from facts on a compiled circuit
(`pallas_tableFacts_of_data`), for any opening of a key, and states the result at the five keys
of `KeyOpening.lean`. This file states it at the opening of the Orchard key switch
(`KeySwitchOrchard/Opening.lean`): the two games, the distance `1 / 2 ^ 149`, and the retry
bound `(44 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. No proof of a general theorem is repeated.

## What stays a hypothesis

The profile `p` is a parameter, with its integers `N : KeyNumbers …`;
`KeySwitchOrchard/Profile.lean` has the measured profile of this key and proves `N` for it. The
facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel` and the facts on the limbs are
hypotheses, proved for no circuit of Hinoki. `hT`, the sizes of the sites of the step list, is a
hypothesis. So are the header reading, the encodings, the budgets of the observer, and for
completeness the base field and the bounds `hsp`, `hsf`, `hcbits`.

## What is not shown

What `KeyOpeningRomPallas.lean` does not show, and: that the geometry of this opening is the one
of the Rust (it is a literal copied from a key probe; there is no trace capture of this key).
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


section KeySwitchOrchard

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchOrchard) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitchOrchard.pins →
        F128))
        (Fin Geometry.keySwitchOrchard.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitchOrchard.pins →
        F128))
      (Fin Geometry.keySwitchOrchard.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchOrchard.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128
      →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game at the Orchard key switch, for the prover built at pad addresses.**
`keySwitchOrchardRealGame` (`KeyOpeningRomPlain.lean`) for the compiled relation, the source of the
tables, the committed rows and the prover model of the model of the Pallas side at the addresses
`Ad` (`PadAddresses.pallasCompiled`, `pallasSource`, and the rows of `Pallas.bridge`). The profile
`p`, the addresses, the limbs, the gate and the circuit are parameters. -/
noncomputable def keySwitchOrchardPallasRealGame (Satisfies : Stmt → Wit → Prop)
    (hblocks : (dataWords p words + 127) / 128 = 979) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchOrchardRealGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO 𝒮
    hblocks
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game at the Orchard key switch, for the prover built at pad addresses.**
`keySwitchOrchardSimGame` for the compiled relation `PadAddresses.pallasCompiled`. Neither a witness
nor the relation `Satisfies` is an argument. -/
noncomputable def keySwitchOrchardPallasSimGame (hblocks : (dataWords p words + 127) / 128 = 979) (x
    :
    Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchOrchardSimGame (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO
    hblocks x
    c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at the Orchard key switch,
from facts on the compiled circuit.** `keySwitchOrchard_rom_successOnly_finite_security` for the
prover built at pad addresses, with its hypothesis `TF` proved (`pallas_tableFacts_of_data`): the
games `keySwitchOrchardPallasRealGame` and `keySwitchOrchardPallasSimGame` give every event
probabilities that differ by at most `c * X * (2 ^ 23 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 21)`, for any bound `Tt` on the blocks of one attempt (`hTt`).

This is statement 3 of three. It is not hiding given the check and not completeness.

The hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers
`N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`,
`hwidth`, `hlen`, `hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`,
which are proved for no circuit of Hinoki. **The profile `p` is a parameter**:
`KeySwitchOrchard/Profile.lean` has the measured profile of this key and proves `N` for it. `hT`,
the sizes of the sites of the step list, is a hypothesis, and the sites are not a site-by-site
reading of the Rust. The other hypotheses, the scope, the revisions of the numbers and what is not
shown are those of `keySwitchOrchard_rom_successOnly_finite_security`. -/
theorem keySwitchOrchard_pallas_rom_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 979)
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
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchOrchardBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 231) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 21) ≤ 2 ^ 236) :
    EventClose
      (keySwitchOrchardPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
          data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (keySwitchOrchardPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
          data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 21)) * (2 ^ 23 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  keySwitchOrchard_rom_successOnly_finite_security (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂
      frame R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁
    hQ₃ hX

/-- **The number at the Orchard key switch, from facts on the compiled circuit: the distance is at
most `1 / 2 ^ 149`** for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle before and after
the proof, at most `395` searches of the compact proof and `44` of the circuit transcript, and at
most `2 ^ 16` samples of the header reading and the step list.
`keySwitchOrchard_rom_numeric_successOnly_finite_security_of_le` for the prover built at pad
addresses, with its hypothesis `TF` proved.

This is statement 3 of three. The hypotheses on the key and on the circuit are those of
`pallas_tableFacts_of_data`: the integers `N`, `hpk`, `hpacking`, `hend`, `hm` and the trace-dual
basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`; and the facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved for no circuit of Hinoki. **The profile
`p` is a parameter**: `KeySwitchOrchard/Profile.lean` has the measured profile of this key and
proves `N` for it. `hT` is a hypothesis. The scope, the revisions of the numbers and what is not
shown are those of `keySwitchOrchard_rom_numeric_successOnly_finite_security_of_le`. -/
theorem keySwitchOrchard_pallas_rom_numeric_successOnly_finite_security_of_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 979)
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
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
      (keySwitchOrchardPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
          data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre post)
      (keySwitchOrchardPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
          data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame hblocks x c pre post)
      (1 / 2 ^ 149) :=
  keySwitchOrchard_rom_numeric_successOnly_finite_security_of_le (P := 𝒫) fq2 Why T stmt head hdr
      hdrO₁
    hdrO₂ frame
    R₀ paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **The Orchard key switch, from facts on the compiled circuit: at most `1 / 2 ^ 149`.**
`keySwitchOrchard_pallas_rom_numeric_successOnly_finite_security_of_le` for `125201` committed
words, which fill the `979` blocks of the opening, `395` searches of the compact proof and `44` of
the circuit transcript: the sizes of this key at common `a71b2fe4` (`KeySizes.keySwitchOrchard`).
The statement fixes these sizes and **not a profile or a circuit**: `p`, `N` and the facts `hshape`,
`hread`, `hcirc`, `hrel` on the compiled circuit are parameters and hypotheses, as in
`pallas_tableFacts_of_data`. The measured profile of this key in `KeySwitchOrchard/Profile.lean` has
these sizes, and `KeySwitchOrchard/ProfileRom.lean` states this theorem at it. -/
theorem keySwitchOrchard_pallas_rom_numeric_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hdata : dataWords p words = 125201)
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
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 44)
    (hcb : cbits.length = 395)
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
      (keySwitchOrchardPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
          data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies (congrArg (fun n => (n + 127) / 128) hdata) x w c pre
          post)
      (keySwitchOrchardPallasSimGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
          data C
        limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
        head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  keySwitchOrchard_pallas_rom_numeric_successOnly_finite_security_of_le R₀ fq2 Why Ad words
      packingLog
    coord
    basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ frame (congrArg (fun n => (n + 127) / 128)
      hdata) N D hpk
    hpacking hend hm hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    hcb.le le_rfl hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost
    hQ₁ hQ₃

/-- **Completeness of the retry policy of the hashed prover at the Orchard key switch, from facts on
the compiled circuit, with no hypothesis on the positions.**
`keySwitchOrchard_rom_exhaustion_tier2_prob_le` for the prover built at pad addresses, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`): in the real game
`keySwitchOrchardPallasRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(44 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeySwitchOrchard/Profile.lean` has
the measured profile of this key and proves `N` for it. `hT`, `hsp`, `hsf`, `hcbits` and the base
field (`hK`, `hlo`, `hhi`) are hypotheses as in `keySwitchOrchard_rom_exhaustion_tier2_prob_le`. For
the 9 bits of `hcbits` see `KeyOpeningRomComplete.lean`, "The 9 bits of a search". -/
theorem keySwitchOrchard_pallas_rom_exhaustion_tier2_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 979)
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
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
    (keySwitchOrchardPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (44 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  keySwitchOrchard_rom_exhaustion_tier2_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
      R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at the Orchard key switch,
from facts on the compiled circuit, under `CoinFreeIndepPruned`.**
`keySwitchOrchard_rom_exhaustion_indep_prob_le` for the prover built at pad addresses, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`): in the real game
`keySwitchOrchardPallasRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(14 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.

`hindep` is a hypothesis. It is not proved at any size, no numerical evidence was collected at this
size, and the count of blocks `5` is taken over from `2 ^ 15` words without a check. If `hindep` is
false this theorem says nothing.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model, for the pruned check and the reject of a zero coin. It is not hiding. The hypotheses
on the key and on the circuit are those of `pallas_tableFacts_of_data`: the integers `N`, `hpk`,
`hpacking`, `hend`, `hm` and the trace-dual basis `D`; the limbs `hslot`, `hpos`, `hwidth`, `hlen`,
`hlimb`; and the facts on the compiled circuit `hshape`, `hread`, `hcirc`, `hrel`, which are proved
for no circuit of Hinoki. **The profile `p` is a parameter**: `KeySwitchOrchard/Profile.lean` has
the measured profile of this key and proves `N` for it. `hT`, `hsp`, `hsf`, `hcbits` and the base
field (`hK`, `hlo`, `hhi`) are hypotheses as in `keySwitchOrchard_rom_exhaustion_indep_prob_le`. For
the 9 bits of `hcbits` see `KeyOpeningRomComplete.lean`, "The 9 bits of a search". -/
theorem keySwitchOrchard_pallas_rom_exhaustion_indep_prob_le
    {Satisfies : Stmt → Wit → Prop} (hblocks : (dataWords p words + 127) / 128 = 979)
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
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
    (hindep : CoinFreeIndepPruned Novel.beta128 keySwitchOrchardS (2 ^ 19) (2 ^ 18) 5)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchOrchardPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active
        data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hblocks x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (14 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  keySwitchOrchard_rom_exhaustion_indep_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
      R₀
    paths₁ paths₂ ser serO 𝒮 hblocks _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hindep q
      hK hlo hhi hc hpre hQ₁

end KeySwitchOrchard

end Sizes

end Recovery

end PQZcash.Hinoki.ZK

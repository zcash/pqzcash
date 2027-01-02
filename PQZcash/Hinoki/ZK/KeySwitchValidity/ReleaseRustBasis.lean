module

public import PQZcash.Hinoki.ZK.ReleaseRustBasis
public import PQZcash.Hinoki.ZK.KeySwitchValidity.Release

@[expose] public section

/-!
# One publication at the key switch validity, at the basis of the Rust

`keySwitchValidity_release_finite_security` takes the basis of trace packing as parameters
`coord`, `basis`, `dual`, `rho` with the hypothesis `D : DualBasis 128 coord basis dual rho`, and
a unit `g` with no hypothesis. This file states it at the basis that the Rust uses
(`RustBasis`), where `D` is `RustBasis.dualBasis`, as `ReleaseRustBasis.lean` does at two other
keys. The other hypotheses are unchanged, and the bound is the same. The Pallas pad words are
in the order of the draws here; `KeySwitchValidity/ReleaseOrder.lean` has the order of the Rust
with the basis as a parameter.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta

section KeySwitchValidity

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity) (fq2 : Block → Fp64.Fq2) (Why :
      Type)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    (Fin 17 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List (Event (Profile.keySwitchValidity slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **One attempt at the key switch validity at the basis of the Rust.** This is
`keySwitchValidity_release_finite_security` with the basis parameters set to `RustBasis` and the
hypothesis `D` discharged by `RustBasis.dualBasis`. The bound is the same,
`183 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149`, and the other hypotheses are unchanged: the facts on
the compiled circuit are proved for no circuit of Hinoki and `agree` is a premise. That
`RustBasis` is the basis of the Rust is a reading (`RustBasis.lean`). -/
theorem keySwitchValidity_release_finite_security_at_rustBasis
    {Satisfies : Stmt → Wit → Prop}
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 126 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 14567680)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 17 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 768 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchValidityProfileRealGame slackBits R₀ fq2 Why RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho RustBasis.g
        data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchValidityProfileSimGame slackBits R₀ fq2 Why RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho RustBasis.g
        data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (183 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  keySwitchValidity_release_finite_security slackBits R₀ fq2 Why RustBasis.coord RustBasis.basis
    RustBasis.dual RustBasis.rho RustBasis.g data slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame RustBasis.dualBasis hslot hpos hwidth
    hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw
    hpre hpost hQ₁ hQ₃ agree

end KeySwitchValidity

end PQZcash.Hinoki.ZK.Release

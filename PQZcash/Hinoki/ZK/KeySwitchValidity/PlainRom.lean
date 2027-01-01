module

public import PQZcash.Hinoki.ZK.PlainColumnKeys
public import PQZcash.Hinoki.ZK.KeySwitchValidity.Sites

@[expose] public section

/-!
# The first tree without salts, at the key switch validity

`KeyPlainRom.lean` defines the games `keyPlainRealGame` and `keyPlainSimGame`, in which the
first Merkle tree hashes its columns without salts and each attempt draws one seed for the salts
of the second tree, and bounds their distance given two inputs on the leaves of the first tree.
`PlainColumnKeys.lean` proves the two inputs for any opening with `LeafRoom`. This file states
both at the opening of the key switch validity (`KeySwitchValidity/Opening.lean`), as those files
do at the five keys of `KeyOpening.lean`. No proof of a general theorem is repeated.

The parameters are those of the games at the Orchard key switch except the geometry, the second
tree and the bits: trees of `2 ^ 19` and `2 ^ 17` columns (`2 ^ 18` there), the caps `64` of the
two loops of the positions, wide challenges of `64` blocks, the cap `128` of the searches that
have none in the Rust, and the bits `keySwitchValidityBits`.

## What stays a hypothesis

The profile `p` is a parameter. `TF`, the facts on the steps of the clear prover with tables, is
proved for no Hinoki circuit. `hT`, the sizes of the sites of the step list. `hblocks`, `hall₀`,
the lengths of the encodings, `hTt`, `hsize`, a satisfying witness and the budgets of the
observer. The geometry is a literal copied from a key probe.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal


/-! ## Given the two inputs on the leaves -/

section Keys

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))


section KeySwitchValidityGiven

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128))

/-- **The key switch validity with the first tree without salts, given the two inputs that are
left.** `key_plain_rom_close_of_columnGuess` at the parameters of
`keySwitchValidity_rom_successOnly_finite_security`: `Geometry.keySwitchValidity`, the layout
`keySwitchValidityLayout`, the pivots `keySwitchValidityPiv`, trees of `2 ^ 19` and `2 ^ 17`
columns, caps `64`, wide challenges of `64` blocks, the cap `128` of the searches that have none in
the Rust and the bits `keySwitchValidityBits`. The games are `keyPlainRealGame` and
`keyPlainSimGame` at these parameters, within `keyPlainBound`, given `KeyPlainLeafLaw` and
`KeyPlainColumnGuess` at these parameters. An intermediate statement:
`keySwitchValidity_plain_rom_close` (below) discharges the two inputs, and
`keySwitchValidity_rom_successOnly_finite_security` (`KeySwitchValidity/Rom.lean`) is the endpoint
in closed form. -/
theorem keySwitchValidity_plain_rom_close_of_columnGuess
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchValidity.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 20 128 keySwitchValidityBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 239) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLaw R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
        keySwitchValidity_queries₁_le Why
        (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser
            serO
            Src T 128
            keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuess R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
        keySwitchValidity_queries₁_le Why
        (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser
            serO
            Src T 128
            keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le Why
        (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser
            serO
            Src T 128
            keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le Why
        (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser
            serO
            T 128
            keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le
          T 128
        keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ δv δp εg)
            := by
  have e : R₀.nh + Geometry.keySwitchValidity.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66
      + 136 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 239 := by
    have h2 : Geometry.keySwitchValidity.pins = 2 := rfl
    omega
  exact key_plain_rom_close_of_columnGuess R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchValidityBits
        stmt
        head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO keySwitchValidity_openSized hT
    (fun i => (keySwitchValidityBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂
        hframe
    (by rw [e]; exact hTt) hsize hw c hleaf hrow hpre hpost

end KeySwitchValidityGiven

end Keys

end Recovery

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafView LeafRank Novel BlockField Fold Peel Level NovelCoins
open scoped ENNReal

attribute [local instance] zmodModule128
/-! ## The two inputs, and the statement without them -/

section KeysLeaf

/-- The inverse of the size of the field `F128`. -/
local notation "𝔠" => ((Fintype.card F128 : ℝ≥0∞)⁻¹)

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))


section KeySwitchValidity

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128))

/-- **The leaf inputs of the plain columns are spread at the key switch validity**:
`KeyPlainLeafLaw` with `δv = δp = |F128| ^ -16`. `key_plainLeafLaw` at the parameters of
`keySwitchValidity_plain_rom_close_of_columnGuess`, with the room `keySwitchValidity_leafRoom`. -/
theorem keySwitchValidity_plainLeafLaw
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    KeyPlainLeafLaw R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
        keySwitchValidity_queries₁_le
        Why
      (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser serO
          Src T 128
      keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (𝔠 ^ 16) (𝔠 ^ 16) :=
  key_plainLeafLaw R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le
      Why
    (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser serO
        Src
        T 128
    keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame keySwitchValidity_leafRoom (by norm_num)
        Cm
        M₀ Sat x w

/-- **A closed plain column is hard to guess at the key switch validity**: `KeyPlainColumnGuess`
with `εg = (q₁ ℓ + 2 ^ 19 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 24 · |F128| ^ -8` at the leaf oracle `ℓ`.
`key_plainColumnGuess_holds` at the parameters of
`keySwitchValidity_plain_rom_close_of_columnGuess`: `2 ^ 19` closed columns at most, `2 ^ 5` for the
pins and the DEEP points of the first lane, and `8` field coins outside them, with the room
`keySwitchValidity_leafRoom` and the widths of `keySwitchValidity_squeezes`. -/
theorem keySwitchValidity_plainColumnGuess
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuess R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
        keySwitchValidity_queries₁_le Why
      (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser serO
          Src T 128
      keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ ((q₁ .merkleLeaf +
          (2
          ^ 19
      + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 24 * 𝔠 ^ 8)) := by
  have h0 : 0 < Geometry.keySwitchValidity.lanes₀ := by decide
  have h := key_plainColumnGuess_holds R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le Why (keySwitchValidityLayout p P.witnessWords hblocks)
        keySwitchValidityPiv paths₁
    paths₂ ser serO Src T 128 keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame
        keySwitchValidity_leafRoom (by
    norm_num) ⟨0, h0⟩ rfl (keySwitchValidity_squeezes 0).2.2.2 (by decide) Cm M₀ Sat x w q₁ q₃
  have e : ((2 ^ 19 : ℕ) : ℝ≥0∞) *
      (2 ^ (Geometry.keySwitchValidity.pins + Geometry.keySwitchValidity.deep₀ ⟨0, h0⟩) *
        𝔠 ^ 2 ^ (Geometry.keySwitchValidity.lanes₀ - 1)) =
      2 ^ 24 * 𝔠 ^ 8 := by
    rw [show Geometry.keySwitchValidity.pins + Geometry.keySwitchValidity.deep₀ ⟨0, h0⟩ = 5 from
        rfl,
      show 2 ^ (Geometry.keySwitchValidity.lanes₀ - 1) = 8 from rfl]
    push_cast
    ring
  rwa [e] at h

/-- **The key switch validity with the first tree without salts.** The games `keyPlainRealGame` and
`keyPlainSimGame` at the parameters of `keySwitchValidity_plain_rom_close_of_columnGuess` are within
`keyPlainBound` at `δv = δp = |F128| ^ -16` and
`εg = (q₁ ℓ + 2 ^ 19 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 24 · |F128| ^ -8`:
`keySwitchValidity_plain_rom_close_of_columnGuess` with its two inputs
`keySwitchValidity_plainLeafLaw` and `keySwitchValidity_plainColumnGuess`. The hypotheses are those
of `keySwitchValidity_plain_rom_close_of_columnGuess` without the two inputs. -/
theorem keySwitchValidity_plain_rom_close
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchValidity.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 20 128 keySwitchValidityBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 239) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le Why
        (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser
            serO
            Src T 128
            keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le Why
        (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser
            serO
            T 128
            keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le
          T 128
        keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ (𝔠 ^ 16)
        (𝔠 ^ 16)
        ((q₁ .merkleLeaf + (2 ^ 19 + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 24 * 𝔠 ^ 8))) :=
  keySwitchValidity_plain_rom_close_of_columnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
      paths₁
    paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hTt hsize hw c
    (keySwitchValidity_plainLeafLaw fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
        serO Src
      hblocks Cm M₀ Sat x w)
    (keySwitchValidity_plainColumnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂
        ser serO
      Src hblocks Cm M₀ Sat x w q₁ q₃) hpre hpost

end KeySwitchValidity

end KeysLeaf

end Recovery

end PQZcash.Hinoki.ZK

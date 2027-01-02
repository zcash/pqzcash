module

public import PQZcash.Hinoki.ZK.KeySwitchContext
public import PQZcash.Hinoki.ZK.PointKeysRom

@[expose] public section

/-!
# The key switch authorization with the layers checked at one point, in the order of the Rust

`PointKeysRom.lean` states the hashed layer at the key switch authorization with the flag
`Profile.pointwise` for the games of `KeyRomFirstUpper.lean`, whose first opening absorbs
`plainOpeningEntries` and whose step list has no spare block. This file states it for the games
with spare blocks (`KeyRomFirstUpperSpare.lean`), whose first opening absorbs any short entries
`enc`, and at the context sample of the ring switch (`KeySwitchContext.lean`).

## Results

* `keySwitchKey_atPoint_firstUpperSpare_profile_rom_chk_finite_security`:
  `keySwitch_firstUpperSpare_pallas_rom_numeric_successOnly_chk_finite_security` at the profile
  with the flag, for spare blocks `sp` and sites `T` with `roundBlocks 128 sp 547` blocks of
  streams and the searches `keySwitchKeyPointCompactBits`. The bound is `1 / 2 ^ 152`.
* `keySwitchKeyPointContextSites`, `keySwitchPointContext_roundBlocks`,
  `keySwitchKeyPointContextSites_sized`: the sites `keySwitchKeyPointUpperSites` with a sample of
  32 bytes at the end of the ring-switch chain, and one spare block after the last round
  (`spareAt [546]`): `548` blocks of streams.
* `keySwitchKey_atPoint_firstUpperContext_profile_rom_chk_finite_security`: the first statement
  at these sites and spare blocks, with `hn` at `548`.

## What is not claimed

Everything that `PointKeysRom.lean` and `KeySwitchContext.lean` do not claim. In particular: the
games publish and hash the two evaluations at the point as the weight of the last node times
their record (`Decoder.sendMap`), which is the pair of the Rust by reading and by no theorem
about bytes; that the Rust has the sites `keySwitchKeyPointContextSites` in this order is
compared on no capture: the instances `first-upper-point` and `first-upper-point-rows` of
`scripts/hinoki_layout_shape.lean` compare the profile with the flag with captures of
`2e9acf38a`, but without the context sample; the entries `enc` are a parameter. Nothing on
completeness or soundness.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## The sites of the context sample with the flag -/

/-- **The sites of the step list of the key switch authorization with the flag and the context
sample of the ring switch**: `keySwitchKeyPointUpperSites` with a sample of 32 bytes at the end
of the ring-switch chain, as `keySwitchKeyContextSites` is `keySwitchKeyUpperSites` with it. A
table of the model. -/
def keySwitchKeyPointContextSites : StepSites where
  circuit := keySwitchKeyPointUpperSites.circuit
  reduction := keySwitchKeyPointUpperSites.reduction
  ringSwitch := keySwitchKeyPointUpperSites.ringSwitch ++ [.sample 32]

/-- The sites with the context sample are those without it followed by the sample. -/
theorem keySwitchKeyPointContextSites_all :
    keySwitchKeyPointContextSites.all = keySwitchKeyPointUpperSites.all ++ [.sample 32] := by
  simp only [StepSites.all, keySwitchKeyPointContextSites, List.append_assoc]

/-- With one spare block after the last round, the step list of the key switch authorization
with the flag has `548` blocks of streams: one for each of its `547` rounds at `upperCnt` and the
spare block. -/
theorem keySwitchPointContext_roundBlocks : roundBlocks 128 (spareAt [546]) 547 = 548 :=
  roundBlocks_spareAt [546] 547 (by decide) (by decide)

/-- **The sizes of the sites `keySwitchKeyPointContextSites`**: every site is good, the blocks
of streams are `548`, the `547` of `keySwitchKeyPointUpperSites` and the context sample, and the
searches are those of `keySwitchKeyPointUpperSites_sized`. -/
theorem keySwitchKeyPointContextSites_sized :
    keySwitchKeyPointContextSites.Sized 548 keySwitchKeyPointCompactBits 34 where
  good := by
    intro s hs
    rw [keySwitchKeyPointContextSites_all, List.mem_append] at hs
    rcases hs with hs | hs
    · exact (keySwitchKeyPointUpperSites_sized 0).good s hs
    · rw [List.mem_singleton.mp hs]
      decide
  rounds := by
    rw [keySwitchKeyPointContextSites_all, List.countP_append,
      (keySwitchKeyPointUpperSites_sized 0).rounds, keySwitchKey_atPoint_upper_nRounds]
    rfl
  searches := by
    rw [keySwitchKeyPointContextSites_all, List.filter_append]
    have h : ([Site.sample 32].filter fun s => !s.isSample) = [] := rfl
    rw [h, List.append_nil]
    exact (keySwitchKeyPointUpperSites_sized 0).searches

/-! ## The games and the statements -/

section KeySwitchKeyPoint

variable (sp : ℕ → ℕ) (T : StepSites)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits).atPoint PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
/-- **The real game at the profile of the key switch authorization with the flag, in the order
of the Rust with spare blocks**: `keySwitchFirstUpperSparePallasRealGameChk` at the profile
`(Profile.keySwitchKey slackBits).atPoint`, the pad addresses `keySwitchKeyAddresses` and `2941`
witness words of `2 ^ 7` bits, with the spare blocks `sp`, the sites `T` and the entries `enc` of
the first opening as parameters. The definition claims nothing. -/
noncomputable def keySwitchKeyPointFirstUpperSpareProfileRealGameChk
    (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperSparePallasRealGameChk sp enc (Fp := PallasBaseField)
    (p := (Profile.keySwitchKey slackBits).atPoint) R₀ fq2 Why keySwitchKeyAddresses 2941 7
    coord basis dual rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies
    (keySwitchKey_atPoint_words_le slackBits) x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the profile of the key switch authorization with the flag, in the
order of the Rust with spare blocks**: `keySwitchFirstUpperSparePallasSimGameChk` at the
parameters of `keySwitchKeyPointFirstUpperSpareProfileRealGameChk`. Neither a witness nor the
relation is an argument. The definition claims nothing. -/
noncomputable def keySwitchKeyPointFirstUpperSpareProfileSimGameChk (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperSparePallasSimGameChk (Wit := Wit) sp enc (Fp := PallasBaseField)
    (p := (Profile.keySwitchKey slackBits).atPoint) R₀ fq2 Why keySwitchKeyAddresses 2941 7
    coord basis dual rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (keySwitchKey_atPoint_words_le slackBits) x c pre post

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Zero knowledge of the designed prover at the profile of the key switch authorization with
the layers of the product trees checked at one point, in the order of the Rust with spare
blocks: the real and the simulated game are within `1 / 2 ^ 152`**, for at most `2 ^ 10`
attempts and `2 ^ 64` queries to each oracle before and after the proof.

It is `keySwitch_firstUpperSpare_pallas_rom_numeric_successOnly_chk_finite_security`, the
statement for every profile, at the profile with the flag, as
`keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security` is at the profile without it.
The step list has `547` samples at `upperCnt` where that statement has `603`: the sites must have
`roundBlocks 128 sp 547` blocks of streams and the searches `keySwitchKeyPointCompactBits` and
`34` of the circuit transcript (`hT`), and `hn` asks `R₀.nh + roundBlocks 128 sp 547 ≤ 2 ^ 16`.
The other hypotheses, the facts on the compiled circuit among them (assumed, and proved for no
circuit of Hinoki), are those of that statement.

A reader may conclude only success-only zero knowledge of the designed prover of these games,
with the check of a `PublicCheck`, at the cap of `2 ^ 16` on a search of the compact proof.

Not claimed: what `keySwitchKey_atPoint_firstUpper_profile_rom_chk_finite_security` and
`keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security` do not claim; in particular
which block of the Rust is a spare block is a parameter. The games publish and hash the two
evaluations at the point as the weight of the last node times their record
(`Decoder.sendMap`): the pair `(u, v)` of the Rust, by reading. -/
theorem keySwitchKey_atPoint_firstUpperSpare_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hT : T.Sized (roundBlocks 128 sp 547) keySwitchKeyPointCompactBits 34)
    (hn : R₀.nh + roundBlocks 128 sp 547 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyPointFirstUpperSpareProfileRealGameChk sp T enc slackBits R₀ fq2 Why coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keySwitchKeyPointFirstUpperSpareProfileSimGameChk (Wit := Wit) sp T enc slackBits R₀ fq2
        Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + roundBlocks 128 sp (nRounds (kind (Profile.keySwitchKey slackBits).atPoint)
      upperCnt (schedule (Profile.keySwitchKey slackBits).atPoint)) ≤ 2 ^ 16 := by
    rw [keySwitchKey_atPoint_upper_nRounds]
    exact hn
  have hT' : T.Sized (roundBlocks 128 sp (nRounds (kind (Profile.keySwitchKey slackBits).atPoint)
      upperCnt (schedule (Profile.keySwitchKey slackBits).atPoint))) keySwitchKeyPointCompactBits
      34 := by
    rw [keySwitchKey_atPoint_upper_nRounds]
    exact hT
  exact keySwitch_firstUpperSpare_pallas_rom_numeric_successOnly_chk_finite_security sp enc henc
    (Fp := PallasBaseField) (p := (Profile.keySwitchKey slackBits).atPoint) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
    head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ (keySwitchKey_atPoint_words_le slackBits)
    (keySwitchKey_atPoint_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO hT'
    ((le_of_eq keySwitchKeyPointCompactBits_length).trans (by norm_num)) (le_refl 34) hn' hstmt
    hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Zero knowledge of the designed prover at the profile of the key switch authorization with
the layers checked at one point, in the order of the Rust with the context sample of the ring
switch: within `1 / 2 ^ 152`.** It is
`keySwitchKey_atPoint_firstUpperSpare_profile_rom_chk_finite_security` at the spare blocks
`spareAt [546]`, one after the last round of the step list, and the sites
`keySwitchKeyPointContextSites`, as `keySwitchKey_firstUpperContext_profile_rom_chk_finite_security`
is at the profile without the flag. The blocks of streams are `548`
(`keySwitchPointContext_roundBlocks`), so `hn` asks `R₀.nh + 548 ≤ 2 ^ 16`.

The games publish and hash the two evaluations at the point as the weight of the last node
times their record (`Decoder.sendMap`): the pair `(u, v)` of the Rust, by reading.

Not claimed: what that statement and
`keySwitchKey_atPoint_firstUpperSpare_profile_rom_chk_finite_security` do not claim; that the
transcript of the Rust with the change has the context sample at this place, which is compared
on no capture with the flag. -/
theorem keySwitchKey_atPoint_firstUpperContext_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 548 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyPointFirstUpperSpareProfileRealGameChk (spareAt [546])
        keySwitchKeyPointContextSites enc slackBits R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        f₁ f₂ f₃ Satisfies x w c pre post)
      (keySwitchKeyPointFirstUpperSpareProfileSimGameChk (Wit := Wit) (spareAt [546])
        keySwitchKeyPointContextSites enc slackBits R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  have hT : keySwitchKeyPointContextSites.Sized (roundBlocks 128 (spareAt [546]) 547)
      keySwitchKeyPointCompactBits 34 := by
    rw [keySwitchPointContext_roundBlocks]
    exact keySwitchKeyPointContextSites_sized
  have hn' : R₀.nh + roundBlocks 128 (spareAt [546]) 547 ≤ 2 ^ 16 := by
    rw [keySwitchPointContext_roundBlocks]
    exact hn
  exact keySwitchKey_atPoint_firstUpperSpare_profile_rom_chk_finite_security (spareAt [546])
    keySwitchKeyPointContextSites enc henc slackBits R₀ fq2 Why coord basis dual rho g data slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
    f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT
    hn' hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

variable [chk : PublicCheck keySwitchS] in
/-- **Zero knowledge at the profile of the key switch authorization with the layers checked at
one point, in the order of the Rust with the context sample of the ring switch and the first
opening absorbing its rows alone: within `1 / 2 ^ 152`, for one attempt.** It is
`keySwitchKey_atPoint_firstUpperContext_profile_rom_chk_finite_security` at the entries
`rustRowsOpeningEntries`, one string of the opened rows and no siblings, as the Rust frames the
first opening after upstream #1511 (`pcs/beep/mod.rs:1143`, `:1849`, `:1876-1882` at common
`2e9acf38a`), and at one attempt (`c = 1`, where that statement allows `c ≤ 2 ^ 10`). The bound
and the other hypotheses are those of that statement.

Of the statements of the library, these games are the closest to the key switch authorization
of the Rust at `2e9acf38a`: the product trees checked at one point (#1474), the context sample
and the first opening of #1511. The differences that are left, by reading both sources and not
by a theorem: prime sampling, the digest of the reduction transcript handed to the ring switch,
Fp64 sampling, and the absorbs that are not messages (the headers, the framers and the
serialisations are parameters); the search caps are of the model alone (the key switch
authorization has no compact exchanges in the Rust, so no search of the Rust stops). The two
evaluations of the product trees at the point are no longer among them: the games publish and
hash the weight of the last node times their record (`Decoder.sendMap`, `RecoveryRom.lean`;
`Decoder.shown_evals`), the pair `(u, v)` that the Rust sends, where they published and hashed
the record.

Not claimed: what `keySwitchKey_atPoint_firstUpperContext_profile_rom_chk_finite_security` does
not claim. It is success-only zero knowledge at a `PublicCheck`: no release or publication
statement is stated at the profile with the flag. That the Rust absorbs this string at this
place is no theorem; the layout replay at the instance `first-upper-point-rows` of
`scripts/hinoki_layout_shape.lean`, the games at the flag and these entries without the
context sample, matches it by kind and by a multiple of 16 bytes on the KS and on the JS2
capture of `2e9acf38a` (the JS2 one at a hybrid profile, with 8 tokens of the model alone in
its Pallas stage), and on the KS capture the opening chain has no difference. -/
theorem keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 548 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyPointFirstUpperSpareProfileRealGameChk (spareAt [546])
        keySwitchKeyPointContextSites rustRowsOpeningEntries slackBits R₀ fq2 Why coord basis dual
        rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head
        hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre post)
      (keySwitchKeyPointFirstUpperSpareProfileSimGameChk (Wit := Wit) (spareAt [546])
        keySwitchKeyPointContextSites rustRowsOpeningEntries slackBits R₀ fq2 Why coord basis dual
        rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head
        hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (1 / 2 ^ 152) := by
  apply keySwitchKey_atPoint_firstUpperContext_profile_rom_chk_finite_security
    rustRowsOpeningEntries WorkChainLayout.short_rustRowsOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case D => exact D
  case hslot => exact hslot
  case hpos => exact hpos
  case hwidth => exact hwidth
  case hlen => exact hlen
  case hlimb => exact hlimb
  case hshape => exact hshape
  case hread => exact hread
  case hcirc => exact hcirc
  case hrel => exact hrel
  case hall₀ => exact hall₀
  case hser => exact hser
  case hserO => exact hserO
  case hn => exact hn
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hc => norm_num

end KeySwitchKeyPoint

end Recovery

end PQZcash.Hinoki.ZK

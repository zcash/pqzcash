module

public import PQZcash.Hinoki.ZK.ReleaseFirstUpper
public import PQZcash.Hinoki.ZK.Check.KeyRomFirstUpperCompleteSpare

@[expose] public section

/-!
# One attempt at key switch authorization in the order of the Rust, with spare blocks

`ReleaseFirstUpper.lean` compares one release with the simulator of the games in the order of
the Rust. This file restates its four statements for any entries of the first opening with
*spare blocks* (`KeyRomFirstUpperSpare.lean`): the sites `T` of the step list and the spare
blocks `sp` are parameters, and the sites have `roundBlocks 128 sp 603` blocks of streams. The
bounds do not change.

Each declaration names the one it restates. The text of these declarations was generated from
the text of those and is maintained by hand from here on.

Not claimed. Which block of the transcript of the Rust is a spare block. That a release agrees
with the model attempt where it publishes (`agree`), which is proved for no release. Nothing on
soundness.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta GoodProb NovelCoins

section KeySwitchKey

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
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **One attempt at key switch authorization in the order of the Rust, charged with the rejections
of the reference game of a `PublicCheck`, with spare blocks.** The statement of
`keySwitchKey_firstUpperEnc_release_chk_finite_security` for the games
`keySwitchKeyFirstUpperSpareProfileRealGameChk` and `keySwitchKeyFirstUpperSpareProfileSimGameChk`,
with sites `T` and spare blocks `sp` as parameters (`hT`, `hn` as in
`keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security`): the release `actual` is within the
probability that one reference attempt publishes no proof, plus `1 / 2 ^ 152`, of the simulator. The
error term is not bounded here. `agree` is proved for no release. Not claimed: that the prover of
the Rust is the prover of these games; which block of the transcript of the Rust is a spare block.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
release that agrees with the attempt of these games where it publishes is within this bound of the
simulator. The differences from the transcript of the Rust that are left, by reading both sources
and not by a theorem: prime sampling; the digest of the reduction transcript handed to the ring
switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers and the
serialisations are parameters; the context sample of the ring switch, unless the sites and the spare
blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless the
entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_release_chk_finite_security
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
    (hT : T.Sized (roundBlocks 128 sp 603) keySwitchKeyCompactBits 34)
    (hn : R₀.nh + roundBlocks 128 sp 603 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc slackBits R₀ fq2 Why coord basis dual
          rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperSpareProfileSimGameChk sp T enc slackBits R₀ fq2 Why coord basis dual
          rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x 1 pre post)
      ((keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc slackBits R₀ fq2 Why coord basis
          dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
          {some false} + 1 / 2 ^ 152) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc slackBits R₀ fq2 Why coord basis dual
        rho g data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real keySwitchKeyFirstUpperSpareProfileRealGameChk
        keySwitchFirstUpperSparePallasRealGameChk
      keySwitchFirstUpperSpareRealGameChk keyFirstUpperSpareRealGameChk keyPlainSpareRealGameAtChk
      fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ (le_of_eq ?_) agree
  · rw [hm.1]
    exact keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security sp T enc henc slackBits R₀
        fq2 Why
        coord basis
      dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
      head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc
      hrel hall₀ hser hserO hT hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw (c := 1) (by decide) hpre hpost
          hQ₁
      hQ₃
  · rw [hm.2]

include henc in
/-- **One attempt at key switch authorization in the order of the Rust at the pruned check, with
spare blocks: within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`.** The statement of
`keySwitchKey_firstUpperEnc_release_finite_security` for the games
`keySwitchKeyFirstUpperSpareProfileRealGameChk` and `keySwitchKeyFirstUpperSpareProfileSimGameChk`,
with sites `T` and spare blocks `sp` as parameters (`hT`, `hn` as in
`keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security`). The first term is the bound of
`keySwitchKey_firstUpperSpare_profile_exhaustion_prob_le` at one attempt and makes the bound weak.
`agree` is proved for no release. Not claimed: that the prover of the Rust is the prover of these
games; which block of the transcript of the Rust is a spare block.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
release that agrees with the attempt of these games where it publishes is within this bound of the
simulator. The differences from the transcript of the Rust that are left, by reading both sources
and not by a theorem: prime sampling; the digest of the reduction transcript handed to the ring
switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers and the
serialisations are parameters; the context sample of the ring switch, unless the sites and the spare
blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless the
entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_release_finite_security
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
    (hT : T.Sized (roundBlocks 128 sp 603) keySwitchKeyCompactBits 34)
    (hn : R₀.nh + roundBlocks 128 sp 603 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc (chk := PublicCheck.pruned keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperSpareProfileSimGameChk sp T enc (chk := PublicCheck.pruned keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_firstUpperSpare_release_chk_finite_security sp T enc henc (chk := PublicCheck.pruned
      keySwitchS)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight
      bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT hn hstmt hhead hhdr hhdrO₁
          hhdrO₂
      hw hpre hpost hQ₁ hQ₃ agree).mono
    (add_le_add (by
      simpa only [pow_one] using keySwitchKey_firstUpperSpare_profile_exhaustion_prob_le sp T enc
          henc
          slackBits R₀ fq2
          Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
          paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen
          hlimb hshape hread hcirc hrel hall₀ hser hserO hT hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
          (c := 1) (by decide) hpre hQ₁) le_rfl)

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **One attempt at key switch authorization in the order of the Rust, from a bound on the test of
a `PublicCheck`, with spare blocks.** The statement of
`keySwitchKey_firstUpperEnc_release_rare_chk_finite_security` for the games
`keySwitchKeyFirstUpperSpareProfileRealGameChk` and `keySwitchKeyFirstUpperSpareProfileSimGameChk`,
with sites `T` and spare blocks `sp` as parameters (`hT`, `hn` as in
`keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security`), with the same bound. `agree` is
proved for no release. Not claimed: that the prover of the Rust is the prover of these games; which
block of the transcript of the Rust is a spare block.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
release that agrees with the attempt of these games where it publishes is within this bound of the
simulator. The differences from the transcript of the Rust that are left, by reading both sources
and not by a theorem: prime sampling; the digest of the reduction transcript handed to the ring
switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers and the
serialisations are parameters; the context sample of the ring switch, unless the sites and the spare
blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless the
entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_release_rare_chk_finite_security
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
    (hT : T.Sized (roundBlocks 128 sp 603) keySwitchKeyCompactBits 34)
    (hn : R₀.nh + roundBlocks 128 sp 603 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc slackBits R₀ fq2 Why coord basis dual
          rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperSpareProfileSimGameChk sp T enc slackBits R₀ fq2 Why coord basis dual
          rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_firstUpperSpare_release_chk_finite_security sp T enc henc slackBits R₀ fq2 Why
      coord basis
      dual rho g
      data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser
      hserO hT hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hpre hpost hQ₁ hQ₃ agree).mono
    (add_le_add (by
      simpa only [pow_one] using keySwitchKey_firstUpperSpare_profile_exhaustion_chk_prob_le sp T
          enc henc
          slackBits R₀
          fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
          paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen
          hlimb hshape hread hcirc hrel hall₀ hser hserO hT hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
              hrare
          (c := 1) (by decide) hpre hQ₁) le_rfl)

include henc in
/-- **One attempt at key switch authorization in the order of the Rust at the exact check, with
spare blocks: within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152`.** The statement of
`keySwitchKey_firstUpperEnc_release_exact_lanePads_finite_security` for the games
`keySwitchKeyFirstUpperSpareProfileRealGameChk` and `keySwitchKeyFirstUpperSpareProfileSimGameChk`,
with sites `T` and spare blocks `sp` as parameters (`hT`, `hn` as in
`keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security`). The reference game at the exact
check is a law, not an execution. `agree` is proved for no release. Not claimed: that the prover of
the Rust is the prover of these games; which block of the transcript of the Rust is a spare block.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
release that agrees with the attempt of these games where it publishes is within this bound of the
simulator. The differences from the transcript of the Rust that are left, by reading both sources
and not by a theorem: prime sampling; the digest of the reduction transcript handed to the ring
switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers and the
serialisations are parameters; the context sample of the ring switch, unless the sites and the spare
blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless the
entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_release_exact_lanePads_finite_security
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
    (hT : T.Sized (roundBlocks 128 sp 603) keySwitchKeyCompactBits 34)
    (hn : R₀.nh + roundBlocks 128 sp 603 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc (chk := PublicCheck.exact keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperSpareProfileSimGameChk sp T enc (chk := PublicCheck.exact keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_firstUpperSpare_release_rare_chk_finite_security sp T enc henc (chk :=
      PublicCheck.exact
      keySwitchS)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight
      bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hT hn hstmt hhead hhdr hhdrO₁
          hhdrO₂
      hw hpre hpost hQ₁ hQ₃ (pS := 0)
      (CheckFailsRare.mono (chk := PublicCheck.exact keySwitchS)
        (keySwitch_exact_checkFailsRare_lanePads _) keySwitch_level₀Bound_le) agree).mono
    (le_of_eq (by rw [zero_add]))

end KeySwitchKey

end PQZcash.Hinoki.ZK.Release

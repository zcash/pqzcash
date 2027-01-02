module

public import PQZcash.Hinoki.ZK.KeyRomFirstUpperSpare

@[expose] public section

/-!
# The context sample of the ring switch at the key switch authorization

The prover of the Rust ends the ring switch with a sample of 32 bytes, the context that the
opening absorbs (`pcs/mod.rs:719-723`, called at `:445`, and absorbed at
`pcs/beep/mod.rs:1345`, at common `2aba31a01`). The games of `KeyRomFirstUpper.lean` have no
such sample: their opening chain absorbs the first 32 bytes of the last block before its first
step, the block of the scalar of trace packing.

This file gives the games with spare blocks (`KeyRomFirstUpperSpare.lean`) their instance for
that sample:

* `keySwitchKeyContextSites`: the sites `keySwitchKeyUpperSites` with one site, a sample of
  32 bytes, at the end of the ring-switch chain. They have `604` blocks of streams
  (`keySwitchKeyContextSites_sized`), where `keySwitchKeyUpperSites` have `603`.
* `spareAt [602]`: one spare block after the last round of the step list, the round of the
  scalar of trace packing. The game then has `604` blocks before the groups of the opening
  (`keySwitchContext_roundBlocks`), and no coin of the designed prover reads the last.
* `keySwitchContext`, the record of the two, which the statements of one publication take
  (`TraceRefinement/Internal/ComposedFirstUpperSpare.lean`).
* `keySwitchKey_firstUpperContext_profile_rom_chk_finite_security`: zero knowledge at the
  measured profile at this record, within `1 / 2 ^ 152`, the same number.

With these sites the layout `keyFirstChains` has a step `coin 2` at the end of the ring-switch
chain, which squeezes one block with the two lead blocks of a sample, and `linkContext`, the
context that the opening chain absorbs, is the first 32 bytes of that block.

## What is by definition and what is compared

That the spare block is the block of the new site is by the order of the two lists: the sites
read the blocks of the first stage in order, the decoder reads the first block of each round,
and the one block that the decoder skips is the last, as the new site is the last. No lemma
says it. `LayoutReplayContext.lean` evaluates the layout at these sites, and the
[note](notes/layout-replay.md) compares it with captured runs by kinds and lengths in order, and
checks that the run's last ring-switch sample is the context in the run's opening header; no
byte of the model's sample is compared.

## What is not claimed

That the prover of the Rust is the prover of these games. The other differences from the
transcript of the Rust are listed at the theorem. Nothing on soundness.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-- **The sites of the step list of the key switch authorization with the context sample of
the ring switch**: `keySwitchKeyUpperSites` with a sample of 32 bytes at the end of the
ring-switch chain. The Rust samples there the context that the opening absorbs
(`pcs/mod.rs:719-723`, called at `:445`, at common `2aba31a01`). A table of the model: that a
run of the Rust has these sites in this order is compared on captures alone
(`LayoutReplayContext.lean`). -/
def keySwitchKeyContextSites : StepSites where
  circuit := keySwitchKeyUpperSites.circuit
  reduction := keySwitchKeyUpperSites.reduction
  ringSwitch := keySwitchKeyUpperSites.ringSwitch ++ [.sample 32]

/-- The sites with the context sample are those without it followed by the sample. -/
theorem keySwitchKeyContextSites_all :
    keySwitchKeyContextSites.all = keySwitchKeyUpperSites.all ++ [.sample 32] := by
  simp only [StepSites.all, keySwitchKeyContextSites, List.append_assoc]

/-- **With one spare block after the last round, the step list of the key switch
authorization has `604` blocks of streams**: one for each of its `603` rounds at `upperCnt`
and the spare block. -/
theorem keySwitchContext_roundBlocks : roundBlocks 128 (spareAt [602]) 603 = 604 :=
  roundBlocks_spareAt [602] 603 (by decide) (by decide)

/-- **The sizes of the sites `keySwitchKeyContextSites`**: every site is good, the blocks of
streams are `604`, the `603` of `keySwitchKeyUpperSites` and the context sample, and the
searches are those of `keySwitchKeyUpperSites_sized`. -/
theorem keySwitchKeyContextSites_sized :
    keySwitchKeyContextSites.Sized 604 keySwitchKeyCompactBits 34 where
  good := by
    intro s hs
    rw [keySwitchKeyContextSites_all, List.mem_append] at hs
    rcases hs with hs | hs
    · exact (keySwitchKeyUpperSites_sized 0).good s hs
    · rw [List.mem_singleton.mp hs]
      decide
  rounds := by
    rw [keySwitchKeyContextSites_all, List.countP_append, (keySwitchKeyUpperSites_sized 0).rounds,
      keySwitchKey_upper_nRounds]
    rfl
  searches := by
    rw [keySwitchKeyContextSites_all, List.filter_append]
    have h : ([Site.sample 32].filter fun s => !s.isSample) = [] := rfl
    rw [h, List.append_nil]
    exact (keySwitchKeyUpperSites_sized 0).searches

/-- **The record of the context sample of the ring switch**: the spare blocks `spareAt [602]`,
one after the last round of the step list, and the sites `keySwitchKeyContextSites`. The
statements with spare blocks at this record are about games whose ring-switch chain ends with
a sample of 32 bytes that the opening chain absorbs as its context. Nothing in the record says
that the transcript of the Rust has these sites. -/
def keySwitchContext : KeySwitchSpare where
  sp := spareAt [602]
  sites := keySwitchKeyContextSites
  sized := by
    rw [keySwitchContext_roundBlocks]
    exact keySwitchKeyContextSites_sized
  le := by
    rw [keySwitchContext_roundBlocks]
    norm_num

section KeySwitchKey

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
/-- **Zero knowledge of the designed prover at the measured profile of the key switch
authorization in the order of the Rust, with the context sample of the ring switch: the real
and the simulated game are within `1 / 2 ^ 152`**, for at most `2 ^ 10` attempts and `2 ^ 64`
queries to each oracle before and after the proof. It is
`keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security` at the spare blocks
`spareAt [602]` and the sites `keySwitchKeyContextSites` (`keySwitchContext`).

The numbers next to those of `keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security`,
which has no context sample. The blocks of streams of the step list are `604` where they were
`603` (`keySwitchContext_roundBlocks`), so `hn` asks `R₀.nh + 604 ≤ 2 ^ 16` where it asked
`R₀.nh + 603 ≤ 2 ^ 16`. An attempt reads three more blocks of the transcript oracle, the
block of the sample and its two lead blocks, and the bound on the blocks of an attempt is the
same number, because it is taken at `2 ^ 16` blocks of streams and not at their number. The
bound `1 / 2 ^ 152` is the same.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki. A reader
may conclude only success-only zero knowledge of the designed prover of these games, with the
check of a `PublicCheck`, whose transcript has a sample of 32 bytes at the end of the
ring-switch chain that the opening chain absorbs as its context.

Not claimed. That the prover of the Rust is this prover. The differences from the transcript
of the Rust that are left: the digest of the reduction transcript that the ring switch absorbs
is a header string of the model and not an oracle answer; the Rust draws its `Fp64` elements
and its three primes by rejection, and the model reads each from one sample; the headers, the
framers and the serialisations are parameters. The caps of the searches are the model's: the
Rust has none on a search of the compact proof at this key. Nothing on completeness in this
statement, and nothing on soundness. -/
theorem keySwitchKey_firstUpperContext_profile_rom_chk_finite_security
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
    (hn : R₀.nh + 604 ≤ 2 ^ 16)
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
      (keySwitchKeyFirstUpperSpareProfileRealGameChk (spareAt [602]) keySwitchKeyContextSites enc
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight
        bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre
        post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk (spareAt [602]) keySwitchKeyContextSites enc
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight
        bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  have hn' : R₀.nh + roundBlocks 128 (spareAt [602]) 603 ≤ 2 ^ 16 := by
    rw [keySwitchContext_roundBlocks]
    exact hn
  exact keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security (spareAt [602])
    keySwitchKeyContextSites enc henc slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
    gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO
    keySwitchContext.sized hn' hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

end KeySwitchKey

end Recovery

end PQZcash.Hinoki.ZK

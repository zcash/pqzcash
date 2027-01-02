module

public import PQZcash.Hinoki.ZK.KeyRomFirstUpper
public import PQZcash.Hinoki.ZK.KeyPlainRomSpare

@[expose] public section

/-!
# Zero knowledge at a key opening in the order of the Rust, with spare blocks

`KeyRomFirstUpper.lean` states zero knowledge at the key switch authorization with the message
before the search and the round challenge of the Pallas gate read from 16 bytes. This file
restates its definitions and statements for any entries of the first opening with *spare
blocks* (`KeyPlainRomSpare.lean`): round `j` of the step list squeezes `1 + sp j` blocks, of
which no coin reads the last `sp j`. From the generic statement to the profile of the key
switch authorization the spare blocks `sp` are a parameter, and at the profile the sites `T` of
the step list are one too, with the hypothesis that they have `roundBlocks 128 sp 603` blocks of
streams. The bound `1 / 2 ^ 152` does not change.

Each declaration names the one it restates. The text of these declarations was generated from
the text of those and is maintained by hand from here on.

Not claimed. Which block of the transcript of the Rust is a spare block. That the prover of the
Rust is the prover of these games: the differences listed in `KeyRomFirstUpper.lean` stay, but
for what an instance of `sp` and `T` removes (`KeySwitchContext.lean`). Nothing on completeness
here, and nothing on soundness.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

section Blocks

variable {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (sp : ℕ → ℕ) (R₀ : HeaderReading Stmt HC Hd header G) (k K₀ K₁ : ℕ) (T : StepSites)
  (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- The layout of the chains. -/
local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

/-- **The blocks of an attempt at a key opening with spare blocks are at most `keyBlocks`**:
`key_blocks_le_of_sized` for the first stage `stage₁Of G K₀ K₁ (singles k sp …)` and sites `T`
with `roundBlocks k sp np` blocks of streams, one for each of the `np` rounds of the step list
and its spare blocks. The squeezes of the first stage depend on its widths through their sum
(`sum_stage₁Of`, `sum_singles`). -/
theorem key_blocks_le_of_sized_spare {np a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hT : T.Sized (roundBlocks k sp np) cbits nc) :
    (stage₁Of G K₀ K₁ (singles k sp (R₀.nh + G.pins) np)).sum + searchBlocks (𝔏).st₁.steps +
        ((stage₂ G K₀).sum + searchBlocks (𝔏).st₂.steps) +
        ((stage₃ G K₀ K₁).sum + searchBlocks (𝔏).st₃.steps) ≤
      keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
        (R₀.nh + G.pins + roundBlocks k sp np + a₁ + a₂ + a₃) := by
  rw [sum_stage₁Of, sum_singles]
  exact key_blocks_le_of_sized R₀ k K₀ K₁ T cap bb stmt head hdr hdrO₁ hdrO₂ frame hO hT

end Blocks

section Generic

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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
  (f₁ f₂ f₃ : Framer)

/-- The layout of the chains. -/
local notation "𝔏" => keyFirstChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃

variable [chk : PublicCheck S] in
/-- `keyFirstUpperEncRealGameChk` with spare blocks: `keyPlainSpareRealGameAtChk` at the codes
`upperCnt`, `upperDec`, the layout `keyFirstChains` and the rounds `firstAt` of its schedules, for
the spare blocks `sp` of the rounds of the step list (`singles`). The prover sends an empty message
at the round after a block of the game that is not the last of its round of the step list, so the
framers are consulted there with an empty message. The definition claims nothing. -/
noncomputable def keyFirstUpperSpareRealGameChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainSpareRealGameAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
      upperCnt
    (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps) (firstAt (𝔏).st₃.steps) Cm
    M₀ Sat x w c pre post

variable [chk : PublicCheck S] in
/-- `keyFirstUpperEncSimGameChk` with spare blocks: `keyPlainSpareSimGameAtChk` at the parameters of
`keyFirstUpperSpareRealGameChk`. Neither a witness, nor a relation, nor the source of the tables is
an argument. The definition claims nothing. -/
noncomputable def keyFirstUpperSpareSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainSpareSimGameAtChk sp enc (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
      serO
    upperCnt (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps)
    (firstAt (𝔏).st₃.steps) x c pre post

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge of the designed prover in the random-oracle model at a key opening, with the
message before the search, the short round challenge and spare blocks, for every geometry.** The
statement of `key_firstUpperEnc_rom_successOnly_chk_finite_security` for the games
`keyFirstUpperSpareRealGameChk` and `keyFirstUpperSpareSimGameChk`: the same closed form `c * X * (A
+ 8 * Tt) / 2 ^ 256`. The sites `T` of the step list have `roundBlocks k sp np` blocks of streams
for the `np` samples of the step list at `upperCnt` (`hT`): one for each round and its spare blocks;
`hTt` counts them in the blocks of an attempt.

It is `key_spare_rom_successOnlyAt_chk_finite_security` at `upperCnt`, `upperDec`, `keyFirstChains`
and `firstAt`. The other hypotheses are those of
`key_firstUpperEnc_rom_successOnly_chk_finite_security`. Not claimed: that the prover of the Rust is
this prover; which block of the transcript of the Rust is a spare block; anything about the
probability that an attempt passes.

A reader may conclude only what the statement named above gives, for games with spare blocks:
success-only zero knowledge of the designed prover of these games, with the check of a
`PublicCheck`. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem key_firstUpperSpare_rom_successOnly_chk_finite_security
    (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (L : LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins))
      (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (roundBlocks k sp (nRounds (kind p) upperCnt (schedule p))) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + roundBlocks k sp (nRounds (kind p) upperCnt (schedule p)) + a₁ + a₂ + a₃) ≤
          Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyFirstUpperSpareRealGameChk sp enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
          ser serO
          Src
        T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre post)
      (keyFirstUpperSpareSimGameChk sp enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
          serO
          T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hN := (key_blocks_le_of_sized_spare sp R₀ k K₀ K₁ T cap bb stmt head hdr hdrO₁ hdrO₂
    (fun a => [a]) hO hT).trans hTt
  exact key_spare_rom_successOnlyAt_chk_finite_security sp enc henc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
      piv
      paths₁
    paths₂ ser serO Src upperCnt (upperDec fq2) 𝔏 _ _ _
    (keyFirstChains_valid cap R₀.nh hf₁ hf₂ hf₃ hT.good hO hbb hstmt hhead hhdr hhdrO₁ hhdrO₂)
    (firstAt_laws _) (firstAt_laws _) (firstAt_laws _) L h128 k₀ hk₀ hkw hg Cm M₀ Sat TF hall₀
    hq hser hserO hN hsize hh₁ hh₂ hM hA hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃ hX

end Generic

section KeySwitch

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  {Aux γ : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))
  (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchFirstUpperEncRealGameChk` with spare blocks: `keyFirstUpperSpareRealGameChk` at the
parameters of `keySwitchRealGameChk`. The sites `T` of the step list and the spare blocks `sp` are
parameters. The definition claims nothing. -/
noncomputable def keySwitchFirstUpperSpareRealGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperSpareRealGameChk sp enc R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
      keySwitch_queries₁_le
    Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchFirstUpperEncSimGameChk` with spare blocks: `keyFirstUpperSpareSimGameChk` at the
parameters of `keySwitchFirstUpperSpareRealGameChk`. The definition claims nothing. -/
noncomputable def keySwitchFirstUpperSpareSimGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperSpareSimGameChk sp enc R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
      keySwitch_queries₁_le
    Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Zero knowledge of the designed prover at the key switch, with the message before the search,
the short round challenge and spare blocks: the real and the simulated game are within `1 / 2 ^
152`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the
proof. The statement of `keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security` for
the games `keySwitchFirstUpperSpareRealGameChk` and `keySwitchFirstUpperSpareSimGameChk`. The number
is the same: `hn` bounds the samples of the header and the blocks of streams of the step list, spare
blocks included, by `2 ^ 16`, and the blocks of an attempt stay below the bound used there.

The sites `T` have `roundBlocks 128 sp np` blocks of streams (`hT`). The other hypotheses are those
of that statement. Not claimed: that the prover of the Rust is this prover; which block of the
transcript of the Rust is a spare block.

A reader may conclude only what the statement named above gives, for games with spare blocks:
success-only zero knowledge of the designed prover of these games, with the check of a
`PublicCheck`. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitch_firstUpperSpare_rom_numeric_successOnly_chk_finite_security
    (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p))) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p)) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchFirstUpperSpareRealGameChk sp enc R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head
          hdr
          hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre post)
      (keySwitchFirstUpperSpareSimGameChk sp enc R₀ fq2 Why paths₁ paths₂ ser serO T stmt head hdr
          hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords x c pre post)
      (1 / 2 ^ 152) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p)) + 370) ≤ 33097210 := by
    refine ((keyBlocks_mono 18 128 keySwitchBits hcb hnc le_rfl).trans_eq
      (keySwitch_keyBlocks _)).trans ?_
    omega
  have e : R₀.nh + Geometry.keySwitch.pins + roundBlocks 128 sp (nRounds (kind p) upperCnt
      (schedule p)) + 35 + 130 +
      203 = R₀.nh + roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p)) + 370 := by
    have h2 : Geometry.keySwitch.pins = 2 := rfl
    omega
  have hX : 2 ^ 64 + 2 ^ 64 + c * (33097210 + 2 ^ 15) ≤ 2 ^ 242 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num)
  exact (key_firstUpperSpare_rom_successOnly_chk_finite_security sp enc henc R₀ fq2 128 13 13 128
      128
    keySwitch_queries₀_le keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ keySwitch_leafRoom (by norm_num)
    ⟨0, by decide⟩ rfl (keySwitch_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF
    hall₀ (by decide) hser hserO keySwitch_openSized hT
    (fun i => (keySwitchBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂
    (by rw [e]; exact hTt) (by norm_num) (H := 13) (M := 2 ^ 15) (A := 2 ^ 18) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 104) (by norm_num) (by norm_num))

end KeySwitch

section KeySwitchPallas

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {header : Stmt → HC → Hd}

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

/-- The Pallas side at the pad addresses. -/
local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

/-- The source of the tables at the pad addresses. -/
local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

/-- The compiled relation at the pad addresses. -/
local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

/-- The bridge of the Pallas side. -/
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
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchFirstUpperEncPallasRealGameChk` with spare blocks:
`keySwitchFirstUpperSpareRealGameChk` for the compiled relation, the source of the tables, the
committed rows and the prover model of the Pallas side at the addresses `Ad`. The definition claims
nothing. -/
noncomputable def keySwitchFirstUpperSparePallasRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hwords : dataWords p words ≤ 3712) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperSpareRealGameChk sp enc (P := 𝒫) R₀ fq2 Why paths₁ paths₂ ser serO 𝒮 T stmt
      head hdr
    hdrO₁ hdrO₂ f₁ f₂ f₃ hwords (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫)
    Satisfies x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchFirstUpperEncPallasSimGameChk` with spare blocks: `keySwitchFirstUpperSpareSimGameChk`
for the compiled relation of the Pallas side at the addresses `Ad`. The definition claims nothing.
-/
noncomputable def keySwitchFirstUpperSparePallasSimGameChk (hwords : dataWords p words ≤ 3712)
    (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperSpareSimGameChk sp enc (P := 𝒫) R₀ fq2 Why paths₁ paths₂ ser serO T stmt head
      hdr
    hdrO₁ hdrO₂ f₁ f₂ f₃ hwords x c pre post

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Zero knowledge of the designed prover at the key switch for the prover built at pad addresses,
with the message before the search, the short round challenge and spare blocks: within `1 / 2 ^
152`.** The statement of
`keySwitch_firstUpperEnc_pallas_rom_numeric_successOnly_chk_finite_security` for the games
`keySwitchFirstUpperSparePallasRealGameChk` and `keySwitchFirstUpperSparePallasSimGameChk`; it is
`keySwitch_firstUpperSpare_rom_numeric_successOnly_chk_finite_security` with `TableFacts` proved
from the facts on the compiled circuit, which are assumed as there. The hypotheses are those of that
statement, with the blocks of streams `roundBlocks 128 sp np` in `hT` and `hn`.

A reader may conclude only what the statement named above gives, for games with spare blocks:
success-only zero knowledge of the designed prover of these games, with the check of a
`PublicCheck`. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitch_firstUpperSpare_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hwords : dataWords p words ≤ 3712)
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
    (hT : T.Sized (roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p))) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p)) ≤ 2 ^ 16)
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
      (keySwitchFirstUpperSparePallasRealGameChk sp enc R₀ fq2 Why Ad words packingLog coord basis
          dual
          rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies hwords x w c pre post)
      (keySwitchFirstUpperSparePallasSimGameChk sp enc R₀ fq2 Why Ad words packingLog coord basis
          dual
          rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hwords x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_firstUpperSpare_rom_numeric_successOnly_chk_finite_security sp enc henc (P := 𝒫) R₀ fq2
      Why
      paths₁
    paths₂ ser serO 𝒮 T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

end KeySwitchPallas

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
/-- `keySwitchKeyFirstUpperEncProfileRealGameChk` with spare blocks:
`keySwitchFirstUpperSparePallasRealGameChk` at the parameters of
`keySwitchKeyFirstUpperEncProfileRealGameChk` (the profile `Profile.keySwitchKey`, the pad addresses
`keySwitchKeyAddresses`, `2941` witness words of `2 ^ 7` bits), with the sites `T` of the step list
and the spare blocks `sp` as parameters where that game has `keySwitchKeyUpperSites` and none. The
definition claims nothing. -/
noncomputable def keySwitchKeyFirstUpperSpareProfileRealGameChk (Satisfies : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperSparePallasRealGameChk sp enc (Fp := PallasBaseField)
    (p := Profile.keySwitchKey slackBits) R₀ fq2 Why keySwitchKeyAddresses 2941 7 coord basis dual
    rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies
    (keySwitchKey_words_le slackBits) x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchKeyFirstUpperEncProfileSimGameChk` with spare blocks:
`keySwitchFirstUpperSparePallasSimGameChk` at the parameters of
`keySwitchKeyFirstUpperSpareProfileRealGameChk`. Neither a witness nor the relation is an argument.
The definition claims nothing. -/
noncomputable def keySwitchKeyFirstUpperSpareProfileSimGameChk (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperSparePallasSimGameChk sp enc (Fp := PallasBaseField)
    (p := Profile.keySwitchKey slackBits) R₀ fq2 Why keySwitchKeyAddresses 2941 7 coord basis dual
    rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (keySwitchKey_words_le slackBits) x c pre post

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Zero knowledge of the designed prover at the profile of the key switch authorization, with the
message absorbed before the search, the round challenge of the Pallas gate read from 16 bytes and
spare blocks: the real and the simulated game are within `1 / 2 ^ 152`**, for at most `2 ^ 10`
attempts and `2 ^ 64` queries to each oracle before and after the proof. The games are
`keySwitchKeyFirstUpperSpareProfileRealGameChk` and `keySwitchKeyFirstUpperSpareProfileSimGameChk`.

It is the statement of `keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security` with sites `T`
and spare blocks `sp` as parameters. The step list has `603` samples at `upperCnt`; the sites must
have `roundBlocks 128 sp 603` blocks of streams, the searches of `keySwitchKeyUpperSites` (`hT`),
and `hn` asks `R₀.nh + roundBlocks 128 sp 603 ≤ 2 ^ 16`. With no spare block these are `603` and the
hypothesis of that statement (`roundBlocks_zero`). The number `1 / 2 ^ 152` is the same: a spare
block is a uniform block of the game that no coin reads, and it enters the bound only through the
number of blocks of an attempt, which `hn` bounds as before.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki, as there. A
reader may conclude only success-only zero knowledge of the designed prover of these games, with the
check of a `PublicCheck`, at the cap of `2 ^ 16` on a search of the compact proof, which is of the
model alone.

Not claimed. That the prover of the Rust is this prover; which block of the transcript of the Rust
is a spare block: `sp` and `T` are parameters, and the instance for the context sample of the ring
switch is in `KeySwitchContext.lean`. Nothing on completeness in this statement, and nothing on
soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks:
success-only zero knowledge of the designed prover of these games, with the check of a
`PublicCheck`. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_profile_rom_chk_finite_security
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc slackBits R₀ fq2 Why coord basis dual
          rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk sp T enc slackBits R₀ fq2 Why coord basis dual
          rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + roundBlocks 128 sp (nRounds (kind (Profile.keySwitchKey slackBits)) upperCnt
      (schedule (Profile.keySwitchKey slackBits))) ≤ 2 ^ 16 := by
    rw [keySwitchKey_upper_nRounds]
    exact hn
  have hT' : T.Sized (roundBlocks 128 sp (nRounds (kind (Profile.keySwitchKey slackBits))
      upperCnt (schedule (Profile.keySwitchKey slackBits)))) keySwitchKeyCompactBits 34 := by
    rw [keySwitchKey_upper_nRounds]
    exact hT
  exact keySwitch_firstUpperSpare_pallas_rom_numeric_successOnly_chk_finite_security sp enc henc
    (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
    head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ (keySwitchKey_words_le slackBits)
    (keySwitchKey_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (hT')
    (le_of_eq keySwitchKeyCompactBits_length) (le_refl 34) hn' hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
    hc hpre hpost hQ₁ hQ₃

end KeySwitchKey

/-! ## Sites and spare blocks at the key switch authorization -/

/-- **Sites of the step list of the key switch authorization with spare blocks.** The spare
blocks `sp` of the rounds of the step list and sites `sites` that have a block of a stream for
each of the `603` rounds of the step list at `upperCnt` and for each spare block, and the
searches of `keySwitchKeyUpperSites`. The statements of one publication
(`TraceRefinement/Internal/ComposedFirstUpperSpare.lean`) take such a record.
`KeySwitchSpare.none` is the record with no spare block. Nothing in a record says that its
sites or its spare blocks are those of the transcript of the Rust. -/
structure KeySwitchSpare where
  /-- The spare blocks of the rounds of the step list. -/
  sp : ℕ → ℕ
  /-- The sites of the step list. -/
  sites : StepSites
  /-- The sites have a block of a stream for each round and each spare block, and the searches
  of `keySwitchKeyUpperSites`. -/
  sized : sites.Sized (roundBlocks 128 sp 603) keySwitchKeyCompactBits 34
  /-- The blocks of streams are at most `2 ^ 16`. -/
  le : roundBlocks 128 sp 603 ≤ 2 ^ 16

/-- The record with no spare block: the sites `keySwitchKeyUpperSites`, which have `603` blocks
of streams. The statements with spare blocks at this record are about the first stage
`stage₁` (`stage₁Of_singles_zero`). -/
def KeySwitchSpare.none : KeySwitchSpare where
  sp := fun _ => 0
  sites := keySwitchKeyUpperSites
  sized := by
    rw [roundBlocks_zero (by norm_num), ← keySwitchKey_upper_nRounds 0]
    exact keySwitchKeyUpperSites_sized 0
  le := by
    rw [roundBlocks_zero (by norm_num)]
    norm_num

end Recovery

end PQZcash.Hinoki.ZK

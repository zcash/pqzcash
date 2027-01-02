module

public import PQZcash.Hinoki.ZK.RecoveryRomUpper

@[expose] public section

/-!
# Zero knowledge at a key opening, with the message before the search and the short challenge

The key endpoints of `KeyOpeningRomPlain.lean`, `KeyOpeningRomPallas.lean` and
`KeyProfilesRom.lean` are stated for the decoder `rustDecoder`, the layout `keyWorkChains` and
a prover that sends the message of a round at its `coin` step. The transcript of the Rust at
`2b8f971e4` differs in two ways that `notes/message-before-search.md` lists: the prover
absorbs its message before the search of a round, and the round challenge of the Pallas gate
is read from 16 bytes. This file states the key endpoint with both, at one key.

It does so by instances. `KeyPlainRom.lean`, `PlainColumnKeys.lean` and
`KeyOpeningRomPlain.lean` prove the key games, the two inputs and the closed form for any
codes of the decoder, any valid layout and any due rounds. Here the codes are `upperCnt`,
`upperDec` (so the decoder is `upperDecoder`), the layout is `keyFirstChains`, that is
`keyWorkChains` under `WorkChainLayout.atFirst`, and the rounds are `firstAt`.

## Results

* `keyFirstChains`: the layout. `keyFirstUpperRealGameChk`, `keyFirstUpperSimGameChk`: the two
  games, for every geometry.
* `key_firstUpper_rom_successOnly_chk_finite_security`: the closed form
  `c * X * (A + 8 * Tt) / 2 ^ 256` of `key_rom_successOnly_chk_finite_security`, for sites with
  the samples of the step list at `upperCnt`.
* At the key switch: `keySwitchFirstUpperRealGameChk`, `keySwitchFirstUpperSimGameChk` and
  `keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security` (`1 / 2 ^ 152`); the same
  for the prover built at pad addresses, with `TableFacts` proved
  (`keySwitch_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security`); and at the
  measured profile of the key switch authorization, with the sites `keySwitchKeyUpperSites`
  (`keySwitchKey_firstUpper_profile_rom_chk_finite_security`).

The number at the profile is `1 / 2 ^ 152`, that of `keySwitchKey_profile_rom_chk_finite_security`.
The step list has `603` samples where the pinned endpoint has `614`
(`keySwitchKey_upper_nRounds`), so the hypothesis on the header samples is `R₀.nh + 603 ≤ 2 ^ 16`
and an attempt reads fewer blocks; the number is rounded to the same power of two.

## What is not claimed

* **The prover is the designed one, not the Rust's.** The order of message and search and the
  challenge of 16 bytes are two of the listed differences between the transcript of the model
  and that of the Rust. The others stay, all of them: the digest of the reduction transcript
  handed to the ring switch, the context sample that ends the ring-switch chain, prime
  sampling, Fp64 sampling by rejection, the framing of the first opening, the absorbs that
  are not messages of the prover, and the caps of the searches. `notes/message-before-search.md`
  has the list. The headers and framers are parameters here. `MatchesPublication` is not
  proved.
* The statements hold for every short framers `f₁`, `f₂`, `f₃`. `Framer.Short` is the condition
  `hframe` of the pinned statements for a framer that also reads the steps left and the
  blocks so far; for `fun _ a _ => frame a` the two are the same. Any framing of strings
  shorter than `2 ^ 64` bytes is short. That the absorbs of the Rust are such a framer is not
  shown, and the digest handed to the ring switch is not in a framer: it sits in the header
  of its chain, a parameter, and the model cannot compute it.
* **What a reader may conclude at the profile**: success-only zero knowledge of the designed
  prover, with the check of a `PublicCheck`, at the cap of `2 ^ 16` on a search of the compact
  proof. The pinned chain has more above that form: a pruned wrapper, an instance theorem that
  the hypotheses are jointly satisfiable, an uncapped form, completeness, the release and the
  composed statements. None of them is stated in this file. The last three are stated for these
  games elsewhere: the bound on the retry policy in `KeyRomFirstUpperComplete.lean` (the pruned
  check) and `Check/KeyRomFirstUpperComplete.lean` (from a bound on the test of a
  `PublicCheck`), the release in `ReleaseFirstUpper.lean`, and the publication statements in
  `TraceRefinement/Internal/ComposedFirstUpper.lean`. The first three are stated nowhere.
* `upperDecoder` reads the short challenge at every profile. The Rust reads it for a degree of
  at most `256` (`keyProfiles_degree_le` checks the profiles of the keys).
* Zero knowledge only in this file: nothing on soundness, where the number of values of the
  short challenge enters (`upperLimbLaw_root_le`), and nothing on completeness. The retry policy
  of the games of this key is bounded in `KeyRomFirstUpperComplete.lean`
  (`keySwitchKey_firstUpper_profile_exhaustion_prob_le`), with the constant of the pinned
  statement, for the pruned check (`chk := PublicCheck.pruned keySwitchS`), and in
  `Check/KeyRomFirstUpperComplete.lean` from a bound on the test of any `PublicCheck`; the
  statements of this file are for any `PublicCheck`.
* One key here. The other six measured profiles are in `KeyRomFirstUpperProfiles.lean`. The
  release and the publication statements in this order are stated for this key alone
  (`ReleaseFirstUpper.lean`, `TraceRefinement/Internal/ComposedFirstUpper.lean`).
* The sites `keySwitchKeyUpperSites` are a table of the model. `LayoutReplay.lean` compares the
  layout built from them with captures of the Rust, by kinds and lengths.
* Everything that `key_rom_successOnly_finite_security` lists as idealized.

## For any entries of the first opening

A declaration of this file with `Enc` in its name is the declaration of the name without it for any
entries `enc` that the first opening adds to the transcript, a function of the opening without its
salts (`WorkChainLayout.plainRulesEnc`). The declaration without `Enc` is the case
`plainOpeningEntries`, one string for each field element and each sibling; a theorem without `Enc`
is proved from the general one, and its statement is as it was. The Rust absorbs the opened rows as
one string and the siblings as one, which is `rustOpeningEntries`. The general forms claim what the
others claim and no more: nothing says which entries the prover of the Rust absorbs, no lemma
relates two choices of entries, and at `rustOpeningEntries` the other listed differences from the
transcript of the Rust stay. Only the statements of the key switch authorization in the order of the
Rust, and the generic statements under them, have this form.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## The layout -/

/-- **The layout of a key opening in the order of the Rust.** `keyWorkChains` under
`WorkChainLayout.atFirst`: the schedules, the chains and the headers of `keyWorkChains`, with
framers that show the message of the prover to `f₁`, `f₂`, `f₃` at the first round of a group
of squeezes and absorb nothing at the others. The argument `frame` of `keyWorkChains` is not
read under `atFirst`; it is fixed to one string. -/
def keyFirstChains (G : Geometry) (K₀ K₁ : ℕ) (T : StepSites) (m : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ)
    (stmt head : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) : WorkChainLayout :=
  (keyWorkChains G K₀ K₁ T m bb n₀ stmt head post postO₁ postO₂ fun a => [a]).atFirst f₁ f₂ f₃

/-- **The layout `keyFirstChains` is valid**, for short framers and the hypotheses of
`keyWorkChains_valid`. -/
theorem keyFirstChains_valid {G : Geometry} {K₀ K₁ k a₁ a₂ a₃ : ℕ} {T : StepSites} (m : ℕ)
    {bb : ℕ → ℕ} (n₀ : ℕ) {stmt head : List (List UInt8)}
    {post : Context → List (List UInt8) → List Block → List (List UInt8)}
    {postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8)} {f₁ f₂ f₃ : Framer}
    (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short) (hT : ∀ s ∈ T.all, s.good = true)
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hbb : ∀ i, bb i < 2 ^ 32)
    (hstmt : ∀ x ∈ stmt, x.length < 2 ^ 64) (hhead : ∀ x ∈ head, x.length < 2 ^ 64)
    (hpost : ∀ k ms bs, ∀ x ∈ post k ms bs, x.length < 2 ^ 64)
    (hpostO₁ : ∀ ms bs, ∀ x ∈ postO₁ ms bs, x.length < 2 ^ 64)
    (hpostO₂ : ∀ ms bs, ∀ x ∈ postO₂ ms bs, x.length < 2 ^ 64) :
    (keyFirstChains G K₀ K₁ T m bb n₀ stmt head post postO₁ postO₂ f₁ f₂ f₃).Valid :=
  (keyWorkChains_valid m bb n₀ stmt head post postO₁ postO₂ (fun a => [a]) hT hO hbb hstmt hhead
    hpost hpostO₁ hpostO₂ fun a ha x hx => by
      rw [List.mem_singleton.mp hx]
      exact ha).atFirst hf₁ hf₂ hf₃

/-! ## Every geometry -/

section Generic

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
/-- **The real game at a key opening, with the message before the search and the round
challenge of the Pallas gate read from 16 bytes.** `keyPlainEncRealGameAtChk` at the codes
`upperCnt`, `upperDec` of `upperDecoder`, the layout `keyFirstChains` and the rounds `firstAt`
of its schedules: the prover sends the message before a block of the game at the round after
the block before, and the transcript absorbs there what the framers give of it. The first tree
has no salts, as in `keyPlainRealGame`. The check is that of a `PublicCheck`; the pruned check
is the instance `PublicCheck.pruned`. The definition claims nothing: that this is the game of
the Rust is not shown (module docstring).

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keyFirstUpperRealGameChk` is the case `plainOpeningEntries`: the two unfold to
the same term. The definition claims nothing. -/
noncomputable def keyFirstUpperEncRealGameChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainEncRealGameAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
      upperCnt
    (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps) (firstAt (𝔏).st₃.steps) Cm
    M₀ Sat x w c pre post

variable [chk : PublicCheck S] in
/-- **The real game at a key opening, with the message before the search and the round
challenge of the Pallas gate read from 16 bytes.** `keyPlainRealGameAtChk` at the codes
`upperCnt`, `upperDec` of `upperDecoder`, the layout `keyFirstChains` and the rounds `firstAt`
of its schedules: the prover sends the message before a block of the game at the round after
the block before, and the transcript absorbs there what the framers give of it. The first tree
has no salts, as in `keyPlainRealGame`. The check is that of a `PublicCheck`; the pruned check
is the instance `PublicCheck.pruned`. The definition claims nothing: that this is the game of
the Rust is not shown (module docstring). -/
noncomputable def keyFirstUpperRealGameChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src upperCnt
    (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps) (firstAt (𝔏).st₃.steps) Cm
    M₀ Sat x w c pre post

variable [chk : PublicCheck S] in
/-- **The simulated game at a key opening, with the message before the search and the short
round challenge.** `keyPlainEncSimGameAtChk` at the parameters of `keyFirstUpperEncRealGameChk`.
Neither a witness, nor a relation, nor the source of the tables is an argument.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keyFirstUpperSimGameChk` is the case `plainOpeningEntries`: the two unfold to
the same term. The definition claims nothing. -/
noncomputable def keyFirstUpperEncSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainEncSimGameAtChk enc (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
    upperCnt (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps)
    (firstAt (𝔏).st₃.steps) x c pre post

variable [chk : PublicCheck S] in
/-- **The simulated game at a key opening, with the message before the search and the short
round challenge.** `keyPlainSimGameAtChk` at the parameters of `keyFirstUpperRealGameChk`.
Neither a witness, nor a relation, nor the source of the tables is an argument. -/
noncomputable def keyFirstUpperSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainSimGameAtChk (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
    upperCnt (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps)
    (firstAt (𝔏).st₃.steps) x c pre post

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge of the designed prover in the random-oracle model at a key opening, with
the message before the search and the round challenge of the Pallas gate read from 16 bytes,
for every geometry.** `keyFirstUpperEncRealGameChk` and `keyFirstUpperEncSimGameChk` give every
event probabilities that differ by at most `c * X * (A + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + M)`: the statement and the closed form of
`key_rom_successOnly_chk_finite_security`. `Tt` bounds the blocks of an attempt through
`keyBlocks` at the samples of the step list for `upperCnt` (`hTt`), which are fewer than for
`rustCnt` by the rounds of the gate.

It is `key_enc_rom_successOnlyAt_chk_finite_security` at `upperCnt`, `upperDec`, `keyFirstChains`
and `firstAt`. Conditional on `hf₁`, `hf₂`, `hf₃`, the framers are short; on `TF`, at the laws
of `upperDecoder`; on `hT`, the sizes of the sites at `upperCnt`; and on the other hypotheses
of `key_rom_successOnly_finite_security`, without `hframe`. Not claimed: see the module
docstring.

This is the statement of `key_firstUpper_rom_successOnly_chk_finite_security` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `key_firstUpper_rom_successOnly_chk_finite_security` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem key_firstUpperEnc_rom_successOnly_chk_finite_security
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
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) upperCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyFirstUpperEncRealGameChk enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          Src
        T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre post)
      (keyFirstUpperEncSimGameChk enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hN := (key_blocks_le_of_sized R₀ k K₀ K₁ T cap bb stmt head hdr hdrO₁ hdrO₂
    (fun a => [a]) hO hT).trans hTt
  exact key_enc_rom_successOnlyAt_chk_finite_security enc henc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv
      paths₁
    paths₂ ser serO Src upperCnt (upperDec fq2) 𝔏 _ _ _
    (keyFirstChains_valid cap R₀.nh hf₁ hf₂ hf₃ hT.good hO hbb hstmt hhead hhdr hhdrO₁ hhdrO₂)
    (firstAt_laws _) (firstAt_laws _) (firstAt_laws _) L h128 k₀ hk₀ hkw hg Cm M₀ Sat TF hall₀
    hq hser hserO hN hsize hh₁ hh₂ hM hA hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃ hX

variable [chk : PublicCheck S] in
/-- **Zero knowledge of the designed prover in the random-oracle model at a key opening, with
the message before the search and the round challenge of the Pallas gate read from 16 bytes,
for every geometry.** `keyFirstUpperRealGameChk` and `keyFirstUpperSimGameChk` give every
event probabilities that differ by at most `c * X * (A + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + M)`: the statement and the closed form of
`key_rom_successOnly_chk_finite_security`. `Tt` bounds the blocks of an attempt through
`keyBlocks` at the samples of the step list for `upperCnt` (`hTt`), which are fewer than for
`rustCnt` by the rounds of the gate.

It is `key_rom_successOnlyAt_chk_finite_security` at `upperCnt`, `upperDec`, `keyFirstChains`
and `firstAt`. Conditional on `hf₁`, `hf₂`, `hf₃`, the framers are short; on `TF`, at the laws
of `upperDecoder`; on `hT`, the sizes of the sites at `upperCnt`; and on the other hypotheses
of `key_rom_successOnly_finite_security`, without `hframe`. Not claimed: see the module
docstring. -/
theorem key_firstUpper_rom_successOnly_chk_finite_security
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
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) upperCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyFirstUpperRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre post)
      (keyFirstUpperSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  apply key_firstUpperEnc_rom_successOnly_chk_finite_security
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case L => exact L
  case h128 => exact h128
  case hk₀ => exact hk₀
  case hkw => exact hkw
  case hg => exact hg
  case TF => exact TF
  case hall₀ => exact hall₀
  case hq => exact hq
  case hser => exact hser
  case hserO => exact hserO
  case hO => exact hO
  case hT => exact hT
  case hbb => exact hbb
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hTt => exact hTt
  case hsize => exact hsize
  case hh₁ => exact hh₁
  case hh₂ => exact hh₂
  case hM => exact hM
  case hA => exact hA
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hX => exact hX

end Generic

/-! ## The key switch -/

section KeySwitch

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
/-- **The real game at the key switch, with the message before the search and the short round
challenge.** `keyFirstUpperEncRealGameChk` at the parameters of `keySwitchRealGameChk`:
`Geometry.keySwitch`, the placement `keySwitchS`, the layout `keySwitchLayout`, the pivots
`keySwitchPiv`, trees of `2 ^ 13` columns, the caps `128` and the bits `keySwitchBits`. The
sites `T` of the step list are a parameter.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchFirstUpperRealGameChk` is the case `plainOpeningEntries`: the two
unfold to the same term. The definition claims nothing. -/
noncomputable def keySwitchFirstUpperEncRealGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperEncRealGameChk enc R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
      keySwitch_queries₁_le
    Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The real game at the key switch, with the message before the search and the short round
challenge.** `keyFirstUpperRealGameChk` at the parameters of `keySwitchRealGameChk`:
`Geometry.keySwitch`, the placement `keySwitchS`, the layout `keySwitchLayout`, the pivots
`keySwitchPiv`, trees of `2 ^ 13` columns, the caps `128` and the bits `keySwitchBits`. The
sites `T` of the step list are a parameter. -/
noncomputable def keySwitchFirstUpperRealGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperRealGameChk R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le
    Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the key switch, with the message before the search and the short
round challenge.** `keyFirstUpperEncSimGameChk` at the parameters of
`keySwitchFirstUpperEncRealGameChk`. Neither a witness nor a relation is an argument.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchFirstUpperSimGameChk` is the case `plainOpeningEntries`: the two unfold
to the same term. The definition claims nothing. -/
noncomputable def keySwitchFirstUpperEncSimGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperEncSimGameChk enc R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
      keySwitch_queries₁_le
    Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the key switch, with the message before the search and the short
round challenge.** `keyFirstUpperSimGameChk` at the parameters of
`keySwitchFirstUpperRealGameChk`. Neither a witness nor a relation is an argument. -/
noncomputable def keySwitchFirstUpperSimGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperSimGameChk R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le
    Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **The real game and the simulated game of the designed prover at the key switch, with the
message before the search and the short round challenge, are within `1 / 2 ^ 152`**, for at
most `2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64` times before the
proof and `2 ^ 64` times after it. The statement and the number of
`keySwitch_rom_numeric_successOnly_chk_finite_security`, for a step list with at most `300`
searches of the compact proof and `34` of the circuit transcript (`hcb`, `hnc`) and at most
`2 ^ 16` samples of the header reading and the step list at `upperCnt` together (`hn`). An
attempt then reads at most `33097210` blocks.

The profile is a parameter; `TF`, at the laws of `upperDecoder`, and `hT`, at `upperCnt`, are
hypotheses, and so is that the framers are short. The number is a bound that is proved, not
the distance of the two games. Nothing on completeness. Not claimed: see the module
docstring.

This is the statement of `keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security` for any
entries `enc` that the first opening adds to the transcript: a function of the opening without its
salts whose strings are short (`henc`).
`keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security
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
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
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
      (keySwitchFirstUpperEncRealGameChk enc R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr
          hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre post)
      (keySwitchFirstUpperEncSimGameChk enc R₀ fq2 Why paths₁ paths₂ ser serO T stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords x c pre post)
      (1 / 2 ^ 152) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) upperCnt (schedule p) + 370) ≤ 33097210 := by
    refine ((keyBlocks_mono 18 128 keySwitchBits hcb hnc le_rfl).trans_eq
      (keySwitch_keyBlocks _)).trans ?_
    omega
  have e : R₀.nh + Geometry.keySwitch.pins + nRounds (kind p) upperCnt (schedule p) + 35 + 130 +
      203 = R₀.nh + nRounds (kind p) upperCnt (schedule p) + 370 := by
    have h2 : Geometry.keySwitch.pins = 2 := rfl
    omega
  have hX : 2 ^ 64 + 2 ^ 64 + c * (33097210 + 2 ^ 15) ≤ 2 ^ 242 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num)
  exact (key_firstUpperEnc_rom_successOnly_chk_finite_security enc henc R₀ fq2 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ keySwitch_leafRoom (by norm_num)
    ⟨0, by decide⟩ rfl (keySwitch_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF
    hall₀ (by decide) hser hserO keySwitch_openSized hT
    (fun i => (keySwitchBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂
    (by rw [e]; exact hTt) (by norm_num) (H := 13) (M := 2 ^ 15) (A := 2 ^ 18) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 104) (by norm_num) (by norm_num))

variable [chk : PublicCheck keySwitchS] in
/-- **The real game and the simulated game of the designed prover at the key switch, with the
message before the search and the short round challenge, are within `1 / 2 ^ 152`**, for at
most `2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64` times before the
proof and `2 ^ 64` times after it. The statement and the number of
`keySwitch_rom_numeric_successOnly_chk_finite_security`, for a step list with at most `300`
searches of the compact proof and `34` of the circuit transcript (`hcb`, `hnc`) and at most
`2 ^ 16` samples of the header reading and the step list at `upperCnt` together (`hn`). An
attempt then reads at most `33097210` blocks.

The profile is a parameter; `TF`, at the laws of `upperDecoder`, and `hT`, at `upperCnt`, are
hypotheses, and so is that the framers are short. The number is a bound that is proved, not
the distance of the two games. Nothing on completeness. Not claimed: see the module
docstring. -/
theorem keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security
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
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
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
      (keySwitchFirstUpperRealGameChk R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre post)
      (keySwitchFirstUpperSimGameChk R₀ fq2 Why paths₁ paths₂ ser serO T stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords x c pre post)
      (1 / 2 ^ 152) := by
  apply keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case TF => exact TF
  case hall₀ => exact hall₀
  case hser => exact hser
  case hserO => exact hserO
  case hT => exact hT
  case hcb => exact hcb
  case hnc => exact hnc
  case hn => exact hn
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hc => exact hc
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃

end KeySwitch

/-! ## The key switch, for the prover built at pad addresses -/

section KeySwitchPallas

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
/-- **The real game at the key switch for the prover built at pad addresses, with the message
before the search and the short round challenge.** `keySwitchFirstUpperEncRealGameChk` for the
compiled relation, the source of the tables, the committed rows and the prover model of the
model of the Pallas side at the addresses `Ad`, as `keySwitchPallasRealGameChk` is
`keySwitchRealGameChk` for them.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchFirstUpperPallasRealGameChk` is the case `plainOpeningEntries`: the two
unfold to the same term. The definition claims nothing. -/
noncomputable def keySwitchFirstUpperEncPallasRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hwords : dataWords p words ≤ 3712) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperEncRealGameChk enc (P := 𝒫) R₀ fq2 Why paths₁ paths₂ ser serO 𝒮 T stmt head hdr
    hdrO₁ hdrO₂ f₁ f₂ f₃ hwords (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫)
    Satisfies x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The real game at the key switch for the prover built at pad addresses, with the message
before the search and the short round challenge.** `keySwitchFirstUpperRealGameChk` for the
compiled relation, the source of the tables, the committed rows and the prover model of the
model of the Pallas side at the addresses `Ad`, as `keySwitchPallasRealGameChk` is
`keySwitchRealGameChk` for them. -/
noncomputable def keySwitchFirstUpperPallasRealGameChk (Satisfies : Stmt → Wit → Prop)
    (hwords : dataWords p words ≤ 3712) (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperRealGameChk (P := 𝒫) R₀ fq2 Why paths₁ paths₂ ser serO 𝒮 T stmt head hdr
    hdrO₁ hdrO₂ f₁ f₂ f₃ hwords (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫)
    Satisfies x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the key switch for the prover built at pad addresses, with the
message before the search and the short round challenge.** `keySwitchFirstUpperEncSimGameChk` for
the compiled relation `PadAddresses.pallasCompiled`. Neither a witness nor the relation
`Satisfies` is an argument.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchFirstUpperPallasSimGameChk` is the case `plainOpeningEntries`: the two
unfold to the same term. The definition claims nothing. -/
noncomputable def keySwitchFirstUpperEncPallasSimGameChk (hwords : dataWords p words ≤ 3712)
    (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperEncSimGameChk enc (P := 𝒫) R₀ fq2 Why paths₁ paths₂ ser serO T stmt head hdr
    hdrO₁ hdrO₂ f₁ f₂ f₃ hwords x c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the key switch for the prover built at pad addresses, with the
message before the search and the short round challenge.** `keySwitchFirstUpperSimGameChk` for
the compiled relation `PadAddresses.pallasCompiled`. Neither a witness nor the relation
`Satisfies` is an argument. -/
noncomputable def keySwitchFirstUpperPallasSimGameChk (hwords : dataWords p words ≤ 3712)
    (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperSimGameChk (P := 𝒫) R₀ fq2 Why paths₁ paths₂ ser serO T stmt head hdr
    hdrO₁ hdrO₂ f₁ f₂ f₃ hwords x c pre post

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **The number at the key switch from facts on the compiled circuit, with the message before
the search and the short round challenge: at most `1 / 2 ^ 152`.**
`keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security` for the prover built at pad
addresses, with its hypothesis `TF` proved (`pallas_tableFacts_of_data`, which holds at the
laws of every decoder). The hypotheses on the key and on the circuit are those of
`keySwitch_pallas_rom_numeric_successOnly_chk_finite_security`; the facts `hshape`, `hread`,
`hcirc`, `hrel` on the compiled circuit are proved for no circuit of Hinoki. The profile is a
parameter, `hT` is at `upperCnt`, and the framers are short. Nothing on completeness.

This is the statement of `keySwitch_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security`
for any entries `enc` that the first opening adds to the transcript: a function of the opening
without its salts whose strings are short (`henc`).
`keySwitch_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitch_firstUpperEnc_pallas_rom_numeric_successOnly_chk_finite_security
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
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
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
      (keySwitchFirstUpperEncPallasRealGameChk enc R₀ fq2 Why Ad words packingLog coord basis dual
          rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies hwords x w c pre post)
      (keySwitchFirstUpperEncPallasSimGameChk enc R₀ fq2 Why Ad words packingLog coord basis dual
          rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hwords x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security enc henc (P := 𝒫) R₀ fq2 Why
      paths₁
    paths₂ ser serO 𝒮 T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

variable [chk : PublicCheck keySwitchS] in
/-- **The number at the key switch from facts on the compiled circuit, with the message before
the search and the short round challenge: at most `1 / 2 ^ 152`.**
`keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security` for the prover built at pad
addresses, with its hypothesis `TF` proved (`pallas_tableFacts_of_data`, which holds at the
laws of every decoder). The hypotheses on the key and on the circuit are those of
`keySwitch_pallas_rom_numeric_successOnly_chk_finite_security`; the facts `hshape`, `hread`,
`hcirc`, `hrel` on the compiled circuit are proved for no circuit of Hinoki. The profile is a
parameter, `hT` is at `upperCnt`, and the framers are short. Nothing on completeness. -/
theorem keySwitch_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security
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
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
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
      (keySwitchFirstUpperPallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies hwords x w c pre post)
      (keySwitchFirstUpperPallasSimGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hwords x c pre post)
      (1 / 2 ^ 152) := by
  apply keySwitch_firstUpperEnc_pallas_rom_numeric_successOnly_chk_finite_security
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case N => exact N
  case D => exact D
  case hpk => exact hpk
  case hpacking => exact hpacking
  case hend => exact hend
  case hm => exact hm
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
  case hT => exact hT
  case hcb => exact hcb
  case hnc => exact hnc
  case hn => exact hn
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hc => exact hc
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃

end KeySwitchPallas

/-! ## The profile of the key switch authorization -/

/-- The sites of the step list of the key switch authorization with the round challenge of the
Pallas gate read from 16 bytes: `StepSites.ofProfileUpper` of its profile, where
`keySwitchKeySites` is `StepSites.ofProfile`. -/
def keySwitchKeyUpperSites : StepSites := StepSites.ofProfileUpper (Profile.keySwitchKey 0)

/-- **The sizes of the sites `keySwitchKeyUpperSites`**: every site is good, the blocks of
streams are the samples of the step list at `upperCnt`, which are `603`
(`keySwitchKey_upper_nRounds`), and the searches are those of `keySwitchKeySites_sized`: `300`
of the compact proof with the bits `keySwitchKeyCompactBits` and `34` of the circuit
transcript. The table changes the samples of a round of the gate and no search. -/
theorem keySwitchKeyUpperSites_sized (slackBits : ℕ) :
    keySwitchKeyUpperSites.Sized
      (nRounds (kind (Profile.keySwitchKey slackBits)) upperCnt
        (schedule (Profile.keySwitchKey slackBits)))
      keySwitchKeyCompactBits 34 where
  good := by
    have h : keySwitchKeyUpperSites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfileUpper_samples _).trans
    ((keySwitchKey_upper_nRounds 0).trans (keySwitchKey_upper_nRounds slackBits).symm)
  searches := by decide +kernel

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
/-- **The real game at the profile of the key switch authorization, with the message before
the search and the short round challenge.** `keySwitchFirstUpperEncPallasRealGameChk` at the
parameters of `keySwitchKeyProfileRealGameChk` (the profile `Profile.keySwitchKey`, the pad
addresses `keySwitchKeyAddresses`, `2941` witness words of `2 ^ 7` bits), with the sites
`keySwitchKeyUpperSites` in place of `keySwitchKeySites`. Its layout is `keyFirstChains` at
`Geometry.keySwitch`, the caps `128`, these sites and the bits `keySwitchBits`; the limbs, the
gate, the circuit, the bits of the witness, the headers and the framers stay parameters.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchKeyFirstUpperProfileRealGameChk` is the case `plainOpeningEntries`: the
two unfold to the same term. The definition claims nothing. -/
noncomputable def keySwitchKeyFirstUpperEncProfileRealGameChk (Satisfies : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperEncPallasRealGameChk enc (Fp := PallasBaseField)
    (p := Profile.keySwitchKey slackBits) R₀ fq2 Why keySwitchKeyAddresses 2941 7 coord basis dual
    rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO keySwitchKeyUpperSites stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies
    (keySwitchKey_words_le slackBits) x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The real game at the profile of the key switch authorization, with the message before
the search and the short round challenge.** `keySwitchFirstUpperPallasRealGameChk` at the
parameters of `keySwitchKeyProfileRealGameChk` (the profile `Profile.keySwitchKey`, the pad
addresses `keySwitchKeyAddresses`, `2941` witness words of `2 ^ 7` bits), with the sites
`keySwitchKeyUpperSites` in place of `keySwitchKeySites`. Its layout is `keyFirstChains` at
`Geometry.keySwitch`, the caps `128`, these sites and the bits `keySwitchBits`; the limbs, the
gate, the circuit, the bits of the witness, the headers and the framers stay parameters. -/
noncomputable def keySwitchKeyFirstUpperProfileRealGameChk (Satisfies : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperPallasRealGameChk (Fp := PallasBaseField)
    (p := Profile.keySwitchKey slackBits) R₀ fq2 Why keySwitchKeyAddresses 2941 7 coord basis dual
    rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO keySwitchKeyUpperSites stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies
    (keySwitchKey_words_le slackBits) x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the profile of the key switch authorization, with the message
before the search and the short round challenge.** `keySwitchFirstUpperEncPallasSimGameChk` at
the parameters of `keySwitchKeyFirstUpperEncProfileRealGameChk`. Neither a witness nor the
relation is an argument.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchKeyFirstUpperProfileSimGameChk` is the case `plainOpeningEntries`: the
two unfold to the same term. The definition claims nothing. -/
noncomputable def keySwitchKeyFirstUpperEncProfileSimGameChk (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperEncPallasSimGameChk enc (Fp := PallasBaseField)
    (p := Profile.keySwitchKey slackBits) R₀ fq2 Why keySwitchKeyAddresses 2941 7 coord basis dual
    rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO keySwitchKeyUpperSites stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (keySwitchKey_words_le slackBits) x c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the profile of the key switch authorization, with the message
before the search and the short round challenge.** `keySwitchFirstUpperPallasSimGameChk` at
the parameters of `keySwitchKeyFirstUpperProfileRealGameChk`. Neither a witness nor the
relation is an argument. -/
noncomputable def keySwitchKeyFirstUpperProfileSimGameChk (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperPallasSimGameChk (Fp := PallasBaseField)
    (p := Profile.keySwitchKey slackBits) R₀ fq2 Why keySwitchKeyAddresses 2941 7 coord basis dual
    rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO keySwitchKeyUpperSites stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (keySwitchKey_words_le slackBits) x c pre post

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Zero knowledge of the designed prover at the profile of the key switch authorization,
with the message absorbed before the search and the round challenge of the Pallas gate read
from 16 bytes: the real and the simulated game are within `1 / 2 ^ 152`**, for at most
`2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof. The games
are `keySwitchKeyFirstUpperEncProfileRealGameChk` and `keySwitchKeyFirstUpperEncProfileSimGameChk`,
whose first tree has no salts.

It is the statement of `keySwitchKey_profile_rom_chk_finite_security` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchKeyUpperSites` for `keySwitchKeySites` and the rounds `firstAt` for the gates. The
number is the same. The step list has `603` samples where that statement has `614`, so `hn`
asks `R₀.nh + 603 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers are
short. The check is that of a `PublicCheck`; the pruned check is the instance
`PublicCheck.pruned keySwitchS`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `keySwitchKey_profile_rom_chk_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form
with the check of a `PublicCheck`, at the cap of `2 ^ 16` on a search of the compact proof,
which is of the model alone at this key, as in `keySwitchKey_profile_rom_finite_security`.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening unless `enc` is `rustOpeningEntries`, the absorbs that
are not messages, the caps of the searches), and the framers and the headers are parameters (module
docstring). No pruned wrapper, no instance theorem that the hypotheses are jointly satisfiable, and
no uncapped form are stated. Nothing on completeness in this statement: the retry policy of these
games is bounded by `keySwitchKey_firstUpperEnc_profile_exhaustion_prob_le`
(`KeyRomFirstUpperComplete.lean`) for the pruned check, and from a bound on the test of any
`PublicCheck` in `Check/KeyRomFirstUpperComplete.lean`. The release and the publication statements
built on this one are in `ReleaseFirstUpper.lean` and
`TraceRefinement/Internal/ComposedFirstUpper.lean`. Nothing on soundness.

This is the statement of `keySwitchKey_firstUpper_profile_rom_chk_finite_security` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`). `keySwitchKey_firstUpper_profile_rom_chk_finite_security` is the
case `plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries`
is the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security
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
    (hn : R₀.nh + 603 ≤ 2 ^ 16)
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
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchKey slackBits)) upperCnt
      (schedule (Profile.keySwitchKey slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchKey_upper_nRounds]
    exact hn
  exact keySwitch_firstUpperEnc_pallas_rom_numeric_successOnly_chk_finite_security enc henc
    (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeyUpperSites stmt
    head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ (keySwitchKey_words_le slackBits)
    (keySwitchKey_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (keySwitchKeyUpperSites_sized slackBits)
    (le_of_eq keySwitchKeyCompactBits_length) (le_refl 34) hn' hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
    hc hpre hpost hQ₁ hQ₃

variable [chk : PublicCheck keySwitchS] in
/-- **Zero knowledge of the designed prover at the profile of the key switch authorization,
with the message absorbed before the search and the round challenge of the Pallas gate read
from 16 bytes: the real and the simulated game are within `1 / 2 ^ 152`**, for at most
`2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof. The games
are `keySwitchKeyFirstUpperProfileRealGameChk` and `keySwitchKeyFirstUpperProfileSimGameChk`,
whose first tree has no salts.

It is the statement of `keySwitchKey_profile_rom_chk_finite_security` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchKeyUpperSites` for `keySwitchKeySites` and the rounds `firstAt` for the gates. The
number is the same. The step list has `603` samples where that statement has `614`, so `hn`
asks `R₀.nh + 603 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers are
short. The check is that of a `PublicCheck`; the pruned check is the instance
`PublicCheck.pruned keySwitchS`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `keySwitchKey_profile_rom_chk_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form
with the check of a `PublicCheck`, at the cap of `2 ^ 16` on a search of the compact proof,
which is of the model alone at this key, as in `keySwitchKey_profile_rom_finite_security`.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches), and the framers and the headers are parameters (module docstring). No pruned wrapper,
no instance theorem that the hypotheses are jointly satisfiable, and no uncapped form are
stated. Nothing on completeness in this statement: the retry policy of these games is bounded by
`keySwitchKey_firstUpper_profile_exhaustion_prob_le` (`KeyRomFirstUpperComplete.lean`) for the
pruned check, and from a bound on the test of any `PublicCheck` in
`Check/KeyRomFirstUpperComplete.lean`. The release and the publication statements built on this
one are in `ReleaseFirstUpper.lean` and `TraceRefinement/Internal/ComposedFirstUpper.lean`.
Nothing on soundness. -/
theorem keySwitchKey_firstUpper_profile_rom_chk_finite_security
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
    (hn : R₀.nh + 603 ≤ 2 ^ 16)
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
      (keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keySwitchKeyFirstUpperProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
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
  case hc => exact hc
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃

end KeySwitchKey

end Recovery

end PQZcash.Hinoki.ZK

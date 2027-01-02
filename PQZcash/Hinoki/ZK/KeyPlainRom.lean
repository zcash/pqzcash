module

public import PQZcash.Hinoki.ZK.RecoveryPlainRom
public import PQZcash.Hinoki.ZK.KeyOpeningRom

@[expose] public section

/-!
# The key openings on the game whose first tree has no salts

`KeyOpeningRom.lean` has the real and simulated games at a key opening, `keyRealGame` and
`keySimGame`, in which both trees are salted, as at the revisions of the Rust before `e10e6383`.
From `e10e6383` (and at `18b3a519`) the tree of level 0 has no salts. This
file has the games of the same prover at a key opening with the first tree without salts:

* `keyPlainRealGame`: `fsPlainSeededGame` of `plainLayoutProver` of `workProver₃` in the rules
  `plainRules` of `keyWorkChains`, with the leaves `plainLeafBytes` and the salts of the second
  tree from one seed.
* `keyPlainSimGame`: `fsPlainSimGame` on `workSimView₃`.

and the two inputs that are left, in the form in which they are proved at a key:

* `KeyPlainLeafLaw`: the leaf input of one plain column is a given value with probability at most
  `δv`, and two are equal with probability at most `δp`, over the state of the prover.
* `KeyPlainColumnGuess`: `PlainColumnGuess` at the budget of a later query.

## Results

* `key_plain_rom_close_of_columnGuess`: for every geometry, placement and data layout, the two games
  are within `keyPlainBound`, given `KeyPlainLeafLaw` and `KeyPlainColumnGuess`.
* At the four Recovery keys (`joinSplit2`, `orchardRecovery`, `saplingRecovery`, `joinSplit5`)
  and at the key switch, the same at the parameters of the per-key games of
  `KeyOpeningRomPlain.lean`: `joinSplit2_plain_rom_close_of_columnGuess` and the others.

* `keyPlainRealGameAtChk`, `keyPlainSimGameAtChk`, `KeyPlainLeafLawAtChk`,
  `KeyPlainColumnGuessAtChk`, `keyPlainBoundAt` and
  `key_plain_rom_close_of_columnGuessAt_chk`: the same games and the same statement with the
  codes of the decoder (`RustDecoder.codedDecoder`), the layout and the rounds at which the
  prover sends as parameters. The games above are their cases at `rustCnt`, `rustDec`,
  `keyWorkChains` and the gates (`keyPlainRealGameChk_eq_at` and the four lemmas after it).

These are intermediate statements: their bound is not in closed form, and `KeyPlainLeafLaw` and
`KeyPlainColumnGuess` are hypotheses. They exist so that the per-key endpoints on the game without
salts at level 0 follow from proofs of these two inputs: `PlainColumnKeys.lean` proves the two
inputs, and `KeyOpeningRomPlain.lean` has the endpoints in closed form.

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
  GoodProb
open scoped ENNReal

section GenericAt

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
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

local notation "𝔏" => L

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
/-- **The real game at a key opening with the first tree without salts, for any codes of the
decoder, any layout and any due rounds.** `keyPlainRealGameChk` with the decoder
`codedDecoder cnt dec`, a layout `L` in place of `keyWorkChains`, and the prover
`workProverChkAt₃` that sends at the rounds `due₁`, `due₂`, `due₃`, with the stop rules
`weaveRulesAt` and the public test `workGoodAt`. `keyPlainRealGameChk` is the case `rustCnt`,
`rustDec`, `keyWorkChains`, `gateAt` (`keyPlainRealGameChk_eq_at`). With `upperCnt`,
`upperDec`, a layout `keyWorkChains … .atFirst f₁ f₂ f₃` and `firstAt`, the round challenge of
the Pallas gate is read from 16 bytes and the message is absorbed before the search. The
definition claims nothing; whether this is the game of the Rust is the modelling step of
`keyPlainRealGame`.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keyPlainRealGameAtChk` is the case `plainOpeningEntries`: the two unfold to the
same term. The definition claims nothing. -/
noncomputable def keyPlainEncRealGameAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
    (saltBlocks h₂) (plainSaltExpand h₂)
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
        paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    (weaveRulesAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGoodAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum
        𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

variable [chk : PublicCheck S] in
/-- **The real game at a key opening with the first tree without salts, for any codes of the
decoder, any layout and any due rounds.** `keyPlainRealGameChk` with the decoder
`codedDecoder cnt dec`, a layout `L` in place of `keyWorkChains`, and the prover
`workProverChkAt₃` that sends at the rounds `due₁`, `due₂`, `due₃`, with the stop rules
`weaveRulesAt` and the public test `workGoodAt`. `keyPlainRealGameChk` is the case `rustCnt`,
`rustDec`, `keyWorkChains`, `gateAt` (`keyPlainRealGameChk_eq_at`). With `upperCnt`,
`upperDec`, a layout `keyWorkChains … .atFirst f₁ f₂ f₃` and `firstAt`, the round challenge of
the Pallas gate is read from 16 bytes and the message is absorbed before the search. The
definition claims nothing; whether this is the game of the Rust is the modelling step of
`keyPlainRealGame`. -/
noncomputable def keyPlainRealGameAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
    (saltBlocks h₂) (plainSaltExpand h₂)
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    (weaveRulesAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGoodAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum
        𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

variable [chk : PublicCheck S] in
/-- **The simulated game at a key opening with the first tree without salts, for any codes,
any layout and any due rounds.** `keyPlainSimGameChk` with `codedDecoder cnt dec`, the layout
`L` and the simulator `workSimViewChkAt₃`. Neither a witness, nor a relation, nor the source
of the tables is an argument. `keyPlainSimGameChk` is the case `rustCnt`, `rustDec`,
`keyWorkChains`, `gateAt` (`keyPlainSimGameChk_eq_at`).

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keyPlainSimGameAtChk` is the case `plainOpeningEntries`: the two unfold to the
same term. The definition claims nothing. -/
noncomputable def keyPlainEncSimGameAtChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSimGame (blake2sPlainLayoutFormat₃ (((𝔏).plainRulesEnc enc).layout h₁ h₂) paths₁ paths₂)
    plainLeafBytes c
    ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps
      (𝔏).st₂.steps (𝔏).st₃.steps
      (wideSlices (P := P) ℰ Why D
        (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
      due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)) pre post

variable [chk : PublicCheck S] in
/-- **The simulated game at a key opening with the first tree without salts, for any codes,
any layout and any due rounds.** `keyPlainSimGameChk` with `codedDecoder cnt dec`, the layout
`L` and the simulator `workSimViewChkAt₃`. Neither a witness, nor a relation, nor the source
of the tables is an argument. `keyPlainSimGameChk` is the case `rustCnt`, `rustDec`,
`keyWorkChains`, `gateAt` (`keyPlainSimGameChk_eq_at`). -/
noncomputable def keyPlainSimGameAtChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSimGame (blake2sPlainLayoutFormat₃ ((𝔏).plainRules.layout h₁ h₂) paths₁ paths₂)
    plainLeafBytes c
    ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps
      (𝔏).st₂.steps (𝔏).st₃.steps
      (wideSlices (P := P) ℰ Why D
        (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
      due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)) pre post

variable [chk : PublicCheck S] in
/-- `KeyPlainLeafLawChk` for any codes, any layout and any due rounds: the laws of the plain
leaf inputs over the state of `keyPlainEncRealGameAtChk`. The columns of the first tree do not
depend on the rounds at which the prover sends.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `KeyPlainLeafLawAtChk` is the case `plainOpeningEntries`: the two unfold to the
same term. The definition claims nothing. -/
def KeyPlainEncLeafLawAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (δv δp : ℝ≥0∞) : Prop :=
  (∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc
          enc)
          paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
            w).rows₁ ω j) =
          y} ≤ δv) ∧
    ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
      (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc
          enc)
          paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
            w).rows₁ ω i) =
        plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
            paths₁
          paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
              w).rows₁ ω
            j)} ≤ δp

variable [chk : PublicCheck S] in
/-- `KeyPlainLeafLawChk` for any codes, any layout and any due rounds: the laws of the plain
leaf inputs over the state of `keyPlainRealGameAtChk`. The columns of the first tree do not
depend on the rounds at which the prover sends. -/
def KeyPlainLeafLawAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (δv δp : ℝ≥0∞) : Prop :=
  (∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules
          paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
            w).rows₁ ω j) =
          y} ≤ δv) ∧
    ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
      (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules
          paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
            w).rows₁ ω i) =
        plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
          paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x
              w).rows₁ ω
            j)} ≤ δp

variable [chk : PublicCheck S] in
/-- `KeyPlainColumnGuessChk` for any codes, any layout and any due rounds: `PlainColumnGuess`
for the prover, the stop rules, the test and the state of `keyPlainEncRealGameAtChk`, at the
budget `q₁ + blake2sPlainFoot … + q₃` of a query after the proof.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `KeyPlainColumnGuessAtChk` is the case `plainOpeningEntries`: the two unfold to
the same term. The definition claims nothing. -/
def KeyPlainEncColumnGuessAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) (εg : ℝ≥0∞) : Prop :=
  PlainColumnGuess plainLeafBytes
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
        paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    (weaveRulesAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃)
    (workGoodAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum
        𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂))
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j) εg

variable [chk : PublicCheck S] in
/-- `KeyPlainColumnGuessChk` for any codes, any layout and any due rounds: `PlainColumnGuess`
for the prover, the stop rules, the test and the state of `keyPlainRealGameAtChk`, at the
budget `q₁ + blake2sPlainFoot … + q₃` of a query after the proof. -/
def KeyPlainColumnGuessAtChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) (εg : ℝ≥0∞) : Prop :=
  PlainColumnGuess plainLeafBytes
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    (weaveRulesAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃)
    (workGoodAt due₁ due₂ due₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum
        𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂))
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j) εg

/-- The bound of `key_plain_rom_close_of_columnGuessAt_chk`: `keyPlainBound` at the numbers of
rounds of the three stages of the layout `L` and of the step list of the codes `cnt`. -/
noncomputable def keyPlainBoundAt (c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (δv δp εg : ℝ≥0∞) :
    ℝ≥0∞ :=
  blake2sPlainSeedBound h₂ c q₁ q₃ +
    blake2sPlainBound h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) c q₁ q₃ 0 δv δp εg

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge at a key opening with the first tree without salts, given the two inputs
that are left, for any codes of the decoder, any valid layout and any due rounds.**
`keyPlainEncRealGameAtChk` and `keyPlainEncSimGameAtChk` are within `keyPlainBoundAt`, given
`KeyPlainEncLeafLawAtChk` (`δv`, `δp`) and `KeyPlainEncColumnGuessAtChk` (`εg`). It is
`recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk` with the header of a key opening.

Conditional on `hL`; on the laws `hD₁`, `hD₂`, `hD₃` of the due rounds; on `TF : TableFacts` at
the laws of `codedDecoder cnt dec`; on `hk`, no group squeezes more than `k` blocks; and on
`hN₁`, `hN₂`, `hN₃`, a stage has at most `2 ^ 64` blocks. `key_plain_rom_close_of_columnGuess_chk`
states the case `rustCnt`, `rustDec`, `keyWorkChains`, `gateAt`, with the sizes from its site
table. Not claimed: that the prover of the Rust is this prover; anything about the probability
that an attempt passes.

This is the statement of `key_plain_rom_close_of_columnGuessAt_chk` for any entries `enc` that the
first opening adds to the transcript: a function of the opening without its salts whose strings are
short (`henc`). `key_plain_rom_close_of_columnGuessAt_chk` is the case `plainOpeningEntries`, one
string for each field element and each sibling; `rustOpeningEntries` is the framing of the Rust
before #1511, the opened rows as one string and then the siblings as one; `rustRowsOpeningEntries`,
the rows alone, is that of the Rust at `2e9acf38a`. The statement says nothing of which entries the
prover of the Rust absorbs. -/
theorem key_plainEnc_rom_close_of_columnGuessAt_chk (hL : L.Valid)
    (hD₁ : DueLaws L.st₁.steps due₁) (hD₂ : DueLaws L.st₂.steps due₂)
    (hD₃ : DueLaws L.st₃.steps due₃)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hN₁ : (𝔚₁).sum + 𝔍₁ ≤ 2 ^ 64) (hN₂ : (𝔚₂).sum + 𝔍₂ ≤ 2 ^ 64)
    (hN₃ : (𝔚₃).sum + 𝔍₃ ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainEncLeafLawAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src
      cnt dec L due₁ due₂ due₃ Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainEncColumnGuessAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
        serO Src
      cnt dec L due₁ due₂ due₃ Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainEncRealGameAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
          cnt dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre post)
      (keyPlainEncSimGameAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO cnt dec
          L
        due₁ due₂ due₃ x c pre post)
      (keyPlainBoundAt R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec L (Fp := Fp) (p := p) c q₁ q₃ δv δp
        εg) := by
  have hu : UInt64.size = 2 ^ 64 := rfl
  exact recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk enc henc (P := P) R₀.withPoints
      Novel.beta128 k
    h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO cnt dec L hL due₁ due₂ due₃ hD₁ hD₂ hD₃
    Cm M₀ Sat TF (withPoints_hall R₀ hall₀) hq hser hserO hk 𝔍₁ 𝔍₂ 𝔍₃ (by omega) (by omega)
    (by omega) hw c hleaf.1 hleaf.2 hrow hpre hpost

variable [chk : PublicCheck S] in
/-- **Zero knowledge at a key opening with the first tree without salts, given the two inputs
that are left, for any codes of the decoder, any valid layout and any due rounds.**
`keyPlainRealGameAtChk` and `keyPlainSimGameAtChk` are within `keyPlainBoundAt`, given
`KeyPlainLeafLawAtChk` (`δv`, `δp`) and `KeyPlainColumnGuessAtChk` (`εg`). It is
`recovery_coded_plain_rom_close_of_columnGuessAt_chk` with the header of a key opening.

Conditional on `hL`; on the laws `hD₁`, `hD₂`, `hD₃` of the due rounds; on `TF : TableFacts` at
the laws of `codedDecoder cnt dec`; on `hk`, no group squeezes more than `k` blocks; and on
`hN₁`, `hN₂`, `hN₃`, a stage has at most `2 ^ 64` blocks. `key_plain_rom_close_of_columnGuess_chk`
states the case `rustCnt`, `rustDec`, `keyWorkChains`, `gateAt`, with the sizes from its site
table. Not claimed: that the prover of the Rust is this prover; anything about the probability
that an attempt passes. -/
theorem key_plain_rom_close_of_columnGuessAt_chk (hL : L.Valid)
    (hD₁ : DueLaws L.st₁.steps due₁) (hD₂ : DueLaws L.st₂.steps due₂)
    (hD₃ : DueLaws L.st₃.steps due₃)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hN₁ : (𝔚₁).sum + 𝔍₁ ≤ 2 ^ 64) (hN₂ : (𝔚₂).sum + 𝔍₂ ≤ 2 ^ 64)
    (hN₃ : (𝔚₃).sum + 𝔍₃ ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLawAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
      cnt dec L due₁ due₂ due₃ Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuessAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
      cnt dec L due₁ due₂ due₃ Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre post)
      (keyPlainSimGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO cnt dec L
        due₁ due₂ due₃ x c pre post)
      (keyPlainBoundAt R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec L (Fp := Fp) (p := p) c q₁ q₃ δv δp
        εg) := by
  apply key_plainEnc_rom_close_of_columnGuessAt_chk
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hL => exact hL
  case hD₁ => exact hD₁
  case hD₂ => exact hD₂
  case hD₃ => exact hD₃
  case TF => exact TF
  case hall₀ => exact hall₀
  case hq => exact hq
  case hser => exact hser
  case hserO => exact hserO
  case hk => exact hk
  case hN₁ => exact hN₁
  case hN₂ => exact hN₂
  case hN₃ => exact hN₃
  case hw => exact hw
  case hleaf => exact hleaf
  case hrow => exact hrow
  case hpre => exact hpre
  case hpost => exact hpost

end GenericAt

section Generic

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
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
/-- `keyPlainRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keyPlainRealGame` is the case `PublicCheck.pruned`
(`keyPlainRealGameChk_pruned`). -/
noncomputable def keyPlainRealGameChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
    (saltBlocks h₂) (plainSaltExpand h₂)
    (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w))
    (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

/-- **The real game at a key opening, with the first tree without salts.** As `keyRealGame`,
but the columns of the first tree are hashed with `plainLeafBytes` (`HinokiL1`, no salt), the
first opening is absorbed without salts (`plainRules`) and published without them, and each
attempt draws one seed, for the salts of the second tree (`plainSeedInput`,
`plainSaltExpand`).

Only the handling of the salts is that of the opening of BEEP of `zakura-core/common` at
`18b3a519`, where `salted(level) = level > 0`: the columns of level 0 are hashed by
`hash_leaf(row, None)` and those of level 1 by `hash_leaf(row, Some(salt))`
(`pcs/commitment.rs:957-971`). Every other difference from the Rust that
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security` and
`recovery_final_rom_successOnly_finite_security` list still applies: among them the transcript
of the binding points, the caps of the searches, the weights `bindWeight` of the cell bindings
that ask no oracle, the region of the fixed placement, the header items `hdr` and `frame`, which
are free functions, and the last opening, which publishes a lane that the Rust omits.

The seed is drawn at the start of an attempt; the Rust draws it at the commitment of level 1
(`random_seed()`, `pcs/beep/mod.rs:1261`). Reading this game as the Rust's is a modelling step,
not a theorem: the seed is drawn independently of everything before the commitment of level 1,
so drawing it earlier does not change the joint law of what the attempt publishes. No Lean
statement proves this equivalence. -/
noncomputable def keyPlainRealGame (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
    (saltBlocks h₂) (plainSaltExpand h₂)
    (plainLayoutProver (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w))
    (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

/-- At the pruned check, `keyPlainRealGameChk` is `keyPlainRealGame`. -/
theorem keyPlainRealGameChk_pruned (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keyPlainRealGameChk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
        paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post =
      keyPlainRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post :=
  rfl

variable [chk : PublicCheck S] in
/-- `keyPlainSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keyPlainSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def keyPlainSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSimGame (blake2sPlainLayoutFormat₃ ((𝔏).plainRules.layout h₁ h₂) paths₁ paths₂)
    plainLeafBytes c
    ((uniform _).map (workSimViewChk₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps
      (𝔏).st₂.steps (𝔏).st₃.steps
      (wideSlices (P := P) ℰ Why D
        (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
      (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)) pre post

/-- **The simulated game at a key opening, with the first tree without salts.** `fsPlainSimGame`
on the simulator `workSimView₃` of `keySimGame`: it draws the digests of the first tree and
programs only the plain columns that the view opens. Neither a witness, nor a relation, nor the
source `Src` of the tables is an argument. -/
noncomputable def keyPlainSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainSimGameChk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
    paths₂ ser serO T cap bb stmt head hdr hdrO₁ hdrO₂ frame x c pre post

variable [chk : PublicCheck S] in
/-- `KeyPlainLeafLaw` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `KeyPlainLeafLaw` is the case `PublicCheck.pruned`. -/
def KeyPlainLeafLawChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (δv δp : ℝ≥0∞) : Prop :=
  (∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w).rows₁ ω j) =
          y} ≤ δv) ∧
    ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
      (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
      {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
        paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w).rows₁ ω i) =
        plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
          paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w).rows₁ ω
            j)} ≤ δp

/-- **The laws of the plain leaf inputs at a key opening.** Over the state of `keyPlainRealGame`,
the leaf input `plainLeafBytes` of column `j` of the first tree is a given value with probability
at most `δv`, and those of two different columns are equal with probability at most `δp`. An input
of `key_plain_rom_close_of_columnGuess`: the columns are `wideRows₁`, a function of the pads and the
tape, and `LeafRoom.leaf_value_prob_le`, `LeafRoom.leaf_pair_prob_le` bound these chances for
uniform pads. -/
def KeyPlainLeafLaw (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (δv δp : ℝ≥0∞) : Prop :=
  KeyPlainLeafLawChk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
    paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp

variable [chk : PublicCheck S] in
/-- `KeyPlainColumnGuess` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `KeyPlainColumnGuess` is the case `PublicCheck.pruned`. -/
def KeyPlainColumnGuessChk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) (εg : ℝ≥0∞) : Prop :=
  PlainColumnGuess plainLeafBytes
    (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
      paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w))
    (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃)
    (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂))
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j) εg

/-- **The guess of a closed plain column at a key opening.** `PlainColumnGuess` for the prover, the
stop rules, the test and the state of `keyPlainRealGame`, at the budget
`q₁ + blake2sPlainFoot … + q₃` of a query after the proof: for every law of a cache given the
view, within the budget on passing views, the chance that the cache holds the leaf input of a column
of the first tree that the view leaves closed is at most `εg` on average. The other input of
`key_plain_rom_close_of_columnGuess`; this is the form in which it is to be proved at a key. -/
def KeyPlainColumnGuess (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) (εg : ℝ≥0∞) : Prop :=
  KeyPlainColumnGuessChk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
    paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg

/-- The bound of `key_plain_rom_close_of_columnGuess`: the salts of the second tree from one seed
(`blake2sPlainSeedBound`), and `blake2sPlainBound` at the numbers of rounds of the three
stages of `keyWorkChains` (the squeezes and the rounds of the searches), with interactive error
`0`. -/
noncomputable def keyPlainBound (c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (δv δp εg : ℝ≥0∞) :
    ℝ≥0∞ :=
  blake2sPlainSeedBound h₂ c q₁ q₃ +
    blake2sPlainBound h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) c q₁ q₃ 0 δv δp εg

variable [chk : PublicCheck S] in
/-- `key_plain_rom_close_of_columnGuess` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `key_plain_rom_close_of_columnGuess` is the case
`PublicCheck.pruned`. -/
theorem key_plain_rom_close_of_columnGuess_chk
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLawChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuessChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁ hdrO₂ frame
        (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) := by
  have hN := (key_blocks_le (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁
    hdrO₂ frame (p := p) hO hT).trans hTt
  have hu : UInt64.size = 2 ^ 64 := rfl
  exact recovery_rust_plain_rom_close_of_columnGuess_chk (P := P) R₀.withPoints fq2 Novel.beta128 k
      h₁
    h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO 𝔏
    (keyWorkChains_valid cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hT.good hO hbb hstmt hhead
      hhdr hhdrO₁ hhdrO₂ hframe) Cm M₀ Sat TF (withPoints_hall R₀ hall₀) hq hser hserO hO.width
    𝔍₁ 𝔍₂ 𝔍₃ (by omega) (by omega) (by omega) hw c hleaf.1 hleaf.2 hrow hpre hpost

/-- **Zero knowledge at a key opening with the first tree without salts, given the two inputs
that are left.** For every geometry, placement and data layout, and every step list with given
sizes: `keyPlainRealGame` and `keyPlainSimGame` are within `keyPlainBound`, given
`KeyPlainLeafLaw` (`δv`, `δp`) and `KeyPlainColumnGuess` (`εg`). The other hypotheses are those of
`key_rom_successOnly_finite_security`, without the budgets of its closed form and without `L`,
`h128`, `k₀`, `hk₀`, `hkw` and `hg`, which prove the two inputs there.

It is `recovery_rust_plain_rom_close_of_columnGuess` at the layout `keyWorkChains`. The scope and
what still differs from the transcript of the Rust are those of
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`, except the salts of
the first tree, which this game does not have. -/
theorem key_plain_rom_close_of_columnGuess
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLaw R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuess R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁ hdrO₂ frame
        (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) :=
  key_plain_rom_close_of_columnGuess_chk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁
    Why D piv paths₁ paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀
    hq hser hserO hO hT hbb hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c hleaf hrow hpre
    hpost

/-! ### The pinned games are the games for any codes, any layout and any due rounds, at
`rustCnt`, `rustDec`, `keyWorkChains` and the gates -/

variable [chk : PublicCheck S] in
/-- `keyPlainRealGameChk` is `keyPlainRealGameAtChk` at the codes of `rustDecoder`, the layout
`keyWorkChains` and the gates. -/
theorem keyPlainRealGameChk_eq_at (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keyPlainRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post =
      keyPlainRealGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src rustCnt
        (rustDec fq2) 𝔏 (gateAt (𝔏).st₁.steps) (gateAt (𝔏).st₂.steps) (gateAt (𝔏).st₃.steps) Cm
        M₀ Sat x w c pre post := by
  unfold keyPlainRealGameChk keyPlainRealGameAtChk
  rw [workProverChkAt₃_gateAt, weaveRulesAt_gateAt, workGoodAt_gateAt]
  rfl

variable [chk : PublicCheck S] in
/-- `keyPlainSimGameChk` is `keyPlainSimGameAtChk` at the codes of `rustDecoder`, the layout
`keyWorkChains` and the gates. -/
theorem keyPlainSimGameChk_eq_at (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keyPlainSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb stmt
        head hdr hdrO₁ hdrO₂ frame x c pre post =
      keyPlainSimGameAtChk (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        rustCnt (rustDec fq2) 𝔏 (gateAt (𝔏).st₁.steps) (gateAt (𝔏).st₂.steps)
        (gateAt (𝔏).st₃.steps) x c pre post := by
  unfold keyPlainSimGameChk keyPlainSimGameAtChk
  rw [workSimViewChkAt₃_gateAt]
  rfl

variable [chk : PublicCheck S] in
/-- `KeyPlainLeafLawChk` is `KeyPlainLeafLawAtChk` at the codes of `rustDecoder`, the layout
`keyWorkChains` and the gates. -/
theorem keyPlainLeafLawChk_eq_at (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (δv δp : ℝ≥0∞) :
    KeyPlainLeafLawChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp =
      KeyPlainLeafLawAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src rustCnt
        (rustDec fq2) 𝔏 (gateAt (𝔏).st₁.steps) (gateAt (𝔏).st₂.steps) (gateAt (𝔏).st₃.steps) Cm
        M₀ Sat x w δv δp := by
  unfold KeyPlainLeafLawChk KeyPlainLeafLawAtChk
  rw [workProverChkAt₃_gateAt]
  rfl

variable [chk : PublicCheck S] in
/-- `KeyPlainColumnGuessChk` is `KeyPlainColumnGuessAtChk` at the codes of `rustDecoder`, the
layout `keyWorkChains` and the gates. -/
theorem keyPlainColumnGuessChk_eq_at (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) (εg : ℝ≥0∞) :
    KeyPlainColumnGuessChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg =
      KeyPlainColumnGuessAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        rustCnt (rustDec fq2) 𝔏 (gateAt (𝔏).st₁.steps) (gateAt (𝔏).st₂.steps)
        (gateAt (𝔏).st₃.steps) Cm M₀ Sat x w q₁ q₃ εg := by
  unfold KeyPlainColumnGuessChk KeyPlainColumnGuessAtChk
  rw [workProverChkAt₃_gateAt, weaveRulesAt_gateAt, workGoodAt_gateAt]
  rfl

omit [Fintype Fp] [Fintype Fq2] in
/-- `keyPlainBound` is `keyPlainBoundAt` at the codes of `rustDecoder` and the layout
`keyWorkChains`, by definition. -/
theorem keyPlainBound_eq_at (c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (δv δp εg : ℝ≥0∞) :
    keyPlainBound R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁ hdrO₂ frame
        (Fp := Fp) (p := p) c q₁ q₃ δv δp εg =
      keyPlainBoundAt R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ rustCnt (rustDec fq2) 𝔏 (Fp := Fp) (p := p) c q₁ q₃
        δv δp εg :=
  rfl

end Generic

/-! ## The keys -/

section Keys

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

section JoinSplit2

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128))

/-- **IronwoodJoinSplit with two inputs with the first tree without salts, given the two inputs that
are left.**
`key_plain_rom_close_of_columnGuess` at the parameters of
`joinSplit2_rom_successOnly_finite_security`: `Geometry.joinSplit2`, the layout `joinSplit2Layout`,
the pivots `joinSplit2Piv`, trees of `2 ^ 18` and `2 ^ 17` columns, caps `64`, wide challenges of
`64` blocks, the cap `128` of the searches that have none in the Rust and the bits `joinSplit2Bits`.
The games are `keyPlainRealGame` and `keyPlainSimGame` at these parameters, within `keyPlainBound`,
given `KeyPlainLeafLaw` and `KeyPlainColumnGuess` at these parameters. An intermediate statement:
`joinSplit2_plain_rom_close` (`PlainColumnKeys.lean`) discharges the two inputs, and
`joinSplit2_rom_successOnly_finite_security` (`KeyOpeningRomPlain.lean`) is the endpoint in closed
form. -/
theorem joinSplit2_plain_rom_close_of_columnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 joinSplit2Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLaw R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
        (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T 128
            joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuess R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
        joinSplit2_queries₁_le Why
        (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T 128
            joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
        (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T 128
            joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
        (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO T 128
            joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le T 128
        joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) := by
  have e : R₀.nh + Geometry.joinSplit2.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      119 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222 := by
    have h2 : Geometry.joinSplit2.pins = 2 := rfl
    omega
  exact key_plain_rom_close_of_columnGuess R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 joinSplit2Bits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO joinSplit2_openSized hT
    (fun i => (joinSplit2Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize hw c hleaf hrow hpre hpost

end JoinSplit2

section OrchardRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128))

/-- **OrchardRecovery with the first tree without salts, given the two inputs that are left.**
`key_plain_rom_close_of_columnGuess` at the parameters of
`orchardRecovery_rom_successOnly_finite_security`:
`Geometry.orchardRecovery`, the layout `orchardRecoveryLayout`, the pivots `orchardRecoveryPiv`,
trees of `2 ^ 18` and `2 ^ 17` columns, caps `64`, wide challenges of `64` blocks, the cap `128` of
the searches that have none in the Rust and the bits `recovery16Bits`. The games are
`keyPlainRealGame` and `keyPlainSimGame` at these parameters, within `keyPlainBound`, given
`KeyPlainLeafLaw` and `KeyPlainColumnGuess` at these parameters. An intermediate statement:
`orchardRecovery_plain_rom_close` (`PlainColumnKeys.lean`) discharges the two inputs, and
`orchardRecovery_rom_successOnly_finite_security` (`KeyOpeningRomPlain.lean`) is the endpoint
in closed form. -/
theorem orchardRecovery_plain_rom_close_of_columnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLaw R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
        orchardRecovery_queries₁_le Why
        (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO
            Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuess R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
        orchardRecovery_queries₁_le Why
        (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO
            Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
          orchardRecovery_queries₁_le Why
        (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO
            Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le
          Why
        (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO T
            128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le T
          128
        recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) := by
  have e : R₀.nh + Geometry.orchardRecovery.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      124 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227 := by
    have h2 : Geometry.orchardRecovery.pins = 2 := rfl
    omega
  exact key_plain_rom_close_of_columnGuess R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
        hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO orchardRecovery_openSized hT
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize hw c hleaf hrow hpre hpost

end OrchardRecovery

section SaplingRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128))

/-- **SaplingRecovery with the first tree without salts, given the two inputs that are left.**
`key_plain_rom_close_of_columnGuess` at the parameters of
`saplingRecovery_rom_successOnly_finite_security`:
`Geometry.saplingRecovery`, the layout `saplingRecoveryLayout`, the pivots `saplingRecoveryPiv`,
trees of `2 ^ 18` and `2 ^ 17` columns, caps `64`, wide challenges of `64` blocks, the cap `128` of
the searches that have none in the Rust and the bits `recovery16Bits`. The games are
`keyPlainRealGame` and `keyPlainSimGame` at these parameters, within `keyPlainBound`, given
`KeyPlainLeafLaw` and `KeyPlainColumnGuess` at these parameters. An intermediate statement:
`saplingRecovery_plain_rom_close` (`PlainColumnKeys.lean`) discharges the two inputs, and
`saplingRecovery_rom_successOnly_finite_security` (`KeyOpeningRomPlain.lean`) is the endpoint
in closed form. -/
theorem saplingRecovery_plain_rom_close_of_columnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 230) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLaw R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
        saplingRecovery_queries₁_le Why
        (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO
            Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuess R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
        saplingRecovery_queries₁_le Why
        (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO
            Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
          saplingRecovery_queries₁_le Why
        (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO
            Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le
          Why
        (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO T
            128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le T
          128
        recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) := by
  have e : R₀.nh + Geometry.saplingRecovery.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      127 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 230 := by
    have h2 : Geometry.saplingRecovery.pins = 2 := rfl
    omega
  exact key_plain_rom_close_of_columnGuess R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
        hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO saplingRecovery_openSized hT
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize hw c hleaf hrow hpre hpost

end SaplingRecovery

section JoinSplit5

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128))

/-- **IronwoodJoinSplit with five inputs with the first tree without salts, given the two inputs
that are left.**
`key_plain_rom_close_of_columnGuess` at the parameters of
`joinSplit5_rom_successOnly_finite_security`: `Geometry.joinSplit5`, the layout `joinSplit5Layout`,
the pivots `joinSplit5Piv`, trees of `2 ^ 19` and `2 ^ 18` columns, caps `64`, wide challenges of
`64` blocks, the cap `128` of the searches that have none in the Rust and the bits `recovery17Bits`.
The games are `keyPlainRealGame` and `keyPlainSimGame` at these parameters, within `keyPlainBound`,
given `KeyPlainLeafLaw` and `KeyPlainColumnGuess` at these parameters. An intermediate statement:
`joinSplit5_plain_rom_close` (`PlainColumnKeys.lean`) discharges the two inputs, and
`joinSplit5_rom_successOnly_finite_security` (`KeyOpeningRomPlain.lean`) is the endpoint in closed
form. -/
theorem joinSplit5_plain_rom_close_of_columnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery17Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLaw R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
        (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T 128
            recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuess R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
        joinSplit5_queries₁_le Why
        (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T 128
            recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
        (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T 128
            recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
        (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO T 128
            recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le T 128
        recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) := by
  have e : R₀.nh + Geometry.joinSplit5.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      124 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227 := by
    have h2 : Geometry.joinSplit5.pins = 2 := rfl
    omega
  exact key_plain_rom_close_of_columnGuess R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery17Bits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO joinSplit5_openSized hT
    (fun i => (recovery17Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize hw c hleaf hrow hpre hpost

end JoinSplit5

section KeySwitch

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))

/-- **The key switch with the first tree without salts, given the two inputs that are left.**
`key_plain_rom_close_of_columnGuess` at the parameters of
`keySwitch_rom_successOnly_finite_security`: `Geometry.keySwitch`, the layout `keySwitchLayout`, the
pivots `keySwitchPiv`, trees of `2 ^ 13` and `2 ^ 13` columns, caps `128`, wide challenges of `128`
blocks, the cap `128` of the searches that have none in the Rust and the bits `keySwitchBits`. The
games are `keyPlainRealGame` and `keyPlainSimGame` at these parameters, within `keyPlainBound`,
given `KeyPlainLeafLaw` and `KeyPlainColumnGuess` at these parameters. An intermediate statement:
`keySwitch_plain_rom_close` (`PlainColumnKeys.lean`) discharges the two inputs, and
`keySwitch_rom_successOnly_finite_security` (`KeyOpeningRomPlain.lean`) is the endpoint in closed
form. -/
theorem keySwitch_plain_rom_close_of_columnGuess
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitch.pins → F128)) (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {δv δp εg : ℝ≥0∞}
    (hleaf : KeyPlainLeafLaw R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le
        Why
        (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
            keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w δv δp)
    (hrow : KeyPlainColumnGuess R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le
        Why
        (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
            keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (keyPlainRealGame R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
        (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
            keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
        (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO T 128
            keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (keyPlainBound R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le T 128
        keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ δv δp εg) := by
  have e : R₀.nh + Geometry.keySwitch.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 130 +
      203 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370 := by
    have h2 : Geometry.keySwitch.pins = 2 := rfl
    omega
  exact key_plain_rom_close_of_columnGuess R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchBits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO keySwitch_openSized hT
    (fun i => (keySwitchBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize hw c hleaf hrow hpre hpost

end KeySwitch

end Keys

end Recovery

end PQZcash.Hinoki.ZK

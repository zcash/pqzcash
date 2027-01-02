module

public import PQZcash.Hinoki.ZK.Blake2sPlainBound
public import PQZcash.Hinoki.ZK.WorkChainsPlain
public import PQZcash.Hinoki.ZK.RecoveryRomWorkPlain
public import PQZcash.Hinoki.ZK.PlainColumnWork

@[expose] public section

/-!
# The hashed Recovery prover on the game whose first tree has no salts

`RecoveryRomWorkPlain.lean` has the hashed prover `workProver₃` of the decoder of the Rust in the
game `fsOpenSeededGame`, in which both trees are salted. In Hinoki the tree of level 0 has no
salts. This file puts the same prover, in the rules `plainRules` of a layout with several chains
(the first opening absorbed without salts), into the game `fsPlainSeededGame` with the leaves
`plainLeafBytes` and the salts of the second tree from one seed, and bounds its distance to the
simulated game `fsPlainSimGame` on `workSimView₃`.

## Results

* `recovery_rust_plain_rom_close_of_columnGuess`: the game of the Rust without salts at level 0 is
  within `blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound … 0 δv δp εg` of the simulated
  game, for the state drawn from the draws of the step list and the pads alone (no shadow
  blocks).

What is not discharged here: the laws `δv`, `δp` of the plain leaf inputs (`hv`, `hp`, of the
columns `wideRows₁` of the first tree), and `PlainColumnGuess` at the budget of a later query
(`hrow`, `εg`); `PlainColumnKeys.lean` discharges both at a key opening. The simulator of the
interactive run is `fullProver₃_forget_close` with error `0`, moved from the state with uniform
shadows to the state without by `openView_forget_shadow_free`.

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
open scoped ENNReal

section Coded

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)} (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)

local notation "ℰ" => codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge of the hashed Recovery prover on the game whose first tree has no salts,
given `PlainColumnGuess`, for any codes of the decoder and any due rounds.** The statement of
`recovery_rust_plain_rom_close_of_columnGuess_chk` for the decoder `codedDecoder cnt dec`, a
valid layout `L` and a prover that sends at rounds `due₁`, `due₂`, `due₃` with the laws
`DueLaws`: the game `fsPlainSeededGame` of `plainLayoutProver` of `workProverChkAt₃` in the
rules `L.plainRulesEnc enc`, with the stop rules `weaveRulesAt` and the public test `workGoodAt`, is
within `blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound … 0 δv δp εg` of `fsPlainSimGame`
on `workSimViewChkAt₃`. The bound is the same formula; the number of rounds of the first
stage in it is that of the codes `cnt`.

The case `rustCnt`, `rustDec`, `gateAt` is `recovery_rust_plain_rom_close_of_columnGuess_chk`.
The case `upperCnt`, `upperDec`, `firstAt` and a layout `L₀.atFirst f₁ f₂ f₃` is the order of
message and search and the challenge of 16 bytes of the Rust.

Conditional on `hL`, on the laws `hD₁`, `hD₂`, `hD₃` of the due rounds, on `TF : TableFacts` at
the laws of this decoder, and on `hv`, `hp`, `hrow` for this prover. Not claimed: that the
prover of the Rust is this prover; anything about the probability that an attempt passes.

This is the statement of `recovery_coded_plain_rom_close_of_columnGuessAt_chk` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `recovery_coded_plain_rom_close_of_columnGuessAt_chk` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk (L : WorkChainLayout)
    (hL : L.Valid) (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws L.st₁.steps due₁)
    (hD₂ : DueLaws L.st₂.steps due₂) (hD₃ : DueLaws L.st₃.steps due₃)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (ℰ).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {δv δp εg : ℝ≥0∞}
    (hv : ∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc
            enc)
            paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc
            enc)
            paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω i) =
          plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc)
              paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω j)} ≤ δp)
    (hrow : PlainColumnGuess plainLeafBytes
      (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc)
          paths₁
        paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
        L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w))
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh +
          (ℰ).np)).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
        fun ω => ((ω, default), default, default))
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
        ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂)
        (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc
            enc) paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w))
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
        (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh +
            (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ ((L.plainRulesEnc enc).layout h₁ h₂) paths₁ paths₂)
        plainLeafBytes c
        ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) pre post)
      (blake2sPlainSeedBound h₂ c q₁ q₃ +
        blake2sPlainBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0 δv δp εg) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  -- The facts on the decoder of the Rust: the simulator of the interactive run with uniform
  -- shadows, and the same runs whatever the shadows are.
  have hint₀ := fullProver₃_forget_close_chk (P := P) ℰ Why D piv paths₁ paths₂ ser serO
    (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) (L.plainRulesEnc enc) Cm M₀ Sat
        TF
    (codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p)
    (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (codedCode_squeezePos R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p hK₀)
    (codedDecoder_hall R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec hall) hq
    (width_le G K₀ K₁ hk (NeZero.pos k) _) (length_stage₁ G K₀ K₁ _) rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) hw
  have hsame : ∀ ω a t₂ t₃, SameRuns
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
        L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
        L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh +
          (ℰ).np)).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((ω, a), t₂, t₃) ((ω, default), default, default) :=
    fun ω a t₂ t₃ => workProverAt₃_sameRuns_coded_chk R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
      paths₂ ser serO Src cnt dec (L.plainRulesEnc enc) L.st₁.steps L.st₂.steps L.st₃.steps due₁
          due₂ due₃
      hD₁ hD₂ hD₃ J₁ J₂ J₃ Cm M₀ Sat hq hk x w _
      (fun _ hv => workGoodAt_stageOk₃ L.st₁.steps L.st₂.steps L.st₃.steps hv) ω a
      default t₂ default t₃ default
  -- From here on the widths of the stages are any lists: the numbers of rounds of the stop
  -- rules are then their sums without unfolding.
  generalize stage₁ G K₀ K₁ (R.nh + (ℰ).np) = ws₁ at *
  generalize stage₂ G K₀ = ws₂ at *
  generalize stage₃ G K₀ K₁ = ws₃ at *
  have hint₁ := hint_weaveAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (L.plainRulesEnc
      enc)
    (L.plainRulesEnc enc) paths₁ paths₂ _ _ _ _ _ _ _ hD₁ hD₂ hD₃ (good₀ := romGood₃ h₁ h₂)
    (g := romGood₃ h₁ h₂) (fun _ _ _ _ => rfl)
    (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃ _ _ hint₀
  have hgood : ∀ ω b₁ b₂ b₃, (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum
      ws₂.sum
      ws₃.sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).view ω b₁ b₂ b₃) = true
            →
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃).go₁ ω b₁ = true ∧
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃).go₂ ω b₁ b₂ = true := by
    unfold workProverChkAt₃ workLoopProverAt₃
    exact workGoodAt_go due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (L.plainRulesEnc enc)
      (L.plainRulesEnc enc) paths₁ paths₂ _ _ _ _ _ _ _ (good₀ := romGood₃ h₁ h₂) (g := romGood₃ h₁
          h₂) (fun
          _ _ _ _ => rfl)
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃
      (fullProver₃_go_chk (P := P) (Src := Src) (Kc := 𝒦) ℰ Why D piv paths₁ paths₂ ser serO
        ws₁ ws₂ ws₃ (L.plainRulesEnc enc) Cm M₀ Sat hq (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) x w)
  have hint : EventClose
      ((openView
        (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
            serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))).map
        (forgetView (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum
            ws₃.sum J₁ J₂
          J₃ (romGood₃ h₁ h₂))))
      ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO ws₁ ws₂ ws₃ L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) 0 := by
    rw [← openView_forget_shadow_free hgood default default default hsame]
    unfold workProverChkAt₃ workLoopProverAt₃
    exact hint₁
  have hS : OpenShape
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      L.rootOf blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs)
      (fun _ _ bs => L.seed₂ bs) (fun _ _ _ bs => L.seed₃ bs) := by
    unfold workProverChkAt₃ workLoopProverAt₃
    exact WorkChainLayout.openShape_plainEnc_weaveAt enc henc paths₁ paths₂ _ _ _ _ _ _ _ due₁ due₂
        due₃ hL
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃ hN₁ hN₂ hN₃ (fun _ _ => length_optSer_lt hser _)
      (fun _ _ _ => length_optSer_lt hser _)
      (fun _ _ _ _ => length_headMsg_lt _ _ _ (fun _ _ => length_optSer_lt hser _)
        (fun _ _ => length_optSer_lt hserO _) _ _ _)
  exact blake2s_plain_seeded_shape_close ((L.plainRulesEnc enc).layout h₁ h₂) paths₁ paths₂
    (plainLayoutProver
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)) L.rootOf
    (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
    hS.plainLayout c _ _ _ hgood hint hv hp hrow hpre hpost

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge of the hashed Recovery prover on the game whose first tree has no salts,
given `PlainColumnGuess`, for any widths of the rounds of the header and of the step list.**
The statement of `recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk` with the first stage
`stage₁Of G K₀ K₁ ws₀` for `stage₁`: the rounds of the header and of the step list squeeze the
numbers `ws₀` of blocks, each at least one and at most `k` (`hS`). The decoder reads block `0`
of such a round, so a later block of it is a block of the game that no coin reads and that
the transcript hashes as a squeeze. The bound is the same formula, with the squeezes of this
first stage. `recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk` is the case of rounds of
one squeeze (`stage₁Of_replicate`, `singles_replicate`).

The hypotheses and what is not claimed are those of that statement. Nothing says which block
of the transcript of the Rust is a block that no coin reads. -/
theorem recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk_of (L : WorkChainLayout)
    (hL : L.Valid) (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws L.st₁.steps due₁)
    (hD₂ : DueLaws L.st₂.steps due₂) (hD₃ : DueLaws L.st₃.steps due₃)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (ℰ).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    {ws₀ : List ℕ} (hS : Singles ws₀ (R.nh + (ℰ).np) k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁Of G K₀ K₁ ws₀).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {δv δp εg : ℝ≥0∞}
    (hv : ∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc
            enc)
            paths₁
          paths₂ ser serO 𝒦 (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc
            enc)
            paths₁
          paths₂ ser serO 𝒦 (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω i) =
          plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc)
              paths₁
          paths₂ ser serO 𝒦 (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω j)} ≤ δp)
    (hrow : PlainColumnGuess plainLeafBytes
      (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc)
          paths₁
        paths₂ ser serO 𝒦 (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁)
        L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w))
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁Of G K₀ K₁ ws₀)
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁Of G K₀ K₁ ws₀).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
        fun ω => ((ω, default), default, default))
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((stage₁Of G K₀ K₁ ws₀).sum + J₁)
        ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂)
        (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc
            enc) paths₁
          paths₂ ser serO 𝒦 (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w))
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁Of G K₀ K₁ ws₀)
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
        (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁Of G K₀ K₁ ws₀).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ ((L.plainRulesEnc enc).layout h₁ h₂) paths₁ paths₂)
        plainLeafBytes c
        ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO
          (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) pre post)
      (blake2sPlainSeedBound h₂ c q₁ q₃ +
        blake2sPlainBound h₁ h₂ ((stage₁Of G K₀ K₁ ws₀).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0 δv δp εg) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  -- The facts on the decoder of the Rust: the simulator of the interactive run with uniform
  -- shadows, and the same runs whatever the shadows are.
  have hl₁ : (stage₁Of G K₀ K₁ ws₀).length = R.nh + (ℰ).np + (G.lanes₀ + 1) := by
    rw [length_stage₁Of, hS.length]
  have hint₀ := fullProver₃_forget_close_chk (P := P) ℰ Why D piv paths₁ paths₂ ser serO
    (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁) (L.plainRulesEnc enc) Cm M₀ Sat
        TF
    (codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p)
    (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (codedCode_squeezePos_of R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p hK₀ hS.length)
    (codedDecoder_hall R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec hall) hq
    (width_le_of G K₀ K₁ hk (NeZero.pos k) hS.le) hl₁ rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) hw
  have hsame : ∀ ω a t₂ t₃, SameRuns
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
        L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁Of G K₀ K₁ ws₀)
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        (stage₁Of G K₀ K₁ ws₀) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
        L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁Of G K₀ K₁ ws₀)
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁Of G K₀ K₁ ws₀).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((ω, a), t₂, t₃) ((ω, default), default, default) :=
    fun ω a t₂ t₃ => workProverAt₃_sameRuns_coded_chk_of R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
      paths₂ ser serO Src cnt dec (L.plainRulesEnc enc) L.st₁.steps L.st₂.steps L.st₃.steps due₁
          due₂ due₃
      hD₁ hD₂ hD₃ J₁ J₂ J₃ Cm M₀ Sat hq hk hl₁ (wideGe_stage₁Of hS.length hS.pos) x w _
      (fun _ hv => workGoodAt_stageOk₃ L.st₁.steps L.st₂.steps L.st₃.steps hv) ω a
      default t₂ default t₃ default
  -- From here on the widths of the stages are any lists: the numbers of rounds of the stop
  -- rules are then their sums without unfolding.
  generalize stage₁Of G K₀ K₁ ws₀ = ws₁ at *
  generalize stage₂ G K₀ = ws₂ at *
  generalize stage₃ G K₀ K₁ = ws₃ at *
  have hint₁ := hint_weaveAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (L.plainRulesEnc
      enc)
    (L.plainRulesEnc enc) paths₁ paths₂ _ _ _ _ _ _ _ hD₁ hD₂ hD₃ (good₀ := romGood₃ h₁ h₂)
    (g := romGood₃ h₁ h₂) (fun _ _ _ _ => rfl)
    (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃ _ _ hint₀
  have hgood : ∀ ω b₁ b₂ b₃, (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum
      ws₂.sum
      ws₃.sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).view ω b₁ b₂ b₃) = true
            →
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃).go₁ ω b₁ = true ∧
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃).go₂ ω b₁ b₂ = true := by
    unfold workProverChkAt₃ workLoopProverAt₃
    exact workGoodAt_go due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (L.plainRulesEnc enc)
      (L.plainRulesEnc enc) paths₁ paths₂ _ _ _ _ _ _ _ (good₀ := romGood₃ h₁ h₂) (g := romGood₃ h₁
          h₂) (fun
          _ _ _ _ => rfl)
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃
      (fullProver₃_go_chk (P := P) (Src := Src) (Kc := 𝒦) ℰ Why D piv paths₁ paths₂ ser serO
        ws₁ ws₂ ws₃ (L.plainRulesEnc enc) Cm M₀ Sat hq (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) x w)
  have hint : EventClose
      ((openView
        (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
            serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))).map
        (forgetView (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum
            ws₃.sum J₁ J₂
          J₃ (romGood₃ h₁ h₂))))
      ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO ws₁ ws₂ ws₃ L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) 0 := by
    rw [← openView_forget_shadow_free hgood default default default hsame]
    unfold workProverChkAt₃ workLoopProverAt₃
    exact hint₁
  have hS : OpenShape
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      L.rootOf blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs)
      (fun _ _ bs => L.seed₂ bs) (fun _ _ _ bs => L.seed₃ bs) := by
    unfold workProverChkAt₃ workLoopProverAt₃
    exact WorkChainLayout.openShape_plainEnc_weaveAt enc henc paths₁ paths₂ _ _ _ _ _ _ _ due₁ due₂
        due₃ hL
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃ hN₁ hN₂ hN₃ (fun _ _ => length_optSer_lt hser _)
      (fun _ _ _ => length_optSer_lt hser _)
      (fun _ _ _ _ => length_headMsg_lt _ _ _ (fun _ _ => length_optSer_lt hser _)
        (fun _ _ => length_optSer_lt hserO _) _ _ _)
  exact blake2s_plain_seeded_shape_close ((L.plainRulesEnc enc).layout h₁ h₂) paths₁ paths₂
    (plainLayoutProver
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (L.plainRulesEnc enc) paths₁ paths₂ ser
          serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w)) L.rootOf
    (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
    hS.plainLayout c _ _ _ hgood hint hv hp hrow hpre hpost

variable [chk : PublicCheck S] in
/-- **Zero knowledge of the hashed Recovery prover on the game whose first tree has no salts,
given `PlainColumnGuess`, for any codes of the decoder and any due rounds.** The statement of
`recovery_rust_plain_rom_close_of_columnGuess_chk` for the decoder `codedDecoder cnt dec`, a
valid layout `L` and a prover that sends at rounds `due₁`, `due₂`, `due₃` with the laws
`DueLaws`: the game `fsPlainSeededGame` of `plainLayoutProver` of `workProverChkAt₃` in the
rules `L.plainRules`, with the stop rules `weaveRulesAt` and the public test `workGoodAt`, is
within `blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound … 0 δv δp εg` of `fsPlainSimGame`
on `workSimViewChkAt₃`. The bound is the same formula; the number of rounds of the first
stage in it is that of the codes `cnt`.

The case `rustCnt`, `rustDec`, `gateAt` is `recovery_rust_plain_rom_close_of_columnGuess_chk`.
The case `upperCnt`, `upperDec`, `firstAt` and a layout `L₀.atFirst f₁ f₂ f₃` is the order of
message and search and the challenge of 16 bytes of the Rust.

Conditional on `hL`, on the laws `hD₁`, `hD₂`, `hD₃` of the due rounds, on `TF : TableFacts` at
the laws of this decoder, and on `hv`, `hp`, `hrow` for this prover. Not claimed: that the
prover of the Rust is this prover; anything about the probability that an attempt passes. -/
theorem recovery_coded_plain_rom_close_of_columnGuessAt_chk (L : WorkChainLayout)
    (hL : L.Valid) (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws L.st₁.steps due₁)
    (hD₂ : DueLaws L.st₂.steps due₂) (hD₃ : DueLaws L.st₃.steps due₃)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (ℰ).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {δv δp εg : ℝ≥0∞}
    (hv : ∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules
            paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules
            paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω i) =
          plainLeafBytes ((workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w).rows₁ ω j)} ≤ δp)
    (hrow : PlainColumnGuess plainLeafBytes
      (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
        paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
        L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w))
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh +
          (ℰ).np)).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
        fun ω => ((ω, default), default, default))
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
        ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂)
        (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps due₁ due₂ due₃ x w))
        (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
        (workGoodAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh +
            (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ (L.plainRules.layout h₁ h₂) paths₁ paths₂)
        plainLeafBytes c
        ((uniform _).map (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) pre post)
      (blake2sPlainSeedBound h₂ c q₁ q₃ +
        blake2sPlainBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0 δv δp εg) := by
  apply recovery_coded_plainEnc_rom_close_of_columnGuessAt_chk
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hL => exact hL
  case hD₁ => exact hD₁
  case hD₂ => exact hD₂
  case hD₃ => exact hD₃
  case TF => exact TF
  case hall => exact hall
  case hq => exact hq
  case hser => exact hser
  case hserO => exact hserO
  case hk => exact hk
  case hN₁ => exact hN₁
  case hN₂ => exact hN₂
  case hN₃ => exact hN₃
  case hw => exact hw
  case hv => exact hv
  case hp => exact hp
  case hrow => exact hrow
  case hpre => exact hpre
  case hpost => exact hpost

end Coded

section Rust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

variable [chk : PublicCheck S] in
/-- `recovery_rust_plain_rom_close_of_columnGuess` for the check of a `PublicCheck`: the same
statement with `Decoder.goodChk` in place of `Decoder.good`.
`recovery_rust_plain_rom_close_of_columnGuess` is the case `PublicCheck.pruned`. -/
theorem recovery_rust_plain_rom_close_of_columnGuess_chk (L : WorkChainLayout) (hL : L.Valid)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (ℰ).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {δv δp εg : ℝ≥0∞}
    (hv : ∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω i) =
          plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω j)} ≤ δp)
    (hrow : PlainColumnGuess plainLeafBytes
      (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
        paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
        L.st₁.steps L.st₂.steps L.st₃.steps x w))
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
        fun ω => ((ω, default), default, default))
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
        ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂)
        (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w))
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ (L.plainRules.layout h₁ h₂) paths₁ paths₂)
        plainLeafBytes c
        ((uniform _).map (workSimViewChk₃ (P := P) ℰ Why D piv ser serO
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) pre post)
      (blake2sPlainSeedBound h₂ c q₁ q₃ +
        blake2sPlainBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0 δv δp εg) := by
  have key := recovery_coded_plain_rom_close_of_columnGuessAt_chk R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
    piv paths₁ paths₂ ser serO rustCnt (rustDec fq2) L hL (gateAt L.st₁.steps)
    (gateAt L.st₂.steps) (gateAt L.st₃.steps) (gateAt_laws _) (gateAt_laws _) (gateAt_laws _) Cm
    M₀ Sat TF hall hq hser hserO hk J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c (q₁ := q₁) (q₃ := q₃) (δv := δv)
    (δp := δp) (εg := εg) (pre := pre) (post := post)
  simp only [workProverChkAt₃_gateAt, weaveRulesAt_gateAt, workGoodAt_gateAt,
    workSimViewChkAt₃_gateAt] at key
  exact key hv hp hrow hpre hpost

/-- **Zero knowledge of the hashed Recovery prover on the game whose first tree has no salts,
given `PlainColumnGuess`.** For the decoder of the Rust and a valid layout `L` with several chains
and searches: the game `fsPlainSeededGame` of `plainLayoutProver` of `workProver₃` in the rules
`L.plainRules` (the first opening absorbed without salts, the leaves of the first tree
`plainLeafBytes`, the salts of the second tree from one seed), with the state drawn from the
draws of the step list and the pads and constant shadows, is within
`blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound … 0 δv δp εg` of `fsPlainSimGame` on
`workSimView₃`. The interactive error is `0`.

It exists to reduce the per-key statements on the game of the Rust without salts at level 0 to
the bounds `hv`, `hp` on the plain leaf inputs of the columns `wideRows₁`, and to
`PlainColumnGuess`. The other hypotheses are those of
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`. -/
theorem recovery_rust_plain_rom_close_of_columnGuess (L : WorkChainLayout) (hL : L.Valid)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (ℰ).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {δv δp εg : ℝ≥0∞}
    (hv : ∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω i) =
          plainLeafBytes ((workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω j)} ≤ δp)
    (hrow : PlainColumnGuess plainLeafBytes
      (plainLayoutProver (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
        paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
        L.st₁.steps L.st₂.steps L.st₃.steps x w))
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
        fun ω => ((ω, default), default, default))
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
        ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂)
        (plainLayoutProver (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w))
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ (L.plainRules.layout h₁ h₂) paths₁ paths₂)
        plainLeafBytes c
        ((uniform _).map (workSimView₃ (P := P) ℰ Why D piv ser serO
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) pre post)
      (blake2sPlainSeedBound h₂ c q₁ q₃ +
        blake2sPlainBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0 δv δp εg) :=
  recovery_rust_plain_rom_close_of_columnGuess_chk (chk := PublicCheck.pruned S) R fq2 β k h₁ h₂ K₀
    K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO L hL Cm M₀ Sat TF hall hq hser hserO hk J₁ J₂ J₃ hN₁
    hN₂ hN₃ hw c hv hp hrow hpre hpost

end Rust

end Recovery

end PQZcash.Hinoki.ZK

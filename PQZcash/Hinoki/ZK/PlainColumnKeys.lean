module

public import PQZcash.Hinoki.ZK.PlainColumnKey
public import PQZcash.Hinoki.ZK.KeyPlainRom
public import PQZcash.Hinoki.ZK.KeyOpeningRust

@[expose] public section

/-!
# The two inputs of the game without salts at level 0, at a key opening

`key_plain_rom_close_of_columnGuess` (`KeyPlainRom.lean`) bounds the distance between
`keyPlainRealGame` and `keyPlainSimGame` given two inputs: `KeyPlainLeafLaw` (the leaf inputs
of the plain columns are spread over the state) and `KeyPlainColumnGuess` (a closed plain column is
hard to guess from the view). This file proves both, for every geometry and placement with
`LeafRank.LeafRoom`, and states the games' distance at each key with the two inputs discharged.

## Results

* `key_plainLeafLaw`: `KeyPlainLeafLaw` with `δv = δp = |F128| ^ -16`. A plain column is
  `(lanesC lanes₀).map (columnAt β (bitsPoint β j) word)` of the committed word, so
  `LeafRoom.leaf_value_prob_le` and `LeafRoom.leaf_pair_prob_le` bound it; the leaf input
  determines the column (`plainLeafBytes_injective`).
* `key_plainColumnGuess_holds`: `KeyPlainColumnGuess` with
  `εg = qK · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))`, where
  `qK = q₁ ℓ + blake2sPlainFoot … ℓ + q₃ ℓ` at the leaf oracle `ℓ = merkleLeaf`. It is
  `key_plainColumnGuess` at the prover `plainLayoutProver` of `workProver₃` in `plainRules`, whose
  closed columns are not positions of the first opening (`mem_plainOpened_iff`).
* `joinSplit2_plain_rom_close`, …, `keySwitch_plain_rom_close`: at each key, the games are
  within `keyPlainBound`, with both inputs discharged (`<key>_plainLeafLaw`,
  `<key>_plainColumnGuess`).

* `key_plainLeafLawAt_chk`, `key_plainColumnGuessAt_holds_chk`: the two inputs for the games
  of `KeyPlainRom.lean` that take the codes of the decoder, the layout and the rounds at which
  the prover sends as parameters, with the same numbers. The two results above are their cases.

`KeyOpeningRomPlain.lean` puts `keyPlainBound` in closed form and states the per-key endpoints.
The closed-column reserve of the Rust (`closed_row_reserve`, `view_count + 16 ≤ PAD_WORDS`,
`pcs/beep/mod.rs:162-164` at `18b3a519`) is in no statement: the argument for a closed plain column
rests on `LeafRoom` of the placement and on the counts of the disclosed values.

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

/-- **The prover's leaf queries in the game without salts at level 0**: `2 ^ h₁` plain leaves
of the first tree and twice `2 ^ h₂` salted leaves of the second, whatever the numbers of
transcript queries. This is the prover's part of the budget at the leaf oracle in
`KeyPlainColumnGuess`, in closed form. -/
theorem blake2sPlainFoot_merkleLeaf (h₁ h₂ N₁ N₂ N₃ : ℕ) :
    blake2sPlainFoot h₁ h₂ N₁ N₂ N₃ .merkleLeaf = 2 ^ h₁ + 2 * 2 ^ h₂ := by
  have hne : Blake2sOracle.merkleLeaf ≠ Blake2sOracle.merkleNode := by decide
  have hne' : Blake2sOracle.merkleLeaf ≠ Blake2sOracle.transcript := by decide
  simp only [blake2sPlainFoot, plainFootprint, fsFootprint₃, Function.update_of_ne hne,
    ite_eq_right hne', ite_true]
  omega

/-- A column of the first tree is opened in the format without salts exactly when its position is
in the first opening or in the last. `key_plainColumnGuess_holds` uses it to show that a column the
format leaves closed is not a position of the first opening. -/
theorem mem_plainOpened_iff {h₁ h₂ : ℕ} (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (v : Blake2sView₃ h₁ h₂) (j : Fin (2 ^ h₁)) :
    j ∈ plainOpened (blake2sPlainLayoutFormat₃ lay paths₁ paths₂) v ↔
      Fin.castAdd (2 ^ h₂) j ∈ v.opened₁ ∨ Fin.castAdd (2 ^ h₂) j ∈ v.opened := by
  simp [plainOpened, blake2sPlainLayoutFormat₃]

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafView LeafRank Novel BlockField Fold Peel Level NovelCoins
open scoped ENNReal

attribute [local instance] zmodModule128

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
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

/-- The decoder, for any codes. -/
local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

/-- The layout of the chains. -/
local notation "𝔏" => L

set_option quotPrecheck false in
/-- The widths of the first stage. -/
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

/-- The widths of the second stage. -/
local notation "𝔚₂" => stage₂ G K₀

/-- The widths of the third stage. -/
local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
/-- The blocks of the searches of the first stage. -/
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the second stage. -/
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the third stage. -/
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
/-- **The leaf inputs of the plain columns are spread at a key opening, for any codes of the
decoder, any layout and any due rounds.** `KeyPlainEncLeafLawAtChk` with
`δv = δp = |F128| ^ -16`: the statement of `key_plainLeafLaw_chk` over the state of
`keyPlainEncRealGameAtChk`. The columns of the first tree are the encoding of the committed word,
which depends neither on the codes of the decoder, nor on the layout, nor on the rounds at
which the prover sends. Conditional on `Lr` (the room of the placement) and `hh₁`.

This is the statement of `key_plainLeafLawAt_chk` for any entries `enc` that the first opening adds
to the transcript: a function of the opening without its salts. `key_plainLeafLawAt_chk` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem key_plainEncLeafLawAt_chk (Lr : LeafRoom G S) (hh₁ : h₁ ≤ 128)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    KeyPlainEncLeafLawAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt
        dec L
      due₁ due₂ due₃ Cm M₀ Sat x w (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16)
      (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16) := by
  -- The word of a state, and a column as the map of `columnAt` over the lanes.
  have hrow : ∀ (s : ProverTape (sorts Fp Fq2) (kind p) (schedule p)) (pd : S.PadIdx → F128)
      (j : Fin (2 ^ h₁)),
      wideRows₁ (header := withPointsHeader header G.pins) Why D Src Cm M₀
          (rustCode (Hd := Hd × (Fin G.pins → F128)) (G := G) Novel.beta128 k h₁ h₂ K₀ K₁ hq₀
            hq₁) x w (s, pd) j =
        (lanesC G.lanes₀).map (columnAt Novel.beta128 (bitsPoint Novel.beta128 j)
          (D.E ((game (tableModel P Cm Src M₀)
            (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).data x w s) +
            LayoutS.P S pd)) :=
    fun s pd j => column₀_eq_map_columnAt Novel.beta128 _ (fun j => bitsPoint Novel.beta128 j)
      (rustCode_ev₀ Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁) _ j
  refine ⟨fun j y => ?_, fun i j hij => ?_⟩
  · rw [PMF.toOuterMeasure_map_apply]
    unfold prodLaw
    refine toOuterMeasure_bind_le fun s _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono fun pd hpd => ?_).trans
      (Lr.leaf_value_prob_le (bitsPoint Novel.beta128 j) (D.E ((game (tableModel P Cm Src M₀)
        (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).data x w s))
        (Function.invFun (fun t : Tab G.lanes₀ F128 => (lanesC G.lanes₀).map t)
          (Function.invFun plainLeafBytes y)))
    change plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins) Why D Src Cm M₀
      _ x w (s, pd) j) = y at hpd
    rw [hrow] at hpd
    change _ = _
    rw [← hpd, Function.leftInverse_invFun plainLeafBytes_injective,
      Function.leftInverse_invFun (map_lanesC_injective G.lanes₀)]
  · rw [PMF.toOuterMeasure_map_apply]
    unfold prodLaw
    refine toOuterMeasure_bind_le fun s _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hxx : bitsPoint Novel.beta128 i ≠ bitsPoint Novel.beta128 j := fun h =>
      hij (bitsPoint_fin_injective Novel.beta128 h₁ linearIndependent_beta128 hh₁ h)
    refine (MeasureTheory.measure_mono fun pd hpd => ?_).trans
      (Lr.leaf_pair_prob_le hxx (D.E ((game (tableModel P Cm Src M₀)
        (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).data x w s)))
    change plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins) Why D Src Cm M₀
      _ x w (s, pd) i) = plainLeafBytes (wideRows₁ (header := withPointsHeader header G.pins)
        Why D Src Cm M₀ _ x w (s, pd) j) at hpd
    rw [hrow, hrow] at hpd
    exact map_lanesC_injective G.lanes₀ (plainLeafBytes_injective hpd)

variable [chk : PublicCheck S] in
/-- **The leaf inputs of the plain columns are spread at a key opening, for any codes of the
decoder, any layout and any due rounds.** `KeyPlainLeafLawAtChk` with
`δv = δp = |F128| ^ -16`: the statement of `key_plainLeafLaw_chk` over the state of
`keyPlainRealGameAtChk`. The columns of the first tree are the encoding of the committed word,
which depends neither on the codes of the decoder, nor on the layout, nor on the rounds at
which the prover sends. Conditional on `Lr` (the room of the placement) and `hh₁`. -/
theorem key_plainLeafLawAt_chk (Lr : LeafRoom G S) (hh₁ : h₁ ≤ 128)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    KeyPlainLeafLawAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt dec L
      due₁ due₂ due₃ Cm M₀ Sat x w (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16)
      (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16) := by
  apply key_plainEncLeafLawAt_chk plainOpeningEntries
  case Lr => exact Lr
  case hh₁ => exact hh₁

variable [chk : PublicCheck S] in
/-- **A closed plain column is hard to guess from the view at a key opening, for any codes of
the decoder, any layout and any due rounds.** `KeyPlainEncColumnGuessAtChk` at every budget `q₁`,
`q₃` of the observer, with the `εg` of `key_plainColumnGuess_holds_chk`:
`qK · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))` where
`qK = q₁ ℓ + (2 ^ h₁ + 2 · 2 ^ h₂) + q₃ ℓ` at the leaf oracle `ℓ`. The number does not depend
on the codes, the layout or the rounds. It is `key_plainColumnGuessAt_chk` at the prover
`plainLayoutProver` of `workProverChkAt₃` in the rules `plainRulesEnc enc` of `L`. Conditional on
the
laws `hD₁`, `hD₂`, `hD₃` of the due rounds, and on `Lr`, `hh₁`, `hkw` and `hq` as there.

This is the statement of `key_plainColumnGuessAt_holds_chk` for any entries `enc` that the first
opening adds to the transcript: a function of the opening without its salts.
`key_plainColumnGuessAt_holds_chk` is the case `plainOpeningEntries`, one string for each field
element and each sibling; `rustOpeningEntries` is the framing of the Rust before #1511, the opened
rows as one string and then the siblings as one; `rustRowsOpeningEntries`, the rows alone, is that
of the Rust at `2e9acf38a`. The statement says nothing of which entries the prover of the Rust
absorbs. -/
theorem key_plainEncColumnGuessAt_holds_chk (hD₁ : DueLaws L.st₁.steps due₁)
    (hD₂ : DueLaws L.st₂.steps due₂) (hD₃ : DueLaws L.st₃.steps due₃) (Lr : LeafRoom G S)
    (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainEncColumnGuessAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        cnt dec
      L due₁ due₂ due₃ Cm M₀ Sat x w q₁ q₃
      ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) *
        ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
          ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  have h := key_plainColumnGuessAt_chk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
    Src Cm M₀ Sat ((𝔏).plainRulesEnc enc) (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps 𝔍₁ 𝔍₂ 𝔍₃ x w 𝔚₁
        𝔚₂ 𝔚₃
    cnt dec due₁ due₂ due₃ hD₁ hD₂ hD₃
    (plainLayoutProver (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ((𝔏).plainRulesEnc enc)
        paths₁
      paths₂ ser serO (rustCode (Hd := Hd × (Fin G.pins → F128)) (G := G) Novel.beta128 k h₁ h₂
        K₀ K₁ hq₀ hq₁) 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps due₁ due₂ due₃ x w))
    rfl rfl (fun v j hj h => hj ((mem_plainOpened_iff _ _ _ v j).mpr (Or.inl h))) plainLeafBytes
    plainLeafBytes_injective Lr hh₁ k₀ hk₀ hkw hq rfl rfl rfl
    (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((𝔚₁).sum + 𝔍₁) ((𝔚₂).sum + 𝔍₂) ((𝔚₃).sum + 𝔍₃) j +
      q₃ j)
  rwa [blake2sPlainFoot_merkleLeaf] at h

variable [chk : PublicCheck S] in
/-- **A closed plain column is hard to guess from the view at a key opening, for any codes of
the decoder, any layout and any due rounds.** `KeyPlainColumnGuessAtChk` at every budget `q₁`,
`q₃` of the observer, with the `εg` of `key_plainColumnGuess_holds_chk`:
`qK · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))` where
`qK = q₁ ℓ + (2 ^ h₁ + 2 · 2 ^ h₂) + q₃ ℓ` at the leaf oracle `ℓ`. The number does not depend
on the codes, the layout or the rounds. It is `key_plainColumnGuessAt_chk` at the prover
`plainLayoutProver` of `workProverChkAt₃` in the rules `plainRules` of `L`. Conditional on the
laws `hD₁`, `hD₂`, `hD₃` of the due rounds, and on `Lr`, `hh₁`, `hkw` and `hq` as there. -/
theorem key_plainColumnGuessAt_holds_chk (hD₁ : DueLaws L.st₁.steps due₁)
    (hD₂ : DueLaws L.st₂.steps due₂) (hD₃ : DueLaws L.st₃.steps due₃) (Lr : LeafRoom G S)
    (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuessAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt dec
      L due₁ due₂ due₃ Cm M₀ Sat x w q₁ q₃
      ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) *
        ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
          ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  apply key_plainEncColumnGuessAt_holds_chk plainOpeningEntries
  case hD₁ => exact hD₁
  case hD₂ => exact hD₂
  case hD₃ => exact hD₃
  case Lr => exact Lr
  case hh₁ => exact hh₁
  case hk₀ => exact hk₀
  case hkw => exact hkw
  case hq => exact hq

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
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- The decoder of the endpoints. -/
local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The layout of the chains of the endpoints. -/
local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
/-- The widths of the first stage. -/
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

/-- The widths of the second stage. -/
local notation "𝔚₂" => stage₂ G K₀

/-- The widths of the third stage. -/
local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
/-- The blocks of the searches of the first stage. -/
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the second stage. -/
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the third stage. -/
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
/-- `key_plainLeafLaw` for the check of a `PublicCheck`: the same statement with `Decoder.goodChk`
in place of `Decoder.good`. `key_plainLeafLaw` is the case `PublicCheck.pruned`. -/
theorem key_plainLeafLaw_chk (L : LeafRoom G S) (hh₁ : h₁ ≤ 128)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    KeyPlainLeafLawChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
      stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16)
      (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16) := by
  rw [keyPlainLeafLawChk_eq_at]
  exact key_plainLeafLawAt_chk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
    rustCnt (rustDec fq2) _ _ _ _ L hh₁ Cm M₀ Sat x w

/-- **The leaf inputs of the plain columns are spread at a key opening.** Over the state of
`keyPlainRealGame`, the leaf input `plainLeafBytes` of a column of the first tree is a given value
with probability at most `|F128| ^ -16`, and those of two different columns are equal with
probability at most `|F128| ^ -16`: `KeyPlainLeafLaw` with these numbers. A column is the encoding
of the committed word at the point `bitsPoint β j` of its index (`rustCode_ev₀`), so these are
`LeafRoom.leaf_value_prob_le` and `LeafRoom.leaf_pair_prob_le` for each prover's tape. Conditional
on `L` (the room of the placement) and `hh₁` (the indices of the columns are distinct points). -/
theorem key_plainLeafLaw (L : LeafRoom G S) (hh₁ : h₁ ≤ 128)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    KeyPlainLeafLaw R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
      stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16)
      (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16) :=
  key_plainLeafLaw_chk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
    paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame L hh₁ Cm M₀ Sat x w

variable [chk : PublicCheck S] in
/-- `key_plainColumnGuess_holds` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `key_plainColumnGuess_holds` is the case
`PublicCheck.pruned`. -/
theorem key_plainColumnGuess_holds_chk (L : LeafRoom G S) (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀)
    (hk₀ : (k₀ : ℕ) = 0) (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuessChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb
      stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃
      ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) *
        ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
          ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  rw [keyPlainColumnGuessChk_eq_at]
  exact key_plainColumnGuessAt_holds_chk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
    Src rustCnt (rustDec fq2) _ _ _ _ (gateAt_laws _) (gateAt_laws _) (gateAt_laws _) L hh₁ k₀ hk₀
    hkw hq Cm M₀ Sat x w q₁ q₃

/-- **A closed plain column is hard to guess from the view at a key opening.** `KeyPlainColumnGuess`
at every budget `q₁`, `q₃` of the observer, with
`εg = qK · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))` where
`qK = q₁ ℓ + (2 ^ h₁ + 2 · 2 ^ h₂) + q₃ ℓ` is the budget at the leaf oracle `ℓ` (the prover's
own leaf queries are `blake2sPlainFoot_merkleLeaf`). It is `key_plainColumnGuess` at the prover
`plainLayoutProver` of `workProver₃` in the rules `plainRules`: its view and its columns are those
of `workProver₃`, a column that its format leaves closed is not a position of the first opening
(`mem_plainOpened_iff`), and the leaf input determines the column (`plainLeafBytes_injective`).
Conditional on `L`, `hh₁`, `hkw` (no group wider than `k`) and `hq`. -/
theorem key_plainColumnGuess_holds (L : LeafRoom G S) (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀)
    (hk₀ : (k₀ : ℕ) = 0) (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuess R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
      stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃
      ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) *
        ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
          ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) :=
  key_plainColumnGuess_holds_chk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
    piv paths₁ paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame L hh₁ k₀ hk₀ hkw hq Cm
    M₀ Sat x w q₁ q₃

end Generic

/-! ## The keys -/

section Keys

/-- The inverse of the size of the field `F128`. -/
local notation "𝔠" => ((Fintype.card F128 : ℝ≥0∞)⁻¹)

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

/-- **The leaf inputs of the plain columns are spread at IronwoodJoinSplit with two inputs**:
`KeyPlainLeafLaw` with `δv = δp = |F128| ^ -16`. `key_plainLeafLaw` at the parameters of
`joinSplit2_plain_rom_close_of_columnGuess`, with the room `joinSplit2_leafRoom`. -/
theorem joinSplit2_plainLeafLaw
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    KeyPlainLeafLaw R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
      (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T 128
      joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (𝔠 ^ 16) (𝔠 ^ 16) :=
  key_plainLeafLaw R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T 128
    joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame joinSplit2_leafRoom (by norm_num) Cm M₀ Sat x w

/-- **A closed plain column is hard to guess at IronwoodJoinSplit with two inputs**:
`KeyPlainColumnGuess` with `εg = (q₁ ℓ + 2 ^ 18 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 23 · |F128| ^ -8` at the
leaf oracle `ℓ`. `key_plainColumnGuess_holds` at the parameters of
`joinSplit2_plain_rom_close_of_columnGuess`: `2 ^ 18` closed columns at most, `2 ^ 5` for the pins
and the DEEP points of the first lane, and `8` field coins outside them, with the room
`joinSplit2_leafRoom` and the widths of `joinSplit2_squeezes`. -/
theorem joinSplit2_plainColumnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuess R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
      (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T 128
      joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ ((q₁ .merkleLeaf + (2 ^ 18
      + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 23 * 𝔠 ^ 8)) := by
  have h0 : 0 < Geometry.joinSplit2.lanes₀ := by decide
  have h := key_plainColumnGuess_holds R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁
    paths₂ ser serO Src T 128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame joinSplit2_leafRoom (by
    norm_num) ⟨0, h0⟩ rfl (joinSplit2_squeezes 0).2.2.2 (by decide) Cm M₀ Sat x w q₁ q₃
  have e : ((2 ^ 18 : ℕ) : ℝ≥0∞) *
      (2 ^ (Geometry.joinSplit2.pins + Geometry.joinSplit2.deep₀ ⟨0, h0⟩) *
        𝔠 ^ 2 ^ (Geometry.joinSplit2.lanes₀ - 1)) =
      2 ^ 23 * 𝔠 ^ 8 := by
    rw [show Geometry.joinSplit2.pins + Geometry.joinSplit2.deep₀ ⟨0, h0⟩ = 5 from rfl,
      show 2 ^ (Geometry.joinSplit2.lanes₀ - 1) = 8 from rfl]
    push_cast
    ring
  rwa [e] at h

/-- **IronwoodJoinSplit with two inputs with the first tree without salts.** The games
`keyPlainRealGame` and `keyPlainSimGame` at the parameters of
`joinSplit2_plain_rom_close_of_columnGuess` are within `keyPlainBound` at `δv = δp = |F128| ^ -16`
and `εg = (q₁ ℓ + 2 ^ 18 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 23 · |F128| ^ -8`:
`joinSplit2_plain_rom_close_of_columnGuess` with its two inputs `joinSplit2_plainLeafLaw` and
`joinSplit2_plainColumnGuess`. The hypotheses are those of
`joinSplit2_plain_rom_close_of_columnGuess` without the two inputs. -/
theorem joinSplit2_plain_rom_close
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
    {q₁ q₃ : Blake2sOracle → ℕ}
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
        joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ (𝔠 ^ 16)
        (𝔠 ^ 16)
        ((q₁ .merkleLeaf + (2 ^ 18 + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 23 * 𝔠 ^ 8))) :=
  joinSplit2_plain_rom_close_of_columnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hTt hsize hw c
    (joinSplit2_plainLeafLaw fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
      hblocks Cm M₀ Sat x w)
    (joinSplit2_plainColumnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
      Src hblocks Cm M₀ Sat x w q₁ q₃) hpre hpost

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

/-- **The leaf inputs of the plain columns are spread at OrchardRecovery**: `KeyPlainLeafLaw` with
`δv = δp = |F128| ^ -16`. `key_plainLeafLaw` at the parameters of
`orchardRecovery_plain_rom_close_of_columnGuess`, with the room `orchardRecovery_leafRoom`. -/
theorem orchardRecovery_plainLeafLaw
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    KeyPlainLeafLaw R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le
      Why (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO
      Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (𝔠 ^ 16) (𝔠 ^ 16) :=
  key_plainLeafLaw R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
    (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO Src T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame orchardRecovery_leafRoom (by norm_num) Cm M₀
    Sat x w

/-- **A closed plain column is hard to guess at OrchardRecovery**: `KeyPlainColumnGuess` with
`εg = (q₁ ℓ + 2 ^ 18 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 23 · |F128| ^ -8` at the leaf oracle `ℓ`.
`key_plainColumnGuess_holds` at the parameters of `orchardRecovery_plain_rom_close_of_columnGuess`:
`2 ^ 18` closed columns at most, `2 ^ 5` for the pins and the DEEP points of the first lane, and `8`
field coins outside them, with the room `orchardRecovery_leafRoom` and the widths of
`orchardRecovery_squeezes`. -/
theorem orchardRecovery_plainColumnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuess R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
      orchardRecovery_queries₁_le
      Why (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO
      Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ ((q₁ .merkleLeaf
      + (2 ^ 18 + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 23 * 𝔠 ^ 8)) := by
  have h0 : 0 < Geometry.orchardRecovery.lanes₀ := by decide
  have h := key_plainColumnGuess_holds R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why (orchardRecoveryLayout p P.witnessWords hblocks)
    orchardRecoveryPiv paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂
    frame orchardRecovery_leafRoom (by norm_num) ⟨0, h0⟩ rfl (orchardRecovery_squeezes 0).2.2.2 (by
    decide) Cm M₀ Sat x w q₁ q₃
  have e : ((2 ^ 18 : ℕ) : ℝ≥0∞) *
      (2 ^ (Geometry.orchardRecovery.pins + Geometry.orchardRecovery.deep₀ ⟨0, h0⟩) *
        𝔠 ^ 2 ^ (Geometry.orchardRecovery.lanes₀ - 1)) =
      2 ^ 23 * 𝔠 ^ 8 := by
    rw [show Geometry.orchardRecovery.pins + Geometry.orchardRecovery.deep₀ ⟨0, h0⟩ = 5 from rfl,
      show 2 ^ (Geometry.orchardRecovery.lanes₀ - 1) = 8 from rfl]
    push_cast
    ring
  rwa [e] at h

/-- **OrchardRecovery with the first tree without salts.** The games `keyPlainRealGame` and
`keyPlainSimGame` at the parameters of `orchardRecovery_plain_rom_close_of_columnGuess` are within
`keyPlainBound` at `δv = δp = |F128| ^ -16` and
`εg = (q₁ ℓ + 2 ^ 18 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 23 · |F128| ^ -8`:
`orchardRecovery_plain_rom_close_of_columnGuess` with its two inputs `orchardRecovery_plainLeafLaw`
and `orchardRecovery_plainColumnGuess`. The hypotheses are those of
`orchardRecovery_plain_rom_close_of_columnGuess` without the two inputs. -/
theorem orchardRecovery_plain_rom_close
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
    {q₁ q₃ : Blake2sOracle → ℕ}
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
        recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ (𝔠 ^ 16)
        (𝔠 ^ 16)
        ((q₁ .merkleLeaf + (2 ^ 18 + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 23 * 𝔠 ^ 8))) :=
  orchardRecovery_plain_rom_close_of_columnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hTt hsize hw c
    (orchardRecovery_plainLeafLaw fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO Src hblocks Cm M₀ Sat x w)
    (orchardRecovery_plainColumnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO Src hblocks Cm M₀ Sat x w q₁ q₃) hpre hpost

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

/-- **The leaf inputs of the plain columns are spread at SaplingRecovery**: `KeyPlainLeafLaw` with
`δv = δp = |F128| ^ -16`. `key_plainLeafLaw` at the parameters of
`saplingRecovery_plain_rom_close_of_columnGuess`, with the room `saplingRecovery_leafRoom`. -/
theorem saplingRecovery_plainLeafLaw
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    KeyPlainLeafLaw R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le
      Why (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO
      Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (𝔠 ^ 16) (𝔠 ^ 16) :=
  key_plainLeafLaw R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
    (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO Src T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame saplingRecovery_leafRoom (by norm_num) Cm M₀
    Sat x w

/-- **A closed plain column is hard to guess at SaplingRecovery**: `KeyPlainColumnGuess` with
`εg = (q₁ ℓ + 2 ^ 18 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 23 · |F128| ^ -8` at the leaf oracle `ℓ`.
`key_plainColumnGuess_holds` at the parameters of `saplingRecovery_plain_rom_close_of_columnGuess`:
`2 ^ 18` closed columns at most, `2 ^ 5` for the pins and the DEEP points of the first lane, and `8`
field coins outside them, with the room `saplingRecovery_leafRoom` and the widths of
`saplingRecovery_squeezes`. -/
theorem saplingRecovery_plainColumnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuess R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
      saplingRecovery_queries₁_le
      Why (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO
      Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ ((q₁ .merkleLeaf
      + (2 ^ 18 + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 23 * 𝔠 ^ 8)) := by
  have h0 : 0 < Geometry.saplingRecovery.lanes₀ := by decide
  have h := key_plainColumnGuess_holds R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why (saplingRecoveryLayout p P.witnessWords hblocks)
    saplingRecoveryPiv paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂
    frame saplingRecovery_leafRoom (by norm_num) ⟨0, h0⟩ rfl (saplingRecovery_squeezes 0).2.2.2 (by
    decide) Cm M₀ Sat x w q₁ q₃
  have e : ((2 ^ 18 : ℕ) : ℝ≥0∞) *
      (2 ^ (Geometry.saplingRecovery.pins + Geometry.saplingRecovery.deep₀ ⟨0, h0⟩) *
        𝔠 ^ 2 ^ (Geometry.saplingRecovery.lanes₀ - 1)) =
      2 ^ 23 * 𝔠 ^ 8 := by
    rw [show Geometry.saplingRecovery.pins + Geometry.saplingRecovery.deep₀ ⟨0, h0⟩ = 5 from rfl,
      show 2 ^ (Geometry.saplingRecovery.lanes₀ - 1) = 8 from rfl]
    push_cast
    ring
  rwa [e] at h

/-- **SaplingRecovery with the first tree without salts.** The games `keyPlainRealGame` and
`keyPlainSimGame` at the parameters of `saplingRecovery_plain_rom_close_of_columnGuess` are within
`keyPlainBound` at `δv = δp = |F128| ^ -16` and
`εg = (q₁ ℓ + 2 ^ 18 + 2 · 2 ^ 17 + q₃ ℓ) · 2 ^ 23 · |F128| ^ -8`:
`saplingRecovery_plain_rom_close_of_columnGuess` with its two inputs `saplingRecovery_plainLeafLaw`
and `saplingRecovery_plainColumnGuess`. The hypotheses are those of
`saplingRecovery_plain_rom_close_of_columnGuess` without the two inputs. -/
theorem saplingRecovery_plain_rom_close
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
    {q₁ q₃ : Blake2sOracle → ℕ}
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
        recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ (𝔠 ^ 16)
        (𝔠 ^ 16)
        ((q₁ .merkleLeaf + (2 ^ 18 + 2 * 2 ^ 17) + q₃ .merkleLeaf : ℕ) * (2 ^ 23 * 𝔠 ^ 8))) :=
  saplingRecovery_plain_rom_close_of_columnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hTt hsize hw c
    (saplingRecovery_plainLeafLaw fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO Src hblocks Cm M₀ Sat x w)
    (saplingRecovery_plainColumnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
      serO Src hblocks Cm M₀ Sat x w q₁ q₃) hpre hpost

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

/-- **The leaf inputs of the plain columns are spread at IronwoodJoinSplit with five inputs**:
`KeyPlainLeafLaw` with `δv = δp = |F128| ^ -16`. `key_plainLeafLaw` at the parameters of
`joinSplit5_plain_rom_close_of_columnGuess`, with the room `joinSplit5_leafRoom`. -/
theorem joinSplit5_plainLeafLaw
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    KeyPlainLeafLaw R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
      (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T 128
      recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (𝔠 ^ 16) (𝔠 ^ 16) :=
  key_plainLeafLaw R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
    (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T 128
    recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame joinSplit5_leafRoom (by norm_num) Cm M₀ Sat x w

/-- **A closed plain column is hard to guess at IronwoodJoinSplit with five inputs**:
`KeyPlainColumnGuess` with `εg = (q₁ ℓ + 2 ^ 19 + 2 · 2 ^ 18 + q₃ ℓ) · 2 ^ 24 · |F128| ^ -8` at the
leaf oracle `ℓ`. `key_plainColumnGuess_holds` at the parameters of
`joinSplit5_plain_rom_close_of_columnGuess`: `2 ^ 19` closed columns at most, `2 ^ 5` for the pins
and the DEEP points of the first lane, and `8` field coins outside them, with the room
`joinSplit5_leafRoom` and the widths of `joinSplit5_squeezes`. -/
theorem joinSplit5_plainColumnGuess
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuess R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
      (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T 128
      recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ ((q₁ .merkleLeaf + (2 ^ 19
      + 2 * 2 ^ 18) + q₃ .merkleLeaf : ℕ) * (2 ^ 24 * 𝔠 ^ 8)) := by
  have h0 : 0 < Geometry.joinSplit5.lanes₀ := by decide
  have h := key_plainColumnGuess_holds R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁
    paths₂ ser serO Src T 128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame joinSplit5_leafRoom (by
    norm_num) ⟨0, h0⟩ rfl (joinSplit5_squeezes 0).2.2.2 (by decide) Cm M₀ Sat x w q₁ q₃
  have e : ((2 ^ 19 : ℕ) : ℝ≥0∞) *
      (2 ^ (Geometry.joinSplit5.pins + Geometry.joinSplit5.deep₀ ⟨0, h0⟩) *
        𝔠 ^ 2 ^ (Geometry.joinSplit5.lanes₀ - 1)) =
      2 ^ 24 * 𝔠 ^ 8 := by
    rw [show Geometry.joinSplit5.pins + Geometry.joinSplit5.deep₀ ⟨0, h0⟩ = 5 from rfl,
      show 2 ^ (Geometry.joinSplit5.lanes₀ - 1) = 8 from rfl]
    push_cast
    ring
  rwa [e] at h

/-- **IronwoodJoinSplit with five inputs with the first tree without salts.** The games
`keyPlainRealGame` and `keyPlainSimGame` at the parameters of
`joinSplit5_plain_rom_close_of_columnGuess` are within `keyPlainBound` at `δv = δp = |F128| ^ -16`
and `εg = (q₁ ℓ + 2 ^ 19 + 2 · 2 ^ 18 + q₃ ℓ) · 2 ^ 24 · |F128| ^ -8`:
`joinSplit5_plain_rom_close_of_columnGuess` with its two inputs `joinSplit5_plainLeafLaw` and
`joinSplit5_plainColumnGuess`. The hypotheses are those of
`joinSplit5_plain_rom_close_of_columnGuess` without the two inputs. -/
theorem joinSplit5_plain_rom_close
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
    {q₁ q₃ : Blake2sOracle → ℕ}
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
        recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ (𝔠 ^ 16)
        (𝔠 ^ 16)
        ((q₁ .merkleLeaf + (2 ^ 19 + 2 * 2 ^ 18) + q₃ .merkleLeaf : ℕ) * (2 ^ 24 * 𝔠 ^ 8))) :=
  joinSplit5_plain_rom_close_of_columnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hTt hsize hw c
    (joinSplit5_plainLeafLaw fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
      hblocks Cm M₀ Sat x w)
    (joinSplit5_plainColumnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
      Src hblocks Cm M₀ Sat x w q₁ q₃) hpre hpost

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

/-- **The leaf inputs of the plain columns are spread at the key switch**: `KeyPlainLeafLaw` with
`δv = δp = |F128| ^ -16`. `key_plainLeafLaw` at the parameters of
`keySwitch_plain_rom_close_of_columnGuess`, with the room `keySwitch_leafRoom`. -/
theorem keySwitch_plainLeafLaw
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitch.pins → F128)) (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    KeyPlainLeafLaw R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
      (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
      keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w (𝔠 ^ 16) (𝔠 ^ 16) :=
  key_plainLeafLaw R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame keySwitch_leafRoom (by norm_num) Cm M₀ Sat x w

/-- **A closed plain column is hard to guess at the key switch**: `KeyPlainColumnGuess` with
`εg = (q₁ ℓ + 2 ^ 13 + 2 · 2 ^ 13 + q₃ ℓ) · 2 ^ 18 · |F128| ^ -8` at the leaf oracle `ℓ`.
`key_plainColumnGuess_holds` at the parameters of `keySwitch_plain_rom_close_of_columnGuess`:
`2 ^ 13` closed columns at most, `2 ^ 5` for the pins and the DEEP points of the first lane, and `8`
field coins outside them, with the room `keySwitch_leafRoom` and the widths of `keySwitch_squeezes`.
-/
theorem keySwitch_plainColumnGuess
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitch.pins → F128)) (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (q₁ q₃ : Blake2sOracle → ℕ) :
    KeyPlainColumnGuess R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
      (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
      keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w q₁ q₃ ((q₁ .merkleLeaf + (2 ^ 13 +
      2 * 2 ^ 13) + q₃ .merkleLeaf : ℕ) * (2 ^ 18 * 𝔠 ^ 8)) := by
  have h0 : 0 < Geometry.keySwitch.lanes₀ := by decide
  have h := key_plainColumnGuess_holds R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂
    ser serO Src T 128 keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame keySwitch_leafRoom (by
    norm_num) ⟨0, h0⟩ rfl (keySwitch_squeezes 0).2.2.2 (by decide) Cm M₀ Sat x w q₁ q₃
  have e : ((2 ^ 13 : ℕ) : ℝ≥0∞) *
      (2 ^ (Geometry.keySwitch.pins + Geometry.keySwitch.deep₀ ⟨0, h0⟩) *
        𝔠 ^ 2 ^ (Geometry.keySwitch.lanes₀ - 1)) =
      2 ^ 18 * 𝔠 ^ 8 := by
    rw [show Geometry.keySwitch.pins + Geometry.keySwitch.deep₀ ⟨0, h0⟩ = 5 from rfl,
      show 2 ^ (Geometry.keySwitch.lanes₀ - 1) = 8 from rfl]
    push_cast
    ring
  rwa [e] at h

/-- **The key switch with the first tree without salts.** The games `keyPlainRealGame` and
`keyPlainSimGame` at the parameters of `keySwitch_plain_rom_close_of_columnGuess` are within
`keyPlainBound` at `δv = δp = |F128| ^ -16` and
`εg = (q₁ ℓ + 2 ^ 13 + 2 · 2 ^ 13 + q₃ ℓ) · 2 ^ 18 · |F128| ^ -8`:
`keySwitch_plain_rom_close_of_columnGuess` with its two inputs `keySwitch_plainLeafLaw` and
`keySwitch_plainColumnGuess`. The hypotheses are those of `keySwitch_plain_rom_close_of_columnGuess`
without the two inputs. -/
theorem keySwitch_plain_rom_close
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
    {q₁ q₃ : Blake2sOracle → ℕ}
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
        keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame (Fp := Fp) (p := p) c q₁ q₃ (𝔠 ^ 16)
        (𝔠 ^ 16)
        ((q₁ .merkleLeaf + (2 ^ 13 + 2 * 2 ^ 13) + q₃ .merkleLeaf : ℕ) * (2 ^ 18 * 𝔠 ^ 8))) :=
  keySwitch_plain_rom_close_of_columnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂
    hframe hTt hsize hw c
    (keySwitch_plainLeafLaw fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
      hwords Cm M₀ Sat x w)
    (keySwitch_plainColumnGuess fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
      Src hwords Cm M₀ Sat x w q₁ q₃) hpre hpost

end KeySwitch

end Keys

end Recovery

end PQZcash.Hinoki.ZK

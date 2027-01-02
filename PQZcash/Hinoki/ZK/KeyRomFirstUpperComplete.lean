module

public import PQZcash.Hinoki.ZK.KeyRomFirstUpper
public import PQZcash.Hinoki.ZK.KeyProfilesSwitchDegree

@[expose] public section

/-!
# The retry policy at the key switch authorization, in the order of the Rust

`KeyRomFirstUpper.lean` states zero knowledge at the key switch authorization for the games
in which the message is absorbed before the search and the round challenge of the Pallas gate
is read from 16 bytes. It says nothing on how often the prover of those games publishes no
proof. This file bounds that: it is the chain of `KeyOpeningRomComplete.lean`,
`KeyOpeningSwitchRom.lean`, `KeyOpeningSwitchDegree.lean` and `KeyProfilesSwitchDegree.lean`
for the games of `KeyRomFirstUpper.lean`, up to the profile.

## Results

* `Recovery.keySwitchKey_firstUpper_profile_exhaustion_prob_le`: at the profile of the key
  switch authorization, in the real game `keySwitchKeyFirstUpperProfileRealGameChk` with the
  pruned check, the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with
  probability at most `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`. **The constant is that of the
  pinned statement** `keySwitchKey_profile_exhaustion_prob_le`, term by term (next section).
* `Recovery.keySwitch_firstUpper_rom_exhaustion_degree_prob_le` and
  `Recovery.keySwitch_firstUpper_pallas_rom_exhaustion_degree_prob_le`: the same for any
  profile at the geometry of the key switch, with `TF` a hypothesis, and for the prover built
  at pad addresses, where `TF` is proved.
* `Recovery.keySwitch_firstUpper_rom_exhaustion_prob_le_of_chk`: the same for the check of a
  `PublicCheck`, from a bound on one attempt without searches (`hatt`).
* `Recovery.key_firstUpper_rom_exhaustion_chk_prob_le`: the step for every geometry, from the
  zero-knowledge statement and a bound on one attempt without searches.
* `Recovery.key_simAt_attempt_fail_chk_prob_le`, `Recovery.key_rom_exhaustionAt_chk_prob_le`,
  `Recovery.recovery_work_simAt_fail_chk_prob_le`: the same two steps for any codes of the
  decoder, any layout and any due rounds with `DueLaws` and `DueEnds`.
* `RustDecoder.upperDecoder_key_attempt_fail_prob_le`: one attempt without searches fails at
  `upperDecoder` with probability at most the five terms of `key_attempt_fail_prob_le`.

## Why the constant does not change

The bound on one attempt has three parts, and none of them reads what the two changes touch.

* **The attempt without searches** (`romFailProb`): a failed pin solve, a failed public check
  and a stop of the step list. The first two read the law of the header coins and the frame of
  the opening, which are those of `rustDecoder` by definition (`upperDecoder_laws_header`,
  `upperDecoder_frame`). The third is a union bound over the sacrifices, which keep their code
  and their law; a round of the gate has no stop rule (`upperDecoder_stepStop_card_prob_le`).
  So `13 / 50 + keySwitchAttemptRest p` holds at `upperDecoder` with the same proof.
* **A search at its cap**: `overflowBound` of the schedules. The layout `keyFirstChains` has
  the schedules of `keyWorkChains`, and the searches of the sites at `upperCnt` are those at
  `rustCnt`, so the bound is the same number; and it does not read the rounds at which the
  prover sends (`weaveAt_dead_prob_le`).
* **The stage ends in order**: for `firstAt` by `firstAt_laws` and `firstAt_ends`
  (`stageOkAt_weaveAt_of_alive`).

The term `1 / 2 ^ 152` is the distance of
`keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security`, on which the zero-knowledge
statement of the profile is built; it is that of the pinned statement. The step list has `603`
samples where the pinned statement has `614`, so `hn` asks `R₀.nh + 603 ≤ 2 ^ 16`.

## What is and is not claimed

This is completeness of the retry policy of the designed prover, statement 2 of three, with
the caps of the model, for the pruned check and the reject of a zero coin. It is not hiding.
The weak constant `13 / 50` on the positions is a proved upper bound, not their rate
(`KeyOpeningSwitchDegree.lean`). The profile statement assumes the facts on the compiled
circuit, which are proved for no circuit of Hinoki, and that the framers are short.

Not stated here: the conditional sharp forms (`…_indep_…`), the cap form at `66` attempts, a
view of the simulator for some randomness, an instance at which the hypotheses hold together,
the uncapped forms, and the other six profiles. The same bounds for the check of a
`PublicCheck`, from a bound on its test, are in `Check/KeyRomFirstUpperComplete.lean`; the
release and the publication statements that use them are in `ReleaseFirstUpper.lean` and
`TraceRefinement/Internal/ComposedFirstUpper.lean`. The prover is the designed one, not the
Rust's: of the listed differences from the transcript of the Rust, the order of message and
search and the challenge of 16 bytes are removed, and the others stay (the digest handed to the
ring switch, the context sample, prime sampling, Fp64 sampling, the framing of the first
opening, the absorbs that are not messages, the caps of the searches;
`notes/message-before-search.md`). `MatchesPublication` is not proved.

## For any entries of the first opening

A declaration of this file with `Enc` or `_enc_` in its name is the declaration of the name without
it for any entries `enc` that the first opening adds to the transcript, a function of the opening
without its salts (`WorkChainLayout.plainRulesEnc`). The declaration without it is the case
`plainOpeningEntries`, one string for each field element and each sibling; a theorem without it is
proved from the general one, and its statement is as it was. The Rust absorbs the opened rows as one
string and the siblings as one, which is `rustOpeningEntries`. The general forms claim what the
others claim and no more: nothing says which entries the prover of the Rust absorbs, no lemma
relates two choices of entries, and at `rustOpeningEntries` the other listed differences from the
transcript of the Rust stay. Only the statements of the key switch authorization in the order of the
Rust, and the generic statements under them, have this form.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace RustDecoder

open PQZcash.Fields LinearMap Module Schedule LayoutS Disclosures Interactive CompactS Recovery
  Checks NovelCoins GoodProb Prune PositionsLoop
open scoped ENNReal

/-! ## One attempt without searches, at the second decoder -/

section Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {header : Stmt → HC → Hd} {G : Geometry}
  {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒰" => upperDecoder (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- **The pin solve on `cubePiv` fails at `upperDecoder` with probability at most
`pairCount pins / 2 ^ 128`, for uniform binding points.** `cubePiv_pinFail_prob_le` at the
second decoder, with the same proof: the frame and the law of the header coins are those of
`rustDecoder`. Conditional on `hz`. This is completeness of the retry policy of the designed
prover. -/
theorem upperDecoder_cubePiv_pinFail_prob_le (c : Fin S.cubeBlocks)
    (hc : (S.blk (.inl c) : ℕ) = 0) (hp : G.pins ≤ 2 ^ G.lanes₀) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin G.pins → F128)) :
    pinFailProb (replay (Why := Why) P header) (𝒰).laws D (𝒰).frame (cubePiv S c)
        (uniform (Fin G.groups → Fin k → Block)) x ≤ (pairCount G.pins : ℝ≥0∞) / 2 ^ 128 :=
  recovery_pinFailure_prob_le (replay (Why := Why) P header) (𝒰).laws D (𝒰).frame (cubePiv S c)
    (uniform (Fin G.groups → Fin k → Block)) x (fun hc => R.z (header x hc))
    (rustDecoder_hzlaw (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p x hz)
    (vandermondePoly F128 G.pins) vandermondePoly_ne_zero totalDegree_vandermondePoly_le
    fun hc' => by
      change (pivotMatrix ((ℰ).frame.J (header x hc') ∘ₗ LayoutS.P S) (cubePiv S c)).det = _
      rw [rustDecoder_pivotMatrix_cubePiv R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ c hc hp,
        eval_vandermondePoly]

/-- **One attempt of the designed prover fails at `upperDecoder` with probability at most the
sum of the five terms of `key_attempt_fail_prob_le`, for every geometry, placement, layout and
profile.** The statement of `key_attempt_fail_prob_le` with the round challenge of the Pallas
gate read from 16 bytes, and the same bound: the pin solve and the public check read the
header coins and the frame of the opening, which are those of `rustDecoder`, and the stops of
the step list are those of the sacrifices, which keep their law
(`upperDecoder_stepStop_card_prob_le`). The check is `Decoder.good`: the pruned check and the
reject of a zero coin. The conditions are those of `key_attempt_fail_prob_le`; `hpins` is a
hypothesis here. This is completeness of the retry policy of the designed prover, not
hiding. -/
theorem upperDecoder_key_attempt_fail_prob_le (cb : Fin S.cubeBlocks)
    (hcb : (S.blk (.inl cb) : ℕ) = 0) (hp : G.pins ≤ 2 ^ G.lanes₀) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin G.pins → F128))
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) {δ₀ δ₁ ε : ℝ≥0∞}
    (hδ₀ : capBound (2 ^ h₁) G.queries₀ K₀ ≤ δ₀) (hδ₁ : capBound (2 ^ h₂) G.queries₁ K₁ ≤ δ₁)
    (hpins : ∀ hd pub, ¬ HeaderBad Novel.beta128 (2 ^ h₁) G.lanes₀ i₀ i₁ (R.z hd) →
      (coinLawPins Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ (R.z hd)).toOuterMeasure
        {raw | Prune.goodCheckPruned S (novelCoins Novel.beta128 raw)
          (D.extend ((replay (Why := Why) P header).query pub)) = false} ≤ ε)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P) 𝒰 Why D (cubePiv S cb) x ≤
      (pairCount G.pins : ℝ≥0∞) / 2 ^ 128 +
        (((G.pins * G.pins + 1 + G.pins * 2 ^ h₁ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
          (ε + (h0ExtraCount G : ℝ≥0∞) / 2 ^ 128) + (δ₀ + δ₁)) + stepStopBound p := by
  rw [romFailProb, romFailProbChk, doneFailProb_eq_split]
  exact add_le_add
    (add_le_add
      (upperDecoder_cubePiv_pinFail_prob_le (Fp := Fp) (P := P) (Why := Why) R fq2 k h₁ h₂ K₀
        K₁ hq₀ hq₁ D cb hcb hp x hz)
      ((𝒰).good_fail_close_prob_le D (cubePiv S cb) x Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁
        i₀ i₁ hi R.z
        (rustDecoder_hzlaw (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p x hz)
        (rustDecoder_hdec_of_capBound (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p hk
          hh₁ hh₂ hδ₀ hδ₁) hpins))
    (upperDecoder_stepStop_card_prob_le (Why := Why) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁
      D (cubePiv S cb) q hK hlo hhi x)

end Attempt

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## The simulator with searches, for any due rounds -/

section WorkAt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ}
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) (st₁ st₂ st₃ : List (WStep Block))

variable [chk : PublicCheck S] in
/-- **The simulator of Recovery with searches returns no view with the probability of the
simulator without them, plus that of a search at its cap, for any due rounds.**
`recovery_work_sim_fail_chk_prob_le` for the simulator `workSimViewChkAt₃` of a prover that
sends at the rounds `due₁`, `due₂`, `due₃`, with the same bound: `weaveSimAt_fail_prob_le`.
Conditional on `DueLaws` and `DueEnds` for the three rounds, which hold at the gates and at
`firstAt`; on `hn₁`, `hn₂`, `hn₃`, a schedule has one `coin` round for each squeeze of its
stage; and on `hK₁`, `hK₂`, `hK₃`, a stage has a block for the digest and every answer of
each of its searches. This is completeness of one attempt, not hiding. -/
theorem recovery_work_simAt_fail_chk_prob_le
    (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))
    (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) (hE₁ : DueEnds st₁ due₁) (hE₂ : DueEnds st₂ due₂)
    (hE₃ : DueEnds st₃ due₃) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt)
    (hn₁ : coinCount st₁ = ws₁.sum) (hn₂ : coinCount st₂ = ws₂.sum)
    (hn₃ : coinCount st₃ = ws₃.sum) (hK₁ : searchBlocks st₁ ≤ K₁)
    (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃) :
    ((uniform (SimRand S E × Tapes₃ Block K₁ K₂ K₃)).map
        (workSimViewChkAt₃ E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ Rd due₁ due₂ due₃ d₂
          d₃ K₁ K₂ K₃ x)).toOuterMeasure {none} ≤
      ((uniform (SimRand S E)).map
        (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)).toOuterMeasure {none} +
        (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) :=
  weaveSimAt_fail_prob_le st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hE₁ hE₂ hE₃ hn₁ hn₂ hn₃ K₁ K₂
    K₃ hK₁ hK₂ hK₃ (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)

end WorkAt

/-! ## A key opening, for any codes, layout and due rounds -/

section GenericAt

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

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
/-- **One attempt of the simulator with the searches of a key opening returns no view with
probability at most `pA + pO`, for any codes of the decoder, any layout and any due rounds**:
`pA` bounds the failure of an attempt without searches (`hA`), and `pO` the searches of the
three schedules at their caps (`hO`). It is `key_sim_attempt_fail_chk_prob_le` for the
simulator of `keyPlainSimGameAtChk`, with the sizes of the layout as hypotheses: `hn₁`, `hn₂`,
`hn₃`, a schedule has one `coin` round for each squeeze of its stage. Conditional also on
`DueLaws` and `DueEnds` for the three rounds. This is completeness of an attempt of the
designed prover with the caps of the model, not hiding. -/
theorem key_simAt_attempt_fail_chk_prob_le (x : Stmt)
    (hD₁ : DueLaws (𝔏).st₁.steps due₁) (hD₂ : DueLaws (𝔏).st₂.steps due₂)
    (hD₃ : DueLaws (𝔏).st₃.steps due₃) (hE₁ : DueEnds (𝔏).st₁.steps due₁)
    (hE₂ : DueEnds (𝔏).st₂.steps due₂) (hE₃ : DueEnds (𝔏).st₃.steps due₃)
    (hn₁ : coinCount (𝔏).st₁.steps = (𝔚₁).sum) (hn₂ : coinCount (𝔏).st₂.steps = (𝔚₂).sum)
    (hn₃ : coinCount (𝔏).st₃.steps = (𝔚₃).sum) {pA pO : ℝ≥0∞}
    (hA : romFailProbChk (P := P) ℰ Why D piv x ≤ pA)
    (hO : overflowBound (𝔏).st₁.steps + overflowBound (𝔏).st₂.steps +
      overflowBound (𝔏).st₃.steps ≤ pO) :
    ((uniform _).map
        (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pA + pO := by
  refine (recovery_work_simAt_fail_chk_prob_le (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃
    (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps _ due₁ due₂ due₃ hD₁ hD₂ hD₃ hE₁ hE₂ hE₃
    (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x hn₁ hn₂ hn₃ le_rfl le_rfl le_rfl).trans
    (add_le_add ?_ ((add_assoc _ _ _).symm.trans_le hO))
  rw [sqSimView₃_none_prob_chk]
  exact hA

variable [chk : PublicCheck S] in
/-- **Completeness of the retry policy at a key opening, from the two other statements, for
any codes of the decoder, any layout and any due rounds.** `key_rom_exhaustion_chk_prob_le`
for the games `keyPlainEncRealGameAtChk` and `keyPlainEncSimGameAtChk`: if they are within `ε` for
the observer that reports whether it got a proof (`hzk`), and one attempt of the simulator
returns no view with probability at most `pfail` (`hsim`), then the real game publishes
nothing with probability at most `pfail ^ c + ε`. The term `ε` is the distance of the
zero-knowledge statement and is not shown to be needed.

This is the statement of `key_rom_exhaustionAt_chk_prob_le` for any entries `enc` that the first
opening adds to the transcript: a function of the opening without its salts.
`key_rom_exhaustionAt_chk_prob_le` is the case `plainOpeningEntries`, one string for each field
element and each sibling; `rustOpeningEntries` is the framing of the Rust before #1511, the opened
rows as one string and then the siblings as one; `rustRowsOpeningEntries`, the rows alone, is that
of the Rust at `2e9acf38a`. The statement says nothing of which entries the prover of the Rust
absorbs. -/
theorem key_enc_rom_exhaustionAt_chk_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {ε pfail : ℝ≥0∞}
    (hzk : EventClose
      (keyPlainEncRealGameAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
          cnt
        dec L due₁ due₂ due₃ Cm M₀ Sat x w c pre fun o _ => MultiOracleComp.pure o.isSome)
      (keyPlainEncSimGameAtChk enc (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
          serO
        cnt dec L due₁ due₂ due₃ x c pre fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hsim : ((uniform _).map
        (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pfail) :
    (keyPlainEncRealGameAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt
        dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      pfail ^ c + ε :=
  (hzk {some false}).1.trans (add_le_add ((fsPlainSimGame_exhaust_prob_le plainLeafBytes c _
    pre).trans (pow_le_pow_left' hsim c)) le_rfl)

variable [chk : PublicCheck S] in
/-- **Completeness of the retry policy at a key opening, from the two other statements, for
any codes of the decoder, any layout and any due rounds.** `key_rom_exhaustion_chk_prob_le`
for the games `keyPlainRealGameAtChk` and `keyPlainSimGameAtChk`: if they are within `ε` for
the observer that reports whether it got a proof (`hzk`), and one attempt of the simulator
returns no view with probability at most `pfail` (`hsim`), then the real game publishes
nothing with probability at most `pfail ^ c + ε`. The term `ε` is the distance of the
zero-knowledge statement and is not shown to be needed. -/
theorem key_rom_exhaustionAt_chk_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {ε pfail : ℝ≥0∞}
    (hzk : EventClose
      (keyPlainRealGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt
        dec L due₁ due₂ due₃ Cm M₀ Sat x w c pre fun o _ => MultiOracleComp.pure o.isSome)
      (keyPlainSimGameAtChk (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        cnt dec L due₁ due₂ due₃ x c pre fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hsim : ((uniform _).map
        (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pfail) :
    (keyPlainRealGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      pfail ^ c + ε := by
  apply key_enc_rom_exhaustionAt_chk_prob_le plainOpeningEntries
  case hzk => exact hzk
  case hsim => exact hsim

end GenericAt

/-! ## A key opening in the order of the Rust, for every geometry -/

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
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

/-- The layout of the chains. -/
local notation "𝔏" => keyFirstChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃

variable [chk : PublicCheck S] in
/-- **Completeness of the retry policy at a key opening in the order of the Rust, from the
zero-knowledge statement and a bound on one attempt without searches, for every geometry.**
If `keyFirstUpperEncRealGameChk` and `keyFirstUpperEncSimGameChk` are within `ε` for the observer
that reports whether it got a proof (`hzk`), and one attempt without searches fails at
`upperDecoder` with probability at most `pA` (`hA`), then the real game publishes nothing with
probability at most `(pA + cbits.length / 2 ^ 184 + (nb + nc) / 2 ^ cap) ^ c + ε`, with
`nb = 2 lanes₀ + 2 lanes₁ + 4` searches of the opening and `nc` of the circuit transcript.

It is `key_sim_attempt_fail_chk_prob_le` and `key_rom_exhaustion_chk_prob_le` for the layout
`keyFirstChains`, the codes of `upperDecoder` and the rounds `firstAt`, and **the terms of the
searches are those of the statement at the gates**: the layout has the schedules of
`keyWorkChains`, and the bound on a search at its cap does not read the rounds at which the
prover sends. The rounds `firstAt` end a stage in order by `firstAt_laws` and `firstAt_ends`.

Conditions: `hO`, `hT`, the sizes of the opening and of the sites of the step list at
`upperCnt`; `hcbits`, a search of the compact proof has at most 9 bits, which holds for the
measured production keys and is not a rule of the Rust (`KeyOpeningRomComplete.lean`); `hbb`,
a search of the opening has at most 64 bits. This is completeness of the retry policy of the
designed prover with the caps of the model, not hiding.

This is the statement of `key_firstUpper_rom_exhaustion_chk_prob_le` for any entries `enc` that the
first opening adds to the transcript: a function of the opening without its salts.
`key_firstUpper_rom_exhaustion_chk_prob_le` is the case `plainOpeningEntries`, one string for each
field element and each sibling; `rustOpeningEntries` is the framing of the Rust before #1511, the
opened rows as one string and then the siblings as one; `rustRowsOpeningEntries`, the rows alone, is
that of the Rust at `2e9acf38a`. The statement says nothing of which entries the prover of the Rust
absorbs. -/
theorem key_firstUpperEnc_rom_exhaustion_chk_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hcbits : ∀ b ∈ cbits, b ≤ 9) (hbb : ∀ i, bb i ≤ 64) {ε pA : ℝ≥0∞}
    (hzk : EventClose
      (keyFirstUpperEncRealGameChk enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          Src
        T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome)
      (keyFirstUpperEncSimGameChk enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre
        fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hA : romFailProbChk (P := P)
        (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p) Why D
        piv x ≤ pA) :
    (keyFirstUpperEncRealGameChk enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pA + ((cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
        ((2 * G.lanes₀ + 2 * G.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹)) ^ c +
        ε := by
  have s₁ : (stage₁ G K₀ K₁ (R₀.nh + G.pins + nRounds (kind p) upperCnt (schedule p))).sum =
      R₀.nh + G.pins + nRounds (kind p) upperCnt (schedule p) + a₁ := hO.sum₁ _
  obtain ⟨c₁, c₂, c₃⟩ :=
    keyWorkChains_coinCount cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ (fun a => [a]) hO hT.rounds
  have hov := search_overflow_prob_le (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps cbits nc cap
    ((List.range (2 * G.lanes₀ + 2 * G.lanes₁ + 4)).map bb) hcbits
    (fun b hb => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      exact hbb i)
    (keyWorkChains_sites cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ (fun a => [a]) hO hT.searches)
  rw [List.length_map, List.length_range] at hov
  have hsim := key_simAt_attempt_fail_chk_prob_le (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv
    ser serO upperCnt (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps)
    (firstAt (𝔏).st₃.steps) x (firstAt_laws _) (firstAt_laws _) (firstAt_laws _)
    (firstAt_ends _) (firstAt_ends _) (firstAt_ends _) (c₁.trans s₁.symm)
    (c₂.trans hO.sum₂.symm) (c₃.trans hO.sum₃.symm) hA hov
  exact key_enc_rom_exhaustionAt_chk_prob_le enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
      ser
    serO Src upperCnt (upperDec fq2) 𝔏 _ _ _ Cm M₀ Sat x w c pre hzk hsim

variable [chk : PublicCheck S] in
/-- **Completeness of the retry policy at a key opening in the order of the Rust, from the
zero-knowledge statement and a bound on one attempt without searches, for every geometry.**
If `keyFirstUpperRealGameChk` and `keyFirstUpperSimGameChk` are within `ε` for the observer
that reports whether it got a proof (`hzk`), and one attempt without searches fails at
`upperDecoder` with probability at most `pA` (`hA`), then the real game publishes nothing with
probability at most `(pA + cbits.length / 2 ^ 184 + (nb + nc) / 2 ^ cap) ^ c + ε`, with
`nb = 2 lanes₀ + 2 lanes₁ + 4` searches of the opening and `nc` of the circuit transcript.

It is `key_sim_attempt_fail_chk_prob_le` and `key_rom_exhaustion_chk_prob_le` for the layout
`keyFirstChains`, the codes of `upperDecoder` and the rounds `firstAt`, and **the terms of the
searches are those of the statement at the gates**: the layout has the schedules of
`keyWorkChains`, and the bound on a search at its cap does not read the rounds at which the
prover sends. The rounds `firstAt` end a stage in order by `firstAt_laws` and `firstAt_ends`.

Conditions: `hO`, `hT`, the sizes of the opening and of the sites of the step list at
`upperCnt`; `hcbits`, a search of the compact proof has at most 9 bits, which holds for the
measured production keys and is not a rule of the Rust (`KeyOpeningRomComplete.lean`); `hbb`,
a search of the opening has at most 64 bits. This is completeness of the retry policy of the
designed prover with the caps of the model, not hiding. -/
theorem key_firstUpper_rom_exhaustion_chk_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc)
    (hcbits : ∀ b ∈ cbits, b ≤ 9) (hbb : ∀ i, bb i ≤ 64) {ε pA : ℝ≥0∞}
    (hzk : EventClose
      (keyFirstUpperRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome)
      (keyFirstUpperSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre
        fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hA : romFailProbChk (P := P)
        (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p) Why D
        piv x ≤ pA) :
    (keyFirstUpperRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pA + ((cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
        ((2 * G.lanes₀ + 2 * G.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹)) ^ c +
        ε := by
  apply key_firstUpperEnc_rom_exhaustion_chk_prob_le plainOpeningEntries
  case hO => exact hO
  case hT => exact hT
  case hcbits => exact hcbits
  case hbb => exact hbb
  case hzk => exact hzk
  case hA => exact hA

end Generic

/-! ## One attempt at the key switch, at the second decoder -/

section KeySwitchAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
  (D : LayoutS.DataLayout keySwitchS (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at the key switch fails at `upperDecoder` with
probability at most `pS + keySwitchAttemptRest p`, for a set `Struct` of positions of
probability at most `pS` that contains `coinFreeBadPruned`.**
`keySwitch_attempt_fail_struct_prob_le` with the round challenge of the Pallas gate read from
16 bytes, and the same bound (`upperDecoder_key_attempt_fail_prob_le`). The check is the
pruned check and the reject of a zero coin. **CONDITIONAL on the positions**: `hstruct`,
`hcf`; and on `hz` and the base field, as there. This is completeness of the retry policy of
the designed prover, not hiding. -/
theorem keySwitch_upper_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitch.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 13) Geometry.keySwitch.queries₀ ×
      PosSet (2 ^ 13) Geometry.keySwitch.queries₁))
    (hstruct : (patternLaw (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le
      keySwitch_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 keySwitchS (2 ^ 13) (2 ^ 13) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (upperDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ pS + keySwitchAttemptRest p := by
  have h := upperDecoder_key_attempt_fail_prob_le (Why := Why) R fq2 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le D
    (⟨0, by decide⟩ : Fin keySwitchS.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (keySwitch_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_keySwitch₀ capBound_keySwitch₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))
    (fun hd pub hbad =>
      (keySwitch_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [keySwitch_pairCount, keySwitch_headerCount, keySwitch_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at the key switch fails at `upperDecoder` with
probability at most `13 / 50 + keySwitchAttemptRest p`, with no hypothesis on the positions.**
`keySwitch_attempt_fail_degree_prob_le` with the round challenge of the Pallas gate read from
16 bytes, and the same bound. `13 / 50` is the proved bound on the positions
(`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`), a weak constant that is not their rate.
Conditional on `hz` and on the base field. This is completeness of the retry policy of the
designed prover, not hiding. -/
theorem keySwitch_upper_attempt_fail_degree_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitch.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (upperDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ 13 / 50 + keySwitchAttemptRest p :=
  keySwitch_upper_attempt_fail_struct_prob_le R fq2 Why D x hz _
    keySwitch_coinFreeBadPruned_degree_prob_le subset_rfl q hK hlo hhi

end KeySwitchAttempt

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
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))
  (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Completeness of the retry policy of the hashed prover at the key switch in the order of
the Rust, from a bound on one attempt, for the check of a `PublicCheck`.** If one attempt
without searches fails at `upperDecoder` with probability at most
`pS + keySwitchAttemptRest p` (`hatt`), then in the real game
`keySwitchFirstUpperEncRealGameChk` the hashed prover with `c ≤ 2 ^ 10` attempts gives the
observer no proof with probability at most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. The
observer makes at most `2 ^ 64` queries to each oracle before the proof and none after it.
It is `keySwitch_rom_exhaustion_prob_le_of_chk` with the message absorbed before the search
and the round challenge of the Pallas gate read from 16 bytes, and the same bound.
`1 / 2 ^ 152` is the distance of
`keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security` and is not shown to be
needed.

**CONDITIONAL on `hatt`**, which `keySwitch_upper_attempt_fail_struct_prob_le` gives for the
pruned check. The other hypotheses are those of the zero-knowledge statement, and: `hcbits`, a
search of the compact proof has at most 9 bits, which is measured and is not a rule of the
Rust; `hsp`, `hsf`, at most `2 ^ 16` sacrifices of each kind. The profile is a parameter;
`TF`, at the laws of `upperDecoder`, and `hT`, at `upperCnt`, are hypotheses, and the framers
are short. This is statement 2 of three, with the caps of the model; it is not hiding.

This is the statement of `keySwitch_firstUpper_rom_exhaustion_prob_le_of_chk` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `keySwitch_firstUpper_rom_exhaustion_prob_le_of_chk` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitch_firstUpperEnc_rom_exhaustion_prob_le_of_chk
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
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProbChk (P := P)
        (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
          keySwitch_queries₀_le keySwitch_queries₁_le p)
        Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv x ≤
      pS + keySwitchAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperEncRealGameChk enc R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr
        hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
  have hzk := keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security enc henc R₀ fq2
      Why paths₁
    paths₂ ser serO Src T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords Cm M₀ Sat TF
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc (q₃ := fun _ => 0)
    (pre := pre) (post := fun o _ => MultiOracleComp.pure o.isSome) hpre
    (fun o _ => QueryBound.pure _ _) hQ₁ (fun _ => Nat.zero_le _)
  refine (key_firstUpperEnc_rom_exhaustion_chk_prob_le enc R₀ fq2 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre keySwitch_openSized hT
    hcbits (fun i => (keySwitchBits_le i).trans (by norm_num)) hzk hatt).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  exact attempt_tail_le (keySwitchAttemptRest_le hsp hsf) (hcb.trans (by norm_num)) (by
    have h4 : Geometry.keySwitch.lanes₀ = 4 := rfl
    have h3 : Geometry.keySwitch.lanes₁ = 3 := rfl
    omega)

variable [chk : PublicCheck keySwitchS] in
/-- **Completeness of the retry policy of the hashed prover at the key switch in the order of
the Rust, from a bound on one attempt, for the check of a `PublicCheck`.** If one attempt
without searches fails at `upperDecoder` with probability at most
`pS + keySwitchAttemptRest p` (`hatt`), then in the real game
`keySwitchFirstUpperRealGameChk` the hashed prover with `c ≤ 2 ^ 10` attempts gives the
observer no proof with probability at most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. The
observer makes at most `2 ^ 64` queries to each oracle before the proof and none after it.
It is `keySwitch_rom_exhaustion_prob_le_of_chk` with the message absorbed before the search
and the round challenge of the Pallas gate read from 16 bytes, and the same bound.
`1 / 2 ^ 152` is the distance of
`keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security` and is not shown to be
needed.

**CONDITIONAL on `hatt`**, which `keySwitch_upper_attempt_fail_struct_prob_le` gives for the
pruned check. The other hypotheses are those of the zero-knowledge statement, and: `hcbits`, a
search of the compact proof has at most 9 bits, which is measured and is not a rule of the
Rust; `hsp`, `hsf`, at most `2 ^ 16` sacrifices of each kind. The profile is a parameter;
`TF`, at the laws of `upperDecoder`, and `hT`, at `upperCnt`, are hypotheses, and the framers
are short. This is statement 2 of three, with the caps of the model; it is not hiding. -/
theorem keySwitch_firstUpper_rom_exhaustion_prob_le_of_chk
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
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProbChk (P := P)
        (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
          keySwitch_queries₀_le keySwitch_queries₁_le p)
        Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv x ≤
      pS + keySwitchAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperRealGameChk R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
  apply keySwitch_firstUpperEnc_rom_exhaustion_prob_le_of_chk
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
  case hcbits => exact hcbits
  case hn => exact hn
  case hsp => exact hsp
  case hsf => exact hsf
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hatt => exact hatt
  case hc => exact hc
  case hpre => exact hpre
  case hQ₁ => exact hQ₁

include henc in
/-- **Completeness of the retry policy of the hashed prover at the key switch in the order of
the Rust, with no hypothesis on the positions.** In the real game
`keySwitchFirstUpperEncRealGameChk` with the pruned check, the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, for an observer with at most `2 ^ 64` queries to each
oracle before the proof and none after it. It is `keySwitch_rom_exhaustion_degree_prob_le`
with the message absorbed before the search and the round challenge of the Pallas gate read
from 16 bytes, **and the same constant**: `13 / 50` for the positions
(`keySwitch_upper_attempt_fail_degree_prob_le`) and less than `10 ^ -29` for everything else.
The check of an attempt is the pruned check and the reject of a zero coin.

**No hypothesis on the positions, and a weak constant**, as there: a proved upper bound that
uses of the basis only its linear independence, not the rate of the check.

It holds for a step list with at most `300` searches of the compact proof, each of at most 9
bits, and at most `34` of the circuit transcript; the 9 bits are measured and are not a rule
of the Rust. **The profile is a parameter**: `TF`, `hT`, `hsp`, `hsf` are hypotheses, and the
framers are short. The base field has `q` elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`. This is statement
2 of three, completeness of the retry policy of the designed prover with the caps of the
model. It is not hiding, and not a statement about the Rust.

This is the statement of `keySwitch_firstUpper_rom_exhaustion_degree_prob_le` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `keySwitch_firstUpper_rom_exhaustion_degree_prob_le` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitch_firstUpperEnc_rom_exhaustion_degree_prob_le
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
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperEncRealGameChk enc (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why paths₁
        paths₂ ser serO Src T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 :=
  (keySwitch_firstUpperEnc_rom_exhaustion_prob_le_of_chk enc henc (chk := PublicCheck.pruned
      keySwitchS) R₀
    fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords
    Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
    (keySwitch_upper_attempt_fail_degree_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x)
      q hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' keySwitch_degree_round_le c) le_rfl)

/-- **Completeness of the retry policy of the hashed prover at the key switch in the order of
the Rust, with no hypothesis on the positions.** In the real game
`keySwitchFirstUpperRealGameChk` with the pruned check, the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, for an observer with at most `2 ^ 64` queries to each
oracle before the proof and none after it. It is `keySwitch_rom_exhaustion_degree_prob_le`
with the message absorbed before the search and the round challenge of the Pallas gate read
from 16 bytes, **and the same constant**: `13 / 50` for the positions
(`keySwitch_upper_attempt_fail_degree_prob_le`) and less than `10 ^ -29` for everything else.
The check of an attempt is the pruned check and the reject of a zero coin.

**No hypothesis on the positions, and a weak constant**, as there: a proved upper bound that
uses of the basis only its linear independence, not the rate of the check.

It holds for a step list with at most `300` searches of the compact proof, each of at most 9
bits, and at most `34` of the circuit transcript; the 9 bits are measured and are not a rule
of the Rust. **The profile is a parameter**: `TF`, `hT`, `hsp`, `hsf` are hypotheses, and the
framers are short. The base field has `q` elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`. This is statement
2 of three, completeness of the retry policy of the designed prover with the caps of the
model. It is not hiding, and not a statement about the Rust. -/
theorem keySwitch_firstUpper_rom_exhaustion_degree_prob_le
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
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperRealGameChk (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why paths₁
        paths₂ ser serO Src T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 := by
  apply keySwitch_firstUpperEnc_rom_exhaustion_degree_prob_le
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
  case hcbits => exact hcbits
  case hn => exact hn
  case hsp => exact hsp
  case hsf => exact hsf
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hK => exact hK
  case hlo => exact hlo
  case hhi => exact hhi
  case hc => exact hc
  case hpre => exact hpre
  case hQ₁ => exact hQ₁

end KeySwitch

/-! ## The prover built at pad addresses -/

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

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

include henc in
/-- **Completeness of the retry policy of the hashed prover at the key switch in the order of
the Rust, from facts on the compiled circuit, with no hypothesis on the positions.**
`keySwitch_firstUpperEnc_rom_exhaustion_degree_prob_le` for the prover built at pad addresses,
with its hypothesis `TF` proved (`pallas_tableFacts_of_data`, which holds at the laws of every
decoder): in the real game `keySwitchFirstUpperEncPallasRealGameChk` with the pruned check the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`. It is `keySwitch_pallas_rom_exhaustion_degree_prob_le`
with the message absorbed before the search and the short round challenge, and the same
constant.

**No hypothesis on the positions, and a weak constant.** This is statement 2 of three,
completeness of the retry policy of the designed prover with the caps of the model, for the
pruned check and the reject of a zero coin. It is not hiding. The facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki. **The profile
`p` is a parameter.** `hT`, at `upperCnt`, `hsp`, `hsf`, `hcbits` and the base field are
hypotheses, and the framers are short.

This is the statement of `keySwitch_firstUpper_pallas_rom_exhaustion_degree_prob_le` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`). `keySwitch_firstUpper_pallas_rom_exhaustion_degree_prob_le` is the
case `plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries`
is the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitch_firstUpperEnc_pallas_rom_exhaustion_degree_prob_le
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
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperEncPallasRealGameChk enc (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why
        Ad
        words packingLog coord basis dual rho g active data C limbBits digits slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies hwords x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 :=
  keySwitch_firstUpperEnc_rom_exhaustion_degree_prob_le enc henc (P := 𝒫) R₀ fq2 Why paths₁ paths₂
      ser serO
    𝒮 T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hw q hK hlo hhi
    hc hpre hQ₁

/-- **Completeness of the retry policy of the hashed prover at the key switch in the order of
the Rust, from facts on the compiled circuit, with no hypothesis on the positions.**
`keySwitch_firstUpper_rom_exhaustion_degree_prob_le` for the prover built at pad addresses,
with its hypothesis `TF` proved (`pallas_tableFacts_of_data`, which holds at the laws of every
decoder): in the real game `keySwitchFirstUpperPallasRealGameChk` with the pruned check the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`. It is `keySwitch_pallas_rom_exhaustion_degree_prob_le`
with the message absorbed before the search and the short round challenge, and the same
constant.

**No hypothesis on the positions, and a weak constant.** This is statement 2 of three,
completeness of the retry policy of the designed prover with the caps of the model, for the
pruned check and the reject of a zero coin. It is not hiding. The facts on the compiled
circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki. **The profile
`p` is a parameter.** `hT`, at `upperCnt`, `hsp`, `hsf`, `hcbits` and the base field are
hypotheses, and the framers are short. -/
theorem keySwitch_firstUpper_pallas_rom_exhaustion_degree_prob_le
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
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperPallasRealGameChk (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why Ad
        words packingLog coord basis dual rho g active data C limbBits digits slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies hwords x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 := by
  apply keySwitch_firstUpperEnc_pallas_rom_exhaustion_degree_prob_le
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
  case hcbits => exact hcbits
  case hn => exact hn
  case hsp => exact hsp
  case hsf => exact hsf
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hK => exact hK
  case hlo => exact hlo
  case hhi => exact hhi
  case hc => exact hc
  case hpre => exact hpre
  case hQ₁ => exact hQ₁

end KeySwitchPallas

/-! ## At the profile of the key switch authorization -/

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
  {Aux : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

include henc in
/-- **Completeness of the retry policy at the profile of the key switch authorization, with
the message absorbed before the search and the round challenge of the Pallas gate read from 16
bytes: the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with
probability at most `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`**, with no hypothesis on the
positions. The game is `keySwitchKeyFirstUpperEncProfileRealGameChk` with the pruned check.

It is the statement of `keySwitchKey_profile_exhaustion_prob_le` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchKeyUpperSites` for `keySwitchKeySites` and the rounds `firstAt` for the gates.
**The constant is the same**, term by term: `13 / 50` for the opened positions, less than
`10 ^ -29` for the pin solve, the headers, the caps of the two loops of the positions, the
stops of the step list and the searches at their caps, and `1 / 2 ^ 152` for the distance of
`keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security`, on which the
zero-knowledge statement of the profile is built. None of these terms reads the
order of message and search or the number of bytes of a round challenge of the gate (module
docstring). The step list has `603` samples where that statement has `614`, so `hn` asks
`R₀.nh + 603 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers are
short.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and
the reject of a zero coin; it is not hiding. **The facts on the compiled circuit are assumed
and proved for no circuit of Hinoki**: `hshape`, `hread`, `hcirc`, `hrel` and the limbs
`hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`.

**No hypothesis on the positions, and a weak constant.** `13 / 50` is a proved upper bound on
the opened positions (`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`), a degree count that
uses of the basis only its linear independence. It is not the rate of the check; the rate
measured at the full-message geometry, about `1.9 / 10 ^ 6`, is in no theorem. **The cap of
`2 ^ 16` on a search of the compact proof is of the model alone at this key**; the bound
counts the cap as a failed attempt and is for the modelled prover.

A reader may conclude: the designed prover of the games of
`keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security`, with the pruned check, publishes no
proof in `c` attempts with at most this probability, under the assumed circuit facts. Nothing else.
Not claimed: that the prover of the Rust is this prover. Of the listed differences from the
transcript of the Rust, the order of message and search and the challenge of 16 bytes are removed,
and the others stay: the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening unless `enc` is `rustOpeningEntries`, the absorbs that
are not messages, the caps of the searches; and the framers and the headers are parameters. The Rust
has no rank check and runs one attempt. No sharp conditional form and no instance theorem that the
hypotheses are jointly satisfiable are stated in this order.

This is the statement of `keySwitchKey_firstUpper_profile_exhaustion_prob_le` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `keySwitchKey_firstUpper_profile_exhaustion_prob_le` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_profile_exhaustion_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyFirstUpperEncProfileRealGameChk enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
        R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchKey slackBits)) upperCnt
      (schedule (Profile.keySwitchKey slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchKey_upper_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitch_firstUpperEnc_pallas_rom_exhaustion_degree_prob_le enc henc
    (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeyUpperSites stmt
    head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ (keySwitchKey_words_le slackBits)
    (keySwitchKey_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (keySwitchKeyUpperSites_sized slackBits)
    (le_of_eq keySwitchKeyCompactBits_length) le_rfl keySwitchKeyCompactBits_le hn' hsp hsf
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hw PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel) hc hpre hQ₁

/-- **Completeness of the retry policy at the profile of the key switch authorization, with
the message absorbed before the search and the round challenge of the Pallas gate read from 16
bytes: the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with
probability at most `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`**, with no hypothesis on the
positions. The game is `keySwitchKeyFirstUpperProfileRealGameChk` with the pruned check.

It is the statement of `keySwitchKey_profile_exhaustion_prob_le` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchKeyUpperSites` for `keySwitchKeySites` and the rounds `firstAt` for the gates.
**The constant is the same**, term by term: `13 / 50` for the opened positions, less than
`10 ^ -29` for the pin solve, the headers, the caps of the two loops of the positions, the
stops of the step list and the searches at their caps, and `1 / 2 ^ 152` for the distance of
`keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security`, on which the
zero-knowledge statement of the profile is built. None of these terms reads the
order of message and search or the number of bytes of a round challenge of the gate (module
docstring). The step list has `603` samples where that statement has `614`, so `hn` asks
`R₀.nh + 603 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers are
short.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and
the reject of a zero coin; it is not hiding. **The facts on the compiled circuit are assumed
and proved for no circuit of Hinoki**: `hshape`, `hread`, `hcirc`, `hrel` and the limbs
`hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`.

**No hypothesis on the positions, and a weak constant.** `13 / 50` is a proved upper bound on
the opened positions (`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`), a degree count that
uses of the basis only its linear independence. It is not the rate of the check; the rate
measured at the full-message geometry, about `1.9 / 10 ^ 6`, is in no theorem. **The cap of
`2 ^ 16` on a search of the compact proof is of the model alone at this key**; the bound
counts the cap as a failed attempt and is for the modelled prover.

A reader may conclude: the designed prover of the games of
`keySwitchKey_firstUpper_profile_rom_chk_finite_security`, with the pruned check, publishes no
proof in `c` attempts with at most this probability, under the assumed circuit facts. Nothing
else. Not claimed: that the prover of the Rust is this prover. Of the listed differences from
the transcript of the Rust, the order of message and search and the challenge of 16 bytes are
removed, and the others stay: the digest handed to the ring switch, the context sample, prime
sampling, Fp64 sampling, the framing of the first opening, the absorbs that are not messages,
the caps of the searches; and the framers and the headers are parameters. The Rust has no rank
check and runs one attempt. No sharp conditional form and no instance theorem that the
hypotheses are jointly satisfiable are stated in this order. -/
theorem keySwitchKey_firstUpper_profile_exhaustion_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyFirstUpperProfileRealGameChk (chk := PublicCheck.pruned keySwitchS) slackBits
        R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 := by
  apply keySwitchKey_firstUpperEnc_profile_exhaustion_prob_le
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
  case hQ₁ => exact hQ₁

end KeySwitchKey

end Recovery

end PQZcash.Hinoki.ZK

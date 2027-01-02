module

public import PQZcash.Hinoki.ZK.KeyRomFirstUpperComplete
public import PQZcash.Hinoki.ZK.Check.KeyProfilesSwitchDegree

@[expose] public section

/-!
# `KeyRomFirstUpperComplete.lean` for the check of a `PublicCheck`

`KeyRomFirstUpperComplete.lean` bounds the retry policy at key switch authorization in the order
of the Rust (the message absorbed before the search, the round challenge of the Pallas gate read
from 16 bytes) for the pruned check, with the bound `13 / 50` proved for its test. This file
states the same bounds for the check of a `PublicCheck` (`RecoveryRom.lean`): `Decoder.goodChk`
is in place of `Decoder.good`, and a bound `CheckFailsRare` on the test
(`Check/GoodProbAssembled.lean`) is a hypothesis. It is to `KeyRomFirstUpperComplete.lean` what
`Check/KeyOpeningRomComplete.lean`, `Check/KeyOpeningSwitchRom.lean`,
`Check/KeyOpeningSwitchDegree.lean` and `Check/KeyProfilesSwitchDegree.lean` are to the pinned
chain, and each docstring names its original.

## Results

* `RustDecoder.upperDecoder_stepStop_chk_prob_le`,
  `RustDecoder.upperDecoder_key_attempt_fail_chk_prob_le`: the stops of the step list and one
  attempt without searches at `upperDecoder`, for every geometry.
* `Recovery.keySwitch_upper_attempt_fail_chk_prob_le`: one attempt at the key switch.
* `Recovery.keySwitch_firstUpper_rom_exhaustion_chk_prob_le`,
  `Recovery.keySwitch_firstUpper_pallas_rom_exhaustion_chk_prob_le`,
  `Recovery.keySwitchKey_firstUpper_profile_exhaustion_chk_prob_le`: under `hrare` with `pS`,
  the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at
  most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`.

## What is and is not claimed

These are statements of completeness of the retry policy of the designed prover, with the caps
of the model; none is a hiding statement. `hrare` is a hypothesis here. It is proved for the
pruned check with `pS = 13 / 50` (the case of `KeyRomFirstUpperComplete.lean`) and for the exact
check with `pS = 0` (`Release.keySwitch_exact_checkFailsRare_lanePads`,
`Check/KeySwitchFree.lean`). The facts on the compiled circuit are hypotheses and are proved for
no circuit of Hinoki. The prover is the designed one, not the prover of the Rust: the Rust has
no rank check and runs one attempt. Only the key switch authorization is stated; the other six
profiles have no bound on the retry policy in this order.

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

local notation "𝒰" => upperDecoder (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

variable [chk : PublicCheck S]

/-- `upperDecoder_stepStop_card_prob_le` for the check of a `PublicCheck`: the step list of one
attempt stops at `upperDecoder` with probability at most `stepStopBound p`, with
`Decoder.goodChk` in place of `Decoder.good`. The bound does not read the check
(`stepStopProb_le` holds for any). `rustDecoder_stepStop_chk_prob_le` at the second decoder.
This is completeness of the retry policy of the designed prover. -/
theorem upperDecoder_stepStop_chk_prob_le (piv : Fin G.pins → S.PadIdx) (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (𝒰).laws D (𝒰).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((𝒰).goodChk (Why := Why) D) x ≤
      stepStopBound p := by
  refine (stepStopProb_le (Why := Why) P (𝒰).laws D (𝒰).frame piv _ _ x).trans ?_
  rw [upperDecoder_pallasZero, upperDecoder_f128Zero, rustDecoder_f128Zero,
    rustDecoder_pallasZero]
  unfold stepStopBound
  gcongr
  exact castLaw_zero_le_of_card q hK hlo hhi

/-- **One attempt of the designed prover with the check of a `PublicCheck` fails at
`upperDecoder` with probability at most the sum of the five terms of
`key_attempt_fail_chk_prob_le`.** It is `upperDecoder_key_attempt_fail_prob_le` with
`Decoder.goodChk` in place of `Decoder.good` and `hrare` in place of `hpins`: `ε` bounds the
probability that the test fails or `H0'` fails under the model law of the coins
(`CheckFailsRare`). Equally, it is `key_attempt_fail_chk_prob_le` with the round challenge of
the Pallas gate read from 16 bytes, and the same bound. This is completeness of the retry
policy, not hiding. -/
theorem upperDecoder_key_attempt_fail_chk_prob_le (cb : Fin S.cubeBlocks)
    (hcb : (S.blk (.inl cb) : ℕ) = 0) (hp : G.pins ≤ 2 ^ G.lanes₀) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin G.pins → F128))
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) {δ₀ δ₁ ε : ℝ≥0∞}
    (hδ₀ : capBound (2 ^ h₁) G.queries₀ K₀ ≤ δ₀) (hδ₁ : capBound (2 ^ h₂) G.queries₁ K₁ ≤ δ₁)
    (hrare : CheckFailsRare D Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ i₀ i₁ ε)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProbChk (P := P) 𝒰 Why D (cubePiv S cb) x ≤
      (pairCount G.pins : ℝ≥0∞) / 2 ^ 128 +
        (((G.pins * G.pins + 1 + G.pins * 2 ^ h₁ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
          (ε + (h0ExtraCount G : ℝ≥0∞) / 2 ^ 128) + (δ₀ + δ₁)) + stepStopBound p := by
  rw [romFailProbChk, doneFailProb_eq_split]
  exact add_le_add
    (add_le_add
      (upperDecoder_cubePiv_pinFail_prob_le (Fp := Fp) (P := P) (Why := Why) R fq2 k h₁ h₂ K₀
        K₁ hq₀ hq₁ D cb hcb hp x hz)
      ((𝒰).goodChk_fail_close_chk_prob_le D (cubePiv S cb) x Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀
        hq₁ i₀ i₁ hi R.z
        (rustDecoder_hzlaw (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p x hz)
        (rustDecoder_hdec_of_capBound (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p hk
          hh₁ hh₂ hδ₀ hδ₁) hrare))
    (upperDecoder_stepStop_chk_prob_le (Why := Why) R fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ D (cubePiv S cb)
      q hK hlo hhi x)

end Attempt

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  FinalInstance CompElliptic.Fields.Pasta GoodProb Prune PositionsLoop
open scoped ENNReal

/-! ## One attempt at the key switch, at the second decoder -/

section KeySwitchAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
  (D : LayoutS.DataLayout keySwitchS (DataIdx p P.witnessWords))

variable [chk : PublicCheck keySwitchS]

/-- **One attempt at the key switch with the check of a `PublicCheck` fails at `upperDecoder`
with probability at most `pS + keySwitchAttemptRest p`**, from a bound on the test: `hrare` is
`CheckFailsRare` with `pS` plus the terms of the field coins. It is
`keySwitch_upper_attempt_fail_struct_prob_le` with `hrare` in place of the bound proved there
for the pruned check, and `keySwitch_attempt_fail_chk_prob_le` with the round challenge of the
Pallas gate read from 16 bytes. Conditional on `hrare`, on `hz` and on the base field. This is
completeness of the retry policy, not hiding. -/
theorem keySwitch_upper_attempt_fail_chk_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitch.pins → F128)) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare D Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le
      keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProbChk (P := P)
        (upperDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ pS + keySwitchAttemptRest p := by
  have h := upperDecoder_key_attempt_fail_chk_prob_le (Why := Why) R fq2 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le D
    (⟨0, by decide⟩ : Fin keySwitchS.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (keySwitch_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_keySwitch₀ capBound_keySwitch₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))
    hrare q hK hlo hhi
  simp only [keySwitch_pairCount, keySwitch_headerCount, keySwitch_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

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

variable [chk : PublicCheck keySwitchS]

include henc in
/-- **Completeness of the retry policy at the key switch in the order of the Rust for the check
of a `PublicCheck`, from a bound on the test.** Under `hrare`, which is `CheckFailsRare` with
`pS` plus the terms of the field coins, in `keySwitchFirstUpperEncRealGameChk` the hashed prover
with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. The other hypotheses are those of
`keySwitch_firstUpperEnc_rom_exhaustion_degree_prob_le`, which is the case of the pruned check
with `pS = 13 / 50`. It is `keySwitch_rom_exhaustion_chk_prob_le` with the message absorbed
before the search and the round challenge of the Pallas gate read from 16 bytes. The profile
is a parameter. This is not hiding.

This is the statement of `keySwitch_firstUpper_rom_exhaustion_chk_prob_le` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `keySwitch_firstUpper_rom_exhaustion_chk_prob_le` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitch_firstUpperEnc_rom_exhaustion_chk_prob_le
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
    (hrare : CheckFailsRare (keySwitchLayout p P.witnessWords hwords) Novel.beta128 (2 ^ 13)
      (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperEncRealGameChk enc R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr
        hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 :=
  keySwitch_firstUpperEnc_rom_exhaustion_prob_le_of_chk enc henc R₀ fq2 Why paths₁ paths₂ ser serO
      Src T stmt
    head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc
    hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
    (keySwitch_upper_attempt_fail_chk_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x)
      hrare q hK hlo hhi) hc hpre hQ₁

/-- **Completeness of the retry policy at the key switch in the order of the Rust for the check
of a `PublicCheck`, from a bound on the test.** Under `hrare`, which is `CheckFailsRare` with
`pS` plus the terms of the field coins, in `keySwitchFirstUpperRealGameChk` the hashed prover
with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. The other hypotheses are those of
`keySwitch_firstUpper_rom_exhaustion_degree_prob_le`, which is the case of the pruned check
with `pS = 13 / 50`. It is `keySwitch_rom_exhaustion_chk_prob_le` with the message absorbed
before the search and the round challenge of the Pallas gate read from 16 bytes. The profile
is a parameter. This is not hiding. -/
theorem keySwitch_firstUpper_rom_exhaustion_chk_prob_le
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
    (hrare : CheckFailsRare (keySwitchLayout p P.witnessWords hwords) Novel.beta128 (2 ^ 13)
      (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperRealGameChk R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
  apply keySwitch_firstUpperEnc_rom_exhaustion_chk_prob_le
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
  case hrare => exact hrare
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

variable [chk : PublicCheck keySwitchS]

include henc in
/-- **Completeness of the retry policy at the key switch in the order of the Rust for the check
of a `PublicCheck`, from facts on the compiled circuit and a bound on the test.**
`keySwitch_firstUpperEnc_rom_exhaustion_chk_prob_le` for the prover built at pad addresses, with
its hypothesis `TF` proved (`pallas_tableFacts_of_data`): under `hrare` with `pS`, in
`keySwitchFirstUpperEncPallasRealGameChk` the hashed prover with `c ≤ 2 ^ 10` attempts gives the
observer no proof with probability at most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. The other
hypotheses are those of `keySwitch_firstUpperEnc_pallas_rom_exhaustion_degree_prob_le`, which is
the case of the pruned check with `pS = 13 / 50`. It is
`keySwitch_pallas_rom_exhaustion_chk_prob_le` with the message absorbed before the search and
the short round challenge. The profile is a parameter, and the facts on the compiled circuit
are proved for no circuit of Hinoki. This is not hiding.

This is the statement of `keySwitch_firstUpper_pallas_rom_exhaustion_chk_prob_le` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`). `keySwitch_firstUpper_pallas_rom_exhaustion_chk_prob_le` is the
case `plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries`
is the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitch_firstUpperEnc_pallas_rom_exhaustion_chk_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout p words hwords) Novel.beta128
      (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperEncPallasRealGameChk enc R₀ fq2 Why Ad words packingLog coord basis dual rho
        g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies hwords x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 :=
  keySwitch_firstUpperEnc_rom_exhaustion_chk_prob_le enc henc (P := 𝒫) R₀ fq2 Why paths₁ paths₂ ser
      serO
    𝒮 T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hrare q hK
    hlo hhi hc hpre hQ₁

/-- **Completeness of the retry policy at the key switch in the order of the Rust for the check
of a `PublicCheck`, from facts on the compiled circuit and a bound on the test.**
`keySwitch_firstUpper_rom_exhaustion_chk_prob_le` for the prover built at pad addresses, with
its hypothesis `TF` proved (`pallas_tableFacts_of_data`): under `hrare` with `pS`, in
`keySwitchFirstUpperPallasRealGameChk` the hashed prover with `c ≤ 2 ^ 10` attempts gives the
observer no proof with probability at most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. The other
hypotheses are those of `keySwitch_firstUpper_pallas_rom_exhaustion_degree_prob_le`, which is
the case of the pruned check with `pS = 13 / 50`. It is
`keySwitch_pallas_rom_exhaustion_chk_prob_le` with the message absorbed before the search and
the short round challenge. The profile is a parameter, and the facts on the compiled circuit
are proved for no circuit of Hinoki. This is not hiding. -/
theorem keySwitch_firstUpper_pallas_rom_exhaustion_chk_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout p words hwords) Novel.beta128
      (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperPallasRealGameChk R₀ fq2 Why Ad words packingLog coord basis dual rho g
        active data C limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies hwords x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
  apply keySwitch_firstUpperEnc_pallas_rom_exhaustion_chk_prob_le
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
  case hrare => exact hrare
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

variable [chk : PublicCheck keySwitchS]

include henc in
/-- **Completeness of the retry policy at the profile of the key switch authorization in the
order of the Rust, for the check of a `PublicCheck`, from a bound on the test.** Under `hrare`,
which is `CheckFailsRare` with `pS` plus the terms of the field coins, in
`keySwitchKeyFirstUpperEncProfileRealGameChk` the hashed prover with `c ≤ 2 ^ 10` attempts gives
the observer no proof with probability at most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`.

The other hypotheses are those of `keySwitchKey_firstUpperEnc_profile_exhaustion_prob_le`, which
is the case of the pruned check with `pS = 13 / 50`. It is
`keySwitchKey_profile_exhaustion_chk_prob_le` with the decoder `upperDecoder` for
`rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchKeyUpperSites` for `keySwitchKeySites` and the rounds `firstAt` for the gates, and
the same bound; `hn` asks `R₀.nh + 603 ≤ 2 ^ 16` and the framers are short. `2 / 10 ^ 30`
covers the pin solve, the headers, the caps of the two loops of the positions, the stops of the
step list and the searches at their caps; `1 / 2 ^ 152` is the distance of
`keySwitch_firstUpperEnc_rom_numeric_successOnly_chk_finite_security`.

A reader may conclude: the designed prover of those games, with a check whose test fails with
probability at most `pS` plus the terms of the field coins, publishes no proof in `c` attempts with
at most this probability, under the assumed circuit facts. Nothing else. `hrare` is a hypothesis; it
is proved for the exact check with `pS = 0` (`Release.keySwitch_exact_checkFailsRare_lanePads`) and
for the pruned check with `pS = 13 / 50`. The facts on the compiled circuit are assumed and proved
for no circuit of Hinoki. Not claimed: that the prover of the Rust is this prover. Of the listed
differences from the transcript of the Rust, the order of message and search and the challenge of 16
bytes are removed, and the others stay: the digest handed to the ring switch, the context sample,
prime sampling, Fp64 sampling, the framing of the first opening unless `enc` is
`rustOpeningEntries`, the absorbs that are not messages, the caps of the searches; and the framers
and the headers are parameters. The Rust has no rank check and runs one attempt. This is not hiding.

This is the statement of `keySwitchKey_firstUpper_profile_exhaustion_chk_prob_le` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`). `keySwitchKey_firstUpper_profile_exhaustion_chk_prob_le` is the
case `plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries`
is the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_profile_exhaustion_chk_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
        data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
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
  exact keySwitch_firstUpperEnc_pallas_rom_exhaustion_chk_prob_le enc henc
    (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeyUpperSites stmt
    head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ (keySwitchKey_words_le slackBits)
    (keySwitchKey_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (keySwitchKeyUpperSites_sized slackBits)
    (le_of_eq keySwitchKeyCompactBits_length) le_rfl keySwitchKeyCompactBits_le hn' hsp hsf
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hrare PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel) hc hpre hQ₁

/-- **Completeness of the retry policy at the profile of the key switch authorization in the
order of the Rust, for the check of a `PublicCheck`, from a bound on the test.** Under `hrare`,
which is `CheckFailsRare` with `pS` plus the terms of the field coins, in
`keySwitchKeyFirstUpperProfileRealGameChk` the hashed prover with `c ≤ 2 ^ 10` attempts gives
the observer no proof with probability at most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`.

The other hypotheses are those of `keySwitchKey_firstUpper_profile_exhaustion_prob_le`, which
is the case of the pruned check with `pS = 13 / 50`. It is
`keySwitchKey_profile_exhaustion_chk_prob_le` with the decoder `upperDecoder` for
`rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchKeyUpperSites` for `keySwitchKeySites` and the rounds `firstAt` for the gates, and
the same bound; `hn` asks `R₀.nh + 603 ≤ 2 ^ 16` and the framers are short. `2 / 10 ^ 30`
covers the pin solve, the headers, the caps of the two loops of the positions, the stops of the
step list and the searches at their caps; `1 / 2 ^ 152` is the distance of
`keySwitch_firstUpper_rom_numeric_successOnly_chk_finite_security`.

A reader may conclude: the designed prover of those games, with a check whose test fails with
probability at most `pS` plus the terms of the field coins, publishes no proof in `c` attempts
with at most this probability, under the assumed circuit facts. Nothing else. `hrare` is a
hypothesis; it is proved for the exact check with `pS = 0`
(`Release.keySwitch_exact_checkFailsRare_lanePads`) and for the pruned check with
`pS = 13 / 50`. The facts on the compiled circuit are assumed and proved for no circuit of
Hinoki. Not claimed: that the prover of the Rust is this prover. Of the listed differences from
the transcript of the Rust, the order of message and search and the challenge of 16 bytes are
removed, and the others stay: the digest handed to the ring switch, the context sample, prime
sampling, Fp64 sampling, the framing of the first opening, the absorbs that are not messages,
the caps of the searches; and the framers and the headers are parameters. The Rust has no rank
check and runs one attempt. This is not hiding. -/
theorem keySwitchKey_firstUpper_profile_exhaustion_chk_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
  apply keySwitchKey_firstUpperEnc_profile_exhaustion_chk_prob_le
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
  case hrare => exact hrare
  case hc => exact hc
  case hpre => exact hpre
  case hQ₁ => exact hQ₁

end KeySwitchKey

end Recovery

end PQZcash.Hinoki.ZK

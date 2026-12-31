module

public import PQZcash.Hinoki.ZK.KeyOpeningRomComplete
public import PQZcash.Hinoki.ZK.Check.GoodProbAssembled
public import PQZcash.Hinoki.ZK.Check.KeyOpeningRomPlain

@[expose] public section

/-!
# `KeyOpeningRomComplete.lean` for the check of a `PublicCheck`

Declarations of `KeyOpeningRomComplete.lean` for the check of a `PublicCheck` (`Check/Basic.lean`):
`Decoder.goodChk` is in place of `Decoder.good`. The statements of completeness take a bound
`CheckFailsRare` on the test (`Check/GoodProbAssembled.lean`) where the originals use the bounds
proved for the pruned check. Each docstring names its original. None of these is a hiding statement.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace RustDecoder

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Recovery Checks
  NovelCoins GoodProb Prune PositionsLoop

open scoped ENNReal

section Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {header : Stmt → HC → Hd} {G : Geometry}
  {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

variable [chk : PublicCheck S]

/-- `rustDecoder_stepStop_prob_le` for the check of a `PublicCheck`: the same statement and proof
with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem rustDecoder_stepStop_chk_prob_le (piv : Fin G.pins → S.PadIdx) (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (ℰ).laws D (ℰ).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((ℰ).goodChk (Why := Why) D) x ≤
      stepStopBound p := by
  refine (stepStopProb_le (Why := Why) P (ℰ).laws D (ℰ).frame piv _ _ x).trans ?_
  rw [rustDecoder_f128Zero, rustDecoder_pallasZero]
  unfold stepStopBound
  gcongr
  exact castLaw_zero_le_of_card q hK hlo hhi

/-- **One attempt of the model prover with the check of a `PublicCheck` fails with probability at
most the sum of five terms.** It is `key_attempt_fail_prob_le` with `Decoder.goodChk` in place of
`Decoder.good` and `hrare` in place of `hpins`: `ε` bounds the probability that the test fails or
`H0'` fails under the model law of the coins (`CheckFailsRare`). The terms and the other conditions
are those of the original. This is completeness of the retry policy, not hiding. -/
theorem key_attempt_fail_chk_prob_le (cb : Fin S.cubeBlocks) (hcb : (S.blk (.inl cb) : ℕ) = 0)
    (hp : G.pins ≤ 2 ^ G.lanes₀) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin G.pins → F128))
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) {δ₀ δ₁ ε : ℝ≥0∞}
    (hδ₀ : capBound (2 ^ h₁) G.queries₀ K₀ ≤ δ₀) (hδ₁ : capBound (2 ^ h₂) G.queries₁ K₁ ≤ δ₁)
    (hrare : CheckFailsRare D Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ i₀ i₁ ε)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProbChk (P := P) ℰ Why D (cubePiv S cb) x ≤
      (pairCount G.pins : ℝ≥0∞) / 2 ^ 128 +
        (((G.pins * G.pins + 1 + G.pins * 2 ^ h₁ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
          (ε + (h0ExtraCount G : ℝ≥0∞) / 2 ^ 128) + (δ₀ + δ₁)) + stepStopBound p := by
  rw [romFailProbChk, doneFailProb_eq_split]
  exact add_le_add
    (add_le_add
      (cubePiv_pinFail_prob_le (Fp := Fp) (P := P) (Why := Why) R fq2 Novel.beta128 k h₁ h₂ K₀
        K₁ hq₀ hq₁ D cb hcb hp x hz)
      ((ℰ).goodChk_fail_close_chk_prob_le D (cubePiv S cb) x Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁
        i₀ i₁ hi R.z (rustDecoder_hzlaw R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p x hz)
        (rustDecoder_hdec_of_capBound R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p hk hh₁ hh₂
          hδ₀ hδ₁) hrare))
    (rustDecoder_stepStop_chk_prob_le (Why := Why) R fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ D (cubePiv S cb) q
      hK hlo hhi x)

end Attempt

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop

open scoped ENNReal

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
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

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

variable [chk : PublicCheck S]

/-- `key_sim_attempt_fail_prob_le` for the check of a `PublicCheck`: the same statement and proof
with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem key_sim_attempt_fail_chk_prob_le (x : Stmt) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcbits : ∀ b ∈ cbits, b ≤ 9) (hbb : ∀ i, bb i ≤ 64) {pA : ℝ≥0∞}
    (hA : romFailProbChk (P := P) ℰ Why D piv x ≤ pA) :
    ((uniform _).map
        (workSimViewChk₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pA + ((cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
        ((2 * G.lanes₀ + 2 * G.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹) := by
  obtain ⟨s₁, s₂, s₃⟩ := key_stage_sums (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ (p := p) hO
  obtain ⟨c₁, c₂, c₃⟩ :=
    keyWorkChains_coinCount cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT.rounds
  have hov := search_overflow_prob_le (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps cbits nc cap
    ((List.range (2 * G.lanes₀ + 2 * G.lanes₁ + 4)).map bb) hcbits
    (fun b hb => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      exact hbb i)
    (keyWorkChains_sites cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT.searches)
  rw [List.length_map, List.length_range] at hov
  refine (recovery_work_sim_fail_chk_prob_le (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃
    (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps _ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x
    (c₁.trans s₁.symm) (c₂.trans s₂.symm) (c₃.trans s₃.symm) le_rfl le_rfl le_rfl).trans
    (add_le_add ?_ ((add_assoc _ _ _).symm.trans_le hov))
  rw [sqSimView₃_none_prob_chk]
  exact hA

/-- `key_rom_exhaustion_prob_le` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem key_rom_exhaustion_chk_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {ε pfail : ℝ≥0∞}
    (hzk : EventClose
      (keyPlainRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome)
      (keyPlainSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hsim : ((uniform _).map
        (workSimViewChk₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤ pfail) :
    (keyPlainRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      pfail ^ c + ε :=
  (hzk {some false}).1.trans (add_le_add ((fsPlainSimGame_exhaust_prob_le plainLeafBytes c _
    pre).trans (pow_le_pow_left' hsim c)) le_rfl)

end Generic

section JoinSplit2Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
  (D : LayoutS.DataLayout joinSplit2S (DataIdx p P.witnessWords))

variable [chk : PublicCheck joinSplit2S]

/-- **One attempt at IronwoodJoinSplit with two inputs with the check of a `PublicCheck` fails with
probability at most `pS + joinSplit2AttemptRest p`**, from a bound on the test: `hrare` is
`CheckFailsRare` with `pS` plus the terms of the field coins. It is
`joinSplit2_attempt_fail_struct_prob_le` with `hrare` in place of the bound proved there for the
pruned check. This is completeness of the retry policy, not hiding. -/
theorem joinSplit2_attempt_fail_chk_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.joinSplit2.pins → F128)) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare D Novel.beta128 (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le
      joinSplit2_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)))) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProbChk (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 joinSplit2_queries₀_le
          joinSplit2_queries₁_le p)
        Why D joinSplit2Piv x ≤ pS + joinSplit2AttemptRest p := by
  have h := key_attempt_fail_chk_prob_le (Why := Why) R fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le D (⟨0, by decide⟩ : Fin joinSplit2S.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (joinSplit2_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_joinSplit2₀ capBound_joinSplit2₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)))
    hrare q hK hlo hhi
  simp only [joinSplit2_pairCount, joinSplit2_headerCount, joinSplit2_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

end JoinSplit2Attempt

section JoinSplit2Exhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128))

variable [chk : PublicCheck joinSplit2S]

/-- `joinSplit2_rom_exhaustion_prob_le_of` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem joinSplit2_rom_exhaustion_prob_le_of_chk
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProbChk (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p)
        Why (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv x ≤
      pS + joinSplit2AttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2RealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
  have hzk := joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk fq2 Why T stmt head hdr
      hdrO₁
    hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_chk_prob_le R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv ser serO
    T 128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame x joinSplit2_openSized hT hcbits
    (fun i => (joinSplit2Bits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_chk_prob_le R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 joinSplit2Bits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.joinSplit2.lanes₀ + 2 * Geometry.joinSplit2.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.joinSplit2.lanes₀ + 2 * Geometry.joinSplit2.lanes₁ + 4 + nc ≤ 2 ^ 10 by
        have h4 : Geometry.joinSplit2.lanes₀ = 4 := rfl
        have h3 : Geometry.joinSplit2.lanes₁ = 3 := rfl
        omega)
  refine (add_le_add (joinSplit2AttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

/-- **Completeness of the retry policy at IronwoodJoinSplit with two inputs for the check of a
`PublicCheck`, from a bound on the test.** Under `hrare`, which is `CheckFailsRare` with `pS` plus
the terms of the field coins, in `joinSplit2RealGameChk` the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^
149`. The other hypotheses are those of `joinSplit2_rom_exhaustion_tier2_prob_le`, which is the case
of the pruned check with `pS = 100 / 10 ^ 6`. This is not hiding. -/
theorem joinSplit2_rom_exhaustion_chk_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (joinSplit2Layout p P.witnessWords hblocks) Novel.beta128 (2 ^ 18)
      (2 ^ 17) joinSplit2_queries₀_le joinSplit2_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128))))
    (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2RealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 :=
  (joinSplit2_rom_exhaustion_prob_le_of_chk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
      paths₂
    ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (joinSplit2_attempt_fail_chk_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) hrare q
      hK hlo hhi) hc hpre hQ₁)

end JoinSplit2Exhaust

end Recovery

end PQZcash.Hinoki.ZK

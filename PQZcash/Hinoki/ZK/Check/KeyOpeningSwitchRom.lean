module

public import PQZcash.Hinoki.ZK.KeyOpeningSwitchRom
public import PQZcash.Hinoki.ZK.Check.KeyOpeningRomComplete

@[expose] public section

/-!
# `KeyOpeningSwitchRom.lean` for the check of a `PublicCheck`

Declarations of `KeyOpeningSwitchRom.lean` for the check of a `PublicCheck` (`Check/Basic.lean`):
`Decoder.goodChk` is in place of `Decoder.good`. The statements of completeness take a bound
`CheckFailsRare` on the test (`Check/GoodProbAssembled.lean`) where the originals use the bounds
proved for the pruned check. Each docstring names its original. None of these is a hiding statement.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop

open scoped ENNReal

section KeySwitchAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
  (D : LayoutS.DataLayout keySwitchS (DataIdx p P.witnessWords))

variable [chk : PublicCheck keySwitchS]

/-- **One attempt at the key switch with the check of a `PublicCheck` fails with probability at most
`pS + keySwitchAttemptRest p`**, from a bound on the test: `hrare` is `CheckFailsRare` with `pS`
plus the terms of the field coins. It is `keySwitch_attempt_fail_struct_prob_le` with `hrare` in
place of the bound proved there for the pruned check. This is completeness of the retry policy, not
hiding. -/
theorem keySwitch_attempt_fail_chk_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitch.pins → F128)) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare D Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le
      keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProbChk (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ pS + keySwitchAttemptRest p := by
  have h := key_attempt_fail_chk_prob_le (Why := Why) R fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le D (⟨0, by decide⟩ : Fin keySwitchS.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (keySwitch_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_keySwitch₀ capBound_keySwitch₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))
    hrare q hK hlo hhi
  simp only [keySwitch_pairCount, keySwitch_headerCount, keySwitch_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

end KeySwitchAttempt

section KeySwitchExhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))

variable [chk : PublicCheck keySwitchS]

/-- `keySwitch_rom_exhaustion_prob_le_of` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem keySwitch_rom_exhaustion_prob_le_of_chk
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProbChk (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p)
        Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv x ≤
      pS + keySwitchAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchRealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
  have hzk := keySwitch_rom_numeric_successOnly_chk_finite_security fq2 Why T stmt head hdr hdrO₁
      hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_chk_prob_le R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv ser serO
    T 128 keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame x keySwitch_openSized hT hcbits
    (fun i => (keySwitchBits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_chk_prob_le R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchBits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.keySwitch.lanes₀ + 2 * Geometry.keySwitch.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.keySwitch.lanes₀ + 2 * Geometry.keySwitch.lanes₁ + 4 + nc ≤ 2 ^ 10 by
        have h4 : Geometry.keySwitch.lanes₀ = 4 := rfl
        have h3 : Geometry.keySwitch.lanes₁ = 3 := rfl
        omega)
  refine (add_le_add (keySwitchAttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

end KeySwitchExhaust

end Recovery

end PQZcash.Hinoki.ZK

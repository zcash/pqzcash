module

public import PQZcash.Hinoki.ZK.KeyOpeningRomComplete
public import PQZcash.Hinoki.ZK.KeyOpeningSwitch

@[expose] public section

/-!
# The retry policy at the key switch: every term but the positions

`KeyOpeningRomComplete.lean` bounds how often the designed prover publishes no proof at
`2 ^ 16` and `2 ^ 17` words. This file has the same chain at the key switch, as far as it is
proved: the loops of the positions, the field coins of the check and the searches. **The
term of the positions is a hypothesis here.** So this file has no completeness statement
without a hypothesis on the positions. `KeyOpeningSwitchDegree.lean` proves a bound on that
term, `13 / 50`, and states the bounds of this file without the hypothesis on the positions,
with a weak constant. Every statement here holds for every head `head`, so in both orders of
the transcript ("Both orders of the transcript", `KeyOpeningRom.lean`).

This is statement 2 of three that are kept apart: completeness of the retry policy of the
designed prover, with the caps of the model. It is not hiding
(`keySwitch_rom_numeric_successOnly_finite_security` is statement 3 and has no such
hypothesis) and not a statement about the Rust.

## Results

* `capBound_keySwitch₀`, `capBound_keySwitch₁`: with the cap `128` a loop of the positions
  stops without its distinct positions with probability at most `2 ^ -430` at level 0 (`54`
  among `2 ^ 13`) and `2 ^ -725` at level 1 (`32` among `2 ^ 13`). The cap `128` is the one
  of `keySwitchRealGame`; with the cap `64` the bound is above `1` at level 0.
* `keySwitchAttemptRest p`: the terms of one attempt that do not depend on the positions, at
  most `1 / 10 ^ 30` (`keySwitchAttemptRest_le`).
* `keySwitch_attempt_fail_struct_prob_le`: one attempt fails with probability at most
  `pS + keySwitchAttemptRest p`. CONDITIONAL on a bound `pS` on the positions.
* `keySwitch_rom_exhaustion_prob_le_of`: `c` attempts give no proof with probability at most
  `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. CONDITIONAL on the bound of one attempt.

## What is not covered

A value of `pS`: it is in `KeyOpeningSwitchDegree.lean`. The set of positions is
`Prune.coinFreeBadPruned beta128 keySwitchS (2 ^ 13) (2 ^ 13)`; the bounds on it at the other
sizes need `54 + 32` low coordinates and the key switch has `53` final words
(`Prune.keySwitch_not_queries_low`), so the value proved there, `13 / 50`, comes from another
count (`CoinFreeDegree.lean`) and is weak. The rate of the check
measured at the full-message geometry of 64 final words (`notes/coverage-general.md` §4.6: no
rejection in 60,000 attempts) is not a term of any statement. The caps are of the model: the
loops of the Rust have none.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace RustDecoder

open PositionsLoop
open scoped ENNReal

/-- The cap of the positions of level 0 at the key switch: `54` positions among `2 ^ 13` and a
cap of `128` squeezes. The bound is not tight. -/
theorem capBound_keySwitch₀ : capBound (2 ^ 13) 54 128 ≤ ((2 : ℝ≥0∞) ^ 430)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-- The cap of the positions of level 1 at the key switch: `32` positions among `2 ^ 13` and a
cap of `128` squeezes. The bound is not tight. -/
theorem capBound_keySwitch₁ : capBound (2 ^ 13) 32 128 ≤ ((2 : ℝ≥0∞) ^ 725)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal

/-- An opening of the key switch has one pair of binding points. -/
theorem keySwitch_pairCount : pairCount Geometry.keySwitch.pins = 1 := by decide

/-- **The terms of the failure of one attempt at the key switch that do not depend on the
positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 14) / 2 ^ 128` for the headers with
binding points in `HeaderBad`; `57 / 2 ^ 128`, `30 * 6784 / 2 ^ 128` and `17957 / 2 ^ 128`
for the field coins of the pruned check; `83 / 2 ^ 128` for a zero among the coins that only
the zero-coin rule of the designed prover tests; `2 ^ -430 + 2 ^ -725` for the caps `128` of
the two loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def keySwitchAttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 14) / 2 ^ 128 +
    ((57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)) + 83 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 430)⁻¹ + ((2 : ℝ≥0∞) ^ 725)⁻¹)) + stepStopBound p

set_option exponentiation.threshold 1024 in
/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -108`. -/
theorem keySwitchAttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : keySwitchAttemptRest p ≤ 1 / 10 ^ 30 := by
  have hs : stepStopBound p ≤
      2 ^ 16 * (1 / 2 ^ 128) + 2 ^ 16 * (1 / 2 ^ 258) + 2 ^ 16 * (1 / 2 ^ 128) := by
    unfold stepStopBound
    rw [mul_add]
    gcongr <;> exact_mod_cast ‹_›
  refine (add_le_add_right hs _).trans ?_
  have hc : (1 : ℝ≥0∞) / 10 ^ 30 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [one_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section KeySwitchAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
  (D : LayoutS.DataLayout keySwitchS (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at the key switch fails with probability at most
`pS + keySwitchAttemptRest p`, for a set `Struct` of positions of probability at most `pS`
that contains `coinFreeBadPruned`.** The check is that of the designed prover: the pruned
check **and the reject of a zero coin** (the term `83 / 2 ^ 128` of `keySwitchAttemptRest`).
It is `key_attempt_fail_prob_le` with `hpins` proved up to the positions
(`Prune.keySwitch_goodCheckPruned_fail_pins_struct_prob_le`) and the caps `128` bounded
(`capBound_keySwitch₀`, `capBound_keySwitch₁`). Any profile, compiled relation and data
layout; the pivots are `keySwitchPiv`.

**CONDITIONAL on the positions**: `hstruct`, `hcf`. `keySwitch_attempt_fail_degree_prob_le`
(`KeyOpeningSwitchDegree.lean`) is this theorem at `Struct = coinFreeBadPruned` with the
proved `pS = 13 / 50`. Conditional
also on `hz`, the binding points of the header of uniform blocks are uniform; and on the base
field, `hK`, `hlo`, `hhi`. This is completeness of the retry policy of the designed prover,
not hiding. -/
theorem keySwitch_attempt_fail_struct_prob_le (x : Stmt)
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
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ pS + keySwitchAttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le D (⟨0, by decide⟩ : Fin keySwitchS.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (keySwitch_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_keySwitch₀ capBound_keySwitch₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))
    (fun hd pub hbad =>
      (keySwitch_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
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

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitch_rom_exhaustion_prob_le_of` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `keySwitch_rom_exhaustion_prob_le_of` is the case
`PublicCheck.pruned`. -/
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

/-- **Completeness of the retry policy of the hashed prover at the key switch, from a bound on
one attempt.** If one attempt without searches fails with probability at most
`pS + keySwitchAttemptRest p` (`hatt`), then in the real game `keySwitchRealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`. The observer makes at most `2 ^ 64` queries to each
oracle before the proof and none after it: it reports whether it got a proof.
`2 / 10 ^ 30` bounds `keySwitchAttemptRest p` and the searches at their caps. `1 / 2 ^ 152` is
the distance of `keySwitch_rom_numeric_successOnly_finite_security` and is not shown to be
needed.

**CONDITIONAL on `hatt`.** `keySwitch_attempt_fail_struct_prob_le` gives `hatt` from a bound
`pS` on the positions at which the part of level 1 without a coin fails; the statement says
nothing for `pS ≥ 1`. `keySwitch_rom_exhaustion_degree_prob_le` (`KeyOpeningSwitchDegree.lean`)
is this statement with the proved `pS = 13 / 50`.

The other hypotheses are those of `keySwitch_rom_numeric_successOnly_finite_security`, and:
`hcbits`, a search of the compact proof has at most 9 bits, which holds for the measured keys
and is not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a search"); `hsp`,
`hsf`, the step list of `p` has at most `2 ^ 16` sacrifices of each kind. The profile is a
parameter; `TF` and `hT` are hypotheses. This is statement 2 of three, with the caps of the
model; it is not hiding. -/
theorem keySwitch_rom_exhaustion_prob_le_of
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
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p)
        Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv x ≤
      pS + keySwitchAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 :=
  keySwitch_rom_exhaustion_prob_le_of_chk (chk := PublicCheck.pruned keySwitchS) fq2 Why T stmt head
    hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb
    hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hatt hc hpre hQ₁

end KeySwitchExhaust

end Recovery

end PQZcash.Hinoki.ZK

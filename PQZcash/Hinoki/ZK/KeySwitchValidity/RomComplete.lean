module

public import PQZcash.Hinoki.ZK.KeyOpeningRomComplete
public import PQZcash.Hinoki.ZK.KeySwitchValidity.Rom

@[expose] public section

/-!
# Completeness of the retry policy at the opening of the key switch validity

`KeyOpeningRomComplete.lean` bounds the probability that one attempt of the designed prover
fails and the probability that the observer gets no proof after `c` attempts, for any opening of
a key, and evaluates both at four keys of `KeyOpening.lean`. This file evaluates them at the
opening of the key switch validity (`KeySwitchValidity/Opening.lean`), which has 16 lanes at
level 1. No proof of a general theorem is repeated: `key_attempt_fail_prob_le`,
`key_sim_attempt_fail_prob_le` and `key_rom_exhaustion_prob_le` take any geometry.

With no hypothesis on the positions: one attempt fails with probability at most
`182 / 10 ^ 6 + keySwitchValidityAttemptRest p`, and the observer gets no proof after
`c ≤ 2 ^ 10` attempts with probability at most `(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

`182 / 10 ^ 6` is the proved bound on the positions at which the pruned check fails for a reason
that does not depend on the field coins
(`Prune.keySwitchValidity_coinFreeBadPruned_tier2_prob_le`, `KeyOpeningWideRoom.lean`). It is an
upper bound, not the rate of the check, and the rate at this key was not measured. It is about
four times the `43 / 10 ^ 6` of the Orchard key switch, which has the same queries: the tree of
level 1 has half as many columns here, and a block of level 0 holds 16 positions, so 120 pairs
of them in place of 28.

These statements are completeness of the retry policy of the designed prover with the caps of
the model. They are not hiding statements.

## What is not stated at this key

The conditional bounds under `Prune.CoinFreeIndepPruned`, which the keys with 8 lanes at level 1
have in theorems named `_indep_`. The sets `extraWide` and the bound `wideBoundReal` take the
number of lanes as an argument, so the statements would need no new general theorem. They are
left out on purpose: the hypothesis is proved at no key, its only support is numerical evidence
at `2 ^ 15` words and 8 lanes, and whether the same patterns are the right ones at 16 lanes was
not examined. A theorem under it here would suggest a number with nothing behind it.

## What stays a hypothesis

The profile `p` is a parameter. `TF` and `hT` are hypotheses, as in `KeySwitchValidity/Rom.lean`;
so are `hsp`, `hsf` (at most `2 ^ 16` sacrifices of each kind in the step list of `p`), `hcbits`
(a search of the compact proof has at most 9 bits), `hz` and the base field. The one honest
proof of this key that was measured has searches of the compact proof of at most 9 bits; that is
one proof, and key validation admits up to 11 bits.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal


/-- An opening of the key switch validity has one pair of binding points. -/
theorem keySwitchValidity_pairCount : pairCount Geometry.keySwitchValidity.pins = 1 := by decide

/-- **The terms of the failure of one attempt at the key switch validity that do not
depend on the positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 20) / 2 ^ 128` for the headers
with binding points in `HeaderBad`; `57 / 2 ^ 128`, `30 * 118528 / 2 ^ 128` and `503998 / 2 ^ 128`
for the field coins of the pruned check; `74 / 2 ^ 128` for a zero among the coins that only the
zero-coin rule of the designed prover tests; `2 ^ -280 + 2 ^ -380` for the caps `64` of the two
loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def keySwitchValidityAttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 20) / 2 ^ 128 +
    ((57 / 2 ^ 128 + (30 * 118528 / 2 ^ 128 + 503998 / 2 ^ 128)) + 74 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + stepStopBound p

/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -104`. -/
theorem keySwitchValidityAttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : keySwitchValidityAttemptRest p ≤ 1 / 10 ^ 30 := by
  unfold keySwitchValidityAttemptRest
  exact_mod_cast attemptRest_le hsp hsf (h := 5 + 2 ^ 20) (a := 30 * 118528) (b := 503998)
    (z := 74) (e₀ := 280) (e₁ := 380) (by norm_num) (by norm_num) (by norm_num)

section KeySwitchValidityAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitchValidity.pins → F128)}
  (D : LayoutS.DataLayout keySwitchValidityS (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at the key switch validity fails with probability at most
`pS + keySwitchValidityAttemptRest p`**, for a set `Struct` of positions of probability at most `pS`
that contains `coinFreeBadPruned`. The check is that of the designed prover: the pruned check **and
the reject of a zero coin** (the term `74 / 2 ^ 128` of `keySwitchValidityAttemptRest`). It is
`key_attempt_fail_prob_le` with `hpins` proved
(`Prune.keySwitchValidity_goodCheckPruned_fail_pins_struct_prob_le`) and the caps bounded
(`capBound_keySwitchValidity₀`, `capBound_keySwitchValidity₁`). Any profile, compiled relation and
data layout; the pivots are `keySwitchValidityPiv`.

Conditional on `hstruct`, `hcf`; on `hz`, the binding points of the header of uniform blocks are
uniform; and on the base field, `hK`, `hlo`, `hhi`. This is completeness of the retry policy of the
designed prover, not hiding. -/
theorem keySwitchValidity_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitchValidity.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 19) Geometry.keySwitchValidity.queries₀ ×
      PosSet (2 ^ 17) Geometry.keySwitchValidity.queries₁))
    (hstruct : (patternLaw (2 ^ 19) (2 ^ 17) keySwitchValidity_queries₀_le
      keySwitchValidity_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 keySwitchValidityS (2 ^ 19) (2 ^ 17) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le p)
        Why D keySwitchValidityPiv x ≤ pS + keySwitchValidityAttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le D (⟨0, by decide⟩ : Fin keySwitchValidityS.cubeBlocks) rfl (by
        decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (keySwitchValidity_squeezes 0).2.2.2 (by
        norm_num)
    (by norm_num) capBound_keySwitchValidity₀ capBound_keySwitchValidity₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 118528 / 2 ^ 128 + 503998 / 2 ^ 128)))
    (fun hd pub hbad =>
      (Prune.keySwitchValidity_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct
          hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [keySwitchValidity_pairCount, keySwitchValidity_headerCount,
      keySwitchValidity_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at the key switch validity fails with probability at most
`182 / 10 ^ 6 + keySwitchValidityAttemptRest p`, with no hypothesis on the positions.**
`keySwitchValidity_attempt_fail_struct_prob_le` with the proved bound `182 / 10 ^ 6` on
`coinFreeBadPruned` (`Prune.keySwitchValidity_coinFreeBadPruned_tier2_prob_le`). The check is the
pruned check and the reject of a zero coin. `182 / 10 ^ 6` is a proved upper bound, not the rate of
the check: no measurement is carried over from `2 ^ 15` words. Conditional on `hz` and on the base
field. This is completeness of the retry policy of the designed prover. -/
theorem keySwitchValidity_attempt_fail_tier2_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitchValidity.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 17 64 64 keySwitchValidity_queries₀_le
          keySwitchValidity_queries₁_le p)
        Why D keySwitchValidityPiv x ≤ 182 / 10 ^ 6 + keySwitchValidityAttemptRest p :=
  keySwitchValidity_attempt_fail_struct_prob_le R fq2 Why D x hz _
    Prune.keySwitchValidity_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

end KeySwitchValidityAttempt

/-- `182 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 183 / 10 ^ 6`. -/
theorem keySwitchValidity_tier2_round_le : (182 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 183 / 10 ^ 6 := by
  exact_mod_cast div_ten_pow_round_le (a := 182) (b := 183) (k := 6) (by norm_num) (by norm_num)

section KeySwitchValidityExhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128))

/-- **Completeness of the retry policy of the hashed prover at the key switch validity, from a bound
on one attempt.** If one attempt without searches fails with probability at most
`pS + keySwitchValidityAttemptRest p` (`hatt`), then in the real game `keySwitchValidityRealGame`
the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The observer makes at most `2 ^ 64` queries to each oracle
before the proof and none after it: it reports whether it got a proof. `2 / 10 ^ 30` bounds
`keySwitchValidityAttemptRest p` and the searches at their caps. `1 / 2 ^ 149` is the distance of
`keySwitchValidity_rom_numeric_successOnly_finite_security_of_le` and is not shown to be needed.

The hypotheses are those of that theorem, and: `hcbits`, a search of the compact proof has at most 9
bits (see the module docstring of `KeyOpeningRomComplete.lean`); `hsp`, `hsf`, the step list of `p`
has at most `2 ^ 16` sacrifices of each kind. The profile is a parameter; `TF` and `hT` are
hypotheses. -/
theorem keySwitchValidity_rom_exhaustion_prob_le_of
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitchValidity.pins →
        F128))
      (Fin Geometry.keySwitchValidity.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit →
          Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchValidity.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 395) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p)
        Why (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv x ≤
      pS + keySwitchValidityAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchValidityRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
  have hzk := keySwitchValidity_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head
      hdr
      hdrO₁
    hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le Why (keySwitchValidityLayout p P.witnessWords hblocks)
        keySwitchValidityPiv ser serO
    T 128 keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame x keySwitchValidity_openSized hT
        hcbits
    (fun i => (keySwitchValidityBits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchValidityBits
        stmt
        head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.keySwitchValidity.lanes₀ + 2 * Geometry.keySwitchValidity.lanes₁ + 4 + nc : ℕ)
          :
          ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.keySwitchValidity.lanes₀ + 2 * Geometry.keySwitchValidity.lanes₁ + 4 + nc ≤
          2
          ^ 10 by
        have h4 : Geometry.keySwitchValidity.lanes₀ = 4 := rfl
        have h4' : Geometry.keySwitchValidity.lanes₁ = 4 := rfl
        omega)
  refine (add_le_add (keySwitchValidityAttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

/-- **Completeness of the retry policy of the hashed prover at the key switch validity, with no
hypothesis on the positions.** In the real game `keySwitchValidityRealGame` the hashed prover with
`c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, for an observer with at most `2 ^ 64` queries to each oracle
before the proof and none after it. `183 / 10 ^ 6` per attempt is the proved bound `182 / 10 ^ 6` on
the positions (`Prune.keySwitchValidity_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29`
for everything else. The check of an attempt is that of the designed prover: the pruned check and
the reject of a zero coin.

It holds for a step list with at most `395` searches of the compact proof, each of at most 9 bits,
and at most `44` of the circuit transcript. The counts are those of one honest proof of the key at
common `a71b2fe4` (`KeySizes.keySwitchValidity`); the 9 bits are the widest search of that proof and
are not a rule of the Rust (see the module docstring of `KeyOpeningRomComplete.lean`). **The profile
is a parameter**: `TF`, `hT`, `hsp`, `hsf` are hypotheses, as in
`keySwitchValidity_rom_numeric_successOnly_finite_security_of_le`. The base field has `q` elements,
`2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model. It is not hiding, and not a statement about the Rust. The bound is a proved upper
bound; the rate of the check at this key was not measured. -/
theorem keySwitchValidity_rom_exhaustion_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitchValidity.pins →
        F128))
      (Fin Geometry.keySwitchValidity.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit →
          Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchValidity.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 395) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchValidityRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (183 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  (keySwitchValidity_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
      paths₂
    ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (keySwitchValidity_attempt_fail_tier2_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q
        hK
        hlo
      hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' keySwitchValidity_tier2_round_le c) le_rfl)

end KeySwitchValidityExhaust

end Recovery

end PQZcash.Hinoki.ZK

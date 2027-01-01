module

public import PQZcash.Hinoki.ZK.KeyOpeningInstance
public import PQZcash.Hinoki.ZK.KeySwitchValidity.RomPallas

@[expose] public section

/-!
# The attempt of the simulator at the opening of the key switch validity

`KeyOpeningInstance.lean` defines one attempt of the simulator of the games (`keySimView`) and
shows, at the four Recovery keys of `KeyOpening.lean`, that it returns a view for some
randomness. This file does the same at the opening of the key switch validity
(`KeySwitchValidity/Opening.lean`): an attempt of the simulator returns no view with probability
at most `183 / 10 ^ 6`, so some randomness gives a view. The simulator reads the statement and
its own randomness, and no witness.

The profile `p` is a parameter and `hT`, `hsp`, `hsf`, `hcbits` and the base field are
hypotheses. The artificial instance of `KeyOpeningInstance.lean`, at the profile of the old key
of `2 ^ 15` words, is not repeated here: `KeySwitchValidity/ProfileRom.lean` has an instance at
the measured profile of this key.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal

section KeySwitchValiditySim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at the key switch validity**: `keySimView` at the
parameters of `keySwitchValiditySimGame`. -/
noncomputable def keySwitchValiditySimView
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451) (x : Stmt) :=
  keySimView R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le Why
    (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv ser serO T 128
        keySwitchValidityBits stmt
    head hdr hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at the key switch validity returns no view with probability at
most `183 / 10 ^ 6`, with no hypothesis on the positions.** The probability is over the uniform
randomness of the simulator. `183 / 10 ^ 6` is the proved bound `182 / 10 ^ 6` on the positions
(`Prune.keySwitchValidity_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for the other
terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `395` searches of the
compact proof of at most 9 bits each and at most `44` of the circuit transcript; on `hsp`, `hsf`, at
most `2 ^ 16` sacrifices of each kind; and on the base field. The 9 bits hold for the one measured
proof of this key and are not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a
search"). This is completeness of an attempt of the simulator, not hiding. -/
theorem keySwitchValidity_sim_attempt_fail_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 395) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (keySwitchValiditySimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks
        x)).toOuterMeasure {none} ≤
      183 / 10 ^ 6 := by
  have hatt := keySwitchValidity_attempt_fail_tier2_prob_le (P := P) R₀.withPoints fq2 Why
    (keySwitchValidityLayout p P.witnessWords hblocks) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le Why (keySwitchValidityLayout p P.witnessWords hblocks)
        keySwitchValidityPiv ser serO T
    128 keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame x keySwitchValidity_openSized hT
        hcbits
        (fun i =>
    (keySwitchValidityBits_le i).trans (by norm_num)) hatt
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
  refine (hsim.trans ?_).trans keySwitchValidity_tier2_round_le
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (keySwitchValidityAttemptRest_le hsp hsf) hsearch).trans_eq
      ?_)
  rw [← ENNReal.add_div]
  norm_num

/-- **The simulator at the key switch validity returns a view for some randomness**,
under the hypotheses of `keySwitchValidity_sim_attempt_fail_tier2_prob_le`: an attempt fails with
probability at most `183 / 10 ^ 6`, which is below `1`. -/
theorem keySwitchValidity_sim_view_exists
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 395) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, keySwitchValiditySimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks x ρ
        ≠
      none :=
  exists_ne_none_of_prob_lt_one _
    ((keySwitchValidity_sim_attempt_fail_tier2_prob_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
        ser
      serO hblocks hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end KeySwitchValiditySim

end Recovery

end PQZcash.Hinoki.ZK

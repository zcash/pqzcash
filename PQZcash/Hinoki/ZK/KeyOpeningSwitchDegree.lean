module

public import PQZcash.Hinoki.ZK.CoinFreeDegree
public import PQZcash.Hinoki.ZK.KeyOpeningSwitchRom

@[expose] public section

/-!
# The retry policy at the key switch: a proved bound on the positions

`KeyOpeningSwitchRom.lean` bounds how often the designed prover publishes no proof at the key
switch, given a bound `pS` on the positions at which the part of level 1 without a coin fails.
This file proves a value of `pS` and states the bounds without that hypothesis. It is
statement 2 of three that are kept apart: completeness of the retry policy of the designed
prover, with the caps of the model. It is not hiding and not a statement about the Rust. Every
statement here holds for every head `head`, so in both orders of the transcript ("Both orders of
the transcript", `KeyOpeningRom.lean`).

**The value is `13 / 50`. It has no hypothesis, and it is weak.** It comes from a degree count
(`CoinFreeDegree.lean`) that uses of the basis only its linear independence over `ZMod 2`. That
count has a free parameter `d`: any `d` with `d + 32 ≤ 53` and `54 * 2 ≤ d * 2 ^ 3` gives a
bound, and the bound grows with `d`. The value here is at `d = 14`, the least such `d` (at
`d = 13` the room condition is `108 ≤ 104`). The proof on paper
(`notes/keyswitch-completeness.md` §9) takes for `d` all the final words outside the opened
columns; that choice is not needed, because the count runs on the vectors supported on the
first `d + 32` final words and independence there gives independence on all 53. No count that
ignores the basis can be small: for a basis equal to its twist the set without the pruning has
probability about `54 · 32 / 2 ^ 13`, `0.21` (`notes/generic-geometry.md` §9.4 (d), an
argument on paper), so `13 / 50` is near what this method can give. The check was measured to
fail on the positions at a rate of about `1.9 / 10 ^ 6` at the full-message geometry of 64 final
words (`notes/keyswitch-completeness.md`: 119 patterns in 62.5 million); it was not measured at
53 blocks. So the bounds here show that the loop ends, with a cap that is larger than the prover
needs: the failure of `c` attempts is at most `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, below
`1 / 2 ^ 128` from `c = 66` attempts.

**The sharp form is conditional.** Under `Prune.CoinFreeIndepPruned` at the key switch, the
hypothesis that the other sizes have and that is proved at none, one attempt fails on the
positions with probability at most `50 / 10 ^ 6`. The evidence for the hypothesis at the key
switch is the measurement of `notes/keyswitch-completeness.md`, at the full-message geometry:
all 119 failing patterns are inside `extraWide 5`.

## Results

* `Prune.keySwitch_coinFreeBadPruned_degree_prob_le`: `pS ≤ 13 / 50`, no hypothesis.
* `keySwitch_attempt_fail_degree_prob_le`, `keySwitch_rom_exhaustion_degree_prob_le`,
  `keySwitch_rom_exhaustion_degree_cap_prob_le`: one attempt, `c` attempts, and `c ≥ 66`
  attempts. No hypothesis on the positions.
* `Prune.keySwitch_extraWide_prob_le`: the patterns `extraWide 5` have probability at most
  `50 / 10 ^ 6` at the key switch.
* `keySwitch_attempt_fail_indep_prob_le`, `keySwitch_rom_exhaustion_indep_prob_le`:
  CONDITIONAL on `CoinFreeIndepPruned`.

## What is not covered

The exhaustion bounds keep the hypotheses of `keySwitch_rom_exhaustion_prob_le_of` on the
profile and the compiled relation (`TF`, `hT`, `hcbits`, `hsp`, `hsf`); the forms for the
prover at pad addresses and for the fixed profile of the key switch authorization are in
`KeyProfilesSwitchDegree.lean`. The caps are of the model: the loops of the Rust have none.
The sharper mix of `notes/keyswitch-completeness.md`, which separates the third round by a second
event, is not formalized: the count here charges the later rounds to one event, two opened positions
of level 0 that differ only in their lowest bit, with probability at most `1431 / 8139`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Prune

open PQZcash.Fields LayoutS Disclosures GoodProb Novel

open scoped ENNReal

section Positions

attribute [local instance] zmodModule128

/-- **At the key switch the part of `Level.Good` at level 1 without a coin fails, for the
pruned singles, with probability at most `13 / 50` over the opened positions.** No
hypothesis. It is `DegreeCount.coinFreeBadPruned_degree_prob_le` with `d = 14`:
`1792 / 8161 + 1431 / 8139 · 1344 / 8161`, about `0.2486`. The trees have `2 ^ 13` and `2 ^ 13`
positions.

**`d` is a choice.** Every `d` with `d + 32 ≤ 53` and `54 * 2 ≤ d * 2 ^ 3` gives a bound, and
`14` is the least: `d = 21`, all the final words outside the opened columns, gives a weaker bound. The
key switch has no block pad, so the hypothesis on `lowFinal` holds for every `d`.

The bound is far above the rate measured at the full-message geometry, about `1.9 / 10 ^ 6`
(`notes/keyswitch-completeness.md`). It is below `1`, which is what the retry loop needs. -/
theorem keySwitch_coinFreeBadPruned_degree_prob_le :
    (patternLaw (G := Geometry.keySwitch) (2 ^ 13) (2 ^ 13) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 keySwitchS (2 ^ 13) (2 ^ 13)) ≤
      13 / 50 := by
  have h := DegreeCount.coinFreeBadPruned_degree_prob_le beta128 keySwitchS
    linearIndependent_beta128 (d := 14) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (fun u _ => Family.keySwitch.lowFinal_of_low u fun i hi =>
      absurd i.isLt (Nat.not_lt.mpr hi)) (2 ^ 13) (2 ^ 13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine h.trans ?_
  have e1 : Geometry.keySwitch.queries₁ * (14 * 2 ^ (Geometry.keySwitch.lanes₁ - 1)) = 1792 := by
    decide
  have e2 : 2 ^ 13 + 1 - Geometry.keySwitch.queries₁ = 8161 := by decide
  have e3 : Geometry.keySwitch.queries₀ * (Geometry.keySwitch.queries₀ - 1) / 2 = 1431 := by
    decide
  have e4 : 2 ^ 13 + 1 - Geometry.keySwitch.queries₀ = 8139 := by decide
  have e5 : Geometry.keySwitch.queries₁ * (14 * (2 ^ (Geometry.keySwitch.lanes₁ - 1) - 1)) =
      1344 := by decide
  rw [e1, e2, e3, e4, e5]
  have hc : (13 / 50 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  norm_num

end Positions

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at the key switch. -/
theorem keySwitch_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (54 / 2 ^ 13) (32 / 2 ^ 13) (k + 1) ≤
      50 / 10 ^ 6 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At the key switch the patterns `extraWide` of the blocks `1, …, 5` have probability at
most `50 / 10 ^ 6`**, under `patternLaw` with `2 ^ 13` and `2 ^ 13` positions. This is the
number that `CoinFreeIndepPruned` would give; that hypothesis is not proved at this size. -/
theorem keySwitch_extraWide_prob_le :
    (patternLaw (2 ^ 13) (2 ^ 13) (by decide) (by decide)).toOuterMeasure
        (extraWide Geometry.keySwitch (2 ^ 13) (2 ^ 13) 5) ≤ 50 / 10 ^ 6 := by
  exact_mod_cast extraWide_prob_le_of_real Geometry.keySwitch (2 ^ 13) (2 ^ 13)
    (by decide) (by decide) 5 (p₀ := 54 / 2 ^ 13) (p₁ := 32 / 2 ^ 13) (a := 50) (b := 10 ^ 6)
    (by norm_num [Geometry.keySwitch]) (by norm_num [Geometry.keySwitch])
    (by exact_mod_cast keySwitch_wideBoundReal_sum_le)

end Prune

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal

/-- `13 / 50 + 2 / 10 ^ 30 ≤ 2601 / 10 ^ 4`. -/
theorem keySwitch_degree_round_le : (13 / 50 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 2601 / 10 ^ 4 := by
  have hc : (2601 / 10 ^ 4 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- `(2601 / 10 ^ 4) ^ 66 + 1 / 2 ^ 152 ≤ 1 / 2 ^ 128`: the first term is about
`0.853 / 2 ^ 128`. With `65` the inequality fails. -/
theorem keySwitch_degree_cap_le :
    (2601 / 10 ^ 4 : ℝ≥0∞) ^ 66 + 1 / 2 ^ 152 ≤ 1 / 2 ^ 128 := by
  have hc : (1 / 2 ^ 128 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have h1 : (2601 / 10 ^ 4 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have h2 : ∀ n : ℕ, (2601 / 10 ^ 4 : ℝ≥0∞) ^ n ≠ ⊤ := fun n => ENNReal.pow_ne_top h1
  have h3 : (1 / 2 ^ 152 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h2 _, h3⟩) hc).mp ?_
  rw [ENNReal.toReal_add (h2 _) h3]
  simp only [one_div, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  norm_num

/-- `50 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 51 / 10 ^ 6`. -/
theorem keySwitch_indep_round_le : (50 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 51 / 10 ^ 6 := by
  exact_mod_cast div_ten_pow_round_le (a := 50) (b := 51) (k := 6) (by norm_num) (by norm_num)

section KeySwitchAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
  (D : LayoutS.DataLayout keySwitchS (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at the key switch fails with probability at most
`13 / 50 + keySwitchAttemptRest p`, with no hypothesis on the positions.** It is
`keySwitch_attempt_fail_struct_prob_le` with the proved bound
`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`. The check is that of the designed prover:
the pruned check and the reject of a zero coin. Any profile, compiled relation and data
layout; the pivots are `keySwitchPiv`.

**No hypothesis on the positions, and a weak constant**: the rate of the positions measured at
the full-message geometry is about `1.9 / 10 ^ 6`. Conditional on `hz`, the binding points of
the header of uniform blocks are uniform; and on the base field, `hK`, `hlo`, `hhi`. This is
completeness of the retry policy of the designed prover, not hiding. -/
theorem keySwitch_attempt_fail_degree_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitch.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ 13 / 50 + keySwitchAttemptRest p :=
  keySwitch_attempt_fail_struct_prob_le R fq2 Why D x hz _
    keySwitch_coinFreeBadPruned_degree_prob_le subset_rfl q hK hlo hhi

/-- **CONDITIONAL. One attempt of the designed prover at the key switch fails with probability
at most `50 / 10 ^ 6 + keySwitchAttemptRest p`, under `CoinFreeIndepPruned` at the key
switch.** `hindep` is a hypothesis. It is not proved, at this size or at any other. The
evidence for it at the key switch is a measurement at the full-message geometry
(`notes/keyswitch-completeness.md`: the 119 failing patterns of 62.5 million are all inside
`extraWide 5`). If `hindep` is false this
theorem says nothing. The statement without `hindep` is `keySwitch_attempt_fail_degree_prob_le`.
Conditional also on `hz` and on the base field. -/
theorem keySwitch_attempt_fail_indep_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitch.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 keySwitchS (2 ^ 13) (2 ^ 13) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ 50 / 10 ^ 6 + keySwitchAttemptRest p :=
  keySwitch_attempt_fail_struct_prob_le R fq2 Why D x hz _ keySwitch_extraWide_prob_le hindep q
    hK hlo hhi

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

/-- **Completeness of the retry policy of the hashed prover at the key switch, with no
hypothesis on the positions.** In the real game `keySwitchRealGame` the hashed prover with
`c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, for an observer with at most `2 ^ 64` queries to each
oracle before the proof and none after it. `2601 / 10 ^ 4` per attempt is the proved bound
`13 / 50` on the positions (`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`, at `d = 14`)
and less than `10 ^ -29` for everything else. The check of an attempt is that of the designed
prover: the pruned check and the reject of a zero coin.

**No hypothesis on the positions, and a weak constant.** The constant is a proved upper bound
that uses of the basis only its linear independence; the positions were measured to fail at a
rate of about `1.9 / 10 ^ 6` at the full-message geometry (`notes/keyswitch-completeness.md`),
which is in no statement. The
sharp form is `keySwitch_rom_exhaustion_indep_prob_le` and is conditional.

It holds for a step list with at most `300` searches of the compact proof, each of at most 9
bits, and at most `34` of the circuit transcript; the 9 bits are measured and are not a rule of
the Rust (`KeyOpeningRomComplete.lean`). **The profile is a parameter**: `TF`, `hT`, `hsp`,
`hsf` are hypotheses, as in `keySwitch_rom_numeric_successOnly_finite_security`. The base field
has `q` elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with
the caps of the model. It is not hiding, and not a statement about the Rust. -/
theorem keySwitch_rom_exhaustion_degree_prob_le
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
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 :=
  (keySwitch_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂
    ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (keySwitch_attempt_fail_degree_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q hK
      hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' keySwitch_degree_round_le c) le_rfl)

/-- **With `66 ≤ c ≤ 2 ^ 10` attempts the hashed prover at the key switch gives the observer
no proof with probability at most `1 / 2 ^ 128`, with no hypothesis on the positions.** It is
`keySwitch_rom_exhaustion_degree_prob_le` and `(2601 / 10 ^ 4) ^ 66 + 1 / 2 ^ 152 ≤ 1 / 2 ^ 128`.

So the key switch has a statement of completeness of the retry policy, as the other sizes
have, with a weak constant: `66` attempts are what the bound at `d = 14` needs (`65` do not
suffice for it), and the rate of the positions measured at the full-message geometry, about
`1.9 / 10 ^ 6`, would need `7`. The hypotheses are those of
`keySwitch_rom_exhaustion_degree_prob_le`; the cap `c` is of the model. -/
theorem keySwitch_rom_exhaustion_degree_cap_prob_le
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
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc₀ : 66 ≤ c) (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      1 / 2 ^ 128 :=
  (keySwitch_rom_exhaustion_degree_prob_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt
    hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo hhi hc hpre hQ₁).trans
    ((add_le_add (pow_le_pow_right_of_le_one' (ENNReal.div_le_of_le_mul (by norm_num)) hc₀)
      le_rfl).trans keySwitch_degree_cap_le)

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at the key switch,
under `CoinFreeIndepPruned` at the key switch.** With the hypothesis `hindep` the bound of
`keySwitch_rom_exhaustion_degree_prob_le` becomes `(51 / 10 ^ 6) ^ c + 1 / 2 ^ 152`.
**`hindep` is not proved**, at this size or at any other; the evidence for it at the key
switch is a measurement at the full-message geometry (`notes/keyswitch-completeness.md`). If
`hindep` is false this theorem
says nothing. The statement without it is `keySwitch_rom_exhaustion_degree_prob_le`. The other
hypotheses are those of that theorem. -/
theorem keySwitch_rom_exhaustion_indep_prob_le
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
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (hindep : CoinFreeIndepPruned Novel.beta128 keySwitchS (2 ^ 13) (2 ^ 13) 5)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (51 / 10 ^ 6) ^ c + 1 / 2 ^ 152 :=
  (keySwitch_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂
    ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (keySwitch_attempt_fail_indep_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) hindep
      q hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' keySwitch_indep_round_le c) le_rfl)

end KeySwitchExhaust

end Recovery

end PQZcash.Hinoki.ZK

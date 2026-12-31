module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPlain
public import PQZcash.Hinoki.ZK.KeyOpeningComplete
public import PQZcash.Hinoki.ZK.RecoveryComplete
public import PQZcash.Hinoki.ZK.RecoveryAtWorkComplete

@[expose] public section

/-!
# Completeness of the retry policy of the hashed prover, for the opening of any key

`KeyOpeningRomPlain.lean` proves that the real game and the simulated game at a key opening are
close. That statement holds also for a prover that never publishes. This file bounds the
probability that the real game publishes nothing, at the openings of the four Recovery keys of
`KeyOpening.lean` with the fixed placement. Every statement here holds for every head `head`, so in
both orders of the transcript ("Both orders of the transcript", `KeyOpeningRom.lean`).

This is statement 2 of three that are kept apart: completeness of the retry policy. It is not
hiding given the check (`KeyOpeningHiding.lean`), and the zero-knowledge statement
(`KeyOpeningRomPlain.lean`) enters only as the term `1 / 2 ^ 149`.

## The check is the check of the designed prover

`KeyOpeningComplete.lean` bounds the failure of the pruned check `Prune.goodCheckPruned`
alone. An attempt of the designed prover also rejects a zero fold challenge or batching
scalar (`CompactS.zeroBad`). The bounds of this file are for `Decoder.good`, which is both:
they have the term `h0ExtraCount G / 2 ^ 128`: `62`, `65`, `68` and `65` over `2 ^ 128` at
IronwoodJoinSplit with two inputs, OrchardRecovery, SaplingRecovery and IronwoodJoinSplit with
five inputs (`Prune.goodCheckPruned_h0_fail_pins_prob_le`).

## For every geometry, placement, layout and profile

* `stepStopBound`, `rustDecoder_stepStop_prob_le`: the step list of a profile stops with
  probability at most its number of sacrifices times the probability of a zero challenge.
* `key_attempt_fail_prob_le`: one attempt fails with probability at most the sum of the terms
  of the pin solve, the headers in `HeaderBad`, the pruned check (a hypothesis `hpins`), the
  zero-coin rule, the caps of the loops of the positions and the stops.
* `key_sim_attempt_fail_prob_le`: the same for the simulator with the searches of
  `keyWorkChains`, plus `cbits.length / 2 ^ 184 + (nb + nc) / 2 ^ cap` for the caps.
* `key_rom_exhaustion_prob_le`: the real game publishes nothing with probability at most
  `pfail ^ c + ε`, from the two other statements.

## At a key

| Prefix | one attempt | conditional | per attempt of `c` | conditional |
| --- | --- | --- | --- | --- |
| `joinSplit2_` | `100 / 10 ^ 6` | `72 / 10 ^ 12` | `101 / 10 ^ 6` | `73 / 10 ^ 12` |
| `orchardRecovery_` | `114 / 10 ^ 6` | `80 / 10 ^ 12` | `115 / 10 ^ 6` | `81 / 10 ^ 12` |
| `saplingRecovery_` | `159 / 10 ^ 6` | `101 / 10 ^ 12` | `160 / 10 ^ 6` | `102 / 10 ^ 12` |
| `joinSplit5_` | `29 / 10 ^ 6` | `10 / 10 ^ 12` | `30 / 10 ^ 6` | `11 / 10 ^ 12` |

One attempt fails with probability at most `b + rest` for the `b` of the first two columns, with
no hypothesis on the positions or conditional. With `c ≤ 2 ^ 10` attempts the real game gives no
proof with probability at most `b ^ c + ε` for the `b` of the last two columns. Here `rest` is
`joinSplit2AttemptRest p` and its siblings, at most `10 ^ -30` (`joinSplit2AttemptRest_le`), and
`ε = 1 / 2 ^ 149`; the `+ 1` from the first columns to the last bounds `rest` and the searches at
their caps (`joinSplit2_tier2_round_le`, `joinSplit2_indep_round_le`). Conditional means under
`CoinFreeIndepPruned` at that key.

The theorems are `joinSplit2_attempt_fail_tier2_prob_le`, `joinSplit2_attempt_fail_indep_prob_le`,
`joinSplit2_rom_exhaustion_tier2_prob_le`, `joinSplit2_rom_exhaustion_indep_prob_le`, and the same
with `orchardRecovery_`, `saplingRecovery_` and `joinSplit5_`. The columns without a hypothesis
rest on the bounds of `PruneStructAny.lean`, through
`Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le` and its siblings (`KeyOpeningComplete.lean`);
they are proved upper bounds, not the rate of the check. A local branch of the Rust, not
published, measured its check at these four keys with a region of 2,048 words (2,176 at
IronwoodJoinSplit with five inputs), not at the fixed placement: 0 failures in 1,602 real openings
and in 100,000 random tapes per key, a one-sided 95% bound of `3.0 · 10⁻⁵`
(`notes/rust-placement-s-tz.md`, section 4.2). That is a measurement, not a proof, and no
theorem ties the check of the Rust to the check of the model. The conditional columns use
`Prune.joinSplit2_extraWide_prob_le` and its siblings.

**The conditional columns are kept apart, in theorems whose names end in `_indep_prob_le` and
whose docstrings begin with CONDITIONAL.** `Prune.CoinFreeIndepPruned` is a hypothesis about
the basis, the placement and the positions. It is not proved at any key. At `2 ^ 15` words
there is numerical evidence, which is not a proof; at the four keys none was collected, and the
count of blocks `5` is taken over from `2 ^ 15` words without a check.

The sections of the four keys are written out in full and differ only in the numerals of each key.

## What is hypothesis

The profile `p` is a parameter. `TF` (the facts on the steps of the clear prover) and `hT`
(the sizes of the sites of the step list) are hypotheses, as in `KeyOpeningRomPlain.lean`; so are
`hsp`, `hsf` (at most `2 ^ 16` sacrifices of each kind in the step list of `p`), `hcbits` (a
search of the compact proof has at most 9 bits) and the base field (`q` elements,
`2 ^ 128 ≤ q ≤ 2 ^ 256`). The numbers hold for at most `2 ^ 10` attempts, `2 ^ 64` queries
before the proof, at most the searches of the key (`357` and `40`, `369` and `41`, `370` and
`43`, `394` and `44`) and at most `2 ^ 16` samples of the header reading and the step list.

## The 9 bits of a search

The hypothesis `hcbits` is a property of the five production keys measured at `8fd5d966` and at
`9e958c4c` (`notes/key-profiles-tz.md`, section 2), not a rule of the Rust: key validation admits
searches of the compact proof of up to 11 bits (`hinoki/src/pcs/mod.rs:472-475`). The term
`cbits.length / 2 ^ 184` is proved for at most 9 bits only, so the theorems of this file with
`hcbits` do not cover a key with a wider search.

## What is not shown

* **Nothing for the key switch in this file.** `GoodProb.CheckRoom` fails at its opening
  (`keySwitch_not_checkRoom`), so the bounds on the positions used here do not apply. A bound
  on the positions there is proved by another count (`KeyOpeningSwitchDegree.lean`, `13 / 50`),
  and the chain of this file there is in `KeyOpeningSwitchRom.lean`, with that bound as a
  hypothesis, and in `KeyOpeningSwitchDegree.lean`, without it.
* That the term `1 / 2 ^ 149` is needed: it is the distance of the zero-knowledge statement.
* The prover of the Rust. The caps of the searches and of the loops are of the model, and the
  pivots `joinSplit2Piv` and its siblings are a choice of this development.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace RustDecoder

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Recovery Checks
  NovelCoins GoodProb Prune PositionsLoop
open scoped ENNReal

/-! ## The stops of the step list, for every profile -/

/-- **The bound on the stops of the step list of a profile**: the number of its sacrifices
with a challenge of the Pallas base field times `1 / 2 ^ 128 + 1 / 2 ^ 258`, plus the number
of its sacrifices with a challenge of `F128` times `1 / 2 ^ 128`. At the profile of Recovery
the two numbers are `1` and `18` (`recovery_stopCounts`). -/
noncomputable def stepStopBound (p : Profile) : ℝ≥0∞ :=
  (pallasStopCount p : ℝ≥0∞) * (1 / 2 ^ 128 + 1 / 2 ^ 258) +
    (f128StopCount p : ℝ≥0∞) * (1 / 2 ^ 128)

section Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {header : Stmt → HC → Hd} {G : Geometry}
  {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

variable [chk : PublicCheck S] in
/-- `rustDecoder_stepStop_prob_le` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `rustDecoder_stepStop_prob_le` is the case
`PublicCheck.pruned`. -/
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

/-- **The step list of one attempt of the designed prover stops with probability at most
`stepStopBound p`, for every profile.** For the decoder of the Rust and any geometry,
placement, layout, pivots and header reading. It is a union bound over the sacrifices of the
step list (`stepStopProb_le`). Conditions: `Fp` has characteristic `q` and `q` elements, with
`2 ^ 128 ≤ q ≤ 2 ^ 256`. This is completeness of the retry policy of the designed prover. -/
theorem rustDecoder_stepStop_prob_le (piv : Fin G.pins → S.PadIdx) (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (ℰ).laws D (ℰ).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((ℰ).good (Why := Why) D) x ≤
      stepStopBound p :=
  rustDecoder_stepStop_chk_prob_le (chk := PublicCheck.pruned S) R fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ D piv q
    hK hlo hhi x

/-- **One attempt of the designed prover fails with probability at most the sum of five
terms, for every geometry, placement, layout and profile.** `romFailProb`, the probability
that one simulated attempt keeps nothing, is the sum of the probabilities of a failed pin
solve, a failed public check and a public stop of the step list. The check is that of the
designed prover, `Decoder.good`: the pruned check and the reject of a zero coin. The terms:

* `pairCount pins / 2 ^ 128` for the pin solve on the pivots `cubePiv S cb`;
* `(pins ^ 2 + 1 + pins · 2 ^ h₁) / 2 ^ 128` for the headers with binding points in
  `HeaderBad`;
* `ε`, a bound on the failure of the pruned check alone for one header (`hpins`), and
  `h0ExtraCount G / 2 ^ 128` for a zero among the coins that only the zero-coin rule tests;
* `δ₀ + δ₁`, bounds on the two loops of the positions at their caps (`hδ₀`, `hδ₁`);
* `stepStopBound p` for the stops of the step list.

Conditions: `hcb`, the cube block of the pivots is the first final index; `hp`, the binding
points are at most `2 ^ lanes₀`; `hz`, the binding points of the header of uniform blocks are
uniform; `hk`, a wide challenge holds every group; `hh₁`, `hh₂`, a level has at most `2 ^ 64`
positions; the base field, `hK`, `hlo`, `hhi`. `hpins` is a hypothesis here and is proved at
the four Recovery keys in `KeyOpeningComplete.lean`. This is completeness of the retry
policy of the designed prover, not hiding. -/
theorem key_attempt_fail_prob_le (cb : Fin S.cubeBlocks) (hcb : (S.blk (.inl cb) : ℕ) = 0)
    (hp : G.pins ≤ 2 ^ G.lanes₀) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) (x : Stmt)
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
    romFailProb (P := P) ℰ Why D (cubePiv S cb) x ≤
      (pairCount G.pins : ℝ≥0∞) / 2 ^ 128 +
        (((G.pins * G.pins + 1 + G.pins * 2 ^ h₁ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
          (ε + (h0ExtraCount G : ℝ≥0∞) / 2 ^ 128) + (δ₀ + δ₁)) + stepStopBound p := by
  rw [romFailProb, romFailProbChk, doneFailProb_eq_split]
  exact add_le_add
    (add_le_add
      (cubePiv_pinFail_prob_le (Fp := Fp) (P := P) (Why := Why) R fq2 Novel.beta128 k h₁ h₂ K₀
        K₁ hq₀ hq₁ D cb hcb hp x hz)
      ((ℰ).good_fail_close_prob_le D (cubePiv S cb) x Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁
        i₀ i₁ hi R.z (rustDecoder_hzlaw R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p x hz)
        (rustDecoder_hdec_of_capBound R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p hk hh₁ hh₂
          hδ₀ hδ₁) hpins))
    (rustDecoder_stepStop_prob_le (Why := Why) R fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ D (cubePiv S cb) q
      hK hlo hhi x)

end Attempt

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal

/-- The terms of the failure of one attempt, with the term of the positions first. -/
theorem attempt_terms_comm (a b pS c d e f : ℝ≥0∞) :
    a + (b + (pS + c + d) + e) + f = pS + (a + (b + (c + d) + e) + f) := by
  ring

/-! ## The simulator with searches and the exhaustion, for every opening -/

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

variable [chk : PublicCheck S] in
/-- `key_sim_attempt_fail_prob_le` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `key_sim_attempt_fail_prob_le` is the case
`PublicCheck.pruned`. -/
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

/-- **One attempt of the simulator with the searches of a key opening returns no view with
probability at most `pA + cbits.length / 2 ^ 184 + (nb + nc) / 2 ^ cap`**, for a bound `pA` on
the failure of an attempt without searches (`hA`), `nb = 2 lanes₀ + 2 lanes₁ + 4` searches of
the opening and `nc` of the circuit transcript. The probability is over the uniform randomness
of `workSimView₃`. `cbits.length / 2 ^ 184` is for the cap `2 ^ 16` of the Rust on the
searches of the compact proof, and `(nb + nc) / 2 ^ cap` for the caps of the model on the
others (`search_overflow_prob_le`).

Conditions: `hO`, `hT`, the sizes of the opening and of the sites of the step list; `hcbits`,
a search of the compact proof has at most 9 bits, which holds for the measured production keys
and is not a rule of the Rust (see the module docstring); `hbb`, a search of the opening has at
most 64 bits. This is completeness of an attempt of the designed prover with the caps of the
model, not hiding. -/
theorem key_sim_attempt_fail_prob_le (x : Stmt) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcbits : ∀ b ∈ cbits, b ≤ 9) (hbb : ∀ i, bb i ≤ 64) {pA : ℝ≥0∞}
    (hA : romFailProb (P := P) ℰ Why D piv x ≤ pA) :
    ((uniform _).map
        (workSimView₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pA + ((cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
        ((2 * G.lanes₀ + 2 * G.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹) :=
  key_sim_attempt_fail_chk_prob_le (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
    piv ser serO T cap bb stmt head hdr hdrO₁ hdrO₂ frame x hO hT hcbits hbb hA

variable [chk : PublicCheck S] in
/-- `key_rom_exhaustion_prob_le` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `key_rom_exhaustion_prob_le` is the case
`PublicCheck.pruned`. -/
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

/-- **Completeness of the retry policy at a key opening, from the two other statements.** If
the real game `keyPlainRealGame` and the simulated game `keyPlainSimGame` are within `ε` for the
observer that reports whether it got a proof (`hzk`), and one attempt of the simulator returns no
view with probability at most `pfail` (`hsim`), then the real game publishes nothing with
probability at most `pfail ^ c + ε`. The term `ε` is the distance of the zero-knowledge
statement and is not shown to be needed. -/
theorem key_rom_exhaustion_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {ε pfail : ℝ≥0∞}
    (hzk : EventClose
      (keyPlainRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome)
      (keyPlainSimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hsim : ((uniform _).map
        (workSimView₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤ pfail) :
    (keyPlainRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      pfail ^ c + ε :=
  key_rom_exhaustion_chk_prob_le (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
    piv paths₁ paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk
    hsim

end Generic

/-! ## Two numbers -/

set_option exponentiation.threshold 512 in
/-- The searches at their caps add at most `1 / 10 ^ 30`: at most `2 ^ 10` searches of the
compact proof at `2 ^ -184` each and at most `2 ^ 10` others at `2 ^ -128` each. -/
theorem search_terms_le {a b : ℕ} (ha : a ≤ 2 ^ 10) (hb : b ≤ 2 ^ 10) :
    (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ + (b : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 := by
  have h : (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ + (b : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤
      2 ^ 10 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 2 ^ 10 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    gcongr <;> exact_mod_cast ‹_›
  refine h.trans ?_
  have hc : (1 : ℝ≥0∞) / 10 ^ 30 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [one_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  norm_num

/-! ## IronwoodJoinSplit with two inputs -/

/-- An opening of IronwoodJoinSplit with two inputs has one pair of binding points. -/
theorem joinSplit2_pairCount : pairCount Geometry.joinSplit2.pins = 1 := by decide

/-- **The terms of the failure of one attempt at IronwoodJoinSplit with two inputs that do not
depend on the positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 19) / 2 ^ 128` for the headers
with binding points in `HeaderBad`; `57 / 2 ^ 128`, `30 * 34048 / 2 ^ 128` and `98040 / 2 ^ 128`
for the field coins of the pruned check; `62 / 2 ^ 128` for a zero among the coins that only the
zero-coin rule of the designed prover tests; `2 ^ -280 + 2 ^ -380` for the caps `64` of the two
loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def joinSplit2AttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 19) / 2 ^ 128 +
    ((57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)) + 62 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + stepStopBound p

set_option exponentiation.threshold 512 in
/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -104`. -/
theorem joinSplit2AttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : joinSplit2AttemptRest p ≤ 1 / 10 ^ 30 := by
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

section JoinSplit2Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
  (D : LayoutS.DataLayout joinSplit2S (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at IronwoodJoinSplit with two inputs fails with probability
at most `pS + joinSplit2AttemptRest p`**, for a set `Struct` of positions of probability at most
`pS` that contains `coinFreeBadPruned`. The check is that of the designed prover: the pruned check
**and the reject of a zero coin** (the term `62 / 2 ^ 128` of `joinSplit2AttemptRest`). It is
`key_attempt_fail_prob_le` with `hpins` proved
(`Prune.joinSplit2_goodCheckPruned_fail_pins_struct_prob_le`) and the caps bounded
(`capBound_joinSplit2₀`, `capBound_joinSplit2₁`). Any profile, compiled relation and data layout;
the pivots are `joinSplit2Piv`.

Conditional on `hstruct`, `hcf`; on `hz`, the binding points of the header of uniform blocks are
uniform; and on the base field, `hK`, `hlo`, `hhi`. This is completeness of the retry policy of the
designed prover, not hiding. -/
theorem joinSplit2_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.joinSplit2.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 18) Geometry.joinSplit2.queries₀ ×
      PosSet (2 ^ 17) Geometry.joinSplit2.queries₁))
    (hstruct : (patternLaw (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le
      joinSplit2_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 joinSplit2S (2 ^ 18) (2 ^ 17) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 joinSplit2_queries₀_le
          joinSplit2_queries₁_le p)
        Why D joinSplit2Piv x ≤ pS + joinSplit2AttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le D (⟨0, by decide⟩ : Fin joinSplit2S.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (joinSplit2_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_joinSplit2₀ capBound_joinSplit2₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)))
    (fun hd pub hbad =>
      (Prune.joinSplit2_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [joinSplit2_pairCount, joinSplit2_headerCount, joinSplit2_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at IronwoodJoinSplit with two inputs fails with probability
at most `100 / 10 ^ 6 + joinSplit2AttemptRest p`, with no hypothesis on the positions.**
`joinSplit2_attempt_fail_struct_prob_le` with the proved bound `100 / 10 ^ 6` on `coinFreeBadPruned`
(`Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le`). The check is the pruned check and the reject
of a zero coin. `100 / 10 ^ 6` is a proved upper bound, not the rate of the check: no measurement is
carried over from `2 ^ 15` words. Conditional on `hz` and on the base field. This is completeness of
the retry policy of the designed prover. -/
theorem joinSplit2_attempt_fail_tier2_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.joinSplit2.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 joinSplit2_queries₀_le
          joinSplit2_queries₁_le p)
        Why D joinSplit2Piv x ≤ 100 / 10 ^ 6 + joinSplit2AttemptRest p :=
  joinSplit2_attempt_fail_struct_prob_le R fq2 Why D x hz _
    Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

/-- **CONDITIONAL. One attempt of the designed prover at IronwoodJoinSplit with two inputs fails
with probability at most `72 / 10 ^ 12 + joinSplit2AttemptRest p`, under `CoinFreeIndepPruned` at
this key.** `hindep` is a hypothesis. It is not proved, at this key or at `2 ^ 15` words, and no
numerical evidence was collected at this key: the count of blocks `5` is the one of `2 ^ 15` words,
taken over without a check. If `hindep` is false this theorem says nothing. The unconditional
statement is `joinSplit2_attempt_fail_tier2_prob_le`. Conditional also on `hz` and on the base
field. -/
theorem joinSplit2_attempt_fail_indep_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.joinSplit2.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 joinSplit2S (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 joinSplit2_queries₀_le
          joinSplit2_queries₁_le p)
        Why D joinSplit2Piv x ≤ 72 / 10 ^ 12 + joinSplit2AttemptRest p :=
  joinSplit2_attempt_fail_struct_prob_le R fq2 Why D x hz _ Prune.joinSplit2_extraWide_prob_le
    hindep q hK
    hlo hhi

end JoinSplit2Attempt

set_option exponentiation.threshold 512 in
/-- `100 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 101 / 10 ^ 6`. -/
theorem joinSplit2_tier2_round_le : (100 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 101 / 10 ^ 6 := by
  have hc : (101 / 10 ^ 6 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

set_option exponentiation.threshold 512 in
/-- `72 / 10 ^ 12 + 2 / 10 ^ 30 ≤ 73 / 10 ^ 12`. -/
theorem joinSplit2_indep_round_le : (72 / 10 ^ 12 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 73 / 10 ^ 12 := by
  have hc : (73 / 10 ^ 12 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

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

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_rom_exhaustion_prob_le_of` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `joinSplit2_rom_exhaustion_prob_le_of` is the case
`PublicCheck.pruned`. -/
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

/-- **Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with two inputs,
from a bound on one attempt.** If one attempt without searches fails with probability at most
`pS + joinSplit2AttemptRest p` (`hatt`), then in the real game `joinSplit2RealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The observer makes at most `2 ^ 64` queries to each oracle
before the proof and none after it: it reports whether it got a proof. `2 / 10 ^ 30` bounds
`joinSplit2AttemptRest p` and the searches at their caps. `1 / 2 ^ 149` is the distance of
`joinSplit2_rom_numeric_successOnly_finite_security_of_le` and is not shown to be needed.

The hypotheses are those of that theorem, and: `hcbits`, a search of the compact proof has at most 9
bits (see the module docstring); `hsp`, `hsf`, the step list of `p` has at most `2 ^ 16` sacrifices
of each kind. The profile is a parameter; `TF` and `hT` are hypotheses. -/
theorem joinSplit2_rom_exhaustion_prob_le_of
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
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p)
        Why (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv x ≤
      pS + joinSplit2AttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_rom_exhaustion_prob_le_of_chk (chk := PublicCheck.pruned joinSplit2S) fq2 Why T stmt
    head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO
    hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hatt hc hpre hQ₁

/-- **Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with two inputs,
with no hypothesis on the positions.** In the real game `joinSplit2RealGame` the hashed prover with
`c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, for an observer with at most `2 ^ 64` queries to each oracle
before the proof and none after it. `101 / 10 ^ 6` per attempt is the proved bound `100 / 10 ^ 6` on
the positions (`Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for
everything else. The check of an attempt is that of the designed prover: the pruned check and the
reject of a zero coin.

It holds for a step list with at most `357` searches of the compact proof, each of at most 9 bits,
and at most `40` of the circuit transcript. The counts are those of one honest proof of the key at
`9e958c4c` (`KeySizes.joinSplit2`); the 9 bits are measured on the production keys and are not a
rule of the Rust (see the module docstring). **The profile is a parameter**: `TF`, `hT`, `hsp`,
`hsf` are hypotheses, as in `joinSplit2_rom_numeric_successOnly_finite_security_of_le`. The base
field has `q` elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model. It is not hiding, and not a statement about the Rust. The bound is a proved upper
bound; the rate of the check at this key was not measured. -/
theorem joinSplit2_rom_exhaustion_tier2_prob_le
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
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  (joinSplit2_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂
    ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (joinSplit2_attempt_fail_tier2_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q hK hlo
      hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' joinSplit2_tier2_round_le c) le_rfl)

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with
two inputs, under `CoinFreeIndepPruned` at this key.** With the hypothesis `hindep` the bound of
`joinSplit2_rom_exhaustion_tier2_prob_le` becomes `(73 / 10 ^ 12) ^ c + 1 / 2 ^ 149`. **`hindep` is
not proved**, at this key or at `2 ^ 15` words; no numerical evidence was collected at this key, and
the count of blocks `5` is taken over from `2 ^ 15` words without a check. If `hindep` is false this
theorem says nothing. The statement without it is `joinSplit2_rom_exhaustion_tier2_prob_le`. The
other hypotheses are those of that theorem. -/
theorem joinSplit2_rom_exhaustion_indep_prob_le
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
    {x : Stmt} {w : Wit} (hw : Sat x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 joinSplit2S (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (73 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  (joinSplit2_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂
    ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (joinSplit2_attempt_fail_indep_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) hindep q
      hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' joinSplit2_indep_round_le c) le_rfl)

end JoinSplit2Exhaust

/-! ## OrchardRecovery -/

/-- An opening of OrchardRecovery has one pair of binding points. -/
theorem orchardRecovery_pairCount : pairCount Geometry.orchardRecovery.pins = 1 := by decide

/-- **The terms of the failure of one attempt at OrchardRecovery that do not depend on the
positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 19) / 2 ^ 128` for the headers with
binding points in `HeaderBad`; `57 / 2 ^ 128`, `30 * 37632 / 2 ^ 128` and `122460 / 2 ^ 128` for
the field coins of the pruned check; `65 / 2 ^ 128` for a zero among the coins that only the
zero-coin rule of the designed prover tests; `2 ^ -280 + 2 ^ -380` for the caps `64` of the
two loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def orchardRecoveryAttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 19) / 2 ^ 128 +
    ((57 / 2 ^ 128 + (30 * 37632 / 2 ^ 128 + 122460 / 2 ^ 128)) + 65 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + stepStopBound p

set_option exponentiation.threshold 512 in
/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -104`. -/
theorem orchardRecoveryAttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : orchardRecoveryAttemptRest p ≤ 1 / 10 ^ 30 := by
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

section OrchardRecoveryAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.orchardRecovery) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.orchardRecovery.pins → F128)}
  (D : LayoutS.DataLayout orchardRecoveryS (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at OrchardRecovery fails with probability at most
`pS + orchardRecoveryAttemptRest p`**, for a set `Struct` of positions of probability at most `pS`
that contains `coinFreeBadPruned`. The check is that of the designed prover: the pruned check
**and the reject of a zero coin** (the term `65 / 2 ^ 128` of `orchardRecoveryAttemptRest`). It is
`key_attempt_fail_prob_le` with `hpins` proved
(`Prune.orchardRecovery_goodCheckPruned_fail_pins_struct_prob_le`) and the caps bounded
(`capBound_orchardRecovery₀`, `capBound_orchardRecovery₁`). Any profile, compiled relation and data
layout; the pivots are `orchardRecoveryPiv`.

Conditional on `hstruct`, `hcf`; on `hz`, the binding points of the header of uniform blocks
are uniform; and on the base field, `hK`, `hlo`, `hhi`. This is completeness of the retry
policy of the designed prover, not hiding. -/
theorem orchardRecovery_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.orchardRecovery.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 18) Geometry.orchardRecovery.queries₀ ×
      PosSet (2 ^ 17) Geometry.orchardRecovery.queries₁))
    (hstruct : (patternLaw (2 ^ 18) (2 ^ 17) orchardRecovery_queries₀_le
      orchardRecovery_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 orchardRecovery_queries₀_le
          orchardRecovery_queries₁_le p)
        Why D orchardRecoveryPiv x ≤ pS + orchardRecoveryAttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le D (⟨0, by decide⟩ : Fin orchardRecoveryS.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (orchardRecovery_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_orchardRecovery₀ capBound_orchardRecovery₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 37632 / 2 ^ 128 + 122460 / 2 ^ 128)))
    (fun hd pub hbad =>
      (Prune.orchardRecovery_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct
        hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [orchardRecovery_pairCount, orchardRecovery_headerCount, orchardRecovery_h0ExtraCount,
    Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at OrchardRecovery fails with probability at most
`114 / 10 ^ 6 + orchardRecoveryAttemptRest p`, with no hypothesis on the positions.**
`orchardRecovery_attempt_fail_struct_prob_le` with the proved bound `114 / 10 ^ 6` on
`coinFreeBadPruned` (`Prune.orchardRecovery_coinFreeBadPruned_tier2_prob_le`). The check is the
pruned check and the reject of a zero coin. `114 / 10 ^ 6` is a proved upper bound, not the rate of
the check: no measurement is carried over from `2 ^ 15` words. Conditional on `hz` and on the base
field. This is completeness of the retry policy of the designed prover. -/
theorem orchardRecovery_attempt_fail_tier2_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.orchardRecovery.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 orchardRecovery_queries₀_le
          orchardRecovery_queries₁_le p)
        Why D orchardRecoveryPiv x ≤ 114 / 10 ^ 6 + orchardRecoveryAttemptRest p :=
  orchardRecovery_attempt_fail_struct_prob_le R fq2 Why D x hz _
    Prune.orchardRecovery_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

/-- **CONDITIONAL. One attempt of the designed prover at OrchardRecovery fails with probability at
most `80 / 10 ^ 12 + orchardRecoveryAttemptRest p`, under `CoinFreeIndepPruned` at this key.**
`hindep` is a hypothesis. It is not proved, at this key or at `2 ^ 15` words, and no numerical
evidence was collected at this key: the count of blocks `5` is the one of `2 ^ 15` words, taken over
without a check. If `hindep` is false this theorem says nothing. The unconditional statement is
`orchardRecovery_attempt_fail_tier2_prob_le`. Conditional also on `hz` and on the base field. -/
theorem orchardRecovery_attempt_fail_indep_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.orchardRecovery.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 orchardRecovery_queries₀_le
          orchardRecovery_queries₁_le p)
        Why D orchardRecoveryPiv x ≤ 80 / 10 ^ 12 + orchardRecoveryAttemptRest p :=
  orchardRecovery_attempt_fail_struct_prob_le R fq2 Why D x hz _
    Prune.orchardRecovery_extraWide_prob_le hindep q hK
    hlo hhi

end OrchardRecoveryAttempt

set_option exponentiation.threshold 512 in
/-- `114 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 115 / 10 ^ 6`. -/
theorem orchardRecovery_tier2_round_le : (114 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 115 / 10 ^ 6 := by
  have hc : (115 / 10 ^ 6 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

set_option exponentiation.threshold 512 in
/-- `80 / 10 ^ 12 + 2 / 10 ^ 30 ≤ 81 / 10 ^ 12`. -/
theorem orchardRecovery_indep_round_le : (80 / 10 ^ 12 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 81 / 10 ^ 12 := by
  have hc : (81 / 10 ^ 12 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section OrchardRecoveryExhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128))

/-- **Completeness of the retry policy of the hashed prover at OrchardRecovery, from a bound on one
attempt.** If one attempt without searches fails with probability at most
`pS + orchardRecoveryAttemptRest p` (`hatt`), then in the real game `orchardRecoveryRealGame` the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The observer makes at most `2 ^ 64` queries to each oracle
before the proof and none after it: it reports whether it got a proof. `2 / 10 ^ 30` bounds
`orchardRecoveryAttemptRest p` and the searches at their caps. `1 / 2 ^ 149` is the distance of
`orchardRecovery_rom_numeric_successOnly_finite_security_of_le` and is not shown to be needed.

The hypotheses are those of that theorem, and: `hcbits`, a search of the compact proof has at most 9
bits (see the module docstring); `hsp`, `hsf`, the step list of `p` has at most `2 ^ 16` sacrifices
of each kind. The profile is a parameter; `TF` and `hT` are hypotheses. -/
theorem orchardRecovery_rom_exhaustion_prob_le_of
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.orchardRecovery.pins →
      F128))
      (Fin Geometry.orchardRecovery.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p)
        Why (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv x ≤
      pS + orchardRecoveryAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
  have hzk := orchardRecovery_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr
    hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why (orchardRecoveryLayout p P.witnessWords hblocks)
      orchardRecoveryPiv ser serO
    T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x orchardRecovery_openSized hT hcbits
    (fun i => (recovery16Bits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.orchardRecovery.lanes₀ + 2 * Geometry.orchardRecovery.lanes₁ + 4 + nc : ℕ) :
        ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.orchardRecovery.lanes₀ + 2 * Geometry.orchardRecovery.lanes₁ + 4 + nc ≤ 2 ^
        10 by
        have h4 : Geometry.orchardRecovery.lanes₀ = 4 := rfl
        have h3 : Geometry.orchardRecovery.lanes₁ = 3 := rfl
        omega)
  refine (add_le_add (orchardRecoveryAttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

/-- **Completeness of the retry policy of the hashed prover at OrchardRecovery, with no hypothesis
on the positions.** In the real game `orchardRecoveryRealGame` the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`,
for an observer with at most `2 ^ 64` queries to each oracle before the proof and none after it.
`115 / 10 ^ 6` per attempt is the proved bound `114 / 10 ^ 6` on the positions
(`Prune.orchardRecovery_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for everything
else. The check of an attempt is that of the designed prover: the pruned check and the reject of a
zero coin.

It holds for a step list with at most `369` searches of the compact proof, each of at most 9 bits,
and at most `41` of the circuit transcript. The counts are those of one honest proof of the key at
`9e958c4c` (`KeySizes.orchardRecovery`); the 9 bits are measured on the production keys and are not
a rule of the Rust (see the module docstring). **The profile is a parameter**: `TF`, `hT`, `hsp`,
`hsf` are hypotheses, as in `orchardRecovery_rom_numeric_successOnly_finite_security_of_le`. The
base field has `q` elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model. It is not hiding, and not a statement about the Rust. The bound is a proved upper
bound; the rate of the check at this key was not measured. -/
theorem orchardRecovery_rom_exhaustion_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.orchardRecovery.pins →
      F128))
      (Fin Geometry.orchardRecovery.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41) (hcbits : ∀ b ∈ cbits, b ≤ 9)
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
    (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  (orchardRecovery_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser
    serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (orchardRecovery_attempt_fail_tier2_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q hK
      hlo
      hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' orchardRecovery_tier2_round_le c) le_rfl)

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at OrchardRecovery,
under `CoinFreeIndepPruned` at this key.** With the hypothesis `hindep` the bound of
`orchardRecovery_rom_exhaustion_tier2_prob_le` becomes `(81 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.
**`hindep` is not proved**, at this key or at `2 ^ 15` words; no numerical evidence was
collected at this key, and the count of blocks `5` is taken over from `2 ^ 15` words without
a check. If `hindep` is false this theorem says nothing. The statement without it is
`orchardRecovery_rom_exhaustion_tier2_prob_le`. The other hypotheses are those of that theorem. -/
theorem orchardRecovery_rom_exhaustion_indep_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.orchardRecovery.pins →
      F128))
      (Fin Geometry.orchardRecovery.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (81 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  (orchardRecovery_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser
    serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (orchardRecovery_attempt_fail_indep_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x)
      hindep q
      hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' orchardRecovery_indep_round_le c) le_rfl)

end OrchardRecoveryExhaust

/-! ## SaplingRecovery -/

/-- An opening of SaplingRecovery has one pair of binding points. -/
theorem saplingRecovery_pairCount : pairCount Geometry.saplingRecovery.pins = 1 := by decide

/-- **The terms of the failure of one attempt at SaplingRecovery that do not depend on the
positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 19) / 2 ^ 128` for the headers with
binding points in `HeaderBad`; `57 / 2 ^ 128`, `30 * 55040 / 2 ^ 128` and `179045 / 2 ^ 128` for
the field coins of the pruned check; `68 / 2 ^ 128` for a zero among the coins that only the
zero-coin rule of the designed prover tests; `2 ^ -280 + 2 ^ -380` for the caps `64` of the
two loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def saplingRecoveryAttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 19) / 2 ^ 128 +
    ((57 / 2 ^ 128 + (30 * 55040 / 2 ^ 128 + 179045 / 2 ^ 128)) + 68 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + stepStopBound p

set_option exponentiation.threshold 512 in
/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -104`. -/
theorem saplingRecoveryAttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : saplingRecoveryAttemptRest p ≤ 1 / 10 ^ 30 := by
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

section SaplingRecoveryAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.saplingRecovery) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.saplingRecovery.pins → F128)}
  (D : LayoutS.DataLayout saplingRecoveryS (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at SaplingRecovery fails with probability at most
`pS + saplingRecoveryAttemptRest p`**, for a set `Struct` of positions of probability at most `pS`
that contains `coinFreeBadPruned`. The check is that of the designed prover: the pruned check
**and the reject of a zero coin** (the term `68 / 2 ^ 128` of `saplingRecoveryAttemptRest`). It is
`key_attempt_fail_prob_le` with `hpins` proved
(`Prune.saplingRecovery_goodCheckPruned_fail_pins_struct_prob_le`) and the caps bounded
(`capBound_saplingRecovery₀`, `capBound_saplingRecovery₁`). Any profile, compiled relation and data
layout; the pivots are `saplingRecoveryPiv`.

Conditional on `hstruct`, `hcf`; on `hz`, the binding points of the header of uniform blocks
are uniform; and on the base field, `hK`, `hlo`, `hhi`. This is completeness of the retry
policy of the designed prover, not hiding. -/
theorem saplingRecovery_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.saplingRecovery.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 18) Geometry.saplingRecovery.queries₀ ×
      PosSet (2 ^ 17) Geometry.saplingRecovery.queries₁))
    (hstruct : (patternLaw (2 ^ 18) (2 ^ 17) saplingRecovery_queries₀_le
      saplingRecovery_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 saplingRecovery_queries₀_le
          saplingRecovery_queries₁_le p)
        Why D saplingRecoveryPiv x ≤ pS + saplingRecoveryAttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le D (⟨0, by decide⟩ : Fin saplingRecoveryS.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (saplingRecovery_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_saplingRecovery₀ capBound_saplingRecovery₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 55040 / 2 ^ 128 + 179045 / 2 ^ 128)))
    (fun hd pub hbad =>
      (Prune.saplingRecovery_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct
        hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [saplingRecovery_pairCount, saplingRecovery_headerCount, saplingRecovery_h0ExtraCount,
    Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at SaplingRecovery fails with probability at most
`159 / 10 ^ 6 + saplingRecoveryAttemptRest p`, with no hypothesis on the positions.**
`saplingRecovery_attempt_fail_struct_prob_le` with the proved bound `159 / 10 ^ 6` on
`coinFreeBadPruned` (`Prune.saplingRecovery_coinFreeBadPruned_tier2_prob_le`). The check is the
pruned check and the reject of a zero coin. `159 / 10 ^ 6` is a proved upper bound, not the rate of
the check: no measurement is carried over from `2 ^ 15` words. Conditional on `hz` and on the base
field. This is completeness of the retry policy of the designed prover. -/
theorem saplingRecovery_attempt_fail_tier2_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.saplingRecovery.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 saplingRecovery_queries₀_le
          saplingRecovery_queries₁_le p)
        Why D saplingRecoveryPiv x ≤ 159 / 10 ^ 6 + saplingRecoveryAttemptRest p :=
  saplingRecovery_attempt_fail_struct_prob_le R fq2 Why D x hz _
    Prune.saplingRecovery_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

/-- **CONDITIONAL. One attempt of the designed prover at SaplingRecovery fails with probability at
most `101 / 10 ^ 12 + saplingRecoveryAttemptRest p`, under `CoinFreeIndepPruned` at this key.**
`hindep` is a hypothesis. It is not proved, at this key or at `2 ^ 15` words, and no numerical
evidence was collected at this key: the count of blocks `5` is the one of `2 ^ 15` words, taken over
without a check. If `hindep` is false this theorem says nothing. The unconditional statement is
`saplingRecovery_attempt_fail_tier2_prob_le`. Conditional also on `hz` and on the base field. -/
theorem saplingRecovery_attempt_fail_indep_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.saplingRecovery.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 saplingRecovery_queries₀_le
          saplingRecovery_queries₁_le p)
        Why D saplingRecoveryPiv x ≤ 101 / 10 ^ 12 + saplingRecoveryAttemptRest p :=
  saplingRecovery_attempt_fail_struct_prob_le R fq2 Why D x hz _
    Prune.saplingRecovery_extraWide_prob_le hindep q hK
    hlo hhi

end SaplingRecoveryAttempt

set_option exponentiation.threshold 512 in
/-- `159 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 160 / 10 ^ 6`. -/
theorem saplingRecovery_tier2_round_le : (159 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 160 / 10 ^ 6 := by
  have hc : (160 / 10 ^ 6 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

set_option exponentiation.threshold 512 in
/-- `101 / 10 ^ 12 + 2 / 10 ^ 30 ≤ 102 / 10 ^ 12`. -/
theorem saplingRecovery_indep_round_le : (101 / 10 ^ 12 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 102 / 10 ^ 12 := by
  have hc : (102 / 10 ^ 12 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section SaplingRecoveryExhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128))

/-- **Completeness of the retry policy of the hashed prover at SaplingRecovery, from a bound on one
attempt.** If one attempt without searches fails with probability at most
`pS + saplingRecoveryAttemptRest p` (`hatt`), then in the real game `saplingRecoveryRealGame` the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The observer makes at most `2 ^ 64` queries to each oracle
before the proof and none after it: it reports whether it got a proof. `2 / 10 ^ 30` bounds
`saplingRecoveryAttemptRest p` and the searches at their caps. `1 / 2 ^ 149` is the distance of
`saplingRecovery_rom_numeric_successOnly_finite_security_of_le` and is not shown to be needed.

The hypotheses are those of that theorem, and: `hcbits`, a search of the compact proof has at most 9
bits (see the module docstring); `hsp`, `hsf`, the step list of `p` has at most `2 ^ 16` sacrifices
of each kind. The profile is a parameter; `TF` and `hT` are hypotheses. -/
theorem saplingRecovery_rom_exhaustion_prob_le_of
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.saplingRecovery.pins →
      F128))
      (Fin Geometry.saplingRecovery.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p)
        Why (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv x ≤
      pS + saplingRecoveryAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
  have hzk := saplingRecovery_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr
    hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why (saplingRecoveryLayout p P.witnessWords hblocks)
      saplingRecoveryPiv ser serO
    T 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x saplingRecovery_openSized hT hcbits
    (fun i => (recovery16Bits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.saplingRecovery.lanes₀ + 2 * Geometry.saplingRecovery.lanes₁ + 4 + nc : ℕ) :
        ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.saplingRecovery.lanes₀ + 2 * Geometry.saplingRecovery.lanes₁ + 4 + nc ≤ 2 ^
        10 by
        have h4 : Geometry.saplingRecovery.lanes₀ = 4 := rfl
        have h3 : Geometry.saplingRecovery.lanes₁ = 3 := rfl
        omega)
  refine (add_le_add (saplingRecoveryAttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

/-- **Completeness of the retry policy of the hashed prover at SaplingRecovery, with no hypothesis
on the positions.** In the real game `saplingRecoveryRealGame` the hashed prover with `c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149`,
for an observer with at most `2 ^ 64` queries to each oracle before the proof and none after it.
`160 / 10 ^ 6` per attempt is the proved bound `159 / 10 ^ 6` on the positions
(`Prune.saplingRecovery_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for everything
else. The check of an attempt is that of the designed prover: the pruned check and the reject of a
zero coin.

It holds for a step list with at most `370` searches of the compact proof, each of at most 9 bits,
and at most `43` of the circuit transcript. The counts are those of one honest proof of the key at
`9e958c4c` (`KeySizes.saplingRecovery`); the 9 bits are measured on the production keys and are not
a rule of the Rust (see the module docstring). **The profile is a parameter**: `TF`, `hT`, `hsp`,
`hsf` are hypotheses, as in `saplingRecovery_rom_numeric_successOnly_finite_security_of_le`. The
base field has `q` elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model. It is not hiding, and not a statement about the Rust. The bound is a proved upper
bound; the rate of the check at this key was not measured. -/
theorem saplingRecovery_rom_exhaustion_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.saplingRecovery.pins →
      F128))
      (Fin Geometry.saplingRecovery.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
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
    (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  (saplingRecovery_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser
    serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (saplingRecovery_attempt_fail_tier2_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q hK
      hlo
      hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' saplingRecovery_tier2_round_le c) le_rfl)

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at SaplingRecovery,
under `CoinFreeIndepPruned` at this key.** With the hypothesis `hindep` the bound of
`saplingRecovery_rom_exhaustion_tier2_prob_le` becomes `(102 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.
**`hindep` is not proved**, at this key or at `2 ^ 15` words; no numerical evidence was
collected at this key, and the count of blocks `5` is taken over from `2 ^ 15` words without
a check. If `hindep` is false this theorem says nothing. The statement without it is
`saplingRecovery_rom_exhaustion_tier2_prob_le`. The other hypotheses are those of that theorem. -/
theorem saplingRecovery_rom_exhaustion_indep_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.saplingRecovery.pins →
      F128))
      (Fin Geometry.saplingRecovery.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (102 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  (saplingRecovery_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser
    serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (saplingRecovery_attempt_fail_indep_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x)
      hindep q
      hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' saplingRecovery_indep_round_le c) le_rfl)

end SaplingRecoveryExhaust

/-! ## IronwoodJoinSplit with five inputs -/

/-- An opening of IronwoodJoinSplit with five inputs has one pair of binding points. -/
theorem joinSplit5_pairCount : pairCount Geometry.joinSplit5.pins = 1 := by decide

/-- **The terms of the failure of one attempt at IronwoodJoinSplit with five inputs that do not
depend on the positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 20) / 2 ^ 128` for the headers
with binding points in `HeaderBad`; `57 / 2 ^ 128`, `30 * 72448 / 2 ^ 128` and `235612 / 2 ^ 128`
for the field coins of the pruned check; `65 / 2 ^ 128` for a zero among the coins that only the
zero-coin rule of the designed prover tests; `2 ^ -280 + 2 ^ -380` for the caps `64` of the two
loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def joinSplit5AttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 20) / 2 ^ 128 +
    ((57 / 2 ^ 128 + (30 * 72448 / 2 ^ 128 + 235612 / 2 ^ 128)) + 65 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + stepStopBound p

set_option exponentiation.threshold 512 in
/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -104`. -/
theorem joinSplit5AttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : joinSplit5AttemptRest p ≤ 1 / 10 ^ 30 := by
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

section JoinSplit5Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.joinSplit5) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit5.pins → F128)}
  (D : LayoutS.DataLayout joinSplit5S (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at IronwoodJoinSplit with five inputs fails with
probability at most `pS + joinSplit5AttemptRest p`**, for a set `Struct` of positions of probability
at most `pS` that contains `coinFreeBadPruned`. The check is that of the designed prover: the pruned
check **and the reject of a zero coin** (the term `65 / 2 ^ 128` of `joinSplit5AttemptRest`). It is
`key_attempt_fail_prob_le` with `hpins` proved
(`Prune.joinSplit5_goodCheckPruned_fail_pins_struct_prob_le`) and the caps bounded
(`capBound_joinSplit5₀`, `capBound_joinSplit5₁`). Any profile, compiled relation and data layout;
the pivots are `joinSplit5Piv`.

Conditional on `hstruct`, `hcf`; on `hz`, the binding points of the header of uniform blocks are
uniform; and on the base field, `hK`, `hlo`, `hhi`. This is completeness of the retry policy of the
designed prover, not hiding. -/
theorem joinSplit5_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.joinSplit5.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 19) Geometry.joinSplit5.queries₀ ×
      PosSet (2 ^ 18) Geometry.joinSplit5.queries₁))
    (hstruct : (patternLaw (2 ^ 19) (2 ^ 18) joinSplit5_queries₀_le
      joinSplit5_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 joinSplit5S (2 ^ 19) (2 ^ 18) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 18 64 64 joinSplit5_queries₀_le
          joinSplit5_queries₁_le p)
        Why D joinSplit5Piv x ≤ pS + joinSplit5AttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le D (⟨0, by decide⟩ : Fin joinSplit5S.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (joinSplit5_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_joinSplit5₀ capBound_joinSplit5₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 72448 / 2 ^ 128 + 235612 / 2 ^ 128)))
    (fun hd pub hbad =>
      (Prune.joinSplit5_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [joinSplit5_pairCount, joinSplit5_headerCount, joinSplit5_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at IronwoodJoinSplit with five inputs fails with
probability at most `29 / 10 ^ 6 + joinSplit5AttemptRest p`, with no hypothesis on the positions.**
`joinSplit5_attempt_fail_struct_prob_le` with the proved bound `29 / 10 ^ 6` on `coinFreeBadPruned`
(`Prune.joinSplit5_coinFreeBadPruned_tier2_prob_le`). The check is the pruned check and the reject
of a zero coin. `29 / 10 ^ 6` is a proved upper bound, not the rate of the check: no measurement is
carried over from `2 ^ 15` words. Conditional on `hz` and on the base field. This is completeness of
the retry policy of the designed prover. -/
theorem joinSplit5_attempt_fail_tier2_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.joinSplit5.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 18 64 64 joinSplit5_queries₀_le
          joinSplit5_queries₁_le p)
        Why D joinSplit5Piv x ≤ 29 / 10 ^ 6 + joinSplit5AttemptRest p :=
  joinSplit5_attempt_fail_struct_prob_le R fq2 Why D x hz _
    Prune.joinSplit5_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

/-- **CONDITIONAL. One attempt of the designed prover at IronwoodJoinSplit with five inputs fails
with probability at most `10 / 10 ^ 12 + joinSplit5AttemptRest p`, under `CoinFreeIndepPruned` at
this key.** `hindep` is a hypothesis. It is not proved, at this key or at `2 ^ 15` words, and no
numerical evidence was collected at this key: the count of blocks `5` is the one of `2 ^ 15` words,
taken over without a check. If `hindep` is false this theorem says nothing. The unconditional
statement is `joinSplit5_attempt_fail_tier2_prob_le`. Conditional also on `hz` and on the base
field. -/
theorem joinSplit5_attempt_fail_indep_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.joinSplit5.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 joinSplit5S (2 ^ 19) (2 ^ 18) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 18 64 64 joinSplit5_queries₀_le
          joinSplit5_queries₁_le p)
        Why D joinSplit5Piv x ≤ 10 / 10 ^ 12 + joinSplit5AttemptRest p :=
  joinSplit5_attempt_fail_struct_prob_le R fq2 Why D x hz _ Prune.joinSplit5_extraWide_prob_le
    hindep q hK
    hlo hhi

end JoinSplit5Attempt

set_option exponentiation.threshold 512 in
/-- `29 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 30 / 10 ^ 6`. -/
theorem joinSplit5_tier2_round_le : (29 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 30 / 10 ^ 6 := by
  have hc : (30 / 10 ^ 6 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

set_option exponentiation.threshold 512 in
/-- `10 / 10 ^ 12 + 2 / 10 ^ 30 ≤ 11 / 10 ^ 12`. -/
theorem joinSplit5_indep_round_le : (10 / 10 ^ 12 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 11 / 10 ^ 12 := by
  have hc : (11 / 10 ^ 12 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section JoinSplit5Exhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128))

/-- **Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with five inputs,
from a bound on one attempt.** If one attempt without searches fails with probability at most
`pS + joinSplit5AttemptRest p` (`hatt`), then in the real game `joinSplit5RealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The observer makes at most `2 ^ 64` queries to each oracle
before the proof and none after it: it reports whether it got a proof. `2 / 10 ^ 30` bounds
`joinSplit5AttemptRest p` and the searches at their caps. `1 / 2 ^ 149` is the distance of
`joinSplit5_rom_numeric_successOnly_finite_security_of_le` and is not shown to be needed.

The hypotheses are those of that theorem, and: `hcbits`, a search of the compact proof has at most 9
bits (see the module docstring); `hsp`, `hsf`, the step list of `p` has at most `2 ^ 16` sacrifices
of each kind. The profile is a parameter; `TF` and `hT` are hypotheses. -/
theorem joinSplit5_rom_exhaustion_prob_le_of
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.joinSplit5.pins → F128))
      (Fin Geometry.joinSplit5.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p)
        Why (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv x ≤
      pS + joinSplit5AttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
  have hzk := joinSplit5_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁
    hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv ser serO
    T 128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame x joinSplit5_openSized hT hcbits
    (fun i => (recovery17Bits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery17Bits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.joinSplit5.lanes₀ + 2 * Geometry.joinSplit5.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.joinSplit5.lanes₀ + 2 * Geometry.joinSplit5.lanes₁ + 4 + nc ≤ 2 ^ 10 by
        have h4 : Geometry.joinSplit5.lanes₀ = 4 := rfl
        have h3 : Geometry.joinSplit5.lanes₁ = 3 := rfl
        omega)
  refine (add_le_add (joinSplit5AttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

/-- **Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with five inputs,
with no hypothesis on the positions.** In the real game `joinSplit5RealGame` the hashed prover with
`c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, for an observer with at most `2 ^ 64` queries to each oracle
before the proof and none after it. `30 / 10 ^ 6` per attempt is the proved bound `29 / 10 ^ 6` on
the positions (`Prune.joinSplit5_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for
everything else. The check of an attempt is that of the designed prover: the pruned check and the
reject of a zero coin.

It holds for a step list with at most `394` searches of the compact proof, each of at most 9 bits,
and at most `44` of the circuit transcript. The counts are those of one honest proof of the key at
`9e958c4c` (`KeySizes.joinSplit5`); the 9 bits are measured on the production keys and are not a
rule of the Rust (see the module docstring). **The profile is a parameter**: `TF`, `hT`, `hsp`,
`hsf` are hypotheses, as in `joinSplit5_rom_numeric_successOnly_finite_security_of_le`. The base
field has `q` elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the caps
of the model. It is not hiding, and not a statement about the Rust. The bound is a proved upper
bound; the rate of the check at this key was not measured. -/
theorem joinSplit5_rom_exhaustion_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.joinSplit5.pins → F128))
      (Fin Geometry.joinSplit5.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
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
    (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  (joinSplit5_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂
    ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (joinSplit5_attempt_fail_tier2_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q hK hlo
      hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' joinSplit5_tier2_round_le c) le_rfl)

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at IronwoodJoinSplit with
five inputs, under `CoinFreeIndepPruned` at this key.** With the hypothesis `hindep` the bound of
`joinSplit5_rom_exhaustion_tier2_prob_le` becomes `(11 / 10 ^ 12) ^ c + 1 / 2 ^ 149`. **`hindep` is
not proved**, at this key or at `2 ^ 15` words; no numerical evidence was collected at this key, and
the count of blocks `5` is taken over from `2 ^ 15` words without a check. If `hindep` is false this
theorem says nothing. The statement without it is `joinSplit5_rom_exhaustion_tier2_prob_le`. The
other hypotheses are those of that theorem. -/
theorem joinSplit5_rom_exhaustion_indep_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.joinSplit5.pins → F128))
      (Fin Geometry.joinSplit5.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 joinSplit5S (2 ^ 19) (2 ^ 18) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (11 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  (joinSplit5_rom_exhaustion_prob_le_of fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂
    ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (joinSplit5_attempt_fail_indep_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) hindep q
      hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' joinSplit5_indep_round_le c) le_rfl)

end JoinSplit5Exhaust

end Recovery

end PQZcash.Hinoki.ZK

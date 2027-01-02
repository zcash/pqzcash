module

public import PQZcash.Hinoki.ZK.RecoveryRomWorkPlain
public import PQZcash.Hinoki.ZK.RecoveryComplete

@[expose] public section

/-!
# The random-oracle endpoint with proofs of work at the opening of Recovery

`Recovery.recovery_key_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`
(`RecoveryRomWorkPlain.lean`) is the assembled endpoint with proofs of work and no shadow
blocks at the Recovery key. Its opening is a parameter: the geometry, the placement, the data
layout, the pivots, the header reading, the heights of the two trees, the caps of the loops of
the positions and the width of a challenge are free. This file states it at the opening of
Recovery, as `RecoveryAt.lean` does for the endpoint without searches.

## What is fixed here

* The geometry `Geometry.recovery`, the placement `recoveryS` and the data layout
  `recoveryLayout`.
* The basis `Novel.beta128`, trees of `2 ^ 17` and `2 ^ 16` columns, the caps `64` of the two
  loops of the positions, and wide challenges of `64` blocks: the decoder
  `recoveryRustDecoder`.
* The header reading `R₀.withPoints` (`HeaderSampled.lean`): the header of a reading `R₀` and
  one sample for each of the two binding points.
* The pivots `recoveryPiv` (`RecoveryPins.lean`).

## Results

* `recovery_at_np`: the step list of Recovery has `715` samples, for the gate groups
  `[2, 3, 4, 5, 3]`.
* `recovery_at_work_stage_sums`: the three stages squeeze `R₀.nh + 772`, `66` and `140`
  blocks.
* `Recovery.recovery_at_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`: the
  endpoint. Its docstring has the scope, the hypotheses, what still differs from the transcript
  of the Rust, and what is not shown.

## What is left

The layout `L` with its schedules and `hL`, the numbers `J₁`, `J₂`, `J₃` of rounds of the
searches with `hN₁`, `hN₂`, `hN₃`, the reading `R₀` of the rest of the header with `hall₀`,
the reading `fq2`, the circuit and packing facts of the key form, the pair and the budgets.
`RecoveryAtWorkComplete.lean` takes for `L` the schedule `recoveryWorkChains` of
`RecoverySites.lean` and bounds the probability that an attempt fails.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
open scoped ENNReal

/-- The unused committed bits change the number of samples of no step. -/
theorem rounds_slackBits (p : Profile) (s : ℕ) (l : Label) :
    (kind { p with slackBits := s } l).rounds rustCnt = (kind p l).rounds rustCnt := by
  cases l <;> rfl

/-- The unused committed bits do not change the number of samples of the step list. -/
theorem nRounds_slackBits (p : Profile) (s : ℕ) :
    nRounds (kind { p with slackBits := s }) rustCnt (schedule { p with slackBits := s }) =
      nRounds (kind p) rustCnt (schedule p) := by
  have hs : schedule { p with slackBits := s } = schedule p := rfl
  rw [nRounds, nRounds, hs]
  exact congrArg List.sum (List.map_congr_left fun l _ => rounds_slackBits p s l)

/-- **The step list of Recovery has `715` samples**, for the gate groups `[2, 3, 4, 5, 3]`, any
number of unused committed bits and the numbers of samples `rustCnt`: `82` in the masked
Pallas reduction, two of 32 bytes for each of its `41` challenges, `48` in the bridge and the
64-bit sumcheck, `385` in the reduction transcript and `200` in the ring-switch transcript. -/
theorem recovery_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.recovery [2, 3, 4, 5, 3] slackBits)) rustCnt
      (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits)) = 715 := by
  rw [show Profile.recovery [2, 3, 4, 5, 3] slackBits =
      { Profile.recovery [2, 3, 4, 5, 3] 0 with slackBits := slackBits } from rfl,
    nRounds_slackBits]
  decide +kernel

section Sums

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **The decoder of the Rust reads `715` samples of the step list of Recovery.** -/
theorem recovery_at_np (slackBits : ℕ) :
    (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
      (Profile.recovery [2, 3, 4, 5, 3] slackBits)).np = 715 :=
  recovery_nRounds slackBits

end Sums

section StageSums

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2)

/-- **The squeezes of the three stages at Recovery, with sampled binding points.** The first
stage squeezes `R₀.nh + 772` blocks: the `R₀.nh` header samples of `R₀`, `2` for the binding
points, `715` for the step list and `55` for the groups of the opening before the second
commitment. The second stage squeezes `66` and the third `140`. -/
theorem recovery_at_work_stage_sums (slackBits : ℕ) :
    (stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh +
        (recoveryRustDecoder (Fp := Fp) R₀.withPoints fq2 64
          (Profile.recovery [2, 3, 4, 5, 3] slackBits)).np)).sum = R₀.nh + 772 ∧
      (stage₂ Geometry.recovery 64).sum = 66 ∧ (stage₃ Geometry.recovery 64 64).sum = 140 := by
  refine ⟨?_, (recovery_at_stage_sums 0).2.1, (recovery_at_stage_sums 0).2.2⟩
  rw [(recovery_at_stage_sums _).1, recovery_at_np]
  change R₀.nh + 2 + 715 + 55 = R₀.nh + 772
  omega

end StageSums

section KeySampled

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m : ℕ} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight :
      Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus Fp Fp64.Fq2 Stmt Wit
      (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "ℰ" => recoveryRustDecoder (Fp := Fp) R₀.withPoints fq2 64
  (Profile.recovery [2, 3, 4, 5, 3] slackBits)

local notation "𝒦" => rustCode (Hd := (Hd × (Fin Geometry.recovery.pins → F128)))
  (G := Geometry.recovery) Novel.beta128 64 17 16 64 64 recovery_queries₀_le
  recovery_queries₁_le

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 17 + 2 ^ 16)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.recovery.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type}

/-- **Zero knowledge of the designed Recovery prover with retries, in the random-oracle model,
over the assembled hashed transcript with proofs of work, at the Recovery key and the opening
of Recovery.** For every pair `x`, `w` of `Satisfies`, every cap `c` on the attempts and every
observer that asks the oracles `q₁` times, receives one proof or the fact that all `c`
attempts failed, and asks `q₃` more times, the real game and the simulated game give every
event probabilities that differ by at most
`blake2sSaltSeedBound 17 16 c q₁ q₃ +
  blake2sOpenWorkBound 17 16 (R₀.nh + 772 + J₁) (66 + J₂) (140 + J₃) c q₁ q₃ 0`.
The simulated game reads the statement and no witness.

## What is proved

`recovery_key_pallas_rom_full_work_plain_rust_run_successOnly_finite_security` at the
geometry `Geometry.recovery`, the placement `recoveryS`, the data layout `recoveryLayout`,
the basis `Novel.beta128`, trees of `2 ^ 17` and `2 ^ 16` columns, the caps `64` of the two
loops of the positions, wide challenges of `64` blocks, the header reading `R₀.withPoints` and the
pivots `recoveryPiv`. The real game is `fsOpenSeededGame` of the hashed prover `workProver₃`
in the format of the layout `L`: five transcript chains, the salts of both trees derived from
two seeds, the first opening absorbed before the rounds after it, each squeeze hashed by
itself, the two loops of the positions, and the searches of the schedules of `L` in both
formats of the work hash. The state of the prover is its own randomness: the draws of the
step list and the pads of the placement. The three stages squeeze `R₀.nh + 772`, `66` and
`140` blocks (`recovery_at_work_stage_sums`), and `J₁`, `J₂`, `J₃` bound the rounds of the
searches of each stage.

The numeric hypotheses of the opening are proved: `hk`, no group has more than `64` squeezes;
`hq`, an opening of level 1 has a position; `hq₀`, `hq₁`, the positions fit the trees. `hall`
is proved from `hall₀` (`withPoints_hall`).

## Hypotheses

No hypothesis is about a reachable state of the prover, and none is on the shape of the
queries.

* The transcript: `hL`, the laws of the layout with searches; `hN₁`, `hN₂`, `hN₃`, a stage
  has at most `2 ^ 64` blocks; `hser`, `hserO`, an encoded message is shorter than `2 ^ 64`
  bytes.
* The header: `hall₀`, every header of `R₀` is the header of some blocks.
* The packing and numbers by reading: `hwords`, `D`, `hpk`, `hpacking`, `hend`, `Ft`.
* The field and the limbs of the relation: `hm`, `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`.
* The circuit and the relation: `hshape`, `hgates`, `hrel`, and the pair `hw`.
* The observer: the budgets `hpre`, `hpost`.

## What still differs from the hashed transcript of the Rust

* The schedules of `L`, the step at which a chain begins and the headers of the chains are
  parameters here. No schedule is claimed to be that of the Rust in this theorem.
  `recoveryWorkChains` (`RecoverySites.lean`) is a schedule read off the Rust.
* A search has a cap, and a stage at most `J₁`, `J₂`, `J₃` rounds that are not `coin` rounds
  (the lead blocks of its steps, and the seeds and the answers of its searches). In the Rust 58
  of the 414 searches have no cap. The loops of the positions have the cap `64`; the loop of
  the Rust has none.
* The binding points are two header samples of the transcript of the model. In the Rust they
  are two samples of a transcript with its own domain (`pcs/beep/mod.rs:250-254`), which the
  Rust runs a second time inside the opening.
* An attempt draws both seeds of the salts at its start. The Rust draws the second at the
  second commitment.
* The other differences are those listed at
  `recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`: the stop of an
  attempt, exact uniform pads, answers of 32 bytes, and the rounds of the rejection loops of
  the step list.

## What is not shown

* Completeness. This theorem does not bound the probability that an attempt passes.
  `RecoveryAtWorkCompleteTier2.lean` does, for the schedule `recoveryWorkChains`, with no
  hypothesis on the positions, and `RecoveryAtWorkComplete.lean` with a smaller number under
  `Prune.CoinFreeIndepPruned`.
* The relation. It is not shown that `hgates` and `hrel` hold for a circuit of Hinoki.
* The rest of the header. `R₀`, `fq2` and the headers of the chains are parameters.

## Scope

* The prover is the designed one: the placement S of the pads, the pruned public check
  `goodCheckPruned` on the challenges, rejection of an attempt on a zero coin, and retry up to
  `c` times. It is
  not the prover of the Rust at the pinned revision, which mixes its pads from a seed.
* The view is success-only: one published proof, or `none` after `c` failed attempts. The
  number of attempts is not an output of either game.
* The statement is not adaptive: `x` and `w` are fixed before the oracles are drawn.
* The random oracles are classical. -/
theorem recovery_at_pallas_rom_full_work_plain_rust_run_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (L : WorkChainLayout) (hwords : words ≤ 29853)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ 128)
    (hpacking : packingLog ≤ 22)
    (hend : (recoveryAddresses W).endBit ≤ words * 2 ^ packingLog)
    (Ft : (recoveryAddresses W).Fits (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 44 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 20)
    (hgates : ∀ x w, Satisfies x w → (𝒮).GateRel 𝒫 (Bridge.rows 𝒫 𝔅).base x w)
    (hrel : Pallas.Relation 𝒫 𝔄 Satisfies) (hL : L.Valid)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (J₁ J₂ J₃ : ℕ) (hN₁ : R₀.nh + 772 + J₁ ≤ UInt64.size) (hN₂ : 66 + J₂ ≤ UInt64.size)
    (hN₃ : 140 + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks 17)) (saltBlocks 17 + saltBlocks 16) (blake2sSaltExpand 17 16)
        (workProver₃ ℰ Why (P := 𝒫)
          (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
          (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies L.rules paths₁
          paths₂ ser serO 𝒦 (stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh + (ℰ).np))
          (stage₂ Geometry.recovery 64) (stage₃ Geometry.recovery 64 64) L.st₁.steps
          L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ ℰ Why (P := 𝒫)
            (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
            (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies
            (stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh + (ℰ).np))
            (stage₂ Geometry.recovery 64) (stage₃ Geometry.recovery 64 64) x w
            (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16)) J₁ J₂ J₃) c
        ((prodLaw
            (tapes (ℰ).laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
            (uniform (recoveryS.PadIdx → F128))).map fun ω => ((ω, default), default, default))
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps
          (stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh + (ℰ).np)).sum
          (stage₂ Geometry.recovery 64).sum (stage₃ Geometry.recovery 64 64).sum J₁ J₂ J₃
          (romGood₃ 17 16)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout 17 16) paths₁ paths₂) c
        (workSimView₃ ℰ Why (P := 𝒫)
          (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv ser
          serO (stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh + (ℰ).np))
          (stage₂ Geometry.recovery 64) (stage₃ Geometry.recovery 64 64) L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices ℰ Why (P := 𝒫)
            (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits))
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 64 17 16 64 64 recovery_queries₀_le
              recovery_queries₁_le (Profile.recovery [2, 3, 4, 5, 3] slackBits)))
          (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16) J₁ J₂ J₃ x) pre post)
      (blake2sSaltSeedBound 17 16 c q₁ q₃ +
        blake2sOpenWorkBound 17 16 (R₀.nh + 772 + J₁) (66 + J₂) (140 + J₃) c q₁ q₃ 0) := by
  obtain ⟨s₁, s₂, s₃⟩ := recovery_at_work_stage_sums (Fp := Fp) R₀ fq2 slackBits
  refine (recovery_key_pallas_rom_full_work_plain_rust_run_successOnly_finite_security
    R₀.withPoints fq2 Novel.beta128 64 17 16 64 64 recovery_queries₀_le recovery_queries₁_le
    Why W words packingLog coord basis dual rho g data C slots limbs gate circuit gateWeight
    bindWeight (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv
    paths₁ paths₂ ser serO L D hpk hpacking hend Ft hm hslot hpos hwidth hlen hlimb hshape
    hgates hrel hL (withPoints_hall R₀ hall₀) recovery_at_queries₁_pos hser hserO
    recovery_at_groupWidth_le J₁ J₂ J₃ (by rw [s₁]; exact hN₁) (by rw [s₂]; exact hN₂)
    (by rw [s₃]; exact hN₃) hw c hpre hpost).mono (le_of_eq ?_)
  rw [s₁, s₂, s₃]

end KeySampled

end Recovery

end PQZcash.Hinoki.ZK

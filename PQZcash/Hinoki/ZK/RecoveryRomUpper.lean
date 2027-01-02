module

public import PQZcash.Hinoki.ZK.RecoveryRomFirstWork
public import PQZcash.Hinoki.ZK.RecoveryRomFullWorkPallas
public import PQZcash.Hinoki.ZK.RustDecoderUpper
public import PQZcash.Hinoki.ZK.KeyProfilesRom
public import PQZcash.Hinoki.ZK.KeySwitchValidity.ProfileRom
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.ProfileRom

@[expose] public section

/-!
# The random-oracle endpoint of Recovery with the round challenge of the gate of the Rust

`RecoveryRomFullWork.lean` states the random-oracle endpoint of Recovery for any decoder of
wide challenges, and then at `RustDecoder.rustDecoder`, which reads the round challenge of the
Pallas gate from a sample of 64 bytes. This file states it at `RustDecoder.upperDecoder`, which
reads that challenge from 16 bytes as the Rust does for a round of degree at most `256`
(`RustDecoderUpper.lean`).

* `Recovery.recovery_model_rom_full_work_upper_run_successOnly_finite_security`: the endpoint
  of the table model at `upperDecoder`, with the message absorbed at the `coin` step.
* `Recovery.recovery_model_rom_atFirst_work_upper_run_successOnly_finite_security`: the same
  in a layout `L.atFirst f₁ f₂ f₃`, where the message is absorbed before the search. It has
  two readings of the Rust: the order of message and search, and the challenge of 16 bytes.
* `Recovery.recovery_key_pallas_rom_full_work_upper_run_successOnly_finite_security`: the
  endpoint at the Recovery key with the Pallas side modelled, at `upperDecoder`. There
  `TableFacts` is a theorem, for the laws of any decoder.
* `RustDecoder.upperDecoder_stepStop_card_prob_le`: the step list stops with probability at
  most `stepStopBound p` at `upperDecoder`, the closed form of `rustDecoder_stepStop_prob_le`.
* `Recovery.keyProfiles_degree_le`: the profiles of the keys have a round of the gate of degree
  at most `256`, the bound of the Rust for the challenge of 16 bytes.
* `Recovery.joinSplit2_upper_nRounds` and the seven like it: the numbers of samples of the
  step lists with that challenge. IronwoodJoinSplit with two inputs has `701` for `716`, and
  the key switch authorization `603` for `614`.

The endpoints are the generic theorems at one more decoder. Their bound has no term for the
law of a coin of the step list, so it is the bound of the pinned endpoint at the numbers of
blocks of this decoder: the first stage has one block fewer for each round of the gate.

## What is not claimed

The first two are endpoints of the table model, where `TableFacts` is a hypothesis at the laws
of this decoder; the third has the Pallas side modelled at the Recovery key, in the order with
the message at the `coin` step. The corollaries for the other keys, the profiles, the layouts of
chains built from the sites of the Rust and the composed statements are stated for `rustDecoder`
and are not restated here; `KeyRomFirstUpper.lean` and `KeyRomFirstUpperProfiles.lean` state the
seven measured profiles at this decoder, as success-only zero knowledge with the message before
the search, and `KeyRomFirstUpperComplete.lean` bounds the retry policy of the key switch
authorization there; `ReleaseFirstUpper.lean` and
`TraceRefinement/Internal/ComposedFirstUpper.lean` state one publication at that key. The prover
is the designed one with the placement S, not the prover of the Rust: `MatchesPublication` is
not proved, and is false for the model until the other differences that
`notes/message-before-search.md` lists are removed. The view is success-only, and nothing is
said about soundness. `notes/gate-round-challenge.md` says which statements have this reading
and which do not.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder BlockField

/-! ## The profiles of the keys -/

/-- **The seven profiles of the keys and the profile of Recovery have a round of the Pallas
gate of degree at most `upperLimbMaxDegree`**, which is `256`: the condition of the Rust for the
challenge of 16 bytes (`proof/reductions/pallas_gate_sumcheck/mod.rs:442-446`, at `2b8f971e4`).
The degrees are `5` and `2`. So the Rust reads every round challenge of the gate of these keys
from 16 bytes, and no modelled key has a round above the bound. That the profiles are those of
the keys of the Rust is by the readings of `KeyProfiles.lean`, not a theorem. -/
theorem keyProfiles_degree_le (slackBits : ℕ) (groups : List ℕ) :
    ∀ p ∈ [Profile.joinSplit2 slackBits, Profile.joinSplit5 slackBits,
        Profile.orchardRecovery slackBits, Profile.saplingRecovery slackBits,
        Profile.keySwitchKey slackBits, Profile.keySwitchValidity slackBits,
        Profile.keySwitchOrchard slackBits, Profile.recovery groups slackBits],
      p.degree ≤ upperLimbMaxDegree := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [upperLimbMaxDegree_eq]
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : (5 : ℕ) ≤ 256)
  · exact (by norm_num : (5 : ℕ) ≤ 256)
  · exact (by norm_num : (5 : ℕ) ≤ 256)
  · exact (by norm_num : (2 : ℕ) ≤ 256)
  · exact (by norm_num : (2 : ℕ) ≤ 256)
  · exact (by norm_num : (5 : ℕ) ≤ 256)
  · exact (by norm_num : (5 : ℕ) ≤ 256)
  · exact (by norm_num : (5 : ℕ) ≤ 256)

/-- The step list of IronwoodJoinSplit with two inputs has `701` samples with the round
challenge of the gate read from 16 bytes: `716` less its `15` rounds of the gate. -/
theorem joinSplit2_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.joinSplit2 slackBits)) upperCnt
      (schedule (Profile.joinSplit2 slackBits)) = 701 := by
  have h := nRounds_upperCnt_schedule (Profile.joinSplit2 slackBits)
  rw [joinSplit2_nRounds] at h
  have hg : (Profile.joinSplit2 slackBits).gateRounds = 15 := rfl
  omega

/-- The step list of IronwoodJoinSplit with five inputs has `747` samples with the round
challenge of the gate read from 16 bytes: `764` less its `17` rounds of the gate. -/
theorem joinSplit5_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.joinSplit5 slackBits)) upperCnt
      (schedule (Profile.joinSplit5 slackBits)) = 747 := by
  have h := nRounds_upperCnt_schedule (Profile.joinSplit5 slackBits)
  rw [joinSplit5_nRounds] at h
  have hg : (Profile.joinSplit5 slackBits).gateRounds = 17 := rfl
  omega

/-- The step list of the Orchard recovery has `717` samples with the round challenge of the
gate read from 16 bytes: `732` less its `15` rounds of the gate. -/
theorem orchardRecovery_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.orchardRecovery slackBits)) upperCnt
      (schedule (Profile.orchardRecovery slackBits)) = 717 := by
  have h := nRounds_upperCnt_schedule (Profile.orchardRecovery slackBits)
  rw [orchardRecovery_nRounds] at h
  have hg : (Profile.orchardRecovery slackBits).gateRounds = 15 := rfl
  omega

/-- The step list of the Sapling recovery has `703` samples with the round challenge of the
gate read from 16 bytes: `720` less its `17` rounds of the gate. -/
theorem saplingRecovery_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.saplingRecovery slackBits)) upperCnt
      (schedule (Profile.saplingRecovery slackBits)) = 703 := by
  have h := nRounds_upperCnt_schedule (Profile.saplingRecovery slackBits)
  rw [saplingRecovery_nRounds] at h
  have hg : (Profile.saplingRecovery slackBits).gateRounds = 17 := rfl
  omega

/-- The step list of the key switch authorization has `603` samples with the round challenge
of the gate read from 16 bytes: `614` less its `11` rounds of the gate. -/
theorem keySwitchKey_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.keySwitchKey slackBits)) upperCnt
      (schedule (Profile.keySwitchKey slackBits)) = 603 := by
  have h := nRounds_upperCnt_schedule (Profile.keySwitchKey slackBits)
  rw [keySwitchKey_nRounds] at h
  have hg : (Profile.keySwitchKey slackBits).gateRounds = 11 := rfl
  omega

/-- The step list of the key switch validity has `751` samples with the round challenge of the
gate read from 16 bytes: `768` less its `17` rounds of the gate. -/
theorem keySwitchValidity_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.keySwitchValidity slackBits)) upperCnt
      (schedule (Profile.keySwitchValidity slackBits)) = 751 := by
  have h := nRounds_upperCnt_schedule (Profile.keySwitchValidity slackBits)
  rw [keySwitchValidity_nRounds] at h
  have hg : (Profile.keySwitchValidity slackBits).gateRounds = 17 := rfl
  omega

/-- The step list of the Orchard key switch has `751` samples with the round challenge of the
gate read from 16 bytes: `768` less its `17` rounds of the gate. -/
theorem keySwitchOrchard_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.keySwitchOrchard slackBits)) upperCnt
      (schedule (Profile.keySwitchOrchard slackBits)) = 751 := by
  have h := nRounds_upperCnt_schedule (Profile.keySwitchOrchard slackBits)
  rw [keySwitchOrchard_nRounds] at h
  have hg : (Profile.keySwitchOrchard slackBits).gateRounds = 17 := rfl
  omega

/-- The step list of Recovery has `700` samples with the round challenge of the gate read from
16 bytes, for the gate groups `[2, 3, 4, 5, 3]`: `715` less its `15` rounds of the gate. -/
theorem recovery_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.recovery [2, 3, 4, 5, 3] slackBits)) upperCnt
      (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits)) = 700 := by
  have h := nRounds_upperCnt_schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits)
  rw [recovery_nRounds] at h
  have hg : (Profile.recovery [2, 3, 4, 5, 3] slackBits).gateRounds = 15 := rfl
  omega

/-! ## The endpoints -/

section Endpoint

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

local notation "𝒰" => upperDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

local notation "𝒲₁" => stage₁ G K₀ K₁ (R.nh + Decoder.np 𝒰)

/-- **Zero knowledge of the designed prover with retries, in the random-oracle model, over the
assembled hashed transcript with proofs of work, with the round challenge of the Pallas gate
read from 16 bytes, for a table model with `TableFacts`.**
`recovery_model_rom_full_work_run_successOnly_finite_security` at the decoder
`RustDecoder.upperDecoder`, the code `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the
stop rules `stop₂`, `stop₃`. It is
`recovery_model_rom_full_work_rust_run_successOnly_finite_security` with one decoder for the
other: a round of the Pallas gate has one block of the game, whose first 16 bytes give the
challenge `pallasUpperOfBlock`, where `rustDecoder` has two blocks and the reduction of their
64 bytes. The game `fsOpenSeededGame` of the hashed prover `workProver₃`, in the format of the
layout `L`, is within
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (n₁ + J₁) (n₂ + J₂) (n₃ + J₃) c q₁ q₃ 0`
of the simulated game `fsOpenRunGame` on `workSimView₃`, with `n₁`, `n₂`, `n₃` the numbers of
squeezes of the three stages. The bound is that of the endpoint at `rustDecoder` at these
numbers: `n₁` is smaller by the number of rounds of the gate (`upperDecoder_np_add`), and no
term is for the law of the challenge.

Conditional on the hypotheses of
`recovery_model_rom_full_work_rust_run_successOnly_finite_security`, with `TF : TableFacts` at
the laws of this decoder. The hypotheses `hK`, `hpos` and `hsq` are proved for this decoder
(`upperCode_reads`, `rustCode_earlyPos`, `upperCode_squeezePos`).

Scope. The prover is the designed one with the placement S, not the Rust at the pinned
revision. The statement is hiding given the public check, in the random-oracle model; it says
nothing about the probability that an attempt passes, and nothing about soundness, where the
number of values of the challenge enters (`upperLimbLaw_root_le`). The statement holds at
every profile; the Rust reads the challenge from 16 bytes when the degree of the round is at
most `256` (`keyProfiles_degree_le`). What is still not the transcript of the Rust is in the
module docstring of `RecoveryRomFullWork.lean` and in `notes/message-before-search.md`. -/
theorem recovery_model_rom_full_work_upper_run_successOnly_finite_security
    (L : WorkChainLayout) (hL : L.Valid) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (𝒰).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (𝒲₁).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ (P := P) 𝒰 Why D piv Src Cm M₀ Sat L.rules paths₁ paths₂ ser serO 𝒦
          𝒲₁ (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ (P := P) 𝒰 Why D piv Src Cm M₀ Sat 𝒲₁ (stage₂ G K₀) (stage₃ G K₀ K₁) x w
            (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        (loopState
          (prodLaw (prodLaw (tapes (𝒰).laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (𝒲₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length → Fin k → Block)))
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (𝒲₁).sum (stage₂ G K₀).sum
          (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ (P := P) 𝒰 Why D piv ser serO 𝒲₁ (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices (P := P) 𝒰 Why D (upperCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ ((𝒲₁).sum + J₁) ((stage₂ G K₀).sum + J₂)
          ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  exact recovery_model_rom_full_work_run_successOnly_finite_security (P := P) 𝒰 Why D piv
    paths₁ paths₂ ser serO 𝒲₁ (stage₂ G K₀) (stage₃ G K₀ K₁) L hL Cm M₀ Sat TF
    (upperCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p)
    (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (upperCode_squeezePos R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hK₀)
    (rustDecoder_hall (Fp := Fp) (p := p) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ hall) hq hser hserO
    (width_le G K₀ K₁ hk (NeZero.pos k) _) (length_stage₁ G K₀ K₁ _) rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c hpre
    hpost

/-- **Zero knowledge of the designed prover with retries, in the random-oracle model, over a
transcript with several chains and proofs of work, with the message absorbed before the search
and the round challenge of the Pallas gate read from 16 bytes.**
`recovery_model_rom_atFirst_work_run_successOnly_finite_security` at the decoder
`RustDecoder.upperDecoder`, the code `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the
stop rules `stop₂`, `stop₃`. The prover sends the message before a block of the game at the
round after the block of the game before (`firstAt`), the transcript of the layout
`L.atFirst f₁ f₂ f₃` absorbs there what the framers give of it, and a round of the Pallas
gate has one block of the game, whose first 16 bytes give its challenge. The bound is
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (n₁ + J₁) (n₂ + J₂) (n₃ + J₃) c q₁ q₃ 0`
with `n₁`, `n₂`, `n₃` the numbers of squeezes of the three stages.

Conditional on `hL`; on `hf₁`, `hf₂`, `hf₃`, the framers are short; and on the hypotheses of
`recovery_model_rom_full_work_upper_run_successOnly_finite_security`.

Scope. The prover is the designed one with the placement S, not the prover of the Rust at the
pinned revision. The order of message and search and the challenge of 16 bytes are two of the
differences between the two that `notes/message-before-search.md` lists; this statement removes
both up to the table model, and `MatchesPublication` stays unproved, and false for the model
until the others are removed. The view is success-only: nothing is said about the probability
that an attempt passes, and nothing about soundness. -/
theorem recovery_model_rom_atFirst_work_upper_run_successOnly_finite_security
    (L : WorkChainLayout) (hL : L.Valid) {f₁ f₂ f₃ : Framer} (hf₁ : f₁.Short)
    (hf₂ : f₂.Short) (hf₃ : f₃.Short) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (𝒰).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (𝒲₁).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProverChkAt₃ (chk := PublicCheck.pruned S) (P := P) 𝒰 Why D piv Src Cm M₀ Sat
          (L.atFirst f₁ f₂ f₃).rules paths₁ paths₂ ser serO 𝒦 𝒲₁ (stage₂ G K₀)
          (stage₃ G K₀ K₁) L.st₁.steps L.st₂.steps L.st₃.steps (firstAt L.st₁.steps)
          (firstAt L.st₂.steps) (firstAt L.st₃.steps) x w)
        (weaveRulesAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ (P := P) 𝒰 Why D piv Src Cm M₀ Sat 𝒲₁ (stage₂ G K₀) (stage₃ G K₀ K₁) x w
            (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        (loopState
          (prodLaw (prodLaw (tapes (𝒰).laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (𝒲₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length → Fin k → Block)))
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum)
        (workGoodAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps (𝒲₁).sum (stage₂ G K₀).sum
          (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame
        (blake2sLayoutFormat₃ ((L.atFirst f₁ f₂ f₃).rules.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps (𝒲₁).sum (stage₂ G K₀).sum
          (stage₃ G K₀ K₁).sum (K₁ := J₁) (K₂ := J₂) (K₃ := J₃)
          (sqSimView₃ (P := P) 𝒰 Why D piv ser serO 𝒲₁ (stage₂ G K₀) (stage₃ G K₀ K₁)
            (wideSlices (P := P) 𝒰 Why D (upperCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
            (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) x)) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ ((𝒲₁).sum + J₁) ((stage₂ G K₀).sum + J₂)
          ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  exact recovery_model_rom_atFirst_work_run_successOnly_finite_security (P := P) 𝒰 Why D piv
    paths₁ paths₂ ser serO 𝒲₁ (stage₂ G K₀) (stage₃ G K₀ K₁) L hL hf₁ hf₂ hf₃ Cm M₀ Sat TF
    (upperCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p)
    (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (upperCode_squeezePos R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hK₀)
    (rustDecoder_hall (Fp := Fp) (p := p) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ hall) hq hser hserO
    (width_le G K₀ K₁ hk (NeZero.pos k) _) (length_stage₁ G K₀ K₁ _) rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c hpre
    hpost

end Endpoint

/-! ## The Recovery key, with the Pallas side modelled -/

section KeyUpper

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m : ℕ} {G : Geometry} {S : Placement G} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fp64.Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (Why : Type)

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt Hd (Fin G.pins → F128) → List Limb)
  (gate : Ctx Stmt Hd (Fin G.pins → F128) →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd (Fin G.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt Hd (Fin G.pins → F128) → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd (Fin G.pins → F128) →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit Hd (Fin G.pins → F128))

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight :
      Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd
        (Fin G.pins → F128))

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt Hd
        (Fin G.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus Fp Fp64.Fq2 Stmt Wit
      Hd (Fin G.pins → F128))

local notation "𝒰" => upperDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
  (Profile.recovery [2, 3, 4, 5, 3] slackBits)

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

variable (DL : LayoutS.DataLayout S (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) words))
  (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO :
    RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type}

/-- **The assembled endpoint with proofs of work at the Recovery key, with the Pallas side
modelled and the round challenge of the Pallas gate read from 16 bytes.**
`recovery_key_pallas_rom_full_work_run_successOnly_finite_security` at
`RustDecoder.upperDecoder`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the stop
rules `stop₂`, `stop₃`. It is
`recovery_key_pallas_rom_full_work_rust_run_successOnly_finite_security` with one decoder for
the other. No hypothesis is about a reachable state, and none is on the shape of the queries:
the facts of the table model are theorems of the model of the Pallas side for the laws of any
decoder, so they hold for a challenge that takes `2 ^ 126` values as for one of 64 bytes.

Named assumptions, those of the statement at `rustDecoder`.

* The basis, the packing and numbers by reading: `D`, `hpk`, `hpacking`, `hend`, `Ft`.
* The field and the limbs of the relation: `hm`, `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`.
* The circuit and the relation: `hshape`, `hgates`, `hrel`, `hw`.
* The transcript, the header, the encodings and the size of a wide challenge: `hL`, `hN₁`,
  `hN₂`, `hN₃`, `hall`, `hq`, `hser`, `hserO`, `hk`, and the budgets `hpre`, `hpost`. `hN₁` is
  at the number of samples of this decoder.

The geometry `G`, the placement `S`, the data layout `DL`, the pivots, the header reading `R`,
the reading `fq2`, the layout `L` with its schedules, and `J₁`, `J₂`, `J₃` are parameters: no
hypothesis asks that a passing attempt exists for them, and no schedule is claimed to be that
of the Rust. It is not shown that `hgates` and `hrel` hold for a circuit of Hinoki.

The message of the prover is absorbed at the `coin` step here; the order of the Rust is in
`recovery_model_rom_atFirst_work_upper_run_successOnly_finite_security`, for a table model.
The differences from the Rust and the scope are those of
`recovery_pallas_rom_full_work_run_successOnly_finite_security` and of the module docstring of
`RecoveryRomFullWork.lean`; nothing is said about soundness. -/
theorem recovery_key_pallas_rom_full_work_upper_run_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (L : WorkChainLayout)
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
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (𝒰).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ 𝒰 Why (P := 𝒫) DL piv 𝒮 (Bridge.rows 𝒫 𝔅).committed
          ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies L.rules paths₁ paths₂ ser serO 𝒦
          (stage₁ G K₀ K₁ (R.nh + (𝒰).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ 𝒰 Why (P := 𝒫) DL piv 𝒮 (Bridge.rows 𝒫 𝔅).committed
            ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies (stage₁ G K₀ K₁ (R.nh + (𝒰).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        (loopState
          (prodLaw
            (prodLaw
              (tapes (𝒰).laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
              (uniform (S.PadIdx → F128)))
            (uniform (Fin (stage₁ G K₀ K₁ (R.nh + (𝒰).np) ++ stage₂ G K₀ ++
              stage₃ G K₀ K₁).length → Fin k → Block)))
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (𝒰).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ 𝒰 Why (P := 𝒫) DL piv ser serO (stage₁ G K₀ K₁ (R.nh + (𝒰).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices 𝒰 Why (P := 𝒫) DL
            (upperCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
              (Profile.recovery [2, 3, 4, 5, 3] slackBits)))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (𝒰).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  exact recovery_key_pallas_rom_full_work_run_successOnly_finite_security 𝒰 Why W words
    packingLog coord basis dual rho g data C slots limbs gate circuit gateWeight bindWeight DL
    piv paths₁ paths₂ ser serO (stage₁ G K₀ K₁ (R.nh + (𝒰).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
    L D hpk hpacking hend Ft hm hslot hpos hwidth hlen hlimb hshape hgates hrel hL
    (upperCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ _)
    (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (upperCode_squeezePos R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ _ hK₀)
    (rustDecoder_hall (Fp := Fp) (p := Profile.recovery [2, 3, 4, 5, 3] slackBits) R fq2 β k h₁ h₂
      K₀ K₁ hq₀ hq₁ hall) hq hser hserO
    (width_le G K₀ K₁ hk (NeZero.pos k) _) (length_stage₁ G K₀ K₁ _) rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c hpre
    hpost

end KeyUpper

end Recovery

/-! ## The stops of the step list, in closed form -/

namespace RustDecoder

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Recovery Checks Sampling

section Stops

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {header : Stmt → HC → Hd} {G : Geometry}
  {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

local notation "𝒰" => upperDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- **With the round challenge of the gate read from 16 bytes, the step list of one attempt of
the designed prover stops with probability at most `stepStopBound p`, for every profile.** It is
`rustDecoder_stepStop_prob_le` at `upperDecoder`, with the same bound: the number of sacrifices
with a Pallas challenge times `1 / 2 ^ 128 + 1 / 2 ^ 258`, plus the number of values of a
challenge of `F128` on which a step stops (`f128StopCount`: the sacrifices, and the nodes of
the point when the layers are checked at one point) times `1 / 2 ^ 128`. The Pallas term is for
a challenge of 64 bytes, which the sacrifices keep; a round of the gate has no stop rule.
Conditions: `Fp` has characteristic `q` and `q` elements, with `2 ^ 128 ≤ q ≤ 2 ^ 256`. This is
completeness of the retry policy of the designed prover. The bound on the whole attempt at this
decoder is `upperDecoder_key_attempt_fail_prob_le` (`KeyRomFirstUpperComplete.lean`). -/
theorem upperDecoder_stepStop_card_prob_le (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (𝒰).laws D (𝒰).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((𝒰).good (Why := Why) D) x ≤
      stepStopBound p := by
  refine (upperDecoder_stepStop_prob_le (Why := Why) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ D piv
    x).trans ?_
  rw [rustDecoder_f128Zero, rustDecoder_pallasZero]
  unfold stepStopBound
  gcongr
  exact castLaw_zero_le_of_card q hK hlo hhi

end Stops

end RustDecoder

end PQZcash.Hinoki.ZK

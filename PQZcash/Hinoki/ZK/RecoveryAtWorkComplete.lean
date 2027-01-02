module

public import PQZcash.Hinoki.ZK.RecoverySites
public import PQZcash.Hinoki.ZK.RecoveryRomWorkComplete
public import PQZcash.Hinoki.ZK.SearchTapeOverflow

@[expose] public section

/-!
# Recovery with the searches of the Rust: zero knowledge and completeness for one schedule

`RecoveryAtWork.lean` states the random-oracle endpoint with proofs of work at the opening of
Recovery for any layout of the searches. `RecoverySites.lean` defines the layout
`recoveryWorkChains`, whose searches are the 414 searches of a Recovery proof of the Rust.
This file states the endpoint at that layout and bounds the probability that an attempt
fails there. Every statement here holds for every head `head`, so in both orders of the
transcript ("Both orders of the transcript", `KeyOpeningRom.lean`).

## The parameters

Those of `RecoveryAtWork.lean`, and the layout
`recoveryWorkChains cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame`. The numbers of rounds of the
three stages that are not blocks of squeezes are `searchBlocks` of the schedules: the digest
and the root of every squeeze, and a block for the seed and for each answer of every search.
Their sum is `recoverySearchBlocks cap bb R₀.nh` (`recoveryWorkChains_searchBlocks_eq`).

* `cap` sets the caps of the model: `2 ^ bits * cap` answers at the 58 searches that have no
  cap in the Rust. The 356 searches of the compact proof have the cap `2 ^ 16` of the Rust.
* `bb i` is the number of bits of search `i` of the opening. It is of the policy of the
  opening and is not derived here.

## Results

Three statements are kept apart.

* Zero knowledge in the random-oracle model:
  `recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`, the
  endpoint of `RecoveryAtWork.lean` at this layout, with `hL` and `hN₁`, `hN₂`, `hN₃` proved.
* Completeness of one attempt, under `CoinFreeIndepPruned`, with the number
  `recoveryAttemptBound + 2 / 2 ^ 184 + 58 / 2 ^ cap`:
  * `recovery_sites_sim_attempt_fail_prob_le`: the attempt of the simulator `workSimView₃` on
    uniform randomness. No hypothesis on a relation.
* Completeness of the retry policy:
  `recovery_sites_pallas_rom_exhaustion_prob_le`, in the real game of the endpoint, for `c`
  attempts.

`recoveryAttemptBound ≤ 826 / 10 ^ 12` (`recoveryAttemptBound_le`). `Prune.CoinFreeIndepPruned`
is not proved: the module docstring of `RecoveryComplete.lean` says what is known.
`RecoveryAtWorkCompleteTier2.lean` has the same theorems with no hypothesis on the positions.

## What is not shown

* A bound for one hashed attempt without the distance of the endpoint added.
* That `bb` is the policy of Recovery, and that a prover with the caps of the model is the
  prover of the Rust: `RecoverySites.lean` lists the differences.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

/-! ## The blocks of the searches -/

section Caps

variable (cap : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- The blocks of a Recovery proof that are not blocks of squeezes. The digests and the roots
of the streams are `2 * n₀ + 1954`: two for each of the `n₀ + 937` squeezes and for the seed
of each of the 40 searches of the circuit transcript. The 414 searches have `1 + 2 ^ 16` for
each of the 356 searches of the compact proof, `1 + 2 ^ bb i * cap` for search `i` of the
opening, and `1 + 2 ^ 10 * cap` for each of the 40 searches of the circuit transcript. -/
def recoverySearchBlocks : ℕ :=
  2 * n₀ + 1954 + (356 * (1 + 2 ^ 16) +
    (((List.range 18).map fun i => 1 + 2 ^ bb i * cap).sum + 40 * (1 + 2 ^ 10 * cap)))

/-- The numbers of rounds of the three stages of `recoveryWorkChains` that are not blocks of
squeezes add up to `recoverySearchBlocks`. -/
theorem recoveryWorkChains_searchBlocks_eq :
    searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame).st₁.steps +
        (searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame).st₂.steps +
          searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame).st₃.steps) =
      recoverySearchBlocks cap bb n₀ :=
  recoveryWorkChains_searchBlocks cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame

variable {cap bb}

/-- A closed form above `recoverySearchBlocks`, for searches of the opening of at most `B`
bits and `cap ≤ C`. -/
theorem recoverySearchBlocks_le {B C : ℕ} (hbb : ∀ i, bb i ≤ B) (hcap : cap ≤ C) :
    recoverySearchBlocks cap bb n₀ ≤
      2 * n₀ + 1954 + (356 * (1 + 2 ^ 16) + (18 * (1 + 2 ^ B * C) + 40 * (1 + 2 ^ 10 * C))) := by
  have hs : ((List.range 18).map fun i => 1 + 2 ^ bb i * cap).sum ≤ 18 * (1 + 2 ^ B * C) := by
    have h := List.sum_le_length_nsmul ((List.range 18).map fun i => 1 + 2 ^ bb i * cap)
      (1 + 2 ^ B * C) (fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
        exact Nat.add_le_add_left
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (hbb i)) hcap) 1)
    simpa using h
  have hc : 40 * (1 + 2 ^ 10 * cap) ≤ 40 * (1 + 2 ^ 10 * C) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcap) 1)
  unfold recoverySearchBlocks
  omega

/-- **A stage of `recoveryWorkChains` has at most `2 ^ 64` blocks**, for searches of the
opening of at most 32 bits, `cap ≤ 2 ^ 16` and at most `2 ^ 32` header samples: the hypotheses
`hN₁`, `hN₂`, `hN₃` of the endpoint. -/
theorem recoveryWorkChains_size (hbb : ∀ i, bb i ≤ 32) (hcap : cap ≤ 2 ^ 16)
    (hn : n₀ ≤ 2 ^ 32) :
    n₀ + 772 + searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂
        frame).st₁.steps ≤ UInt64.size ∧
      66 + searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂
        frame).st₂.steps ≤ UInt64.size ∧
      140 + searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂
        frame).st₃.steps ≤ UInt64.size := by
  have he := recoveryWorkChains_searchBlocks_eq cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame
  have hle := recoverySearchBlocks_le n₀ hbb hcap
  have hu : UInt64.size = 18446744073709551616 := rfl
  norm_num at hle hn
  omega

end Caps

/-! ## One attempt of the simulator, and of the prover on ideal coins -/

section Sampled

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} {slackBits : ℕ}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2) (Why : Type)
  {P : Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fq2 Stmt
    (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128)}
  (D : LayoutS.DataLayout recoveryS
    (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) P.witnessWords))
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 17 + 2 ^ 16)) → List Digest)
  (ser serO :
    RoundMsg (Fin Geometry.recovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Src : Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fq2 Stmt
    (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128)}
  (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" => recoveryRustDecoder (Fp := Fp) R₀.withPoints fq2 64
  (Profile.recovery [2, 3, 4, 5, 3] slackBits)

local notation "𝔏" => recoveryWorkChains cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ Geometry.recovery 64

local notation "𝔚₃" => stage₃ Geometry.recovery 64 64

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

/-- **One attempt of the simulator with the searches of a Recovery proof returns no view with
probability at most `recoveryAttemptBound + 2 / 2 ^ 184 + 58 / 2 ^ cap`, under
`CoinFreeIndepPruned`.** The probability is over the uniform randomness of `workSimView₃`: that
of the simulator without searches, and three uniform tapes for the seeds and the answers of
the searches of `recoveryWorkChains`. This is the attempt of the simulated game of
`recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`.

`recoveryAttemptBound ≤ 826 / 10 ^ 12` bounds the simulator without searches
(`recovery_sampled_attempt_fail_prob_le`). `2 / 2 ^ 184` is for the cap `2 ^ 16` of the Rust
on the 356 searches of the compact proof, and `58 / 2 ^ cap` for the caps of the model on the
other 58 (`hinoki_overflow_prob_le`).

Conditional on `hindep`, which is not proved; on the base field, `hK`, `hlo`, `hhi`; and on
`hbb`, a search of the opening has at most 64 bits. No hypothesis on a relation or on the
reading `R₀`. This is completeness of an attempt of the designed prover with the caps of the
model, not hiding. -/
theorem recovery_sites_sim_attempt_fail_prob_le (x : Stmt) (hbb : ∀ i, bb i ≤ 64)
    (hindep : Prune.CoinFreeIndepPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
        (workSimView₃ (P := P) ℰ Why D recoveryPiv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps
          (𝔏).st₂.steps (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 64 17 16 64 64 recovery_queries₀_le
              recovery_queries₁_le (Profile.recovery [2, 3, 4, 5, 3] slackBits)))
          (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16) 𝔍₁ 𝔍₂ 𝔍₃
          x)).toOuterMeasure {none} ≤
      recoveryAttemptBound + (2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 58 * ((2 : ℝ≥0∞) ^ cap)⁻¹) := by
  obtain ⟨s₁, s₂, s₃⟩ := recovery_at_work_stage_sums (Fp := Fp) R₀ fq2 slackBits
  obtain ⟨c₁, c₂, c₃⟩ := recoveryWorkChains_coinCount cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame
  refine (recovery_work_sim_fail_prob_le (P := P) ℰ Why D recoveryPiv ser serO 𝔚₁ 𝔚₂ 𝔚₃
    (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps _ (stop₂ Geometry.recovery 17)
    (stop₃ Geometry.recovery 64 64 16) 𝔍₁ 𝔍₂ 𝔍₃ x (c₁.trans s₁.symm) (c₂.trans s₂.symm)
    (c₃.trans s₃.symm) le_rfl le_rfl le_rfl).trans (add_le_add ?_
      ((add_assoc _ _ _).symm.trans_le (hinoki_overflow_prob_le _ _ _ cap
        ((List.range 18).map bb) (by simp) (fun b hb => ?_)
        (recoveryWorkChains_sites cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame))))
  · rw [sqSimView₃_none_prob]
    exact recovery_sampled_attempt_fail_prob_le R₀ fq2 64 Why D x le_rfl hindep q hK hlo hhi
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact hbb i

end Sampled

/-! ## The Recovery key: zero knowledge and completeness for the same parameters -/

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

variable (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔏" => recoveryWorkChains cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ Geometry.recovery 64 64 (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ Geometry.recovery 64

local notation "𝔚₃" => stage₃ Geometry.recovery 64 64

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

/-- **Zero knowledge of the designed Recovery prover with retries, in the random-oracle model,
over the assembled hashed transcript with the 414 searches of a Recovery proof, at the Recovery
key and the opening of Recovery.**
`recovery_at_pallas_rom_full_work_plain_rust_run_successOnly_finite_security` at the layout
`recoveryWorkChains cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame` (`RecoverySites.lean`), with
`searchBlocks` of its schedules for the numbers of rounds of the stages that are not `coin`
rounds. The real game and the simulated game give every event probabilities that differ by
at most
`blake2sSaltSeedBound 17 16 c q₁ q₃ +
  blake2sOpenWorkBound 17 16 (R₀.nh + 772 + J₁) (66 + J₂) (140 + J₃) c q₁ q₃ 0`,
where `J₁ + J₂ + J₃ = recoverySearchBlocks cap bb R₀.nh`
(`recoveryWorkChains_searchBlocks_eq`).

The hypotheses `hL`, `hN₁`, `hN₂`, `hN₃` of that theorem are proved here
(`recoveryWorkChains_valid`, `recoveryWorkChains_size`) from:

* `hbb`, `hcap`, `hnh`: a search of the opening has at most 32 bits, `cap ≤ 2 ^ 16`, and the
  reading `R₀` has at most `2 ^ 32` header samples.
* `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`: the statement bytes, the head and the
  headers of the chains and a framed message are shorter than `2 ^ 64` bytes.

The other hypotheses are those of that theorem: `hall₀`, `hser`, `hserO`; the packing
`hwords`, `D`, `hpk`, `hpacking`, `hend`, `Ft`; the limbs `hm`, `hslot`, `hpos`, `hwidth`,
`hlen`, `hlimb`; the circuit `hshape`, `hgates`, `hrel`; the pair `hw`; the budgets `hpre`,
`hpost`. It is not shown that `hgates` and `hrel` hold for a circuit of Hinoki.

The schedule is that of the Rust up to the differences listed in the module docstring of
`RecoverySites.lean`: one sample of the Rust has no step, a message is absorbed after the
nonce of the search before it, 58 searches have a cap of the model, and the bits `bb` of the
searches of the opening are a parameter. The scope is that of the theorem it specializes: the
designed prover with the placement S, a success-only view of one published proof, a statement
fixed before the oracles are drawn, and classical random oracles. For these parameters an
attempt passes with probability near `1` for a large model cap `cap`, whose 58 searches add
`58 / 2 ^ cap`: `recovery_sites_pallas_rom_exhaustion_tier2_prob_le`
(`RecoveryAtWorkCompleteTier2.lean`) with no hypothesis on the positions, and
`recovery_sites_pallas_rom_exhaustion_prob_le` with a smaller number under
`CoinFreeIndepPruned`. -/
theorem recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} (hwords : words ≤ 29853)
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
    (hrel : Pallas.Relation 𝒫 𝔄 Satisfies)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hbb : ∀ i, bb i ≤ 32) (hcap : cap ≤ 2 ^ 16) (hnh : R₀.nh ≤ 2 ^ 32)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks 17)) (saltBlocks 17 + saltBlocks 16) (blake2sSaltExpand 17 16)
        (workProver₃ ℰ Why (P := 𝒫)
          (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
          (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies
          (𝔏).rules paths₁ paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps x w)
        (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
          (sqRules₃ ℰ Why (P := 𝒫)
            (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
            (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies 𝔚₁
            𝔚₂ 𝔚₃ x w (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16)) 𝔍₁ 𝔍₂
          𝔍₃) c
        ((prodLaw
            (tapes (ℰ).laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
            (uniform (recoveryS.PadIdx → F128))).map fun ω => ((ω, default), default, default))
        (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
          (romGood₃ 17 16)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ ((𝔏).rules.layout 17 16) paths₁ paths₂) c
        (workSimView₃ ℰ Why (P := 𝒫)
          (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv ser
          serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
          (wideSlices ℰ Why (P := 𝒫)
            (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits))
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 64 17 16 64 64 recovery_queries₀_le
              recovery_queries₁_le (Profile.recovery [2, 3, 4, 5, 3] slackBits)))
          (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16) 𝔍₁ 𝔍₂ 𝔍₃ x) pre post)
      (blake2sSaltSeedBound 17 16 c q₁ q₃ +
          blake2sOpenWorkBound 17 16 (R₀.nh + 772 + 𝔍₁) (66 + 𝔍₂) (140 + 𝔍₃) c q₁ q₃ 0) := by
  obtain ⟨n₁, n₂, n₃⟩ := recoveryWorkChains_size R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hbb hcap hnh
  exact recovery_at_pallas_rom_full_work_plain_rust_run_successOnly_finite_security R₀ fq2 Why W
    words packingLog coord basis dual rho g data C slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO 𝔏 hwords D hpk hpacking hend Ft hm hslot hpos hwidth hlen hlimb
    hshape hgates hrel
    (recoveryWorkChains_valid cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame
      (fun i => lt_of_le_of_lt (hbb i) (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe)
    hall₀ hser hserO 𝔍₁ 𝔍₂ 𝔍₃ n₁ n₂ n₃ hw c hpre hpost

/-- **Completeness of the retry policy of the hashed prover with the searches of a Recovery
proof, at the Recovery key and the opening of Recovery, in the random-oracle model.** In the
real game of
`recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`, the hashed
prover `workProver₃` with `c` attempts gives the observer no proof with probability at most
`(recoveryAttemptBound + 2 / 2 ^ 184 + 58 / 2 ^ cap) ^ c +
  (blake2sSaltSeedBound + blake2sOpenWorkBound)`.
The observer makes at most `q₁` queries before the proof and none after it: it reports whether
it got a proof. The first term is the probability that `c` attempts of the simulator fail
(`recovery_sites_sim_attempt_fail_prob_le`), with `recoveryAttemptBound ≤ 826 / 10 ^ 12`. The
second is the distance of the zero-knowledge endpoint and is not shown to be needed.

Conditional on `hindep`, which is not proved; on the base field, `hK`, `hlo`, `hhi`; and on
the hypotheses of the zero-knowledge endpoint. So the completeness bound and the
zero-knowledge endpoint hold for one and the same parameters, under `CoinFreeIndepPruned`.
This is completeness of the retry policy of the designed prover with the caps of the model on
the searches. It is not hiding, and not a statement about the Rust at the pinned revision. -/
theorem recovery_sites_pallas_rom_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (hwords : words ≤ 29853)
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
    (hrel : Pallas.Relation 𝒫 𝔄 Satisfies)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hbb : ∀ i, bb i ≤ 32) (hcap : cap ≤ 2 ^ 16) (hnh : R₀.nh ≤ 2 ^ 32)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (hindep : Prune.CoinFreeIndepPruned Novel.beta128 recoveryS (2 ^ 17) (2 ^ 16) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (c : ℕ) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) :
    (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks 17)) (saltBlocks 17 + saltBlocks 16) (blake2sSaltExpand 17 16)
        (workProver₃ ℰ Why (P := 𝒫)
          (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
          (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies
          (𝔏).rules paths₁ paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps x w)
        (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
          (sqRules₃ ℰ Why (P := 𝒫)
            (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv 𝒮
            (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies 𝔚₁
            𝔚₂ 𝔚₃ x w (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16)) 𝔍₁ 𝔍₂
          𝔍₃) c
        ((prodLaw
            (tapes (ℰ).laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
            (uniform (recoveryS.PadIdx → F128))).map fun ω => ((ω, default), default, default))
        (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
          (romGood₃ 17 16)) pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (recoveryAttemptBound + (2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 58 * ((2 : ℝ≥0∞) ^ cap)⁻¹)) ^ c +
        (blake2sSaltSeedBound 17 16 c q₁ (fun _ => 0) +
          blake2sOpenWorkBound 17 16 (R₀.nh + 772 + 𝔍₁) (66 + 𝔍₂) (140 + 𝔍₃) c q₁ (fun _ => 0)
            0) := by
  have hzk := recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security
    R₀ fq2 Why W words
    packingLog coord basis dual rho g data C slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO cap bb stmt head hdr hdrO₁ hdrO₂ frame hwords D hpk hpacking hend Ft hm
    hslot hpos hwidth hlen hlimb hshape hgates hrel hall₀ hser hserO hbb hcap hnh hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw c (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
  refine (exhaust_prob_le_of_eventClose _ c _ pre hzk).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  exact recovery_sites_sim_attempt_fail_prob_le R₀ fq2 Why _ ser serO cap bb stmt head hdr hdrO₁
    hdrO₂ frame x (fun i => (hbb i).trans (by norm_num)) hindep q hK hlo hhi

end KeySampled

end Recovery

end PQZcash.Hinoki.ZK

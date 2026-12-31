module

public import PQZcash.Hinoki.ZK.RecoveryAtWorkBound
public import PQZcash.Hinoki.ZK.GateData
public import PQZcash.Hinoki.ZK.RecoveryPolicyBits

@[expose] public section

/-!
# Zero knowledge of the designed Recovery prover: the statement to start from

`Recovery.recovery_final_rom_successOnly_finite_security` is the random-oracle zero-knowledge
theorem of this development for the Recovery proof, with every parameter that can be fixed
fixed. A reader should start at its docstring. This file adds no argument: it composes
theorems of other files and evaluates numbers.

## What is composed

* `recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`
  (`RecoveryAtWorkComplete.lean`): the endpoint at the opening of Recovery with the schedule
  `recoveryWorkChains` of the 414 searches of a Recovery proof.
* `recovery_key_gateRel_of_data` (`GateData.lean`): the hypothesis `hgates` of that endpoint,
  which quantifies over every context and every list of draws, from `hread` and `hcirc`, which
  mention no draw.
* `recovery_key_relation_iff_data` (here): the hypothesis `hrel : Pallas.Relation` of that
  endpoint, which is stated on the slot values in the committed words, as a statement on the
  slot values in the bits of the witness.
* `recoveryBits` (`RecoveryPolicyBits.lean`): the bits of the 18 searches of the opening, by
  the formulas of the policy of the Rust.
* The cap `128` of the model on the 58 searches that have no cap in the Rust.
* `recovery_sites_error_bound_le` (`RecoveryAtWorkBound.lean`): the distance in closed form.

Both trees of the games here have salts, as at the revisions `aebabca8` and `8fd5d966` where the
geometry of `2 ^ 15` words is read. The statements at the five production keys, on the format of
`18b3a519` where the first tree has no salts, are in `KeyProfilesRom.lean`; this file stays as
the statement at the geometry of `2 ^ 15` words, which those revisions alone have.

## Results

* `finalRealGame`, `finalSimGame`: the two games, as definitions.
* `recoveryWorkBlocks_final`, `recoveryBlocks_final`: the searches of an attempt consume at
  most `193462686` blocks, and an attempt `3 * n₀ + 193465618` with the digest and the root of
  each squeeze.
* `recovery_key_relation_iff_data`: `Pallas.Relation` at the key on the bits of the witness.
* `recovery_final_rom_successOnly_finite_security`: the two games are within
  `c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`, for `c` attempts, `T = 3 * n₀ + 193465618` blocks in an
  attempt and `X = Q₁ + Q₃ + c * (T + 2 ^ 19)` entries of an oracle.
* `recovery_final_error_bound_le`: this is at most `1 / 2 ^ 150` for `c ≤ 2 ^ 10` attempts,
  budgets of `2 ^ 64` queries and `n₀ ≤ 2 ^ 16` header samples.
* `recovery_final_rom_numeric_successOnly_finite_security`: the theorem with that number.

The public check of the prover is `Decoder.good`: the pruned check `Prune.goodCheckPruned` and
the reject of a zero fold challenge or batching scalar of the opening.

Completeness is separate: `recovery_final_rom_exhaustion_tier2_numeral_prob_le`
(`RecoveryFinalCompleteTier2.lean`) bounds the probability that the real game publishes
nothing, with no mathematical hypothesis: at most `7 / 10 ^ 4` per attempt. The sharper
`recovery_final_rom_exhaustion_prob_le` (`RecoveryFinalComplete.lean`), about
`8.3 / 10 ^ 10` per attempt, rests on `Prune.CoinFreeIndepPruned`, which is not proved.
`RecoveryAtInstance.lean` has an artificial instance of all the hypotheses of the theorem
with the number.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

/-! ## The blocks of an attempt -/

/-- **The searches of a Recovery proof consume at most `193462686` blocks** at the cap `128`
and the bits `recoveryBits`: `356 * (1 + 2 ^ 16)` for the compact proof, `164888594` for the
18 searches of the opening and `40 * (1 + 2 ^ 10 * 128)` for the circuit transcript. -/
theorem recoveryWorkBlocks_final :
    356 * (1 + 2 ^ 16) + (((List.range 18).map fun i => 1 + 2 ^ recoveryBits i * 128).sum +
      40 * (1 + 2 ^ 10 * 128)) = 193462686 := by
  decide +kernel

/-- **The blocks of a Recovery proof that are not blocks of squeezes are at most
`2 * n₀ + 193464640`** at the cap `128` and the bits `recoveryBits`: the `2 * n₀ + 1954`
digests and roots of the streams, and the blocks of the searches. -/
theorem recoverySearchBlocks_final (n₀ : ℕ) :
    recoverySearchBlocks 128 recoveryBits n₀ = 2 * n₀ + 193464640 :=
  (congrArg (2 * n₀ + 1954 + ·) recoveryWorkBlocks_final).trans
    (Nat.add_assoc (2 * n₀) 1954 193462686)

/-- An attempt reads `3 * n₀ + 193465618` blocks: the blocks of its `n₀ + 978` rounds of
squeezes, the digests and the roots of the streams, and the blocks of the searches. -/
theorem recoveryBlocks_final (n₀ : ℕ) :
    n₀ + 978 + recoverySearchBlocks 128 recoveryBits n₀ = 3 * n₀ + 193465618 := by
  have h := recoverySearchBlocks_final n₀
  omega

/-- `recovery_sites_error_bound_le` with the number of blocks of an attempt named `T`. The
equation `hT` is a hypothesis so that no step of a proof compares two closed numbers. -/
theorem recovery_sites_error_bound_of_eq {cap : ℕ} {bb : ℕ → ℕ} {n₀ T : ℕ}
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    (hT : n₀ + 978 + recoverySearchBlocks cap bb n₀ = T) {c Q₁ Q₃ : ℕ} (q₁ q₃ : Blake2sOracle → ℕ)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hq₃ : ∀ j, q₃ j ≤ Q₃) (hX : Q₁ + Q₃ + c * (T + 2 ^ 19) ≤ 2 ^ 238) :
    blake2sSaltSeedBound 17 16 c q₁ q₃ +
        blake2sOpenWorkBound 17 16
          (n₀ + 772 + searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂
            frame).st₁.steps)
          (66 + searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁ hdrO₂
          frame).st₂.steps) (140 + searchBlocks (recoveryWorkChains cap bb n₀ stmt head hdr hdrO₁
            hdrO₂ frame).st₃.steps) c q₁ q₃ 0 ≤
      ((c * (Q₁ + Q₃ + c * (T + 2 ^ 19)) * (2 ^ 21 + 8 * T) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  subst hT
  exact recovery_sites_error_bound_le cap bb n₀ stmt head hdr hdrO₁ hdrO₂ frame c Q₁ Q₃ q₁ q₃ hq₁
    hq₃ hX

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

variable (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔏" => recoveryWorkChains 128 recoveryBits R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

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

/-! ## The two games -/

/-- The real game of the final corollary. The observer `pre` asks the random oracles of the
BLAKE2s suite (`Blake2s.lean`): the transcript, the tree nodes, the salted leaves and the stream
of the salts. Then the hashed prover `workProver₃`
runs at most `c` attempts on the statement `x` and the witness `w`. An attempt draws the
prover's own randomness (the draws of the step list and uniform pads) and two seeds for the
salts of the two trees, computes its challenges, its searches and its positions by hash calls
in the format of the layout `recoveryWorkChains 128 recoveryBits`, and passes when no step
stops it and the public check `workGood` holds. The observer `post` receives the proof of the
first attempt that passed, or `none`, and asks the oracles again. The game is
`fsOpenSeededGame` at the parameters of the Recovery opening: `Geometry.recovery`, the
placement `recoveryS`, the data layout `recoveryLayout`, the pivots `recoveryPiv`, trees of
`2 ^ 17` and `2 ^ 16` columns, and the header reading `R₀.withPoints`. -/
noncomputable def finalRealGame (Satisfies : Stmt → Wit → Prop) (hwords : words ≤ 29853)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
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
      (romGood₃ 17 16)) pre post

/-- The simulated game of the final corollary. It is the real game with the prover replaced
by the simulator `workSimView₃`: a function of the statement `x` and of uniform randomness
that returns a view or `none`. The game `fsOpenRunGame` runs it at most `c` times, programs
the oracles with the first view it returns, and hands the proof of that view to the observer.
Neither the witness nor the relation `Satisfies` is an argument of this definition. -/
noncomputable def finalSimGame (hwords : words ≤ 29853) (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  fsOpenRunGame (blake2sLayoutFormat₃ ((𝔏).rules.layout 17 16) paths₁ paths₂) c
    (workSimView₃ ℰ Why (P := 𝒫)
      (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv ser
      serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (wideSlices ℰ Why (P := 𝒫)
        (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits))
        (rustCode_reads R₀.withPoints fq2 Novel.beta128 64 17 16 64 64 recovery_queries₀_le
          recovery_queries₁_le (Profile.recovery [2, 3, 4, 5, 3] slackBits)))
      (stop₂ Geometry.recovery 17) (stop₃ Geometry.recovery 64 64 16) 𝔍₁ 𝔍₂ 𝔍₃ x) pre post

/-! ## The relation of the Pallas side, on the bits of the witness -/

omit [Fintype Fp] in
/-- **`Pallas.Relation` at the Recovery key is a statement about the bits of the witness.**
`Pallas.Relation` is stated on the slot values that the model reads from the committed words.
For the prover built at `recoveryAddresses W`, whose limbs lie in the 44 data columns
(`hlimb`) before the first pad (`Ft`), these are the slot values read from the bits `data x w`
of the witness: `slotVal 20 (data x w) (limbs cx) s`, the integer of the limbs of 20 bits of
slot `s`. So the relation says: for a satisfying pair and every equation point `e`, the gate
at `e`, summed over the cube of its 15 rounds on these slot values, is minus its constant
minus its linear part. The right side mentions no committed word, no pad and no draw. -/
theorem recovery_key_relation_iff_data {Satisfies : Stmt → Wit → Prop}
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ 128)
    (hend : (recoveryAddresses W).endBit ≤ words * 2 ^ packingLog)
    (Ft : (recoveryAddresses W).Fits (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 44 * 2 ^ 16) :
    Pallas.Relation 𝒫 𝔄 Satisfies ↔
      ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
          (Fin Geometry.recovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
        ∀ e : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp,
          gateSum [2, 3, 4, 5, 3] 15
              ((gate cx e).table slots fun s =>
                (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp)) =
            -(gate cx e).constant -
              (gate cx e).linear slots fun s =>
                (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp) := by
  have hv : ∀ cx w, (𝔄).values 𝒫 cx w =
      fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp) := fun cx w =>
    funext fun s => Pallas.values_of_packed (P := 𝒫) (A := 𝔄) (Ad := recoveryAddresses W)
      (data := data)
      ((recoveryAddresses W).pallas_packed 𝒫 D rfl hpk hend fq2Quadratic 44 data C 20 13 slots
        limbs gate) (fun cx l hl => (hlimb cx l hl).trans Ft.data_le) cx w s
  refine forall_congr' fun cx => forall_congr' fun w => imp_congr_right fun _ =>
    forall_congr' fun e => ?_
  rw [hv cx w]
  rfl

/-! ## The final corollary -/

/-- **Zero knowledge of the designed Recovery prover in the random-oracle model, with every
parameter of the opening, of the schedule of the searches and of the distance fixed.** Let
`x`, `w` satisfy the relation. An observer who asks the random oracles, then receives one
proof of the designed prover for `x`, `w` (or the fact that all `c` attempts failed), then
asks again, sees the same thing, up to the distance below, as an observer who receives a proof
made by a simulator that reads `x` and not `w`. In symbols: `finalRealGame` and `finalSimGame`
give every event probabilities that differ by at most
`c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`, with `T = 3 * R₀.nh + 193465618` and
`X = Q₁ + Q₃ + c * (T + 2 ^ 19)`.
`recovery_final_rom_numeric_successOnly_finite_security` has the number: at most `1 / 2 ^ 150`
for `c ≤ 2 ^ 10`, `Q₁ = Q₃ = 2 ^ 64` and `R₀.nh ≤ 2 ^ 16`.

Three facts about the compiled relation of Recovery are hypotheses and are proved for no
circuit of Hinoki: `hread`, `hcirc` and `hrel` below.

## The numbers of the distance

* `c` is the cap on the attempts of the prover. `Q₁` and `Q₃` bound the queries that the
  observer makes to each oracle before and after the proof.
* `T` is the number of blocks that one attempt reads from the transcript oracle at most.
  `R₀.nh + 772`, `66` and `140` are blocks of streams in its three stages
  (`recovery_at_work_stage_sums`), `R₀.nh + 978` in all. `2 * R₀.nh + 1954` are the digest and
  the root of each of the `R₀.nh + 937` squeezes and of the seed of each of the 40 searches of
  the circuit transcript (`recoveryWorkChains_leadBlocks`). At most `193462686` are blocks of
  the 414 searches (`recoveryWorkBlocks_final`).
* `X` bounds the entries that the observer and `c` attempts add to one oracle.
* The term `8 * c * X * T / 2 ^ 256` counts every block of an attempt as a possible seed of a
  search against every query. It is the largest term, and it is not tight.

## Scope

* The prover is the designed one: pads placed by the placement `recoveryS`, the pruned public
  check `Prune.goodCheckPruned` on the challenges, rejection of an attempt on a zero
  challenge, and at most `c` attempts. It is not the prover of the Rust at the pinned
  revision `aebabca8`, which mixes its pads from a seed.
* The view is success-only: one published proof, or `none`. The number of attempts and the
  failed attempts are not an output of either game.
* The statement is not adaptive: `x` and `w` are fixed before the oracles are drawn.
* One proof is published. Nothing is said about many proofs under one set of oracles.
* The random oracles are classical, and the observer is bounded in its queries only.
* Revisions. The statement is about a composite of three readings of the Rust, and no
  revision of the Rust has all of them. The step list, the profile, the geometry of `2 ^ 15`
  words, the 414 sites, `recoveryBits` and the bound `29853` of `hwords` are read at
  `aebabca8`. The hash suite is that of `8fd5d966`. The reject of a zero coin and the public
  check are those of a local branch of the Rust, not published. At `8fd5d966` no production
  key has the geometry of `2 ^ 15` words or satisfies `hwords` (`notes/rust-change.md`, C3;
  `notes/rust-drift.md`, section 2).
* Both trees have salts here, as at `aebabca8` and `8fd5d966`. The Rust at `18b3a519` hashes the
  columns of the first tree without salts; the statements at the five production keys on that
  format are `Recovery.<key>_profile_rom_finite_security` (`KeyProfilesRom.lean`). This theorem
  stays because the geometry of `2 ^ 15` words exists only at the revisions with two salted
  trees.

## Hypotheses

No hypothesis is about a reachable state of the prover or on the shape of the queries.

Readings of the Rust, which no theorem ties to the Rust.

* The header: `R₀` reads the header of a proof from `R₀.nh` blocks, and `hall₀` says every
  header is read from some blocks. The two binding points are added by `R₀.withPoints`.
  `hnh`: at most `2 ^ 32` header samples. The reading `fq2` of a challenge of the quadratic
  extension from one block is an argument with no hypothesis.
* The encodings: the statement bytes `stmt`, the head `head` that the witness-binding chain and
  the opening chain absorb before the root (`[]` for the order of upstream `main`), the headers
  `hdr`, `hdrO₁`, `hdrO₂` of the chains, the framing `frame` and the encodings `ser`, `serO` of
  a message are arguments. `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`, `hser`,
  `hserO` say each is shorter than `2 ^ 64` bytes.
* Numbers of the Recovery key: `hwords`, at most `29853` witness words; `hpk`, a word packs
  `2 ^ packingLog ≤ 128` bits; `hpacking`, `packingLog ≤ 22`; `hend`, the pads end inside the
  committed words; `Ft`, the 44 data columns end before the first pad and the pads end inside
  the table; `D`, the basis of the packing is trace-dual; `hm`, the modulus of the base field
  is at most `2 ^ 256`.

Facts about the compiled circuit of Recovery. The compiled relation is not defined in this
development, so these are assumed of the arguments `circuit`, `limbs`, `gate` and `data`.

* `hshape`: the binary circuit of every context is well formed.
* `hread`: no form of the binary circuit reads a bit from the first pad on.
* `hcirc`: for a satisfying pair the binary circuit of every context of `x` holds on the
  bits `data x w` of the witness.
* `hrel`: for a satisfying pair and every equation point `e`, the gate of the Pallas side at
  `e`, summed over its `2 ^ 15` entries on the slot values of the witness (for each of the
  five groups, the sum of the products of its factor tables), is minus its constant minus its
  linear part. A slot value is the integer of the limbs of 20 bits of the slot in the bits
  `data x w`, as an element of the base field. For Hinoki the gate at `e` is the batch of the
  equations of the relation with the weights of `e`, so `hrel` would follow from each
  equation holding on the slot values; the module docstring of `PallasRecovery.lean` has the
  lines of the Rust. That is not proved, and `hrel` is reduced no further than this.
* `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`: every limb names a slot, stays inside the 25
  column sums with its 13 digits, has at most 20 bits, lies in the 44 data columns, and the
  number of limbs times `(2 ^ 20 - 1) ^ 2` is below `2 ^ 58`.

`hread` and `hcirc` give the hypothesis `hgates` of the theorems this one composes
(`recovery_key_gateRel_of_data`), and `hrel` gives their `Pallas.Relation`
(`recovery_key_relation_iff_data`). Neither mentions a draw, a pad or a committed word.

The witness: `hw`, the pair satisfies the relation.

The observer: `hpre`, `hpost`, `hq₁`, `hq₃`, its two phases ask each oracle at most `Q₁` and
`Q₃` times; `hX`, `X ≤ 2 ^ 238`.

## What still differs from the transcript of the Rust, or is by reading

The module docstring of `RecoverySites.lean` and the docstring of
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security` have the lines of
the Rust for the items on the schedule and on the transcript.

* The schedule is a reading. `recoveryWorkChains` places the 414 searches of a Recovery proof
  among the squeezes by a table read off the Rust, and no theorem compares the table with the
  Rust. One sample of 32 bytes of the Rust has no step: the context of the ring-switch chain
  is read from the block of the squeeze before it. A message is absorbed after the nonce of
  the search before it, where the Rust absorbs it before that search. The message of the
  model at the round of the second block of a Pallas challenge is not hashed. A rejection loop
  of the step list is a round of a fixed number of squeezes.
* The decoder is a reading. How the coins of a step are computed from its samples
  (`recoveryRustDecoder`) is a definition of the model. That they are the challenges of the
  Rust is not a statement of this development.
* The public check and the pivots are of the model only. The check `Decoder.good` is the
  pruned check `Prune.goodCheckPruned` with the reject of a zero coin. The pruned check is the
  test of the public predicate `Prune.GoodSPruned`, in which the singles of level 1 whose
  value functional is an opened column of level 1 are not tested. The Rust at the pinned
  revision `aebabca8` has no such check and no pin solve, and makes one attempt. A local branch
  of the Rust, not published, has the check (`pcs/beep/public_check.rs`), run by the prover only
  and for keys with the placement S, and a test of equal binding points in place of the pin
  solve (`notes/rust-placement-s.md`, sections 4 and 9). The model still has no statement
  about a verifier.
* The reject of a zero coin (hypothesis H0 of `notes/coverage.md`). The model rejects an attempt
  in which a fold challenge or a batching scalar of the opening is zero (`CompactS.zeroBad`,
  `LayoutS.H0`): `94` coins at Recovery, `7` fold challenges and `87` batching scalars
  (`GoodProb.recovery_h0Count`). The DEEP points, the binding points and the positions are not
  tested. A local branch of the Rust, not published, rejects the same coins, in its prover and
  in its verifier (`Transcript::coins`, `pcs/beep/mod.rs`), so the model and that branch agree
  on which coins are rejected. The two pinned revisions reject fewer: `aebabca8` only a zero
  first fold challenge (`pcs/beep/mod.rs:839-841`), and `a71b2fe4` a zero among the four fold
  challenges of level 0 (`:1446`). This is a reading: no theorem compares
  `zeroBad` with the Rust, and the development has no statement about the decision of a
  verifier.
* The profile. `Profile.recovery [2, 3, 4, 5, 3]` has the counts of the pinned key read off a
  fixture. The split of the 17 terminal factors into the 5 groups `[2, 3, 4, 5, 3]` is a
  guess, and the column width `columnBits = 58` is inferred from the fixture and not computed
  from the key (`Prefix.lean`, at `Profile.recovery` and at the counts of Recovery).
* Caps. The 18 searches of the opening stop here after `2 ^ bits * 128` nonces and the 40
  searches of the circuit transcript after `2 ^ 10 * 128`; the Rust has no cap on these 58
  below the `2 ^ 64` nonces of a `u64`, where it panics.
  Each loop of the positions stops after `64` squeezes; the loop of the Rust has no cap. An
  attempt of the model fails at a cap. The cap `2 ^ 16` of the other 356 searches is that of
  the Rust with compact work.
* The bits of the 18 searches of the opening are `recoveryBits`, the values of the formulas of the
  policy. The formulas are a transcription.
* The binding points are two header samples of the first chain of the model, after the
  `R₀.nh` samples of the header reading. In the Rust they are the only samples of a separate
  transcript with the domain `"Halo2 BEEP witness binding v1"`, which absorbs the root, the
  frame, the number of words and a seed (`pcs/beep/mod.rs:243-254`; in the precomputed order,
  proposed on a local branch of the Rust, the items that the key fixes come before the root),
  and which the Rust runs a second time inside the opening. The points are uniform in both; the
  input of the hash is not the same.
* An attempt draws both seeds of the salts at its start. The Rust draws the second at the
  second commitment.
* The stop of an attempt is a flag of the message of the prover of the model, and it is not
  shown to be a function of the transcript. The pads and the draws of the prover are exactly
  uniform, with no error of a derivation from a seed.
* The hash. The oracles are those of the BLAKE2s suite that the Rust calls at `8fd5d966`
  (`suite.rs`, `transcript/mod.rs`, `pcs/commitment.rs`): labelled digests under the
  personalization `HinokiS1` with the labels of the Rust for the transcripts and the two work
  hashes, the tree hashes under `HinokiN1` and `HinokiA1`, and the keyed stream
  `Hinoki/S1/row-salts` of the salts, all of 32 bytes. `blake2sCall_injective` (`Blake2s.lean`)
  proves that different queries are different calls. A sample is the squeeze of the Rust
  (`suite::expand`, `Transcript.squeeze`): the digest of the transcript, the root of a stream
  on the digest, and the blocks of the stream on the root, each a query of the transcript
  oracle that the observer can ask. A Pallas challenge is one sample of 64 bytes: one digest,
  one root and two blocks, absorbed once. The seed of a search is 32 bytes as in the Rust: the
  digest of the transcript, or a sample of 32 bytes in the circuit transcript. Four things
  are idealized. BLAKE2s under different personalizations, keys or tree parameters is taken
  to be independent random functions, and its compression function is not modelled. A block
  of the stream of the salts is a random function of the seed and the index; the Rust derives
  it from a root that is a keyed hash of the label (`Blake2s.lean` says what an observer of
  the Rust can do with that root). The weights of the cell bindings are the argument
  `bindWeight`, a free function that asks no oracle. In the Rust they are
  `suite::weights(seed)` on a public sample of the circuit transcript: a keyed root, and then
  the block function that every squeeze uses. So an observer of the Rust can compute the
  weights again from the functions of the streams, and the observer of the model cannot: its
  queries at those points return values unrelated to `bindWeight`. No term of the distance
  charges this, and no theorem here shows that it costs nothing. And the caps above.

## What is not shown

* Completeness. This theorem holds also for parameters on which no attempt passes.
  Completeness is separate: `recovery_final_rom_exhaustion_tier2_numeral_prob_le`
  (`RecoveryFinalCompleteTier2.lean`) bounds the probability that the real game publishes
  nothing, with no mathematical hypothesis: at most `7 / 10 ^ 4` per attempt.
  `recovery_final_rom_exhaustion_prob_le` (`RecoveryFinalComplete.lean`) is sharper, about
  `8.3 / 10 ^ 10` per attempt, and rests on `Prune.CoinFreeIndepPruned`, which is not proved.
* The facts about the compiled circuit above: `hread`, `hcirc`, `hrel`, `hshape` and the
  limbs.
* An adaptive statement, many proofs, a quantum observer, and the prover of the Rust. -/
theorem recovery_final_rom_successOnly_finite_security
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
    (hread : ∀ cx, (circuit cx).Below (recoveryAddresses W).firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ (Profile.recovery [2, 3, 4, 5, 3] slackBits).logBits)
          (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hnh : R₀.nh ≤ 2 ^ 32)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hq₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (3 * R₀.nh + 193465618 + 2 ^ 19) ≤ 2 ^ 238) :
    EventClose
      (finalRealGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies hwords x w c pre post)
      (finalSimGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        hwords x c pre post)
      (((c * (Q₁ + Q₃ + c * (3 * R₀.nh + 193465618 + 2 ^ 19)) *
        (2 ^ 21 + 8 * (3 * R₀.nh + 193465618)) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hb := recovery_sites_error_bound_of_eq stmt head hdr hdrO₁ hdrO₂ frame
    (recoveryBlocks_final R₀.nh) q₁ q₃ hq₁ hq₃ hX
  exact (recovery_sites_pallas_rom_full_work_plain_rust_run_successOnly_finite_security R₀ fq2
    Why W words packingLog coord basis dual rho g data C slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO 128 recoveryBits stmt head hdr hdrO₁ hdrO₂ frame hwords D hpk
    hpacking hend Ft hm hslot hpos hwidth hlen hlimb hshape
    (recovery_key_gateRel_of_data (G := Geometry.recovery) W words packingLog coord basis dual
      rho g data C slots limbs gate circuit gateWeight bindWeight D hpk hend hread hcirc)
    ((recovery_key_relation_iff_data W words packingLog coord basis dual rho g data C slots
      limbs gate circuit gateWeight bindWeight D hpk hend Ft hlimb).mpr hrel)
    hall₀ hser hserO (fun i => (recoveryBits_le i).trans (by norm_num)) (by norm_num) hnh
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw c hpre hpost).mono hb

/-! ## The number -/

/-- **The distance of the final corollary is at most `1 / 2 ^ 150` for at most `2 ^ 10`
attempts and `2 ^ 64` queries.** With at most `2 ^ 16` header samples an attempt reads
`T ≤ 193662226` blocks, about `2 ^ 27.5`, and
`c * X * (2 ^ 21 + 8 * T) ≤ 2 ^ 10 * (2 ^ 65 + 2 ^ 38) * 2 ^ 31 ≤ 2 ^ 106`. The number is a
bound that is proved, not the distance of the two games. -/
theorem recovery_final_error_bound_le {n₀ c : ℕ} (hn : n₀ ≤ 2 ^ 16) (hc : c ≤ 2 ^ 10) :
    (((c * (2 ^ 64 + 2 ^ 64 + c * (3 * n₀ + 193465618 + 2 ^ 19)) *
      (2 ^ 21 + 8 * (3 * n₀ + 193465618)) : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤ 1 / 2 ^ 150 := by
  have hT : 3 * n₀ + 193465618 ≤ 193662226 := by
    norm_num at hn
    linarith
  have hX : 2 ^ 64 + 2 ^ 64 + c * (3 * n₀ + 193465618 + 2 ^ 19) ≤
      2 ^ 64 + 2 ^ 64 + 2 ^ 10 * (193662226 + 2 ^ 19) :=
    Nat.add_le_add_left (Nat.mul_le_mul hc (Nat.add_le_add_right hT _)) _
  have hmul : c * (2 ^ 64 + 2 ^ 64 + c * (3 * n₀ + 193465618 + 2 ^ 19)) *
      (2 ^ 21 + 8 * (3 * n₀ + 193465618)) ≤ 2 ^ 106 :=
    calc c * (2 ^ 64 + 2 ^ 64 + c * (3 * n₀ + 193465618 + 2 ^ 19)) *
          (2 ^ 21 + 8 * (3 * n₀ + 193465618)) ≤
          2 ^ 10 * (2 ^ 64 + 2 ^ 64 + 2 ^ 10 * (193662226 + 2 ^ 19)) *
            (2 ^ 21 + 8 * 193662226) :=
          Nat.mul_le_mul (Nat.mul_le_mul hc hX)
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ hT) _)
      _ ≤ 2 ^ 106 := by norm_num
  have h0 : ((2 : ℝ≥0∞) ^ 106) ≠ 0 := by positivity
  have ht : ((2 : ℝ≥0∞) ^ 106) ≠ ⊤ := by finiteness
  calc ((c * (2 ^ 64 + 2 ^ 64 + c * (3 * n₀ + 193465618 + 2 ^ 19)) *
          (2 ^ 21 + 8 * (3 * n₀ + 193465618)) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
        ((2 ^ 106 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by gcongr
    _ = 2 ^ 106 * 1 / (2 ^ 106 * 2 ^ 150) := by
      rw [← pow_add, mul_one]
      norm_num
    _ = 1 / 2 ^ 150 := ENNReal.mul_div_mul_left _ _ h0 ht

/-- **The final corollary with its number: the real game and the simulated game of the
designed Recovery prover are within `1 / 2 ^ 150`, for at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64` times
after it.** `recovery_final_rom_successOnly_finite_security` with its distance evaluated by
`recovery_final_error_bound_le`. Both trees have salts, as at the revisions where the geometry
of `2 ^ 15` words is read; the module docstring says why it stays.

The hypotheses, the scope, the differences from the transcript of the Rust and what is not shown are
those of that theorem, with `hnh` in the stronger form `R₀.nh ≤ 2 ^ 16`, with `hc`, and with the
budgets `hq₁`, `hq₃` at `2 ^ 64`. The bits are those of the policy, at most 18, and the cap is
`128`. -/
theorem recovery_final_rom_numeric_successOnly_finite_security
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
    (hread : ∀ cx, (circuit cx).Below (recoveryAddresses W).firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ (Profile.recovery [2, 3, 4, 5, 3] slackBits).logBits)
          (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
        (Fin Geometry.recovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s => (slotVal 20 (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hnh : R₀.nh ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hq₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hq₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (finalRealGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies hwords x w c pre post)
      (finalSimGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        hwords x c pre post)
      (1 / 2 ^ 150) := by
  have hT : 3 * R₀.nh + 193465618 ≤ 193662226 := by
    norm_num at hnh
    linarith
  refine (recovery_final_rom_successOnly_finite_security R₀ fq2 Why W words packingLog coord
    basis dual rho g data C slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO stmt head hdr hdrO₁ hdrO₂ frame hwords D hpk hpacking hend Ft hm hslot hpos hwidth hlen
    hlimb hshape hread hcirc hrel hall₀ hser hserO (hnh.trans (by norm_num)) hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hw c (2 ^ 64) (2 ^ 64) hpre hpost hq₁ hq₃ ?_).mono
    (recovery_final_error_bound_le hnh hc)
  calc 2 ^ 64 + 2 ^ 64 + c * (3 * R₀.nh + 193465618 + 2 ^ 19) ≤
        2 ^ 64 + 2 ^ 64 + 2 ^ 10 * (193662226 + 2 ^ 19) :=
        Nat.add_le_add_left (Nat.mul_le_mul hc (Nat.add_le_add_right hT _)) _
    _ ≤ 2 ^ 238 := by norm_num

end KeySampled

end Recovery

end PQZcash.Hinoki.ZK

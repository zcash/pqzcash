module

public import PQZcash.Hinoki.ZK.PallasRecovery
public import PQZcash.Hinoki.ZK.RecoveryRomFullWork

@[expose] public section

/-!
# The assembled random-oracle endpoint of Recovery with proofs of work, the Pallas side modelled

`recovery_model_rom_full_work_run_successOnly_finite_security` (`RecoveryRomFullWork.lean`) is
the random-oracle endpoint for any table model with `TableFacts`, over a hashed transcript
with several chains, proofs of work in both formats, the first tree opened early, salts
derived from seeds, each squeeze hashed by itself and the loops of the positions. This file
states it for the bridge `Pallas.bridge` of the model of the Pallas side, where `TableFacts`
and `Bridge.Incoming` are theorems.

## Results

* `Recovery.recovery_pallas_rom_full_work_run_successOnly_finite_security`: the endpoint for
  any decoder of wide challenges, with its hypotheses in three groups.
* `Recovery.recovery_pallas_built_rom_full_work_run_successOnly_finite_security`: the same
  with the public facts and the packing given as `T : Pallas.Built`.
* `Recovery.recovery_key_pallas_rom_full_work_run_successOnly_finite_security`: the same at
  the Recovery key, for the prover built at `recoveryAddresses W` with the groups
  `[2, 3, 4, 5, 3]`.

## Scope

The model is of the designed prover with the placement S, by a reading of the Rust at
`aebabca8`, and not of the prover of that revision. Hiding given the public check, the
completeness of the retry policy, and zero knowledge in the random-oracle model are three
statements. This file has the third. `RecoveryRomWorkComplete.lean` bounds the probability
that an attempt fails because a search reaches its cap. That is completeness, and nothing
here uses it. What is still not the transcript of the Rust is in the module docstring of
`RecoveryRomFullWork.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
open scoped ENNReal

section Endpoint

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) {Aux β : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

/-- **Zero knowledge of the designed Recovery prover with retries, in the random-oracle model,
with the Pallas side modelled, over the assembled hashed transcript with proofs of work.** For
every pair `x`, `w` of the relation `Satisfies`, an observer that asks the oracles `q₁` times,
receives one proof or the fact that every attempt failed, and asks `q₃` more times, sees the
real game and the simulated game with probabilities that differ by at most
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0`,
for every event. The simulated game reads the statement and no witness.

## What is proved

The real game is `fsOpenSeededGame` of the hashed prover `workProver₃` for the table model of
the bridge `A.bridge P`, in the format of the layout `L`. The hashed transcript has, together:

* the chains of a valid `WorkChainLayout` `L`, each with its own context and each absorbing
  the first root (for `rustWorkChains`, the five chains of the Rust, with
  `rustWorkChains_valid`);
* the searches of the schedules `L.st₁.steps`, `L.st₂.steps`, `L.st₃.steps`, each in the chain
  of its step and in the format of that chain: the digest of the chain and the work hash of
  `grind` (`transcript/mod.rs:85-120`), or a sample of 32 bytes that the chain absorbs and the
  work hash of the circuit (`proof/reductions/sumcheck.rs:46-64`), then the accepted nonce
  absorbed;
* the first tree opened, and the opening absorbed, before the challenges of level 1;
* the salts of both trees taken from the blocks that the stream oracle answers under two
  seeds of 32 bytes;
* one transcript query for each squeeze, and the two loops of the positions with the stop
  rules `d₂`, `d₃`.

An attempt fails if a search reaches its cap, if a stage runs out of its `K₁`, `K₂`, `K₃`
blocks for the first rounds and the answers of its searches, or if the schedule of a stage
ends before its squeezes (`workGood`).

The simulated game is `fsOpenRunGame` on `workSimView₃`: for each attempt it evaluates
`sqSimView₃` and weaves the first block and the answers of every search from uniform blocks
cut at the schedule. It draws no seed. The bound is explained term by term at
`recovery_model_rom_full_work_run_successOnly_finite_security`: the derived salts, and the
retry theorem with searches at `ws₁.sum + K₁`, `ws₂.sum + K₂` and `ws₃.sum + K₃` transcript
blocks in the three stages, with interactive error `0`.

## Hypotheses

No hypothesis is about a reachable state of the prover, and none is on the shape of the
queries.

* Public facts. The profile: `hB`, `hpad`. The tables and the trees: `K`, `KB`, `KA`,
  `hleaves`, `hroot`, `Sh`, `Z`. The transcript: `hL`, the laws of the layout with searches,
  and `hN₁`, `hN₂`, `hN₃`, a stage has at most `2 ^ 64` blocks. The decoder and the code:
  `hK`, `hpos`, `hsq`, `hall`, `hq`. The encodings and the widths: `hser`, `hserO`, `hk`,
  `hws₁`, `hws₂`, `hws₃`. The budgets of the observer: `hpre`, `hpost`.
* Packing of the witness words: `LF`, `LB`, `Q`, and `LP : Pallas.Layout`.
* Relation: `hgates`, `hrel : Pallas.Relation`, and `hw`, the pair is in the relation.

Nothing is assumed of the schedules, the tests, the caps or `K₁`, `K₂`, `K₃`. It is not shown
here that a decoder, a code, widths and rules with these facts exist, nor that `hgates` and
`hrel` hold for a circuit of Hinoki.

## What still differs from the hashed transcript of the Rust

* Every search has a cap, and a stage has a fixed number of blocks for its searches and the lead
  blocks of its steps. In the Rust 58
  searches have no cap below `2 ^ 64` nonces (`transcript/mod.rs:96-120`).
  `recovery_work_sim_fail_prob_le` bounds what the caps add to the probability that a simulated
  attempt fails. The loops of the positions have a cap too.
* The sites, the tests, the caps and the bits of the searches, the step at which a chain
  begins, and the headers of the chains are parameters of `L`. No schedule is claimed to be
  that of the Rust; its 414 sites are listed in `SearchTapeOverflow.lean` (`hinokiSites`).
* The decoder is abstract, both seeds are drawn at the start of an attempt, the stop of an attempt
  is the flag of the prover of the model, an empty message is absorbed between two squeezes of a
  round unless `L.frame [] = []`, and the answer of the transcript oracle is a block of 32 bytes for
  every length.

The module docstring of `RecoveryRomFullWork.lean` has the full list.

## Scope

* The prover is the designed one: the placement S of the pads, the pruned public check
  `goodCheckPruned` on the challenges, rejection of an attempt on a zero coin, and retry up to
  `c` times. It is
  not the prover of the Rust at the pinned revision, which mixes its pads from a seed.
* The view is success-only: one published proof, or `none` after `c` failed attempts.
* The statement is not adaptive, and the random oracles are classical.
* Completeness is separate. Nothing here bounds the probability that an attempt passes. -/
theorem recovery_pallas_rom_full_work_run_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} {q m : ℕ}
    (A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd (Fin G.pins → F128)) (F : Forest p)
    (L : WorkChainLayout)
    -- Public facts.
    (hB : p.Batched) (hpad : padTotal p ≤ A.padWords)
    (K : PublicFacts P Src) (KB : (A.bridge P).Public) (KA : A.Public)
    (hleaves : ∀ cx evs, Src.leaves cx evs = F.sourceLeaves ((A.bridge P).rows P) cx evs)
    (hroot : ∀ cx evs pt, P.root cx evs pt = F.root ((A.bridge P).rows P) cx evs none pt)
    (Sh : ((A.bridge P).rows P).Shape) (Z : F.Sized ((A.bridge P).rows P))
    (hL : L.Valid) (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos)
    (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2)
    -- Packing.
    (LF : F.Layout P ((A.bridge P).rows P)) (LB : (A.bridge P).Layout P) (LP : A.Layout P)
    (Q : QuotientLayout P ((A.bridge P).rows P) (A.bridge P).quotientPad)
    -- Relation.
    (hgates : ∀ x w, Satisfies x w → Src.GateRel P ((A.bridge P).rows P).base x w)
    (hrel : A.Relation P Satisfies) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ)
    (hN₁ : ws₁.sum + K₁ ≤ UInt64.size) (hN₂ : ws₂.sum + K₂ ≤ UInt64.size)
    (hN₃ : ws₃.sum + K₃ ≤ UInt64.size) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ E Why D piv Src ((A.bridge P).rows P).committed
          (((A.bridge P).rows P).model P) Satisfies L.rules paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ L.st₁.steps L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ E Why D piv Src ((A.bridge P).rows P).committed
            (((A.bridge P).rows P).model P) Satisfies ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃) c
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum ws₃.sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃
          (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices E Why D hK) d₂ d₃ K₁ K₂ K₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0) :=
  recovery_model_rom_full_work_run_successOnly_finite_security (P := P) E Why D piv paths₁
    paths₂ ser serO ws₁ ws₂ ws₃ L hL ((A.bridge P).rows P).committed
    (((A.bridge P).rows P).model P) Satisfies
    (F.tableFacts K hleaves hroot Sh Z LF hgates
      ((A.bridge P).incoming KB Sh LB Q (A.incoming_batched hB hpad KA KB hrel LB LP)))
    hK hpos hsq hall hq hser hserO hk hws₁ hws₂ hws₃ d₂ d₃ K₁ K₂ K₃ hN₁ hN₂ hN₃ hw c hpre
    hpost

/-- **The assembled endpoint with proofs of work for a bridge of the model with
`Pallas.Built`.** `recovery_pallas_rom_full_work_run_successOnly_finite_security` with the
public facts of the tables and the trees and the packing given as the one hypothesis `T`,
which `PadAddresses.pallas_built` proves from numbers for the prover built at pad addresses.

Named assumptions, none about a reachable state.

* Public facts and packing: `T`, `hB`, `hpad`, `KA`; the layout `hL` and the sizes `hN₁`,
  `hN₂`, `hN₃`; the decoder and the code `hK`, `hpos`, `hsq`, `hall`, `hq`; the encodings and
  the widths `hser`, `hserO`, `hk`, `hws₁`, `hws₂`, `hws₃`; and the budgets `hpre`, `hpost`.
* Relation: `hgates`, `hrel`, `hw`.

The differences from the Rust and the scope are those of that theorem. -/
theorem recovery_pallas_built_rom_full_work_run_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} {q m : ℕ}
    (A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd (Fin G.pins → F128)) (F : Forest p)
    (L : WorkChainLayout) (T : A.Built P Src F) (hB : p.Batched)
    (hpad : padTotal p ≤ A.padWords) (KA : A.Public) (hL : L.Valid)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2)
    (hgates : ∀ x w, Satisfies x w → Src.GateRel P ((A.bridge P).rows P).base x w)
    (hrel : A.Relation P Satisfies) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ)
    (hN₁ : ws₁.sum + K₁ ≤ UInt64.size) (hN₂ : ws₂.sum + K₂ ≤ UInt64.size)
    (hN₃ : ws₃.sum + K₃ ≤ UInt64.size) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ E Why D piv Src ((A.bridge P).rows P).committed
          (((A.bridge P).rows P).model P) Satisfies L.rules paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ L.st₁.steps L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ E Why D piv Src ((A.bridge P).rows P).committed
            (((A.bridge P).rows P).model P) Satisfies ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃) c
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum ws₃.sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃
          (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices E Why D hK) d₂ d₃ K₁ K₂ K₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0) :=
  recovery_pallas_rom_full_work_run_successOnly_finite_security (P := P) E Why D piv paths₁
    paths₂ ser serO ws₁ ws₂ ws₃ A F L hB hpad T.facts T.bridge_public KA T.leaves T.root
    T.shape T.sized hL hK hpos hsq hall hq hser hserO hk hws₁ hws₂ hws₃ T.forest T.bridge
    T.pallas T.quotient hgates hrel d₂ d₃ K₁ K₂ K₃ hN₁ hN₂ hN₃ hw c hpre hpost

end Endpoint

section Key

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m k : ℕ} {G : Geometry} {S : Placement G} {header : Stmt → HC → Hd}
  (E : Decoder (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt HC Hd header G
    (Fin k → Block)) (Why : Type)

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

local notation "𝔉" =>
  (PadAddresses.forest (recoveryAddresses W) (Profile.recovery [2, 3, 4, 5, 3] slackBits) 44 g :
    Forest (Profile.recovery [2, 3, 4, 5, 3] slackBits))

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

variable (DL : LayoutS.DataLayout S (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) words))
  (piv : Fin G.pins → S.PadIdx) {h₁ h₂ : ℕ}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO :
    RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) {Aux β : Type}

/-- **The assembled endpoint with proofs of work at the Recovery key, with the Pallas side
modelled.** For the prover built at `recoveryAddresses W` with the groups `[2, 3, 4, 5, 3]`:
`recovery_pallas_built_rom_full_work_run_successOnly_finite_security` with `Pallas.Built`,
`Profile.Batched`, the 143 pad words and `Pallas.Public` proved from the numerals of
`PallasRecovery.lean`. No hypothesis is about a reachable state, and none is on the shape of
the queries.

Named assumptions.

* The basis, the packing and numbers by reading: `D`, `hpk`, `hpacking`, `hend`, `Ft`.
* The field and the limbs of the relation: `hm`, `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`.
* The circuit and the relation: `hshape`, `hgates`, `hrel`, `hw`.
* The transcript, the decoder, the code, the encodings and the widths: `hL`, `hN₁`, `hN₂`,
  `hN₃`, `hK`, `hpos'`, `hsq`, `hall`, `hq`, `hser`, `hserO`, `hk`, `hws₁`, `hws₂`, `hws₃`, and
  the budgets `hpre`, `hpost`.

It is not shown that `hgates` and `hrel` hold for a circuit of Hinoki, nor that a decoder `E`,
a code `Kc`, widths and rules with these facts exist at this key. The differences from the
Rust and the scope are those of
`recovery_pallas_rom_full_work_run_successOnly_finite_security`. -/
theorem recovery_key_pallas_rom_full_work_run_successOnly_finite_security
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
    (hK : Kc.Reads E.frame) (hpos' : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ)
    (hN₁ : ws₁.sum + K₁ ≤ UInt64.size) (hN₂ : ws₂.sum + K₂ ≤ UInt64.size)
    (hN₃ : ws₃.sum + K₃ ≤ UInt64.size) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ E Why (P := 𝒫) DL piv 𝒮 (Bridge.rows 𝒫 𝔅).committed
          ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies L.rules paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃
          L.st₁.steps L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ E Why (P := 𝒫) DL piv 𝒮 (Bridge.rows 𝒫 𝔅).committed
            ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃) c
        (loopState
          (prodLaw
            (prodLaw
              (tapes E.laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
              (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum ws₃.sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃
          (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ E Why (P := 𝒫) DL piv ser serO ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps
          L.st₃.steps (wideSlices E Why (P := 𝒫) DL hK) d₂ d₃ K₁ K₂ K₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0) :=
  recovery_pallas_built_rom_full_work_run_successOnly_finite_security (P := 𝒫) (Src := 𝒮) E
    Why DL piv paths₁ paths₂ ser serO ws₁ ws₂ ws₃ 𝔄 𝔉 L
    (recovery_key_pallas_built W words packingLog coord basis dual rho g data C slots limbs gate
      circuit gateWeight bindWeight D hpk hpacking hend Ft hwidth hlen hlimb hshape)
    (recovery_batched slackBits) (le_of_eq (recovery_padTotal slackBits))
    (recovery_key_pallas_public W words packingLog basis data C slots limbs gate hm hslot hpos)
    hL hK hpos' hsq hall hq hser hserO hk hws₁ hws₂ hws₃ hgates hrel d₂ d₃ K₁ K₂ K₃ hN₁ hN₂
    hN₃ hw c hpre hpost

end Key

section KeyRust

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

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
  (Profile.recovery [2, 3, 4, 5, 3] slackBits)

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

variable (DL : LayoutS.DataLayout S (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits) words))
  (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO :
    RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type}

/-- **The assembled endpoint with proofs of work at the Recovery key, with the Pallas side
modelled and the coins of the opening read as the Rust reads them.**
`recovery_key_pallas_rom_full_work_run_successOnly_finite_security` at
`RustDecoder.rustDecoder`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the stop
rules `stop₂`, `stop₃`. No hypothesis is about a reachable state, and none is on the shape of
the queries.

Named assumptions.

* The basis, the packing and numbers by reading: `D`, `hpk`, `hpacking`, `hend`, `Ft`.
* The field and the limbs of the relation: `hm`, `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`.
* The circuit and the relation: `hshape`, `hgates`, `hrel`, `hw`.
* The transcript, the header, the encodings and the size of a wide challenge: `hL`, `hN₁`,
  `hN₂`, `hN₃`, `hall`, `hq`, `hser`, `hserO`, `hk`, and the budgets `hpre`, `hpost`.

The geometry `G`, the placement `S`, the data layout `DL`, the pivots, the header reading `R`,
the reading `fq2`, the layout `L` with its schedules, and `J₁`, `J₂`, `J₃` are parameters: no
hypothesis asks that a passing attempt exists for them, and no schedule is claimed to be that
of the Rust. It is not shown that `hgates` and `hrel` hold for a circuit of Hinoki. The
differences from the Rust and the scope are those of
`recovery_pallas_rom_full_work_run_successOnly_finite_security` and of the module docstring of
`RecoveryRomFullWork.lean`. -/
theorem recovery_key_pallas_rom_full_work_rust_run_successOnly_finite_security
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
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ ℰ Why (P := 𝒫) DL piv 𝒮 (Bridge.rows 𝒫 𝔅).committed
          ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies L.rules paths₁ paths₂ ser serO 𝒦
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ ℰ Why (P := 𝒫) DL piv 𝒮 (Bridge.rows 𝒫 𝔅).committed
            ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        (loopState
          (prodLaw
            (prodLaw
              (tapes (ℰ).laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
              (uniform (S.PadIdx → F128)))
            (uniform (Fin (stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++
              stage₃ G K₀ K₁).length → Fin k → Block)))
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ ℰ Why (P := 𝒫) DL piv ser serO (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices ℰ Why (P := 𝒫) DL
            (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
              (Profile.recovery [2, 3, 4, 5, 3] slackBits)))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  exact recovery_key_pallas_rom_full_work_run_successOnly_finite_security ℰ Why W words
    packingLog coord basis dual rho g data C slots limbs gate circuit gateWeight bindWeight DL
    piv paths₁ paths₂ ser serO (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
    L D hpk hpacking hend Ft hm hslot hpos hwidth hlen hlimb hshape hgates hrel hL
    (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ _)
    (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (rustCode_squeezePos R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ _ hK₀)
    (rustDecoder_hall R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ hall) hq hser hserO
    (width_le G K₀ K₁ hk (NeZero.pos k) _) (length_stage₁ G K₀ K₁ _) rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c hpre
    hpost

end KeyRust

end Recovery

end PQZcash.Hinoki.ZK

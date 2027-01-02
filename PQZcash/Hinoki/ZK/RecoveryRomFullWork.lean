module

public import PQZcash.Hinoki.ZK.WorkChainsShape
public import PQZcash.Hinoki.ZK.RecoveryRomRust

@[expose] public section

/-!
# The assembled random-oracle endpoint of Recovery, with proofs of work

This file states the random-oracle endpoint for the Recovery proof with the transcript chains
of the Rust, the salts derived from seeds, the first tree opened early, each squeeze hashed by
itself (in one call or in the three calls of the Rust, by the steps of the schedule), the
loops of the positions, and the searches for a nonce in both formats of the work hash.

## Results

* `Recovery.recovery_model_rom_full_work_run_successOnly_finite_security`: the endpoint for a
  valid `WorkChainLayout` and any decoder of wide challenges, for a table model with
  `TableFacts`. It is `recovery_model_rom_shape_work_run_successOnly_finite_security`
  (`OpenWorkChains.lean`) with its hypothesis on the shape of the queries proved by
  `WorkChainLayout.openShape_weave`.
* `Recovery.recovery_model_rom_full_work_rust_run_successOnly_finite_security`: the same at
  `RustDecoder.rustDecoder`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the stop
  rules `stop₂`, `stop₃`, where `hK`, `hpos` and `hsq` are proved.

`RecoveryRomFullWorkPallas.lean` has the corollaries for the model of the Pallas side, and
`RecoveryRomFullWorkMini.lean` an instance.

## The bound

`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ + blake2sOpenWorkBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0`, both in
closed form, with `N₁ = ws₁.sum + K₁`, `N₂ = ws₂.sum + K₂`, `N₃ = ws₃.sum + K₃`: the blocks
of the `coin` rounds of a stage, and its blocks for the lead blocks of its steps and for the
seeds and the answers of its searches. The docstring of the first endpoint names the terms.

## What is still not the transcript of the Rust

* Caps of the model. A search has a cap (`WStep.work lead ok cap`) and a stage has `K₁`, `K₂`,
  `K₃` blocks for its searches and for the lead blocks of its steps; an attempt of the model
  fails where a search of the Rust goes on.
  The Rust has a cap at 356 of its 414 sites (`pcs/mod.rs:550`) and none below the `2 ^ 64`
  nonces of a `u64` at 58 (`transcript/mod.rs:96-120`, `proof/reductions/sumcheck.rs:59-64`).
  `recovery_work_sim_fail_prob_le` bounds what the caps add to the probability that a
  simulated attempt fails. The loops of the positions have a cap too
  (`pcs/beep/mod.rs:687-693` has none).
* The schedules are parameters. Which step is a search, its test `ok`, its cap, its bits, and
  the step at which a chain begins (`L.chainOf`, `L.start`) are not derived from the Rust. The
  list of the 414 sites is a hypothesis on the schedules where it is used
  (`recovery_work_sim_fail_prob_le`), not a term here. The test `ok` of a search is
  not tied to the bits that its hash input holds.
* The headers `L.pre` and `L.post` of the chains are parameters. In `rustWorkChains` the
  witness-binding chain and the opening chain absorb the parameter `head` before the first
  root: `[]` for the order of upstream `main`, which absorbs the root first, or the items of
  the policy that the key fixes for the precomputed order (proposed, on a local branch of the
  Rust). In `rustWorkChains` the context that links two chains is the block of the last round
  before the later chain; in the Rust it is a sample of 32 bytes of its own.
* The Rust runs the witness-binding chain a second time inside the opening
  (`pcs/beep/mod.rs:769`); its queries are in the layout once.
* An attempt draws both seeds and asks both streams at its start. The Rust draws the second
  seed at the second commitment (`pcs/beep/mod.rs:882`).
* The answer of the transcript oracle is a block of 32 bytes. A squeeze is the three kinds of
  calls of the Rust if its step has two lead blocks (`coin 2`): the digest, the root of the
  stream and block `0`. The steps of a schedule are parameters here, and a step `coin 0` is a
  sample in one call. The seed of a search is a block of 32 bytes: the digest in the format
  of `grind`, block `0` of a squeeze of 32 bytes in the circuit format.
* The state of the hashed prover has uniform blocks for what a round or a loop does not
  squeeze; the stop of an attempt is the flag of the prover of the model and is not encoded;
  an empty message is absorbed between two squeezes of a round unless `L.frame [] = []`; and
  the rejection loops of the step list are rounds of a fixed number of squeezes.

The model is of the designed prover with the placement S of the pads, not of the prover of
the Rust at the pinned revision.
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

/-- **Zero knowledge of the designed prover with retries, in the random-oracle model, over a
transcript with several chains and proofs of work, with the first tree opened early, salts
derived from seeds, each squeeze hashed by itself and the loops of the positions, for a table
model with `TableFacts`.** For every pair of `Sat`, the game `fsOpenSeededGame` of the hashed
prover `workProver₃`, in the format of the layout `L`, is within
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0`
of the simulated game `fsOpenRunGame` on `workSimView₃`.

The real game. The prover follows the schedules `L.st₁.steps`, `L.st₂.steps`, `L.st₃.steps`. A
step `coin`
is a squeeze of the prover, asked in the chain of its step. A step `work ok cap` is a search.
In a chain with the format of `grind` the prover asks the digest of the chain
(`transcript/mod.rs:110`), then the work hash on the seed of the digest, the bits and the
nonces `0, 1, …` (`:85-94`, `:96-107`). In a chain with the circuit format it asks a sample of
32 bytes, which the chain absorbs, then the work hash on these bytes and the nonces
(`proof/reductions/sumcheck.rs:46-57`). In both it goes on until `ok` accepts an answer, and
the chain absorbs the accepted nonce in 8 bytes. A stage has `K₁`, `K₂`, `K₃` blocks for the
first rounds and the answers of its searches. An attempt fails if a search reaches its cap,
if a stage runs out of these blocks, or if its schedule ends before its squeezes (`workGood`).

The simulated game draws `Fin c → SimRand S E × Tapes₃ Block K₁ K₂ K₃` uniformly. For each
attempt it evaluates `sqSimView₃`, weaves the first block and the answers of every search from
the three tapes, cut at the schedule (`weaveView`), and programs the oracles in the format of
`L`. It reads neither the witness nor the model, and draws no seed.

The bound, term by term, for `c` attempts, `m = 2 ^ h₁ + 2 ^ h₂` leaves and `N₁`, `N₂`, `N₃`
as above.

* `blake2sSaltSeedBound h₁ h₂ c q₁ q₃`, the derived salts: twice, for each attempt, the chance
  that one of its seeds is the key of a stream entry in the cache or that its two seeds are
  equal; and the chance that a stream query of the observer has a seed of an attempt as its
  key.
* `blake2sOpenWorkBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0`. Its interactive term is `0`: the searches
  add no interactive error. Its other terms are those of `blake2sOpenBound` at `N₁`, `N₂`,
  `N₃`: the hiding of the salted leaves, a failure to program, and a query outside a discarded
  attempt that finds one of its entries. Where the simulator programs and for a discarded
  attempt it has the term `blake2sSeedBound (N₁ + N₂ + N₃) q`, with `q` the transcript entries
  of the cache: the chance that the seed of a block of the attempt is the seed of a work entry
  of the cache or of another block of the attempt. The chains and the two formats do not
  enter the bound.

Conditional on `hL`, the laws of the layout; on `hN₁`, `hN₂`, `hN₃`, a stage has at most
`2 ^ 64` blocks; and on the hypotheses about the model: `TF`, `hK`, `hpos`, `hsq`, `hall`,
`hq`, `hser`, `hserO`, `hk`, `hws₁`, `hws₂`, `hws₃`, and the budgets. Nothing is
assumed of the schedules, the tests, the caps or `K₁`, `K₂`, `K₃`, and no hypothesis is on the
shape of the queries.

Scope. The prover is the designed one with the placement S, not the Rust at the pinned
revision. The view is success-only: the statement is hiding given the public check, in the
random-oracle model. It says nothing about the probability that an attempt passes; the
probability that a search reaches its cap is part of that. What is still not the transcript of
the Rust is in the module docstring. -/
theorem recovery_model_rom_full_work_run_successOnly_finite_security (L : WorkChainLayout)
    (hL : L.Valid) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ)
    (hN₁ : ws₁.sum + K₁ ≤ UInt64.size) (hN₂ : ws₂.sum + K₂ ≤ UInt64.size)
    (hN₃ : ws₃.sum + K₃ ≤ UInt64.size) {x : Stmt} {w : Wit}
    (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ E Why D piv Src Cm M₀ Sat L.rules paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃
          L.st₁.steps L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃) c
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum ws₃.sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃
          (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices E Why D hK) d₂ d₃ K₁ K₂ K₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0) := by
  -- The shape of the queries of the prover with searches, in the format of the layout.
  have hS : OpenShape
      (workProver₃ E Why D piv Src Cm M₀ Sat L.rules paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃
        L.st₁.steps L.st₂.steps L.st₃.steps x w)
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃)
      L.rootOf blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs)
      (fun _ _ bs => L.seed₂ bs) (fun _ _ _ bs => L.seed₃ bs) := by
    unfold workProver₃ workProverChk₃ workLoopProver₃
    exact WorkChainLayout.openShape_weave paths₁ paths₂ _ _ _ _ _ _ _ hL _ K₁ K₂ K₃ hN₁ hN₂
      hN₃ (fun _ _ => length_optSer_lt hser _) (fun _ _ _ => length_optSer_lt hser _)
      (fun _ _ _ _ => length_headMsg_lt _ _ _ (fun _ _ => length_optSer_lt hser _)
        (fun _ _ => length_optSer_lt hserO _) _ _ _)
  exact recovery_model_rom_shape_work_run_successOnly_finite_security (P := P) E Why D piv
    paths₁ paths₂ ser serO ws₁ ws₂ ws₃ L.rules L.st₁.steps L.st₂.steps L.st₃.steps Cm M₀ Sat TF
    hK hpos hsq hall hq hk hws₁ hws₂ hws₃ d₂ d₃ K₁ K₂ K₃ hS hw c hpre hpost

end Endpoint

section Rust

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

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

/-- **Zero knowledge of the designed prover with retries, in the random-oracle model, over the
assembled hashed transcript with proofs of work and with the coins of the opening read as the
Rust reads them, for a table model with `TableFacts`.**
`recovery_model_rom_full_work_run_successOnly_finite_security` at the decoder
`RustDecoder.rustDecoder`, the code `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the
stop rules `stop₂`, `stop₃` of the loops of the positions. The game `fsOpenSeededGame` of the
hashed prover `workProver₃`, in the format of the layout `L`, is within
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (n₁ + J₁) (n₂ + J₂) (n₃ + J₃) c q₁ q₃ 0`
of the simulated game `fsOpenRunGame` on `workSimView₃`. Here `n₁`, `n₂`, `n₃` are the numbers
of squeezes of the three stages, `(stage₁ …).sum`, `(stage₂ …).sum = switchPins + K₀` and
`(stage₃ …).sum`, and `J₁`, `J₂`, `J₃` the numbers of blocks of the stages for the first rounds
and the answers of their searches. `K₀` and `K₁` are the caps of the loops of the positions.

The searches are asked as in `recovery_model_rom_full_work_run_successOnly_finite_security`,
which also names the terms of the bound.

Conditional on `hL`, the laws of the layout with searches; `hN₁`, `hN₂`, `hN₃`, a stage has at
most `2 ^ 64` blocks; `TF : TableFacts`; `hall`, every header is the header of some blocks;
`hq`, a query of level 1; `hser`, `hserO`, encoded messages are shorter than `2 ^ 64` bytes;
`hk`, no group has more squeezes than a wide challenge has blocks; the pair `hw`; and the
query budgets. The hypotheses `hK`, `hpos` and `hsq` are proved for this decoder, and the shape
of the queries for the layout.

Scope. The prover is the designed one with the placement S, not the Rust at the pinned
revision. The statement is hiding given the public check, in the random-oracle model; it says
nothing about the probability that an attempt passes. What is still not the transcript of the
Rust is in the module docstring. -/
theorem recovery_model_rom_full_work_rust_run_successOnly_finite_security
    (L : WorkChainLayout) (hL : L.Valid) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (ℰ).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.rules paths₁ paths₂ ser serO 𝒦
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        (loopState
          (prodLaw (prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++
              stage₃ G K₀ K₁).length → Fin k → Block)))
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum)
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ (P := P) ℰ Why D piv ser serO (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  exact recovery_model_rom_full_work_run_successOnly_finite_security (P := P) ℰ Why D piv
    paths₁ paths₂ ser serO (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L hL
    Cm M₀ Sat TF (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p)
    (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (rustCode_squeezePos R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hK₀)
    (rustDecoder_hall R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ hall) hq hser hserO
    (width_le G K₀ K₁ hk (NeZero.pos k) _) (length_stage₁ G K₀ K₁ _) rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c hpre
    hpost

end Rust

end Recovery

end PQZcash.Hinoki.ZK

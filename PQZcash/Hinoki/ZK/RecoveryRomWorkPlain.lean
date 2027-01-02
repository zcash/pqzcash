module

public import PQZcash.Hinoki.ZK.ShadowFreeWork
public import PQZcash.Hinoki.ZK.RecoveryRomFullWorkPallas

@[expose] public section

/-!
# The random-oracle endpoint of Recovery with proofs of work and no shadow blocks

`Recovery.recovery_model_rom_full_work_rust_run_successOnly_finite_security`
(`RecoveryRomFullWork.lean`) is the assembled random-oracle endpoint with proofs of work. Its
real game has a prover whose state holds, beside the draws of the step list and the pads,
uniform blocks that no hash call answers (the shadow blocks). This file states the endpoint
for the real game in which the state of the prover is drawn from its own randomness alone:
the law `prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128))`. The
simulated game and the bound are unchanged. The two real games have the same law
(`workProver₃_seededGame_plain`), by `fsOpenSeededGame_shadow_free` and
`Recovery.workProver₃_sameRuns_rust` (`ShadowFreeWork.lean`).

## Results

* `Recovery.workProver₃_seededGame_plain`: the game of `workProver₃` with uniform shadow
  blocks is the game with the constant `default` in their place, for every law of the draws
  and the pads.
* `Recovery.recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`: the
  endpoint for a table model with `TableFacts`. Its docstring has the scope, the hypotheses,
  what still differs from the transcript of the Rust, and what is not shown.
* `Recovery.recovery_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`: the
  same for the bridge of the model of the Pallas side.
* `Recovery.recovery_key_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`:
  the same at the Recovery key.

`RecoveryRomWorkPlainMini.lean` has two instances.

## What the constant blocks are

The hashed prover `workProver₃` is a function of a state with three more components, and here
they are the constant `default`. A round of width `w` makes `w` squeezes and reads its
coins from a wide challenge of `k` blocks; blocks `w` to `k - 1` are `default`, and the
decoder does not read them. A loop of the positions hashes each squeeze by itself and
stops when it holds `queries` distinct positions, or at its cap; the rounds after the stop
are not run, no hash call is made for them, and the view holds the squeezed blocks only.
Where a later message or an opening is computed from the wide challenge of the loop, the
blocks after the stop are `default`, and the set of positions does not read them. No block of
a search is a constant: the first round and every nonce of a search are answered by the
transcript oracle.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
open scoped ENNReal

/-! ## A table model -/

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

/-- **The real game of `workProver₃` with uniform shadow blocks is the real game with constant
ones.** For the decoder of the Rust, any rules `Rl`, any schedules, any numbers `J₁`, `J₂`,
`J₃` of rounds for the searches, any test `g` under `workGood`, and every law `μ` of the draws
of the step list and the pads: the game `fsOpenSeededGame` on
`loopState (prodLaw μ (uniform _)) _ _` and the game on `μ` with the three shadows `default`
have the same law. `hk`: no group squeezes more than `k` blocks. `hq`: an opening of level 1
has a position. -/
theorem workProver₃_seededGame_plain (Rl : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (J₁ J₂ J₃ : ℕ) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (g : Blake2sView₃ h₁ h₂ → Bool) (c : ℕ)
    (μ : PMF (ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)))
    (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
        (weaveRules st₁ st₂ st₃
          (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        (loopState
          (prodLaw μ (uniform (Fin (stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++
            stage₃ G K₀ K₁).length → Fin k → Block)))
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum)
        (workGood st₁ st₂ st₃ (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum
          (stage₃ G K₀ K₁).sum J₁ J₂ J₃ g) pre post =
      fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
        (weaveRules st₁ st₂ st₃
          (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        (μ.map fun ω => ((ω, default), default, default))
        (workGood st₁ st₂ st₃ (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum
          (stage₃ G K₀ K₁).sum J₁ J₂ J₃ g) pre post :=
  fsOpenSeededGame_shadow_free _ _ _ default default default
    (fun ω a t₂ t₃ => workProver₃_sameRuns_rust R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
      paths₂ ser serO Src Rl st₁ st₂ st₃ J₁ J₂ J₃ Cm M₀ Sat hq hk x w _
      (fun _ hv => workGood_stageOk₃ st₁ st₂ st₃ hv) ω a default t₂ default t₃ default)
    c μ pre post

/-- **Zero knowledge of the designed Recovery prover with retries, in the random-oracle model,
over the assembled hashed transcript with proofs of work, with the coins of the opening read
as the Rust reads them and the state of the prover drawn from its own randomness alone, for a
table model with `TableFacts`.** For every pair `x`, `w` of `Sat`, every cap `c` on the
attempts and every observer that asks the oracles `q₁` times, receives one proof or the fact
that all `c` attempts failed, and asks `q₃` more times, the real game and the simulated game
give every event probabilities that differ by at most
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (n₁ + J₁) (n₂ + J₂) (n₃ + J₃) c q₁ q₃ 0`.
Here `n₁`, `n₂`, `n₃` are the numbers of squeezes of the three stages, `(stage₁ …).sum`,
`(stage₂ …).sum` and `(stage₃ …).sum`, and `J₁`, `J₂`, `J₃` bound the rounds of the searches
of each stage. The simulated game reads the statement and no witness.

Both trees of this game have salts, as at the revisions of the Rust before `e10e6383`. It stays
as the step of the statement at `2 ^ 15` words (`RecoveryFinal.lean`), whose geometry only those
revisions have. The game whose first tree has no salts, as at `18b3a519`, is bounded by
`recovery_rust_plain_rom_close_of_columnGuess` (`RecoveryPlainRom.lean`), which the per-key
endpoints use.

## What is proved

The real game is `fsOpenSeededGame` of the hashed prover `workProver₃` of the decoder
`RustDecoder.rustDecoder`, in the format of the layout `L`, with the rules `weaveRules` over
`sqRules₃` and the test `workGood`. The state of the prover is drawn from
`prodLaw (tapes ℰ.laws (schedule p)).prover (uniform (S.PadIdx → F128))`: the draws of the
steps of the step list and the pads of the placement S. The game draws the two seeds of the
salts. Every block of a stage is an answer of the transcript oracle: of a squeeze, of the
first round of a search, or of a nonce of a search.

The other three components of the state of `workProver₃` are the constant `default`. They are
arguments of the functions of the prover: the blocks of a wide challenge that a round does
not squeeze, and the blocks of a loop of the positions after its stop. They are not hashed,
they are not in the proof, and no value of them changes a run that the game reaches
(`workProver₃_sameRuns_rust`). A chain hashes each squeeze by itself, and makes no call for a
round after the stop of a loop. So this real game has the law of the real game of
`recovery_model_rom_full_work_rust_run_successOnly_finite_security`, which has uniform blocks
in their place (`workProver₃_seededGame_plain`). The simulated game `fsOpenRunGame` on
`workSimView₃` and the bound are those of that theorem. The terms of the bound are named at
`recovery_model_rom_full_work_run_successOnly_finite_security`.

## Hypotheses

No hypothesis is about a reachable state of the prover, and none is on the shape of the
queries.

* The transcript: `hL`, the laws of the layout with searches; `hN₁`, `hN₂`, `hN₃`, a stage
  has at most `2 ^ 64` blocks.
* The model: `TF : TableFacts`, the facts of the tables and of the relation `Sat`.
* The header, the encodings and the widths: `hall`, every header is the header of some
  blocks; `hq`, an opening of level 1 has a position; `hser`, `hserO`, an encoded message is
  shorter than `2 ^ 64` bytes; `hk`, no group has more squeezes than a wide challenge has
  blocks.
* The pair and the observer: `hw`, `hpre`, `hpost`.

The hypotheses `hK`, `hpos` and `hsq` of the endpoint for an abstract decoder are proved for
this decoder. Nothing is assumed of the schedules, the tests, the caps or `J₁`, `J₂`, `J₃`.

## What still differs from the hashed transcript of the Rust

* Caps. A search has a cap, and a stage has at most `J₁`, `J₂`, `J₃` rounds that are not `coin`
  rounds; an attempt of the model fails where a search of the Rust goes on. In the Rust 58 of the
  414 searches have no cap. The loops of the positions have the caps `K₀` and `K₁`, and at the
  cap the set of positions is `firstSet`; the loop of the Rust has no cap. The probability of
  reaching a cap is bounded elsewhere (`recovery_work_sim_fail_prob_le`, `LoopCap.lean`) and is
  not a term of this bound.
* Parameters. The schedules of `L` (which step is a search, its test, its cap, its bits), the
  step at which a chain begins, and the headers `L.pre`, `L.post` of the chains are
  parameters. No schedule is claimed to be that of the Rust. The header reading `R` and the
  reading `fq2` are parameters too.
* The witness-binding chain. The Rust runs it a second time inside the opening; its queries
  are in the layout once.
* The seeds. An attempt draws both seeds of the salts and asks both streams at its start. The
  Rust draws the second seed at the second commitment.
* The stop of an attempt is the flag of the message of the prover of the model
  (`Rounds.flagStop`). It is not encoded in the hashed message, and it is not shown here to
  be a function of the transcript.
* The randomness of the prover is exactly uniform: the pads are uniform elements of `F128`
  and the draws of the steps are uniform. A prover that derives them from a seed has a
  sampling error, which is not a term of this bound.
* The answer of the transcript oracle is a block of 32 bytes for every length, and the seed
  of a search is the block of its first round.
* An empty message is absorbed between two squeezes of a round unless `L.frame [] = []`, and
  the rejection loops of the step list are rounds of a fixed number of squeezes.

The module docstring of `RecoveryRomFullWork.lean` has the references to the Rust.

## What is not shown

* Completeness. Nothing here bounds the probability that an attempt passes, at any
  parameters. For pivots, a header reading or schedules on which every attempt fails, the
  statement holds and says nothing.
* The relation. `TF` is a hypothesis. The corollaries for the model of the Pallas side reduce
  it to `hgates` and `hrel`. These are proved only at the instance of
  `RecoveryRomFullWorkPallasMini.lean`, whose circuit has no gate.
* The sizes of Recovery. The geometry `G`, the placement `S`, the data layout, the pivots, the
  heights `h₁`, `h₂`, the caps and `k` are parameters. The corollary at
  `Geometry.recovery` is `recovery_final_rom_successOnly_finite_security`
  (`RecoveryFinal.lean`). Those at the other openings, on the game whose first tree has no
  salts, are in `KeyOpeningRomPlain.lean`.
* The instances of `RecoveryRomWorkPlainMini.lean` show that the hypotheses hold together and
  that the simulator returns a view on some randomness. They do not show that the hashed real
  game publishes a proof with positive probability.

## Scope

* The prover is the designed one: the placement S of the pads, the pruned public check
  `goodCheckPruned` on the challenges, rejection of an attempt on a zero coin, and retry up to
  `c` times. It is
  not the prover of the Rust at the pinned revision, which mixes its pads from a seed.
* The view is success-only: one published proof, or `none` after `c` failed attempts. The
  number of attempts is not an output of either game.
* The statement is not adaptive: `x` and `w` are fixed before the oracles are drawn.
* The random oracles are classical. -/
theorem recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security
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
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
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
  rw [← workProver₃_seededGame_plain R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
    serO L.rules L.st₁.steps L.st₂.steps L.st₃.steps J₁ J₂ J₃ Cm M₀ Sat hq hk x w
    (romGood₃ h₁ h₂) c _ pre post]
  exact recovery_model_rom_full_work_rust_run_successOnly_finite_security (P := P) R fq2 β k h₁
    h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO L hL Cm M₀ Sat TF hall hq hser hserO hk
    J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c hpre hpost

/-- **The endpoint with proofs of work and no shadow blocks, with the Pallas side modelled.**
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security` for the rows of the bridge
`A.bridge P`, where `TableFacts` is a theorem. The state of the prover is drawn from the draws of
the step list and the pads alone. The simulated game and the bound are those of
`recovery_pallas_rom_full_work_run_successOnly_finite_security` at the decoder of the Rust.

Named assumptions, none about a reachable state and none on the shape of the queries.

* Public facts: `hB`, `hpad`, `K`, `KB`, `KA`, `hleaves`, `hroot`, `Sh`, `Z` for the profile,
  the tables and the trees; `hL` for the layout with searches and `hN₁`, `hN₂`, `hN₃` for the
  sizes of the stages; `hall`, `hq`, `hser`, `hserO`, `hk`; and the budgets `hpre`, `hpost`.
* Packing: `LF`, `LB`, `LP`, `Q`.
* Relation: `hgates`, `hrel`, `hw`.

It is not shown that `hgates` and `hrel` hold for a circuit of Hinoki. The scope, what still
differs from the transcript of the Rust and what is not shown are at
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`. -/
theorem recovery_pallas_rom_full_work_plain_rust_run_successOnly_finite_security
    {Satisfies : Stmt → Wit → Prop} {q m : ℕ}
    (A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd (Fin G.pins → F128)) (F : Forest p)
    (L : WorkChainLayout)
    -- Public facts.
    (hB : p.Batched) (hpad : padTotal p ≤ A.padWords)
    (K : PublicFacts P Src) (KB : (A.bridge P).Public) (KA : A.Public)
    (hleaves : ∀ cx evs, Src.leaves cx evs = F.sourceLeaves ((A.bridge P).rows P) cx evs)
    (hroot : ∀ cx evs pt, P.root cx evs pt = F.root ((A.bridge P).rows P) cx evs none pt)
    (Sh : ((A.bridge P).rows P).Shape) (Z : F.Sized ((A.bridge P).rows P))
    (hL : L.Valid) (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    -- Packing.
    (LF : F.Layout P ((A.bridge P).rows P)) (LB : (A.bridge P).Layout P) (LP : A.Layout P)
    (Q : QuotientLayout P ((A.bridge P).rows P) (A.bridge P).quotientPad)
    -- Relation.
    (hgates : ∀ x w, Satisfies x w → Src.GateRel P ((A.bridge P).rows P).base x w)
    (hrel : A.Relation P Satisfies) (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ (P := P) ℰ Why D piv Src ((A.bridge P).rows P).committed
          (((A.bridge P).rows P).model P) Satisfies L.rules paths₁ paths₂ ser serO 𝒦
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ (P := P) ℰ Why D piv Src ((A.bridge P).rows P).committed
            (((A.bridge P).rows P).model P) Satisfies (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ (P := P) ℰ Why D piv ser serO (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0) :=
  recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security (P := P) R fq2 β k h₁
    h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO L hL ((A.bridge P).rows P).committed
    (((A.bridge P).rows P).model P) Satisfies
    (F.tableFacts K hleaves hroot Sh Z LF hgates
      ((A.bridge P).incoming KB Sh LB Q (A.incoming_batched hB hpad KA KB hrel LB LP)))
    hall hq hser hserO hk J₁ J₂ J₃ hN₁ hN₂ hN₃ hw c hpre hpost

end Rust

/-! ## The Recovery key -/

section Key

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

/-- **The endpoint with proofs of work and no shadow blocks at the Recovery key, with the
Pallas side modelled.** The real game of
`recovery_key_pallas_rom_full_work_rust_run_successOnly_finite_security` with the state of
the prover drawn from the draws of the step list and the pads alone
(`workProver₃_seededGame_plain`). The simulated game, the bound and the hypotheses are those
of that theorem.

Named assumptions.

* The basis, the packing and numbers by reading: `D`, `hpk`, `hpacking`, `hend`, `Ft`.
* The field and the limbs of the relation: `hm`, `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`.
* The circuit and the relation: `hshape`, `hgates`, `hrel`, `hw`.
* The transcript, the header, the encodings and the size of a wide challenge: `hL`, `hN₁`,
  `hN₂`, `hN₃`, `hall`, `hq`, `hser`, `hserO`, `hk`, and the budgets `hpre`, `hpost`.

The geometry `G`, the placement `S`, the data layout `DL`, the pivots, the header reading `R`,
the reading `fq2`, the layout `L` with its schedules, and `J₁`, `J₂`, `J₃` are parameters: no
hypothesis asks that a passing attempt exists for them, and no schedule is claimed to be that
of the Rust. It is not shown that `hgates` and `hrel` hold for a circuit of Hinoki. The scope,
what still differs from the transcript of the Rust and what is not shown are at
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`. -/
theorem recovery_key_pallas_rom_full_work_plain_rust_run_successOnly_finite_security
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
        ((prodLaw
            (tapes (ℰ).laws (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))).prover
            (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default))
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
  have h := recovery_key_pallas_rom_full_work_rust_run_successOnly_finite_security R fq2 β k h₁
    h₂ K₀ K₁ hq₀ hq₁ Why W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight DL piv paths₁ paths₂ ser serO L D hpk hpacking hend Ft hm
    hslot hpos hwidth hlen hlimb hshape hgates hrel hL hall hq hser hserO hk J₁ J₂ J₃ hN₁ hN₂
    hN₃ hw c hpre hpost
  rwa [workProver₃_seededGame_plain (P := 𝒫) (Src := 𝒮) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why DL
    piv paths₁ paths₂ ser serO L.rules L.st₁.steps L.st₂.steps L.st₃.steps J₁ J₂ J₃
    (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies hq hk x w
    (romGood₃ h₁ h₂) c _ pre post] at h

end Key

end Recovery

end PQZcash.Hinoki.ZK

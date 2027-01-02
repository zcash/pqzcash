module

public import PQZcash.Hinoki.ZK.RecoveryAtWork

@[expose] public section

/-!
# The schedule of the searches of a Recovery proof, read off the Rust

The endpoints with proofs of work take a layout `WorkChainLayout` whose schedules say which
round of a stage is a squeeze and which is a search. This file defines one for Recovery,
`recoveryWorkChains`, whose searches are the 414 searches of the Rust prover at the pinned
revision, each placed before the squeezes that follow it in the Rust.

## How the schedule is built

A step of a schedule is written as data, a `Site`: a sample of some bytes, a later block of
the stream of a sample, a search of the compact proof (the work hash of `grind`, a `u16`
nonce), a search of the opening (the work hash of `grind`, a `u64` nonce) or a search of the
circuit transcript. `Site.step` gives the step `WStep` of the model: its lead blocks, and for
a search the test of the work hash and the cap.

A sample is the squeeze of the Rust (`transcript/mod.rs:67-73`, `suite.rs`, at `8fd5d966`): the step
`coin 2`, whose rounds are the digest of the transcript, the root of the stream and block `0`.
A sample of more than 32 bytes is followed by `more 1 n`, the step `coin 0` of block `1` of
the same stream. `streamsOk` checks this order, and `closedSites_streams` proves it of the
schedule.

* `labelSites p l` is the table by reading: for a step `l` of the step list, its searches and
  its samples in transcript order. Each entry has its Rust location in a comment.
  `labelSites_samples` proves, for every profile and every step, that the table has as many
  blocks of streams as the step has rounds for the decoder of the Rust
  (`RustDecoder.rustCnt`).
* `openSites₁`, `openSites₂`, `openSites₃` are the squeezes and the 18 searches of the opening
  in the three stages, in the slots of `RustDecoder.cellOf`, by reading `prove_or_verify`
  (`pcs/beep/mod.rs:741-976`, at `aebabca8`).
* `recoveryWorkChains` is `rustWorkChains` on these lists at the profile of Recovery with the
  gate groups `[2, 3, 4, 5, 3]`.

## What was read from the Rust

Paths are under `zakura-core/common/crates/hinoki/src`. The lines are of two revisions
(`Blake2s.lean`, "The revision of the citations"): those of `suite.rs`, `transcript/mod.rs`
and `proof/reductions/sumcheck.rs` are of `8fd5d966`, the revision of the hash suite; those
of `pcs/mod.rs`, `pcs/beep/mod.rs` and `fp64_field.rs` are of `aebabca8`, the revision of the
step list and of the 414 sites.

* `Exchange::challenge(k)` (`pcs/mod.rs:536-569`) makes no search for `k = 0`; otherwise one
  search of `ilog2(3 k - 1) + 1` bits (`:543`, `:546`) and then `k` samples of 16 bytes
  (`:569`; `transcript/mod.rs:75-83`). `scalar` is `challenge(1)` (`:572`). With compact work
  the prover fails on a nonce of `2 ^ 16` or more (`:550`).
* The circuit transcript: a search samples 32 bytes as its seed and absorbs the nonce
  (`proof/reductions/sumcheck.rs:46-64`), so its step is `work 2`: the digest, the root and
  block `0`, which is the seed. A Pallas challenge is one sample of 64 bytes (`:20-24`), and a
  challenge of the quadratic extension 16 bytes (`fp64_field.rs:124-131`).
* The opening: `work` (`pcs/beep/mod.rs:663-681`) has a `u64` nonce and no cap below
  `2 ^ 64`, where `grind` panics (`transcript/mod.rs:96-120`). Its sites are
  `:772`, `:832`, `:851`, `:908` and `:953`. The numbers of bits are of the policy
  (`:306-319`), and here they are the parameter `bb`.

## Results

* `recoveryWorkChains_valid`: the layout is valid.
* `recoveryWorkChains_coinCount`: its stages have `n₀ + 772`, `66` and `140` blocks of
  streams, the numbers of `recovery_at_work_stage_sums`. Each of the 41 Pallas challenges has
  two.
* `closedSites_streams`: the blocks of the streams are in the order of the Rust.
* `recoveryWorkChains_sites`: its searches are, in some order, those of
  `hinokiSites m ((List.range 18).map bb)`, so `hinoki_overflow_prob_le` applies.
* `recoveryWorkChains_searchBlocks`: the blocks that are not blocks of streams are at most
  `2 * n₀ + 1954` digests and roots (`recoveryWorkChains_leadBlocks`), and for the searches
  `356 * (1 + 2 ^ 16)`, `1 + 2 ^ bits * m` for each search of the opening, and
  `40 * (1 + 2 ^ 10 * m)`.

## Where the schedule is not the transcript of the Rust

* Every one of the 414 searches has a step. One sample of the Rust has none: the context of
  32 bytes that the ring-switch transcript samples after trace packing (`pcs/mod.rs:393`,
  `:589-593`). The layout reads that context from the first 32 bytes of the block of the last
  squeeze of trace packing (`linkContext`).
* The order of a message and a search. In the Rust the prover's message is absorbed before
  the search that precedes a challenge (for instance `pcs/gkr/mod.rs:1136-1138`), so the digest
  of the search hashes it. In the model a search step has an empty message, and the message is
  absorbed at the squeeze after the search. The hashed items are the same; the accepted nonce
  and the message are in the other order.
* A cap of the model. The 18 searches of the opening have the cap `2 ^ bits * m` and the 40
  searches of the circuit transcript the cap `2 ^ 10 * m`. The Rust has no cap there.
* The message at a later block. A Pallas challenge is one sample of 64 bytes, as in the Rust:
  one digest, one root, two blocks, absorbed once. The round of its second block is a round
  of the model with a message of the prover, and that message is not hashed.
* The round challenge of the Pallas gate. It is a sample of 64 bytes here, as at `aebabca8`.
  At `2b8f971e4` the Rust reads it from one sample of 16 bytes for a round of degree at most
  `256` (`proof/reductions/masked_pallas.rs:243-258`). `labelSitesUpper`
  (`RustDecoderUpper.lean`) is the table with that sample; no layout is built from it.
* The rejection loops. A challenge of the quadratic extension and each of the three primes is
  one sample here. The Rust samples until a candidate is accepted
  (`fp64_field.rs:124-131`, `pcs/bitz/prime_fingerprints.rs:14-30`) and absorbs each prime.
* The header. The `n₀` header samples of the base reading are taken as samples of 32 bytes in
  the witness-binding chain, before the two binding points. In the Rust the binding points are
  the only samples of that transcript (`pcs/beep/mod.rs:250-254`). The statement bytes `stmt`,
  the head `head` that the witness-binding chain and the opening chain absorb before the first
  root (`[]` for the order of upstream `main`), the headers `post`, `postO₁`, `postO₂` of the
  chains and `frame` are parameters.
* The numbers of coordinates. The argument of a call of `challenge` is that of the step list:
  `labelSites_samples` proves that the table has the blocks of streams of the step for
  `RustDecoder.rustCnt`. For `gkrFinish` and `gateFinish` the Rust passes `self.checks.len()`,
  which was not evaluated here; that it is `4 * (rowsLog + 1)` and `4` is the reading of the
  step list. The numbers of bits that follow are those of `hinokiCompactBits`, which was
  derived separately (`recoveryWorkChains_sites`).
* That a step without a search has none is by the lines cited in `labelSites`: `batchMix`,
  `batchRound`, `batchTerminal`, `columns`, `context`, `pallasQuotient`, `bindingSeed` and
  `batchBeta`.
* That the coins that the model decodes from the samples of a step are the challenges that the
  Rust computes from them is not a statement of this file.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields
open scoped ENNReal

/-- The lead blocks of a schedule: those of its steps. -/
def leadBlocks {B : Type} : List (WStep B) → ℕ
  | [] => 0
  | .coin lead :: rest => lead + leadBlocks rest
  | .work lead _ _ :: rest => lead + leadBlocks rest

/-- The blocks of a schedule that are not blocks of `coin` rounds are, at most, its lead
blocks and, for each search, one for the seed and one for each of its `cap` answers. -/
theorem searchBlocks_eq_sum {B : Type} : ∀ steps : List (WStep B),
    searchBlocks steps = leadBlocks steps + ((workSteps steps).map fun s => 1 + s.2).sum
  | [] => rfl
  | .coin lead :: rest => by
    rw [searchBlocks, leadBlocks, workSteps, searchBlocks_eq_sum rest, Nat.add_assoc]
  | .work lead ok cap :: rest => by
    rw [searchBlocks, leadBlocks, workSteps, List.map_cons, List.sum_cons,
      searchBlocks_eq_sum rest]
    omega

/-- The compact proof has 356 searches. -/
theorem hinokiCompactBits_length : hinokiCompactBits.length = 356 := by
  rw [hinokiCompactBits, List.length_append, List.length_replicate]
  rfl

namespace Recovery

open Schedule Disclosures RustDecoder

/-! ## Steps as data -/

/-- A step of a schedule, as data. `sample n` is a squeeze of `n` bytes, up to its block `0`:
the digest of the state, the root of the stream and block `0`. `more i n` is block `i` of the
stream of the squeeze of `n` bytes before it. `compact b` is a search of the compact proof with
`b` bits. `beep i` is search number `i` of the opening. `circuit` is a search of the circuit
transcript. `digest` is a digest round (`WStage.digRound`): one block, the digest of the chain,
which the Rust hands to another transcript (`pcs/mod.rs:406` at common `2e9acf38a`). -/
inductive Site where
  | sample (bytes : ℕ)
  | more (i bytes : ℕ)
  | compact (bits : ℕ)
  | beep (i : ℕ)
  | circuit
  | digest
  deriving DecidableEq

namespace Site

/-- The step has a `coin` round: it reads a block of a stream, or the digest of its chain,
which is a block of the game as the blocks of streams are. -/
def isSample : Site → Bool
  | sample _ => true
  | more _ _ => true
  | digest => true
  | _ => false

variable (m : ℕ) (bb : ℕ → ℕ)

/-- The test and the cap of a search. A search of the compact proof has the test of `grind` and the
cap `2 ^ 16` of the Rust (`pcs/mod.rs:550`). The Rust has that cap only for a relation with a
selection (`compact_opening_work`, `circuit/relation/mod.rs:710-712` at `8fd5d966`); for a relation
without one, as those of SaplingRecovery and of the key switch, the cap is of the model alone.
Search `i` of the opening has the test of `grind` with `bb i` bits and the cap `2 ^ bb i * m` of the
model. A search of the circuit transcript has its test of 10 bits and the cap `2 ^ 10 * m` of the
model. -/
def work : Site → Option ((Block → Bool) × ℕ)
  | sample _ => none
  | more _ _ => none
  | digest => none
  | compact b => some (blake2sWorkOk b, 2 ^ 16)
  | beep i => some (blake2sWorkOk (bb i), 2 ^ bb i * m)
  | circuit => some (circuitWorkOk, 2 ^ 10 * m)

/-- The step of the model. A squeeze has two lead blocks, the digest of the state and the root
of its stream (`suite.rs`, `expand` and `Reader::new`), and a later block of a stream none. A
search of the format of `grind` has none: its seed is the digest of the state. A search of the
circuit transcript has two: its seed is block `0` of a squeeze of 32 bytes
(`proof/reductions/sumcheck.rs:46-50`). A digest round has none: it is one call. -/
def step : Site → WStep Block
  | sample _ => .coin 2
  | more _ _ => .coin 0
  | digest => .coin 0
  | compact b => .work 0 (blake2sWorkOk b) (2 ^ 16)
  | beep i => .work 0 (blake2sWorkOk (bb i)) (2 ^ bb i * m)
  | circuit => .work 2 circuitWorkOk (2 ^ 10 * m)

/-- The lead blocks of the step. -/
def lead : Site → ℕ
  | sample _ => 2
  | circuit => 2
  | _ => 0

/-- The number of bytes of a sample, at each of its blocks. A search of the circuit transcript
samples 32 bytes as its seed; the layout does not read this value at a search. -/
def len : Site → ℕ
  | sample n => n
  | more _ n => n
  | _ => 32

/-- The number of the block of a later block of a stream, and `0` at every other step. -/
def blk : Site → ℕ
  | more i _ => i
  | _ => 0

/-- The site is a digest round. -/
def dig : Site → Bool
  | digest => true
  | _ => false

/-- The number of bits of a search in the format of `grind`. -/
def bits : Site → ℕ
  | compact b => b
  | beep i => bb i
  | _ => 0

/-- A sample has between 1 and 64 bytes, the bytes of two blocks, a later block of a stream is
block `1`, and a search of the compact proof has at most 64 bits. -/
def good : Site → Bool
  | sample n => decide (n ≠ 0 ∧ n ≤ 64)
  | more i n => decide (i = 1 ∧ n ≠ 0 ∧ n ≤ 64)
  | compact b => decide (b ≤ 64)
  | _ => true

end Site

/-- The blocks of the streams of a list of sites are those of the Rust: a sample of at most 32
bytes reads block `0` only, and a sample of `n` bytes for `32 < n ≤ 64` is followed by block
`1` of its stream, cut at the same `n`; no other site is a later block
(`suite.rs`, `Reader::fill`). -/
def streamsOk : List Site → Bool
  | [] => true
  | .sample n :: .more i k :: rest => decide (32 < n ∧ n ≤ 64 ∧ i = 1 ∧ k = n) && streamsOk rest
  | .sample n :: rest => decide (n ≠ 0 ∧ n ≤ 32) && streamsOk rest
  | .more _ _ :: _ => false
  | _ :: rest => streamsOk rest

section Steps

variable (m : ℕ) (bb : ℕ → ℕ)

/-- A schedule has one `coin` round for each of its samples. -/
theorem coinCount_map_step (sites : List Site) :
    coinCount (sites.map (Site.step m bb)) = sites.countP Site.isSample := by
  induction sites with
  | nil => rfl
  | cons s r ih =>
    rw [List.map_cons, List.countP_cons]
    cases s <;> simp [Site.step, coinCount, Site.isSample, ih]

/-- The searches of a schedule are those of its sites. -/
theorem workSteps_map_step (sites : List Site) :
    workSteps (sites.map (Site.step m bb)) = sites.filterMap (Site.work m bb) := by
  induction sites with
  | nil => rfl
  | cons s r ih =>
    cases s with
    | sample n => exact ih
    | more i n => exact ih
    | digest => exact ih
    | _ => exact congrArg (List.cons _) ih

/-- The lead blocks of a schedule are those of its sites. -/
theorem leadBlocks_map_step (sites : List Site) :
    leadBlocks (sites.map (Site.step m bb)) = (sites.map Site.lead).sum := by
  induction sites with
  | nil => rfl
  | cons s r ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ← ih]
    cases s <;> rfl

/-- The searches of a list of sites are those of its sites that are not samples. -/
theorem filterMap_work_filter (sites : List Site) :
    sites.filterMap (Site.work m bb) =
      (sites.filter fun s => !s.isSample).filterMap (Site.work m bb) := by
  induction sites with
  | nil => rfl
  | cons s r ih =>
    cases s with
    | sample n => exact ih
    | more i n => exact ih
    | digest => exact ih
    | _ => exact congrArg (List.cons _) ih

/-- The number of bytes of the sample at the step with `t` steps left, and 32 outside the
schedule. -/
def lenAt (sites : List Site) (t : ℕ) : ℕ := ((sites[sites.length - t]?).map Site.len).getD 32

/-- The number of bits of the search at the step with `t` steps left. -/
def bitsAt (sites : List Site) (t : ℕ) : ℕ :=
  ((sites[sites.length - t]?).map (Site.bits bb)).getD 0

/-- The number of the block at the step with `t` steps left: `0` but at a later block of a
stream. -/
def blkAt (sites : List Site) (t : ℕ) : ℕ := ((sites[sites.length - t]?).map Site.blk).getD 0

/-- The step with `t` steps left is a digest round, and none is outside the schedule. -/
def digAt (sites : List Site) (t : ℕ) : Bool :=
  ((sites[sites.length - t]?).map Site.dig).getD false

/-- Sites without a digest round have none at any step. -/
theorem digAt_of_dig {sites : List Site} (h : ∀ s ∈ sites, s.dig = false) (t : ℕ) :
    digAt sites t = false := by
  unfold digAt
  cases hs : sites[sites.length - t]? with
  | none => rfl
  | some s => exact h s (List.mem_of_getElem? hs)

/-- The stage of a list of sites: its steps, the bytes of its samples, the bits of its searches,
the numbers of the blocks of its streams and its digest rounds. -/
def stageOf (sites : List Site) : WStage :=
  { steps := sites.map (Site.step m bb), len := lenAt sites, bits := bitsAt bb sites,
    blk := blkAt sites, dig := digAt sites }

/-- **The stage of sites without a digest round is the stage that it was before the
constructor `Site.digest`**: the field `dig` is false everywhere, its default. -/
theorem stageOf_of_dig {sites : List Site} (h : ∀ s ∈ sites, s.dig = false) :
    stageOf m bb sites =
      { steps := sites.map (Site.step m bb), len := lenAt sites, bits := bitsAt bb sites,
        blk := blkAt sites } := by
  have e : digAt sites = fun _ => false := funext fun t => digAt_of_dig h t
  rw [stageOf, e]

variable {bb}

/-- On good sites every sample has at least one byte and fewer than `2 ^ 64`; outside the
schedule the default `32` does too. The byte-count conditions of `WStage.Valid`, used in
`stageOf_valid` and for the first stage in `keyWorkChains_valid` and
`recoveryWorkChains_valid`. -/
theorem lenAt_ok {sites : List Site} (h : ∀ s ∈ sites, s.good = true) (t : ℕ) :
    lenAt sites t ≠ 0 ∧ lenAt sites t < 2 ^ 64 := by
  unfold lenAt
  cases hs : sites[sites.length - t]? with
  | none => simp
  | some s =>
    have hg := h s (List.mem_of_getElem? hs)
    cases s with
    | sample n =>
      simp only [Site.good, decide_eq_true_eq] at hg
      simp only [Option.map_some, Option.getD_some, Site.len]
      exact ⟨hg.1, lt_of_le_of_lt hg.2 (by norm_num)⟩
    | more i n =>
      simp only [Site.good, decide_eq_true_eq] at hg
      simp only [Option.map_some, Option.getD_some, Site.len]
      exact ⟨hg.2.1, lt_of_le_of_lt hg.2.2 (by norm_num)⟩
    | _ => simp [Site.len]

/-- On good sites every block number fits 4 bytes. The block condition of `WStage.Valid`; see
`lenAt_ok`. -/
theorem blkAt_lt {sites : List Site} (h : ∀ s ∈ sites, s.good = true) (t : ℕ) :
    blkAt sites t < 2 ^ 32 := by
  unfold blkAt
  cases hs : sites[sites.length - t]? with
  | none => simp
  | some s =>
    have hg := h s (List.mem_of_getElem? hs)
    cases s with
    | more i n =>
      simp only [Site.good, decide_eq_true_eq] at hg
      simp only [Option.map_some, Option.getD_some, Site.blk, hg.1]
      norm_num
    | _ => simp [Site.blk]

/-- On good sites every search has fewer than `2 ^ 32` bits, when the bits `bb` of the searches
of the opening do. The bits condition of `WStage.Valid`; see `lenAt_ok`. -/
theorem bitsAt_lt (hbb : ∀ i, bb i < 2 ^ 32) {sites : List Site}
    (h : ∀ s ∈ sites, s.good = true) (t : ℕ) : bitsAt bb sites t < 2 ^ 32 := by
  unfold bitsAt
  cases hs : sites[sites.length - t]? with
  | none => simp
  | some s =>
    have hg := h s (List.mem_of_getElem? hs)
    cases s with
    | compact b =>
      simp only [Site.good, decide_eq_true_eq] at hg
      simp only [Option.map_some, Option.getD_some, Site.bits]
      exact lt_of_le_of_lt hg (by norm_num)
    | beep i => simpa [Site.bits] using hbb i
    | _ => simp [Site.bits]

/-- The stage of a list of good sites is valid, if the bits of the searches of the opening fit
4 bytes. -/
theorem stageOf_valid (hbb : ∀ i, bb i < 2 ^ 32) {sites : List Site}
    (h : ∀ s ∈ sites, s.good = true) : (stageOf m bb sites).Valid :=
  ⟨fun t => (lenAt_ok h t).1, fun t => (lenAt_ok h t).2, fun t => bitsAt_lt hbb h t,
    fun t => blkAt_lt h t⟩

end Steps

/-! ## The table of the step list -/

/-- The bits of the search before a challenge of `k` coordinates: `ilog2(3 k - 1) + 1`
(`pcs/mod.rs:543`). -/
def challengeBits (k : ℕ) : ℕ := Nat.log2 (3 * k - 1) + 1

/-- `Exchange::challenge(k)` (`pcs/mod.rs:536-569`): nothing for `k = 0`; otherwise a search
of `challengeBits k` bits and `k` samples of 16 bytes. -/
def challenge (k : ℕ) : List Site :=
  if k = 0 then [] else .compact (challengeBits k) :: List.replicate k (.sample 16)

/-- `Exchange::scalar` (`pcs/mod.rs:572-574`): `challenge(1)`, a search of 2 bits and one
sample. -/
def scalar : List Site := challenge 1

/-- `k` challenges of the Pallas base field (`proof/reductions/sumcheck.rs:20-24`, `:39-43`):
each is one squeeze of 64 bytes, the blocks `0` and `1` of one stream. -/
def pallas (k : ℕ) : List Site := (List.replicate k [Site.sample 64, .more 1 64]).flatten

/-- The searches and the samples of a step of the step list, in transcript order, by reading
the Rust. A sample of the Pallas base field is 64 bytes, two blocks of one stream (`pallas`),
of the quadratic extension and of the binary field 16 bytes, of a prime 8 bytes.
The comment of an entry is its location under `zakura-core/common/crates/hinoki/src`. -/
def labelSites (p : Profile) : Label → List Site
  | .slack => []
  -- `proof/prover.rs:66` (the search), `:67` (the batch challenge, `sumcheck.rs:39-43`).
  | .headerWork => .circuit :: pallas p.eqLog
  | .pallasLinear => []
  -- `proof/reductions/pallas_gate_sumcheck/mod.rs:204`, `masked_pallas.rs:219-230`.
  | .pallasRound _ => .circuit :: pallas 1
  | .terminalFactor _ _ => []
  -- `proof/reductions/masked_pallas.rs:274`: the challenge of a sacrifice, no search.
  | .productOperands _ _ => if p.batched then [] else pallas 1
  -- `proof/reductions/masked_pallas.rs:406`.
  | .projection => .circuit :: pallas 1
  -- `proof/reductions/masked_pallas.rs:302`: no search.
  | .batchMix => pallas p.batchRounds
  -- `proof/reductions/masked_pallas.rs:331`: no search.
  | .batchRound _ => pallas 1
  -- `proof/reductions/masked_pallas.rs:357`, `:274`: no search.
  | .batchTerminal => pallas 1
  -- `proof/reductions/masked_pallas.rs:371`.
  | .pallasFinal => .circuit :: pallas 1
  -- `proof/reductions/fp64_bit_sumcheck.rs:164`: no search.
  | .columns => List.replicate p.columns (.sample 16)
  -- `proof/reductions/sumcheck.rs:142` (the search), `:148` (the challenge).
  | .fp64Round _ => [.circuit, .sample 16]
  -- `proof/prover.rs:99-100`: no search.
  | .context => [.sample 32]
  | .folds => []
  -- `pcs/bitz/prime_fingerprints.rs:14-30`: no search.
  | .pallasQuotient => List.replicate 3 (.sample 8)
  | .fingerprintQuotients => []
  -- `pcs/bitz/mod.rs:587`: `challenge(columns_log + FOLD_LOG)`.
  | .coordinateQuotients => challenge (p.columnsLog + 2)
  -- `pcs/gkr/mod.rs:1138`.
  | .gkrRound _ _ => scalar
  -- `pcs/gkr/transcript_masks.rs:174`.
  | .gkrChildren _ => scalar
  -- `pcs/gkr/mod.rs:1038`.
  | .gkrJoin _ => scalar
  -- `pcs/gkr/transcript_masks.rs:208`: `challenge(self.checks.len())`. The number of checks
  -- is that of the step list.
  | .gkrFinish => challenge (4 * (p.rowsLog + 1))
  -- `proof/reductions/binary_sumcheck.rs:41`.
  | .gateBatch => challenge p.gateLog
  | .gateClaim => []
  -- `proof/reductions/binary_sumcheck.rs:91`.
  | .gateRound _ => scalar
  -- `pcs/gkr/transcript_masks.rs:174`.
  | .gateChildren => scalar
  -- `proof/reductions/binary_sumcheck.rs:116`.
  | .gateEta => scalar
  -- `pcs/gkr/transcript_masks.rs:208`: `challenge(self.checks.len())`, with 4 checks in the
  -- step list.
  | .gateFinish => challenge 4
  -- `proof/reductions/binary_sumcheck.rs:652-653`: no search.
  | .bindingSeed => [.sample 32]
  -- `pcs/mod.rs:449`: no search.
  | .batchBeta => [.sample 16]
  -- `pcs/ring_switch/mod.rs:423`.
  | .openingRound _ => scalar
  -- `pcs/ring_switch/trace_packing.rs:124` (`challenge(LANES)`), `:130` (`scalar`).
  | .trace => challenge p.lanes ++ scalar
  -- The seven steps of the products checked at one point, read in `zakura-core/common` pull
  -- request 1474 at `3d36b750e`. The masked operands and children have no challenge.
  | .productPair _ _ => []
  -- `proof/reductions/masked_pallas.rs:313-315`: the point, no search.
  | .pallasPoint => pallas 1
  | .pallasEvals => []
  | .gkrKids _ => []
  -- `pcs/gkr/transcript_masks.rs:357-409`: the point is a scalar with the work of
  -- `2 * M` for the `M = rowsLog + 1` layers, a search and one sample.
  | .gkrPoint => [.compact (challengeBits (2 * (p.rowsLog + 1))), .sample 16]
  | .gkrEvals => []
  -- `pcs/gkr/transcript_masks.rs:357-409`: `challenge(M + 3)`.
  | .gkrFinishPoint => challenge (p.rowsLog + 1 + 3)

/-- The sites of a list of steps. -/
def chainSites (p : Profile) (ls : List Label) : List Site := ls.flatMap (labelSites p)

/-- A challenge of `k` coordinates has `k` samples. -/
theorem challenge_samples (k : ℕ) : (challenge k).countP Site.isSample = k := by
  unfold challenge
  split_ifs with h
  · simp [h]
  · simp [Site.isSample, List.countP_replicate]

/-- `k` Pallas challenges have `2 * k` blocks. -/
theorem pallas_samples (k : ℕ) : (pallas k).countP Site.isSample = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pallas, List.replicate_succ, List.flatten_cons, List.countP_append, ← pallas, ih]
    simp only [List.countP_cons, List.countP_nil, Site.isSample, reduceIte]
    omega

/-- **The table has as many blocks of streams for a step as the step has rounds**, for every
profile: the rounds of the step for the numbers of samples `rustCnt` of the decoder of the
Rust. A Pallas challenge has two. -/
theorem labelSites_samples (p : Profile) (l : Label) :
    (labelSites p l).countP Site.isSample = (kind p l).rounds rustCnt := by
  cases l
  case productOperands g j =>
    simp only [labelSites, kind]
    split_ifs <;> rfl
  all_goals
    simp only [labelSites, kind, Kind.rounds, rustCnt, scalar, challenge_samples,
      pallas_samples, List.countP_nil, List.countP_append, List.countP_cons,
      List.countP_replicate, Site.isSample]
    try rfl

/-- The sites of a list of steps have as many samples as the steps have rounds. -/
theorem chainSites_samples (p : Profile) (ls : List Label) :
    (chainSites p ls).countP Site.isSample = nRounds (kind p) rustCnt ls := by
  induction ls with
  | nil => rfl
  | cons l r ih =>
    rw [chainSites, List.flatMap_cons, List.countP_append, labelSites_samples, ← chainSites, ih,
      nRounds, nRounds, List.map_cons, List.sum_cons]

/-! ## The opening -/

/-- The squeezes and the searches of the opening before the second commitment. Search `0` is
the work of the first batch (`pcs/beep/mod.rs:772`), before the squeezes of group `0`: `gamma`
(`:773`) and the points of fold `0` (`:790`). For fold `j` of level 0 the group `j + 1` has the
work of the fold (`:832`), the fold challenge (`:833`), the work of the batch (`:851`), and its
other squeezes: `gamma` (`:852`) and the points of the next fold. -/
def openSites₁ (G : Geometry) (K₀ K₁ : ℕ) : List Site :=
  .beep 0 :: List.replicate (groupWidth G K₀ K₁ 0) (.sample 16) ++
    (List.range G.lanes₀).flatMap fun j =>
      [.beep (2 * j + 1), .sample 16, .beep (2 * j + 2)] ++
        List.replicate (groupWidth G K₀ K₁ (j + 1) - 1) (.sample 16)

/-- The squeezes and the search of the opening between the second commitment and the first
opening: the points of the binding at the switch (`pcs/beep/mod.rs:886-887`), the work of the
queries (`:908`), and the squeezes of the loop of the positions of level 0 (`:909`). -/
def openSites₂ (G : Geometry) (K₀ : ℕ) : List Site :=
  List.replicate G.switchPins (.sample 16) ++
    .beep (2 * G.lanes₀ + 1) :: List.replicate K₀ (.sample 16)

/-- The squeezes and the searches of the opening after the first opening: the work of the batch
at the switch (`pcs/beep/mod.rs:953`) before `gamma` (`:954`) and the points of fold `0` of
level 1; the folds of level 1 as those of level 0; and the work of the queries (`:908`) before
the loop of the positions of level 1. -/
def openSites₃ (G : Geometry) (K₀ K₁ : ℕ) : List Site :=
  .beep (2 * G.lanes₀ + 2) ::
      List.replicate (groupWidth G K₀ K₁ (G.lanes₀ + 3)) (.sample 16) ++
    ((List.range G.lanes₁).flatMap fun j =>
      [.beep (2 * G.lanes₀ + 3 + 2 * j), .sample 16, .beep (2 * G.lanes₀ + 4 + 2 * j)] ++
        List.replicate (groupWidth G K₀ K₁ (G.lanes₀ + 4 + j) - 1) (.sample 16)) ++
    .beep (2 * G.lanes₀ + 2 * G.lanes₁ + 3) :: List.replicate K₁ (.sample 16)

/-! ## The layout for a geometry and the sites of a step list -/

/-- The sites of the three transcripts of the step list: the circuit transcript, the reduction
transcript and the ring-switch transcript. -/
structure StepSites where
  /-- The sites of the circuit transcript. -/
  circuit : List Site
  /-- The sites of the reduction transcript. -/
  reduction : List Site
  /-- The sites of the ring-switch transcript. -/
  ringSwitch : List Site

namespace StepSites

/-- All sites of the step list, in transcript order. -/
def all (T : StepSites) : List Site := T.circuit ++ T.reduction ++ T.ringSwitch

/-- The sites of the step list of a profile, by the table `labelSites`. -/
def ofProfile (p : Profile) : StepSites where
  circuit := chainSites p (pallasSteps p ++ bridgeSteps p)
  reduction := chainSites p (reductionSteps p)
  ringSwitch := chainSites p (ringSwitchSteps p)

/-- **The sizes of the sites of a step list.** Every site is good; the sites have `rounds`
blocks of streams; and the searches are, in some order, searches of the compact proof with
the bits `cb` and `nc` searches of the circuit transcript. Nothing is said of the order of
the sites or of the transcript a site is in. -/
structure Sized (T : StepSites) (rounds : ℕ) (cb : List ℕ) (nc : ℕ) : Prop where
  /-- Every site is good. -/
  good : ∀ s ∈ T.all, s.good = true
  /-- The number of blocks of streams. -/
  rounds : T.all.countP Site.isSample = rounds
  /-- The searches, up to order. -/
  searches : (T.all.filter fun s => !s.isSample).Perm
    (cb.map Site.compact ++ List.replicate nc Site.circuit)

/-- The sites of the step list of a profile are those of its schedule. -/
theorem ofProfile_all (p : Profile) : (ofProfile p).all = chainSites p (schedule p) := by
  simp only [all, ofProfile, chainSites, schedule, List.flatMap_cons, List.flatMap_append,
    labelSites, List.nil_append]

/-- **The sites of the step list of a profile have as many blocks of streams as the step list
has rounds**, for the numbers of samples `rustCnt` of the decoder of the Rust. -/
theorem ofProfile_samples (p : Profile) :
    (ofProfile p).all.countP Site.isSample = nRounds (kind p) rustCnt (schedule p) := by
  rw [ofProfile_all, chainSites_samples]

/-- The lead blocks of a list of sites are at most two for each block of a stream and those
of its searches. -/
theorem lead_sum_le (l : List Site) :
    (l.map Site.lead).sum ≤
      2 * l.countP Site.isSample + ((l.filter fun s => !s.isSample).map Site.lead).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons s r ih =>
    have hl : s.lead ≤ 2 := by cases s <;> simp only [Site.lead] <;> omega
    cases hs : s.isSample
    · rw [List.filter_cons_of_pos (by rw [hs]; rfl), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, List.countP_cons_of_neg (by rw [hs]; decide)]
      omega
    · rw [List.filter_cons_of_neg (by rw [hs]; decide), List.map_cons, List.sum_cons,
        List.countP_cons_of_pos hs]
      omega

/-- **The lead blocks of a step list with given sizes** are at most two for each block of a
stream and two for each search of the circuit transcript. -/
theorem Sized.lead_le {T : StepSites} {r nc : ℕ} {cb : List ℕ} (h : T.Sized r cb nc) :
    (T.all.map Site.lead).sum ≤ 2 * r + 2 * nc := by
  have h₁ := lead_sum_le T.all
  have h₂ : ((T.all.filter fun s => !s.isSample).map Site.lead).sum = 2 * nc := by
    have h0 : ((cb.map Site.compact).map Site.lead).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
        rfl
    rw [(h.searches.map _).sum_eq, List.map_append, List.sum_append, h0, List.map_replicate,
      List.sum_replicate, smul_eq_mul, Nat.zero_add, Nat.mul_comm]
    rfl
  rw [h.rounds, h₂] at h₁
  exact h₁

end StepSites

/-- **The sizes of the sites of the opening** at a geometry, for the caps `K₀`, `K₁` of the
loops of the positions and a wide challenge of `k` blocks. The sites of the three stages are
good and have `a₁`, `a₂`, `a₃` squeezes, with two lead blocks each; their searches are, in
some order, the `2 * lanes₀ + 2 * lanes₁ + 4` searches of the opening; the stages of the
decoder have the same numbers of squeezes; and no group has more than `k` squeezes. At a
closed geometry every field but `width` is decided by evaluation. -/
structure OpenSized (G : Geometry) (K₀ K₁ k a₁ a₂ a₃ : ℕ) : Prop where
  /-- Every site of the opening is good. -/
  good : (openSites₁ G K₀ K₁ ++ (openSites₂ G K₀ ++ openSites₃ G K₀ K₁)).all Site.good = true
  /-- The squeezes of the first stage. -/
  samples₁ : (openSites₁ G K₀ K₁).countP Site.isSample = a₁
  /-- The squeezes of the second stage. -/
  samples₂ : (openSites₂ G K₀).countP Site.isSample = a₂
  /-- The squeezes of the third stage. -/
  samples₃ : (openSites₃ G K₀ K₁).countP Site.isSample = a₃
  /-- The lead blocks of the first stage. -/
  lead₁ : ((openSites₁ G K₀ K₁).map Site.lead).sum = 2 * a₁
  /-- The lead blocks of the second stage. -/
  lead₂ : ((openSites₂ G K₀).map Site.lead).sum = 2 * a₂
  /-- The lead blocks of the third stage. -/
  lead₃ : ((openSites₃ G K₀ K₁).map Site.lead).sum = 2 * a₃
  /-- The searches of the opening, up to order. -/
  searches : (((openSites₁ G K₀ K₁).filter fun s => !s.isSample) ++
      (((openSites₂ G K₀).filter fun s => !s.isSample) ++
        ((openSites₃ G K₀ K₁).filter fun s => !s.isSample))).Perm
    ((List.range (2 * G.lanes₀ + 2 * G.lanes₁ + 4)).map Site.beep)
  /-- The squeezes of the first stage of the decoder. -/
  sum₁ : ∀ n, (RustDecoder.stage₁ G K₀ K₁ n).sum = n + a₁
  /-- The squeezes of the second stage of the decoder. -/
  sum₂ : (RustDecoder.stage₂ G K₀).sum = a₂
  /-- The squeezes of the third stage of the decoder. -/
  sum₃ : (RustDecoder.stage₃ G K₀ K₁).sum = a₃
  /-- A wide challenge holds every group. -/
  width : ∀ g, RustDecoder.groupWidth G K₀ K₁ g ≤ k

/-- The header samples at a geometry: `n₀` samples of the base reading, taken as 32 bytes
each, and the binding points (`pcs/beep/mod.rs:250-254`). -/
def headerSitesOf (pins n₀ : ℕ) : List Site :=
  List.replicate n₀ (.sample 32) ++ List.replicate pins (.sample 16)

/-- The sites of the first stage: the header, the three transcripts of the step list and the
opening before the second commitment. -/
def stage₁SitesOf (G : Geometry) (K₀ K₁ : ℕ) (T : StepSites) (n₀ : ℕ) : List Site :=
  headerSitesOf G.pins n₀ ++ T.circuit ++ T.reduction ++ T.ringSwitch ++ openSites₁ G K₀ K₁

/-- **The layout of the five chains for a geometry, caps and the sites of a step list**:
`rustWorkChains` whose schedules are: in the witness-binding chain, the header samples; in the
circuit chain, the reduction chain and the ring-switch chain, the sites `T`; and in the opening
chain the sites `openSites₁`, `openSites₂` and `openSites₃` of the three stages at `G` with the
caps `K₀`, `K₁`. `m` sets the caps of the model, `bb i` is the number of bits of search `i` of
the opening, and `n₀` the number of header samples of the base reading. `stmt`, `head`,
`post`, `postO₁`, `postO₂` and `frame` are those of `rustWorkChains`. `recoveryWorkChains` is
the layout at `Geometry.recovery`, the caps `64` and the sites of the table `labelSites`
(`recoveryWorkChains_eq`). For other sites `T` nothing here says that they are those of the
Rust. -/
def keyWorkChains (G : Geometry) (K₀ K₁ : ℕ) (T : StepSites) (m : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ)
    (stmt head : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8)) : WorkChainLayout :=
  (rustWorkChains ((headerSitesOf G.pins n₀).map (Site.step m bb))
    (T.circuit.map (Site.step m bb)) (T.reduction.map (Site.step m bb))
    (T.ringSwitch.map (Site.step m bb)) ((openSites₁ G K₀ K₁).map (Site.step m bb)) stmt head post
    postO₁ postO₂ frame (lenAt (stage₁SitesOf G K₀ K₁ T n₀))
    (bitsAt bb (stage₁SitesOf G K₀ K₁ T n₀)) (blkAt (stage₁SitesOf G K₀ K₁ T n₀))
    (stageOf m bb (openSites₂ G K₀)) (stageOf m bb (openSites₃ G K₀ K₁))).withDig₁
      (digAt (stage₁SitesOf G K₀ K₁ T n₀))

/-- **An upper bound on the blocks of a proof that are not blocks of squeezes**, from sizes:
two lead blocks for each of the `n` squeezes and each of the `nc` searches of the circuit
transcript; `1 + 2 ^ 16` blocks for each of the `ncb` searches of the compact proof;
`1 + 2 ^ bb i * m` for search `i` of the `nb` searches of the opening; and `1 + 2 ^ 10 * m` for
each search of the circuit transcript. -/
def keySearchBlocks (ncb nc nb m : ℕ) (bb : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * (n + nc) + (ncb * (1 + 2 ^ 16) +
    (((List.range nb).map fun i => 1 + 2 ^ bb i * m).sum + nc * (1 + 2 ^ 10 * m)))

section KeyLayout

variable (G : Geometry) (K₀ K₁ : ℕ) (T : StepSites) (m : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ)
  (stmt head : List (List UInt8))
  (post : Context → List (List UInt8) → List Block → List (List UInt8))
  (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔏" => keyWorkChains G K₀ K₁ T m bb n₀ stmt head post postO₁ postO₂ frame

/-- The schedule of the first stage is that of `stage₁SitesOf`. -/
theorem keyWorkChains_st₁ :
    (𝔏).st₁.steps = (stage₁SitesOf G K₀ K₁ T n₀).map (Site.step m bb) := by
  simp only [keyWorkChains, WorkChainLayout.withDig₁, rustWorkChains, stage₁SitesOf,
    List.map_append]

/-- The schedule of the second stage is that of `openSites₂`. -/
theorem keyWorkChains_st₂ : (𝔏).st₂.steps = (openSites₂ G K₀).map (Site.step m bb) := rfl

/-- The schedule of the third stage is that of `openSites₃`. -/
theorem keyWorkChains_st₃ : (𝔏).st₃.steps = (openSites₃ G K₀ K₁).map (Site.step m bb) := rfl

variable {T} in
/-- The sites of the first stage have no digest round if the sites of the step list have none:
the header samples and the sites of the opening are samples and searches. -/
theorem stage₁SitesOf_dig (hT : ∀ s ∈ T.all, s.dig = false) :
    ∀ s ∈ stage₁SitesOf G K₀ K₁ T n₀, s.dig = false := by
  intro s hs
  simp only [stage₁SitesOf, headerSitesOf, List.mem_append, List.mem_replicate] at hs
  rcases hs with ((((⟨-, rfl⟩ | ⟨-, rfl⟩) | hs) | hs) | hs) | hs
  · rfl
  · rfl
  · exact hT s (by simp only [StepSites.all, List.mem_append]; tauto)
  · exact hT s (by simp only [StepSites.all, List.mem_append]; tauto)
  · exact hT s (by simp only [StepSites.all, List.mem_append]; tauto)
  · simp only [openSites₁, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_replicate, List.mem_flatMap, List.mem_range] at hs
    rcases hs with rfl | ⟨-, rfl⟩ | ⟨j, -, rfl | rfl | rfl | ⟨-, rfl⟩⟩ <;> rfl

variable {T} in
/-- **`keyWorkChains` at sites without a digest round is the layout that it was before the
constructor `Site.digest`**: `rustWorkChains` at the schedules of the sites, with no digest
round in any stage. -/
theorem keyWorkChains_of_dig (hT : ∀ s ∈ T.all, s.dig = false) :
    (𝔏) =
      rustWorkChains ((headerSitesOf G.pins n₀).map (Site.step m bb))
        (T.circuit.map (Site.step m bb)) (T.reduction.map (Site.step m bb))
        (T.ringSwitch.map (Site.step m bb)) ((openSites₁ G K₀ K₁).map (Site.step m bb)) stmt head
        post postO₁ postO₂ frame (lenAt (stage₁SitesOf G K₀ K₁ T n₀))
        (bitsAt bb (stage₁SitesOf G K₀ K₁ T n₀)) (blkAt (stage₁SitesOf G K₀ K₁ T n₀))
        (stageOf m bb (openSites₂ G K₀)) (stageOf m bb (openSites₃ G K₀ K₁)) := by
  have h : digAt (stage₁SitesOf G K₀ K₁ T n₀) = fun _ => false :=
    funext fun t => digAt_of_dig (stage₁SitesOf_dig G K₀ K₁ n₀ hT) t
  rw [keyWorkChains, h]
  exact WorkChainLayout.withDig₁_false _ rfl

variable {G K₀ K₁ T} {k a₁ a₂ a₃ r nc : ℕ} {cb : List ℕ}

/-- The sites of the first stage are good: the header samples are good by computation, and the
other sites by the hypotheses on the step list (`hT`) and the opening (`OpenSized.good`). Feeds
`lenAt_ok`, `bitsAt_lt` and `blkAt_lt` in `keyWorkChains_valid`. -/
theorem stage₁SitesOf_good (hT : ∀ s ∈ T.all, s.good = true)
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) : ∀ s ∈ stage₁SitesOf G K₀ K₁ T n₀, s.good = true := by
  have h := List.all_eq_true.mp hO.good
  intro s hs
  simp only [stage₁SitesOf, headerSitesOf, List.mem_append, List.mem_replicate] at hs
  rcases hs with ((((⟨-, rfl⟩ | ⟨-, rfl⟩) | hs) | hs) | hs) | hs
  · rfl
  · rfl
  · exact hT s (by simp only [StepSites.all, List.mem_append]; tauto)
  · exact hT s (by simp only [StepSites.all, List.mem_append]; tauto)
  · exact hT s (by simp only [StepSites.all, List.mem_append]; tauto)
  · exact h s (by simp only [List.mem_append]; tauto)

/-- **The layout for a geometry is valid**, if the sites of the step list are good, the bits
of the searches of the opening fit 4 bytes and the statement, the head, the headers and the
framed messages are shorter than `2 ^ 64` bytes. -/
theorem keyWorkChains_valid (hT : ∀ s ∈ T.all, s.good = true)
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hbb : ∀ i, bb i < 2 ^ 32)
    (hstmt : ∀ x ∈ stmt, x.length < 2 ^ 64) (hhead : ∀ x ∈ head, x.length < 2 ^ 64)
    (hpost : ∀ k ms bs, ∀ x ∈ post k ms bs, x.length < 2 ^ 64)
    (hpostO₁ : ∀ ms bs, ∀ x ∈ postO₁ ms bs, x.length < 2 ^ 64)
    (hpostO₂ : ∀ ms bs, ∀ x ∈ postO₂ ms bs, x.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ x ∈ frame a, x.length < 2 ^ 64) : (𝔏).Valid :=
  have h := List.all_eq_true.mp hO.good
  (rustWorkChains_valid _ _ _ _ _ stmt head post postO₁ postO₂ frame _ _ _ _ _ hstmt hhead hpost
    hpostO₁ hpostO₂ hframe (fun t => lenAt_ok (stage₁SitesOf_good n₀ hT hO) t)
    (fun t => bitsAt_lt hbb (stage₁SitesOf_good n₀ hT hO) t)
    (fun t => blkAt_lt (stage₁SitesOf_good n₀ hT hO) t)
    (stageOf_valid m hbb fun s hs => h s (by simp only [List.mem_append]; tauto))
    (stageOf_valid m hbb fun s hs => h s (by simp only [List.mem_append]; tauto))).withDig₁ _

/-- **The schedules of the layout have one `coin` round for each squeeze**: in the first
stage the `n₀` header samples, the binding points, the `r` blocks of streams of the step list
and the `a₁` squeezes of the opening; `a₂` in the second; `a₃` in the third. -/
theorem keyWorkChains_coinCount (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hr : T.all.countP Site.isSample = r) :
    coinCount (𝔏).st₁.steps = n₀ + G.pins + r + a₁ ∧ coinCount (𝔏).st₂.steps = a₂ ∧
      coinCount (𝔏).st₃.steps = a₃ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [keyWorkChains_st₁, coinCount_map_step]
    simp only [StepSites.all, List.countP_append] at hr
    simp only [stage₁SitesOf, headerSitesOf, List.countP_append, List.countP_replicate,
      hO.samples₁, Site.isSample, reduceIte]
    omega
  · rw [keyWorkChains_st₂, coinCount_map_step, hO.samples₂]
  · rw [keyWorkChains_st₃, coinCount_map_step, hO.samples₃]

variable (cb nc) in
/-- The searches of given sizes, as sites, with their tests and caps, are those of
`searchSites`. -/
theorem searchSites_work (nb : ℕ) :
    (cb.map Site.compact ++ ((List.range nb).map Site.beep ++
        List.replicate nc Site.circuit)).filterMap (Site.work m bb) =
      searchSites cb nc m ((List.range nb).map bb) := by
  have h₁ : ∀ l : List ℕ, (l.map Site.compact).filterMap (Site.work m bb) =
      l.map fun b => (blake2sWorkOk b, 2 ^ 16) := fun l => by
    induction l with
    | nil => rfl
    | cons b r ih => simp [Site.work, ih]
  have h₂ : ∀ l : List ℕ, (l.map Site.beep).filterMap (Site.work m bb) =
      (l.map bb).map fun b => (blake2sWorkOk b, 2 ^ b * m) := fun l => by
    induction l with
    | nil => rfl
    | cons b r ih => simp [Site.work, ih]
  rw [searchSites, List.filterMap_append, List.filterMap_append, h₁, h₂,
    List.filterMap_replicate_of_some (f := Site.work m bb) (a := Site.circuit)
      (b := (circuitWorkOk, 2 ^ 10 * m)) rfl]

/-- **The searches of the layout are those of the sizes.** The searches of the three stages,
with their tests and caps, are in some order those of
`searchSites cb nc m ((List.range (2 * lanes₀ + 2 * lanes₁ + 4)).map bb)`: the hypothesis
`hsites` of `search_overflow_prob_le`. -/
theorem keyWorkChains_sites (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hs : (T.all.filter fun s => !s.isSample).Perm
      (cb.map Site.compact ++ List.replicate nc Site.circuit)) :
    (workSteps (𝔏).st₁.steps ++ (workSteps (𝔏).st₂.steps ++ workSteps (𝔏).st₃.steps)).Perm
      (searchSites cb nc m ((List.range (2 * G.lanes₀ + 2 * G.lanes₁ + 4)).map bb)) := by
  rw [keyWorkChains_st₁, keyWorkChains_st₂, keyWorkChains_st₃, workSteps_map_step,
    workSteps_map_step, workSteps_map_step, ← List.filterMap_append, ← List.filterMap_append,
    filterMap_work_filter, ← searchSites_work]
  refine List.Perm.filterMap _ ?_
  have hh : (headerSitesOf G.pins n₀).filter (fun s => !s.isSample) = [] := by
    simp [headerSitesOf, Site.isSample]
  have e : (stage₁SitesOf G K₀ K₁ T n₀ ++ (openSites₂ G K₀ ++ openSites₃ G K₀ K₁)).filter
      (fun s => !s.isSample) = (T.all.filter fun s => !s.isSample) ++
        (((openSites₁ G K₀ K₁).filter fun s => !s.isSample) ++
          (((openSites₂ G K₀).filter fun s => !s.isSample) ++
            ((openSites₃ G K₀ K₁).filter fun s => !s.isSample))) := by
    simp only [stage₁SitesOf, StepSites.all, List.filter_append, hh, List.nil_append,
      List.append_assoc]
  rw [e]
  refine (hs.append hO.searches).trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

/-- **The lead blocks of the layout** are at most two for each of the squeezes of the three
stages and for each search of the circuit transcript, for a step list with `r` blocks of
streams and `nc` searches of the circuit transcript. -/
theorem keyWorkChains_leadBlocks_le (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized r cb nc) :
    leadBlocks (𝔏).st₁.steps + (leadBlocks (𝔏).st₂.steps + leadBlocks (𝔏).st₃.steps) ≤
      2 * (n₀ + G.pins + r + a₁ + a₂ + a₃ + nc) := by
  have hl := hT.lead_le
  have hh : ((headerSitesOf G.pins n₀).map Site.lead).sum = 2 * n₀ + 2 * G.pins := by
    simp only [headerSitesOf, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, Site.lead, smul_eq_mul]
    omega
  have e : ((stage₁SitesOf G K₀ K₁ T n₀).map Site.lead).sum =
      2 * n₀ + 2 * G.pins + (T.all.map Site.lead).sum + 2 * a₁ := by
    simp only [stage₁SitesOf, StepSites.all, List.map_append, List.sum_append, hh, hO.lead₁]
    omega
  rw [keyWorkChains_st₁, keyWorkChains_st₂, keyWorkChains_st₃, leadBlocks_map_step,
    leadBlocks_map_step, leadBlocks_map_step, e, hO.lead₂, hO.lead₃]
  omega

/-- The seeds and the answers of the searches of the layout: `1 + 2 ^ 16` blocks for each
search of the compact proof, `1 + 2 ^ bb i * m` for search `i` of the opening, and
`1 + 2 ^ 10 * m` for each search of the circuit transcript. -/
theorem keyWorkChains_workBlocks (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hT : T.Sized r cb nc) :
    ((workSteps (𝔏).st₁.steps).map fun s => 1 + s.2).sum +
        (((workSteps (𝔏).st₂.steps).map fun s => 1 + s.2).sum +
          ((workSteps (𝔏).st₃.steps).map fun s => 1 + s.2).sum) =
      cb.length * (1 + 2 ^ 16) +
        (((List.range (2 * G.lanes₀ + 2 * G.lanes₁ + 4)).map fun i => 1 + 2 ^ bb i * m).sum +
          nc * (1 + 2 ^ 10 * m)) := by
  rw [← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    ((keyWorkChains_sites m bb n₀ stmt head post postO₁ postO₂ frame hO hT.searches).map _).sum_eq,
    searchSites, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have h₁ : ((cb.map fun b => (blake2sWorkOk b, 2 ^ 16)).map
      fun s : (Block → Bool) × ℕ => 1 + s.2).sum = cb.length * (1 + 2 ^ 16) := by
    rw [List.map_map]
    change (cb.map fun _ => 1 + 2 ^ 16).sum = _
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
  have h₂ : ((List.replicate nc (circuitWorkOk, 2 ^ 10 * m)).map
      fun s : (Block → Bool) × ℕ => 1 + s.2).sum = nc * (1 + 2 ^ 10 * m) := by
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [h₁, h₂, List.map_map, List.map_map]
  rfl

/-- **The blocks of the layout that are not blocks of `coin` rounds** are at most
`keySearchBlocks` of the sizes, with `n₀ + pins + r + a₁ + a₂ + a₃` squeezes: the lead blocks,
and a block for the seed and for each answer of every search. -/
theorem keyWorkChains_searchBlocks_le (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized r cb nc) :
    searchBlocks (𝔏).st₁.steps + (searchBlocks (𝔏).st₂.steps + searchBlocks (𝔏).st₃.steps) ≤
      keySearchBlocks cb.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) m bb
        (n₀ + G.pins + r + a₁ + a₂ + a₃) := by
  have h₁ := keyWorkChains_leadBlocks_le m bb n₀ stmt head post postO₁ postO₂ frame hO hT
  have h₂ := keyWorkChains_workBlocks m bb n₀ stmt head post postO₁ postO₂ frame hO hT
  rw [searchBlocks_eq_sum, searchBlocks_eq_sum, searchBlocks_eq_sum, keySearchBlocks, ← h₂]
  omega

end KeyLayout

/-! ## The layout of Recovery -/

/-- The profile of the schedule: Recovery with the gate groups `[2, 3, 4, 5, 3]`. The number of
unused committed bits changes no site. -/
def sitesProfile : Profile := Profile.recovery [2, 3, 4, 5, 3] 0

/-- The header samples: `n₀` samples of the base reading, taken as 32 bytes each, and the two
binding points (`pcs/beep/mod.rs:250-254`). -/
def headerSites (n₀ : ℕ) : List Site :=
  List.replicate n₀ (.sample 32) ++ List.replicate Geometry.recovery.pins (.sample 16)

/-- The sites of the circuit transcript: the masked Pallas reduction, the bridge and the
64-bit sumcheck. -/
def circuitSites : List Site :=
  chainSites sitesProfile (pallasSteps sitesProfile ++ bridgeSteps sitesProfile)

/-- The sites of the reduction transcript. -/
def reductionSites : List Site := chainSites sitesProfile (reductionSteps sitesProfile)

/-- The sites of the ring-switch transcript. -/
def ringSwitchSites : List Site := chainSites sitesProfile (ringSwitchSteps sitesProfile)

/-- The sites of the first stage: the header, the three transcripts of the step list and the
opening before the second commitment. -/
def stage₁Sites (n₀ : ℕ) : List Site :=
  headerSites n₀ ++ circuitSites ++ reductionSites ++ ringSwitchSites ++
    openSites₁ Geometry.recovery 64 64

/-- The layout of the five chains of Recovery with the searches of the Rust:
`rustWorkChains` whose schedules are: in the witness-binding chain, the header samples; in the
circuit chain, the reduction chain and the ring-switch chain, the sites `labelSites` of the
steps of the step list; and in the opening chain the sites `openSites₁`, `openSites₂` and
`openSites₃` of the three stages, at `Geometry.recovery` with the caps `64` of the loops of the
positions. `m` sets the caps of the model, `bb i` is the number of bits of search `i` of the
opening, and `n₀` the number of header samples of the base reading. The statement bytes, the
head `head` of the witness-binding chain and the opening chain, and the headers of the chains
are parameters. The module docstring says where this is not the transcript of the Rust. -/
def recoveryWorkChains (m : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ) (stmt head : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8)) : WorkChainLayout :=
  (rustWorkChains ((headerSites n₀).map (Site.step m bb)) (circuitSites.map (Site.step m bb))
    (reductionSites.map (Site.step m bb)) (ringSwitchSites.map (Site.step m bb))
    ((openSites₁ Geometry.recovery 64 64).map (Site.step m bb)) stmt head post postO₁ postO₂ frame
    (lenAt (stage₁Sites n₀)) (bitsAt bb (stage₁Sites n₀)) (blkAt (stage₁Sites n₀))
    (stageOf m bb (openSites₂ Geometry.recovery 64))
    (stageOf m bb (openSites₃ Geometry.recovery 64 64))).withDig₁ (digAt (stage₁Sites n₀))

section Layout

variable (m : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ) (stmt head : List (List UInt8))
  (post : Context → List (List UInt8) → List Block → List (List UInt8))
  (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- The schedule of the first stage is that of `stage₁Sites`. -/
theorem recoveryWorkChains_st₁ :
    (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₁.steps =
      (stage₁Sites n₀).map (Site.step m bb) := by
  simp only [recoveryWorkChains, WorkChainLayout.withDig₁, rustWorkChains, stage₁Sites,
    List.map_append]

/-- The schedule of the second stage is that of `openSites₂`. -/
theorem recoveryWorkChains_st₂ :
    (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₂.steps =
      (openSites₂ Geometry.recovery 64).map (Site.step m bb) := rfl

/-- The schedule of the third stage is that of `openSites₃`. -/
theorem recoveryWorkChains_st₃ :
    (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₃.steps =
      (openSites₃ Geometry.recovery 64 64).map (Site.step m bb) := rfl

/-- The sites of the step list and of the opening are good: a sample has between 1 and 64
bytes, a later block of a stream is block `1`, and a search of the compact proof has at most
64 bits. -/
theorem closedSites_good :
    (circuitSites ++ reductionSites ++ ringSwitchSites ++ openSites₁ Geometry.recovery 64 64 ++
      (openSites₂ Geometry.recovery 64 ++ openSites₃ Geometry.recovery 64 64)).all
        Site.good = true := by
  decide +kernel

/-- The sites of the first stage of Recovery are good, from `closedSites_good` and the header
samples. Feeds the first stage of `recoveryWorkChains_valid`. -/
theorem stage₁Sites_good : ∀ s ∈ stage₁Sites n₀, s.good = true := by
  have h := List.all_eq_true.mp closedSites_good
  intro s hs
  simp only [stage₁Sites, headerSites, List.mem_append, List.mem_replicate] at hs
  rcases hs with ((((⟨-, rfl⟩ | ⟨-, rfl⟩) | hs) | hs) | hs) | hs
  · rfl
  · rfl
  all_goals exact h s (by simp only [List.mem_append, hs, true_or, or_true])

/-- The sites of the second stage of the Recovery opening are good, by `closedSites_good`. -/
theorem openSites₂_good : ∀ s ∈ openSites₂ Geometry.recovery 64, s.good = true := fun s hs =>
  List.all_eq_true.mp closedSites_good s (by simp only [List.mem_append]; tauto)

/-- The sites of the third stage of the Recovery opening are good, by `closedSites_good`. -/
theorem openSites₃_good : ∀ s ∈ openSites₃ Geometry.recovery 64 64, s.good = true :=
  fun s hs => List.all_eq_true.mp closedSites_good s (by simp only [List.mem_append]; tauto)

/-- **The layout of Recovery with the searches of the Rust is valid**, if the bits of the
searches of the opening fit 4 bytes and the statement, the head, the headers and the framed
messages are shorter than `2 ^ 64` bytes. -/
theorem recoveryWorkChains_valid (hbb : ∀ i, bb i < 2 ^ 32)
    (hstmt : ∀ x ∈ stmt, x.length < 2 ^ 64) (hhead : ∀ x ∈ head, x.length < 2 ^ 64)
    (hpost : ∀ k ms bs, ∀ x ∈ post k ms bs, x.length < 2 ^ 64)
    (hpostO₁ : ∀ ms bs, ∀ x ∈ postO₁ ms bs, x.length < 2 ^ 64)
    (hpostO₂ : ∀ ms bs, ∀ x ∈ postO₂ ms bs, x.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ x ∈ frame a, x.length < 2 ^ 64) :
    (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).Valid :=
  (rustWorkChains_valid _ _ _ _ _ stmt head post postO₁ postO₂ frame _ _ _ _ _ hstmt hhead hpost
    hpostO₁ hpostO₂ hframe (fun t => lenAt_ok (stage₁Sites_good n₀) t)
    (fun t => bitsAt_lt hbb (stage₁Sites_good n₀) t)
    (fun t => blkAt_lt (stage₁Sites_good n₀) t) (stageOf_valid m hbb openSites₂_good)
    (stageOf_valid m hbb openSites₃_good)).withDig₁ _

/-- **The streams of the layout are those of the Rust**, in each transcript of the step list
and each stage of the opening: a sample of at most 32 bytes is block `0` of its stream, and
each of the Pallas challenges, of 64 bytes, is the blocks `0` and `1` of one stream. -/
theorem closedSites_streams :
    streamsOk circuitSites = true ∧ streamsOk reductionSites = true ∧
      streamsOk ringSwitchSites = true ∧
      streamsOk (openSites₁ Geometry.recovery 64 64) = true ∧
      streamsOk (openSites₂ Geometry.recovery 64) = true ∧
      streamsOk (openSites₃ Geometry.recovery 64 64) = true := by
  decide +kernel

/-! ### The squeezes -/

/-- The three transcripts of the step list have as many samples as the step list of Recovery
has rounds: `715`. -/
theorem stepSites_samples :
    (circuitSites ++ reductionSites ++ ringSwitchSites).countP Site.isSample = 715 := by
  have h : circuitSites ++ reductionSites ++ ringSwitchSites =
      chainSites sitesProfile (schedule sitesProfile) := by
    simp only [circuitSites, reductionSites, ringSwitchSites, chainSites, schedule,
      List.flatMap_cons, List.flatMap_append, labelSites, List.nil_append]
  rw [h, chainSites_samples]
  exact recovery_nRounds 0

/-- The squeezes of the opening at Recovery: `55`, `66` and `140` in the three stages. -/
theorem openSites_samples :
    (openSites₁ Geometry.recovery 64 64).countP Site.isSample = 55 ∧
      (openSites₂ Geometry.recovery 64).countP Site.isSample = 66 ∧
      (openSites₃ Geometry.recovery 64 64).countP Site.isSample = 140 := by
  decide +kernel

/-- **The schedules of the layout have one `coin` round for each squeeze of the stages of
Recovery**: `n₀ + 772` in the first stage, with `n₀ + 2` header samples, `715` samples of the
step list and `55` squeezes of the opening; `66` in the second; `140` in the third. -/
theorem recoveryWorkChains_coinCount :
    coinCount (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₁.steps =
        n₀ + 772 ∧
      coinCount (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₂.steps = 66 ∧
      coinCount (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₃.steps =
        140 := by
  obtain ⟨h₁, h₂, h₃⟩ := openSites_samples
  refine ⟨?_, ?_, ?_⟩
  · have hs := stepSites_samples
    rw [List.countP_append, List.countP_append] at hs
    rw [recoveryWorkChains_st₁, coinCount_map_step]
    simp only [stage₁Sites, headerSites, List.countP_append, List.countP_replicate, h₁,
      Site.isSample, reduceIte]
    change n₀ + 2 + _ + _ + _ + 55 = n₀ + 772
    omega
  · rw [recoveryWorkChains_st₂, coinCount_map_step, h₂]
  · rw [recoveryWorkChains_st₃, coinCount_map_step, h₃]

/-! ### The searches -/

/-- The searches of a Recovery proof as sites: the 356 searches of the compact proof with the
bits `hinokiCompactBits`, the 18 searches of the opening and the 40 of the circuit
transcript. -/
def canonSites : List Site :=
  hinokiCompactBits.map .compact ++ ((List.range 18).map .beep ++ List.replicate 40 .circuit)

/-- The searches of the step list and of the opening are, in some order, those of
`canonSites`. -/
theorem closedSites_perm :
    ((circuitSites.filter fun s => !s.isSample) ++ (reductionSites.filter fun s => !s.isSample) ++
        (ringSwitchSites.filter fun s => !s.isSample) ++
        ((openSites₁ Geometry.recovery 64 64).filter fun s => !s.isSample) ++
      (((openSites₂ Geometry.recovery 64).filter fun s => !s.isSample) ++
        ((openSites₃ Geometry.recovery 64 64).filter fun s => !s.isSample))).Perm
      canonSites := by
  decide +kernel

/-- The searches of `canonSites` with their tests and caps are those of `hinokiSites`. -/
theorem canonSites_work :
    canonSites.filterMap (Site.work m bb) = hinokiSites m ((List.range 18).map bb) := by
  have h₁ : ∀ l : List ℕ, (l.map Site.compact).filterMap (Site.work m bb) =
      l.map fun b => (blake2sWorkOk b, 2 ^ 16) := fun l => by
    induction l with
    | nil => rfl
    | cons b r ih => simp [Site.work, ih]
  have h₂ : ∀ l : List ℕ, (l.map Site.beep).filterMap (Site.work m bb) =
      (l.map bb).map fun b => (blake2sWorkOk b, 2 ^ b * m) := fun l => by
    induction l with
    | nil => rfl
    | cons b r ih => simp [Site.work, ih]
  rw [canonSites, hinokiSites, List.filterMap_append, List.filterMap_append, h₁, h₂,
    List.filterMap_replicate_of_some (f := Site.work m bb) (a := Site.circuit)
      (b := (circuitWorkOk, 2 ^ 10 * m)) rfl]

/-- **The searches of the layout are those of a Recovery proof.** The searches of the three stages
of `recoveryWorkChains`, with their tests and caps, are in some order those of
`hinokiSites m ((List.range 18).map bb)`: the 356 searches of the compact proof with the cap
`2 ^ 16` of the Rust, the 18 searches of the opening with the bits `bb i` and the cap
`2 ^ bb i * m`, and the 40 searches of the circuit transcript with the cap `2 ^ 10 * m`. This is the
hypothesis `hsites` of `hinoki_overflow_prob_le`. -/
theorem recoveryWorkChains_sites :
    (workSteps (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₁.steps ++
      (workSteps (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₂.steps ++
        workSteps (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₃.steps)).Perm
      (hinokiSites m ((List.range 18).map bb)) := by
  rw [recoveryWorkChains_st₁, recoveryWorkChains_st₂, recoveryWorkChains_st₃,
    workSteps_map_step, workSteps_map_step, workSteps_map_step, ← List.filterMap_append,
    ← List.filterMap_append, filterMap_work_filter, ← canonSites_work]
  refine List.Perm.filterMap _ ?_
  have hh : (headerSites n₀).filter (fun s => !s.isSample) = [] := by
    simp [headerSites, Site.isSample]
  simp only [stage₁Sites, List.filter_append, hh, List.nil_append]
  exact closedSites_perm

/-- The lead blocks of the sites of the step list and of the opening: `1538` in the first
stage, `132` in the second and `280` in the third. A squeeze has two and a search of the
circuit transcript two; a later block of a stream and a search on a digest have none. -/
theorem closedSites_lead :
    ((circuitSites ++ reductionSites ++ ringSwitchSites ++
        openSites₁ Geometry.recovery 64 64).map Site.lead).sum = 1538 ∧
      ((openSites₂ Geometry.recovery 64).map Site.lead).sum = 132 ∧
      ((openSites₃ Geometry.recovery 64 64).map Site.lead).sum = 280 := by
  decide +kernel

/-- **The lead blocks of the layout**: `2 * n₀ + 1954`, two for each of the `n₀ + 937`
squeezes and the 40 searches of the circuit transcript. The 41 Pallas challenges have one
squeeze each, of two blocks. -/
theorem recoveryWorkChains_leadBlocks :
    leadBlocks (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₁.steps +
        (leadBlocks (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₂.steps +
          leadBlocks (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₃.steps) =
      2 * n₀ + 1954 := by
  obtain ⟨h₁, h₂, h₃⟩ := closedSites_lead
  have e : stage₁Sites n₀ = headerSites n₀ ++ (circuitSites ++ reductionSites ++
      ringSwitchSites ++ openSites₁ Geometry.recovery 64 64) := by
    simp only [stage₁Sites, List.append_assoc]
  have hp : Geometry.recovery.pins = 2 := rfl
  have hh : ((headerSites n₀).map Site.lead).sum = 2 * n₀ + 4 := by
    simp only [headerSites, hp, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, Site.lead, smul_eq_mul]
    omega
  rw [recoveryWorkChains_st₁, recoveryWorkChains_st₂, recoveryWorkChains_st₃,
    leadBlocks_map_step, leadBlocks_map_step, leadBlocks_map_step, e, List.map_append,
    List.sum_append, hh, h₁, h₂, h₃]

/-- The seeds and the answers of the searches of the layout: `356 * (1 + 2 ^ 16)` blocks for
the compact proof, `1 + 2 ^ bb i * m` for search `i` of the opening, and
`40 * (1 + 2 ^ 10 * m)` for the circuit transcript. -/
theorem recoveryWorkChains_workBlocks :
    ((workSteps (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₁.steps).map
          fun s => 1 + s.2).sum +
        (((workSteps (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₂.steps).map
            fun s => 1 + s.2).sum +
          ((workSteps (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₃.steps).map
            fun s => 1 + s.2).sum) =
      356 * (1 + 2 ^ 16) + (((List.range 18).map fun i => 1 + 2 ^ bb i * m).sum +
        40 * (1 + 2 ^ 10 * m)) := by
  rw [← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    ((recoveryWorkChains_sites m bb n₀ stmt head post postO₁ postO₂ frame).map _).sum_eq,
    hinokiSites, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have h₁ : ((hinokiCompactBits.map fun b => (blake2sWorkOk b, 2 ^ 16)).map
      fun s : (Block → Bool) × ℕ => 1 + s.2).sum = 356 * (1 + 2 ^ 16) := by
    rw [List.map_map]
    change (hinokiCompactBits.map fun _ => 1 + 2 ^ 16).sum = _
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hinokiCompactBits_length]
  have h₂ : ((List.replicate 40 (circuitWorkOk, 2 ^ 10 * m)).map
      fun s : (Block → Bool) × ℕ => 1 + s.2).sum = 40 * (1 + 2 ^ 10 * m) := by
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [h₁, h₂, List.map_map, List.map_map]
  rfl

/-- **The blocks of the layout that are not blocks of `coin` rounds.** The three stages have
`2 * n₀ + 1954` lead blocks: the digest and the root of each squeeze and of the seed of each
search of the circuit transcript. For the seed and the answers of their searches they have
`356 * (1 + 2 ^ 16)` blocks for the compact proof, `1 + 2 ^ bb i * m` for search `i` of the
opening, and `40 * (1 + 2 ^ 10 * m)` for the circuit transcript. -/
theorem recoveryWorkChains_searchBlocks :
    searchBlocks (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₁.steps +
        (searchBlocks (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₂.steps +
          searchBlocks (recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame).st₃.steps) =
      2 * n₀ + 1954 + (356 * (1 + 2 ^ 16) +
        (((List.range 18).map fun i => 1 + 2 ^ bb i * m).sum + 40 * (1 + 2 ^ 10 * m))) := by
  rw [← recoveryWorkChains_leadBlocks m bb n₀ stmt head post postO₁ postO₂ frame,
    ← recoveryWorkChains_workBlocks m bb n₀ stmt head post postO₁ postO₂ frame,
    searchBlocks_eq_sum, searchBlocks_eq_sum, searchBlocks_eq_sum]
  omega

/-! ### Recovery as an instance of the layout for a geometry -/

/-- The sites of the step list of Recovery: those of the table `labelSites` at
`sitesProfile`. -/
def recoverySteps : StepSites := ⟨circuitSites, reductionSites, ringSwitchSites⟩

/-- The sites of the step list of Recovery are those of the profile `sitesProfile`. -/
theorem recoverySteps_eq : recoverySteps = StepSites.ofProfile sitesProfile := rfl

/-- **`recoveryWorkChains` is the layout for a geometry at Recovery**: `keyWorkChains` at
`Geometry.recovery`, the caps `64` and the sites `recoverySteps`. -/
theorem recoveryWorkChains_eq :
    recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame =
      keyWorkChains Geometry.recovery 64 64 recoverySteps m bb n₀ stmt head post postO₁ postO₂
        frame := rfl

/-- **`recoveryWorkChains` is the layout that it was before the constructor `Site.digest`**:
`rustWorkChains` at the schedules of its sites, which have no digest round. -/
theorem recoveryWorkChains_eq_rust :
    recoveryWorkChains m bb n₀ stmt head post postO₁ postO₂ frame =
      rustWorkChains ((headerSites n₀).map (Site.step m bb)) (circuitSites.map (Site.step m bb))
        (reductionSites.map (Site.step m bb)) (ringSwitchSites.map (Site.step m bb))
        ((openSites₁ Geometry.recovery 64 64).map (Site.step m bb)) stmt head post postO₁ postO₂
        frame (lenAt (stage₁Sites n₀)) (bitsAt bb (stage₁Sites n₀)) (blkAt (stage₁Sites n₀))
        (stageOf m bb (openSites₂ Geometry.recovery 64))
        (stageOf m bb (openSites₃ Geometry.recovery 64 64)) := by
  have h : recoverySteps.all.all (fun s => !s.dig) = true := by decide +kernel
  exact keyWorkChains_of_dig (T := recoverySteps) Geometry.recovery 64 64 m bb n₀ stmt head post
    postO₁ postO₂ frame fun s hs => by simpa using List.all_eq_true.mp h s hs

/-- **The sizes of the step list of Recovery**: `715` blocks of streams, the 356 searches of
the compact proof with the bits `hinokiCompactBits` and 40 searches of the circuit
transcript. -/
theorem recoverySteps_sized : recoverySteps.Sized 715 hinokiCompactBits 40 where
  good s hs := List.all_eq_true.mp closedSites_good s (by
    simp only [recoverySteps, StepSites.all, List.mem_append] at hs
    simp only [List.mem_append]
    tauto)
  rounds := stepSites_samples
  searches := by decide +kernel

/-- **The sizes of the opening at Recovery**, with the caps `64` and a wide challenge of `64`
blocks: `55`, `66` and `140` squeezes in the three stages, and 18 searches. -/
theorem recovery_openSized : OpenSized Geometry.recovery 64 64 64 55 66 140 where
  good := by decide +kernel
  samples₁ := openSites_samples.1
  samples₂ := openSites_samples.2.1
  samples₃ := openSites_samples.2.2
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (recovery_squeezes n).1
  sum₂ := (recovery_squeezes 0).2.1
  sum₃ := (recovery_squeezes 0).2.2.1
  width := (recovery_squeezes 0).2.2.2

end Layout

end Recovery

end PQZcash.Hinoki.ZK

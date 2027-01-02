module

public import PQZcash.Hinoki.ZK.TranscriptScript
public import PQZcash.Hinoki.ZK.WorkChains

@[expose] public section

/-!
# The chain of a stage of the model, step by step, as transcript operations

A stage of the model reads blocks, one for each oracle query, and `WStage.queryC` says which
query each block answers (`WorkChains.lean`). The transcript of the Rust is operations on a
state: a sample is one operation and three or four queries. This file says that, on a table,
the blocks of one step of the schedule are the answers that the operation gets, and that what
the step adds to the chain is what the operation adds to the transcript.

## Setting

`WStage.queryR` is `WStage.queryC` with the messages of the framer given by the number of
the round (`queryC_eq_queryR`, by `rfl`). `queryR` is the query of ONE chain: it has the
context `ctx`, the gate `gate` and the header `H0` of that chain. A stage has several chains
one after the other, and a block of a round of another chain answers a query of that chain.
So `WStage.Answered` takes a predicate `inC` on the number of steps left, which says that a
round belongs to the chain, and says of a list of blocks that each block of a round of the
chain is the answer of the table to the query after the blocks before it. Nothing is said
of the other blocks. With `inC` always true the statement is about a stage with one chain.

## Results

For blocks that are `Answered`, a chain whose state after `r` blocks is at the start of a
step of the chain (`inC`), inside its gate, with the steps `H` so far:

* `sample_of_coin`: a step `coin 2` with a sample of at most 32 bytes. If three more blocks
  were read, `Transcript.sample` on the transcript with the steps `H` and the messages of the
  framer at round `r` returns the first bytes of the third block, its transcript has the
  steps of the chain after the three blocks, and the schedule is at the next step.
* `sample_of_coin_two`: a step `coin 2` and a step `coin 0` that reads block `1` of the same
  stream, for a sample of 33 to 64 bytes: the same with four blocks.
* `digest_of_coin`: a digest round, a step `coin 0` at which the field `dig` of the stage
  holds (`WStage.digRound`). If one more block was read, it is `Transcript.digest` of the
  transcript with the steps `H` and the messages of the framer at round `r`. The chain after
  the round has one more entry than that transcript, `.sampled` of the block
  (`cstepH_coin_one`): the digest of the Rust leaves the transcript as it is.
* `circuitGrind_of_work`: a step `work 2 ok cap` of the circuit format, whose test is that
  of the circuit proof. If the search read its seed and `j` answers that fail and one that
  passes, with `j` below the cap, `Transcript.circuitGrind` with the cap of the step returns
  the nonce `j`, its transcript has the steps of the chain after these `j + 4` blocks, and
  the schedule is at the next step.
* `round_of_work_coin`: the two together, as the run of a script: the messages absorbed, a
  search and a sample of at most 32 bytes. This is the shape of one round of the Pallas
  gate sumcheck in the order of the Rust. It is not a round of the bit sumcheck of the
  circuit proof over the extension field of Fp64: there the Rust takes the challenge with
  `Fq2::sample`, a rejection loop, which is not an operation of `Script`.
* `wrun_coin_blocks`, `wrun_work_blocks`: the hypotheses of these on the blocks read follow
  when the schedule after all the blocks is not dead and has fewer steps left than at the
  step. They are about the schedule alone (`wrun`, which is the first component of `crunH`).

## What is not claimed

* Nothing about a search of the format of `grind` of the transcript, a sample of more than
  64 bytes, a step outside the gate of its chain, or the headers of a chain.
* Nothing about which messages the framer gives: they are the function `fr` of the round.
* Nothing about a run that stops inside a step or at a cap.
* No statement here composes these along a schedule, and none is about the games or about
  a run of the model: that the blocks of a run are `Answered` is a hypothesis here.
* Nothing about a search that reached its cap: the schedule is then dead, and
  `Transcript.circuitGrind` with that cap returns `none`. No lemma relates the two.
* The cap of the search is the cap of the step of the model. The Rust has none
  (`proof/reductions/sumcheck.rs:91`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open PQZcash.Oracle.MultiOracleComp (runTables runTables_bind runTables_pure)
open CompPoly.Bytes CompPoly.DelimitedCodec

namespace WStage

variable (W : WStage) (circ gate : ℕ → Bool) (ctx : Context) (H0 : List Transcript.Entry)
  (fr : ℕ → List (List UInt8)) (inC : ℕ → Prop) (O : blake2s.Tables)

/-! ## The query of a round, from the state of the chain -/

/-- The query of the round after the blocks `bs`: `queryC` with the messages of the framer
given by the number of the round. -/
def queryR (bs : List Block) : Context × List UInt8 :=
  match W.seedC circ bs with
  | some (p, k) => seedQuery ((bs[p]?.map blockSeed).getD []) k
  | none =>
    mainQuery ctx (W.digC circ bs)
      (H0 ++ chashed W.len W.blk circ gate W.steps fr bs) (W.sampleLen bs)

/-- `queryC` is `queryR` at the messages of its framer. -/
theorem queryC_eq_queryR (frame : Framer) (ms : List (List UInt8)) (bs : List Block) :
    W.queryC frame circ gate ctx H0 ms bs =
      W.queryR circ gate ctx H0 (frameAt frame W.steps ms bs) bs := rfl

/-- The query of a round as a function of the state `s` of the schedule, the steps `H` of
the chain and the blocks `pre` so far. -/
def queryS (s : WState Block) (H : List Transcript.Entry) (pre : List Block) :
    Context × List UInt8 :=
  match W.seedAt circ s with
  | some (p, k) => seedQuery ((pre[p]?.map blockSeed).getD []) k
  | none =>
    mainQuery ctx (isDigest s && !circ s.todo.length || W.digRound s)
      (H0 ++ (H ++ absorbs (fr s.len))) (if isDigest s then 32 else W.len s.todo.length)

variable {W circ gate ctx H0 fr inC O}

/-- **`queryS` of a stage without a digest round is the function that it was before the field
`dig`**: the second disjunct of its digest flag is then false. -/
theorem queryS_of_dig (h : ∀ t, W.dig t = false) (s : WState Block)
    (H : List Transcript.Entry) (pre : List Block) :
    W.queryS circ ctx H0 fr s H pre =
      match W.seedAt circ s with
      | some (p, k) => seedQuery ((pre[p]?.map blockSeed).getD []) k
      | none =>
        mainQuery ctx (isDigest s && !circ s.todo.length)
          (H0 ++ (H ++ absorbs (fr s.len))) (if isDigest s then 32 else W.len s.todo.length) := by
  rw [queryS, WStage.digRound_of_dig h, Bool.or_false]

/-- `queryR` after some blocks is `queryS` at the state of the chain after them. -/
theorem queryR_of_state {pre : List Block} {s : WState Block} {H : List Transcript.Entry}
    (hσ : crunH W.len W.blk circ gate W.steps fr pre = (s, H)) :
    W.queryR circ gate ctx H0 fr pre = W.queryS circ ctx H0 fr s H pre := by
  have hs : wrun W.steps pre = s := by
    rw [← crunH_fst (len := W.len) (blk := W.blk) (circ := circ) (gate := gate) W.steps fr pre,
      hσ]
  have hl : pre.length = s.len := by rw [← hs, wrun_len]
  unfold queryR queryS seedC digC sampleLen chashed
  rw [hs, hσ, hl]

variable (W circ gate ctx H0 fr inC O) in
/-- Each block of a round of the chain is the answer of the table to the query of its round.
`inC` says, of the number of steps of the schedule that are left at a round, that the round
belongs to the chain: a stage has several chains, each with its context, its gate and its
header, and a block of a round of another chain is the answer to a query of that chain, on
which this says nothing. -/
def Answered (bs : List Block) : Prop :=
  ∀ i (h : i < bs.length), inC (wrun W.steps (bs.take i)).todo.length →
    bs[i] = O .transcript (W.queryR circ gate ctx H0 fr (bs.take i))

/-- **One round of an answered run.** If the chain after `i` blocks has the state `s` and
the steps `H`, and the round belongs to the chain, block `i` is the answer to `queryS`
there, and the chain after `i + 1` blocks is one round `cstepH` further. -/
theorem Answered.round {bs : List Block} (ha : W.Answered circ gate ctx H0 fr inC O bs) {i : ℕ}
    (hi : i < bs.length) {s : WState Block} {H : List Transcript.Entry}
    (hσ : crunH W.len W.blk circ gate W.steps fr (bs.take i) = (s, H))
    (hin : inC s.todo.length) :
    bs[i] = O .transcript (W.queryS circ ctx H0 fr s H (bs.take i)) ∧
      crunH W.len W.blk circ gate W.steps fr (bs.take (i + 1)) =
        cstepH W.len W.blk circ gate fr (s, H) bs[i] := by
  have hs : wrun W.steps (bs.take i) = s := by
    rw [← crunH_fst (len := W.len) (blk := W.blk) (circ := circ) (gate := gate) W.steps fr
      (bs.take i), hσ]
  refine ⟨?_, ?_⟩
  · rw [ha i hi (by rw [hs]; exact hin), queryR_of_state hσ]
  · rw [List.take_succ_eq_append_getElem hi, crunH_append, hσ]
    rfl

/-! ## One round, by the state of the schedule

Each lemma evaluates `queryS` or `cstepH` at a state of a given shape. A step `coin 2` is
the three calls of a squeeze: the digest of the sample, the root of the stream, block `0`. -/

section Rounds

variable {rest : List (WStep Block)} {r : ℕ} {H : List Transcript.Entry} {pre : List Block}
  {b : Block}

/-- The first round of a `coin` step with lead blocks asks the digest of a sample, after the
messages of the framer. -/
theorem queryS_coin_first {lead : ℕ} (hl : lead ≠ 0) :
    W.queryS circ ctx H0 fr ⟨.coin lead :: rest, none, false, r⟩ H pre =
      (⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ : Transcript).sampleQuery
        (W.len (rest.length + 1)) := by
  simp only [queryS, seedAt, contDue, hl, decide_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, isDigest, digRound, Bool.false_and, Bool.or_false, mainQuery, List.length_cons]

/-- The first round of a `coin` step with lead blocks inside the gate adds the messages of
the framer. -/
theorem cstepH_coin_first {lead : ℕ} (hl : lead ≠ 0) (hg : gate (rest.length + 1) = true) :
    cstepH W.len W.blk circ gate fr (⟨.coin lead :: rest, none, false, r⟩, H) b =
      (⟨.coin lead :: rest, some (r, 0), false, r + 1⟩, H ++ absorbs (fr r)) := by
  simp only [cstepH, contDue, hl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    WState.step, WState.stopped, List.isEmpty_cons, Bool.or_self, chainAdd, List.length_cons,
    hg, workAdd, Option.isNone_none, seedAdd, seedDue, Bool.not_false, Bool.true_and,
    Bool.false_and, List.append_nil]

/-- The second round of a `coin 2` step asks the root of the stream on the digest, which is
the block before it. -/
theorem queryS_coin_root {p : ℕ} :
    W.queryS circ ctx H0 fr ⟨.coin 2 :: rest, some (p, 0), false, r⟩ H pre =
      (.streamRoot, (pre[p]?.map blockSeed).getD []) := by
  simp [queryS, seedAt, leadSeed, seedQuery]

/-- The second round of a `coin 2` step adds nothing. -/
theorem cstepH_coin_root {p : ℕ} :
    cstepH W.len W.blk circ gate fr (⟨.coin 2 :: rest, some (p, 0), false, r⟩, H) b =
      (⟨.coin 2 :: rest, some (p, 1), false, r + 1⟩, H) := by
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue]

/-- The third round of a `coin 2` step asks block `0` of the stream on its root, which is the
block before it. -/
theorem queryS_coin_block {p : ℕ} :
    W.queryS circ ctx H0 fr ⟨.coin 2 :: rest, some (p, 1), false, r⟩ H pre =
      (.streamBlock, (pre[p + 1]?.map blockSeed).getD [] ++ toListLE 4 0) := by
  simp [queryS, seedAt, leadSeed, seedQuery]

/-- The third round of a `coin 2` step inside the gate adds the sample: the first bytes of
its block. -/
theorem cstepH_coin_block {p : ℕ} (hg : gate (rest.length + 1) = true) :
    cstepH W.len W.blk circ gate fr (⟨.coin 2 :: rest, some (p, 1), false, r⟩, H) b =
      (⟨rest, none, false, r + 1⟩,
        H ++ [.sampled (b.toList.take (W.len (rest.length + 1)))]) := by
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue, hg]

/-- The round of a step `coin 0` that reads block `1` of the stream before it asks that
block on the root, two blocks back. -/
theorem queryS_cont (hb : W.blk (rest.length + 1) = 1) (hr : 2 ≤ r) :
    W.queryS circ ctx H0 fr ⟨.coin 0 :: rest, none, false, r⟩ H pre =
      (.streamBlock, (pre[r - 2]?.map blockSeed).getD [] ++ toListLE 4 1) := by
  have h2 : r - 1 - 1 = r - 2 := by omega
  simp [queryS, seedAt, contDue, WState.stopped, hb, hr, seedQuery, h2]

/-- The round of a step `coin 0` that reads block `1` of a stream, inside the gate, extends
the last sample of the chain by its block. -/
theorem cstepH_cont (hb : W.blk (rest.length + 1) = 1) (hr : 2 ≤ r)
    (hg : gate (rest.length + 1) = true) :
    cstepH W.len W.blk circ gate fr (⟨.coin 0 :: rest, none, false, r⟩, H) b =
      (⟨rest, none, false, r + 1⟩, extendLast H b (W.len (rest.length + 1))) := by
  simp [cstepH, contDue, WState.step, WState.stopped, hb, hr, hg]

/-- A digest round asks the digest of the chain, after the messages of the framer: the round
of a step `coin 0` that is no later block of a stream and at which `W.dig` holds. -/
theorem queryS_digest (hb : W.blk (rest.length + 1) = 0) (hd : W.dig (rest.length + 1) = true) :
    W.queryS circ ctx H0 fr ⟨.coin 0 :: rest, none, false, r⟩ H pre =
      (⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ : Transcript).digestQuery := by
  simp [queryS, seedAt, contDue, isDigest, digRound, mainQuery, hb, hd]

/-- The round of a step `coin 0` that is no later block of a stream, inside the gate, adds the
messages of the framer and the first bytes of its block as a sample. A digest round is such a
round: the field `dig` changes its query and not what it adds. -/
theorem cstepH_coin_one (hb : W.blk (rest.length + 1) = 0) (hg : gate (rest.length + 1) = true) :
    cstepH W.len W.blk circ gate fr (⟨.coin 0 :: rest, none, false, r⟩, H) b =
      (⟨rest, none, false, r + 1⟩,
        H ++ absorbs (fr r) ++ [.sampled (b.toList.take (W.len (rest.length + 1)))]) := by
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue, hb,
    hg]

variable {ok : Block → Bool} {cap : ℕ}

/-- The first round of a search of the circuit format with lead blocks asks the digest of a
sample of 32 bytes, after the messages of the framer. -/
theorem queryS_work_first (hc : circ (rest.length + 1) = true) :
    W.queryS circ ctx H0 fr ⟨.work 2 ok cap :: rest, none, false, r⟩ H pre =
      (⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ : Transcript).sampleQuery 32 := by
  simp [queryS, seedAt, contDue, isDigest, digRound, mainQuery, hc]

/-- The first round of a search inside the gate adds the messages of the framer. -/
theorem cstepH_work_first (hcap : cap ≠ 0) (hg : gate (rest.length + 1) = true) :
    cstepH W.len W.blk circ gate fr (⟨.work 2 ok cap :: rest, none, false, r⟩, H) b =
      (⟨.work 2 ok cap :: rest, some (r, 0), false, r + 1⟩, H ++ absorbs (fr r)) := by
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue, hg,
    hcap]

/-- The second round of a search with two lead blocks asks the root of the stream. -/
theorem queryS_work_root {p : ℕ} :
    W.queryS circ ctx H0 fr ⟨.work 2 ok cap :: rest, some (p, 0), false, r⟩ H pre =
      (.streamRoot, (pre[p]?.map blockSeed).getD []) := by
  simp [queryS, seedAt, leadSeed, seedQuery]

/-- The second round of a search with two lead blocks adds nothing. -/
theorem cstepH_work_root {p : ℕ} :
    cstepH W.len W.blk circ gate fr (⟨.work 2 ok cap :: rest, some (p, 0), false, r⟩, H) b =
      (⟨.work 2 ok cap :: rest, some (p, 1), false, r + 1⟩, H) := by
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue]

/-- The third round of a search with two lead blocks asks block `0` of the stream: its
answer is the seed. -/
theorem queryS_work_seed {p : ℕ} :
    W.queryS circ ctx H0 fr ⟨.work 2 ok cap :: rest, some (p, 1), false, r⟩ H pre =
      (.streamBlock, (pre[p + 1]?.map blockSeed).getD [] ++ toListLE 4 0) := by
  simp [queryS, seedAt, leadSeed, seedQuery]

/-- The round of the seed of a search of the circuit format, inside the gate, adds the seed
as a sample of 32 bytes. -/
theorem cstepH_work_seed {p : ℕ} (hg : gate (rest.length + 1) = true)
    (hc : circ (rest.length + 1) = true) :
    cstepH W.len W.blk circ gate fr (⟨.work 2 ok cap :: rest, some (p, 1), false, r⟩, H) b =
      (⟨.work 2 ok cap :: rest, some (p, 2), false, r + 1⟩, H ++ [.sampled (blockSeed b)]) := by
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue, hg,
    hc]

/-- The round of nonce `m` of a search of the circuit format asks the work hash of the
circuit proof on the seed, which is the third block of the step, and the nonce. -/
theorem queryS_work_answer {p m : ℕ} (hc : circ (rest.length + 1) = true) :
    W.queryS circ ctx H0 fr ⟨.work 2 ok cap :: rest, some (p, 2 + m), false, r⟩ H pre =
      (.circuitWork,
        (pre[p + 2]?.map blockSeed).getD [] ++ encodeU64 (UInt64.ofNat m).toNat) := by
  simp [queryS, seedAt, searchKind, hc, seedQuery, workQuery₂]

/-- An answer that fails the test, with a nonce left below the cap, adds nothing. -/
theorem cstepH_work_reject {p m : ℕ} (hno : ok b = false) (hm : m + 1 < cap) :
    cstepH W.len W.blk circ gate fr
        (⟨.work 2 ok cap :: rest, some (p, 2 + m), false, r⟩, H) b =
      (⟨.work 2 ok cap :: rest, some (p, 2 + m + 1), false, r + 1⟩, H) := by
  have h1 : 2 + m ≠ 1 := by omega
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue, hno,
    hm, h1]

/-- An answer that passes the test, inside the gate, ends the search and adds the nonce in
8 bytes. -/
theorem cstepH_work_accept {p m : ℕ} (hok : ok b = true) (hg : gate (rest.length + 1) = true) :
    cstepH W.len W.blk circ gate fr
        (⟨.work 2 ok cap :: rest, some (p, 2 + m), false, r⟩, H) b =
      (⟨rest, none, false, r + 1⟩, H ++ [.absorbed (encodeU64 (UInt64.ofNat m).toNat)]) := by
  have h1 : 2 + m ≠ 1 := by omega
  have h2 : 1 < 2 + m := by omega
  simp [cstepH, contDue, WState.step, WState.stopped, chainAdd, workAdd, seedAdd, seedDue, hok,
    hg, h1, h2]

end Rounds

/-! ## One step of the schedule as one operation -/

/-- The seed that a round reads at the position `p` of the blocks so far. -/
theorem seed_take {bs : List Block} {i p : ℕ} (hp : p < i) (hi : i ≤ bs.length) :
    ((bs.take i)[p]?.map blockSeed).getD [] = (bs[p]'(Nat.lt_of_lt_of_le hp hi)).toList := by
  rw [List.getElem?_take_of_lt hp, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hp hi)]
  rfl

/-- A later block of a stream extends the sample at the end of the chain. -/
theorem extendLast_snoc_sampled (L : List Transcript.Entry) (p : List UInt8) (b : Block)
    (n : ℕ) :
    extendLast (L ++ [.sampled p]) b n = L ++ [.sampled ((p ++ b.toList).take n)] := by
  simp only [extendLast, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    List.dropLast_concat]

section Steps

variable {bs : List Block} {rest : List (WStep Block)} {r : ℕ} {H : List Transcript.Entry}

/-- **A `coin 2` step with a sample of at most 32 bytes is `Transcript.sample`.** For
answered blocks, if the chain after `r` blocks is at such a step inside its gate, with the
steps `H`, and three more blocks were read: the sample of `W.len` bytes on the transcript
with the steps `H` and the messages of the framer at round `r` returns the first bytes of
the third block, its transcript has the steps of the chain after the three blocks, and the
schedule is at the next step. -/
theorem sample_of_coin (ha : W.Answered circ gate ctx H0 fr inC O bs)
    (hσ : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
      (⟨.coin 2 :: rest, none, false, r⟩, H))
    (hr : r + 3 ≤ bs.length) (hg : gate (rest.length + 1) = true) (hin : inC (rest.length + 1))
    (hn0 : 0 < W.len (rest.length + 1)) (hn : W.len (rest.length + 1) ≤ 32) :
    (Transcript.sample ⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ (W.len (rest.length + 1))).runTables
          O =
        ((bs[r + 2]'(by omega)).toList.take (W.len (rest.length + 1)),
          ⟨ctx, H0 ++ (H ++ absorbs (fr r) ++
            [.sampled ((bs[r + 2]'(by omega)).toList.take (W.len (rest.length + 1)))])⟩) ∧
      crunH W.len W.blk circ gate W.steps fr (bs.take (r + 3)) =
        (⟨rest, none, false, r + 3⟩,
          H ++ absorbs (fr r) ++
            [.sampled ((bs[r + 2]'(by omega)).toList.take (W.len (rest.length + 1)))]) := by
  obtain ⟨hd, h1⟩ := ha.round (i := r) (by omega) hσ hin
  rw [cstepH_coin_first (by decide) hg] at h1
  obtain ⟨hρ, h2⟩ := ha.round (i := r + 1) (by omega) h1 hin
  rw [cstepH_coin_root] at h2
  obtain ⟨hc, h3⟩ := ha.round (i := r + 2) (by omega) h2 hin
  rw [cstepH_coin_block hg] at h3
  rw [queryS_coin_first (by decide)] at hd
  rw [queryS_coin_root, seed_take (Nat.lt_succ_self r) (by omega)] at hρ
  rw [queryS_coin_block, seed_take (Nat.lt_succ_self (r + 1)) (by omega)] at hc
  refine ⟨?_, h3⟩
  rw [Transcript.runTables_sample_one O _ hn0 hn hd hρ hc, List.append_assoc H0]

/-- **A digest round is `Transcript.digest`.** For answered blocks, if the chain after `r`
blocks is at a step `coin 0` inside its gate that is no later block of a stream and at which
`W.dig` holds, with the steps `H`, and one more block was read: the digest of the transcript
with the steps `H` and the messages of the framer at round `r` is that block, and the schedule
is at the next step.

The chain after the block is NOT that transcript: it has one more entry, `.sampled` of the
first `W.len` bytes of the block, which `Transcript.digest` does not add (the Rust's `digest`
leaves the state as it is, `transcript/mod.rs:88` at common `2e9acf38a`). So this case composes
with a later step of the same chain only through that entry; at the sites of the Rust the
digest round is the last round of its chain. -/
theorem digest_of_coin (ha : W.Answered circ gate ctx H0 fr inC O bs)
    (hσ : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
      (⟨.coin 0 :: rest, none, false, r⟩, H))
    (hr : r + 1 ≤ bs.length) (hg : gate (rest.length + 1) = true) (hin : inC (rest.length + 1))
    (hb : W.blk (rest.length + 1) = 0) (hd : W.dig (rest.length + 1) = true) :
    (Transcript.digest ⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩).runTables O = bs[r]'(by omega) ∧
      crunH W.len W.blk circ gate W.steps fr (bs.take (r + 1)) =
        (⟨rest, none, false, r + 1⟩,
          H ++ absorbs (fr r) ++
            [.sampled ((bs[r]'(by omega)).toList.take (W.len (rest.length + 1)))]) := by
  obtain ⟨hq, h1⟩ := ha.round (i := r) (by omega) hσ hin
  rw [cstepH_coin_one hb hg] at h1
  rw [queryS_digest hb hd] at hq
  exact ⟨by rw [Transcript.runTables_digest, hq], h1⟩

/-- **A `coin 2` step and a step that reads block `1` of its stream are one sample of 33 to
64 bytes.** The two steps have the same number of bytes `n`; after four blocks the sample is
the first `n` bytes of the third and the fourth block. -/
theorem sample_of_coin_two (ha : W.Answered circ gate ctx H0 fr inC O bs) {n : ℕ}
    (hσ : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
      (⟨.coin 2 :: .coin 0 :: rest, none, false, r⟩, H))
    (hr : r + 4 ≤ bs.length) (hg₂ : gate (rest.length + 2) = true)
    (hg₁ : gate (rest.length + 1) = true) (hin₂ : inC (rest.length + 2))
    (hin₁ : inC (rest.length + 1)) (hb : W.blk (rest.length + 1) = 1)
    (hl₂ : W.len (rest.length + 2) = n) (hl₁ : W.len (rest.length + 1) = n)
    (hn0 : 32 < n) (hn : n ≤ 64) :
    (Transcript.sample ⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ n).runTables O =
        (((bs[r + 2]'(by omega)).toList ++ (bs[r + 3]'(by omega)).toList).take n,
          ⟨ctx, H0 ++ (H ++ absorbs (fr r) ++
            [.sampled
              (((bs[r + 2]'(by omega)).toList ++ (bs[r + 3]'(by omega)).toList).take n)])⟩) ∧
      crunH W.len W.blk circ gate W.steps fr (bs.take (r + 4)) =
        (⟨rest, none, false, r + 4⟩,
          H ++ absorbs (fr r) ++
            [.sampled
              (((bs[r + 2]'(by omega)).toList ++ (bs[r + 3]'(by omega)).toList).take n)]) := by
  have hg₂' : gate ((WStep.coin 0 :: rest).length + 1) = true := hg₂
  obtain ⟨hd, h1⟩ := ha.round (i := r) (by omega) hσ hin₂
  rw [cstepH_coin_first (by decide) hg₂'] at h1
  obtain ⟨hρ, h2⟩ := ha.round (i := r + 1) (by omega) h1 hin₂
  rw [cstepH_coin_root] at h2
  obtain ⟨hc, h3⟩ := ha.round (i := r + 2) (by omega) h2 hin₂
  rw [cstepH_coin_block hg₂'] at h3
  obtain ⟨hc', h4⟩ := ha.round (i := r + 3) (by omega) h3 hin₁
  rw [cstepH_cont hb (by omega) hg₁, extendLast_snoc_sampled] at h4
  rw [queryS_coin_first (by decide)] at hd
  rw [queryS_coin_root, seed_take (Nat.lt_succ_self r) (by omega)] at hρ
  rw [queryS_coin_block, seed_take (Nat.lt_succ_self (r + 1)) (by omega)] at hc
  rw [queryS_cont hb (by omega), show r + 3 - 2 = r + 1 from rfl,
    seed_take (show r + 1 < r + 3 by omega) (by omega)] at hc'
  have hlen : (WStep.coin 0 :: rest).length + 1 = rest.length + 2 := rfl
  rw [hlen, hl₂] at hd h4
  rw [hl₁, Transcript.take_toList_block _ hn0.le] at h4
  refine ⟨?_, h4⟩
  rw [Transcript.runTables_sample_two O _ hn0 hn hd hρ hc hc', List.append_assoc H0]

variable {ok : Block → Bool} {cap : ℕ}

/-- The rounds of a search of the circuit format after its seed: while the answers fail the
test and nonces are left, the chain does not change. -/
theorem search_rounds (ha : W.Answered circ gate ctx H0 fr inC O bs) {H₁ : List Transcript.Entry}
    {j : ℕ} (hσ : crunH W.len W.blk circ gate W.steps fr (bs.take (r + 3)) =
      (⟨.work 2 ok cap :: rest, some (r, 2), false, r + 3⟩, H₁))
    (hj : r + 3 + j < bs.length) (hcap : j < cap) (hin : inC (rest.length + 1))
    (hno : ∀ i (hi : i < j), ok (bs[r + 3 + i]'(by omega)) = false) :
    ∀ m, m ≤ j → crunH W.len W.blk circ gate W.steps fr (bs.take (r + 3 + m)) =
      (⟨.work 2 ok cap :: rest, some (r, 2 + m), false, r + 3 + m⟩, H₁)
  | 0, _ => hσ
  | m + 1, hm => by
    have ih := search_rounds ha hσ hj hcap hin hno m (Nat.le_of_succ_le hm)
    obtain ⟨-, h⟩ := ha.round (i := r + 3 + m) (by omega) ih hin
    rw [cstepH_work_reject (hno m hm) (by omega)] at h
    exact h

/-- **A search of the circuit format is `Transcript.circuitGrind`.** For answered blocks, if
the chain after `r` blocks is at a step `work 2 ok cap` of the circuit format inside its
gate, whose test is that of the circuit proof, and after the two lead blocks and the seed
the search read `j` answers that fail and one that passes, with `j` below the cap: the
search of the circuit proof with the cap `cap`, on the transcript with the steps `H` and the
messages of the framer at round `r`, returns the nonce `j`, its transcript has the steps of
the chain after these `j + 4` blocks (the seed as a sample of 32 bytes and the nonce in 8
bytes), and the schedule is at the next step. -/
theorem circuitGrind_of_work (ha : W.Answered circ gate ctx H0 fr inC O bs)
    (hσ : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
      (⟨.work 2 ok cap :: rest, none, false, r⟩, H))
    (hg : gate (rest.length + 1) = true) (hc : circ (rest.length + 1) = true)
    (hin : inC (rest.length + 1))
    (hok : ∀ b, ok b = decide (10 ≤ Transcript.leadingZeros 4 b)) {j : ℕ}
    (hj : r + 3 + j < bs.length) (hcap : j < cap)
    (hno : ∀ i (hi : i < j), ok (bs[r + 3 + i]'(by omega)) = false)
    (hacc : ok bs[r + 3 + j] = true) :
    (Transcript.circuitGrind ⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ cap).runTables O =
        some (j, ⟨ctx, H0 ++ (H ++ absorbs (fr r) ++
          [.sampled (bs[r + 2]'(by omega)).toList,
            .absorbed (encodeU64 (UInt64.ofNat j).toNat)])⟩) ∧
      crunH W.len W.blk circ gate W.steps fr (bs.take (r + 3 + j + 1)) =
        (⟨rest, none, false, r + 3 + j + 1⟩,
          H ++ absorbs (fr r) ++
            [.sampled (bs[r + 2]'(by omega)).toList,
              .absorbed (encodeU64 (UInt64.ofNat j).toNat)]) := by
  obtain ⟨hd, h1⟩ := ha.round (i := r) (by omega) hσ hin
  rw [cstepH_work_first (by omega) hg] at h1
  obtain ⟨hρ, h2⟩ := ha.round (i := r + 1) (by omega) h1 hin
  rw [cstepH_work_root] at h2
  obtain ⟨hs, h3⟩ := ha.round (i := r + 2) (by omega) h2 hin
  rw [cstepH_work_seed hg hc] at h3
  rw [queryS_work_first hc] at hd
  rw [queryS_work_root, seed_take (Nat.lt_succ_self r) (by omega)] at hρ
  rw [queryS_work_seed, seed_take (Nat.lt_succ_self (r + 1)) (by omega)] at hs
  have hrounds := search_rounds ha h3 hj hcap hin hno
  -- The answers are the work hashes of the circuit proof on the seed.
  have hans : ∀ m (hm : m ≤ j), bs[r + 3 + m]'(by omega) =
      O .transcript (Transcript.circuitWorkQuery (bs[r + 2]'(by omega)).toList
        (UInt64.ofNat m)) := by
    intro m hm
    obtain ⟨h, -⟩ := ha.round (i := r + 3 + m) (by omega) (hrounds m hm) hin
    rw [queryS_work_answer hc, seed_take (show r + 2 < r + 3 + m by omega) (by omega)] at h
    exact h
  obtain ⟨-, h4⟩ := ha.round (i := r + 3 + j) hj (hrounds j le_rfl) hin
  rw [cstepH_work_accept hacc hg] at h4
  refine ⟨?_, ?_⟩
  · have hsample := Transcript.runTables_sample_one O
      (⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ : Transcript) (by norm_num : 0 < 32) le_rfl hd hρ hs
    rw [Transcript.take_toList_block _ le_rfl] at hsample
    have hfirst := Transcript.runTables_firstNonce_of_first O
      (fun n => Transcript.circuitWorkQuery (bs[r + 2]'(by omega)).toList (UInt64.ofNat n))
      (fun a => decide (10 ≤ Transcript.leadingZeros 4 a)) hcap
      (fun i hi => by
        have := hno i hi
        rw [hok, hans i hi.le] at this
        exact this)
      (by
        have := hacc
        rw [hok, hans j le_rfl] at this
        exact this)
    rw [Transcript.runTables_circuitGrind, hsample, hfirst]
    simp only [Option.map_some, Transcript.absorb, List.append_assoc, List.cons_append,
      List.nil_append]
  · rw [h4]
    simp only [List.append_assoc, List.cons_append, List.nil_append, blockSeed]

/-- **A search and a sample, as the run of a script: the shape of one round of the Pallas
gate sumcheck.** For answered blocks, if the chain after `r` blocks is at a search of the
circuit format followed by a `coin 2` step with a sample of at most 32 bytes, both steps of
the chain inside its gate, and the search
accepted the nonce `j` below its cap, and the three blocks of the sample were read: the
script that absorbs the messages of the framer, searches, absorbs the messages of the
framer at the round after the search, and samples, run on the transcript with the steps `H`,
returns the nonce `j` and the first bytes of the last block, and its transcript has the
steps of the chain after these `j + 7` blocks. The Rust absorbs nothing between the search
and the sample of a round; here the framer decides that. -/
theorem round_of_work_coin (ha : W.Answered circ gate ctx H0 fr inC O bs)
    (hσ : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
      (⟨.work 2 ok cap :: .coin 2 :: rest, none, false, r⟩, H))
    (hg₂ : gate (rest.length + 2) = true) (hc : circ (rest.length + 2) = true)
    (hg₁ : gate (rest.length + 1) = true) (hin₂ : inC (rest.length + 2))
    (hin₁ : inC (rest.length + 1))
    (hok : ∀ b, ok b = decide (10 ≤ Transcript.leadingZeros 4 b)) {j : ℕ}
    (hj : r + 3 + j + 1 + 3 ≤ bs.length) (hcap : j < cap)
    (hno : ∀ i (hi : i < j), ok (bs[r + 3 + i]'(by omega)) = false)
    (hacc : ok (bs[r + 3 + j]'(by omega)) = true)
    (hn0 : 0 < W.len (rest.length + 1)) (hn : W.len (rest.length + 1) ≤ 32) :
    (Script.absorbAll (fr r) >>= fun _ => Script.circuitWork cap >>= fun m =>
        Script.absorbAll (fr (r + 3 + m + 1)) >>= fun _ =>
          Script.sample (W.len (rest.length + 1)) >>= fun x => pure (m, x)).runAt O
          ⟨ctx, H0 ++ H⟩ =
        some ((j, (bs[r + 3 + j + 1 + 2]'(by omega)).toList.take (W.len (rest.length + 1))),
          ⟨ctx, H0 ++ (H ++ absorbs (fr r) ++
            [.sampled (bs[r + 2]'(by omega)).toList,
              .absorbed (encodeU64 (UInt64.ofNat j).toNat)] ++
            absorbs (fr (r + 3 + j + 1)) ++
            [.sampled ((bs[r + 3 + j + 1 + 2]'(by omega)).toList.take
              (W.len (rest.length + 1)))])⟩) ∧
      crunH W.len W.blk circ gate W.steps fr (bs.take (r + 3 + j + 1 + 3)) =
        (⟨rest, none, false, r + 3 + j + 1 + 3⟩,
          H ++ absorbs (fr r) ++
            [.sampled (bs[r + 2]'(by omega)).toList,
              .absorbed (encodeU64 (UInt64.ofNat j).toNat)] ++
            absorbs (fr (r + 3 + j + 1)) ++
            [.sampled ((bs[r + 3 + j + 1 + 2]'(by omega)).toList.take
              (W.len (rest.length + 1)))]) := by
  obtain ⟨hgrind, hσ₁⟩ := circuitGrind_of_work ha hσ (rest := .coin 2 :: rest) hg₂ hc hin₂ hok
    (j := j) (by omega) hcap hno hacc
  obtain ⟨hsample, hσ₂⟩ := sample_of_coin ha hσ₁ hj hg₁ hin₁ hn0 hn
  refine ⟨?_, hσ₂⟩
  have e₁ : ({ (⟨ctx, H0 ++ H⟩ : Transcript) with
      history := H0 ++ H ++ (fr r).map Transcript.Entry.absorbed } : Transcript) =
      ⟨ctx, H0 ++ (H ++ absorbs (fr r))⟩ :=
    congrArg (Transcript.mk ctx) (List.append_assoc H0 H _)
  rw [Script.runAt_bind, Script.runAt_absorbAll, Option.bind_some, e₁, Script.runAt_bind,
    Script.runAt_circuitWork, hgrind, Option.bind_some, Script.runAt_bind,
    Script.runAt_absorbAll, Option.bind_some]
  have e₂ : ∀ L : List Transcript.Entry, ({ (⟨ctx, H0 ++ L⟩ : Transcript) with
      history := H0 ++ L ++ (fr (r + 3 + j + 1)).map Transcript.Entry.absorbed } :
        Transcript) = ⟨ctx, H0 ++ (L ++ absorbs (fr (r + 3 + j + 1)))⟩ := fun L =>
    congrArg (Transcript.mk ctx) (List.append_assoc H0 L _)
  rw [e₂, Script.runAt_bind, Script.runAt_sample, hsample, Option.bind_some, Script.runAt_pure]

end Steps

end WStage

/-! ## A run that got past a step read all its blocks

The theorems above ask that the blocks of the step were read, and for a search that an
answer passed below the cap. Both follow if the schedule after all the blocks is not dead
and has fewer steps left than at the step. These are statements about the schedule alone. -/

section Progress

variable {steps : List (WStep Block)} {bs : List Block} {rest : List (WStep Block)} {r : ℕ}

/-- The schedule after one more block. -/
theorem wrun_take_succ {i : ℕ} (hi : i < bs.length) :
    wrun steps (bs.take (i + 1)) = (wrun steps (bs.take i)).step bs[i] := by
  rw [List.take_succ_eq_append_getElem hi, wrun_append]
  rfl

/-- A schedule that is dead after some of the blocks is dead after all. -/
theorem wrun_dead_of_take {k : ℕ} (h : (wrun steps (bs.take k)).dead = true) :
    (wrun steps bs).dead = true := by
  have e : wrun steps bs = (bs.drop k).foldl WState.step (wrun steps (bs.take k)) := by
    rw [← wrun_append, List.take_append_drop]
  rw [e]
  exact foldl_step_dead h _

/-- The state after `k` blocks has read `k` blocks: `k` is at most the number of blocks. -/
theorem le_length_of_wrun_take {k : ℕ} {s : WState Block} (h : wrun steps (bs.take k) = s)
    (hl : s.len = k) : k ≤ bs.length := by
  have := wrun_len steps (bs.take k)
  rw [h, hl, List.length_take] at this
  omega

/-- **A run that got past a `coin 2` step read its three blocks.** -/
theorem wrun_coin_blocks (hσ : wrun steps (bs.take r) = ⟨.coin 2 :: rest, none, false, r⟩)
    (hend : (wrun steps bs).todo.length ≤ rest.length) : r + 3 ≤ bs.length := by
  have hr := le_length_of_wrun_take hσ rfl
  by_contra hlt
  have stuck : ∀ {k : ℕ} {s : WState Block}, wrun steps (bs.take k) = s → k = bs.length →
      s.todo = .coin 2 :: rest → False := by
    intro k s hs hk ht
    rw [hk, List.take_length] at hs
    rw [hs, ht, List.length_cons] at hend
    omega
  rcases Nat.lt_or_ge r bs.length with h0 | h0
  · have h1 := wrun_take_succ (steps := steps) h0
    rw [hσ] at h1
    have h1' : wrun steps (bs.take (r + 1)) = ⟨.coin 2 :: rest, some (r, 0), false, r + 1⟩ := by
      rw [h1]
      simp [WState.step, WState.stopped]
    rcases Nat.lt_or_ge (r + 1) bs.length with h2 | h2
    · have h3 := wrun_take_succ (steps := steps) h2
      rw [h1'] at h3
      have h3' : wrun steps (bs.take (r + 1 + 1)) =
          ⟨.coin 2 :: rest, some (r, 1), false, r + 1 + 1⟩ := by
        rw [h3]
        simp [WState.step, WState.stopped]
      exact stuck h3' (by omega) rfl
    · exact stuck h1' (by omega) rfl
  · exact stuck hσ (by omega) rfl

variable {ok : Block → Bool} {cap : ℕ}

/-- The search after its seed and `m` answers that fail, from where it is after `m` of
them: it ends at an answer that passes below the cap, if the run got past it. -/
theorem wrun_work_blocks_from (hend : (wrun steps bs).todo.length ≤ rest.length)
    (hdead : (wrun steps bs).dead = false) :
    ∀ (d m : ℕ), cap - m ≤ d → m < cap →
      wrun steps (bs.take (r + 3 + m)) =
        ⟨.work 2 ok cap :: rest, some (r, 2 + m), false, r + 3 + m⟩ →
      (∀ i, i < m → ∀ h : r + 3 + i < bs.length, ok bs[r + 3 + i] = false) →
      ∃ j, j < cap ∧ ∃ h : r + 3 + j < bs.length,
        (∀ i, i < j → ∀ h' : r + 3 + i < bs.length, ok bs[r + 3 + i] = false) ∧
          ok bs[r + 3 + j] = true
  | 0, m, hd, hm, _, _ => absurd hd (by omega)
  | d + 1, m, hd, hm, hs, hno => by
    have hle := le_length_of_wrun_take hs rfl
    rcases Nat.lt_or_ge (r + 3 + m) bs.length with hlt | hge
    · have h1 := wrun_take_succ (steps := steps) hlt
      rw [hs] at h1
      by_cases hacc : ok bs[r + 3 + m] = true
      · exact ⟨m, hm, hlt, hno, hacc⟩
      · rw [Bool.not_eq_true] at hacc
        have h3 : ¬ 2 + m < 2 := by omega
        rcases Nat.lt_or_ge (m + 1) cap with hm' | hm'
        · refine wrun_work_blocks_from hend hdead d (m + 1) (by omega) hm' ?_ ?_
          · rw [show r + 3 + (m + 1) = r + 3 + m + 1 from rfl, h1]
            simp [WState.step, WState.stopped, hacc, hm', h3]
            omega
          · intro i hi h
            rcases Nat.lt_or_ge i m with him | him
            · exact hno i him h
            · have e : i = m := by omega
              subst e
              exact hacc
        · have hd' : (wrun steps (bs.take (r + 3 + m + 1))).dead = true := by
            rw [h1]
            have h4 : ¬ m + 1 < cap := by omega
            simp [WState.step, WState.stopped, hacc, h4, h3]
          rw [wrun_dead_of_take hd'] at hdead
          exact absurd hdead (by decide)
    · have e : r + 3 + m = bs.length := by omega
      rw [e, List.take_length] at hs
      rw [hs, List.length_cons] at hend
      omega

/-- **A run that got past a search with two lead blocks read its seed and an answer that
passes, below the cap.** -/
theorem wrun_work_blocks (hσ : wrun steps (bs.take r) = ⟨.work 2 ok cap :: rest, none, false, r⟩)
    (hend : (wrun steps bs).todo.length ≤ rest.length)
    (hdead : (wrun steps bs).dead = false) :
    ∃ j, j < cap ∧ ∃ h : r + 3 + j < bs.length,
      (∀ i, i < j → ∀ h' : r + 3 + i < bs.length, ok bs[r + 3 + i] = false) ∧
        ok bs[r + 3 + j] = true := by
  have stuck : ∀ {k : ℕ} {s : WState Block}, wrun steps (bs.take k) = s → k = bs.length →
      s.todo = .work 2 ok cap :: rest → False := by
    intro k s hs hk ht
    rw [hk, List.take_length] at hs
    rw [hs, ht, List.length_cons] at hend
    omega
  have hr := le_length_of_wrun_take hσ rfl
  rcases Nat.lt_or_ge r bs.length with h0 | h0
  swap
  · exact (stuck hσ (by omega) rfl).elim
  have h1 := wrun_take_succ (steps := steps) h0
  rw [hσ] at h1
  have hcap : cap ≠ 0 := by
    rintro rfl
    have hd' : (wrun steps (bs.take (r + 1))).dead = true := by
      rw [h1]
      simp [WState.step, WState.stopped]
    rw [wrun_dead_of_take hd'] at hdead
    exact absurd hdead (by decide)
  have h1' : wrun steps (bs.take (r + 1)) =
      ⟨.work 2 ok cap :: rest, some (r, 0), false, r + 1⟩ := by
    rw [h1]
    simp [WState.step, WState.stopped, hcap]
  rcases Nat.lt_or_ge (r + 1) bs.length with h2 | h2
  swap
  · exact (stuck h1' (by omega) rfl).elim
  have h3 := wrun_take_succ (steps := steps) h2
  rw [h1'] at h3
  have h3' : wrun steps (bs.take (r + 1 + 1)) =
      ⟨.work 2 ok cap :: rest, some (r, 1), false, r + 1 + 1⟩ := by
    rw [h3]
    simp [WState.step, WState.stopped]
  rcases Nat.lt_or_ge (r + 1 + 1) bs.length with h4 | h4
  swap
  · exact (stuck h3' (by omega) rfl).elim
  have h5 := wrun_take_succ (steps := steps) h4
  rw [h3'] at h5
  have h5' : wrun steps (bs.take (r + 3 + 0)) =
      ⟨.work 2 ok cap :: rest, some (r, 2 + 0), false, r + 3 + 0⟩ := by
    rw [show r + 3 + 0 = r + 1 + 1 + 1 from rfl, h5]
    simp [WState.step, WState.stopped]
  exact wrun_work_blocks_from hend hdead cap 0 (by omega) (by omega) h5'
    (fun i hi => absurd hi (by omega))

end Progress

end PQZcash.Hinoki.ZK

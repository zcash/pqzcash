module

public import PQZcash.Hinoki.ZK.OpenWorkChains

@[expose] public section

/-!
# The rounds of a transcript chain with proofs of work

`OpenWorkLayout.lean` has the steps of one transcript whose stage has searches as rounds, for
the work hash of `grind`. The Rust has five transcripts, and the searches of its circuit
transcript have another format. This file has the steps of one chain of a stage, for both
formats, and the query of a round. `WorkChainsShape.lean` builds the layout on it.

## The Rust

* `grind` (`transcript/mod.rs:109-120`) finalizes the transcript to a digest (`:110`), hashes
  the digest, the bits and the nonces `0, 1, …` in the context of the opening work
  (`:85-94`), and absorbs the accepted nonce in 8 bytes (`:118`). The digest is not absorbed.
  The reduction, the ring switch and the opening use it (`pcs/mod.rs:536-569`).
* The search of the circuit transcript (`proof/reductions/sumcheck.rs:46-64`) samples 32
  bytes (`:47-48`), which the transcript absorbs as a sample (`transcript/mod.rs:67-73`),
  hashes them and the nonces in the context of the circuit work (`:49-57`), and absorbs the
  accepted nonce (`:62`).
* A sample (`transcript/mod.rs:67-73`, `suite.rs`, `expand` and `Reader`) is three kinds of
  calls: the digest of the state after a marker and the number of bytes; the root of a stream,
  on the digest; and block `i` of the stream, on the root and the index `i`. The first `n`
  bytes of the blocks are the sample, and the transcript absorbs them once. Every sample
  starts a new stream.

## The model

A stage has a schedule `List (WStep Block)`; its state after some blocks is `wrun`. The number
of steps of the schedule that are left names a round, since the number of blocks is random.

* `chainAdd`: the steps that a round adds to a chain. It is `workAdd` of
  `OpenWorkLayout.lean`, and the sample of 32 bytes at the round of the seed of a search of
  the circuit format (`seedAdd`). A chain has a gate, a set of numbers of steps left: a round
  adds to the chain only inside the gate. The gate of a chain holds from its first round on
  (`GateMono`).
* `frameAt`: the messages that the framer of a stage (`Framer`) gives at each round of a run.
  The first round of a step absorbs them, at a `coin` step and at a search. The chain reads
  them as a function `fr` of the number of the round, so its lemmas do not mention the framer;
  `frameAt_take` says that a framer reads the blocks before its round only.
* A later block of a stream is a step `coin 0` whose number `blk` is not `0` (`contDue`). Its
  round adds no step: it extends the last sample of the chain by its 32 bytes, cut at `len`
  (`extendLast`). A sample of 64 bytes is a step `coin 2` and then such a step with
  `blk = 1`. The framer is not consulted at that round: the Rust absorbs nothing between the
  blocks of a sample.
* `crunH`, `chashed`: the steps of a chain after some blocks, and what a main round hashes.
* `gateCut`: the number of blocks before the gate opened. The headers of a chain read the
  messages and the blocks before it.
* `WStage.queryC`: the query of a round. The first round of a step is a main round. It asks,
  after the messages of the framer at that round: the digest of the chain before a search of
  the format of `grind`, the digest of a sample of 32 bytes before a search of the circuit
  format, and the digest of a sample of `len` bytes at a `coin` step. At a digest round
  (`WStage.digRound`: a `coin` step without lead blocks at which the field `dig` of the stage
  holds) it asks the digest of the chain, with no marker of a sample: the digest that the Rust
  hands from one transcript to another. Every other round is
  seeded (`WStage.seedAt`): it asks
  `seedQuery` on the 32 bytes of an earlier block. After the digest of a sample it asks the
  root of the stream on the digest, and then block `0` on the root. A later block of a stream
  asks block `blk` on the root, which is `blk + 1` blocks back. An answer of a search asks the
  work hash on the seed, with the index `searchKind`.
* `roundOf`: the round of a seeded round as a function of the position of its seed and of its
  kind. Two seeded rounds with the same position and kind are therefore the same round.

## Results

* `chashed_take_lt`: two main rounds of a run inside the gate hash steps of different lengths,
  for any messages of the framer.
* `frameAt_atCoin`: what `Framer.atCoin` absorbs along a run, the layout with the message at
  the `coin` step.
* `cstepH_atCoin`, `chashed_atCoin`: one round of a chain and what a main round hashes in that
  layout, written out with no framer: the framed message of the prover at the first round of a
  `coin` step, and no message at a search. These say what the chains of `rustWorkChains` are.
* `gateCut_append`: the number of blocks before the gate opened does not change after it opened.
* `WStage.queryC_root`, `queryC_work`, `seedC_take_ne`, `mainQuery_take_ne`: what `OpenShape`
  asks of the rounds of one chain.
* `WStage.digC_of_dig`, `WStage.queryC_digest`: a stage without a digest round has the queries
  that it had before the field `dig`, and a digest round asks `Transcript.digestQuery`.

## The digest round and the chain

A digest round changes the query and nothing else. For the chain it is a `coin` step without
lead blocks as any other: it absorbs the messages of the framer and adds the entry `.sampled`
of the first `len` bytes of its block (`chainAdd`, unchanged). The Rust adds no such entry: its
`digest` does not change the transcript. The entry is what keeps `chashed_take_lt` true for
every schedule. Without it a round of the same chain after the digest round that absorbs
nothing would hash the same state, and a search of the format of `grind` there would ask the
same query, in the Rust too (`digest` and the first line of `grind` finalize the same state).
So the chain after a digest round is not a transcript of the Rust; in a layout whose digest
rounds end their chains no query hashes it. That a layout is such is not a law of
`WorkChainLayout.Valid`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

/-! ## The schedule along a run -/

section Machine

variable {B : Type}

/-- A block takes no step back onto the schedule. -/
theorem WState.todo_length_step_le (s : WState B) (b : B) :
    (s.step b).todo.length ≤ s.todo.length := by
  rcases s with ⟨todo, search, dead, len⟩
  by_cases hst : (WState.mk todo search dead len).stopped = true
  · simp [WState.step, hst]
  · rw [Bool.not_eq_true] at hst
    rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩ <;> rcases search with _ | ⟨p, k⟩ <;>
        simp only [WState.step, hst, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp

/-- The messages of a prover on the first blocks. -/
theorem take_msgsFrom (msg : List Block → List UInt8) : ∀ (bs pre : List Block) (c : ℕ),
    (msgsFrom msg pre bs).take c = msgsFrom msg pre (bs.take c)
  | [], _, c => by simp [msgsFrom]
  | _ :: _, _, 0 => by simp [msgsFrom]
  | b :: bs, pre, c + 1 => by
    simp only [msgsFrom, List.take_succ_cons, take_msgsFrom msg bs (pre ++ [b]) c]

/-- The prover sends one message per block. -/
theorem length_msgsFrom (msg : List Block → List UInt8) : ∀ (bs pre : List Block),
    (msgsFrom msg pre bs).length = bs.length
  | [], _ => rfl
  | b :: bs, pre => by simp only [msgsFrom, List.length_cons, length_msgsFrom msg bs (pre ++ [b])]

end Machine

/-! ## The steps of a chain -/

/-- A gate holds from some round on: with fewer steps left it still holds. -/
def GateMono (gate : ℕ → Bool) : Prop := ∀ t t', t' ≤ t → gate t = true → gate t' = true

/-- The gate that always holds is monotone: the gate of a chain that covers the whole stage. -/
theorem gateMono_true : GateMono fun _ => true := fun _ _ _ _ => rfl

section Steps

variable (len blk : ℕ → ℕ) (circ gate : ℕ → Bool)

/-- The round reads the seed of a search: its first round if the search has no lead blocks,
and the round after its lead blocks otherwise. -/
def seedDue (s : WState Block) : Bool :=
  !s.stopped && match s.todo, s.search with
    | .work lead _ _ :: _, none => decide (lead = 0)
    | .work lead _ _ :: _, some (_, k) => decide (k + 1 = lead)
    | _, _ => false

/-- The step that the round of the seed of a search of the circuit format adds: the 32 bytes
that the search sampled as its seed (`proof/reductions/sumcheck.rs:47-48`). A search of the
format of `grind` adds nothing there: its digest is not absorbed. `circ` reads the number of
steps that are left. -/
def seedAdd (s : WState Block) (b : Block) : List Transcript.Entry :=
  if seedDue s && circ s.todo.length then [.sampled (blockSeed b)] else []

/-- The steps that a round adds to a chain with the gate `gate`: those of `workAdd`, with the
messages `fa` of the framer at this round, and the seed of a search of the circuit format,
inside the gate, and nothing outside. -/
def chainAdd (s : WState Block) (fa : List (List UInt8)) (b : Block) : List Transcript.Entry :=
  if gate s.todo.length then workAdd len s fa b ++ seedAdd circ s b else []

/-- The round reads a later block of the stream of the squeeze before it: the step is a `coin`
step without lead blocks whose number `blk` is not `0`, after more than `blk` blocks. The
blocks before it are then the root of the stream and the blocks `0, …, blk - 1`, if the
schedule has this step after such a squeeze. -/
def contDue (s : WState Block) : Bool :=
  !s.stopped && s.search.isNone && decide (0 < blk s.todo.length) &&
    decide (blk s.todo.length + 1 ≤ s.len) &&
      match s.todo with
      | .coin lead :: _ => decide (lead = 0)
      | _ => false

/-- The steps of a chain after one more block of the stream of its last sample: the sample
with the 32 bytes of the block added, cut at `n` bytes. The Rust absorbs the bytes of a
sample once (`transcript/mod.rs:72`). -/
def extendLast (H : List Transcript.Entry) (b : Block) (n : ℕ) : List Transcript.Entry :=
  match H.getLast? with
  | some (.sampled p) => H.dropLast ++ [.sampled ((p ++ b.toList).take n)]
  | _ => H ++ [.sampled (b.toList.take n)]

/-- One round: the state of the schedule and the steps of the chain, after one more block.
`fr` gives the messages of the framer at each round, by the number of the round. A later block
of a stream extends the last sample of the chain and absorbs nothing, and every other round
adds the steps `chainAdd`. -/
def cstepH (fr : ℕ → List (List UInt8)) (s : WState Block × List Transcript.Entry)
    (b : Block) : WState Block × List Transcript.Entry :=
  (s.1.step b,
    if gate s.1.todo.length && contDue blk s.1 then extendLast s.2 b (len s.1.todo.length)
    else s.2 ++ chainAdd len circ gate s.1 (fr s.1.len) b)

/-- The state of the schedule `steps` and the steps that the rounds added to the chain with
the gate `gate`, after the blocks `bs`, with the messages `fr` of the framer at each round. -/
def crunH (steps : List (WStep Block)) (fr : ℕ → List (List UInt8)) (bs : List Block) :
    WState Block × List Transcript.Entry :=
  bs.foldl (cstepH len blk circ gate fr) (⟨steps, none, false, 0⟩, [])

/-- The steps that the main round after the blocks `bs` hashes, of those of its stage: the
steps of the chain so far and the messages of the framer at this round. A main round is the
first round of a step, so these messages are absorbed before the digest of a search or of a
sample is asked. -/
def chashed (steps : List (WStep Block)) (fr : ℕ → List (List UInt8)) (bs : List Block) :
    List Transcript.Entry :=
  (crunH len blk circ gate steps fr bs).2 ++ absorbs (fr bs.length)

/-- **The messages of the framer at each round of a stage.** At round `i` of the run on the
blocks `bs` with the messages `ms` of the prover, the framer reads the number of steps of the
schedule left after the first `i` blocks, the message of the prover at round `i`, and the
blocks of the `coin` rounds among the first `i` blocks. The chain absorbs the result at the
first round of a step (`workAdd`, `chashed`), and does not read it at the other rounds. -/
def frameAt (frame : Framer) (steps : List (WStep Block)) (ms : List (List UInt8))
    (bs : List Block) (i : ℕ) : List (List UInt8) :=
  frame (wrun steps (bs.take i)).todo.length (ms.getD i []) (coinsOf steps (bs.take i))

variable {len blk circ gate}

/-! ### The messages of the framer -/

/-- The messages of a short framer are short, for short messages of the prover. -/
theorem short_frameAt {frame : Framer} (hf : frame.Short) (steps : List (WStep Block))
    {ms : List (List UInt8)} (hms : ∀ a ∈ ms, a.length < 2 ^ 64) (bs : List Block) (i : ℕ) :
    ∀ x ∈ frameAt frame steps ms bs i, x.length < 2 ^ 64 :=
  hf _ _ _ (length_getD_lt hms i)

/-- The messages of the framer at the rounds up to round `i` of a run, computed from the first
`i` blocks and the messages of the prover up to that round, are those computed from the whole
run: a framer reads the blocks before its round only. -/
theorem frameAt_take (frame : Framer) (steps : List (WStep Block))
    (msg : List Block → List UInt8) {b : List Block} {i : ℕ} (hi : i < b.length) {k : ℕ}
    (hk : k ≤ i) :
    frameAt frame steps (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) k =
      frameAt frame steps (msgsFrom msg [] b) b k := by
  have h₁ := getD_msgsFrom_snoc msg (b.take i) [] (k := k) (by rw [List.length_take]; omega)
  have h₂ := getD_msgsFrom msg b [] (k := k) (by omega)
  simp only [List.nil_append] at h₁ h₂
  simp only [frameAt, h₁, h₂, List.take_take, Nat.min_eq_left hk]

/-- `Framer.atCoin` at a state whose steps left are the last steps of the schedule: the
messages `frame a`, unless the state is at a search. -/
theorem Framer.atCoin_of_suffix {steps : List (WStep Block)}
    (frame : List UInt8 → List (List UInt8)) {s : WState Block} (h : s.todo <:+ steps)
    (a : List UInt8) (coins : List Block) :
    Framer.atCoin steps frame s.todo.length a coins = if isDigest s then [] else frame a := by
  rcases s with ⟨todo, search, dead, n⟩
  obtain ⟨pre, rfl⟩ := h
  simp only [Framer.atCoin, isDigest, List.length_append, Nat.add_sub_cancel, List.drop_left]
  rcases todo with _ | ⟨st, rest⟩
  · rfl
  · rcases st with lead | ⟨lead, ok, cap⟩ <;> rfl

/-- **What `Framer.atCoin` absorbs along a run**: at round `i`, the messages `frame` of the
message of the prover at that round, unless the schedule is at a search, where it absorbs
nothing. With `workAdd_atCoin` this is the layout in which the message of the prover is
absorbed at the first round of a `coin` step and a search hashes no message. -/
theorem frameAt_atCoin (frame : List UInt8 → List (List UInt8)) (steps : List (WStep Block))
    (ms : List (List UInt8)) (bs : List Block) (i : ℕ) :
    frameAt (Framer.atCoin steps frame) steps ms bs i =
      if isDigest (wrun steps (bs.take i)) then [] else frame (ms.getD i []) :=
  Framer.atCoin_of_suffix frame (wrun_todo_suffix steps (bs.take i)) _ _

/-- `frameAt_atCoin` at the round after the blocks `bs` of a run that goes on with the blocks
`t`: the hypothesis of `cstepH_atCoin` at the state `wrun steps bs`. -/
theorem frameAt_atCoin_run (frame : List UInt8 → List (List UInt8)) (steps : List (WStep Block))
    (ms : List (List UInt8)) (bs t : List Block) :
    frameAt (Framer.atCoin steps frame) steps ms (bs ++ t) (wrun steps bs).len =
      if isDigest (wrun steps bs) then [] else frame (ms.getD bs.length []) := by
  rw [wrun_len, frameAt_atCoin, List.take_left' rfl]

/-- **One round of a chain with the message absorbed at the `coin` step only, written out.**
If the framer gives `frame a` at this round unless the schedule is at a search, the round adds
to the chain, inside the gate: the framed message at the first round of a `coin` step, and
with it the sample if the step has no lead blocks; the sample at the last round of a `coin`
step with lead blocks; the nonce at an accepted answer of a search; and the seed of a search
of the circuit format. No round of a search absorbs a message.

Along a run of a layout with `Framer.atCoin` the hypothesis holds with the message `a` of the
prover at the round (`frameAt_atCoin_run`), at each round of the fold `crunH` (`crunH_append`,
`crunH_fst`). With `chashed_atCoin` this says what the chains of `rustWorkChains` are, without
reference to a framer. -/
theorem cstepH_atCoin (frame : List UInt8 → List (List UInt8)) (fr : ℕ → List (List UInt8))
    (s : WState Block) (H : List Transcript.Entry) (a : List UInt8) (b : Block)
    (hfr : fr s.len = if isDigest s then [] else frame a) :
    cstepH len blk circ gate fr (s, H) b =
      (s.step b,
        if gate s.todo.length && contDue blk s then extendLast H b (len s.todo.length)
        else H ++
          if gate s.todo.length then
            (if s.stopped then [] else
              match s.todo, s.search with
              | .coin lead :: _, none =>
                if lead = 0 then
                  absorbs (frame a) ++ [.sampled (b.toList.take (len s.todo.length))]
                else absorbs (frame a)
              | .coin lead :: _, some (_, k) =>
                if k + 1 < lead then [] else [.sampled (b.toList.take (len s.todo.length))]
              | .work lead ok _ :: _, some (_, k) =>
                if k < lead then []
                else if ok b then [.absorbed (encodeU64 (UInt64.ofNat (k - lead)).toNat)] else []
              | _, _ => []) ++ seedAdd circ s b
          else []) := by
  simp only [cstepH, chainAdd, hfr, workAdd_atCoin]
  rfl

/-- **What a main round hashes with the message absorbed at the `coin` step only**: the steps
of the chain so far and, unless the round is the first round of a search, the framed message
of the prover at the round. A search hashes a transcript that does not hold the message that
follows it. -/
theorem chashed_atCoin (frame : List UInt8 → List (List UInt8)) (steps : List (WStep Block))
    (ms : List (List UInt8)) (bs : List Block) :
    chashed len blk circ gate steps (frameAt (Framer.atCoin steps frame) steps ms bs) bs =
      (crunH len blk circ gate steps (frameAt (Framer.atCoin steps frame) steps ms bs) bs).2 ++
        if isDigest (wrun steps bs) then [] else absorbs (frame (ms.getD bs.length [])) := by
  rw [chashed, frameAt_atCoin, List.take_length]
  split_ifs <;> rfl

/-- The rounds `cstepH` run the schedule as `WState.step` does: the steps of the chain do not
feed back into the state. Gives `crunH_fst`. -/
theorem foldl_cstepH_fst (fr : ℕ → List (List UInt8)) (bs : List Block)
    (s : WState Block × List Transcript.Entry) :
    (bs.foldl (cstepH len blk circ gate fr) s).1 = bs.foldl WState.step s.1 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]
    rfl

/-- The state of the schedule in `crunH` is `wrun`. -/
theorem crunH_fst (steps : List (WStep Block)) (fr : ℕ → List (List UInt8)) (bs : List Block) :
    (crunH len blk circ gate steps fr bs).1 = wrun steps bs :=
  foldl_cstepH_fst fr bs _

/-- The chain after `bs ++ t` is the chain after `bs` with the rounds of `t` run on it. -/
theorem crunH_append (steps : List (WStep Block)) (fr : ℕ → List (List UInt8))
    (bs t : List Block) :
    crunH len blk circ gate steps fr (bs ++ t) =
      t.foldl (cstepH len blk circ gate fr) (crunH len blk circ gate steps fr bs) := by
  rw [crunH, List.foldl_append]
  rfl

/-- `crunH` reads the messages of the framer at its rounds only. -/
theorem crunH_congr (steps : List (WStep Block)) {fr fr' : ℕ → List (List UInt8)}
    (bs : List Block) (h : ∀ k < bs.length, fr k = fr' k) :
    crunH len blk circ gate steps fr bs = crunH len blk circ gate steps fr' bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    have ih' := ih fun k hk => h k (by rw [List.length_append]; omega)
    rw [crunH_append, crunH_append, ih']
    simp only [List.foldl_cons, List.foldl_nil, cstepH]
    rw [crunH_fst, wrun_len, h bs.length (by simp)]

/-- `chashed` reads the messages of the framer up to those of its round only. -/
theorem chashed_congr (steps : List (WStep Block)) {fr fr' : ℕ → List (List UInt8)}
    (bs : List Block) (h : ∀ k ≤ bs.length, fr k = fr' k) :
    chashed len blk circ gate steps fr bs = chashed len blk circ gate steps fr' bs := by
  rw [chashed, chashed, crunH_congr steps bs fun k hk => h k hk.le, h bs.length le_rfl]

/-! ### The steps grow -/

/-- A later block of a stream takes no step off the chain. -/
theorem length_le_extendLast (H : List Transcript.Entry) (b : Block) (n : ℕ) :
    H.length ≤ (extendLast H b n).length := by
  unfold extendLast
  split
  · rename_i p hp
    have hne : H ≠ [] := by
      rintro rfl
      simp at hp
    rw [List.length_append, List.length_dropLast, List.length_singleton]
    have := List.length_pos_of_ne_nil hne
    omega
  · simp

/-- The length of the steps of the chain so far, and one more inside a step inside the
gate. -/
def cpot (gate : ℕ → Bool) (s : WState Block × List Transcript.Entry) : ℕ :=
  s.2.length + if s.1.search.isSome && gate s.1.todo.length then 1 else 0

/-- Inside the gate, the indicator of being in a search is at most the steps a round adds plus
the indicator after it: `workAdd_pot` with the gate, which stays open by `GateMono`. -/
theorem chainAdd_pot (hg : GateMono gate) (s : WState Block) (fa : List (List UInt8))
    (b : Block) :
    (if s.search.isSome && gate s.todo.length then 1 else 0) ≤
      (chainAdd len circ gate s fa b).length +
        if (s.step b).search.isSome && gate (s.step b).todo.length then 1 else 0 := by
  by_cases hgt : gate s.todo.length = true
  · have hgt' := hg _ _ (s.todo_length_step_le b) hgt
    have := workAdd_pot (len := len) s fa b
    simp only [chainAdd, hgt, hgt', ↓reduceIte, Bool.and_true, List.length_append]
    omega
  · simp [hgt]

/-- A main round inside the gate adds what it hashes, and then one more step or an open step,
unless the stage is dead after it. -/
theorem chainAdd_main (hg : GateMono gate) (s : WState Block) (fa : List (List UInt8))
    (b : Block) (hs : s.stopped = false) (hn : s.search = none)
    (hgt : gate s.todo.length = true) :
    (absorbs fa).length ≤ (chainAdd len circ gate s fa b).length ∧
      ((s.step b).dead = false →
        (absorbs fa).length + 1 ≤
          (chainAdd len circ gate s fa b).length +
            if (s.step b).search.isSome && gate (s.step b).todo.length then 1 else 0) := by
  have hgt' := hg _ _ (s.todo_length_step_le b) hgt
  obtain ⟨h₁, h₂⟩ := workAdd_main (len := len) s fa b hs hn
  simp only [chainAdd, hgt, hgt', ↓reduceIte, Bool.and_true, List.length_append]
  exact ⟨by omega, fun hd => by have := h₂ hd; omega⟩

/-- A later block of a stream is not inside a search. -/
theorem search_of_contDue {s : WState Block} (h : contDue blk s = true) : s.search = none := by
  simp only [contDue, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.1.1.2

/-- One round does not lower the potential `cpot`: a later block of a stream keeps the length
of the chain (`length_le_extendLast`), and every other round obeys `chainAdd_pot`. -/
theorem cpot_cstepH_le (hg : GateMono gate) (fr : ℕ → List (List UInt8))
    (s : WState Block × List Transcript.Entry) (b : Block) :
    cpot gate s ≤ cpot gate (cstepH len blk circ gate fr s b) := by
  by_cases hc : (gate s.1.todo.length && contDue blk s.1) = true
  · have hn := search_of_contDue (Bool.and_eq_true_iff.mp hc).2
    have := length_le_extendLast s.2 b (len s.1.todo.length)
    simp only [cpot, cstepH, hc, ↓reduceIte, hn, Option.isSome_none, Bool.false_and,
      Bool.false_eq_true, add_zero]
    omega
  · have := chainAdd_pot (len := len) (circ := circ) hg s.1 (fr s.1.len) b
    simp only [cpot, cstepH, hc, Bool.false_eq_true, ↓reduceIte, List.length_append]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left this _

/-- The potential `cpot` does not drop over any number of rounds. This gives the strict growth
of `length_chashed_lt`. -/
theorem cpot_foldl_le (hg : GateMono gate) (fr : ℕ → List (List UInt8)) (t : List Block)
    (s : WState Block × List Transcript.Entry) :
    cpot gate s ≤ cpot gate (t.foldl (cstepH len blk circ gate fr) s) := by
  induction t generalizing s with
  | nil => exact le_rfl
  | cons b t ih => exact (cpot_cstepH_le hg fr s b).trans (ih _)

/-- The steps of a chain never get shorter over later rounds. -/
theorem length_foldl_cstepH_le (fr : ℕ → List (List UInt8)) (t : List Block)
    (s : WState Block × List Transcript.Entry) :
    s.2.length ≤ (t.foldl (cstepH len blk circ gate fr) s).2.length := by
  induction t generalizing s with
  | nil => exact le_rfl
  | cons b t ih =>
    refine le_trans ?_ (ih _)
    simp only [cstepH]
    split_ifs
    · exact length_le_extendLast _ _ _
    · simp

/-- The steps of the chain after a main round: its block adds the steps `chainAdd`. -/
theorem crunH_snoc_main (steps : List (WStep Block)) (fr : ℕ → List (List UInt8))
    (bs : List Block) (b : Block) (hc : contDue blk (wrun steps bs) = false) :
    cstepH len blk circ gate fr (crunH len blk circ gate steps fr bs) b =
      ((wrun steps bs).step b,
        (crunH len blk circ gate steps fr bs).2 ++
          chainAdd len circ gate (wrun steps bs) (fr bs.length) b) := by
  simp only [cstepH, crunH_fst, wrun_len, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- What a main round inside the gate hashes is no longer than the steps after its block. -/
theorem length_chashed_le (hg : GateMono gate) {steps : List (WStep Block)}
    (fr : ℕ → List (List UInt8)) {bs : List Block} (b : Block) (t : List Block)
    (hs : (wrun steps bs).stopped = false) (hn : (wrun steps bs).search = none)
    (hc : contDue blk (wrun steps bs) = false)
    (hgt : gate (wrun steps bs).todo.length = true) :
    (chashed len blk circ gate steps fr bs).length ≤
      (crunH len blk circ gate steps fr (bs ++ b :: t)).2.length := by
  rw [crunH_append, List.foldl_cons]
  refine le_trans ?_ (length_foldl_cstepH_le fr t _)
  have := (chainAdd_main (len := len) (circ := circ) hg (wrun steps bs) (fr bs.length) b hs hn
    hgt).1
  rw [crunH_snoc_main steps fr bs b hc]
  simp only [chashed, List.length_append]
  omega

/-- What a main round inside the gate hashes is shorter than the steps at a later round
outside a step: a `coin` step added its sample, and a search its nonce. -/
theorem length_chashed_lt (hg : GateMono gate) {steps : List (WStep Block)}
    (fr : ℕ → List (List UInt8)) {bs : List Block} (b : Block) (t : List Block)
    (hs : (wrun steps bs).stopped = false) (hn : (wrun steps bs).search = none)
    (hc : contDue blk (wrun steps bs) = false)
    (hgt : gate (wrun steps bs).todo.length = true)
    (hd : (wrun steps (bs ++ b :: t)).dead = false)
    (hn' : (wrun steps (bs ++ b :: t)).search = none) :
    (chashed len blk circ gate steps fr bs).length <
      (crunH len blk circ gate steps fr (bs ++ b :: t)).2.length := by
  have hd' : ((wrun steps bs).step b).dead = false := by
    have := wrun_dead_append (steps := steps) (bs := bs ++ [b]) t (by simpa using hd)
    rwa [wrun_append] at this
  have h₁ := (chainAdd_main (len := len) (circ := circ) hg (wrun steps bs) (fr bs.length) b hs
    hn hgt).2 hd'
  have h₂ := cpot_foldl_le (len := len) (blk := blk) (circ := circ) hg fr t
    (cstepH len blk circ gate fr (crunH len blk circ gate steps fr bs) b)
  rw [← List.foldl_cons, ← crunH_append] at h₂
  rw [crunH_snoc_main steps fr bs b hc] at h₂
  simp only [cpot, crunH_fst, List.length_append, hn', Option.isSome_none,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero] at h₂
  simp only [chashed, List.length_append]
  omega

/-- **Two main rounds of a run inside the gate hash steps of different lengths.** The first
adds the messages that it hashes and at least one more step before the second, at a `coin` step
and at a search alike. -/
theorem chashed_take_lt (hg : GateMono gate) {steps : List (WStep Block)}
    (fr : ℕ → List (List UInt8)) {b : List Block} {i j : ℕ} (hij : i < j) (hj : j ≤ b.length)
    (hi : (wrun steps (b.take i)).stopped = false) (hni : (wrun steps (b.take i)).search = none)
    (hci : contDue blk (wrun steps (b.take i)) = false)
    (hgt : gate (wrun steps (b.take i)).todo.length = true)
    (hdj : (wrun steps (b.take j)).dead = false) (hnj : (wrun steps (b.take j)).search = none) :
    (chashed len blk circ gate steps fr (b.take i)).length <
      (chashed len blk circ gate steps fr (b.take j)).length := by
  obtain ⟨x, t, e⟩ := exists_take_eq_append_cons hij hj
  rw [e] at hdj hnj ⊢
  refine (length_chashed_lt hg fr x t hi hni hci hgt hdj hnj).trans_le ?_
  simp [chashed]

/-- What a main round of a run inside the gate hashes is no longer than the steps of the run. -/
theorem chashed_take_le (hg : GateMono gate) {steps : List (WStep Block)}
    (fr : ℕ → List (List UInt8)) {b : List Block} {i : ℕ} (hi' : i < b.length)
    (hi : (wrun steps (b.take i)).stopped = false) (hni : (wrun steps (b.take i)).search = none)
    (hci : contDue blk (wrun steps (b.take i)) = false)
    (hgt : gate (wrun steps (b.take i)).todo.length = true) :
    (chashed len blk circ gate steps fr (b.take i)).length ≤
      (crunH len blk circ gate steps fr b).2.length := by
  obtain ⟨x, t, e⟩ := exists_take_eq_append_cons hi' le_rfl
  rw [List.take_length] at e
  have := length_chashed_le (len := len) (blk := blk) (circ := circ) hg fr x t hi hni hci hgt
  rwa [← e] at this

/-- The same, strictly, if the run does not end dead or inside a step. -/
theorem chashed_take_lt_run (hg : GateMono gate) {steps : List (WStep Block)}
    (fr : ℕ → List (List UInt8)) {b : List Block} {i : ℕ} (hi' : i < b.length)
    (hi : (wrun steps (b.take i)).stopped = false) (hni : (wrun steps (b.take i)).search = none)
    (hci : contDue blk (wrun steps (b.take i)) = false)
    (hgt : gate (wrun steps (b.take i)).todo.length = true) (hd : (wrun steps b).dead = false)
    (hn : (wrun steps b).search = none) :
    (chashed len blk circ gate steps fr (b.take i)).length <
      (crunH len blk circ gate steps fr b).2.length := by
  obtain ⟨x, t, e⟩ := exists_take_eq_append_cons hi' le_rfl
  rw [List.take_length] at e
  rw [e] at hd hn
  have := length_chashed_lt (len := len) (blk := blk) (circ := circ) hg fr x t hi hni hci hgt
    hd hn
  rwa [← e] at this

/-! ### The steps are short -/

/-- The seed that a search of the circuit format adds is 32 bytes, so it is short. -/
theorem short_seedAdd (s : WState Block) (b : Block) : Short (seedAdd circ s b) := by
  unfold seedAdd
  split_ifs
  · refine Short.cons ?_ short_nil
    simp only [Transcript.Entry.payload, blockSeed, Vector.length_toList]
    omega
  · exact short_nil

/-- The steps a round adds are short when the messages of the framer are. A step of
`short_crunH`. -/
theorem short_chainAdd (s : WState Block) {fa : List (List UInt8)}
    (hfa : ∀ x ∈ fa, x.length < 2 ^ 64) (b : Block) :
    Short (chainAdd len circ gate s fa b) := by
  unfold chainAdd
  split_ifs
  · exact (short_workAdd s hfa b).append (short_seedAdd s b)
  · exact short_nil

/-- A sample of fewer than `2 ^ 64` bytes that a later block of its stream extends is
short. -/
theorem short_extendLast {H : List Transcript.Entry} (hH : Short H) (b : Block) {n : ℕ}
    (hn : n < 2 ^ 64) : Short (extendLast H b n) := by
  unfold extendLast
  split
  · refine Short.append (fun e he => hH e (List.mem_of_mem_dropLast he)) (Short.cons ?_ short_nil)
    simp only [Transcript.Entry.payload, List.length_take]
    omega
  · refine hH.append (Short.cons ?_ short_nil)
    simp only [Transcript.Entry.payload, List.length_take]
    omega

/-- The steps of a chain are short, when the messages of the framer are. -/
theorem short_crunH {fr : ℕ → List (List UInt8)} (hfr : ∀ k, ∀ x ∈ fr k, x.length < 2 ^ 64)
    (hlen : ∀ t, len t < 2 ^ 64) (steps : List (WStep Block)) (bs : List Block) :
    Short (crunH len blk circ gate steps fr bs).2 := by
  induction bs using List.reverseRecOn with
  | nil => exact short_nil
  | append_singleton bs b ih =>
    rw [crunH_append]
    simp only [List.foldl_cons, List.foldl_nil, cstepH]
    split_ifs
    · exact short_extendLast ih b (hlen _)
    · exact ih.append (short_chainAdd _ (hfr _) b)

/-- The steps that a main round hashes are short, when the messages of the framer are. -/
theorem short_chashed {fr : ℕ → List (List UInt8)} (hfr : ∀ k, ∀ x ∈ fr k, x.length < 2 ^ 64)
    (hlen : ∀ t, len t < 2 ^ 64) (steps : List (WStep Block)) (bs : List Block) :
    Short (chashed len blk circ gate steps fr bs) :=
  (short_crunH hfr hlen steps bs).append (short_absorbs (hfr _))

/-- What the main round after a prefix of a run hashes, with the framer on the messages of the
prover up to that round, is what it hashes with the framer on the whole run. -/
theorem chashed_msgsFrom_take (frame : Framer) (len blk : ℕ → ℕ) (circ gate : ℕ → Bool)
    (steps : List (WStep Block)) (msg : List Block → List UInt8) {b : List Block} {i : ℕ}
    (hi : i < b.length) :
    chashed len blk circ gate steps
        (frameAt frame steps (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i))
        (b.take i) =
      chashed len blk circ gate steps (frameAt frame steps (msgsFrom msg [] b) b) (b.take i) := by
  refine chashed_congr steps _ fun k hk => ?_
  rw [List.length_take, Nat.min_eq_left hi.le] at hk
  exact frameAt_take frame steps msg hi hk

end Steps

/-! ## The blocks before a chain -/

section Cut

variable (gate : ℕ → Bool)

/-- One round: the state of the schedule and the number of blocks read outside the gate. -/
def cutStep (s : WState Block × ℕ) (b : Block) : WState Block × ℕ :=
  (s.1.step b, if gate s.1.todo.length then s.2 else s.2 + 1)

/-- The number of blocks of `bs` that the stage read outside the gate. For the gate of a chain
these are the blocks before the first round of the chain. -/
def gateCut (steps : List (WStep Block)) (bs : List Block) : ℕ :=
  (bs.foldl (cutStep gate) (⟨steps, none, false, 0⟩, 0)).2

variable {gate}

/-- The rounds `cutStep` run the schedule as `WState.step` does. -/
theorem foldl_cutStep_fst (bs : List Block) (s : WState Block × ℕ) :
    (bs.foldl (cutStep gate) s).1 = bs.foldl WState.step s.1 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]
    rfl

/-- Each block adds at most one to the count of blocks outside the gate. Gives `gateCut_le`. -/
theorem foldl_cutStep_le (bs : List Block) (s : WState Block × ℕ) :
    (bs.foldl (cutStep gate) s).2 ≤ s.2 + bs.length := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    simp only [cutStep, List.length_cons]
    split_ifs <;> omega

/-- The blocks outside the gate are blocks. -/
theorem gateCut_le (steps : List (WStep Block)) (bs : List Block) :
    gateCut gate steps bs ≤ bs.length := by
  have := foldl_cutStep_le (gate := gate) bs (⟨steps, none, false, 0⟩, 0)
  simpa [gateCut] using this

/-- Once the gate holds, later blocks add nothing to the count: by `GateMono` it keeps holding.
The step of `gateCut_append`. -/
theorem foldl_cutStep_of_gate (hg : GateMono gate) (t : List Block) (s : WState Block × ℕ)
    (hgt : gate s.1.todo.length = true) : (t.foldl (cutStep gate) s).2 = s.2 := by
  induction t generalizing s with
  | nil => rfl
  | cons b t ih =>
    rw [List.foldl_cons, ih _ (hg _ _ (s.1.todo_length_step_le b) hgt)]
    simp [cutStep, hgt]

/-- **The blocks before a chain do not change after the chain began.** -/
theorem gateCut_append (hg : GateMono gate) {steps : List (WStep Block)} {bs : List Block}
    (hgt : gate (wrun steps bs).todo.length = true) (t : List Block) :
    gateCut gate steps (bs ++ t) = gateCut gate steps bs := by
  rw [gateCut, List.foldl_append]
  refine foldl_cutStep_of_gate hg t _ ?_
  rw [foldl_cutStep_fst]
  exact hgt

/-- The same for a prefix of a run. -/
theorem gateCut_take (hg : GateMono gate) {steps : List (WStep Block)} {b : List Block} {i : ℕ}
    (hgt : gate (wrun steps (b.take i)).todo.length = true) :
    gateCut gate steps (b.take i) = gateCut gate steps b := by
  have := gateCut_append hg hgt (b.drop i)
  rw [List.take_append_drop] at this
  exact this.symm

end Cut

/-! ## The query of a round -/

/-- The index of a round of a search with `n` rejected answers: the bits and the nonce in the
format of `grind`, and the nonce in the circuit format. -/
def searchKind (c : Bool) (bits n : ℕ) : (ℕ × ℕ) ⊕ ℕ := if c then .inr n else .inl (bits, n)

/-- Equal search kinds have equal nonces, whatever the formats. -/
theorem searchKind_nonce {c c' : Bool} {bits bits' n n' : ℕ}
    (h : searchKind c bits n = searchKind c' bits' n') : n = n' := by
  cases c <;> cases c' <;> simp_all [searchKind]

/-- The kind of a search fits its fields when the bits are below `2 ^ 32` and the nonce below
`2 ^ 64`. Used by `seedKVal_seedAt`. -/
theorem workKVal₂_searchKind {c : Bool} {bits n : ℕ} (hb : bits < 2 ^ 32)
    (hn : n < UInt64.size) : WorkKVal₂ (searchKind c bits n) := by
  cases c
  · exact ⟨hb, hn⟩
  · exact hn

/-- The round of a seeded round, from the position of its block and its kind: the root of a
stream and block `0` follow their block, block `j` is `j` rounds later, and the answer to the
nonce `n` of a search is `n` rounds after the round that follows the seed. -/
def roundOf : ℕ × SeedKind → ℕ
  | (q, .root) => q + 1
  | (q, .block j) => q + 1 + j
  | (q, .work (.inl k)) => q + 1 + k.2
  | (q, .work (.inr n)) => q + 1 + n

/-- The answer to nonce `n` of a search seeded at `q` is round `q + 1 + n`, in both formats. -/
theorem roundOf_searchKind (q : ℕ) (c : Bool) (bits n : ℕ) :
    roundOf (q, .work (searchKind c bits n)) = q + 1 + n := by
  cases c <;> rfl

namespace WStage

variable (W : WStage) (frame : Framer) (circ gate : ℕ → Bool)

/-- The seed of a round inside a step whose block follows `k + 1` blocks of the step, the
first at the position `p`: the block before it. Its kind is the root of a stream if more lead
blocks follow, and block `0` of the stream otherwise. -/
def leadSeed (lead p k : ℕ) : ℕ × SeedKind := (p + k, if k + 1 < lead then .root else .block 0)

/-- The kind of the round in the state `s`. Inside a `coin` step and in the lead blocks and
the seed of a search, the round is seeded by the block before it (`leadSeed`). In a search
after its seed it is seeded by the seed, with the index `searchKind` of the nonce. At a later
block of a stream it is seeded by the root of the stream, `blk` blocks before the last one.
Every other round is a main round. `circ` says, from the number of steps left, whether a
search has the circuit format. -/
def seedAt (s : WState Block) : Option (ℕ × SeedKind) :=
  match s.search with
  | some (p, k) =>
    some (match s.todo with
      | .work lead _ _ :: _ =>
        if lead ≤ k then
          (p + lead, .work (searchKind (circ s.todo.length) (W.bits s.todo.length) (k - lead)))
        else leadSeed lead p k
      | .coin lead :: _ => leadSeed lead p k
      | [] => (p + k, .root))
  | none =>
    if contDue W.blk s then some (s.len - 1 - W.blk s.todo.length, .block (W.blk s.todo.length))
    else none

/-- The kind of the round after the blocks `bs`: `seedAt` of the state of the schedule. -/
def seedC (bs : List Block) : Option (ℕ × SeedKind) := W.seedAt circ (wrun W.steps bs)

/-- The state is at a digest round: a `coin` step without lead blocks at which `W.dig` holds.
Its main round asks the digest of the chain (`digC`), as the Rust does when it hands the digest
of a transcript to another one (`Transcript.digest`, `transcript/mod.rs:88` and
`pcs/mod.rs:406` at common `2e9acf38a`). -/
def digRound (s : WState Block) : Bool :=
  match s.todo with
  | .coin lead :: _ => decide (lead = 0) && W.dig s.todo.length
  | _ => false

/-- The main round after the blocks `bs` asks for a digest: a search of the format of `grind`
is next, or the round is a digest round (`digRound`). -/
def digC (bs : List Block) : Bool :=
  isDigest (wrun W.steps bs) && !circ (wrun W.steps bs).todo.length ||
    W.digRound (wrun W.steps bs)

/-- The number of bytes that the main round after the blocks `bs` samples: 32 before a search
of the circuit format, and `len` at a `coin` step. -/
def sampleLen (bs : List Block) : ℕ :=
  if isDigest (wrun W.steps bs) then 32 else W.len (wrun W.steps bs).todo.length

/-- The query of the round after the blocks `bs`, in the chain with the context `ctx`, the
gate `gate` and the steps `H0` before the stage. A seeded round asks `seedQuery` on the 32
bytes of its block: the root of a stream on the digest, a block of the stream on the root, or
the work hash on the seed. A main round asks the digest of the chain, or the digest of a
sample: the first of the three calls of a squeeze, after `H0` and the steps of the chain. -/
def queryC (ctx : Context) (H0 : List Transcript.Entry) (ms : List (List UInt8))
    (bs : List Block) : Context × List UInt8 :=
  match W.seedC circ bs with
  | some (p, k) => seedQuery ((bs[p]?.map blockSeed).getD []) k
  | none =>
    mainQuery ctx (W.digC circ bs)
      (H0 ++ chashed W.len W.blk circ gate W.steps (frameAt frame W.steps ms bs) bs)
      (W.sampleLen bs)

variable {W frame circ gate}

/-- No state of a stage without a digest round is at one. -/
theorem digRound_of_dig (h : ∀ t, W.dig t = false) (s : WState Block) : W.digRound s = false := by
  unfold digRound
  split
  · rw [h, Bool.and_false]
  · rfl

/-- **`digC` of a stage without a digest round is the function that it was before the field
`dig`**: a digest is asked before a search of the format of `grind` only. With `queryC`, whose
body reads the field through `digC` alone, every query of such a stage is the one that it was. -/
theorem digC_of_dig (h : ∀ t, W.dig t = false) (bs : List Block) :
    W.digC circ bs = (isDigest (wrun W.steps bs) && !circ (wrun W.steps bs).todo.length) := by
  rw [digC, digRound_of_dig h, Bool.or_false]

/-- A digest round asks for a digest, in any format of the searches of its chain. -/
theorem digC_of_digRound {bs : List Block} (h : W.digRound (wrun W.steps bs) = true) :
    W.digC circ bs = true := by
  rw [digC, h, Bool.or_true]

/-- A main round is not inside a search. -/
theorem search_of_seedC_none {bs : List Block} (h : W.seedC circ bs = none) :
    (wrun W.steps bs).search = none := by
  unfold seedC seedAt at h
  split at h
  · cases h
  · assumption

/-- A main round is not a later block of a stream. -/
theorem contDue_of_seedC_none {bs : List Block} (h : W.seedC circ bs = none) :
    contDue W.blk (wrun W.steps bs) = false := by
  unfold seedC seedAt at h
  split at h
  · cases h
  · by_contra hc
    rw [Bool.not_eq_false] at hc
    simp only [hc, ↓reduceIte] at h
    cases h

/-- The sample of a main round has fewer than `2 ^ 64` bytes; a hypothesis that
`mainQuery_take_ne` discharges with it. -/
theorem sampleLen_lt (hW : W.Valid) (bs : List Block) : W.sampleLen bs < 2 ^ 64 := by
  unfold sampleLen
  split_ifs
  · norm_num
  · exact hW.len_lt _

/-- The sample of a main round is not empty; the companion of `sampleLen_lt`. -/
theorem sampleLen_ne (hW : W.Valid) (bs : List Block) : W.sampleLen bs ≠ 0 := by
  unfold sampleLen
  split_ifs
  · norm_num
  · exact hW.len_ne _

/-- A main round asks `mainQuery` of the chain: `queryC` unfolded when `seedC` is `none`. -/
theorem queryC_main (ctx : Context) (H0 : List Transcript.Entry) (ms : List (List UInt8))
    {bs : List Block} (h : W.seedC circ bs = none) :
    W.queryC frame circ gate ctx H0 ms bs =
      mainQuery ctx (W.digC circ bs)
        (H0 ++ chashed W.len W.blk circ gate W.steps (frameAt frame W.steps ms bs) bs)
        (W.sampleLen bs) := by
  simp only [queryC, h]

/-- **A digest round asks `Transcript.digestQuery` of its chain**: the transcript with the
context of the chain, the steps `H0` before the stage, the steps of the chain so far and the
messages of the framer at this round. No marker and no number of bytes is hashed, where a
sample hashes both (`Transcript.sampleQuery`). -/
theorem queryC_digest (ctx : Context) (H0 : List Transcript.Entry) (ms : List (List UInt8))
    {bs : List Block} (h : W.seedC circ bs = none) (hd : W.digRound (wrun W.steps bs) = true) :
    W.queryC frame circ gate ctx H0 ms bs =
      (⟨ctx, H0 ++ chashed W.len W.blk circ gate W.steps (frameAt frame W.steps ms bs) bs⟩ :
        Transcript).digestQuery := by
  rw [queryC_main ctx H0 ms h, digC_of_digRound hd]
  rfl

/-- A main round asks in the context of its chain. -/
theorem queryC_fst (ctx : Context) (H0 : List Transcript.Entry) (ms : List (List UInt8))
    {bs : List Block} (h : W.seedC circ bs = none) :
    (W.queryC frame circ gate ctx H0 ms bs).1 = ctx := by
  rw [queryC_main ctx H0 ms h, mainQuery_fst]

/-- A main round of a chain: its query holds the digest that the chain absorbed after the
steps `A`, and is not the input of a seeded round, which has another context. -/
theorem queryC_root {ctx : Context} (hctx : ctx.isChain = true)
    (A tl : List Transcript.Entry) (r : Digest) (ms : List (List UInt8)) {bs : List Block}
    (h : W.seedC circ bs = none) :
    rootAt (Transcript.encode A).length
        (W.queryC frame circ gate ctx (A ++ .absorbed r.toList :: tl) ms bs).2 = r ∧
      ∀ d k, W.queryC frame circ gate ctx (A ++ .absorbed r.toList :: tl) ms bs ≠
        seedQuery d k := by
  refine ⟨?_, fun d k e => ?_⟩
  · rw [queryC_main _ _ ms h, List.append_assoc, List.cons_append]
    exact rootAt_mainQuery _ _ _ _ _ _
  · have h₁ := congrArg (fun q : Context × List UInt8 => q.1.isChain) e
    simp only [queryC_fst _ _ ms h, hctx, seedQuery_isChain] at h₁
    cases h₁

/-- **The round of a seeded round is read off its seed.** The position of the block and the
kind of a seeded round of a run give the number of the round. -/
theorem roundOf_seedC {bs : List Block} (hst : (wrun W.steps bs).stopped = false)
    {x : ℕ × SeedKind} (h : W.seedC circ bs = some x) : roundOf x = bs.length := by
  have hlen := wrun_len W.steps bs
  unfold seedC seedAt at h
  split at h
  · rename_i p k hs
    have hl := wrun_search_len W.steps bs hst p k hs
    rw [hlen] at hl
    obtain rfl := Option.some.inj h
    split
    · split_ifs with hk
      · rw [roundOf_searchKind]
        omega
      · unfold leadSeed
        split_ifs <;> simp only [roundOf] <;> omega
    · unfold leadSeed
      split_ifs <;> simp only [roundOf] <;> omega
    · simp only [roundOf]
      omega
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    simp only [contDue, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [roundOf]
    omega

/-- The indices of the kind of a seeded round fit their fields, after fewer than `2 ^ 64`
blocks. -/
theorem seedKVal_seedAt (hW : W.Valid) {s : WState Block} (hlen : s.len < UInt64.size)
    (hsl : ∀ p k, s.search = some (p, k) → p + k + 1 = s.len) {x : ℕ × SeedKind}
    (h : W.seedAt circ s = some x) : SeedKVal x.2 := by
  have hlead : ∀ lead p k, SeedKVal (leadSeed lead p k).2 := fun lead p k => by
    unfold leadSeed
    split_ifs
    · trivial
    · exact Nat.two_pow_pos 32
  unfold seedAt at h
  split at h
  · rename_i p k hs
    have := hsl p k hs
    obtain rfl := Option.some.inj h
    split
    · split_ifs
      · exact workKVal₂_searchKind (hW.bits_lt _) (by omega)
      · exact hlead _ _ _
    · exact hlead _ _ _
    · trivial
  · split_ifs at h
    obtain rfl := Option.some.inj h
    exact hW.blk_lt _

/-- A seeded round asks `seedQuery` on the 32 bytes of an earlier block of the stage, with a
kind whose indices fit their fields. -/
theorem queryC_work (hW : W.Valid) (ctx : Context) (H0 : List Transcript.Entry)
    (ms : List (List UInt8)) {bs : List Block} {p : ℕ} {k : SeedKind}
    (hst : (wrun W.steps bs).stopped = false) (hlen : bs.length < UInt64.size)
    (h : W.seedC circ bs = some (p, k)) :
    ∃ x, bs[p]? = some x ∧ SeedKVal k ∧
      W.queryC frame circ gate ctx H0 ms bs = seedQuery (blockSeed x) k := by
  have hr := roundOf_seedC hst h
  have hp : p < bs.length := by
    rcases k with (k | n) | _ | j <;> simp only [roundOf] at hr <;> omega
  refine ⟨bs[p], List.getElem?_eq_getElem hp, ?_, ?_⟩
  · exact seedKVal_seedAt hW (by rw [wrun_len]; exact hlen) (wrun_search_len W.steps bs hst) h
  · simp only [queryC, h, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]

/-- A seeded round has another position and kind than every later round of the run. -/
theorem seedC_take_ne {b : List Block} {i j : ℕ} (hij : i < j) (hj : j ≤ b.length)
    (hi : (wrun W.steps (b.take i)).stopped = false)
    (hj' : (wrun W.steps (b.take j)).stopped = false) (h : W.seedC circ (b.take i) ≠ none) :
    W.seedC circ (b.take i) ≠ W.seedC circ (b.take j) := by
  intro e
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h
  have h₁ := roundOf_seedC hi hx
  have h₂ := roundOf_seedC hj' (e ▸ hx)
  rw [List.length_take] at h₁ h₂
  omega

/-- The query of a main round of a run, with the messages of the prover up to that round, in
terms of the messages of the whole run. -/
theorem queryC_take (ctx : Context) (H0 : List Transcript.Entry) (msg : List Block → List UInt8)
    {b : List Block} {i : ℕ} (hi : i < b.length) (hs : W.seedC circ (b.take i) = none) :
    W.queryC frame circ gate ctx H0 (msgsFrom msg [] (b.take i) ++ [msg (b.take i)])
        (b.take i) =
      mainQuery ctx (W.digC circ (b.take i))
        (H0 ++ chashed W.len W.blk circ gate W.steps (frameAt frame W.steps (msgsFrom msg [] b) b)
          (b.take i))
        (W.sampleLen (b.take i)) := by
  rw [queryC_main _ _ _ hs, chashed_msgsFrom_take _ _ _ _ _ _ msg hi]

/-- **Two main rounds of a run inside the gate have different queries**, in any contexts and
for any short messages `fr` of the framer. -/
theorem mainQuery_take_ne (hW : W.Valid) (hg : GateMono gate) {fr : ℕ → List (List UInt8)}
    (hfr : ∀ k, ∀ x ∈ fr k, x.length < 2 ^ 64) {H0 : List Transcript.Entry} (hH0 : Short H0)
    {b : List Block} {i j : ℕ} (hij : i < j)
    (hj : j ≤ b.length) (hi : (wrun W.steps (b.take i)).stopped = false)
    (hsi : W.seedC circ (b.take i) = none)
    (hgt : gate (wrun W.steps (b.take i)).todo.length = true)
    (hdj : (wrun W.steps (b.take j)).dead = false)
    (hnj : (wrun W.steps (b.take j)).search = none) (ctx ctx' : Context) (d d' : Bool) :
    mainQuery ctx d (H0 ++ chashed W.len W.blk circ gate W.steps fr (b.take i))
        (W.sampleLen (b.take i)) ≠
      mainQuery ctx' d' (H0 ++ chashed W.len W.blk circ gate W.steps fr (b.take j))
        (W.sampleLen (b.take j)) := by
  refine mainQuery_ne (hH0.append (short_chashed hfr hW.len_lt _ _))
    (hH0.append (short_chashed hfr hW.len_lt _ _)) (sampleLen_lt hW _) (sampleLen_ne hW _)
    (sampleLen_lt hW _) (sampleLen_ne hW _) ?_
  have := chashed_take_lt (len := W.len) (blk := W.blk) (circ := circ) hg fr
    hij hj hi (search_of_seedC_none hsi) (contDue_of_seedC_none hsi) hgt hdj hnj
  rw [List.length_append, List.length_append]
  omega

end WStage

end PQZcash.Hinoki.ZK

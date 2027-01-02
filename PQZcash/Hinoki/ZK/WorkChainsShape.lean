module

public import PQZcash.Hinoki.ZK.WorkChains

@[expose] public section

/-!
# A transcript layout with several chains and proofs of work, and its shape

`Blake2sChains.lean` has transcripts with sample rounds only. This file has a layout
with several chains whose stages have searches as rounds, in the two formats of the work hash of the
Rust, and the proof that a prover in it has the shape `OpenShape`.

## The layout

`WorkChainLayout` has a schedule for each stage (`WStage`). A round of the first stage is in
the chain `chainOf i`, where `i` is the number of steps of the schedule that are complete: the
number of a round is random with searches, and the place in the schedule is not. `start k` is
the first step of the chain `k`. The rounds after the second commitment are in the chain
`last`. A chain absorbs `pre`, the first root and `post`, which read the messages and the
blocks before its first round (`cut`), and then the steps `chainAdd` of its rounds.
`circ k` says that the searches of the chain `k` have the circuit format. Each stage has a
framer (`Framer`, `OpenWorkLayout.lean`): `frame₁`, `frame₂`, `frame₃` give what the first round
of each step of the stage absorbs.

A squeeze is a step `coin 2` of the schedule. Its rounds are, by `WStage.queryC`, the three
kinds of calls of the Rust (`transcript/mod.rs:67-73`, `suite.rs`): the digest of the chain
after the messages of the framer, the marker and the number of bytes; the root of the stream on the
digest; and block `0` of the stream on the root, which is the block of the game. A step
`coin 0` with `blk = j` after it is block `j` of the same stream.

A search is a step `work lead ok cap` of the schedule. Its rounds are:

* in the format of `grind` (`transcript/mod.rs:109-120`), with `lead = 0`: the digest of the
  chain, which is not absorbed; the work hash on that digest, the bits and the nonces
  `0, 1, …`; and the accepted nonce absorbed in 8 bytes;
* in the circuit format (`proof/reductions/sumcheck.rs:46-64`), with `lead = 2`: a squeeze of
  32 bytes, which the chain absorbs as a sample; the work hash on these bytes and the nonces;
  and the accepted nonce absorbed in 8 bytes.

## Results

* `WorkChainLayout.openShape`: for a valid layout, with any short framers, the prover
  `rulesProver₃ L.rules …` has the shape `OpenShape` with the input `seedQuery` of a seeded
  round, for stop rules that run a round
  only where its schedule has not stopped, and the third stage only after a second stage that
  did not end at a cap or in a search. Main rounds of two chains differ in the context. Main
  rounds of one chain hash steps of different lengths: the headers of the chain are the same
  at both rounds (`pre₁_take`), and its steps grow (`chashed_take_lt`).
* `WorkChainLayout.openShape_weave`: the same for the prover with searches `weaveProver₃` and
  its stop rules `weaveRules`, on tapes of at most `2 ^ 64` blocks, with no hypothesis on the
  stop rules.
* `rustWorkChains`, `rustWorkChains_valid`: the five chains of the Rust with a schedule for
  each chain. The searches of the circuit chain have the circuit format, and all others that
  of `grind` (`proof/prover.rs:66`, `pcs/mod.rs:546`). The witness-binding chain and the
  opening chain absorb a head `head` fixed by the key before the first root: `[]` in the order
  of upstream `main`, which absorbs the root first, and the items of the policy that the key
  fixes in the precomputed order (proposed, on a local branch of the Rust).
  `rustWorkChains_head_nil`: at `head = []` the two chains have no header before the root, and
  the root is at offset `0`. Its framers are `Framer.atCoin` of one function `frame`: the
  message of the prover is absorbed at the first round of a `coin` step
  (`WorkChains.cstepH_atCoin`, `chashed_atCoin`). The endpoints above this file are stated for
  this layout, except those of `WorkChainsFirst.lean` and `RecoveryRomFirstWork.lean`, which
  take any valid layout.
* `WorkChainLayout.withFrames`, `Valid.withFrames`: a valid layout with any other short framers
  is valid, so every result of this file holds for it.

## What is not covered

* A search has a cap, and a tape a length. The Rust has no cap at 58 of its 414 sites.
* The step of the schedule at which a chain begins is a parameter, and so are the headers
  `pre` and `post` (in `rustWorkChains`: `stmt`, `head` and `post`). A chain reads its headers
  from all the messages and blocks before its first round, the blocks of the searches included.
* A chain whose rounds are not consecutive hashes the steps of the rounds between them. In
  `rustWorkChains` the rounds of a chain are consecutive.
* The Rust runs the witness-binding chain a second time inside the opening
  (`pcs/beep/mod.rs:769`), in the precomputed order from a copy of the same binding state, so
  with the same queries in both orders. The layout has its rounds once.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

/-- The first messages and blocks of a prefix of a run are those of the run. -/
theorem take_msgs_take (msg : List Block → List UInt8) (b : List Block) {i c : ℕ} (hc : c ≤ i)
    (hi : i ≤ b.length) :
    (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]).take c = (msgsFrom msg [] b).take c ∧
      (b.take i).take c = b.take c := by
  have hl : (msgsFrom msg [] (b.take i)).length = i := by
    rw [length_msgsFrom, List.length_take]
    omega
  refine ⟨?_, by rw [List.take_take, Nat.min_eq_left hc]⟩
  rw [List.take_append_of_le_length (by omega), take_msgsFrom, take_msgsFrom, List.take_take,
    Nat.min_eq_left hc]

/-- A transcript layout with several chains and proofs of work. A chain is named by its
context. The stages have the schedules `st₁`, `st₂`, `st₃`. `chainOf i` is the chain of the
round of the first stage at which `i` steps of the schedule are complete, and `start k` the
first step of the chain `k`. The chain `k` absorbs the messages `pre k`, then the first root,
then the messages `post k`, which read the messages and the blocks before its first round.
Then the first round of a step absorbs the messages that the framer of its stage gives, a
`coin` round samples, and a search adds its steps, in the circuit format if `circ k`. The rounds
after the second commitment are in the chain `last`. `off k` is the number of bytes that
`pre k` adds, where
the root is read. -/
structure WorkChainLayout where
  /-- The chain of a step of the schedule of the first stage. -/
  chainOf : ℕ → Context
  /-- The first step of a chain. -/
  start : Context → ℕ
  /-- The chain of the rounds after the second commitment. -/
  last : Context
  /-- What a chain absorbs before the first root. -/
  pre : Context → List (List UInt8) → List Block → List (List UInt8)
  /-- What a chain absorbs after the first root and before its rounds. -/
  post : Context → List (List UInt8) → List Block → List (List UInt8)
  /-- The number of bytes of the steps `pre`. -/
  off : Context → ℕ
  /-- The framer of the stage before the second commitment: what the first round of each of
  its steps absorbs. -/
  frame₁ : Framer
  /-- The framer of the stage between the second commitment and the first opening. -/
  frame₂ : Framer
  /-- The framer of the stage after the first opening. -/
  frame₃ : Framer
  /-- The searches of a chain have the format of the circuit transcript. -/
  circ : Context → Bool
  /-- The stage before the second commitment. -/
  st₁ : WStage
  /-- The stage between the second commitment and the first opening. -/
  st₂ : WStage
  /-- The stage after the first opening. -/
  st₃ : WStage

namespace WorkChainLayout

variable (L : WorkChainLayout)

/-- The laws of a layout with several chains and searches. A step is not before the first
step of its chain. No chain has the context of a work hash. The steps `pre` have `off` bytes.
The headers are short and the three framers are short (`Framer.Short`). The stages are valid:
a sample has at least one
byte and fewer than `2 ^ 64`, and the bits of a search fit 4 bytes. -/
structure Valid : Prop where
  start_le : ∀ i, L.start (L.chainOf i) ≤ i
  chain_ne : ∀ i, (L.chainOf i).isChain = true
  last_ne : L.last.isChain = true
  off_pre : ∀ k ms bs, (Transcript.encode (absorbs (L.pre k ms bs))).length = L.off k
  pre_lt : ∀ k ms bs, ∀ x ∈ L.pre k ms bs, x.length < 2 ^ 64
  post_lt : ∀ k ms bs, ∀ x ∈ L.post k ms bs, x.length < 2 ^ 64
  frame₁_lt : L.frame₁.Short
  frame₂_lt : L.frame₂.Short
  frame₃_lt : L.frame₃.Short
  st₁ : L.st₁.Valid
  st₂ : L.st₂.Valid
  st₃ : L.st₃.Valid

/-- The layout with other framers for its three stages. Nothing else of the layout changes:
the schedules, the chains and the headers are those of `L`. -/
def withFrames (f₁ f₂ f₃ : Framer) : WorkChainLayout :=
  { L with frame₁ := f₁, frame₂ := f₂, frame₃ := f₃ }

/-- The layout with the digest rounds `d` in its first stage (`WStage.dig`). Nothing else of the
layout changes. With `d` false everywhere on a layout whose first stage has no digest round, it
is the layout (`withDig₁_false`). -/
def withDig₁ (d : ℕ → Bool) : WorkChainLayout :=
  { L with st₁ := { L.st₁ with dig := d } }

/-- A layout whose first stage has no digest round is itself with none. -/
theorem withDig₁_false (h : L.st₁.dig = fun _ => false) : L.withDig₁ (fun _ => false) = L := by
  rcases L with ⟨chainOf, start, last, pre, post, off, f₁, f₂, f₃, circ, ⟨steps, len, bits, blk,
    dig⟩, st₂, st₃⟩
  cases h
  rfl

variable {L} in
/-- **A valid layout with any digest rounds in its first stage is valid.** The laws of a layout
do not read the field `dig`. So `openShape` and the statements above it hold for a layout with
digest rounds, whether or not these end their chains. -/
theorem Valid.withDig₁ (hL : L.Valid) (d : ℕ → Bool) : (L.withDig₁ d).Valid where
  start_le := hL.start_le
  chain_ne := hL.chain_ne
  last_ne := hL.last_ne
  off_pre := hL.off_pre
  pre_lt := hL.pre_lt
  post_lt := hL.post_lt
  frame₁_lt := hL.frame₁_lt
  frame₂_lt := hL.frame₂_lt
  frame₃_lt := hL.frame₃_lt
  st₁ := ⟨hL.st₁.len_ne, hL.st₁.len_lt, hL.st₁.bits_lt, hL.st₁.blk_lt⟩
  st₂ := hL.st₂
  st₃ := hL.st₃

variable {L} in
/-- **A valid layout with any short framers is valid.** The laws of a layout ask of its
framers only that they are short, so `openShape`, `openShape_weave` and `openShape_plain` hold
for every short framer. -/
theorem Valid.withFrames (hL : L.Valid) {f₁ f₂ f₃ : Framer} (h₁ : f₁.Short) (h₂ : f₂.Short)
    (h₃ : f₃.Short) : (L.withFrames f₁ f₂ f₃).Valid where
  start_le := hL.start_le
  chain_ne := hL.chain_ne
  last_ne := hL.last_ne
  off_pre := hL.off_pre
  pre_lt := hL.pre_lt
  post_lt := hL.post_lt
  frame₁_lt := h₁
  frame₂_lt := h₂
  frame₃_lt := h₃
  st₁ := hL.st₁
  st₂ := hL.st₂
  st₃ := hL.st₃

/-! ### The chains of the first stage -/

/-- The gate of the chain `k`: with `t` steps of the first stage left, the chain has begun. -/
def gate (k : Context) (t : ℕ) : Bool := decide (L.start k ≤ L.st₁.steps.length - t)

/-- Once a chain has begun it stays begun: its gate is monotone in the number of steps left.
The hypothesis `GateMono` of `gateCut_take` and of the query lemmas of `WStage`. -/
theorem gate_mono (k : Context) : GateMono (L.gate k) := by
  intro t t' h ht
  simp only [gate, decide_eq_true_eq] at ht ⊢
  omega

/-- The chain of the round of the first stage after the blocks `bs`. -/
def chainAt (bs : List Block) : Context :=
  L.chainOf (L.st₁.steps.length - (wrun L.st₁.steps bs).todo.length)

/-- The format of a search of the first stage, from the number of steps left: that of its
chain. -/
def circ₁ (t : ℕ) : Bool := L.circ (L.chainOf (L.st₁.steps.length - t))

/-- The format of a search after the second commitment: that of the last chain. -/
def circL (_ : ℕ) : Bool := L.circ L.last

/-- The number of blocks of the first stage before the first round of the chain `k`. -/
def cut (k : Context) (bs : List Block) : ℕ := gateCut (L.gate k) L.st₁.steps bs

/-- What the chain `k` absorbs before the first root, read off the messages and the blocks
before its first round. -/
def pre₁ (k : Context) (ms : List (List UInt8)) (bs : List Block) : List (List UInt8) :=
  L.pre k (ms.take (L.cut k bs)) (bs.take (L.cut k bs))

/-- What the chain `k` absorbs after the first root and before its rounds. -/
def post₁ (k : Context) (ms : List (List UInt8)) (bs : List Block) : List (List UInt8) :=
  L.post k (ms.take (L.cut k bs)) (bs.take (L.cut k bs))

/-- The steps that the rounds of the first stage added to the chain `k`. -/
def steps₁ (k : Context) (ms : List (List UInt8)) (bs : List Block) : List Transcript.Entry :=
  (crunH L.st₁.len L.st₁.blk L.circ₁ (L.gate k) L.st₁.steps
    (frameAt L.frame₁ L.st₁.steps ms bs) bs).2

/-- The steps that the rounds of the second stage added to the last chain. -/
def steps₂ (ms : List (List UInt8)) (bs : List Block) : List Transcript.Entry :=
  (crunH L.st₂.len L.st₂.blk L.circL (fun _ => true) L.st₂.steps
    (frameAt L.frame₂ L.st₂.steps ms bs) bs).2

/-- The steps of the last chain after its header and before the rounds of the second stage. -/
def tail₂ (r₂ : Digest) (ms₁ : List (List UInt8)) (bs₁ : List Block) : List Transcript.Entry :=
  L.steps₁ L.last ms₁ bs₁ ++ [.absorbed r₂.toList]

/-- The steps of the last chain after its header and before the rounds of the third stage. -/
def tail₃ (r₂ : Digest) (o : Merkle.Opening) (ms₁ : List (List UInt8)) (bs₁ : List Block)
    (ms₂ : List (List UInt8)) (bs₂ : List Block) : List Transcript.Entry :=
  L.steps₁ L.last ms₁ bs₁ ++ .absorbed r₂.toList :: (L.steps₂ ms₂ bs₂ ++ openingEntries o)

/-! ### The queries -/

/-- The query of a round of the first stage: `WStage.queryC` in the chain of the round, after
the header of that chain. -/
def q₁ (r : Digest) (ms : List (List UInt8)) (bs : List Block) : Context × List UInt8 :=
  L.st₁.queryC L.frame₁ L.circ₁ (L.gate (L.chainAt bs)) (L.chainAt bs)
    (absorbs (L.pre₁ (L.chainAt bs) ms bs) ++
      .absorbed r.toList :: absorbs (L.post₁ (L.chainAt bs) ms bs)) ms bs

/-- The query of a round of the second stage: in the last chain, after the second root. -/
def q₂ (r₁ r₂ : Digest) (ms₁ : List (List UInt8)) (bs₁ : List Block) (ms : List (List UInt8))
    (bs : List Block) : Context × List UInt8 :=
  L.st₂.queryC L.frame₂ L.circL (fun _ => true) L.last
    (absorbs (L.pre₁ L.last ms₁ bs₁) ++
      .absorbed r₁.toList :: (absorbs (L.post₁ L.last ms₁ bs₁) ++ L.tail₂ r₂ ms₁ bs₁)) ms bs

/-- The query of a round of the third stage: in the last chain, after `openingEntries` of the
first opening. -/
def q₃ (r₁ r₂ : Digest) (o : Merkle.Opening) (ms₁ : List (List UInt8)) (bs₁ : List Block)
    (ms₂ : List (List UInt8)) (bs₂ : List Block) (ms : List (List UInt8)) (bs : List Block) :
    Context × List UInt8 :=
  L.st₃.queryC L.frame₃ L.circL (fun _ => true) L.last
    (absorbs (L.pre₁ L.last ms₁ bs₁) ++
      .absorbed r₁.toList ::
        (absorbs (L.post₁ L.last ms₁ bs₁) ++ L.tail₃ r₂ o ms₁ bs₁ ms₂ bs₂)) ms bs

/-- The rules of a layout with several chains and searches. -/
def rules : Rules₃ where
  q₁ := L.q₁
  q₂ := L.q₂
  q₃ := L.q₃

/-- The first root that a query holds: the digest at the offset of the context of the query. -/
def rootOf (q : Context × List UInt8) : Digest := rootAt (L.off q.1) q.2

/-- The kind of a round of the first stage. -/
def seed₁ (bs : List Block) : Option (ℕ × SeedKind) := L.st₁.seedC L.circ₁ bs

/-- The kind of a round of the second stage. -/
def seed₂ (bs : List Block) : Option (ℕ × SeedKind) := L.st₂.seedC L.circL bs

/-- The kind of a round of the third stage. -/
def seed₃ (bs : List Block) : Option (ℕ × SeedKind) := L.st₃.seedC L.circL bs

variable {L}

/-! ### The headers of a chain along a run -/

/-- A round is inside the gate of its chain. -/
theorem gate_chainAt (hL : L.Valid) (bs : List Block) :
    L.gate (L.chainAt bs) (wrun L.st₁.steps bs).todo.length = true :=
  decide_eq_true (hL.start_le _)

/-- At a round `i` inside the gate of the chain `k`, the first `i` blocks give the same number
of blocks before the chain as the whole run, and that number is at most `i`. The step shared by
`pre₁_take` and `post₁_take`. -/
theorem cut_take_le {k : Context} {b : List Block} {i : ℕ}
    (hgt : L.gate k (wrun L.st₁.steps (b.take i)).todo.length = true) :
    L.cut k (b.take i) = L.cut k b ∧ L.cut k b ≤ i := by
  have hc : L.cut k (b.take i) = L.cut k b := gateCut_take (L.gate_mono k) hgt
  refine ⟨hc, ?_⟩
  rw [← hc]
  exact (gateCut_le _ _).trans (by rw [List.length_take]; omega)

/-- **The header of a chain is the same at every round after the chain began.** -/
theorem pre₁_take (msg : List Block → List UInt8) {k : Context} {b : List Block} {i : ℕ}
    (hi : i ≤ b.length) (hgt : L.gate k (wrun L.st₁.steps (b.take i)).todo.length = true) :
    L.pre₁ k (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) =
      L.pre₁ k (msgsFrom msg [] b) b := by
  obtain ⟨hc, hci⟩ := cut_take_le hgt
  obtain ⟨h₁, h₂⟩ := take_msgs_take msg b hci hi
  rw [pre₁, pre₁, hc, h₁, h₂]

/-- The headers `post` of a chain are the same at every round after the chain began; the
companion of `pre₁_take`, used together in `q₁_take`. -/
theorem post₁_take (msg : List Block → List UInt8) {k : Context} {b : List Block} {i : ℕ}
    (hi : i ≤ b.length) (hgt : L.gate k (wrun L.st₁.steps (b.take i)).todo.length = true) :
    L.post₁ k (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) =
      L.post₁ k (msgsFrom msg [] b) b := by
  obtain ⟨hc, hci⟩ := cut_take_le hgt
  obtain ⟨h₁, h₂⟩ := take_msgs_take msg b hci hi
  rw [post₁, post₁, hc, h₁, h₂]

/-! ### Short steps -/

/-- What a chain of the first stage absorbs before its rounds (`pre`, the first root, `post`)
has short steps: the headers are short by `Valid`, and a digest is 32 bytes. The base of the
`Short` hypotheses of `q₁_sep` and of the separations between stages. -/
theorem short_base₁ (hL : L.Valid) (k : Context) (r : Digest) (ms : List (List UInt8))
    (bs : List Block) :
    Short (absorbs (L.pre₁ k ms bs) ++ .absorbed r.toList :: absorbs (L.post₁ k ms bs)) :=
  (short_absorbs (hL.pre_lt k _ _)).append
    (Short.cons (short_digest r) (short_absorbs (hL.post_lt k _ _)))

/-- The header of the last chain up to the second root has short steps, when the messages of
the first stage are shorter than `2 ^ 64` bytes. The base for the queries of the second stage
in `q₂_sep`, `q₁_ne_q₂` and `q₂_ne_q₃`. -/
theorem short_base₂ (hL : L.Valid) (r₁ r₂ : Digest) {ms₁ : List (List UInt8)}
    (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64) (bs₁ : List Block) :
    Short (absorbs (L.pre₁ L.last ms₁ bs₁) ++
      .absorbed r₁.toList :: (absorbs (L.post₁ L.last ms₁ bs₁) ++ L.tail₂ r₂ ms₁ bs₁)) :=
  (short_absorbs (hL.pre_lt _ _ _)).append (Short.cons (short_digest r₁)
    ((short_absorbs (hL.post_lt _ _ _)).append
      ((short_crunH (short_frameAt hL.frame₁_lt _ hms₁ _) hL.st₁.len_lt _ _).append
        (Short.cons (short_digest r₂) short_nil))))

/-- The header of the last chain up to the first opening has short steps, when the messages of
the first two stages are shorter than `2 ^ 64` bytes. The base for the queries of the third
stage; see `short_base₂`. -/
theorem short_base₃ (hL : L.Valid) (r₁ r₂ : Digest) (o : Merkle.Opening)
    {ms₁ ms₂ : List (List UInt8)} (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64)
    (hms₂ : ∀ a ∈ ms₂, a.length < 2 ^ 64) (bs₁ bs₂ : List Block) :
    Short (absorbs (L.pre₁ L.last ms₁ bs₁) ++
      .absorbed r₁.toList ::
        (absorbs (L.post₁ L.last ms₁ bs₁) ++ L.tail₃ r₂ o ms₁ bs₁ ms₂ bs₂)) :=
  (short_absorbs (hL.pre_lt _ _ _)).append (Short.cons (short_digest r₁)
    ((short_absorbs (hL.post_lt _ _ _)).append
      ((short_crunH (short_frameAt hL.frame₁_lt _ hms₁ _) hL.st₁.len_lt _ _).append
        (Short.cons (short_digest r₂)
          ((short_crunH (short_frameAt hL.frame₂_lt _ hms₂ _) hL.st₂.len_lt _ _).append
            (openingEntries_valid o))))))

/-! ### Main rounds -/

/-- A main round of a chain whose header starts with `pre` and the root `r`: `rootOf` reads
`r` off its query, and the query is not the input of a search. -/
theorem rootOf_queryC (hL : L.Valid) (W : WStage) {frame : Framer} (circ gate : ℕ → Bool)
    {k : Context} (hk : k.isChain = true) (ms' : List (List UInt8)) (bs' : List Block)
    (tl : List Transcript.Entry) (r : Digest) (ms : List (List UInt8)) {bs : List Block}
    (hs : W.seedC circ bs = none) :
    L.rootOf (W.queryC frame circ gate k
        (absorbs (L.pre k ms' bs') ++ .absorbed r.toList :: tl) ms bs) = r ∧
      ∀ d x, W.queryC frame circ gate k
        (absorbs (L.pre k ms' bs') ++ .absorbed r.toList :: tl) ms bs ≠ seedQuery d x := by
  obtain ⟨h₁, h₂⟩ := WStage.queryC_root (W := W) (frame := frame) (circ := circ)
    (gate := gate) hk (absorbs (L.pre k ms' bs')) tl r ms hs
  refine ⟨?_, h₂⟩
  rw [rootOf, WStage.queryC_fst _ _ _ hs, ← hL.off_pre k ms' bs']
  exact h₁

/-- A main round of the first stage queries in the context of its chain. With `q₂_fst` and
`q₃_fst` it lets the separation lemmas compare queries of two rounds by their contexts. -/
theorem q₁_fst (r : Digest) (ms : List (List UInt8)) {bs : List Block}
    (hs : L.seed₁ bs = none) : (L.q₁ r ms bs).1 = L.chainAt bs :=
  WStage.queryC_fst _ _ _ hs

/-- A main round of the second stage queries in the context of the last chain. -/
theorem q₂_fst (r₁ r₂ : Digest) (ms₁ : List (List UInt8)) (bs₁ : List Block)
    (ms : List (List UInt8)) {bs : List Block} (hs : L.seed₂ bs = none) :
    (L.q₂ r₁ r₂ ms₁ bs₁ ms bs).1 = L.last :=
  WStage.queryC_fst _ _ _ hs

/-- A main round of the third stage queries in the context of the last chain. -/
theorem q₃_fst (r₁ r₂ : Digest) (o : Merkle.Opening) (ms₁ : List (List UInt8))
    (bs₁ : List Block) (ms₂ : List (List UInt8)) (bs₂ : List Block) (ms : List (List UInt8))
    {bs : List Block} (hs : L.seed₃ bs = none) :
    (L.q₃ r₁ r₂ o ms₁ bs₁ ms₂ bs₂ ms bs).1 = L.last :=
  WStage.queryC_fst _ _ _ hs

/-- The query of a main round of the first stage of a run, in the chain `k` of the round, with
the header and the messages of the whole run. -/
theorem q₁_take (hL : L.Valid) (msg : List Block → List UInt8) (r : Digest) {b : List Block}
    {i : ℕ} (hi : i < b.length) {k : Context} (hk : L.chainAt (b.take i) = k)
    (hs : L.seed₁ (b.take i) = none) :
    L.q₁ r (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) =
      mainQuery k (L.st₁.digC L.circ₁ (b.take i))
        ((absorbs (L.pre₁ k (msgsFrom msg [] b) b) ++
            .absorbed r.toList :: absorbs (L.post₁ k (msgsFrom msg [] b) b)) ++
          chashed L.st₁.len L.st₁.blk L.circ₁ (L.gate k) L.st₁.steps
            (frameAt L.frame₁ L.st₁.steps (msgsFrom msg [] b) b) (b.take i))
        (L.st₁.sampleLen (b.take i)) := by
  subst hk
  have hgt := gate_chainAt hL (b.take i)
  rw [q₁, WStage.queryC_take _ _ msg hi hs, pre₁_take msg hi.le hgt, post₁_take msg hi.le hgt]

/-- **Two main rounds of the first stage of a run have different queries.** In two chains the
contexts differ. In one chain the header is the same and the steps grow. -/
theorem q₁_sep (hL : L.Valid) {msg : List Block → List UInt8}
    (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) (r : Digest) {b : List Block} {i j : ℕ}
    (hij : i < j) (hj : j < b.length) (hi : (wrun L.st₁.steps (b.take i)).stopped = false)
    (hj' : (wrun L.st₁.steps (b.take j)).stopped = false) (hsi : L.seed₁ (b.take i) = none)
    (hsj : L.seed₁ (b.take j) = none) :
    L.q₁ r (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) ≠
      L.q₁ r (msgsFrom msg [] (b.take j) ++ [msg (b.take j)]) (b.take j) := by
  by_cases hk : L.chainAt (b.take i) = L.chainAt (b.take j)
  · rw [q₁_take hL msg r (by omega) hk hsi, q₁_take hL msg r hj rfl hsj]
    refine WStage.mainQuery_take_ne hL.st₁ (L.gate_mono _)
      (short_frameAt hL.frame₁_lt _ (short_msgsFrom hmsg b) _) (short_base₁ hL _ r _ _) hij hj.le
      hi hsi ?_
      (WState.dead_of_stopped hj') (WStage.search_of_seedC_none hsj) _ _ _ _
    rw [← hk]
    exact gate_chainAt hL _
  · intro e
    have h := congrArg Prod.fst e
    rw [q₁_fst _ _ hsi, q₁_fst _ _ hsj] at h
    exact hk h

/-- **Two main rounds of the second stage of a run have different queries.** -/
theorem q₂_sep (hL : L.Valid) (r₁ r₂ : Digest) {ms₁ : List (List UInt8)}
    (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64) (bs₁ : List Block) {msg : List Block → List UInt8}
    (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) {b : List Block} {i j : ℕ} (hij : i < j)
    (hj : j < b.length) (hi : (wrun L.st₂.steps (b.take i)).stopped = false)
    (hj' : (wrun L.st₂.steps (b.take j)).stopped = false) (hsi : L.seed₂ (b.take i) = none)
    (hsj : L.seed₂ (b.take j) = none) :
    L.q₂ r₁ r₂ ms₁ bs₁ (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) ≠
      L.q₂ r₁ r₂ ms₁ bs₁ (msgsFrom msg [] (b.take j) ++ [msg (b.take j)]) (b.take j) := by
  unfold q₂
  rw [WStage.queryC_take _ _ msg (by omega) hsi, WStage.queryC_take _ _ msg hj hsj]
  exact WStage.mainQuery_take_ne hL.st₂ gateMono_true
    (short_frameAt hL.frame₂_lt _ (short_msgsFrom hmsg b) _) (short_base₂ hL r₁ r₂ hms₁ bs₁)
    hij hj.le hi hsi rfl
    (WState.dead_of_stopped hj') (WStage.search_of_seedC_none hsj) _ _ _ _

/-- **Two main rounds of the third stage of a run have different queries.** -/
theorem q₃_sep (hL : L.Valid) (r₁ r₂ : Digest) (o : Merkle.Opening)
    {ms₁ ms₂ : List (List UInt8)} (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64)
    (hms₂ : ∀ a ∈ ms₂, a.length < 2 ^ 64) (bs₁ bs₂ : List Block)
    {msg : List Block → List UInt8} (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) {b : List Block}
    {i j : ℕ} (hij : i < j) (hj : j < b.length)
    (hi : (wrun L.st₃.steps (b.take i)).stopped = false)
    (hj' : (wrun L.st₃.steps (b.take j)).stopped = false) (hsi : L.seed₃ (b.take i) = none)
    (hsj : L.seed₃ (b.take j) = none) :
    L.q₃ r₁ r₂ o ms₁ bs₁ ms₂ bs₂ (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) ≠
      L.q₃ r₁ r₂ o ms₁ bs₁ ms₂ bs₂ (msgsFrom msg [] (b.take j) ++ [msg (b.take j)])
        (b.take j) := by
  unfold q₃
  rw [WStage.queryC_take _ _ msg (by omega) hsi, WStage.queryC_take _ _ msg hj hsj]
  exact WStage.mainQuery_take_ne hL.st₃ gateMono_true
    (short_frameAt hL.frame₃_lt _ (short_msgsFrom hmsg b) _)
    (short_base₃ hL r₁ r₂ o hms₁ hms₂ bs₁ bs₂) hij hj.le hi
    hsi rfl (WState.dead_of_stopped hj')
    (WStage.search_of_seedC_none hsj) _ _ _ _

/-- **A main round of the first stage and one of the second have different queries.** Outside
the last chain the contexts differ. In the last chain the second stage starts after the steps
of the first stage and the second root. -/
theorem q₁_ne_q₂ (hL : L.Valid) {msg₁ : List Block → List UInt8}
    (hmsg₁ : ∀ bs, (msg₁ bs).length < 2 ^ 64) (r₁ r₂ : Digest) {b₁ : List Block} {i : ℕ}
    (hi : i < b₁.length) (hsti : (wrun L.st₁.steps (b₁.take i)).stopped = false)
    (hsi : L.seed₁ (b₁.take i) = none) {ms : List (List UInt8)}
    (hms : ∀ a ∈ ms, a.length < 2 ^ 64) {bs : List Block} (hs : L.seed₂ bs = none) :
    L.q₁ r₁ (msgsFrom msg₁ [] (b₁.take i) ++ [msg₁ (b₁.take i)]) (b₁.take i) ≠
      L.q₂ r₁ r₂ (msgsFrom msg₁ [] b₁) b₁ ms bs := by
  by_cases hk : L.chainAt (b₁.take i) = L.last
  · rw [q₁_take hL msg₁ r₁ hi hk hsi, q₂, WStage.queryC_main _ _ _ hs]
    refine mainQuery_ne
      ((short_base₁ hL _ r₁ _ _).append
        (short_chashed (short_frameAt hL.frame₁_lt _ (short_msgsFrom hmsg₁ b₁) _) hL.st₁.len_lt
          _ _))
      ((short_base₂ hL r₁ r₂ (short_msgsFrom hmsg₁ b₁) b₁).append
        (short_chashed (short_frameAt hL.frame₂_lt _ hms _) hL.st₂.len_lt _ _))
      (WStage.sampleLen_lt hL.st₁ _) (WStage.sampleLen_ne hL.st₁ _)
      (WStage.sampleLen_lt hL.st₂ _) (WStage.sampleLen_ne hL.st₂ _) ?_
    have := chashed_take_le (len := L.st₁.len) (blk := L.st₁.blk)
      (circ := L.circ₁) (L.gate_mono L.last)
      (frameAt L.frame₁ L.st₁.steps (msgsFrom msg₁ [] b₁) b₁) hi hsti
      (WStage.search_of_seedC_none hsi) (WStage.contDue_of_seedC_none hsi)
      (by rw [← hk]; exact gate_chainAt hL _)
    simp only [tail₂, steps₁, List.length_append, List.length_cons, List.length_nil]
    omega
  · intro e
    have h := congrArg Prod.fst e
    rw [q₁_fst _ _ hsi, q₂_fst _ _ _ _ _ hs] at h
    exact hk h

/-- **A main round of the first stage and one of the third have different queries.** -/
theorem q₁_ne_q₃ (hL : L.Valid) {msg₁ : List Block → List UInt8}
    (hmsg₁ : ∀ bs, (msg₁ bs).length < 2 ^ 64) (r r₁ r₂ : Digest) (o : Merkle.Opening)
    {b₁ : List Block} {i : ℕ} (hi : i < b₁.length)
    (hsti : (wrun L.st₁.steps (b₁.take i)).stopped = false) (hsi : L.seed₁ (b₁.take i) = none)
    {ms₂ ms : List (List UInt8)} (hms₂ : ∀ a ∈ ms₂, a.length < 2 ^ 64)
    (hms : ∀ a ∈ ms, a.length < 2 ^ 64) (bs₂ : List Block) {bs : List Block}
    (hs : L.seed₃ bs = none) :
    L.q₁ r (msgsFrom msg₁ [] (b₁.take i) ++ [msg₁ (b₁.take i)]) (b₁.take i) ≠
      L.q₃ r₁ r₂ o (msgsFrom msg₁ [] b₁) b₁ ms₂ bs₂ ms bs := by
  by_cases hk : L.chainAt (b₁.take i) = L.last
  · rw [q₁_take hL msg₁ r hi hk hsi, q₃, WStage.queryC_main _ _ _ hs]
    refine mainQuery_ne
      ((short_base₁ hL _ r _ _).append
        (short_chashed (short_frameAt hL.frame₁_lt _ (short_msgsFrom hmsg₁ b₁) _) hL.st₁.len_lt
          _ _))
      ((short_base₃ hL r₁ r₂ o (short_msgsFrom hmsg₁ b₁) hms₂ b₁ bs₂).append
        (short_chashed (short_frameAt hL.frame₃_lt _ hms _) hL.st₃.len_lt _ _))
      (WStage.sampleLen_lt hL.st₁ _) (WStage.sampleLen_ne hL.st₁ _)
      (WStage.sampleLen_lt hL.st₃ _) (WStage.sampleLen_ne hL.st₃ _) ?_
    have := chashed_take_le (len := L.st₁.len) (blk := L.st₁.blk)
      (circ := L.circ₁) (L.gate_mono L.last)
      (frameAt L.frame₁ L.st₁.steps (msgsFrom msg₁ [] b₁) b₁) hi hsti
      (WStage.search_of_seedC_none hsi) (WStage.contDue_of_seedC_none hsi)
      (by rw [← hk]; exact gate_chainAt hL _)
    simp only [tail₃, steps₁, List.length_append, List.length_cons]
    omega
  · intro e
    have h := congrArg Prod.fst e
    rw [q₁_fst _ _ hsi, q₃_fst _ _ _ _ _ _ _ _ hs] at h
    exact hk h

/-- **A main round of the second stage and one of the third have different queries**, if the
second stage did not end at a cap or in a search: the third stage starts after more steps than
the round of the second hashed. -/
theorem q₂_ne_q₃ (hL : L.Valid) (r₁ r₂ r₁' r₂' : Digest) (o : Merkle.Opening)
    {ms₁ : List (List UInt8)} (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64) (bs₁ : List Block)
    {msg₂ : List Block → List UInt8} (hmsg₂ : ∀ bs, (msg₂ bs).length < 2 ^ 64)
    {b₂ : List Block} {i : ℕ} (hi : i < b₂.length)
    (hsti : (wrun L.st₂.steps (b₂.take i)).stopped = false) (hsi : L.seed₂ (b₂.take i) = none)
    (hd : (wrun L.st₂.steps b₂).dead = false) (hn : (wrun L.st₂.steps b₂).search = none)
    {ms : List (List UInt8)} (hms : ∀ a ∈ ms, a.length < 2 ^ 64) {bs : List Block}
    (hs : L.seed₃ bs = none) :
    L.q₂ r₁ r₂ ms₁ bs₁ (msgsFrom msg₂ [] (b₂.take i) ++ [msg₂ (b₂.take i)]) (b₂.take i) ≠
      L.q₃ r₁' r₂' o ms₁ bs₁ (msgsFrom msg₂ [] b₂) b₂ ms bs := by
  rw [q₂, WStage.queryC_take _ _ msg₂ hi hsi, q₃, WStage.queryC_main _ _ _ hs]
  refine mainQuery_ne
    ((short_base₂ hL r₁ r₂ hms₁ bs₁).append
      (short_chashed (short_frameAt hL.frame₂_lt _ (short_msgsFrom hmsg₂ b₂) _) hL.st₂.len_lt _ _))
    ((short_base₃ hL r₁' r₂' o hms₁ (short_msgsFrom hmsg₂ b₂) bs₁ b₂).append
      (short_chashed (short_frameAt hL.frame₃_lt _ hms _) hL.st₃.len_lt _ _))
    (WStage.sampleLen_lt hL.st₂ _) (WStage.sampleLen_ne hL.st₂ _)
    (WStage.sampleLen_lt hL.st₃ _) (WStage.sampleLen_ne hL.st₃ _) ?_
  have := chashed_take_lt_run (len := L.st₂.len) (blk := L.st₂.blk)
    (circ := L.circL) gateMono_true (frameAt L.frame₂ L.st₂.steps (msgsFrom msg₂ [] b₂) b₂) hi
    hsti
    (WStage.search_of_seedC_none hsi) (WStage.contDue_of_seedC_none hsi) rfl hd hn
  simp only [tail₂, tail₃, steps₂, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ### The shape -/

section Shape

variable {h₁ h₂ : ℕ} {Ω : Type}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- **A prover in a layout with several chains and searches has the shape `OpenShape`.** For a
valid layout, a prover whose messages are shorter than `2 ^ 64` bytes, and stop rules `S` such
that a round runs only where its schedule has not stopped and after fewer than `2 ^ 64` blocks
of its stage, and a round of the third stage only if the second stage did not end at a cap or
in a search (`hstop₁`, `hstop₂`, `hstop₃`): the rounds of `rulesProver₃ L.rules …` are main
rounds and seeded rounds as `OpenShape` asks. The input of a seeded round is `seedQuery`, on
the 32 bytes `blockSeed` of an earlier block: the root of a stream on the digest of its
sample, a block of the stream on the root, and the work hash on the seed of its search. The
seed is the digest block in the format of `grind`, and block `0` of the stream of the 32
sampled bytes in the circuit format. -/
theorem openShape (hL : L.Valid) (S : OpenRules Ω Block)
    (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64)
    (hstop₁ : ∀ ω bs, S.stop₁ ω bs = false →
      (wrun L.st₁.steps bs).stopped = false ∧ bs.length < UInt64.size)
    (hstop₂ : ∀ ω b₁ bs, S.stop₂ ω b₁ bs = false →
      (wrun L.st₂.steps bs).stopped = false ∧ bs.length < UInt64.size)
    (hstop₃ : ∀ ω b₁ b₂ bs, S.stop₃ ω b₁ b₂ bs = false →
      ((wrun L.st₃.steps bs).stopped = false ∧ bs.length < UInt64.size) ∧
        (wrun L.st₂.steps b₂).dead = false ∧ (wrun L.st₂.steps b₂).search = none) :
    OpenShape
      (rulesProver₃ L.rules h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
      L.rootOf blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs)
      (fun _ _ bs => L.seed₂ bs) (fun _ _ _ bs => L.seed₃ bs) where
  winp_seed _ _ _ _ h := seedQuery_seed h
  winp_index _ _ _ hk hk' h := seedQuery_index hk hk' h
  main₁ _ r₁ _ _ hs := rootOf_queryC hL _ _ _ (hL.chain_ne _) _ _ _ r₁ _ hs
  work₁ ω _ bs _ _ hst hs :=
    WStage.queryC_work hL.st₁ _ _ _ (hstop₁ ω bs hst).1 (hstop₁ ω bs hst).2 hs
  sep₁ ω r₁ b hrun i j hij hj :=
    ⟨fun hsi hsj => q₁_sep hL (hmsg₁ ω) r₁ hij hj (hstop₁ ω _ (hrun i (by omega))).1
        (hstop₁ ω _ (hrun j hj)).1 hsi hsj,
      fun hsi => WStage.seedC_take_ne hij hj.le (hstop₁ ω _ (hrun i (by omega))).1
        (hstop₁ ω _ (hrun j hj)).1 hsi⟩
  main₂ _ r₁ _ _ _ _ hs := rootOf_queryC hL _ _ _ hL.last_ne _ _ _ r₁ _ hs
  work₂ ω _ _ b₁ bs _ _ hst hs :=
    WStage.queryC_work hL.st₂ _ _ _ (hstop₂ ω b₁ bs hst).1 (hstop₂ ω b₁ bs hst).2 hs
  sep₂ ω r₁ r₂ b₁ b hrun i j hij hj :=
    ⟨fun hsi hsj => q₂_sep hL r₁ r₂ (short_msgsFrom (hmsg₁ ω) b₁) b₁ (hmsg₂ ω b₁) hij hj
        (hstop₂ ω b₁ _ (hrun i (by omega))).1 (hstop₂ ω b₁ _ (hrun j hj)).1 hsi hsj,
      fun hsi => WStage.seedC_take_ne hij hj.le (hstop₂ ω b₁ _ (hrun i (by omega))).1
        (hstop₂ ω b₁ _ (hrun j hj)).1 hsi⟩
  main₃ _ t₁ _ _ _ _ _ _ hs := rootOf_queryC hL _ _ _ hL.last_ne _ _ _ (treeRoot t₁) _ hs
  work₃ ω _ _ _ b₁ b₂ bs _ _ hst hs :=
    WStage.queryC_work hL.st₃ _ _ _ (hstop₃ ω b₁ b₂ bs hst).1.1 (hstop₃ ω b₁ b₂ bs hst).1.2 hs
  sep₃ ω t₁ t₂ σ b₁ b₂ b hrun i j hij hj :=
    ⟨fun hsi hsj => q₃_sep hL _ _ _ (short_msgsFrom (hmsg₁ ω) b₁)
        (short_msgsFrom (hmsg₂ ω b₁) b₂) b₁ b₂ (hmsg₃ ω b₁ b₂) hij hj
        (hstop₃ ω b₁ b₂ _ (hrun i (by omega))).1.1 (hstop₃ ω b₁ b₂ _ (hrun j hj)).1.1 hsi hsj,
      fun hsi => WStage.seedC_take_ne hij hj.le (hstop₃ ω b₁ b₂ _ (hrun i (by omega))).1.1
        (hstop₃ ω b₁ b₂ _ (hrun j hj)).1.1 hsi⟩
  cross₁₂ ω r₁ r₂ b₁ b₂ hr₁ _ i hi j _ hsi hsj :=
    q₁_ne_q₂ hL (hmsg₁ ω) r₁ r₂ hi (hstop₁ ω _ (hr₁ i hi)).1 hsi
      (short_msgsFrom_snoc (hmsg₂ ω b₁) _) hsj
  cross₁₃ ω r₁ t₁ t₂ σ b₁ b₂ b₃ hr₁ _ i hi j _ hsi hsj :=
    q₁_ne_q₃ hL (hmsg₁ ω) r₁ _ _ _ hi (hstop₁ ω _ (hr₁ i hi)).1 hsi
      (short_msgsFrom (hmsg₂ ω b₁) b₂) (short_msgsFrom_snoc (hmsg₃ ω b₁ b₂) _) b₂ hsj
  cross₂₃ ω r₁ r₂ t₁ t₂ σ b₁ b₂ b₃ hr₂ hr₃ i hi j hj hsi hsj :=
    q₂_ne_q₃ hL r₁ r₂ _ _ _ (short_msgsFrom (hmsg₁ ω) b₁) b₁ (hmsg₂ ω b₁) hi
      (hstop₂ ω b₁ _ (hr₂ i hi)).1 hsi (hstop₃ ω b₁ b₂ _ (hr₃ j hj)).2.1
      (hstop₃ ω b₁ b₂ _ (hr₃ j hj)).2.2 (short_msgsFrom_snoc (hmsg₃ ω b₁ b₂) _) hsj

/-- **The prover with searches that sends at any rounds has the shape `OpenShape` in a layout
with several chains.** `openShape_weave` for the prover `weaveProverAt₃` and the stop rules
`weaveRulesAt`, with any rounds `due₁`, `due₂`, `due₃`: the shape asks of the messages of the
prover only that they are short, whatever the round at which they are sent, and of the stop
rules what `stopWithAt` gives for any rounds. No law of the rounds is asked. -/
theorem openShape_weaveAt (due₁ due₂ due₃ : List Block → Bool) (hL : L.Valid)
    (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size) (hN₂ : S.N₂ + K₂ ≤ UInt64.size)
    (hN₃ : S.N₃ + K₃ ≤ UInt64.size) (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) :
    OpenShape
      (weaveProverAt₃ due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps L.rules paths₁ paths₂
        rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) L.rootOf
      blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs) (fun _ _ bs => L.seed₂ bs)
      (fun _ _ _ bs => L.seed₃ bs) := by
  refine openShape paths₁ paths₂ rows₁ (fun ω b₁ => rows₂ ω (coinsOf L.st₁.steps b₁))
    (fun ω => workMsgAt due₁ L.st₁.steps (msg₁ ω))
    (fun ω b₁ => workMsgAt due₂ L.st₂.steps (msg₂ ω (coinsOf L.st₁.steps b₁)))
    (fun ω b₁ b₂ =>
      workMsgAt due₃ L.st₃.steps (msg₃ ω (coinsOf L.st₁.steps b₁) (coinsOf L.st₂.steps b₂)))
    (fun ω b₁ b₂ => opened₁ ω (coinsOf L.st₁.steps b₁) (coinsOf L.st₂.steps b₂))
    (fun ω b₁ b₂ b₃ =>
      opened ω (coinsOf L.st₁.steps b₁) (coinsOf L.st₂.steps b₂) (coinsOf L.st₃.steps b₃))
    hL _ (fun ω => length_workMsgAt_lt (hmsg₁ ω)) (fun ω b₁ => length_workMsgAt_lt (hmsg₂ ω _))
    (fun ω b₁ b₂ => length_workMsgAt_lt (hmsg₃ ω _ _)) (fun ω bs h => ?_)
    (fun ω b₁ bs h => ?_) fun ω b₁ b₂ bs h => ?_
  · have := stopWithAt_running h
    exact ⟨this.1, by omega⟩
  · have := stopWithAt_running h
    exact ⟨this.1, by omega⟩
  · simp only [weaveRulesAt, Bool.or_eq_false_iff] at h
    have := stopWithAt_running h.2
    exact ⟨⟨this.1, by omega⟩, h.1.1, by simpa using h.1.2⟩

/-- **The prover with searches in a layout with several chains has the shape `OpenShape`,
with no hypothesis on the stop rules.** For a valid layout, the prover `weaveProver₃` with the
schedules of the layout and the stop rules `weaveRules` over any stop rules `S`, on tapes of
at most `2 ^ 64` blocks. The three hypotheses of `openShape` on the stop rules hold by the
definition of `weaveRules`: a stage stops where its schedule stopped, and the third stage does
not run after a second stage with a search at its cap or open. -/
theorem openShape_weave (hL : L.Valid) (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size) (hN₂ : S.N₂ + K₂ ≤ UInt64.size)
    (hN₃ : S.N₃ + K₃ ≤ UInt64.size) (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) :
    OpenShape
      (weaveProver₃ L.st₁.steps L.st₂.steps L.st₃.steps L.rules paths₁ paths₂ rows₁ rows₂ msg₁
        msg₂ msg₃ opened₁ opened)
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) L.rootOf blockSeed seedQuery
      SeedKVal (fun _ bs => L.seed₁ bs) (fun _ _ bs => L.seed₂ bs)
      (fun _ _ _ bs => L.seed₃ bs) := by
  have key := openShape_weaveAt paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened
    (gateAt L.st₁.steps) (gateAt L.st₂.steps) (gateAt L.st₃.steps) hL S K₁ K₂ K₃ hN₁ hN₂ hN₃ hmsg₁
    hmsg₂ hmsg₃
  rwa [weaveProverAt₃_gateAt, weaveRulesAt_gateAt] at key

end Shape

end WorkChainLayout

/-! ## The five chains of the Rust, with searches -/

/-- The layout of the five chains of the Rust with searches. The schedule of the first
stage is `sW ++ sC ++ sR ++ sS ++ sO`: the steps of the witness-binding chain, of the circuit
chain, of the reduction chain, of the ring-switch chain, and those of the opening chain before
the second commitment. The opening chain is the chain of the stages `st₂` and `st₃`. The
searches of the circuit chain have the circuit format (`proof/prover.rs:66`,
`proof/reductions/sumcheck.rs:46-64`), and those of the other chains the format of `grind`
(`pcs/mod.rs:546`). `len₁`, `bits₁` and `blk₁` are the bytes of a sample, the bits of a search
and the number of a later block of a stream, at each step of the first stage.

The framer of each stage is `Framer.atCoin` of `frame`, at the schedule of the stage: the first
round of a `coin` step absorbs the messages `frame a` of the message `a` of the prover, and a
search absorbs nothing before it (`frameAt_atCoin`, `workAdd_atCoin`). The Rust absorbs a
message before the search that follows it; `WorkChainLayout.withFrames` gives the layout with
other framers, and `Framer.atFirst` (`WorkChainsFirst.lean`) is the framer of that order.

The circuit chain absorbs the statement bytes `stmt` before the first root. The witness-binding
chain and the opening chain absorb `head` before the first root, and the opening chain its
other headers after it (`postO₁`, the context below, `postO₂`). `head` is the part of the policy
that the key fixes. With `head = []` the two chains absorb the root first, the order of upstream
`main` (`pcs/beep/mod.rs:244-247`), and the frame, the number of data words and the masking seed
are in `post` and `postO₁`. In the precomputed order (proposed, on a local branch of the Rust)
the transcript state of each of the two chains after the items that the key fixes is computed
at keygen, and a proof absorbs the root, and for a seeded key then the seed, into a copy of it.
For a seeded key these items are the frame, a mask layout version, the pad count and the number
of data words; for placement S′ the layout version is that of S′'s own rule, the pad item is the
region, `128 R` words, and the occupied words follow the number of data words. Hashing a copy of
a state is hashing the concatenation, so that order is `head` of these items, with the seed in
`post` and `postO₁` for a seeded key; an S′ key has no seed. On that branch the circuit chain,
and the reduction and ring-switch chains through their exchange, absorb an S′ key's occupied
words right after the frame. Both come after the root, so they are in `post`.

The reduction chain and the ring-switch chain absorb the context that the last round of the circuit
chain sampled (`pcs/mod.rs:335`, from `proof/prover.rs:99-100`): the 32 bytes of the last
block before the first step of the reduction chain. The opening chain absorbs the context that the
last round of the ring-switch chain sampled (`pcs/beep/mod.rs:766`, from `pcs/mod.rs:393`). So `sC`
and `sS` should end with a `coin` step; this is not a law of the layout. -/
def rustWorkChains (sW sC sR sS sO : List (WStep Block)) (stmt head : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8)) (len₁ bits₁ blk₁ : ℕ → ℕ) (st₂ st₃ : WStage) :
    WorkChainLayout where
  chainOf i :=
    if i < sW.length then .witnessBinding
    else if i < sW.length + sC.length then .circuitProof
    else if i < sW.length + sC.length + sR.length then .fp64Reduction
    else if i < sW.length + sC.length + sR.length + sS.length then .ringSwitch
    else .opening
  start
    | .witnessBinding => 0
    | .circuitProof => sW.length
    | .fp64Reduction => sW.length + sC.length
    | .ringSwitch => sW.length + sC.length + sR.length
    | .opening => sW.length + sC.length + sR.length + sS.length
    | _ => 0
  last := .opening
  pre
    | .witnessBinding, _, _ => head
    | .circuitProof, _, _ => stmt
    | .fp64Reduction, _, bs => [linkContext bs]
    | .ringSwitch, _, bs =>
      [linkContext (bs.take (gateCut
        (fun t => decide (sW.length + sC.length ≤ (sW ++ sC ++ sR ++ sS ++ sO).length - t))
        (sW ++ sC ++ sR ++ sS ++ sO) bs))]
    | .opening, _, _ => head
    | _, _, _ => []
  post
    | .opening, ms, bs => postO₁ ms bs ++ linkContext bs :: postO₂ ms bs
    | k, ms, bs => post k ms bs
  off
    | .witnessBinding => (Transcript.encode (absorbs head)).length
    | .circuitProof => (Transcript.encode (absorbs stmt)).length
    | .fp64Reduction => 41
    | .ringSwitch => 41
    | .opening => (Transcript.encode (absorbs head)).length
    | _ => 0
  frame₁ := Framer.atCoin (sW ++ sC ++ sR ++ sS ++ sO) frame
  frame₂ := Framer.atCoin st₂.steps frame
  frame₃ := Framer.atCoin st₃.steps frame
  circ k := decide (k = .circuitProof)
  st₁ := { steps := sW ++ sC ++ sR ++ sS ++ sO, len := len₁, bits := bits₁, blk := blk₁ }
  st₂ := st₂
  st₃ := st₃

/-- With the empty head, the witness-binding chain and the opening chain of `rustWorkChains`
absorb nothing before the first root: their headers `pre` are `[]` and the root is at byte
`off = 0`. This is the order of upstream `main`, which absorbs the root first
(`pcs/beep/mod.rs:244-247`). The statements take `head` as a parameter; this theorem pins that
`head = []` is that order. -/
theorem rustWorkChains_head_nil (sW sC sR sS sO : List (WStep Block))
    (stmt : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8)) (len₁ bits₁ blk₁ : ℕ → ℕ) (st₂ st₃ : WStage) :
    let L := rustWorkChains sW sC sR sS sO stmt [] post postO₁ postO₂ frame len₁ bits₁ blk₁ st₂ st₃
    (∀ ms bs, L.pre .witnessBinding ms bs = [] ∧ L.pre .opening ms bs = []) ∧
      L.off .witnessBinding = 0 ∧ L.off .opening = 0 :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩

/-- **The layout of the five chains with searches is valid** if the statement, the head, the
headers and the framed messages are shorter than `2 ^ 64` bytes and the stages are valid. The
offset of the root is the length of the encoded `pre` in each chain, by its definition. -/
theorem rustWorkChains_valid (sW sC sR sS sO : List (WStep Block))
    (stmt head : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8)) (len₁ bits₁ blk₁ : ℕ → ℕ) (st₂ st₃ : WStage)
    (hstmt : ∀ x ∈ stmt, x.length < 2 ^ 64) (hhead : ∀ x ∈ head, x.length < 2 ^ 64)
    (hpost : ∀ k ms bs, ∀ x ∈ post k ms bs, x.length < 2 ^ 64)
    (hpostO₁ : ∀ ms bs, ∀ x ∈ postO₁ ms bs, x.length < 2 ^ 64)
    (hpostO₂ : ∀ ms bs, ∀ x ∈ postO₂ ms bs, x.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ x ∈ frame a, x.length < 2 ^ 64)
    (hlen₁ : ∀ t, len₁ t ≠ 0 ∧ len₁ t < 2 ^ 64) (hbits₁ : ∀ t, bits₁ t < 2 ^ 32)
    (hblk₁ : ∀ t, blk₁ t < 2 ^ 32) (hst₂ : st₂.Valid) (hst₃ : st₃.Valid) :
    (rustWorkChains sW sC sR sS sO stmt head post postO₁ postO₂ frame len₁ bits₁ blk₁ st₂
      st₃).Valid where
  start_le i := by
    simp only [rustWorkChains]
    split_ifs <;> simp only <;> omega
  chain_ne i := by
    simp only [rustWorkChains]
    split_ifs <;> rfl
  last_ne := rfl
  off_pre k ms bs := by
    cases k <;>
      simp [rustWorkChains, absorbs, Transcript.encode, Transcript.Entry.bytes,
        Transcript.Entry.payload, length_linkContext]
  pre_lt k ms bs x hx := by
    cases k <;> simp only [rustWorkChains, List.mem_singleton, List.not_mem_nil] at hx
    case circuitProof => exact hstmt x hx
    case opening => exact hhead x hx
    case witnessBinding => exact hhead x hx
    all_goals rw [hx, length_linkContext]; norm_num
  post_lt k ms bs x hx := by
    cases k <;> simp only [rustWorkChains] at hx
    case opening =>
      rcases List.mem_append.mp hx with hx | hx
      · exact hpostO₁ ms bs x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [length_linkContext]; norm_num
        · exact hpostO₂ ms bs x hx
    all_goals exact hpost _ ms bs x hx
  frame₁_lt := Framer.atCoin_short _ hframe
  frame₂_lt := Framer.atCoin_short _ hframe
  frame₃_lt := Framer.atCoin_short _ hframe
  st₁ := ⟨fun t => (hlen₁ t).1, fun t => (hlen₁ t).2, hbits₁, hblk₁⟩
  st₂ := hst₂
  st₃ := hst₃

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.Blake2sChains
public import PQZcash.Hinoki.ZK.Blake2sOpenWork

@[expose] public section

/-!
# The queries of a stage with proofs of work

`Blake2sOpenWork.lean` states the retry theorem with an early opening and proofs of work for a
prover of the shape `OpenShape`. This file has the state of a schedule with searches after some
blocks, and the queries of its main rounds. `WorkChains.lean` and `WorkChainsShape.lean` build a
layout with several chains from them.

## The Rust

`grind` (`transcript/mod.rs:109-120`) finalizes the running transcript to a digest (`:110`), hashes
the seed and the nonces `0, 1, …` in the context of the work until one answer has `bits` leading
zeros (`:85-94`, `:96-107`), and absorbs the nonce as 8 bytes (`:118`). The digest is not absorbed,
and no rejected answer is.

`fill_sampling_bytes` (`transcript/mod.rs:67-73`) absorbs a marker and the number of bytes,
finalizes the state to a digest, hashes the digest to the root of a stream, hashes the root with
the index `i` to block `i` of the stream (`suite.rs`, `expand` and `Reader`), and absorbs the
sampled bytes once.

## The model

A stage has a schedule `List (WStep Block)` (`WorkSchedule.lean`), and every round has one block,
the answer to its query. A step `coin lead` is `lead` rounds and then the round of a block of the
game; a step `work lead ok cap` is `lead` rounds, the round of the seed and the rounds of the
answers. The state of the schedule after some blocks is `wrun`. The first round of a step is a
main round. It asks:

* at a `coin` step, the digest of a sample of `len` bytes (`Transcript.sampleQuery`): the first
  call of a squeeze if the step has lead blocks;
* at a search, the digest of the transcript (`Transcript.digestQuery`), or the digest of a sample
  of 32 bytes if the search samples its seed (`WorkChains.lean` chooses).

In both cases the transcript first absorbs the messages that the framer of the stage gives for
this round (`Framer`): a function of the number of steps left, the message of the prover at the
round and the blocks of the `coin` rounds so far.

`mainQuery` is the query of a main round. `mainQuery_ne` says that two of them on transcripts of
different length differ, and `rootAt_mainQuery` that each holds the first root. The other rounds
are seeded: the query is a function of an earlier block (`WorkChains.lean`).

A round adds to the transcript (`workAdd`): the messages of the framer at the first round of a
step; the sampled bytes at the last round of a `coin` step, the round of block `0` of the stream;
the absorbed nonce at an accepted answer; and nothing at the other rounds.

## The framer

`Framer.Short` is the only law of a framer that the layout theorems use. Two framers are defined
in the library. `Framer.atCoin` absorbs the message of the prover at the first round of a `coin`
step and nothing at a search: then a search hashes a transcript that does not hold the message
that follows it (`workAdd_atCoin`). This is the layout `rustWorkChains` of every endpoint above
these files, except the statements of `WorkChainsFirst.lean` and `RecoveryRomFirstWork.lean`,
which take any valid layout. `Framer.atFirst` (`WorkChainsFirst.lean`) absorbs the message at
the first step after a `coin` step, a search included: the order of the Rust, which absorbs a
message, then searches, then samples.

What is not claimed: a framer is a table of what is absorbed where; no theorem says that a
framer is the table of the Rust at a revision.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

/-! ## The schedule along a run -/

section Machine

variable {B : Type}

/-- A step of the schedule reads one block. -/
theorem WState.len_step (s : WState B) (b : B) : (s.step b).len = s.len + 1 := by
  rcases s with ⟨todo, search, dead, len⟩
  unfold WState.step
  split_ifs
  · rfl
  · split <;> first | rfl | (split_ifs <;> rfl)

/-- A dead stage stays dead. -/
theorem WState.dead_step {s : WState B} (h : s.dead = true) (b : B) :
    (s.step b).dead = true := by
  simp [WState.step, WState.stopped, h]

/-- The number of blocks after a run from a state. -/
theorem foldl_step_len (bs : List B) (s : WState B) :
    (bs.foldl WState.step s).len = s.len + bs.length := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, WState.len_step, List.length_cons]
    omega

/-- The state after the blocks `bs` has read `bs.length` blocks. -/
theorem wrun_len (steps : List (WStep B)) (bs : List B) : (wrun steps bs).len = bs.length := by
  rw [wrun, foldl_step_len]
  simp

/-- The state after more blocks. -/
theorem wrun_append (steps : List (WStep B)) (bs t : List B) :
    wrun steps (bs ++ t) = t.foldl WState.step (wrun steps bs) := by
  rw [wrun, List.foldl_append]
  rfl

/-- A run from a dead state ends dead. -/
theorem foldl_step_dead {s : WState B} (h : s.dead = true) (t : List B) :
    (t.foldl WState.step s).dead = true := by
  induction t generalizing s with
  | nil => exact h
  | cons b t ih => exact ih (WState.dead_step h b)

/-- A run that does not end dead was not dead before. -/
theorem wrun_dead_append {steps : List (WStep B)} {bs : List B} (t : List B)
    (h : (wrun steps (bs ++ t)).dead = false) : (wrun steps bs).dead = false := by
  by_contra h'
  rw [Bool.not_eq_false] at h'
  rw [wrun_append, foldl_step_dead h'] at h
  cases h

/-- A longer prefix of a list is a shorter one and at least one more element. -/
theorem exists_take_eq_append_cons {b : List B} {i j : ℕ} (hij : i < j) (hj : j ≤ b.length) :
    ∃ x t, b.take j = b.take i ++ x :: t := by
  have h : (b.take j).take i ++ (b.take j).drop i = b.take j := List.take_append_drop i _
  rw [List.take_take, Nat.min_eq_left hij.le] at h
  cases hd : (b.take j).drop i with
  | nil =>
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_take, List.length_nil] at this
    omega
  | cons x t => exact ⟨x, t, by rw [← h, hd]⟩

end Machine

/-! ## The steps of the transcript of a stage -/

section Framing

/-- **A framer**: what the transcript absorbs at the first round of a step, before anything
else of that step. It reads the number of steps of the schedule of its stage that are left
(which names the step, since the number of blocks is random), the message of the prover at
that round, and the blocks of the `coin` rounds of the stage so far. The result is the list of
the absorbed messages, in order: `[]` absorbs nothing.

A framer is consulted at the first round of every step, a search included, so it can absorb the
message of the prover before a search, split a message into frames by the step, and absorb a
label or a function of the blocks so far at a step whose message is empty. It is not consulted
at a later block of a stream (`contDue` in `WorkChains.lean`): the Rust absorbs nothing between
the blocks of a sample.

A layout has one framer for each of its three stages (`WorkChainLayout` in
`WorkChainsShape.lean`), since the number of steps left is that of one stage. -/
def Framer : Type := ℕ → List UInt8 → List Block → List (List UInt8)

/-- A framer keeps short messages short: every message that it absorbs for a message of the
prover shorter than `2 ^ 64` bytes is shorter than `2 ^ 64` bytes. This is all that the layout
theorems ask of a framer. No injectivity is asked: the hiding argument does not use that the
transcript binds the messages. -/
def Framer.Short (f : Framer) : Prop :=
  ∀ left a coins, a.length < 2 ^ 64 → ∀ x ∈ f left a coins, x.length < 2 ^ 64

/-- **The framer of a layout that absorbs the message at the `coin` step.** With `left` steps
of the schedule `steps` left, it absorbs `frame a` unless the step is a search, where it absorbs
nothing. It does not read the blocks. `WorkChains.frameAt_atCoin` says what it absorbs along a
run, and `workAdd_atCoin` what a round then adds. -/
def Framer.atCoin (steps : List (WStep Block)) (frame : List UInt8 → List (List UInt8)) :
    Framer := fun left a _ =>
  match steps.drop (steps.length - left) with
  | .work _ _ _ :: _ => []
  | _ => frame a

/-- `Framer.atCoin` is short when `frame` keeps short messages short. -/
theorem Framer.atCoin_short (steps : List (WStep Block))
    {frame : List UInt8 → List (List UInt8)}
    (h : ∀ a, a.length < 2 ^ 64 → ∀ x ∈ frame a, x.length < 2 ^ 64) :
    (Framer.atCoin steps frame).Short := by
  intro left a coins ha x hx
  unfold Framer.atCoin at hx
  split at hx
  · exact absurd hx List.not_mem_nil
  · exact h a ha x hx

end Framing

section Steps

variable (len : ℕ → ℕ)

/-- The schedule is at a search. With `search = none` the search has not read its first
block. -/
def isDigest (s : WState Block) : Bool :=
  match s.todo with
  | .work _ _ _ :: _ => true
  | _ => false

/-- The number of lead blocks of the step that the schedule is at. -/
def leadOf (s : WState Block) : ℕ :=
  match s.todo with
  | .coin lead :: _ => lead
  | .work lead _ _ :: _ => lead
  | [] => 0

/-- The steps that a round appends to the transcript, for the state `s` before the round, the
messages `fa` that the framer of the stage gives at this round, and the block `b`. `len` reads
the number of steps of the schedule that are left.

* The first round of a step, a `coin` step or a search, absorbs the messages `fa`.
* The first round of a `coin` step without lead blocks is also its last, and then adds the
  sample of `len` bytes: a sample in one call.
* The last round of a `coin` step with lead blocks adds the sample: the first `len` bytes of
  its block, which is block `0` of the stream.
* An accepted answer of a search adds the nonce in 8 bytes.

A lead block, the seed of a search and a rejected answer add nothing. -/
def workAdd (s : WState Block) (fa : List (List UInt8)) (b : Block) : List Transcript.Entry :=
  if s.stopped then [] else
    (if s.search.isNone then absorbs fa else []) ++
    match s.todo, s.search with
    | .coin lead :: _, none =>
      if lead = 0 then [.sampled (b.toList.take (len s.todo.length))] else []
    | .coin lead :: _, some (_, k) =>
      if k + 1 < lead then [] else [.sampled (b.toList.take (len s.todo.length))]
    | .work lead ok _ :: _, some (_, k) =>
      if k < lead then []
      else if ok b then [.absorbed (encodeU64 (UInt64.ofNat (k - lead)).toNat)] else []
    | _, _ => []

variable {len}

/-- **The steps of a round with the message absorbed at the `coin` step only.** If the framer
gives `frame a` unless the schedule is at a search (`Framer.atCoin` along a run, by
`WorkChains.frameAt_atCoin`), a round adds: the framed message at the first round of a `coin`
step, and with it the sample if the step has no lead blocks; the sample at the last round of a
`coin` step with lead blocks; the nonce at an accepted answer of a search; and nothing
otherwise. No search absorbs a message. -/
theorem workAdd_atCoin (frame : List UInt8 → List (List UInt8)) (s : WState Block)
    (a : List UInt8) (b : Block) :
    workAdd len s (if isDigest s then [] else frame a) b =
      if s.stopped then [] else
        match s.todo, s.search with
        | .coin lead :: _, none =>
          if lead = 0 then absorbs (frame a) ++ [.sampled (b.toList.take (len s.todo.length))]
          else absorbs (frame a)
        | .coin lead :: _, some (_, k) =>
          if k + 1 < lead then [] else [.sampled (b.toList.take (len s.todo.length))]
        | .work lead ok _ :: _, some (_, k) =>
          if k < lead then []
          else if ok b then [.absorbed (encodeU64 (UInt64.ofNat (k - lead)).toNat)] else []
        | _, _ => [] := by
  rcases s with ⟨todo, search, dead, n⟩
  by_cases hst : (WState.mk todo search dead n).stopped = true
  · simp [workAdd, hst]
  · rw [Bool.not_eq_true] at hst
    rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩ <;> rcases search with _ | ⟨p, k⟩ <;>
        simp only [workAdd, isDigest, hst, Bool.false_eq_true, ↓reduceIte, Option.isNone_none,
          Option.isNone_some, List.nil_append, absorbs, List.map_nil]
      · split_ifs <;> simp

/-! ### The steps grow -/

/-- A round inside a search adds a step or stays inside a search: the indicator of being in a
search is at most the steps added plus the indicator after the round. The potential argument of
`WorkChains.chainAdd_pot`. -/
theorem workAdd_pot (s : WState Block) (fa : List (List UInt8)) (b : Block) :
    (if s.search.isSome then 1 else 0) ≤
      (workAdd len s fa b).length + if (s.step b).search.isSome then 1 else 0 := by
  rcases s with ⟨todo, search, dead, n⟩
  by_cases hst : (WState.mk todo search dead n).stopped = true
  · simp [WState.step, hst]
  · rw [Bool.not_eq_true] at hst
    cases todo with
    | nil => simp [WState.stopped] at hst
    | cons st rest =>
      cases st with
      | coin lead =>
        cases search with
        | none => simp
        | some pk =>
          obtain ⟨p, k⟩ := pk
          simp only [WState.step, workAdd, hst, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp_all
      | work lead ok cap =>
        cases search with
        | none => simp
        | some pk =>
          obtain ⟨p, k⟩ := pk
          simp only [WState.step, workAdd, hst, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> first | omega | simp_all

/-- The first round of a step adds the messages of the framer, which its query hashes, and
then one more step or an open step, unless the stage is dead after it. This holds at a `coin`
step and at a search: a search absorbs the messages before it asks for its digest or its
seed. -/
theorem workAdd_main (s : WState Block) (fa : List (List UInt8)) (b : Block)
    (hs : s.stopped = false) (hn : s.search = none) :
    (absorbs fa).length ≤ (workAdd len s fa b).length ∧
      ((s.step b).dead = false →
        (absorbs fa).length + 1 ≤
          (workAdd len s fa b).length + if (s.step b).search.isSome then 1 else 0) := by
  rcases s with ⟨todo, search, dead, n⟩
  cases hn
  cases todo with
  | nil => simp [WState.stopped] at hs
  | cons st rest =>
    cases st with
    | coin lead =>
      by_cases hl : lead = 0
      · subst hl
        simp [WState.step, workAdd, hs]
      · simp [WState.step, workAdd, hs, hl]
    | work lead ok cap =>
      refine ⟨by simp [workAdd, hs], fun hd => ?_⟩
      by_cases hc : cap = 0
      · subst hc
        simp [WState.step, hs] at hd
      · simp [WState.step, workAdd, hs, hc]

/-! ### The steps are short -/

/-- No steps are short. -/
theorem short_nil : Short [] := fun _ he => absurd he List.not_mem_nil

/-- The steps a round adds are short when the messages of the framer are: the absorbed
messages, a sample of at most one block, and a nonce of 8 bytes. Used by
`WorkChains.short_chainAdd`. -/
theorem short_workAdd (s : WState Block) {fa : List (List UInt8)}
    (hfa : ∀ x ∈ fa, x.length < 2 ^ 64) (b : Block) : Short (workAdd len s fa b) := by
  have hsam : ∀ m : ℕ, Short [Transcript.Entry.sampled (b.toList.take m)] := fun m =>
    Short.cons (by
      simp only [Transcript.Entry.payload, List.length_take, Vector.length_toList]
      omega) short_nil
  have habs : Short (if s.search.isNone then absorbs fa else []) := by
    split_ifs
    · exact short_absorbs hfa
    · exact short_nil
  unfold workAdd
  by_cases hst : s.stopped = true
  · simp only [hst, ↓reduceIte]
    exact short_nil
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    refine habs.append ?_
    split
    · split_ifs
      · exact hsam _
      · exact short_nil
    · split_ifs
      · exact short_nil
      · exact hsam _
    · split_ifs
      · exact short_nil
      · exact Short.cons (by simp [Transcript.Entry.payload]) short_nil
      · exact short_nil
    · exact short_nil

/-- Every entry of a list of short messages is short, and so is the default `[]` past its end.
Feeds `WorkChains.short_frameAt`. -/
theorem length_getD_lt {ms : List (List UInt8)} (hms : ∀ a ∈ ms, a.length < 2 ^ 64) (i : ℕ) :
    (ms.getD i []).length < 2 ^ 64 := by
  by_cases hi : i < ms.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hms _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

end Steps

/-! ## The queries of a main round -/

section Queries

/-- The query of a main round after the steps `H`: the digest of the transcript before a
search, or a sample of `n` bytes. -/
def mainQuery (ctx : Context) (dig : Bool) (H : List Transcript.Entry) (n : ℕ) :
    Context × List UInt8 :=
  match dig with
  | true => (⟨ctx, H⟩ : Transcript).digestQuery
  | false => (⟨ctx, H⟩ : Transcript).sampleQuery n

/-- The query of a main round is in the context `ctx`, whether it is a digest or a sample. -/
theorem mainQuery_fst (ctx : Context) (dig : Bool) (H : List Transcript.Entry) (n : ℕ) :
    (mainQuery ctx dig H n).1 = ctx := by
  cases dig <;> rfl

/-- **Main rounds after steps of different lengths have different queries.** Two samples by
`Transcript.sampleQuery_inj`, two digests by `Transcript.digestQuery_inj`, and a digest and a
sample by `Transcript.digestQuery_ne_sampleQuery`, for short steps and samples of at least one
byte. -/
theorem mainQuery_ne {ctx ctx' : Context} {d d' : Bool} {H H' : List Transcript.Entry}
    {n n' : ℕ} (hH : Short H) (hH' : Short H') (hn : n < 2 ^ 64) (hn0 : n ≠ 0)
    (hn' : n' < 2 ^ 64) (hn0' : n' ≠ 0) (hlen : H.length ≠ H'.length) :
    mainQuery ctx d H n ≠ mainQuery ctx' d' H' n' := by
  intro e
  cases d <;> cases d'
  · have := (Transcript.sampleQuery_inj (t := ⟨ctx, H⟩) (t' := ⟨ctx', H'⟩) hH hH' hn hn' e).1
    exact hlen (congrArg (fun t : Transcript => t.history.length) this)
  · exact Transcript.digestQuery_ne_sampleQuery (t := ⟨ctx', H'⟩) (t' := ⟨ctx, H⟩) hH' hH hn
      hn0 e.symm
  · exact Transcript.digestQuery_ne_sampleQuery (t := ⟨ctx, H⟩) (t' := ⟨ctx', H'⟩) hH hH' hn'
      hn0' e
  · have := Transcript.digestQuery_inj (t := ⟨ctx, H⟩) (t' := ⟨ctx', H'⟩) hH hH' e
    exact hlen (congrArg (fun t : Transcript => t.history.length) this)

/-- A digest query holds the digest that its transcript absorbed after the steps `A`, at the
offset of the bytes of `A`. -/
theorem rootAt_digestQuery (k : Context) (A H : List Transcript.Entry) (r : Digest) :
    rootAt (Transcript.encode A).length
      ((⟨k, A ++ .absorbed r.toList :: H⟩ : Transcript).digestQuery).2 = r := by
  have e : ((⟨k, A ++ .absorbed r.toList :: H⟩ : Transcript).digestQuery).2 =
      Transcript.encode A ++ ((0 :: DelimitedCodec.encodeU64 r.toList.length) ++
        (r.toList ++ Transcript.encode H)) := by
    simp [Transcript.digestQuery, Transcript.encode, Transcript.Entry.bytes,
      Transcript.Entry.tag, Transcript.Entry.payload]
  have hd : (Transcript.encode A ++ ((0 :: DelimitedCodec.encodeU64 r.toList.length) ++
      (r.toList ++ Transcript.encode H))).drop ((Transcript.encode A).length + 9) =
      r.toList ++ Transcript.encode H := by
    rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]
    exact List.drop_left' (l₁ := 0 :: DelimitedCodec.encodeU64 r.toList.length) (by simp)
  rw [e, rootAt, hd]
  refine Vector.ext fun i hi => ?_
  rw [Vector.getElem_ofFn, List.getD_append _ _ _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- A main query holds the digest that its transcript absorbed after the steps `A`. -/
theorem rootAt_mainQuery (ctx : Context) (d : Bool) (A H : List Transcript.Entry) (r : Digest)
    (n : ℕ) :
    rootAt (Transcript.encode A).length (mainQuery ctx d (A ++ .absorbed r.toList :: H) n).2 =
      r := by
  cases d
  · exact rootAt_sampleQuery ctx A H r n
  · exact rootAt_digestQuery ctx A H r

end Queries

/-! ## The messages of a prover along a run -/

section Messages

/-- Message `k ≤ bs.length` of the run on `bs`, with the message after `bs` appended, is the
message on `pre` and the first `k` blocks of `bs`. With `getD_msgsFrom` it lets
`WorkChains.chashed_msgsFrom_take` compare a prefix of a run with the whole run. -/
theorem getD_msgsFrom_snoc (msg : List Block → List UInt8) :
    ∀ (bs pre : List Block) {k : ℕ}, k ≤ bs.length →
      (msgsFrom msg pre bs ++ [msg (pre ++ bs)]).getD k [] = msg (pre ++ bs.take k)
  | [], pre, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    simp [msgsFrom]
  | x :: bs, pre, 0, _ => by simp [msgsFrom]
  | x :: bs, pre, k + 1, hk => by
    have := getD_msgsFrom_snoc msg bs (pre ++ [x]) (k := k) (by simpa using hk)
    simpa [msgsFrom, List.append_assoc] using this

/-- Message `k < bs.length` of the run on `bs` is the message on `pre` and the first `k` blocks
of `bs`: the prover's message at a round depends only on the blocks before it. -/
theorem getD_msgsFrom (msg : List Block → List UInt8) :
    ∀ (bs pre : List Block) {k : ℕ}, k < bs.length →
      (msgsFrom msg pre bs).getD k [] = msg (pre ++ bs.take k)
  | [], _, k, hk => by simp at hk
  | x :: bs, pre, 0, _ => by simp [msgsFrom]
  | x :: bs, pre, k + 1, hk => by
    have := getD_msgsFrom msg bs (pre ++ [x]) (k := k) (by simpa using hk)
    simpa [msgsFrom, List.append_assoc] using this

/-- The messages of a prover are short if each is. -/
theorem short_msgsFrom {msg : List Block → List UInt8} (hmsg : ∀ bs, (msg bs).length < 2 ^ 64)
    (bs : List Block) : ∀ a ∈ msgsFrom msg [] bs, a.length < 2 ^ 64 := by
  intro a ha
  obtain ⟨bs', rfl⟩ := mem_msgsFrom ha
  exact hmsg _

/-- The messages up to the one of a round are short if each is. -/
theorem short_msgsFrom_snoc {msg : List Block → List UInt8}
    (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) (bs : List Block) :
    ∀ a ∈ msgsFrom msg [] bs ++ [msg bs], a.length < 2 ^ 64 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact short_msgsFrom hmsg bs a h
  · rw [List.mem_singleton.mp h]
    exact hmsg _

end Messages

/-! ## A stage with searches -/

/-- A stage of a transcript with searches: its schedule, the number of bytes of a sample, the
number of bits of a search, the number of a block in its stream, and the rounds that ask the
digest of their chain. `len`, `bits`, `blk` and `dig` read the number of steps of the schedule
that are left, so each round and each search has its own. -/
structure WStage where
  /-- The schedule. -/
  steps : List (WStep Block)
  /-- The number of bytes that a squeeze samples: the length that its query holds. The step
  of the transcript holds that many of the first bytes of the blocks of the squeeze, which
  have 32 each. -/
  len : ℕ → ℕ
  /-- The number of bits of a search. -/
  bits : ℕ → ℕ
  /-- For a `coin` step without lead blocks: `0` if it is a sample in one call, and `j` if its
  block is block `j` of the stream of the squeeze before it. -/
  blk : ℕ → ℕ
  /-- For a `coin` step without lead blocks that is not a later block of a stream: the round
  asks the digest of its chain (`Transcript.digestQuery`) where a sample in one call asks the
  digest of a sample (`WStage.digC` in `WorkChains.lean`). No other round reads it. The default
  is that no round does, which is every stage without a digest round. -/
  dig : ℕ → Bool := fun _ => false

/-- A sample has at least one byte and fewer than `2 ^ 64`, the bits of a search fit 4 bytes,
and so does the number of a block of a stream. -/
structure WStage.Valid (W : WStage) : Prop where
  len_ne : ∀ n, W.len n ≠ 0
  len_lt : ∀ n, W.len n < 2 ^ 64
  bits_lt : ∀ n, W.bits n < 2 ^ 32
  blk_lt : ∀ n, W.blk n < 2 ^ 32

/-- A state that is not stopped is not dead. -/
theorem WState.dead_of_stopped {B : Type} {s : WState B} (h : s.stopped = false) :
    s.dead = false := by
  rw [WState.stopped, Bool.or_eq_false_iff] at h
  exact h.1

end PQZcash.Hinoki.ZK

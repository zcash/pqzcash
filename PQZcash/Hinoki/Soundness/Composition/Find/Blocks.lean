module

public import PQZcash.Hinoki.Soundness.Composition.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Find.Search

@[expose] public section

/-!
# The finder of a block in its set

`BlockHit accept count log` says that there are a state, functions that give the answers of the
log, and a first entry of the log that is a query of the block from the state, such that the
block that the functions give is accepted. This file makes it a search.

* Whether a query is one of a block from a state (`InBlock`) is decided: the query is read back
  (`stepsOf?`), and the steps after the state have to be fewer than `count` samples of 16 bytes
  (`inBlock_iff`). The state need not be valid.
* The state is one of those that the states which the log samples from went through
  (`prefixStates`), and the functions are the answers of the log.
* `blockFinder accept count` is the finder of `BlockHit accept count`.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-! ## The steps of a query after a state -/

/-- **The steps that the state of a query has after the state `s`**, with the number of bytes
that the query samples: for a query to the transcript oracle that samples from a state with
the context of `s` whose history begins with that of `s`. -/
def stepsOf? (s : Transcript) : blake3.Query → Option (List Transcript.Entry × ℕ)
  | ⟨.transcript, input⟩ => Transcript.stepsAfter? s.context s.history input
  | ⟨.merkleLeaf, _⟩ => none
  | ⟨.merkleSaltedLeaf, _⟩ => none
  | ⟨.merkleNode, _⟩ => none
  | ⟨.bindingWeights, _⟩ => none

/-- The reader gives steps and a number exactly when the steps have payloads shorter than
`2 ^ 64` bytes, the number is less than `2 ^ 64`, and the query samples that many bytes from
`s` after the steps. -/
theorem stepsOf?_eq_some_iff {s : Transcript} {x : blake3.Query} {more : List Transcript.Entry}
    {len : ℕ} :
    stepsOf? s x = some (more, len)
      ↔ (∀ e ∈ more, e.payload.length < 2 ^ 64) ∧ len < 2 ^ 64
        ∧ x = ⟨.transcript, (⟨s.context, s.history ++ more⟩ : Transcript).sampleQuery len⟩ := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    refine (Transcript.stepsAfter?_eq_some_iff (context := s.context) (history := s.history)
      (input := input) (more := more) (len := len)).trans ?_
    constructor
    · rintro ⟨hvalid, hlen, rfl⟩
      exact ⟨hvalid, hlen, rfl⟩
    · rintro ⟨hvalid, hlen, h⟩
      exact ⟨hvalid, hlen, eq_of_heq (Sigma.mk.inj h).right⟩
  all_goals
    constructor
    · intro h
      exact absurd h (Option.some_ne_none (more, len)).symm
    · rintro ⟨-, -, h⟩
      exact absurd (Sigma.mk.inj h).left (by decide)

/-! ## Whether a query is one of a block -/

/-- Whether a step is a sample of 16 bytes: the steps between the queries of a block. -/
def isBlockStep : Transcript.Entry → Bool
  | .sampled output => output.length == 16
  | .absorbed _ => false

/-- The first 16 bytes of the answer made from 16 bytes are those bytes. -/
theorem toList_firstBytes_padBlock {bytes : List UInt8} (h : bytes.length = 16) :
    (firstBytes 16 (by decide) (padBlock bytes)).toList = bytes := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < bytes.length := h2
    simp [firstBytes, padBlock, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The state after samples of 16 bytes has the context of the state and its history with the
samples after it. -/
theorem afterSamples_eq (s : Transcript) (blocks : List Block) :
    afterSamples s blocks = ⟨s.context, s.history ++ blocks.map fun block =>
      Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList⟩ := by
  rw [← context_afterSamples s blocks, ← history_afterSamples s blocks]

/-- **A query is one of a block exactly when it is read as one**: it samples 16 bytes from the
state after fewer than `count` steps that are samples of 16 bytes. -/
theorem inBlock_iff {count : ℕ} {s : Transcript} {x : blake3.Query} :
    InBlock count s x
      ↔ ∃ p, stepsOf? s x = some p
        ∧ (p.snd = 16 ∧ p.fst.length < count ∧ ∀ e ∈ p.fst, isBlockStep e = true) := by
  constructor
  · rintro ⟨blocks, hcount, rfl⟩
    refine ⟨(blocks.map fun block =>
      Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList, 16), ?_, rfl, ?_, ?_⟩
    · refine stepsOf?_eq_some_iff.mpr ⟨fun e he => ?_, by norm_num, by rw [afterSamples_eq]⟩
      obtain ⟨block, -, rfl⟩ := List.mem_map.mp he
      change (firstBytes 16 (by decide) block).toList.length < 2 ^ 64
      rw [Vector.length_toList]
      norm_num
    · rw [List.length_map]
      exact hcount
    · intro e he
      obtain ⟨block, -, rfl⟩ := List.mem_map.mp he
      simp [isBlockStep]
  · rintro ⟨⟨more, len⟩, hsome, hlen, hcount, hsteps⟩
    have hlen16 : len = 16 := hlen
    subst hlen16
    obtain ⟨-, -, hx⟩ := stepsOf?_eq_some_iff.mp hsome
    have hmap : ((more.map fun e => padBlock e.payload).map fun block =>
        Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList) = more := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id more]
      refine List.map_congr_left fun e he => ?_
      have hstep := hsteps e he
      cases e with
      | absorbed message => exact absurd hstep (by simp [isBlockStep])
      | sampled output =>
        have hout : output.length = 16 := by simpa [isBlockStep] using hstep
        exact congrArg Transcript.Entry.sampled (toList_firstBytes_padBlock hout)
    refine ⟨more.map fun e => padBlock e.payload, ?_, ?_⟩
    · rw [List.length_map]
      exact hcount
    · rw [afterSamples_eq, hmap]
      exact hx

/-- Whether a query is one of a block is decided by reading the query back. -/
instance InBlock.decidable (count : ℕ) (s : Transcript) (x : blake3.Query) :
    Decidable (InBlock count s x) :=
  decidable_of_iff _ inBlock_iff.symm

/-- Whether a state can start a block is decided by its last step. -/
instance StartsBlock.decidable (s : Transcript) : Decidable (StartsBlock s) :=
  match h : s.history.getLast? with
  | some (.sampled output) => isFalse fun hstart => hstart output h
  | some (.absorbed message) => isTrue fun output hlast => absurd (h.symm.trans hlast) (by simp)
  | none => isTrue fun output hlast => absurd (h.symm.trans hlast) (by simp)

/-! ## The finder -/

/-- The condition of `BlockHit` on a state, functions and an entry of the log: what the
definition says after the entry and the functions are named. -/
def BlockHitAt (accept : blake3.Log → Transcript → List F128 → Bool) (count : ℕ)
    (log : blake3.Log) (s : Transcript) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) : Prop :=
  s.Valid ∧ StartsBlock s ∧ InBlock count s split.entry.fst
    ∧ (∀ e' ∈ split.before, ¬InBlock count s e'.fst)
    ∧ (∀ x ∈ blockQueries O s count, x ∈ log.keys)
    ∧ accept split.before s (blockOf O s count) = true

/-- The condition of `BlockHit` is decided, part by part. -/
instance BlockHitAt.decidable (accept : blake3.Log → Transcript → List F128 → Bool) (count : ℕ)
    (log : blake3.Log) (s : Transcript) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (BlockHitAt accept count log s O split) := by
  unfold BlockHitAt
  exact inferInstance

/-- **A block runs the same against the answers of the log**: if the log holds the queries of
the block against functions that give its answers, the queries and the block against the
answers of the log are the same. -/
theorem block_answersOf {log : blake3.Log} {O : blake3.Tables} (hO : Agrees O log)
    {s : Transcript} {count : ℕ} (hqueries : ∀ x ∈ blockQueries O s count, x ∈ log.keys)
    (accept : List F128 → Bool) :
    blockQueries (answersOf log) s count = blockQueries O s count
      ∧ accept (blockOf (answersOf log) s count) = accept (blockOf O s count) := by
  obtain ⟨hrun, hsame⟩ := run_answersOf (blockTest accept count s) hO
    (by rw [queries_blockTest]; exact hqueries)
  rw [runTables_blockTest, runTables_blockTest] at hrun
  rw [queries_blockTest, queries_blockTest] at hsame
  exact ⟨hsame, hrun⟩

/-- **The finder of a block in its set**: the search of `BlockHit accept count` through the
states that the log's samples went through and the entries of the log, with the answers of the
log as the functions. The witness names the state and the entry. -/
def blockFinder (accept : blake3.Log → Transcript → List F128 → Bool) (count : ℕ) :
    Finder (BlockHit accept count) :=
  Finder.ofSplits (BlockHitAt accept count) prefixStates
    (fun log => by
      constructor
      · rintro ⟨s, O, after, e, before, hs, hstart, hsplit, hin, hfirst, hO, hq, hacc⟩
        exact ⟨s, O, after, e, before, hsplit, hO, hs, hstart, hin, hfirst, hq, hacc⟩
      · rintro ⟨s, O, after, e, before, hsplit, hO, hs, hstart, hin, hfirst, hq, hacc⟩
        exact ⟨s, O, after, e, before, hs, hstart, hsplit, hin, hfirst, hO, hq, hacc⟩)
    (fun log s O split hsplit _ h => by
      obtain ⟨hs, -, ⟨blocks, -, hx⟩, -⟩ := h
      have hmem : split.entry.fst ∈ log.keys :=
        List.mem_keys_of_mem (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
      rw [hx, afterSamples_eq] at hmem
      exact mem_prefixStates (by rw [← afterSamples_eq]; exact valid_afterSamples hs blocks)
        (by norm_num) hmem)
    (fun log s O split _ hO h => by
      obtain ⟨hs, hstart, hin, hfirst, hq, hacc⟩ := h
      obtain ⟨hsame, hrun⟩ := block_answersOf hO hq (accept split.before s)
      exact ⟨hs, hstart, hin, hfirst, by rw [hsame]; exact hq, by rw [hrun]; exact hacc⟩)

end PQZcash.Hinoki.Composition

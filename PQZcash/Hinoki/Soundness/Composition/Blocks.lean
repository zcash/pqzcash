module

public import PQZcash.Hinoki.Soundness.Composition.Challenges
public import PQZcash.Oracle.Potential

@[expose] public section

/-!
# A block of challenges

The verifier samples a block of `count` elements of the field with `2 ^ 128` elements with one
query for each, and each query has in its input the bytes that the queries before it gave. A
reduction bounds the density of a set of whole blocks, and not a set for each element. So the
block in its set is an event of `count` answers together, and an adversary may ask the queries
of the block in any order.

* `blockTest accept count s` is the computation that samples the block from the state `s` and
  says whether `accept` holds of it. `InBlock count s x` says that `x` is one of the queries
  that it can make.
* `chance_blockTest_le`: against fresh answers the test passes with probability at most the
  share of the blocks that `accept` holds of.
* `BlockHit accept count log`: for some state `s` that starts a block, the log has the answers
  to the queries of the block from `s`, and `accept before s` holds of the block, where `before`
  is the log before the first of its entries that is a query of the block. So the set of the
  block may depend on the state and on everything that was asked before the block was touched.
* `chance_blockTest_le_of_density`: if at most `m * (2 ^ 128) ^ count / 2 ^ 128` blocks are
  accepted, the test passes with probability at most `m / 2 ^ 128`.
* `blockHit_logFrom`: a run that asks the queries of a block from such a state, with `accept`
  of the block for the log before the block is touched, ends with such a log.

## What is proved

The chance of the test of a block, and that the log of a run has a block in its set, for the
blocks of any states that do not end with a sample. A state of the verifier before a block ends
with the nonce of a proof of work, which is absorbed. The bound does not use the proof of work: the
factor `2 ^ work` of the formula is proved in `PQZcash/Hinoki/Soundness/Composition/Work.lean`
(`workHit_prob_le`). That a run of the verifier has the queries of its blocks in its log, and that a
set of a reduction is fixed by the log before its block is touched, is not proved here.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## The queries of a block -/

/-- The transcript after a sample of 16 bytes whose query got the answer `block`. -/
def afterSample (t : Transcript) (block : Block) : Transcript :=
  { t with history := t.history ++ [.sampled (firstBytes 16 (by decide) block).toList] }

/-- The transcript after samples of 16 bytes whose queries got the answers `blocks`. -/
def afterSamples (t : Transcript) (blocks : List Block) : Transcript :=
  blocks.foldl afterSample t

/-- A sample keeps a transcript valid. -/
theorem valid_afterSample {t : Transcript} (ht : t.Valid) (block : Block) :
    (afterSample t block).Valid := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · rw [List.mem_singleton.mp he]
    change (firstBytes 16 (by decide) block).toList.length < 2 ^ 64
    rw [Vector.length_toList]
    norm_num

/-- Samples keep a transcript valid. -/
theorem valid_afterSamples {t : Transcript} (ht : t.Valid) (blocks : List Block) :
    (afterSamples t blocks).Valid := by
  induction blocks generalizing t with
  | nil => exact ht
  | cons block blocks ih => exact ih (valid_afterSample ht block)

/-- Samples keep the context. -/
theorem context_afterSamples (t : Transcript) (blocks : List Block) :
    (afterSamples t blocks).context = t.context := by
  induction blocks generalizing t with
  | nil => rfl
  | cons block blocks ih => exact ih (afterSample t block)

/-- Samples add their outputs to the history. -/
theorem history_afterSamples (t : Transcript) (blocks : List Block) :
    (afterSamples t blocks).history
      = t.history ++ blocks.map fun block =>
        Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList := by
  induction blocks generalizing t with
  | nil => exact (List.append_nil _).symm
  | cons block blocks ih =>
    refine (ih (afterSample t block)).trans ?_
    change (t.history ++ [_]) ++ _ = _
    rw [List.append_assoc, List.map_cons, List.singleton_append]

/-- **The test of a block**: sample `count` elements from the state `t`, 16 bytes each, and say
whether `accept` holds of the block. -/
def blockTest : (List F128 → Bool) → ℕ → Transcript → Blake3Comp Bool
  | accept, 0, _ => .pure (accept [])
  | accept, count + 1, t =>
    .query .transcript (t.sampleQuery 16) fun block =>
      blockTest (fun rest => accept (fieldOfBlock block :: rest)) count (afterSample t block)

/-- The queries that sample a block of `count` elements from the state `t`. -/
def blockQueries (O : blake3.Tables) (t : Transcript) : ℕ → List blake3.Query
  | 0 => []
  | count + 1 =>
    ⟨.transcript, t.sampleQuery 16⟩
      :: blockQueries O (afterSample t (O .transcript (t.sampleQuery 16))) count

/-- Against fixed functions the test says whether `accept` holds of the block that the verifier
samples. -/
theorem runTables_blockTest (O : blake3.Tables) (accept : List F128 → Bool) (count : ℕ)
    (t : Transcript) : (blockTest accept count t).runTables O = accept (blockOf O t count) := by
  induction count generalizing accept t with
  | zero => rfl
  | succ count ih => exact ih _ _

/-- The test asks the queries that sample the block. -/
theorem queries_blockTest (O : blake3.Tables) (accept : List F128 → Bool) (count : ℕ)
    (t : Transcript) : (blockTest accept count t).queries O = blockQueries O t count := by
  induction count generalizing accept t with
  | zero => rfl
  | succ count ih => exact congrArg (List.cons _) (ih _ _)

/-- `x` is a query of a block of `count` elements from the state `s`: it samples 16 bytes from
`s` after fewer than `count` samples of 16 bytes, whatever their answers were. -/
def InBlock (count : ℕ) (s : Transcript) (x : blake3.Query) : Prop :=
  ∃ blocks : List Block, blocks.length < count
    ∧ x = ⟨.transcript, (afterSamples s blocks).sampleQuery 16⟩

/-- A query that the test of a block can make is a query of the block. -/
theorem inBlock_of_reaches {accept : List F128 → Bool} {count : ℕ} {t : Transcript}
    {x : blake3.Query} (h : (blockTest accept count t).Reaches x) : InBlock count t x := by
  induction count generalizing accept t with
  | zero => exact absurd h (not_reaches_pure _ _)
  | succ count ih =>
    rcases reaches_query_iff.mp h with rfl | ⟨block, h⟩
    · exact ⟨[], Nat.succ_pos _, rfl⟩
    · obtain ⟨blocks, hlength, hx⟩ := ih h
      exact ⟨block :: blocks, Nat.succ_lt_succ hlength, hx⟩

/-- The queries that sample a block against fixed functions are queries of the block. -/
theorem inBlock_of_mem_blockQueries {O : blake3.Tables} {count : ℕ} {t : Transcript}
    {x : blake3.Query} (h : x ∈ blockQueries O t count) : InBlock count t x := by
  rw [← queries_blockTest O (fun _ => true)] at h
  exact inBlock_of_reaches (reaches_of_mem_queries _ O h)

/-- A state that a block can start from: its history does not end with a sample. A state of the
verifier before a block ends with the nonce of a proof of work. -/
def StartsBlock (s : Transcript) : Prop :=
  ∀ output, s.history.getLast? ≠ some (.sampled output)

/-- Two lists that are equal after elements with a property are added to each, and that do not
end with such an element, are equal. -/
theorem eq_of_append_eq_append {α : Type*} {P : α → Prop} {a b l l' : List α}
    (h : a ++ l = b ++ l') (hl : ∀ e ∈ l, P e) (hl' : ∀ e ∈ l', P e)
    (ha : ∀ e, a.getLast? = some e → ¬P e) (hb : ∀ e, b.getLast? = some e → ¬P e) : a = b := by
  rcases List.append_eq_append_iff.mp h with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · rcases List.eq_nil_or_concat c with rfl | ⟨c', e, rfl⟩
    · exact (List.append_nil _).symm
    · exact absurd (hl e (by simp)) (hb e (by simp))
  · rcases List.eq_nil_or_concat c with rfl | ⟨c', e, rfl⟩
    · exact List.append_nil _
    · exact absurd (hl' e (by simp)) (ha e (by simp))

/-- **A query is in the block of one state.** Two valid states that can start a block, and that
have a query of their blocks in common, are the same state. -/
theorem eq_of_inBlock {count count' : ℕ} {s s' : Transcript} {x : blake3.Query}
    (hs : s.Valid) (hs' : s'.Valid) (hstart : StartsBlock s) (hstart' : StartsBlock s')
    (h : InBlock count s x) (h' : InBlock count' s' x) : s = s' := by
  obtain ⟨blocks, -, rfl⟩ := h
  obtain ⟨blocks', -, hx⟩ := h'
  have hquery : (afterSamples s blocks).sampleQuery 16 = (afterSamples s' blocks').sampleQuery 16 :=
    eq_of_heq (Sigma.mk.inj hx).2
  have hstate := (Transcript.sampleQuery_inj (valid_afterSamples hs blocks)
    (valid_afterSamples hs' blocks') (by norm_num) (by norm_num) hquery).1
  have hcontext : s.context = s'.context := by
    rw [← context_afterSamples s blocks, ← context_afterSamples s' blocks', hstate]
  have hhistory : s.history = s'.history := by
    have happend := congrArg Transcript.history hstate
    rw [history_afterSamples, history_afterSamples] at happend
    refine eq_of_append_eq_append (P := fun e => ∃ output, e = .sampled output) happend ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨block, -, rfl⟩ := List.mem_map.mp he
      exact ⟨_, rfl⟩
    · intro e he
      obtain ⟨block, -, rfl⟩ := List.mem_map.mp he
      exact ⟨_, rfl⟩
    · rintro e he ⟨output, rfl⟩
      exact hstart output he
    · rintro e he ⟨output, rfl⟩
      exact hstart' output he
  obtain ⟨context, history⟩ := s
  obtain ⟨context', history'⟩ := s'
  cases hcontext
  cases hhistory
  rfl

/-! ## The chance of a block -/

/-- The number of elements with a property is the sum of 1 over them. -/
theorem ncard_setOf_eq_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = ∑ x, if P x then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]

/-- The accepted blocks of `count + 1` elements are counted by their first element. -/
theorem ncard_accepted_succ (accept : List F128 → Bool) (count : ℕ) :
    {p : Fin (count + 1) → F128 | accept (List.ofFn p) = true}.ncard
      = ∑ a : F128, {p : Fin count → F128 | accept (a :: List.ofFn p) = true}.ncard := by
  rw [ncard_setOf_eq_sum]
  simp_rw [ncard_setOf_eq_sum]
  rw [← Fintype.sum_prod_type'
    fun (a : F128) (p : Fin count → F128) => if accept (a :: List.ofFn p) = true then 1 else 0]
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ => F128) _ _ fun ap => ?_).symm
  rw [show (Fin.consEquiv fun _ => F128) ap = Fin.cons ap.1 ap.2 from rfl, List.ofFn_cons]

/-- **The chance of a block.** Against fresh answers, the test of a block from a valid state
passes with probability at most the share of the blocks that are accepted: their number, times
`2 ^ -128` for each element. -/
theorem chance_blockTest_le (accept : List F128 → Bool) (count : ℕ) {t : Transcript}
    (ht : t.Valid) :
    chance (blockTest accept count t) []
      ≤ ({p : Fin count → F128 | accept (List.ofFn p) = true}.ncard : ℝ≥0∞)
        * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count := by
  induction count generalizing accept t with
  | zero =>
    rw [show blockTest accept 0 t = .pure (accept []) from rfl, chance_pure, pow_zero, mul_one]
    by_cases hacc : accept [] = true
    · have hmem : (fun _ => 0) ∈ {p : Fin 0 → F128 | accept (List.ofFn p) = true} := by
        simpa using hacc
      have hpos := (Set.ncard_pos).mpr ⟨_, hmem⟩
      simp only [hacc, ↓reduceIte]
      exact_mod_cast hpos
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
      exact zero_le
  | succ count ih =>
    have hfresh : ∀ block : Block,
        chance (blockTest (fun rest => accept (fieldOfBlock block :: rest)) count
            (afterSample t block)) [⟨⟨.transcript, t.sampleQuery 16⟩, block⟩]
          = chance (blockTest (fun rest => accept (fieldOfBlock block :: rest)) count
            (afterSample t block)) [] := by
      intro block
      refine chance_of_untouched _ [] _ fun e he hreach => ?_
      rw [List.mem_singleton.mp he] at hreach
      obtain ⟨blocks, -, hx⟩ := inBlock_of_reaches hreach
      have hstate := (Transcript.sampleQuery_inj ht
        (valid_afterSamples (valid_afterSample ht block) blocks) (by norm_num) (by norm_num)
        (eq_of_heq (Sigma.mk.inj hx).2)).1
      have hhistory := congrArg Transcript.history hstate
      rw [history_afterSamples] at hhistory
      have hlength := congrArg List.length hhistory
      simp [afterSample] at hlength
    calc chance (blockTest accept (count + 1) t) []
        = ∑ block, uniform Block block
            * chance (blockTest (fun rest => accept (fieldOfBlock block :: rest)) count
              (afterSample t block)) [⟨⟨.transcript, t.sampleQuery 16⟩, block⟩] := by
          exact chance_query (spec := blake3) .transcript (t.sampleQuery 16) _ []
      _ = ∑ block, uniform Block block
            * chance (blockTest (fun rest => accept (fieldOfBlock block :: rest)) count
              (afterSample t block)) [] :=
          Finset.sum_congr rfl fun block _ => by rw [hfresh]
      _ ≤ ∑ block, uniform Block block
            * (fun a : F128 =>
              ({p : Fin count → F128 | accept (a :: List.ofFn p) = true}.ncard : ℝ≥0∞)
                * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count) (fieldOfBlock block) :=
          Finset.sum_le_sum fun block _ => by
            gcongr
            exact ih _ (valid_afterSample ht block)
      _ ≤ ((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a : F128,
            ({p : Fin count → F128 | accept (a :: List.ofFn p) = true}.ncard : ℝ≥0∞)
              * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count := by
          refine sum_uniform_comp_le fieldOfBlock (fun a : F128 =>
            ({p : Fin count → F128 | accept (a :: List.ofFn p) = true}.ncard : ℝ≥0∞)
              * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count) fun a => ?_
          have h : (uniform Block).toOuterMeasure {b | fieldOfBlock b = a}
              ≤ ((1 : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) :=
            uniform_fieldOfBlock_le (T := {a}) (Set.ncard_singleton a).le
          rw [Nat.cast_one, one_div] at h
          exact h
      _ = _ := by
          rw [ncard_accepted_succ, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring

/-- The chance of a block whose accepted blocks have density at most `m / 2 ^ 128`. -/
theorem chance_blockTest_le_of_density {accept : List F128 → Bool} {count m : ℕ} {t : Transcript}
    (ht : t.Valid)
    (hdensity : {p : Fin count → F128 | accept (List.ofFn p) = true}.ncard * 2 ^ 128
      ≤ m * (2 ^ 128) ^ count) :
    chance (blockTest accept count t) [] ≤ (m : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
  have hne : ((2 ^ 128 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : ((2 ^ 128 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcancel := ENNReal.mul_inv_cancel hne htop
  have hcast : ({p : Fin count → F128 | accept (List.ofFn p) = true}.ncard : ℝ≥0∞)
      * ((2 ^ 128 : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) * ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ count := by
    exact_mod_cast hdensity
  calc chance (blockTest accept count t) []
      ≤ ({p : Fin count → F128 | accept (List.ofFn p) = true}.ncard : ℝ≥0∞)
        * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count := chance_blockTest_le accept count ht
    _ = ({p : Fin count → F128 | accept (List.ofFn p) = true}.ncard : ℝ≥0∞)
          * ((2 ^ 128 : ℕ) : ℝ≥0∞)
          * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹ * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count) := by
        rw [mul_assoc, ← mul_assoc ((2 ^ 128 : ℕ) : ℝ≥0∞) _ _, hcancel, one_mul]
    _ ≤ (m : ℝ≥0∞) * ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ count
          * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹ * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count) := by
        gcongr
    _ = (m : ℝ≥0∞) * ((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹
          * (((2 ^ 128 : ℕ) : ℝ≥0∞) * ((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ count := by ring
    _ = (m : ℝ≥0∞) / (2 ^ 128 : ℕ) := by rw [hcancel, one_pow, mul_one, div_eq_mul_inv]

/-! ## A block in its set -/

/-- **A block in its set.** For some valid state `s` that can start a block, the log has the
answers to the queries that sample the block of `count` elements from `s`, and `accept before s`
holds of the block, where `before` is the log before the first of its entries that is a query of
the block. The functions `O` are any that give the answers of the log. -/
def BlockHit (accept : blake3.Log → Transcript → List F128 → Bool) (count : ℕ)
    (log : blake3.Log) : Prop :=
  ∃ (s : Transcript) (O : blake3.Tables) (after : blake3.Log)
    (e : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
    s.Valid ∧ StartsBlock s ∧ log = after ++ e :: before ∧ InBlock count s e.1
      ∧ (∀ e' ∈ before, ¬InBlock count s e'.1)
      ∧ (∀ e' ∈ log, O e'.1.1 e'.1.2 = e'.2)
      ∧ (∀ x ∈ blockQueries O s count, x ∈ log.keys)
      ∧ accept before s (blockOf O s count) = true

open Classical in
/-- The block that a query touches first: the state that can start a block which the query is a
query of, if the log has no query of that block yet, with the log. There is at most one such
state. -/
noncomputable def blockStarts (count : ℕ) (log : blake3.Log) (x : blake3.Query) :
    List (blake3.Log × Transcript) :=
  if h : ∃ s : Transcript, s.Valid ∧ StartsBlock s ∧ InBlock count s x
      ∧ ∀ e ∈ log, ¬InBlock count s e.1
  then [(log, Classical.choose h)] else []

/-- The first query of a block that is asked starts the block of its state. -/
theorem mem_blockStarts {count : ℕ} {log : blake3.Log} {x : blake3.Query} {s : Transcript}
    (hs : s.Valid) (hstart : StartsBlock s) (hx : InBlock count s x)
    (hlog : ∀ e ∈ log, ¬InBlock count s e.1) : (log, s) ∈ blockStarts count log x := by
  have hex : ∃ s' : Transcript, s'.Valid ∧ StartsBlock s' ∧ InBlock count s' x
      ∧ ∀ e ∈ log, ¬InBlock count s' e.1 := ⟨s, hs, hstart, hx, hlog⟩
  have hchoose : Classical.choose hex = s := by
    obtain ⟨hs', hstart', hx', -⟩ := Classical.choose_spec hex
    exact eq_of_inBlock hs' hs hstart' hstart hx' hx
  unfold blockStarts
  split
  · exact List.mem_singleton.mpr (by rw [← hchoose])
  · next h => exact absurd hex h

/-! ## The blocks of a run -/

/-- A list with an element that has a property splits at the last such element. -/
theorem exists_split_last {α : Type*} {P : α → Prop} :
    ∀ l : List α, (∃ e ∈ l, P e) →
      ∃ after e before, l = after ++ e :: before ∧ P e ∧ ∀ e' ∈ before, ¬P e'
  | [], h => by
    obtain ⟨e, he, -⟩ := h
    cases he
  | a :: l, h => by
    by_cases hl : ∃ e ∈ l, P e
    · obtain ⟨after, e, before, rfl, he, hbefore⟩ := exists_split_last l hl
      exact ⟨a :: after, e, before, rfl, he, hbefore⟩
    · obtain ⟨e, he, hP⟩ := h
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨[], e, l, rfl, hP, fun e' he' hP' => hl ⟨e', he', hP'⟩⟩
      · exact absurd ⟨e, he, hP⟩ hl

/-- **A block of a run in its set.** Suppose that a computation, run against the functions `O`,
asks the queries that sample a block of `count` elements from a valid state `s` that can start a
block, and that `accept before s` holds of the block for the log `before` any entry that is a
query of the block. Then the log of the run has a block in its set. -/
theorem blockHit_logFrom {α : Type} {accept : blake3.Log → Transcript → List F128 → Bool}
    {count : ℕ} (A : Blake3Comp α) (O : blake3.Tables) {s : Transcript} (hs : s.Valid)
    (hstart : StartsBlock s) (hcount : 0 < count)
    (hqueries : ∀ x ∈ blockQueries O s count, x ∈ A.queries O)
    (hacc : ∀ after e before, A.logFrom O [] = after ++ e :: before → InBlock count s e.1 →
      accept before s (blockOf O s count) = true) :
    BlockHit accept count (A.logFrom O []) := by
  have hspec := A.logFrom_spec O (log := []) fun _ he => by cases he
  have hfirst : (⟨.transcript, s.sampleQuery 16⟩ : blake3.Query) ∈ blockQueries O s count := by
    obtain ⟨count, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcount.ne'
    exact List.mem_cons_self
  obtain ⟨after, e, before, hlog, hx, hbefore⟩ := exists_split_last
    (P := fun e : Σ x : blake3.Query, blake3.range x.1 => InBlock count s e.1) (A.logFrom O [])
    ⟨_, A.mem_logFrom O (hqueries _ hfirst), inBlock_of_mem_blockQueries hfirst⟩
  exact ⟨s, O, after, e, before, hs, hstart, hlog, hx, hbefore, hspec.2.2,
    fun x hx' => List.mem_keys_of_mem (A.mem_logFrom O (hqueries x hx')),
    hacc after e before hlog hx⟩

end PQZcash.Hinoki.Composition

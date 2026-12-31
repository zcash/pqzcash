module

public import PQZcash.Hinoki.Soundness.Composition.Work

@[expose] public section

/-!
# A test behind a proof of work

`PQZcash/Hinoki/Soundness/Composition/Work.lean` puts a proof of work in front of a block of a
fixed number of field elements. This file puts it in front of any test whose queries are
samples from the state that absorbed the nonce: the test may ask a number of them that the
answers decide, and it may read them as it likes.

* `workThen C asked bits t nonce` is the computation that asks the digest of `t` and the hash
  of the work, and runs the test `C` if the hash passes. It says no if the work was among the
  queries `asked`. `workTest` is the case of the test of a block.
* `chance_workThen_le`: the test passes with probability at most `2 ^ -bits` times the chance
  of `C` against fresh answers, given a log that has none of the samples that `C` can ask.
* `WorkTestHit C bits count log`: for some transcript and nonce, the log has the answers to
  the digest, to the work, which passes, and to the queries of the test `C before s`, which
  passes, where `s` is the state after the nonce and `before` is the log before the first
  query that touched the test. A test is touched as a block of `count` samples is
  (`TouchesWork`): by one of the first `count` samples from `s`, and by the work for the digest
  that the log has.
* `workTestHit_prob_le`: **the product**. If every test `C before s` asks only samples among
  the first `count` from `s`, and passes against fresh answers with probability at most `d`,
  a computation ends with such a log, in which no two digests agree in their first 32 bytes,
  with probability at most `2 ^ -bits * d` for each of its queries.
* `workTestHit_logFrom`: a run that asks the digest, a work that passes and the queries of the
  test, which passes, has `WorkTestHit` in its log, *or* `WorkGuess`. The test need not ask
  anything: then the work is the query that touches it.

## What is proved

The bound and the event of a run, for any family of tests. The chance of a test against fresh
answers is a hypothesis here: `PQZcash/Hinoki/Soundness/Composition/Positions.lean` proves it
for the positions of a level's queries.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## The test -/

/-- **A test behind a proof of work**: ask the digest of `t` and the hash of the work for `bits`
bits and the nonce, and, if the hash passes, run the test `C`. The test says no if the work is
among the queries `asked`. -/
def workThen (C : Blake3Comp Bool) (asked : List blake3.Query) (bits : ℕ) (t : Transcript)
    (nonce : UInt64) : Blake3Comp Bool :=
  .query .transcript t.digestQuery fun digest =>
    if (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ asked then
      .pure false
    else
      .query .transcript (Transcript.workQuery digest bits nonce) fun answer =>
        if bits ≤ Transcript.leadingZeros 8 answer then C else .pure false

/-- The chance of the work and the test, given a log that has neither the work nor a sample
that the test can ask: `2 ^ -bits` for the work, times the chance of the test against fresh
answers. -/
theorem chance_workThenTail_le {C : Blake3Comp Bool} {bits count : ℕ} {s : Transcript}
    {d : ℝ≥0∞} (hbits : bits ≤ 64) (hreach : ∀ x, C.Reaches x → InBlock count s x)
    (hchance : chance C [] ≤ d) (work : Context × List UInt8)
    (hwork : ¬InBlock count s ⟨.transcript, work⟩) {log : blake3.Log}
    (hlog : ∀ e ∈ log, ¬InBlock count s e.1)
    (hnew : (⟨.transcript, work⟩ : blake3.Query) ∉ log.keys) :
    chance (MultiOracleComp.query (spec := blake3) .transcript work fun answer =>
        if bits ≤ Transcript.leadingZeros 8 answer then C else .pure false) log
      ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * d := by
  refine (chance_query_of_none (spec := blake3) (i := .transcript) (t := work) _
    (List.dlookup_eq_none.mpr hnew)).trans_le ?_
  calc ∑ answer : Block, uniform Block answer
        * chance (if bits ≤ Transcript.leadingZeros 8 answer then C else .pure false)
          (⟨⟨.transcript, work⟩, answer⟩ :: log)
      ≤ ∑ answer : Block,
          {b : Block | bits ≤ Transcript.leadingZeros 8 b}.indicator (uniform Block) answer
            * d := by
        refine Finset.sum_le_sum fun answer _ => ?_
        by_cases hpass : bits ≤ Transcript.leadingZeros 8 answer
        · rw [Set.indicator_of_mem (show answer ∈ {b : Block | bits ≤ Transcript.leadingZeros 8 b}
            from hpass)]
          simp only [hpass, ↓reduceIte]
          have huntouched := chance_of_untouched C []
            (⟨⟨.transcript, work⟩, answer⟩ :: log) fun e he hreach' => by
              rcases List.mem_cons.mp he with rfl | he
              · exact hwork (hreach _ hreach')
              · exact hlog e he (hreach _ hreach')
          rw [List.nil_append] at huntouched
          rw [huntouched]
          gcongr
        · rw [Set.indicator_of_notMem
            (show answer ∉ {b : Block | bits ≤ Transcript.leadingZeros 8 b} from hpass)]
          simp only [hpass, ↓reduceIte, chance_pure, Bool.false_eq_true, mul_zero, zero_mul,
            le_refl]
    _ = (uniform Block).toOuterMeasure {b | bits ≤ Transcript.leadingZeros 8 b} * d := by
        rw [PMF.toOuterMeasure_apply_fintype, Finset.sum_mul]
    _ = (2 ^ bits : ℝ≥0∞)⁻¹ * d := by
        rw [Transcript.leadingZeros_prob (by norm_num) (by omega)]

/-- **The chance of a test behind a proof of work.** Take a transcript whose context is not the
one of the proofs of work, and a work of at most 64 bits. Given a log that has none of the first
`count` samples from the state after the nonce, a test that asks only such samples passes
behind the work with probability at most `2 ^ -bits` times its chance against fresh answers,
when the whole test says no for a work that is in the log. The log may have the digest. -/
theorem chance_workThen_le {C : Blake3Comp Bool} {bits count : ℕ} {t : Transcript}
    {nonce : UInt64} {d : ℝ≥0∞} (hcontext : t.context ≠ .openingWork) (hbits : bits ≤ 64)
    (hreach : ∀ x, C.Reaches x → InBlock count (afterWork t nonce) x)
    (hchance : chance C [] ≤ d) {log : blake3.Log}
    (hlog : ∀ e ∈ log, ¬InBlock count (afterWork t nonce) e.1) :
    chance (workThen C log.keys bits t nonce) log ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * d := by
  have hscontext : (afterWork t nonce).context ≠ .openingWork := hcontext
  -- What follows the digest, given a log that has no sample of the test and has the work only
  -- if `log` has it.
  have hrest : ∀ (digest : Block) (log' : blake3.Log),
      (∀ e ∈ log', ¬InBlock count (afterWork t nonce) e.1) →
      ((⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∉ log.keys →
        (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∉ log'.keys) →
      chance (if (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ log.keys
          then .pure false
          else MultiOracleComp.query (spec := blake3) .transcript
            (Transcript.workQuery digest bits nonce) fun answer =>
              if bits ≤ Transcript.leadingZeros 8 answer then C else .pure false) log'
        ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * d := by
    intro digest log' hlog' hnew
    by_cases hasked : (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query)
        ∈ log.keys
    · simp only [hasked, ↓reduceIte, chance_pure, Bool.false_eq_true]
      exact zero_le
    · simp only [hasked, ↓reduceIte]
      exact chance_workThenTail_le hbits hreach hchance _
        (not_inBlock_workQuery hscontext _ _ _) hlog' (hnew hasked)
  cases hd : List.dlookup (⟨.transcript, t.digestQuery⟩ : blake3.Query) log with
  | some digest =>
    refine (chance_query_of_some (spec := blake3) (i := .transcript) (t := t.digestQuery) _
      hd).trans_le ?_
    exact hrest digest log hlog id
  | none =>
    refine (chance_query_of_none (spec := blake3) (i := .transcript) (t := t.digestQuery) _
      hd).trans_le ?_
    have hsum : ∑ digest : Block, uniform Block digest = 1 :=
      (tsum_fintype fun digest : Block => uniform Block digest).symm.trans (PMF.tsum_coe _)
    refine (Finset.sum_le_sum fun digest _ => mul_le_mul_right
      (hrest digest (⟨⟨.transcript, t.digestQuery⟩, digest⟩ :: log) ?_ ?_) _).trans_eq ?_
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact not_inBlock_digestQuery t nonce
      · exact hlog e he
    · intro hnew hmem
      rw [List.keys_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · have hquery : Transcript.workQuery digest bits nonce = t.digestQuery :=
          eq_of_heq (Sigma.mk.inj heq).2
        exact hcontext (congrArg Prod.fst hquery).symm
      · exact hnew hmem
    · change ∑ digest : Block, uniform Block digest * _ = _
      rw [← Finset.sum_mul, hsum, one_mul]

/-- Against fixed functions, if the work was not among the queries `asked` and it passes, the
test behind it says what the test says. -/
theorem runTables_workThen {O : blake3.Tables} {C : Blake3Comp Bool} {asked : List blake3.Query}
    {bits : ℕ} {t : Transcript} {nonce : UInt64}
    (hasked : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
      blake3.Query) ∉ asked)
    (hpass : bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))) :
    (workThen C asked bits t nonce).runTables O = C.runTables O := by
  simp only [workThen, runTables, hasked, hpass, ↓reduceIte]

/-- The test behind a proof of work asks the digest, the work and the queries of the test, and
nothing else. -/
theorem mem_queries_workThen {O : blake3.Tables} {C : Blake3Comp Bool}
    {asked : List blake3.Query} {bits : ℕ} {t : Transcript} {nonce : UInt64} {x : blake3.Query}
    (hx : x ∈ (workThen C asked bits t nonce).queries O) :
    x = ⟨.transcript, t.digestQuery⟩
      ∨ x = ⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩
      ∨ x ∈ C.queries O := by
  by_cases hasked : (⟨.transcript,
      Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ : blake3.Query) ∈ asked
  · simp only [workThen, queries, hasked, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact Or.inl hx
  · by_cases hpass : bits ≤ Transcript.leadingZeros 8
        (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
    · simp only [workThen, queries, hasked, hpass, ↓reduceIte, List.mem_cons] at hx
      exact hx
    · simp only [workThen, queries, hasked, hpass, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)

/-! ## A test behind a proof of work that passes -/

/-- **A test behind a proof of work passes.** For some valid transcript `t`, not one of the
proofs of work, and some nonce: the log has the answers to the digest of `t`, to the work for
`bits` bits and the nonce, which passes, and to the queries of the test `C before s`, which
passes, where `s` is `t` after it absorbed the nonce and `before` is the log before the first
entry that touched the first `count` samples from `s` or was the work, and has not the work.
The functions `O` are any that give the answers of the log. -/
def WorkTestHit (C : blake3.Log → Transcript → Blake3Comp Bool) (bits count : ℕ)
    (log : blake3.Log) : Prop :=
  ∃ (t : Transcript) (nonce : UInt64) (O : blake3.Tables) (after : blake3.Log)
    (e : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
    t.Valid ∧ t.context ≠ .openingWork ∧ log = after ++ e :: before
      ∧ TouchesWork bits count before (t, nonce) e.1
      ∧ ¬TouchedWork bits count before (t, nonce)
      ∧ (∀ e' ∈ log, O e'.1.1 e'.1.2 = e'.2)
      ∧ (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ log.keys
      ∧ (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
        blake3.Query) ∈ log.keys
      ∧ (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
        blake3.Query) ∉ before.keys
      ∧ (∀ x ∈ (C before (afterWork t nonce)).queries O, x ∈ log.keys)
      ∧ bits ≤ Transcript.leadingZeros 8
        (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
      ∧ (C before (afterWork t nonce)).runTables O = true

/-- Charge a worked test at the first query that touches it. Its cost
may depend on the preceding log and on the transcript of the test. -/
theorem workTestHit_charged {C : blake3.Log → Transcript → Blake3Comp Bool}
    {bits count : ℕ} (hbits : bits ≤ 64)
    (hreach : ∀ before s x, (C before s).Reaches x → InBlock count s x)
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before t nonce x, t.Valid → t.context ≠ .openingWork →
      TouchesWork bits count before (t, nonce) x →
      ¬before.HasProjCollision .transcript Transcript.half →
      (2 ^ bits : ℝ≥0∞)⁻¹ * chance (C before (afterWork t nonce)) [] ≤ c before x) :
    Charged (fun log => WorkTestHit C bits count log
      ∧ ¬log.HasProjCollision .transcript Transcript.half) c := by
  refine (tests_charged
    (fun p : WorkStart =>
      workThen (C p.log (afterWork p.transcript p.nonce)) p.log.keys bits p.transcript p.nonce)
    (workStarts bits count) (c := c)
    (Excl := fun log => log.HasProjCollision .transcript Transcript.half)
    ?_ ?_).mono ?_ fun _ _ _ _ => le_rfl
  · rintro log e ⟨x, x', r, r', hne, hf, hx, hx'⟩
    exact ⟨x, x', r, r', hne, hf, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hx'⟩
  · intro log x _ _ safe
    unfold workStarts
    split
    · next h =>
      obtain ⟨hp, hcontext, touch, huntouched⟩ := Classical.choose_spec h
      rw [List.map_singleton, List.sum_singleton]
      refine le_trans ?_ (hc _ _ _ _ hp hcontext touch safe)
      refine chance_workThen_le hcontext hbits (hreach _ _) le_rfl fun e he hin => huntouched ?_
      obtain ⟨after, before, hsplit⟩ := List.append_of_mem he
      exact ⟨after, e, before, hsplit, Or.inl hin⟩
    · exact zero_le
  · rintro log ⟨⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched, hagrees,
      hdigest, hwork, hasked, htest, hpass, hacc⟩, hcollision⟩
    have hqueries : ∀ x ∈ (workThen (C before (afterWork t nonce)) before.keys bits t
        nonce).queries O, x ∈ log.keys := by
      intro x hx
      rcases mem_queries_workThen hx with rfl | rfl | hx
      · exact hdigest
      · exact hwork
      · exact htest x hx
    refine ⟨hcollision, { log := before, transcript := t, nonce := nonce }, ?_, ?_⟩
    · rw [hlog]
      refine mem_startedBy_append _ after e before
        (mem_workStarts ht hcontext htouches huntouched fun hbefore => hcollision ?_)
      obtain ⟨x, x', r, r', hne, hf, hx, hx'⟩ := hbefore
      rw [hlog]
      exact ⟨x, x', r, r', hne, hf, List.mem_append_right _ (List.mem_cons_of_mem _ hx),
        List.mem_append_right _ (List.mem_cons_of_mem _ hx')⟩
    · change chance (workThen (C before (afterWork t nonce)) before.keys bits t nonce) log = 1
      rw [chance_of_agrees _ O hagrees hqueries, runTables_workThen hasked hpass, hacc]
      rfl

/-- **The product for a test behind a proof of work.** Suppose that each test `C before s`
asks only samples among the first `count` from `s`, and passes against fresh answers with
probability at most `d` when `s` is valid, and that the work has at most 64 bits. Then a
computation ends with a test that passes behind a passed proof of work, and no two digests
that agree in their first 32 bytes, with probability at most `2 ^ -bits * d` for each of its
queries. -/
theorem workTestHit_prob_le {α : Type} {C : blake3.Log → Transcript → Blake3Comp Bool}
    {bits count : ℕ} {d : ℝ≥0∞} (hbits : bits ≤ 64)
    (hreach : ∀ before s x, (C before s).Reaches x → InBlock count s x)
    (hchance : ∀ before s, s.Valid → chance (C before s) [] ≤ d)
    {A : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure
        {y | WorkTestHit C bits count y.2
          ∧ ¬y.2.HasProjCollision .transcript Transcript.half}
      ≤ ((∑ i, q i : ℕ) : ℝ≥0∞) * ((2 ^ bits : ℝ≥0∞)⁻¹ * d) := by
  refine Charged.queries_prob_le
    (workTestHit_charged (c := fun _ _ => (2 ^ bits : ℝ≥0∞)⁻¹ * d) hbits hreach ?_)
    (fun _ _ => le_rfl) hq
  intro before t nonce x ht _ _ _
  exact mul_le_mul_of_nonneg_left (hchance _ _ (valid_afterWork ht _)) zero_le

/-! ## The test of a run behind a proof of work -/

/-- **A test of a run behind a proof of work.** Suppose that a computation, run against the
functions `O`, asks the digest of a valid transcript `t`, the work for `bits` bits and a nonce,
which passes, and the queries of the test `C before s` for every log `before`, where `s` is
`t` after the nonce; and that the test passes for the log `before` any entry that touches it.
Then the log of the run has the test behind its proof of work, *or* a work in it was asked
before its digest came out. -/
theorem workTestHit_logFrom {α : Type} {C : blake3.Log → Transcript → Blake3Comp Bool}
    {bits count : ℕ} (A : Blake3Comp α) (O : blake3.Tables) {t : Transcript} {nonce : UInt64}
    (ht : t.Valid) (hcontext : t.context ≠ .openingWork)
    (hdigest : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ A.queries O)
    (hwork : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
      blake3.Query) ∈ A.queries O)
    (hpass : bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce)))
    (hqueries : ∀ before, ∀ x ∈ (C before (afterWork t nonce)).queries O, x ∈ A.queries O)
    (hacc : ∀ after e before, A.logFrom O [] = after ++ e :: before →
      TouchesWork bits count before (t, nonce) e.1 →
      (C before (afterWork t nonce)).runTables O = true) :
    WorkTestHit C bits count (A.logFrom O []) ∨ WorkGuess (A.logFrom O []) := by
  by_cases hguess : WorkGuess (A.logFrom O [])
  · exact Or.inr hguess
  refine Or.inl ?_
  have hspec := A.logFrom_spec O (log := []) fun _ he => by cases he
  have hkeys : ∀ x ∈ A.queries O, x ∈ (A.logFrom O []).keys := fun x hx =>
    List.mem_keys_of_mem (A.mem_logFrom O hx)
  -- The work touches the test, since the log has the digest before it.
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (A.mem_logFrom O hwork)
  have hbefore : (⟨⟨.transcript, t.digestQuery⟩, O .transcript t.digestQuery⟩ :
      Σ x : blake3.Query, blake3.range x.1) ∈ l₂ := by
    have hentry := A.mem_logFrom O hdigest
    rw [hsplit] at hentry
    rcases List.mem_append.mp hentry with hfront | hback
    · obtain ⟨f₁, f₂, hfront⟩ := List.append_of_mem hfront
      refine absurd ⟨f₁, t.digestQuery, O .transcript t.digestQuery, f₂
        ++ (⟨⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩,
          O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce)⟩ :
            Σ x : blake3.Query, blake3.range x.1) :: l₂, ?_, Or.inl ⟨bits, nonce,
        List.mem_keys_of_mem (List.mem_append_right _ List.mem_cons_self)⟩⟩ hguess
      rw [hsplit, hfront, List.append_assoc, List.cons_append]
    · rcases List.mem_cons.mp hback with heq | hback
      · have hquery : t.digestQuery
            = Transcript.workQuery (O .transcript t.digestQuery) bits nonce :=
          eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2
        exact absurd (congrArg Prod.fst hquery) hcontext
      · exact hback
  obtain ⟨after, e, before, hlog, htouches, huntouched⟩ := exists_first_split
    (P := fun (before : blake3.Log) (e : Σ x : blake3.Query, blake3.range x.1) =>
      TouchesWork bits count before (t, nonce) e.1) (A.logFrom O [])
    ⟨l₁, _, l₂, hsplit, Or.inr ⟨_, hbefore, rfl⟩⟩
  exact ⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched, hspec.2.2,
    hkeys _ hdigest, hkeys _ hwork,
    work_notMem_keys hcontext hlog hspec.2.2 (hkeys _ hdigest) huntouched hguess,
    fun x hx => hkeys x (hqueries before x hx), hpass, hacc after e before hlog htouches⟩

end PQZcash.Hinoki.Composition

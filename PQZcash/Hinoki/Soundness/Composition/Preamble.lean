module

public import PQZcash.Hinoki.Soundness.Composition.Work
public import PQZcash.Oracle.Preamble

@[expose] public section

/-!
# A block whose set is asked for

The blocks of `PQZcash/Hinoki/Soundness/Composition/Blocks.lean` and `Work.lean` have sets that
are a function of the log before the block and of the state that the block is sampled from.
Some sets of the verifier depend on more: on answers of the oracles that may not
be in the log when the block is first touched. An adversary may ask for the challenges of a
later stage before it asks for those of an earlier one, for the same proof.

Here the set of a block is given by a computation. `ask before s` is a computation with the
oracles, for the log before the block and the state of the block, and the set is
`accept r s` for what it returns. The test of the block runs `ask before s` itself, then samples
the block, and decides by the set.

* `askedTest ask accept count s`: the test. `chance_askedTest_le`: it passes with probability at
  most the density of the sets, given a log that has no query of the block, if `ask` makes no
  query of the block. The answers that `ask` gets do not matter: the block is fresh after them.
* `AskedHit ask accept count log`: for some state that starts a block, the log has the answers
  to the queries of `ask before s` and of the block, and the block is in the set that those
  answers give. `askedHit_charged` and `Way.ofAskedBlocks_stage` give its charge: for sets of
  density at most `m / 2 ^ 128`, that much for a query of a block that has a set which is not
  empty, the term `Term.bytes16 m`, and so nothing for a query of another stage.
* `workGate asked bits t nonce tail`: a test `tail` behind a proof of work, as `workTest` has
  the test of a block. `chance_workGate_le`: its chance is `2 ^ -bits` times that of `tail`.
* `AskedWorkHit`, `askedWorkHit_charged` and `Way.ofAskedWorkBlocks_stage`: the same behind a
  proof of work, with the term of `Way.ofWorkBlocks`. The test asks after the work has passed,
  so that what it asks cannot be the work.
* `askedHit_logFrom` and `askedWorkHit_logFrom`: a run that asks the queries of a block, and of
  `ask` for the log before the block was first touched, with the block in the set, has the event
  in its log.

## What is proved

The bounds and that a run gives the event, for every `ask` that makes no query of the block.
That a set of the verifier is given by such a computation, and that the run asks its queries,
is not proved here.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

variable {ρ : Type}

/-! ## The test of a block whose set is asked for -/

/-- **The test of a block whose set is asked for**: run `ask`, sample `count` elements from the
state `s`, and say whether `accept` holds of the block for what `ask` returned. -/
def askedTest (ask : Blake3Comp ρ) (accept : ρ → List F128 → Bool) (count : ℕ) (s : Transcript) :
    Blake3Comp Bool :=
  ask >>= fun r => blockTest (accept r) count s

/-- Against fixed functions the test says whether `accept` holds of the block that the verifier
samples, for what `ask` returns. -/
theorem runTables_askedTest (O : blake3.Tables) (ask : Blake3Comp ρ)
    (accept : ρ → List F128 → Bool) (count : ℕ) (s : Transcript) :
    (askedTest ask accept count s).runTables O = accept (ask.runTables O) (blockOf O s count) := by
  rw [askedTest, runTables_bind, runTables_blockTest]

/-- The test asks the queries of `ask`, and then those that sample the block. -/
theorem queries_askedTest (O : blake3.Tables) (ask : Blake3Comp ρ)
    (accept : ρ → List F128 → Bool) (count : ℕ) (s : Transcript) :
    (askedTest ask accept count s).queries O = ask.queries O ++ blockQueries O s count := by
  rw [askedTest, queries_bind, queries_blockTest]

/-- **The chance of a block whose set is asked for.** Suppose that every set has density at most
`m / 2 ^ 128`, and that `ask` makes no query of the block. Given a log that has no query of the
block, the test passes with probability at most `m / 2 ^ 128`. -/
theorem chance_askedTest_le {ask : Blake3Comp ρ} {accept : ρ → List F128 → Bool} {count m : ℕ}
    {s : Transcript} (hs : s.Valid)
    (hdensity : ∀ r, {p : Fin count → F128 | accept r (List.ofFn p) = true}.ncard * 2 ^ 128
      ≤ m * (2 ^ 128) ^ count)
    (hapart : ∀ x, ask.Reaches x → ¬InBlock count s x)
    {log : blake3.Log} (hlog : ∀ e ∈ log, ¬InBlock count s e.1) :
    chance (askedTest ask accept count s) log ≤ (m : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
  refine chance_bind_le ask _ log fun r rest hrest => ?_
  -- The block is fresh, whatever `ask` was answered.
  have h := chance_of_untouched (blockTest (accept r) count s) [] (rest ++ log)
    fun e he hreach => by
      rcases List.mem_append.mp he with he | he
      · exact hapart _ (hrest e he) (inBlock_of_reaches hreach)
      · exact hlog e he (inBlock_of_reaches hreach)
  rw [List.nil_append] at h
  rw [h]
  exact chance_blockTest_le_of_density hs (hdensity r)

/-! ## A block in the set that is asked for -/

/-- **A block in the set that is asked for.** For some valid state `s` that can start a block,
the log has the answers to the queries of `ask before s` and to those that sample the block of
`count` elements from `s`, and `accept` holds of the block for what `ask before s` returns.
`before` is the log before the first of its entries that is a query of the block. The functions
`O` are any that give the answers of the log. -/
def AskedHit (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (count : ℕ) (log : blake3.Log) : Prop :=
  ∃ (s : Transcript) (O : blake3.Tables) (after : blake3.Log)
    (e : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
    s.Valid ∧ StartsBlock s ∧ log = after ++ e :: before ∧ InBlock count s e.1
      ∧ (∀ e' ∈ before, ¬InBlock count s e'.1)
      ∧ (∀ e' ∈ log, O e'.1.1 e'.1.2 = e'.2)
      ∧ (∀ x ∈ (ask before s).queries O, x ∈ log.keys)
      ∧ (∀ x ∈ blockQueries O s count, x ∈ log.keys)
      ∧ accept ((ask before s).runTables O) s (blockOf O s count) = true

/-- **A block in the set that is asked for, as a charge for each query.** Suppose that every
set has density at most `m / 2 ^ 128`, and that `ask before s` makes no query of the block from
`s`. Take a charge that is at least `m / 2 ^ 128` for a query of a block from a valid state
that has a set which is not empty. Then the event that such a block is in its set has that
charge. -/
theorem askedHit_charged {ask : blake3.Log → Transcript → Blake3Comp ρ}
    {accept : ρ → Transcript → List F128 → Bool} {count m : ℕ}
    (hdensity : ∀ r s,
      {p : Fin count → F128 | accept r s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    (hapart : ∀ before s x, (ask before s).Reaches x → ¬InBlock count s x)
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before s x, s.Valid → InBlock count s x → (∃ r block, accept r s block = true) →
      (m : ℝ≥0∞) / (2 ^ 128 : ℕ) ≤ c before x) :
    Charged (AskedHit ask accept count) c := by
  refine (tests_charged
    (fun p : blake3.Log × Transcript =>
      askedTest (ask p.1 p.2) (fun r => accept r p.2) count p.2)
    (blockStarts count) (Excl := fun _ => False) (c := c) (fun _ _ h => h) ?_).mono ?_
      fun _ _ _ _ => le_rfl
  · intro log x _ _ _
    unfold blockStarts
    split
    · next h =>
      obtain ⟨hs, -, hx, huntouched⟩ := Classical.choose_spec h
      generalize Classical.choose h = s at hs hx huntouched ⊢
      rw [List.map_singleton, List.sum_singleton]
      change chance (askedTest (ask log s) (fun r => accept r s) count s) log ≤ c log x
      by_cases hset : ∃ r block, accept r s block = true
      · exact (chance_askedTest_le hs (fun r => hdensity r _) (hapart _ _) huntouched).trans
          (hc log s x hs hx hset)
      · -- No set of the state has a block, so the test passes with density 0.
        refine (chance_askedTest_le hs (m := 0) (fun r => ?_) (hapart _ _) huntouched).trans ?_
        · have hempty : {p : Fin count → F128 | accept r s (List.ofFn p) = true} = ∅ :=
            Set.eq_empty_of_forall_notMem fun p hp => hset ⟨r, List.ofFn p, hp⟩
          rw [hempty, Set.ncard_empty, Nat.zero_mul, Nat.zero_mul]
        · simp
    · exact zero_le
  · rintro log ⟨s, O, after, e, before, hs, hstart, hlog, hx, hbefore, hagrees, hasked, hqueries,
      hacc⟩
    refine ⟨not_false, (before, s), ?_, ?_⟩
    · rw [hlog]
      exact mem_startedBy_append _ after e before (mem_blockStarts hs hstart hx hbefore)
    · change chance (askedTest (ask before s) (fun r => accept r s) count s) log = 1
      rw [chance_of_agrees _ O hagrees (by
          rw [queries_askedTest]
          exact fun x hx => (List.mem_append.mp hx).elim (hasked x) (hqueries x)),
        runTables_askedTest, hacc]
      rfl

/-- The class of the blocks of `count` elements whose sets are asked for: `ask` gives the
computation for the log before the block and the state that it is sampled from, and `accept`
the set for what the computation returns, with density at most `m / 2 ^ 128`. -/
def Way.ofAskedBlocks (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (count m : ℕ) : Way :=
  ⟨AskedHit ask accept count, Term.bytes16 m⟩

/-- **A class of blocks whose sets are asked for charges the queries of one stage.** Suppose
that every set has density at most `m / 2 ^ 128`, that `ask before s` makes no query of the
block from `s`, and that the sets of a state are empty unless the state has the context `k`,
which is not a context of proofs of work. Then the class charges a query of the stage with that
context its term, `m / 2 ^ 128`, and any other query nothing. The term has no proof of work. -/
theorem Way.ofAskedBlocks_stage {ask : blake3.Log → Transcript → Blake3Comp ρ}
    {accept : ρ → Transcript → List F128 → Bool} {count m : ℕ}
    (hdensity : ∀ r s,
      {p : Fin count → F128 | accept r s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    (hapart : ∀ before s x, (ask before s).Reaches x → ¬InBlock count s x)
    {k : Context} (hwork : k ≠ .openingWork) (hcircuit : k ≠ .circuitWork)
    (hstage : ∀ r s block, accept r s block = true → s.context = k) :
    (Way.ofAskedBlocks ask accept count m).OfStage k := by
  refine askedHit_charged hdensity hapart fun before s x _ hx ⟨r, block, hblock⟩ => ?_
  have hk : s.context = k := hstage r s block hblock
  obtain ⟨blocks, -, rfl⟩ := hx
  have hcontext : (afterSamples s blocks).context = k := (context_afterSamples s blocks).trans hk
  have hstageOf : stageOf before ⟨.transcript, (afterSamples s blocks).sampleQuery 16⟩
      = some k :=
    (stageOf_sampleQuery (hcontext ▸ hwork) (hcontext ▸ hcircuit) before 16).trans
      (congrArg some hcontext)
  rw [stageCharge_of_stageOf hstageOf]
  exact (bound_bytes16_error m 0).symm.le.trans' (by simp)

/-- **A block of a run in the set that is asked for.** Suppose that a computation, run against
the functions `O`, asks the queries that sample a block of `count` elements from a valid state
`s` that can start a block. Suppose that, for the log `before` any entry that is a query of the
block, it asks the queries of `ask before s`, and `accept` holds of the block for what
`ask before s` returns. Then the log of the run has the block in its set. -/
theorem askedHit_logFrom {α : Type} {ask : blake3.Log → Transcript → Blake3Comp ρ}
    {accept : ρ → Transcript → List F128 → Bool} {count : ℕ} (A : Blake3Comp α)
    (O : blake3.Tables) {s : Transcript} (hs : s.Valid) (hstart : StartsBlock s)
    (hcount : 0 < count) (hqueries : ∀ x ∈ blockQueries O s count, x ∈ A.queries O)
    (hacc : ∀ after e before, A.logFrom O [] = after ++ e :: before → InBlock count s e.1 →
      (∀ x ∈ (ask before s).queries O, x ∈ A.queries O)
        ∧ accept ((ask before s).runTables O) s (blockOf O s count) = true) :
    AskedHit ask accept count (A.logFrom O []) := by
  have hspec := A.logFrom_spec O (log := []) fun _ he => by cases he
  have hfirst : (⟨.transcript, s.sampleQuery 16⟩ : blake3.Query) ∈ blockQueries O s count := by
    obtain ⟨count, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcount.ne'
    exact List.mem_cons_self
  obtain ⟨after, e, before, hlog, hx, hbefore⟩ := exists_split_last
    (P := fun e : Σ x : blake3.Query, blake3.range x.1 => InBlock count s e.1) (A.logFrom O [])
    ⟨_, A.mem_logFrom O (hqueries _ hfirst), inBlock_of_mem_blockQueries hfirst⟩
  have hkeys : ∀ x ∈ A.queries O, x ∈ (A.logFrom O []).keys := fun x hx =>
    List.mem_keys_of_mem (A.mem_logFrom O hx)
  obtain ⟨hasked, haccept⟩ := hacc after e before hlog hx
  exact ⟨s, O, after, e, before, hs, hstart, hlog, hx, hbefore, hspec.2.2,
    fun x hx' => hkeys x (hasked x hx'), fun x hx' => hkeys x (hqueries x hx'), haccept⟩

/-! ## A test behind a proof of work -/

/-- **A test behind a proof of work**: ask the digest of `t` and the hash of the work for `bits`
bits and the nonce, and, if the hash passes, go on with the test `tail`. The test says no if the
work is among the queries `asked`. `workTest` is this, with the test of a block for `tail`. -/
def workGate (asked : List blake3.Query) (bits : ℕ) (t : Transcript) (nonce : UInt64)
    (tail : Blake3Comp Bool) : Blake3Comp Bool :=
  .query .transcript t.digestQuery fun digest =>
    if (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ asked then
      .pure false
    else
      .query .transcript (Transcript.workQuery digest bits nonce) fun answer =>
        if bits ≤ Transcript.leadingZeros 8 answer then tail else .pure false

/-- **The chance of a test behind a proof of work.** Take a transcript whose context is not the
one of the proofs of work, a work of at most 64 bits, and a property `Apart` of queries that
the digest and the work have. If the chance of `tail` is at most `δ` given any log whose
queries have the property, then given such a log the test behind the work passes with
probability at most `2 ^ -bits * δ`, when it says no for a work that is in the log. The log may
have the digest. -/
theorem chance_workGate_le {tail : Blake3Comp Bool} {bits : ℕ} {t : Transcript} {nonce : UInt64}
    {δ : ℝ≥0∞} {Apart : blake3.Query → Prop} (hcontext : t.context ≠ .openingWork)
    (hbits : bits ≤ 64) (hdigest : Apart ⟨.transcript, t.digestQuery⟩)
    (hwork : ∀ digest : Block, Apart ⟨.transcript, Transcript.workQuery digest bits nonce⟩)
    (htail : ∀ log' : blake3.Log, (∀ e ∈ log', Apart e.1) → chance tail log' ≤ δ)
    {log : blake3.Log} (hlog : ∀ e ∈ log, Apart e.1) :
    chance (workGate log.keys bits t nonce tail) log ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * δ := by
  -- What follows the digest, given a log whose queries have the property and that has the work
  -- only if `log` has it.
  have hrest : ∀ (digest : Block) (log' : blake3.Log), (∀ e ∈ log', Apart e.1) →
      ((⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∉ log.keys →
        (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∉ log'.keys) →
      chance (if (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ log.keys
          then .pure false
          else MultiOracleComp.query (spec := blake3) .transcript
            (Transcript.workQuery digest bits nonce) fun answer =>
              if bits ≤ Transcript.leadingZeros 8 answer then tail else .pure false) log'
        ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * δ := by
    intro digest log' hlog' hnew
    by_cases hasked : (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query)
        ∈ log.keys
    · simp only [hasked, ↓reduceIte, chance_pure, Bool.false_eq_true]
      exact zero_le
    · simp only [hasked, ↓reduceIte]
      refine (chance_query_of_none (spec := blake3) (i := .transcript)
        (t := Transcript.workQuery digest bits nonce) _
        (List.dlookup_eq_none.mpr (hnew hasked))).trans_le ?_
      calc ∑ answer : Block, uniform Block answer
            * chance (if bits ≤ Transcript.leadingZeros 8 answer then tail else .pure false)
              (⟨⟨.transcript, Transcript.workQuery digest bits nonce⟩, answer⟩ :: log')
          ≤ ∑ answer : Block,
              {b : Block | bits ≤ Transcript.leadingZeros 8 b}.indicator (uniform Block) answer
                * δ := by
            refine Finset.sum_le_sum fun answer _ => ?_
            by_cases hpass : bits ≤ Transcript.leadingZeros 8 answer
            · rw [Set.indicator_of_mem
                (show answer ∈ {b : Block | bits ≤ Transcript.leadingZeros 8 b} from hpass)]
              simp only [hpass, ↓reduceIte]
              gcongr
              exact htail _ fun e he => by
                rcases List.mem_cons.mp he with rfl | he
                · exact hwork digest
                · exact hlog' e he
            · rw [Set.indicator_of_notMem
                (show answer ∉ {b : Block | bits ≤ Transcript.leadingZeros 8 b} from hpass)]
              simp only [hpass, ↓reduceIte, chance_pure, Bool.false_eq_true, mul_zero, zero_mul,
                le_refl]
        _ = (uniform Block).toOuterMeasure {b | bits ≤ Transcript.leadingZeros 8 b} * δ := by
            rw [PMF.toOuterMeasure_apply_fintype, Finset.sum_mul]
        _ = (2 ^ bits : ℝ≥0∞)⁻¹ * δ := by
            rw [Transcript.leadingZeros_prob (by norm_num) (by omega)]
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
      · exact hdigest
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
test behind it says what `tail` says. -/
theorem runTables_workGate {O : blake3.Tables} {asked : List blake3.Query} {bits : ℕ}
    {t : Transcript} {nonce : UInt64} {tail : Blake3Comp Bool}
    (hasked : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
      blake3.Query) ∉ asked)
    (hpass : bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))) :
    (workGate asked bits t nonce tail).runTables O = tail.runTables O := by
  simp only [workGate, runTables, hasked, hpass, ↓reduceIte]

/-- The test behind a proof of work asks the digest, the work and the queries of `tail`, and
nothing else. -/
theorem mem_queries_workGate {O : blake3.Tables} {asked : List blake3.Query} {bits : ℕ}
    {t : Transcript} {nonce : UInt64} {tail : Blake3Comp Bool} {x : blake3.Query}
    (hx : x ∈ (workGate asked bits t nonce tail).queries O) :
    x = ⟨.transcript, t.digestQuery⟩
      ∨ x = ⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩
      ∨ x ∈ tail.queries O := by
  by_cases hasked : (⟨.transcript,
      Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ : blake3.Query) ∈ asked
  · simp only [workGate, queries, hasked, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact Or.inl hx
  · by_cases hpass : bits ≤ Transcript.leadingZeros 8
        (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
    · simp only [workGate, queries, hasked, hpass, ↓reduceIte, List.mem_cons] at hx
      exact hx
    · simp only [workGate, queries, hasked, hpass, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)

/-! ## A block behind a proof of work, in the set that is asked for -/

/-- **A block behind a proof of work, in the set that is asked for.** As `WorkHit`: for some
valid transcript `t`, not one of the proofs of work, and some nonce, the log has the answers to
the digest of `t`, to the work, which passes, and to the queries of the block after the nonce.
The log also has the answers to the queries of `ask before` for the state of the block, and
`accept` holds of the block for what that computation returns. `before` is the log before the
first entry that touched the block, and has not the work. -/
def AskedWorkHit (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (bits count : ℕ) (log : blake3.Log) : Prop :=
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
      ∧ (∀ x ∈ (ask before (afterWork t nonce)).queries O, x ∈ log.keys)
      ∧ (∀ x ∈ blockQueries O (afterWork t nonce) count, x ∈ log.keys)
      ∧ bits ≤ Transcript.leadingZeros 8
        (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
      ∧ accept ((ask before (afterWork t nonce)).runTables O) (afterWork t nonce)
        (blockOf O (afterWork t nonce) count) = true

/-- **The product for a proof of work, with a set that is asked for, as a charge for each
query.** Suppose that every set has density at most `m / 2 ^ 128`, that the work has at most 64
bits, and that `ask before s` makes no query of the block from `s`. Take a charge that is at
least `2 ^ -bits * m / 2 ^ 128` for a query that touches a block whose state has a set which is
not empty, after a log in which no two digests agree in their first 32 bytes. Then the event
that a block behind a passed proof of work is in its set, and no two digests agree in their
first 32 bytes, has that charge. -/
theorem askedWorkHit_charged {ask : blake3.Log → Transcript → Blake3Comp ρ}
    {accept : ρ → Transcript → List F128 → Bool} {bits count m : ℕ} (hbits : bits ≤ 64)
    (hdensity : ∀ r s,
      {p : Fin count → F128 | accept r s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    (hapart : ∀ before s x, (ask before s).Reaches x → ¬InBlock count s x)
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before t nonce x, t.context ≠ .openingWork →
      TouchesWork bits count before (t, nonce) x →
      ¬before.HasProjCollision .transcript Transcript.half →
      (∃ r block, accept r (afterWork t nonce) block = true) →
      (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) ≤ c before x) :
    Charged (fun log => AskedWorkHit ask accept bits count log
      ∧ ¬log.HasProjCollision .transcript Transcript.half) c := by
  refine (tests_charged
    (fun p : WorkStart =>
      workGate p.log.keys bits p.transcript p.nonce
        (askedTest (ask p.log (afterWork p.transcript p.nonce))
          (fun r => accept r (afterWork p.transcript p.nonce)) count
          (afterWork p.transcript p.nonce)))
    (workStarts bits count)
    (Excl := fun log => log.HasProjCollision .transcript Transcript.half) (c := c)
    ?_ ?_).mono ?_ fun _ _ _ _ => le_rfl
  · rintro log e ⟨x, x', r, r', hne, hf, hx, hx'⟩
    exact ⟨x, x', r, r', hne, hf, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hx'⟩
  · intro log x _ _ hagree
    unfold workStarts
    split
    · next h =>
      obtain ⟨hp, hcontext, htouch, huntouched⟩ := Classical.choose_spec h
      generalize Classical.choose h = p at hp hcontext htouch huntouched ⊢
      obtain ⟨t, nonce⟩ := p
      rw [List.map_singleton, List.sum_singleton]
      change chance (workGate log.keys bits t nonce
        (askedTest (ask log (afterWork t nonce)) (fun r => accept r (afterWork t nonce)) count
          (afterWork t nonce))) log ≤ c log x
      have huntouched' : ∀ e ∈ log, ¬InBlock count (afterWork t nonce) e.1 := by
        intro e he hin
        obtain ⟨after, before, hsplit⟩ := List.append_of_mem he
        exact huntouched ⟨after, e, before, hsplit, Or.inl hin⟩
      -- The chance of the test, for any density of the sets of the state.
      have hgate : ∀ m' : ℕ,
          (∀ r, {p : Fin count → F128 | accept r (afterWork t nonce) (List.ofFn p) = true}.ncard
            * 2 ^ 128 ≤ m' * (2 ^ 128) ^ count) →
          chance (workGate log.keys bits t nonce
            (askedTest (ask log (afterWork t nonce)) (fun r => accept r (afterWork t nonce))
              count (afterWork t nonce))) log
            ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * ((m' : ℝ≥0∞) / (2 ^ 128 : ℕ)) := fun m' hm' =>
        chance_workGate_le (Apart := fun x => ¬InBlock count (afterWork t nonce) x)
          hcontext hbits (not_inBlock_digestQuery _ _)
          (fun digest => not_inBlock_workQuery (s := afterWork t nonce) hcontext _ _ _)
          (fun log' hlog' =>
            chance_askedTest_le (valid_afterWork hp _) hm' (hapart _ _) hlog')
          huntouched'
      by_cases hset : ∃ r block, accept r (afterWork t nonce) block = true
      · exact (hgate m fun r => hdensity r _).trans
          (hc log t nonce x hcontext htouch hagree hset)
      · -- No set of the state has a block, so the test passes with density 0.
        refine (hgate 0 fun r => ?_).trans ?_
        · have hempty : {p : Fin count → F128
              | accept r (afterWork t nonce) (List.ofFn p) = true} = ∅ :=
            Set.eq_empty_of_forall_notMem fun p hp => hset ⟨r, List.ofFn p, hp⟩
          rw [hempty, Set.ncard_empty, Nat.zero_mul, Nat.zero_mul]
        · simp
    · exact zero_le
  · rintro log ⟨⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched,
      hagrees, hdigest, hwork, hasked, hread, hblock, hpass, hacc⟩, hcollision⟩
    have hqueries : ∀ x ∈ (workGate before.keys bits t nonce
        (askedTest (ask before (afterWork t nonce)) (fun r => accept r (afterWork t nonce)) count
          (afterWork t nonce))).queries O, x ∈ log.keys := by
      intro x hx
      rcases mem_queries_workGate hx with rfl | rfl | hx
      · exact hdigest
      · exact hwork
      · rw [queries_askedTest] at hx
        exact (List.mem_append.mp hx).elim (hread x) (hblock x)
    refine ⟨hcollision, { log := before, transcript := t, nonce := nonce }, ?_, ?_⟩
    · rw [hlog]
      refine mem_startedBy_append _ after e before
        (mem_workStarts ht hcontext htouches huntouched fun hbefore => hcollision ?_)
      obtain ⟨x, x', r, r', hne, hf, hx, hx'⟩ := hbefore
      rw [hlog]
      exact ⟨x, x', r, r', hne, hf, List.mem_append_right _ (List.mem_cons_of_mem _ hx),
        List.mem_append_right _ (List.mem_cons_of_mem _ hx')⟩
    · change chance (workGate before.keys bits t nonce
        (askedTest (ask before (afterWork t nonce)) (fun r => accept r (afterWork t nonce)) count
          (afterWork t nonce))) log = 1
      rw [chance_of_agrees _ O hagrees hqueries, runTables_workGate hasked hpass,
        runTables_askedTest, hacc]
      rfl

/-- **A block of a run behind a proof of work, in the set that is asked for.** As
`workHit_logFrom`: the run asks the digest of a valid transcript `t`, a work that passes and the
queries of the block after it. For the log `before` any entry that touches the block, it asks
the queries of `ask before` for the state of the block, and `accept` holds of the block for what
that computation returns. Then the log of the run has the block in its set, *or* a work in it
was asked before its digest came out. -/
theorem askedWorkHit_logFrom {α : Type} {ask : blake3.Log → Transcript → Blake3Comp ρ}
    {accept : ρ → Transcript → List F128 → Bool} {bits count : ℕ} (A : Blake3Comp α)
    (O : blake3.Tables) {t : Transcript} {nonce : UInt64} (ht : t.Valid)
    (hcontext : t.context ≠ .openingWork) (hcount : 0 < count)
    (hdigest : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ A.queries O)
    (hwork : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
      blake3.Query) ∈ A.queries O)
    (hpass : bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce)))
    (hqueries : ∀ x ∈ blockQueries O (afterWork t nonce) count, x ∈ A.queries O)
    (hacc : ∀ after e before, A.logFrom O [] = after ++ e :: before →
      TouchesWork bits count before (t, nonce) e.1 →
      (∀ x ∈ (ask before (afterWork t nonce)).queries O, x ∈ A.queries O)
        ∧ accept ((ask before (afterWork t nonce)).runTables O) (afterWork t nonce)
          (blockOf O (afterWork t nonce) count) = true) :
    AskedWorkHit ask accept bits count (A.logFrom O []) ∨ WorkGuess (A.logFrom O []) := by
  by_cases hguess : WorkGuess (A.logFrom O [])
  · exact Or.inr hguess
  refine Or.inl ?_
  have hspec := A.logFrom_spec O (log := []) fun _ he => by cases he
  have hfirst : (⟨.transcript, (afterWork t nonce).sampleQuery 16⟩ : blake3.Query)
      ∈ blockQueries O (afterWork t nonce) count := by
    obtain ⟨count, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcount.ne'
    exact List.mem_cons_self
  obtain ⟨after0, before0, hsplit0⟩ := List.append_of_mem (A.mem_logFrom O (hqueries _ hfirst))
  obtain ⟨after, e, before, hlog, htouches, huntouched⟩ := exists_first_split
    (P := fun (before : blake3.Log) (e : Σ x : blake3.Query, blake3.range x.1) =>
      TouchesWork bits count before (t, nonce) e.1) (A.logFrom O [])
    ⟨after0, _, before0, hsplit0, Or.inl (inBlock_of_mem_blockQueries hfirst)⟩
  have hkeys : ∀ x ∈ A.queries O, x ∈ (A.logFrom O []).keys := fun x hx =>
    List.mem_keys_of_mem (A.mem_logFrom O hx)
  obtain ⟨hasked, haccept⟩ := hacc after e before hlog htouches
  exact ⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched, hspec.2.2,
    hkeys _ hdigest, hkeys _ hwork,
    work_notMem_keys hcontext hlog hspec.2.2 (hkeys _ hdigest) huntouched hguess,
    fun x hx => hkeys x (hasked x hx), fun x hx => hkeys x (hqueries x hx), hpass, haccept⟩

/-- The class of the blocks of `count` elements behind a proof of work of `bits` bits whose
sets are asked for, with density at most `m / 2 ^ 128`, in a log where no two digests agree in
their first 32 bytes. Its term has the work. -/
def Way.ofAskedWorkBlocks (ask : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (bits count m : ℕ) : Way :=
  ⟨fun log => AskedWorkHit ask accept bits count log
    ∧ ¬log.HasProjCollision .transcript Transcript.half, Term.bytes16 m bits⟩

/-- **A class of blocks behind a proof of work whose sets are asked for charges the queries of
one stage.** Suppose that every set has density at most `m / 2 ^ 128`, that the work has at
most 64 bits, that `ask before s` makes no query of the block from `s`, and that the sets of a
block are empty unless the transcript of its proof of work has the context `k`, which is not
the context of the proofs of work of the circuit transcript. Then the class charges a query of
the stage with that context its term, `m / (2 ^ 128 * 2 ^ bits)`, and any other query
nothing. -/
theorem Way.ofAskedWorkBlocks_stage {ask : blake3.Log → Transcript → Blake3Comp ρ}
    {accept : ρ → Transcript → List F128 → Bool} {bits count m : ℕ} (hbits : bits ≤ 64)
    (hdensity : ∀ r s,
      {p : Fin count → F128 | accept r s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    (hapart : ∀ before s x, (ask before s).Reaches x → ¬InBlock count s x)
    {k : Context} (hcircuit : k ≠ .circuitWork)
    (hstage : ∀ r t nonce block, accept r (afterWork t nonce) block = true → t.context = k) :
    (Way.ofAskedWorkBlocks ask accept bits count m).OfStage k := by
  refine askedWorkHit_charged hbits hdensity hapart
    fun before t nonce x hcontext htouch hagree ⟨r, block, hblock⟩ => ?_
  have hk : t.context = k := hstage r t nonce block hblock
  have hstageOf : stageOf before x = some k :=
    (stageOf_of_touchesWork htouch hcontext (hk ▸ hcircuit) hagree).trans (congrArg some hk)
  rw [stageCharge_of_stageOf hstageOf]
  exact (bound_bytes16_error m bits).symm.le

end PQZcash.Hinoki.Composition

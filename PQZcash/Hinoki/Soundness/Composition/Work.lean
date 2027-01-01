module

public import PQZcash.Hinoki.Soundness.Composition.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Counted

@[expose] public section

/-!
# A block of challenges behind a proof of work

Before the verifier samples a block it checks a proof of work. `checkWork` asks for the digest of
the transcript, hashes the first 32 bytes of the digest with the number of bits and a nonce of
the proof, and goes on only if the hash has enough leading zeros. Then the transcript absorbs the
nonce, and the block is sampled from that state. So an adversary that wants another block from
the same messages has to find another nonce that passes, and each try is a query.

* `workTest accept asked bits count t nonce` is the computation that asks the digest of `t`,
  the hash of the work and the block, and says whether the work passes and `accept` holds of the
  block. It says no if the work was among the queries `asked`.
* `chance_workTest_le`: the test passes with probability at most `2 ^ -bits` times the density
  of the set, given a log that has no query of the block.
* `WorkHit accept bits count log`: for some transcript and nonce, the log has the answers to the
  digest, to the work, which passes, and to the queries of the block, and `accept before` holds
  of the block, where `before` is the log before the block was touched. A block is touched by a
  query of the block, and by the work for the digest that the log has.
* `workHit_prob_le`: **the product**. A computation ends with such a log, in which no two
  digests agree in their first 32 bytes, with probability at most `2 ^ -bits * m / 2 ^ 128` for
  each of its queries, when the sets have density at most `m / 2 ^ 128`.
  `workHit_charged` is the form that it follows from: the event has a charge for each query
  (`Charged`), which is that product wherever the query touches a block whose set is not
  empty. A query touches only blocks of a transcript of its own stage
  (`stageOf_of_touchesWork`).
* `halfCollision_prob_le`: two digests agree in their first 32 bytes with probability at most
  `C(q, 2) / 2 ^ 256`.
* `WorkGuess log`: a digest came out with the 32 bytes that a work query, asked before it, has.
  The event has the other proof of work too, the one of the circuit transcript, which hashes
  the first 32 bytes of a sample: that sample came out with the 32 bytes that such a work
  query, asked before it, has. `workGuess_prob_le` bounds its probability by
  `C(q, 2) / 2 ^ 256`.
* `workHit_logFrom`: a run that asks the digest, a work that passes and the block, with the
  block in its set, has `WorkHit` in its log, *or* `WorkGuess`.
* `Way.ofWorkBlocks_le`: the class of the formula, with the term `m / (2 ^ 128 * 2 ^ bits)`.
  Its charge for the queries of one stage at one place of the stage's transcript is
  `Way.ofWorkBlocks_place` (`PQZcash/Hinoki/Soundness/Composition/Place.lean`).
  `choose_div_le_pairError` puts the two bounds `C(q, 2) / 2 ^ 256` under the formula's term for
  two answers that agree.

## Why the work is tied to the digest in the log

The work hashes the first 32 bytes of the digest, and not the transcript. So one passed work
serves every transcript whose digest has those 32 bytes: that is excluded by the chance that two
digests agree. And a work that is asked before its digest is in the log is tied to no
transcript: the test says no for a work that the log had before the block was touched, and
`WorkHit` asks that it had not. In the log of a run it had not, unless the work was asked before
its digest came out, which is `WorkGuess`.

## What is proved

The bound, for any transcript that is valid and not one of the proofs of work, and that a run
which asks the queries of `checkWork` and of the block gives the event. That the verifier's
stages ask them, and that a set of a reduction is fixed by the log before its block is touched,
is not proved here.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## The queries of a proof of work -/

/-- The state that a block behind a proof of work is sampled from: `t` after it absorbed the
nonce. -/
def afterWork (t : Transcript) (nonce : UInt64) : Transcript := t.absorb (encodeU64 nonce.toNat)

/-- Absorbing a nonce keeps a transcript valid. -/
theorem valid_afterWork {t : Transcript} (ht : t.Valid) (nonce : UInt64) :
    (afterWork t nonce).Valid :=
  ht.absorb (by rw [length_encodeU64]; norm_num)

/-- A state that absorbed a nonce can start a block. -/
theorem startsBlock_afterWork (t : Transcript) (nonce : UInt64) :
    StartsBlock (afterWork t nonce) := by
  intro output h
  simp [afterWork, Transcript.absorb] at h

/-- The state after a proof of work fixes the state before it, and the nonce. -/
theorem afterWork_inj {t t' : Transcript} {nonce nonce' : UInt64}
    (h : afterWork t nonce = afterWork t' nonce') : t = t' ∧ nonce = nonce' := by
  have hcontext : t.context = t'.context := by
    have := congrArg Transcript.context h
    exact this
  have hhistory := congrArg Transcript.history h
  change t.history ++ [_] = t'.history ++ [_] at hhistory
  obtain ⟨hh, hlast⟩ := List.append_inj' hhistory rfl
  have hbytes : encodeU64 nonce.toNat = encodeU64 nonce'.toNat := by simpa using hlast
  have hnat := toListLE_inj_of_lt (w := 8) (lt_of_lt_of_eq nonce.toNat_lt (by norm_num))
    (lt_of_lt_of_eq nonce'.toNat_lt (by norm_num)) hbytes
  refine ⟨?_, UInt64.toNat_inj.mp hnat⟩
  obtain ⟨context, history⟩ := t
  obtain ⟨context', history'⟩ := t'
  cases hcontext
  cases hh
  rfl

/-- The first 32 bytes of a block, as a list. -/
theorem half_toList (b : Block) : (Transcript.half b).toList = b.toList.take 32 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Transcript.half]

/-- The query of a proof of work fixes the first 32 bytes of the digest, and the nonce. -/
theorem workQuery_inj {digest digest' : Block} {bits bits' : ℕ} {nonce nonce' : UInt64}
    (h : Transcript.workQuery digest bits nonce = Transcript.workQuery digest' bits' nonce') :
    Transcript.half digest = Transcript.half digest' ∧ nonce = nonce' := by
  have hbytes : digest.toList.take 32 ++ (toListLE 4 bits ++ encodeU64 nonce.toNat)
      = digest'.toList.take 32 ++ (toListLE 4 bits' ++ encodeU64 nonce'.toNat) := by
    have := congrArg Prod.snd h
    simpa [Transcript.workQuery, List.append_assoc] using this
  obtain ⟨hhalf, hrest⟩ := List.append_inj hbytes (by simp)
  have hnonce := (List.append_inj hrest (by simp)).2
  have hnat := toListLE_inj_of_lt (w := 8) (lt_of_lt_of_eq nonce.toNat_lt (by norm_num))
    (lt_of_lt_of_eq nonce'.toNat_lt (by norm_num)) hnonce
  refine ⟨Vector.toList_inj.mp ?_, UInt64.toNat_inj.mp hnat⟩
  rw [half_toList, half_toList, hhalf]

open Classical in
/-- **The hash of a proof of work is of the stage of its digest.** If the log has the digest as
the answer to a query in the context `c`, the hash of a proof of work for the digest is of the
stage with that context, unless two answers in the log agree in their first 32 bytes. -/
theorem stageOf_workQuery {log : blake3.Log} {c : Context} {asked : List UInt8} {digest : Block}
    (hmem : (⟨⟨.transcript, (c, asked)⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1) ∈ log)
    (hagree : ¬log.HasProjCollision .transcript Transcript.half) (bits : ℕ) (nonce : UInt64) :
    stageOf log ⟨.transcript, Transcript.workQuery digest bits nonce⟩ = some c := by
  have htake : (digest.toList.take 32 ++ toListLE 4 bits ++ encodeU64 nonce.toNat).take 32
      = digest.toList.take 32 := by
    rw [List.append_assoc, List.take_left' (by simp)]
  have hex : ∃ c', DigestIn log
      (digest.toList.take 32 ++ toListLE 4 bits ++ encodeU64 nonce.toNat) c' :=
    ⟨c, asked, digest, hmem, htake.symm⟩
  have hchoose : Classical.choose hex = c := by
    obtain ⟨asked', digest', hmem', htake'⟩ := Classical.choose_spec hex
    by_contra hne
    refine hagree ⟨(Classical.choose hex, asked'), (c, asked), digest', digest,
      fun h => hne (congrArg Prod.fst h), Vector.toList_inj.mp ?_, hmem', hmem⟩
    rw [half_toList, half_toList, htake', htake]
  exact (ite_eq_left rfl).trans ((dite_eq_left hex).trans (congrArg some hchoose))

/-- A query of a proof of work is not a query of a block, if the context of the block's
transcript is not the one of the proofs of work. -/
theorem not_inBlock_workQuery {count : ℕ} {s : Transcript} (hs : s.context ≠ .openingWork)
    (digest : Block) (bits : ℕ) (nonce : UInt64) :
    ¬InBlock count s ⟨.transcript, Transcript.workQuery digest bits nonce⟩ := by
  rintro ⟨blocks, -, hx⟩
  have hquery : Transcript.workQuery digest bits nonce = (afterSamples s blocks).sampleQuery 16 :=
    eq_of_heq (Sigma.mk.inj hx).2
  have hcontext : Context.openingWork = (afterSamples s blocks).context := congrArg Prod.fst hquery
  exact hs ((context_afterSamples s blocks).symm.trans hcontext.symm)

/-- The query for the digest of a transcript is not a query of the block that follows its proof
of work: the block's queries are longer. -/
theorem not_inBlock_digestQuery {count : ℕ} (t : Transcript) (nonce : UInt64) :
    ¬InBlock count (afterWork t nonce) ⟨.transcript, t.digestQuery⟩ := by
  rintro ⟨blocks, -, hx⟩
  have hquery : t.digestQuery = (afterSamples (afterWork t nonce) blocks).sampleQuery 16 :=
    eq_of_heq (Sigma.mk.inj hx).2
  have hlength := congrArg (fun q : Context × List UInt8 => q.2.length) hquery
  simp only [Transcript.digestQuery, Transcript.sampleQuery, history_afterSamples, afterWork,
    Transcript.history_absorb, Transcript.encode, List.flatMap_append, List.length_append,
    Transcript.samplePrefix, List.length_cons, length_encodeU64] at hlength
  omega

/-! ## The test of a proof of work and its block -/

/-- **The test of a block behind a proof of work**: ask the digest of `t` and the hash of the
work for `bits` bits and the nonce, and, if the hash passes, sample the block of `count` elements
from the state that absorbed the nonce and say whether `accept` holds of it. The test says no if
the work is among the queries `asked`. -/
def workTest (accept : List F128 → Bool) (asked : List blake3.Query) (bits count : ℕ)
    (t : Transcript) (nonce : UInt64) : Blake3Comp Bool :=
  .query .transcript t.digestQuery fun digest =>
    if (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ asked then
      .pure false
    else
      .query .transcript (Transcript.workQuery digest bits nonce) fun answer =>
        if bits ≤ Transcript.leadingZeros 8 answer then blockTest accept count (afterWork t nonce)
        else .pure false

/-- The chance of the work and the block, given a log that has neither the work nor a query of
the block: `2 ^ -bits` for the work, times the density of the set. -/
theorem chance_workTail_le {accept : List F128 → Bool} {bits count m : ℕ} {s : Transcript}
    (hs : s.Valid) (hbits : bits ≤ 64)
    (hdensity : {p : Fin count → F128 | accept (List.ofFn p) = true}.ncard * 2 ^ 128
      ≤ m * (2 ^ 128) ^ count)
    (work : Context × List UInt8) (hwork : ¬InBlock count s ⟨.transcript, work⟩)
    {log : blake3.Log} (hlog : ∀ e ∈ log, ¬InBlock count s e.1)
    (hnew : (⟨.transcript, work⟩ : blake3.Query) ∉ log.keys) :
    chance (MultiOracleComp.query (spec := blake3) .transcript work fun answer =>
        if bits ≤ Transcript.leadingZeros 8 answer then blockTest accept count s
        else .pure false) log
      ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) := by
  refine (chance_query_of_none (spec := blake3) (i := .transcript) (t := work) _
    (List.dlookup_eq_none.mpr hnew)).trans_le ?_
  calc ∑ answer : Block, uniform Block answer
        * chance (if bits ≤ Transcript.leadingZeros 8 answer then blockTest accept count s
          else .pure false) (⟨⟨.transcript, work⟩, answer⟩ :: log)
      ≤ ∑ answer : Block,
          {b : Block | bits ≤ Transcript.leadingZeros 8 b}.indicator (uniform Block) answer
            * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) := by
        refine Finset.sum_le_sum fun answer _ => ?_
        by_cases hpass : bits ≤ Transcript.leadingZeros 8 answer
        · rw [Set.indicator_of_mem (show answer ∈ {b : Block | bits ≤ Transcript.leadingZeros 8 b}
            from hpass)]
          simp only [hpass, ↓reduceIte]
          have huntouched := chance_of_untouched (blockTest accept count s) []
            (⟨⟨.transcript, work⟩, answer⟩ :: log) fun e he hreach => by
              rcases List.mem_cons.mp he with rfl | he
              · exact hwork (inBlock_of_reaches hreach)
              · exact hlog e he (inBlock_of_reaches hreach)
          rw [List.nil_append] at huntouched
          rw [huntouched]
          gcongr
          exact chance_blockTest_le_of_density hs hdensity
        · rw [Set.indicator_of_notMem
            (show answer ∉ {b : Block | bits ≤ Transcript.leadingZeros 8 b} from hpass)]
          simp only [hpass, ↓reduceIte, chance_pure, Bool.false_eq_true, mul_zero, zero_mul,
            le_refl]
    _ = (uniform Block).toOuterMeasure {b | bits ≤ Transcript.leadingZeros 8 b}
          * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) := by
        rw [PMF.toOuterMeasure_apply_fintype, Finset.sum_mul]
    _ = (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) := by
        rw [Transcript.leadingZeros_prob (by norm_num) (by omega)]

/-- **The chance of a block behind a proof of work.** Take a valid transcript whose context is
not the one of the proofs of work, and a work of at most 64 bits. Given a log that has no query
of the block, the test passes with probability at most `2 ^ -bits` times the density of the set,
when the test says no for a work that is in the log. The log may have the digest. -/
theorem chance_workTest_le {accept : List F128 → Bool} {bits count m : ℕ} {t : Transcript}
    {nonce : UInt64} (ht : t.Valid) (hcontext : t.context ≠ .openingWork) (hbits : bits ≤ 64)
    (hdensity : {p : Fin count → F128 | accept (List.ofFn p) = true}.ncard * 2 ^ 128
      ≤ m * (2 ^ 128) ^ count)
    {log : blake3.Log} (hlog : ∀ e ∈ log, ¬InBlock count (afterWork t nonce) e.1) :
    chance (workTest accept log.keys bits count t nonce) log
      ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) := by
  have hs := valid_afterWork ht nonce
  have hscontext : (afterWork t nonce).context ≠ .openingWork := hcontext
  -- What follows the digest, given a log that has no query of the block and has the work only
  -- if `log` has it.
  have hrest : ∀ (digest : Block) (log' : blake3.Log),
      (∀ e ∈ log', ¬InBlock count (afterWork t nonce) e.1) →
      ((⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∉ log.keys →
        (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∉ log'.keys) →
      chance (if (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ log.keys
          then .pure false
          else MultiOracleComp.query (spec := blake3) .transcript
            (Transcript.workQuery digest bits nonce) fun answer =>
              if bits ≤ Transcript.leadingZeros 8 answer then
                blockTest accept count (afterWork t nonce)
              else .pure false) log'
        ≤ (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) := by
    intro digest log' hlog' hnew
    by_cases hasked : (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query)
        ∈ log.keys
    · simp only [hasked, ↓reduceIte, chance_pure, Bool.false_eq_true]
      exact zero_le
    · simp only [hasked, ↓reduceIte]
      exact chance_workTail_le hs hbits hdensity _ (not_inBlock_workQuery hscontext _ _ _) hlog'
        (hnew hasked)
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
test says whether `accept` holds of the block that the verifier samples after it. -/
theorem runTables_workTest {O : blake3.Tables} {accept : List F128 → Bool}
    {asked : List blake3.Query} {bits count : ℕ} {t : Transcript} {nonce : UInt64}
    (hasked : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
      blake3.Query) ∉ asked)
    (hpass : bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))) :
    (workTest accept asked bits count t nonce).runTables O
      = accept (blockOf O (afterWork t nonce) count) := by
  simp only [workTest, runTables, hasked, hpass, ↓reduceIte, runTables_blockTest]

/-- The test asks the digest, the work and the queries of the block, and nothing else. -/
theorem mem_queries_workTest {O : blake3.Tables} {accept : List F128 → Bool}
    {asked : List blake3.Query} {bits count : ℕ} {t : Transcript} {nonce : UInt64}
    {x : blake3.Query} (hx : x ∈ (workTest accept asked bits count t nonce).queries O) :
    x = ⟨.transcript, t.digestQuery⟩
      ∨ x = ⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩
      ∨ x ∈ blockQueries O (afterWork t nonce) count := by
  by_cases hasked : (⟨.transcript,
      Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ : blake3.Query) ∈ asked
  · simp only [workTest, queries, hasked, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact Or.inl hx
  · by_cases hpass : bits ≤ Transcript.leadingZeros 8
        (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
    · simp only [workTest, queries, hasked, hpass, ↓reduceIte, queries_blockTest,
        List.mem_cons] at hx
      exact hx
    · simp only [workTest, queries, hasked, hpass, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)

/-! ## A block behind a proof of work, in its set -/

/-- The query `x` touches the block that follows the proof of work of the transcript `p.1` with
the nonce `p.2`, after the log `before`: it is a query of the block, or it is the work for the
digest that `before` has. -/
def TouchesWork (bits count : ℕ) (before : blake3.Log) (p : Transcript × UInt64)
    (x : blake3.Query) : Prop :=
  InBlock count (afterWork p.1 p.2) x
    ∨ ∃ digest : Block,
      (⟨⟨.transcript, p.1.digestQuery⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1) ∈ before
        ∧ x = ⟨.transcript, Transcript.workQuery digest bits p.2⟩

/-- Some entry of the log touched the block when it was asked. -/
def TouchedWork (bits count : ℕ) (log : blake3.Log) (p : Transcript × UInt64) : Prop :=
  ∃ after e before, log = after ++ e :: before ∧ TouchesWork bits count before p e.1

/-- **A query touches only blocks of its own stage.** A query that touches the block behind a
proof of work of a transcript is of the stage with that transcript's context: it is a sample
from a state of the block, or the hash of the work for the digest of the transcript, which the
log has. The context is not one of the proofs of work, and no two answers in the log agree in
their first 32 bytes. -/
theorem stageOf_of_touchesWork {bits count : ℕ} {before : blake3.Log} {t : Transcript}
    {nonce : UInt64} {x : blake3.Query} (hx : TouchesWork bits count before (t, nonce) x)
    (hwork : t.context ≠ .openingWork) (hcircuit : t.context ≠ .circuitWork)
    (hagree : ¬before.HasProjCollision .transcript Transcript.half) :
    stageOf before x = some t.context := by
  rcases hx with ⟨blocks, -, rfl⟩ | ⟨digest, hdigest, rfl⟩
  · have h := stageOf_sampleQuery (s := afterSamples (afterWork t nonce) blocks)
      (by rwa [context_afterSamples]) (by rwa [context_afterSamples]) before 16
    rwa [context_afterSamples] at h
  · exact stageOf_workQuery (c := t.context) hdigest hagree bits nonce

/-- **A query touches the block of one proof of work.** Two transcripts with nonces whose blocks
one query touches are the same, with the same nonce, or two digests in the log agree in their
first 32 bytes. The blocks may have different numbers of elements and of bits of work. -/
theorem eq_of_touchesWork {bits count bits' count' : ℕ} {log : blake3.Log}
    {p p' : Transcript × UInt64}
    {x : blake3.Query} (hp : p.1.Valid) (hcontext : p.1.context ≠ .openingWork)
    (hp' : p'.1.Valid) (hcontext' : p'.1.context ≠ .openingWork)
    (h : TouchesWork bits count log p x) (h' : TouchesWork bits' count' log p' x)
    (hagree : ¬log.HasProjCollision .transcript Transcript.half) : p = p' := by
  obtain ⟨t, nonce⟩ := p
  obtain ⟨t', nonce'⟩ := p'
  rcases h with h | ⟨digest, hdigest, rfl⟩ <;> rcases h' with h' | ⟨digest', hdigest', hx'⟩
  · have hs := eq_of_inBlock (valid_afterWork hp nonce) (valid_afterWork hp' nonce')
      (startsBlock_afterWork t nonce) (startsBlock_afterWork t' nonce') h h'
    obtain ⟨rfl, rfl⟩ := afterWork_inj hs
    rfl
  · rw [hx'] at h
    exact absurd h (not_inBlock_workQuery (s := afterWork t nonce) hcontext _ _ _)
  · exact absurd h' (not_inBlock_workQuery (s := afterWork t' nonce') hcontext' _ _ _)
  · have hquery : Transcript.workQuery digest bits nonce
        = Transcript.workQuery digest' bits' nonce' := eq_of_heq (Sigma.mk.inj hx').2
    obtain ⟨hhalf, rfl⟩ := workQuery_inj hquery
    by_cases ht : t = t'
    · rw [ht]
    · exact absurd ⟨t.digestQuery, t'.digestQuery, digest, digest',
        fun hq => ht (Transcript.digestQuery_inj hp hp' hq), hhalf, hdigest, hdigest'⟩ hagree

/-- **The start of a block behind a proof of work**: the log before the first query that
touches the block, and the transcript and the nonce of the proof of work. -/
structure WorkStart where
  /-- The log before the query that touches the block first. -/
  log : blake3.Log
  /-- The transcript that the proof of work is for. -/
  transcript : Transcript
  /-- The nonce of the proof of work. -/
  nonce : UInt64

open Classical in
/-- The block behind a proof of work that a query touches first: a transcript and a nonce whose
block the query touches after the log, if no entry of the log touched it, with the log. -/
noncomputable def workStarts (bits count : ℕ) (log : blake3.Log) (x : blake3.Query) :
    List WorkStart :=
  if h : ∃ p : Transcript × UInt64, p.1.Valid ∧ p.1.context ≠ .openingWork
      ∧ TouchesWork bits count log p x ∧ ¬TouchedWork bits count log p
  then [{ log := log, transcript := (Classical.choose h).1, nonce := (Classical.choose h).2 }]
  else []

/-- The first query that touches a block behind a proof of work starts it, unless two digests in
the log agree in their first 32 bytes. -/
theorem mem_workStarts {bits count : ℕ} {log : blake3.Log} {x : blake3.Query}
    {p : Transcript × UInt64} (hp : p.1.Valid) (hcontext : p.1.context ≠ .openingWork)
    (hx : TouchesWork bits count log p x) (hlog : ¬TouchedWork bits count log p)
    (hagree : ¬log.HasProjCollision .transcript Transcript.half) :
    { log := log, transcript := p.1, nonce := p.2 } ∈ workStarts bits count log x := by
  have hex : ∃ p' : Transcript × UInt64, p'.1.Valid ∧ p'.1.context ≠ .openingWork
      ∧ TouchesWork bits count log p' x ∧ ¬TouchedWork bits count log p' :=
    ⟨p, hp, hcontext, hx, hlog⟩
  have hchoose : Classical.choose hex = p := by
    obtain ⟨hp', hcontext', hx', -⟩ := Classical.choose_spec hex
    exact eq_of_touchesWork hp' hcontext' hp hcontext hx' hx hagree
  unfold workStarts
  split
  · exact List.mem_singleton.mpr (by rw [← hchoose])
  · next h => exact absurd hex h

/-- **A block behind a proof of work, in its set.** For some valid transcript `t`, not one of
the proofs of work, and some nonce: the log has the answers to the digest of `t`, to the work
for `bits` bits and the nonce, which passes, and to the queries that sample the block of `count`
elements from `t` after it absorbed the nonce; and `accept before` holds of the block, where
`before` is the log before the first entry that touched the block, and has not the work. The
functions `O` are any that give the answers of the log. -/
def WorkHit (accept : blake3.Log → Transcript → List F128 → Bool) (bits count : ℕ)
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
      ∧ (∀ x ∈ blockQueries O (afterWork t nonce) count, x ∈ log.keys)
      ∧ bits ≤ Transcript.leadingZeros 8
        (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
      ∧ accept before (afterWork t nonce) (blockOf O (afterWork t nonce) count) = true

/-- **The product for a proof of work, as a charge for each query.** Suppose that the sets of
blocks of `count` elements have density at most `m / 2 ^ 128`, and that the work has at most 64
bits. Take a charge that is at least `2 ^ -bits * m / 2 ^ 128` for a query that touches a
block of a valid transcript whose set is not empty, after a log in which no two digests agree
in their first 32 bytes. Then the event that a block behind a passed proof of work is in its
set, and no two digests agree in their first 32 bytes, has that charge. -/
theorem workHit_charged {accept : blake3.Log → Transcript → List F128 → Bool}
    {bits count m : ℕ} (hbits : bits ≤ 64)
    (hdensity : ∀ before s,
      {p : Fin count → F128 | accept before s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before t nonce x, t.Valid → t.context ≠ .openingWork →
      TouchesWork bits count before (t, nonce) x →
      ¬before.HasProjCollision .transcript Transcript.half →
      (∃ block, accept before (afterWork t nonce) block = true) →
      (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) ≤ c before x) :
    Charged (fun log => WorkHit accept bits count log
      ∧ ¬log.HasProjCollision .transcript Transcript.half) c := by
  refine (tests_charged
    (fun p : WorkStart =>
      workTest (accept p.log (afterWork p.transcript p.nonce)) p.log.keys bits count
        p.transcript p.nonce)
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
      rw [List.map_singleton, List.sum_singleton]
      have huntouched' : ∀ e ∈ log, ¬InBlock count
          (afterWork (Classical.choose h).1 (Classical.choose h).2) e.1 := by
        intro e he hin
        obtain ⟨after, before, hsplit⟩ := List.append_of_mem he
        exact huntouched ⟨after, e, before, hsplit, Or.inl hin⟩
      by_cases hset : ∃ block, accept log
          (afterWork (Classical.choose h).1 (Classical.choose h).2) block = true
      · exact (chance_workTest_le hp hcontext hbits (hdensity _ _) huntouched').trans
          (hc log _ _ x hp hcontext htouch hagree hset)
      · -- The set of the block is empty, so the test passes with density 0.
        have hempty : {p : Fin count → F128 | accept log
            (afterWork (Classical.choose h).1 (Classical.choose h).2) (List.ofFn p) = true}
              = ∅ :=
          Set.eq_empty_of_forall_notMem fun p hp => hset ⟨List.ofFn p, hp⟩
        refine (chance_workTest_le hp hcontext hbits (m := 0) ?_ huntouched').trans ?_
        · rw [hempty, Set.ncard_empty, Nat.zero_mul, Nat.zero_mul]
        · simp
    · exact zero_le
  · rintro log ⟨⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched,
      hagrees, hdigest, hwork, hasked, hblock, hpass, hacc⟩, hcollision⟩
    have hqueries : ∀ x ∈ (workTest (accept before (afterWork t nonce)) before.keys bits count t
        nonce).queries O, x ∈ log.keys := by
      intro x hx
      rcases mem_queries_workTest hx with rfl | rfl | hx
      · exact hdigest
      · exact hwork
      · exact hblock x hx
    refine ⟨hcollision, { log := before, transcript := t, nonce := nonce }, ?_, ?_⟩
    · rw [hlog]
      refine mem_startedBy_append _ after e before
        (mem_workStarts ht hcontext htouches huntouched fun hbefore => hcollision ?_)
      obtain ⟨x, x', r, r', hne, hf, hx, hx'⟩ := hbefore
      rw [hlog]
      exact ⟨x, x', r, r', hne, hf, List.mem_append_right _ (List.mem_cons_of_mem _ hx),
        List.mem_append_right _ (List.mem_cons_of_mem _ hx')⟩
    · change chance (workTest (accept before (afterWork t nonce)) before.keys bits count t
        nonce) log = 1
      rw [chance_of_agrees _ O hagrees hqueries, runTables_workTest hasked hpass, hacc]
      rfl

/-- **The product for a proof of work.** A computation with `q i` queries to each oracle `i`
ends with a block behind a passed proof of work in its set, and no two digests that agree in
their first 32 bytes, with probability at most `2 ^ -bits * m / 2 ^ 128` for each of its
queries, when the sets have density at most `m / 2 ^ 128`. -/
theorem workHit_prob_le {α : Type} {accept : blake3.Log → Transcript → List F128 → Bool}
    {bits count m : ℕ} (hbits : bits ≤ 64)
    (hdensity : ∀ before s,
      {p : Fin count → F128 | accept before s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    {A : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure
        {y | WorkHit accept bits count y.2
          ∧ ¬y.2.HasProjCollision .transcript Transcript.half}
      ≤ ((∑ i, q i : ℕ) : ℝ≥0∞) * ((2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ))) :=
  (workHit_charged hbits hdensity
    (c := fun _ _ => (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)))
    fun _ _ _ _ _ _ _ _ _ => le_rfl).queries_prob_le (fun _ _ => le_rfl) hq

/-- Two digests agree in their first 32 bytes with probability at most `C(q, 2) / 2 ^ 256`,
for `q` queries to the transcript oracle. -/
theorem halfCollision_prob_le {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | y.2.HasProjCollision .transcript Transcript.half}
      ≤ ((q .transcript).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
  have hcard : (Fintype.card (blake3.range .transcript) : ℝ≥0∞) = 2 ^ 256 * 2 ^ 256 := by
    change ((Fintype.card Block : ℕ) : ℝ≥0∞) = 2 ^ 256 * 2 ^ 256
    rw [card_block]
    norm_num
  refine (projCollision_prob_le hq .transcript Transcript.half (m := 2 ^ 256)
    fun c => (Transcript.ncard_half_fibre c).le).trans_eq ?_
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]

/-! ## A work that is asked before its digest -/

/-- An answer of the transcript oracle came out with the first 32 bytes that a work query, asked
before it, has: a query of a proof of work for the answer as its digest, or a query of a proof
of work of the circuit transcript for the first 32 bytes of the answer as its seed. -/
def WorkGuess (log : blake3.Log) : Prop :=
  ∃ (after : blake3.Log) (input : Context × List UInt8) (digest : Block) (before : blake3.Log),
    log = after
        ++ (⟨⟨.transcript, input⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1) :: before
      ∧ ((∃ bits nonce,
          (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ before.keys)
        ∨ ∃ nonce,
          (⟨.transcript, Transcript.circuitWorkQuery (Transcript.half digest) nonce⟩ :
            blake3.Query) ∈ before.keys)

/-- The first 32 bytes of the input of a query to the transcript oracle, with zeros where the
input ends. -/
def prefixOf : blake3.Query → Vector UInt8 32
  | ⟨.transcript, input⟩ => Vector.ofFn fun i : Fin 32 => input.2.getD i.val 0
  | _ => Vector.replicate 32 0

/-- The query of a proof of work starts with the first 32 bytes of the digest. -/
theorem prefixOf_workQuery (digest : Block) (bits : ℕ) (nonce : UInt64) :
    prefixOf ⟨.transcript, Transcript.workQuery digest bits nonce⟩ = Transcript.half digest := by
  refine Vector.ext fun i _ => ?_
  simp [prefixOf, Transcript.workQuery, Transcript.half, List.getD_eq_getElem?_getD,
    List.getElem?_append]

/-- The query of a proof of work of the circuit transcript starts with its seed. -/
theorem prefixOf_circuitWorkQuery (seed : Vector UInt8 32) (nonce : UInt64) :
    prefixOf ⟨.transcript, Transcript.circuitWorkQuery seed nonce⟩ = seed := by
  refine Vector.ext fun i hi => ?_
  simp [prefixOf, Transcript.circuitWorkQuery, List.getD_eq_getElem?_getD,
    List.getElem?_append]

/-- The answers that come out with 32 bytes that a work query in the log has, of either proof
of work. -/
def workGuessBad : (log : blake3.Log) → (x : blake3.Query) → Set (blake3.range x.1) :=
  onTranscript fun log _ => {digest : Block |
    (∃ bits nonce,
      (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ log.keys)
    ∨ ∃ nonce,
      (⟨.transcript, Transcript.circuitWorkQuery (Transcript.half digest) nonce⟩ :
        blake3.Query) ∈ log.keys}

/-- The chance that an answer of oracle `j` comes out with 32 bytes that one of `n` earlier
queries has: `n / 2 ^ 256` for the transcript oracle, and 0 for the others. -/
noncomputable def guessError (j : Blake3Oracle) (n : ℕ) : ℝ≥0∞ :=
  if j = .transcript then (n : ℝ≥0∞) / (2 ^ 256 : ℕ) else 0

/-- **A work asked before its digest.** A digest comes out with the 32 bytes that an earlier
work query has with probability at most `C(q, 2) / 2 ^ 256`, for `q` queries to the transcript
oracle. The work queries of the circuit transcript, for the seed that they hash, are counted
with the others. -/
theorem workGuess_prob_le {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | WorkGuess y.2}
      ≤ ((q .transcript).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
  have hbad (log : blake3.Log) (x : blake3.Query) :
      (uniform (blake3.range x.1)).toOuterMeasure (workGuessBad log x)
        ≤ guessError x.1 (log.count x.1) := by
    obtain ⟨i, input⟩ := x
    cases i
    case transcript =>
      have hsub : {digest : Block |
            (∃ bits nonce,
              (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ log.keys)
            ∨ ∃ nonce,
              (⟨.transcript, Transcript.circuitWorkQuery (Transcript.half digest) nonce⟩ :
                blake3.Query) ∈ log.keys}
          ⊆ {b : Block | Transcript.half b ∈ (((log.filter fun e => e.1.1 = .transcript).map
            fun e => prefixOf e.1).toFinset : Set (Vector UInt8 32))} := by
        rintro digest (⟨bits, nonce, hmem⟩ | ⟨nonce, hmem⟩)
        · obtain ⟨answer, hanswer⟩ := List.exists_of_mem_keys hmem
          refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨⟨⟨.transcript, Transcript.workQuery digest bits nonce⟩, answer⟩, ?_, ?_⟩))
          · exact List.mem_filter.mpr ⟨hanswer, by simp⟩
          · exact prefixOf_workQuery digest bits nonce
        · obtain ⟨answer, hanswer⟩ := List.exists_of_mem_keys hmem
          refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨⟨⟨.transcript, Transcript.circuitWorkQuery (Transcript.half digest) nonce⟩,
              answer⟩, ?_, ?_⟩))
          · exact List.mem_filter.mpr ⟨hanswer, by simp⟩
          · exact prefixOf_circuitWorkQuery (Transcript.half digest) nonce
      have hcard : ((((log.filter fun e => e.1.1 = .transcript).map
          fun e => prefixOf e.1).toFinset : Set (Vector UInt8 32))).ncard
          ≤ log.count .transcript := by
        rw [Set.ncard_coe_finset]
        refine (List.toFinset_card_le _).trans ?_
        rw [List.length_map, OracleSpec.Log.count, List.countP_eq_length_filter]
      refine (MeasureTheory.measure_mono hsub).trans ((uniform_half_le hcard).trans_eq ?_)
      simp [guessError]
    all_goals
      show (uniform _).toOuterMeasure (∅ : Set _) ≤ _
      rw [MeasureTheory.measure_empty]
      exact zero_le
  have hits_of_guess (log : blake3.Log) (h : WorkGuess log) : log.Hits workGuessBad := by
    obtain ⟨after, input, digest, before, rfl, hwork⟩ := h
    exact OracleSpec.Log.hits_append_cons after ⟨.transcript, input⟩ digest before hwork
  calc (A.runRandom []).toOuterMeasure {y | WorkGuess y.2}
      ≤ (A.runRandom []).toOuterMeasure {y | y.2.Hits workGuessBad} :=
        MeasureTheory.measure_mono fun y hy => hits_of_guess y.2 hy
    _ ≤ ∑ j, ∑ n ∈ Finset.range (q j),
          guessError j (OracleSpec.Log.count ([] : blake3.Log) j + n) :=
        hits_prob_le (ε := guessError) hbad hq (log := []) id
    _ = ∑ n ∈ Finset.range (q .transcript), ((n : ℝ≥0∞) / (2 ^ 256 : ℕ)) := by
        simp [guessError, OracleSpec.Log.count, Finset.sum_ite_irrel]
    _ = ((q .transcript).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right,
          Nat.cast_pow, Nat.cast_ofNat]

/-! ## The blocks of a run behind proofs of work -/

/-- A list that splits at an element with a property of the element and the list after it has a
last such split. -/
theorem exists_first_split {α : Type*} {P : List α → α → Prop} : ∀ l : List α,
    (∃ after e before, l = after ++ e :: before ∧ P before e) →
    ∃ after e before, l = after ++ e :: before ∧ P before e
      ∧ ¬∃ after' e' before', before = after' ++ e' :: before' ∧ P before' e'
  | [], h => by
    obtain ⟨after, e, before, h, -⟩ := h
    exact absurd h (by simp)
  | a :: l, h => by
    by_cases hl : ∃ after e before, l = after ++ e :: before ∧ P before e
    · obtain ⟨after, e, before, rfl, hP, hmin⟩ := exists_first_split l hl
      exact ⟨a :: after, e, before, rfl, hP, hmin⟩
    · obtain ⟨after, e, before, heq, hP⟩ := h
      cases after with
      | nil =>
        rw [List.nil_append] at heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact ⟨[], a, l, rfl, hP, hl⟩
      | cons a' after =>
        rw [List.cons_append] at heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact absurd ⟨after, e, before, rfl, hP⟩ hl

/-- The work for the digest that a log has was not asked before the block was touched, unless
it was asked before the digest came out. -/
theorem work_notMem_keys {bits count : ℕ} {log after before : blake3.Log}
    {e : Σ x : blake3.Query, blake3.range x.1} {O : blake3.Tables} {t : Transcript}
    {nonce : UInt64} (hcontext : t.context ≠ .openingWork) (hlog : log = after ++ e :: before)
    (hagrees : ∀ e' ∈ log, O e'.1.1 e'.1.2 = e'.2)
    (hdigest : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ log.keys)
    (huntouched : ¬TouchedWork bits count before (t, nonce)) (hguess : ¬WorkGuess log) :
    (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
      blake3.Query) ∉ before.keys := by
  intro hmem
  obtain ⟨answer, hanswer⟩ := List.exists_of_mem_keys hmem
  obtain ⟨b1, b2, hbefore⟩ := List.append_of_mem hanswer
  obtain ⟨digest, hentry⟩ := List.exists_of_mem_keys hdigest
  have hO : O .transcript t.digestQuery = digest := hagrees _ hentry
  rw [hO] at hbefore
  by_cases hb2 : (⟨⟨.transcript, t.digestQuery⟩, digest⟩ :
      Σ x : blake3.Query, blake3.range x.1) ∈ b2
  · exact huntouched ⟨b1, _, b2, hbefore, Or.inr ⟨digest, hb2, rfl⟩⟩
  · have hsplit : log = (after ++ e :: b1)
        ++ (⟨⟨.transcript, Transcript.workQuery digest bits nonce⟩, answer⟩ :
          Σ x : blake3.Query, blake3.range x.1) :: b2 := by
      rw [hlog, hbefore, List.append_assoc, List.cons_append]
    rw [hsplit] at hentry
    rcases List.mem_append.mp hentry with hfront | hback
    · obtain ⟨l1, l2, hfront⟩ := List.append_of_mem hfront
      refine hguess ⟨l1, t.digestQuery, digest, l2
        ++ (⟨⟨.transcript, Transcript.workQuery digest bits nonce⟩, answer⟩ :
          Σ x : blake3.Query, blake3.range x.1) :: b2, ?_, Or.inl ⟨bits, nonce, ?_⟩⟩
      · rw [hsplit, hfront, List.append_assoc, List.cons_append]
      · exact List.mem_keys_of_mem (List.mem_append_right _ List.mem_cons_self)
    · rcases List.mem_cons.mp hback with heq | hback
      · have hquery : t.digestQuery = Transcript.workQuery digest bits nonce :=
          eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2
        exact hcontext (congrArg Prod.fst hquery)
      · exact hb2 hback

/-- **A block of a run behind a proof of work.** Suppose that a computation, run against the
functions `O`, asks the digest of a valid transcript `t`, the work for `bits` bits and a nonce,
which passes, and the queries that sample the block of `count` elements after it; and that
`accept before` holds of the block for the log `before` any entry that touches the block. Then
the log of the run has the block behind its proof of work in its set, *or* a work in it was
asked before its digest came out. -/
theorem workHit_logFrom {α : Type} {accept : blake3.Log → Transcript → List F128 → Bool}
    {bits count : ℕ} (A : Blake3Comp α) (O : blake3.Tables) {t : Transcript} {nonce : UInt64}
    (ht : t.Valid) (hcontext : t.context ≠ .openingWork) (hcount : 0 < count)
    (hdigest : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ A.queries O)
    (hwork : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
      blake3.Query) ∈ A.queries O)
    (hpass : bits ≤ Transcript.leadingZeros 8
      (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce)))
    (hqueries : ∀ x ∈ blockQueries O (afterWork t nonce) count, x ∈ A.queries O)
    (hacc : ∀ after e before, A.logFrom O [] = after ++ e :: before →
      TouchesWork bits count before (t, nonce) e.1 →
      accept before (afterWork t nonce) (blockOf O (afterWork t nonce) count) = true) :
    WorkHit accept bits count (A.logFrom O []) ∨ WorkGuess (A.logFrom O []) := by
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
  exact ⟨t, nonce, O, after, e, before, ht, hcontext, hlog, htouches, huntouched, hspec.2.2,
    hkeys _ hdigest, hkeys _ hwork,
    work_notMem_keys hcontext hlog hspec.2.2 (hkeys _ hdigest) huntouched hguess,
    fun x hx => hkeys x (hqueries x hx), hpass, hacc after e before hlog htouches⟩

/-! ## The class of the formula -/

/-- The class of the blocks of `count` elements behind a proof of work of `bits` bits, whose
sets have density at most `m / 2 ^ 128`, in a log where no two digests agree in their first 32
bytes. Its term has the work. -/
def Way.ofWorkBlocks (accept : blake3.Log → Transcript → List F128 → Bool) (bits count m : ℕ) :
    Way :=
  ⟨fun log => WorkHit accept bits count log
    ∧ ¬log.HasProjCollision .transcript Transcript.half, Term.bytes16 m bits⟩

/-- The term of a class of blocks behind a proof of work, as a chance:
`2 ^ -bits * m / 2 ^ 128`. -/
theorem bound_bytes16_error (m bits : ℕ) :
    bound (Term.bytes16 m bits).error
      = (2 ^ bits : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) / (2 ^ 128 : ℕ)) := by
  rw [bound_error _ (by norm_num [Term.bytes16])]
  change (m : ℝ≥0∞) / ((2 ^ 128 * 2 ^ bits : ℕ) : ℝ≥0∞) = _
  have hne : ((2 ^ 128 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : ((2 ^ 128 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_mul, Nat.cast_pow 2 bits, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hne) (Or.inl htop)]
  ring

/-- **The chance of a class of blocks behind a proof of work.** A computation with `q i` queries
to each oracle `i` ends with a passed work and the block behind it in its set with probability
at most the number of its queries times the term of the class, `m / (2 ^ 128 * 2 ^ bits)`. -/
theorem Way.ofWorkBlocks_le {α : Type} {accept : blake3.Log → Transcript → List F128 → Bool}
    {bits count m : ℕ} (hbits : bits ≤ 64)
    (hdensity : ∀ before s,
      {p : Fin count → F128 | accept before s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (Way.ofWorkBlocks accept bits count m).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (Term.bytes16 m bits).error) := by
  refine (workHit_prob_le hbits hdensity hq).trans_eq ?_
  rw [bound_mul, bound_natCast, bound_bytes16_error]

/-- `C(n, 2) / 2 ^ 256` is at most the term of the formula for two answers that agree, for a
budget of at least `n`. -/
theorem choose_div_le_pairError {n budget : ℕ} (h : n ≤ budget) :
    ((n.choose 2 : ℝ≥0∞) / 2 ^ 256) ≤ bound (pairError budget) := by
  rw [pairError, bound_div_natCast _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast Nat.choose_le_choose 2 h) _

end PQZcash.Hinoki.Composition

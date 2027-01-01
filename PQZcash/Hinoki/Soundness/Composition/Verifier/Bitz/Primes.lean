module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Exchange
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms

@[expose] public section

/-!
# The three primes, together

The BitZ reduction samples three primes, each the first of at most `Bitz.primeAttempts`
candidates that is prime and new, and a candidate is 8 sampled bytes with the top and the
bottom bit set. Its equation fails only if all three primes are among the at most four primes
of a set (`Bitz.Bridge.primeSet`). This file bounds the chance of that event of several answers
together.

* `candidateOfBlock` is the candidate that an answer gives, and `uniform_candidate_le` bounds
  the chance of a candidate in a set of `n` by `n / 2 ^ 62`: four strings of 8 bytes give each
  candidate.
* `primesTest accept attempts count found t` samples `count` primes from the transcript `t` as
  the verifier does, after the primes `found`, and says whether each is accepted. It stops at
  a prime that is not.
* `chance_primesTest_le`: against fresh answers, the test passes with probability at most
  `primesBound`, a factor `attempts * n / 2 ^ 62` for each prime, where `n` counts the accepted
  candidates that are left.

* `primesHit_charged`: the event that three primes are all accepted has a charge for each
  query (`Charged`), which is `primesBound` for a query after a state with an accepted
  integer. `primesWay_stage`: the class charges only the queries of one stage, if no integer
  is accepted outside it.

Proved: the bound, for any set of accepted candidates. Not proved here: that a run of the
verifier is a run of the test.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNRat

/-! ## A candidate -/

/-- The candidate that an answer gives: its first 8 bytes as an integer, with the top and the
bottom bit set. -/
def candidateOfBlock (block : Block) : ℕ :=
  Bitz.candidateOf (firstBytes 8 (by decide) block).toList

/-- A candidate is an integer of 64 bits. -/
theorem candidateOfBlock_lt (block : Block) : candidateOfBlock block < 2 ^ 64 := by
  have hbytes : ofListLE (firstBytes 8 (by decide) block).toList < 2 ^ 64 := by
    have hlt := ofListLE_lt (firstBytes 8 (by decide) block).toList
    rw [Vector.length_toList] at hlt
    exact hlt.trans_eq (by norm_num)
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hbytes (by norm_num)) (by norm_num)

/-- Two integers that give the same candidate, and that have the same top and bottom bit, are
the same. -/
theorem eq_of_candidate_eq {a b : ℕ} (h : a ||| 2 ^ 63 ||| 1 = b ||| 2 ^ 63 ||| 1)
    (htop : a.testBit 63 = b.testBit 63) (hbottom : a.testBit 0 = b.testBit 0) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases h0 : i = 0
  · rw [h0]
    exact hbottom
  by_cases h63 : i = 63
  · rw [h63]
    exact htop
  have hone : Nat.testBit 1 i = false := by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    exact decide_eq_false (Ne.symm h0)
  have hbit := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_or, Nat.testBit_two_pow, hone, Bool.or_false] at hbit
  simpa [Ne.symm h63] using hbit

/-- At most four strings of 8 bytes give the same candidate. -/
theorem ncard_candidate_fibre_le (c : ℕ) :
    {v : Vector UInt8 8 | Bitz.candidateOf v.toList = c}.ncard ≤ 4 := by
  have hinj : Set.InjOn (fun v : Vector UInt8 8 =>
      ((ofListLE v.toList).testBit 63, (ofListLE v.toList).testBit 0))
      {v : Vector UInt8 8 | Bitz.candidateOf v.toList = c} := by
    intro v hv w hw hbits
    rw [Prod.mk.injEq] at hbits
    exact toList_eq_of_ofListLE_eq
      (eq_of_candidate_eq (hv.trans hw.symm) hbits.1 hbits.2)
  calc _ ≤ (Set.univ : Set (Bool × Bool)).ncard :=
        Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) hinj
    _ = 4 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; rfl

/-- The candidate that an answer gives, as an integer of 64 bits. -/
def candidateFin (block : Block) : Fin (2 ^ 64) :=
  ⟨candidateOfBlock block, candidateOfBlock_lt block⟩

/-- At most `4 * 256 ^ 56` answers give the same candidate. -/
theorem ncard_candidateFin_fibre_le (c : Fin (2 ^ 64)) :
    {b : Block | candidateFin b = c}.ncard ≤ 4 * 256 ^ 56 := by
  have hpre := ncard_preimage_le (firstBytes 8 (by decide))
    (T := {v : Vector UInt8 8 | Bitz.candidateOf v.toList = c.val}) (m := 256 ^ 56)
    fun v _ => ncard_firstBytes_fibre_le 8 (by decide) v
  refine (Set.ncard_le_ncard ?_).trans (hpre.trans
    (Nat.mul_le_mul_right _ (ncard_candidate_fibre_le c.val)))
  intro b hb
  exact congrArg Fin.val hb

/-- **A candidate.** A uniform answer gives a candidate in a set of at most `n` integers of 64
bits with probability at most `n / 2 ^ 62`. -/
theorem uniform_candidate_le {T : Set (Fin (2 ^ 64))} {n : ℕ} (hT : T.ncard ≤ n) :
    (uniform Block).toOuterMeasure {b | candidateFin b ∈ T} ≤ (n : ℝ≥0∞) / (2 ^ 62 : ℕ) :=
  uniform_preimage_le_div candidateFin (fun c _ => ncard_candidateFin_fibre_le c) hT
    (by rw [card_block]; norm_num) (by norm_num)

/-! ## The test of the primes -/

/-- The transcript after a sample of 8 bytes whose query got the answer `block`. -/
def afterCandidate (t : Transcript) (block : Block) : Transcript :=
  { t with history := t.history ++ [.sampled (firstBytes 8 (by decide) block).toList] }

/-- The transcript after the candidate of the answer `block` was taken for a prime: the sample,
and then the prime, absorbed in 8 bytes. -/
def afterPrime (t : Transcript) (block : Block) : Transcript :=
  (afterCandidate t block).absorb (encodeU64 (candidateOfBlock block))

/-- **The test of one prime**: sample candidates from the transcript `t`, at most `attempts` of
them, until one is prime and none of `earlier`, and go on with `next` for that prime and the
transcript that absorbed it. With no candidate left the test fails. -/
def primeTest (earlier : List ℕ) (next : ℕ → Transcript → Blake3Comp Bool) :
    ℕ → Transcript → Blake3Comp Bool
  | 0, _ => .pure false
  | attempts + 1, t =>
    .query .transcript (t.sampleQuery 8) fun block =>
      if !earlier.contains (candidateOfBlock block) && Bitz.isPrime (candidateOfBlock block) then
        next (candidateOfBlock block) (afterPrime t block)
      else primeTest earlier next attempts (afterCandidate t block)

/-- **The test of the primes**: sample `count` primes from the transcript `t`, as the verifier
does after the primes `found`, and say whether `accept` holds of each. The test stops at a
prime that is not accepted. -/
def primesTest (accept : ℕ → Bool) (attempts : ℕ) : ℕ → List ℕ → Transcript → Blake3Comp Bool
  | 0, _, _ => .pure true
  | count + 1, found, t =>
    primeTest found (fun p t' =>
      if accept p then primesTest accept attempts count (found ++ [p]) t' else .pure false)
      attempts t

/-- `x` samples 8 bytes from a state that is `t` or comes after it by steps of 8 bytes: the
samples of candidates, and the primes that were absorbed. -/
def Later (t : Transcript) (x : blake3.Query) : Prop :=
  ∃ more : List Transcript.Entry, (∀ e ∈ more, e.payload.length = 8)
    ∧ x = ⟨.transcript, (⟨t.context, t.history ++ more⟩ : Transcript).sampleQuery 8⟩

/-- A query after a later state is a query after the state. -/
theorem Later.of_step {t t' : Transcript} {step : List Transcript.Entry} {x : blake3.Query}
    (hcontext : t'.context = t.context) (hhistory : t'.history = t.history ++ step)
    (hstep : ∀ e ∈ step, e.payload.length = 8) (h : Later t' x) : Later t x := by
  obtain ⟨more, hmore, rfl⟩ := h
  refine ⟨step ++ more, fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact hstep e he
    · exact hmore e he
  · rw [hcontext, hhistory, List.append_assoc]

/-- A sample of a candidate is a step of 8 bytes. -/
theorem afterCandidate_step (t : Transcript) (block : Block) :
    (afterCandidate t block).context = t.context
      ∧ (afterCandidate t block).history
        = t.history ++ [.sampled (firstBytes 8 (by decide) block).toList]
      ∧ ∀ e ∈ [Transcript.Entry.sampled (firstBytes 8 (by decide) block).toList],
        e.payload.length = 8 := by
  refine ⟨rfl, rfl, fun e he => ?_⟩
  rw [List.mem_singleton.mp he]
  exact Vector.length_toList

/-- A prime that is taken adds two steps of 8 bytes. -/
theorem afterPrime_step (t : Transcript) (block : Block) :
    (afterPrime t block).context = t.context
      ∧ (afterPrime t block).history
        = t.history ++ [.sampled (firstBytes 8 (by decide) block).toList,
          .absorbed (encodeU64 (candidateOfBlock block))]
      ∧ ∀ e ∈ [Transcript.Entry.sampled (firstBytes 8 (by decide) block).toList,
          .absorbed (encodeU64 (candidateOfBlock block))], e.payload.length = 8 := by
  refine ⟨rfl, by simp [afterPrime, afterCandidate, Transcript.absorb], fun e he => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact Vector.length_toList
  · exact length_encodeU64 _

/-- Steps of 8 bytes keep a transcript valid. -/
theorem valid_of_steps {t t' : Transcript} {step : List Transcript.Entry} (ht : t.Valid)
    (hhistory : t'.history = t.history ++ step) (hstep : ∀ e ∈ step, e.payload.length = 8) :
    t'.Valid := by
  intro e he
  rw [hhistory] at he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · rw [hstep e he]
    norm_num

/-- The test of one prime asks only queries after its state, if `next` does. -/
theorem later_of_reaches_primeTest {earlier : List ℕ}
    {next : ℕ → Transcript → Blake3Comp Bool}
    (hnext : ∀ c t' x, (next c t').Reaches x → Later t' x) :
    ∀ (attempts : ℕ) (t : Transcript) (x : blake3.Query),
      (primeTest earlier next attempts t).Reaches x → Later t x
  | 0, _, x, h => absurd h (not_reaches_pure _ _)
  | attempts + 1, t, x, h => by
    rcases reaches_query_iff.mp h with rfl | ⟨block, h⟩
    · exact ⟨[], by simp, by simp⟩
    · by_cases hc : (!earlier.contains (candidateOfBlock block)
          && Bitz.isPrime (candidateOfBlock block)) = true
      · rw [ite_eq_left hc] at h
        obtain ⟨hcontext, hhistory, hstep⟩ := afterPrime_step t block
        exact (hnext _ _ x h).of_step hcontext hhistory hstep
      · rw [ite_eq_right hc] at h
        obtain ⟨hcontext, hhistory, hstep⟩ := afterCandidate_step t block
        exact (later_of_reaches_primeTest hnext attempts _ x h).of_step hcontext hhistory hstep

/-- The test of the primes asks only queries after its state. -/
theorem later_of_reaches_primesTest (accept : ℕ → Bool) (attempts : ℕ) :
    ∀ (count : ℕ) (found : List ℕ) (t : Transcript) (x : blake3.Query),
      (primesTest accept attempts count found t).Reaches x → Later t x
  | 0, _, _, x, h => absurd h (not_reaches_pure _ _)
  | count + 1, found, t, x, h => by
    refine later_of_reaches_primeTest (fun c t' y hy => ?_) attempts t x h
    by_cases hc : accept c = true
    · rw [ite_eq_left hc] at hy
      exact later_of_reaches_primesTest accept attempts count _ t' y hy
    · rw [ite_eq_right hc] at hy
      exact absurd hy (not_reaches_pure _ _)

/-- A query after a state that comes after `t` by some steps is not the first query of `t`. -/
theorem Later.ne_first {t t' : Transcript} {step : List Transcript.Entry} {x : blake3.Query}
    (ht : t.Valid)
    (hhistory : t'.history = t.history ++ step) (hstep : ∀ e ∈ step, e.payload.length = 8)
    (hne : step ≠ []) (h : Later t' x) : x ≠ ⟨.transcript, t.sampleQuery 8⟩ := by
  obtain ⟨more, hmore, rfl⟩ := h
  intro heq
  have hquery : (⟨t'.context, t'.history ++ more⟩ : Transcript).sampleQuery 8
      = t.sampleQuery 8 := eq_of_heq (Sigma.mk.inj heq).2
  have hvalid : (⟨t'.context, t'.history ++ more⟩ : Transcript).Valid :=
    valid_of_steps (valid_of_steps ht hhistory hstep) rfl hmore
  have hstate := (Transcript.sampleQuery_inj hvalid ht (by norm_num) (by norm_num) hquery).1
  have hlength := congrArg (fun s : Transcript => s.history.length) hstate
  simp only [hhistory, List.length_append] at hlength
  have hpos := List.length_pos_iff.mpr hne
  omega

/-! ## The chance of the test -/

/-- Answers that make the verifier try another candidate. -/
def retry (earlier : List ℕ) : Set Block :=
  {b | ¬ (!earlier.contains (candidateOfBlock b) && Bitz.isPrime (candidateOfBlock b)) = true}

open Classical in
/-- Charge a retry only when the verifier takes that branch. The recurrence
allows either a bound on the number of attempts or a constant derived from
the probability of moving on to the next fingerprint. -/
theorem chance_primeTest_cost {earlier : List ℕ} {next : ℕ → Transcript → Blake3Comp Bool}
    (cost : ℕ → ℝ≥0∞)
    (step : ∀ i, 1 + (uniform Block).toOuterMeasure (retry earlier) * cost i ≤ cost (i + 1))
    {S : Set (Fin (2 ^ 64))} {n : ℕ} {δ : ℝ≥0∞} (hS : S.ncard ≤ n)
    (hreach : ∀ c t' x, (next c t').Reaches x → Later t' x)
    (hnext : ∀ (b : Block) (t' : Transcript), candidateOfBlock b ∉ earlier → t'.Valid →
      chance (next (candidateOfBlock b) t') [] ≤ if candidateFin b ∈ S then δ else 0) :
    ∀ (attempts : ℕ) (t : Transcript), t.Valid →
      chance (primeTest earlier next attempts t) []
        ≤ cost attempts * ((n : ℝ≥0∞) / (2 ^ 62 : ℕ) * δ)
  | 0, t, _ => by
    rw [primeTest, chance_pure]
    simp
  | attempts + 1, t, ht => by
    -- What follows the first sample does not ask for it again.
    have hfresh : ∀ (block : Block) (C : Blake3Comp Bool) (t' : Transcript)
        (step : List Transcript.Entry), t'.history = t.history ++ step →
        (∀ e ∈ step, e.payload.length = 8) → step ≠ [] → (∀ x, C.Reaches x → Later t' x) →
        chance C [⟨⟨.transcript, t.sampleQuery 8⟩, block⟩] = chance C [] := by
      intro block C t' step hhistory hstep hne hC
      refine chance_of_untouched C [] _ fun e he hreach => ?_
      rw [List.mem_singleton.mp he] at hreach
      exact (hC _ hreach).ne_first ht hhistory hstep hne rfl
    calc chance (primeTest earlier next (attempts + 1) t) []
        = ∑ block, uniform Block block
            * chance (if !earlier.contains (candidateOfBlock block)
                && Bitz.isPrime (candidateOfBlock block) then
              next (candidateOfBlock block) (afterPrime t block)
              else primeTest earlier next attempts (afterCandidate t block))
              [⟨⟨.transcript, t.sampleQuery 8⟩, block⟩] :=
          chance_query (spec := blake3) .transcript (t.sampleQuery 8) _ []
      _ ≤ ∑ block, ({b : Block | candidateFin b ∈ S}.indicator (uniform Block) block * δ
            + (retry earlier).indicator (uniform Block) block *
              (cost attempts * ((n : ℝ≥0∞) / (2 ^ 62 : ℕ) * δ))) := by
          refine Finset.sum_le_sum fun block _ => ?_
          by_cases hc : (!earlier.contains (candidateOfBlock block)
              && Bitz.isPrime (candidateOfBlock block)) = true
          · obtain ⟨-, hhistory, hstep⟩ := afterPrime_step t block
            rw [ite_eq_left hc, hfresh block _ _ _ hhistory hstep (by simp)
              (fun x hx => hreach _ _ x hx)]
            have hnew : candidateOfBlock block ∉ earlier := by
              rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
              intro hmem
              rw [List.contains_iff_mem.mpr hmem] at hc
              exact absurd hc.1 (by simp)
            refine le_trans ?_ le_self_add
            refine (mul_le_mul_right (hnext block _ hnew
              (valid_of_steps ht hhistory hstep)) _).trans_eq ?_
            by_cases hin : candidateFin block ∈ S
            · rw [ite_eq_left hin, Set.indicator_of_mem
                (show block ∈ {b : Block | candidateFin b ∈ S} from hin)]
            · rw [ite_eq_right hin, Set.indicator_of_notMem
                (show block ∉ {b : Block | candidateFin b ∈ S} from hin), mul_zero, zero_mul]
          · obtain ⟨-, hhistory, hstep⟩ := afterCandidate_step t block
            rw [ite_eq_right hc, hfresh block _ _ _ hhistory hstep (by simp)
              (later_of_reaches_primeTest hreach attempts _)]
            refine le_trans ?_ le_add_self
            rw [Set.indicator_of_mem (show block ∈ retry earlier from hc)]
            exact mul_le_mul_right (chance_primeTest_cost cost step hS hreach hnext attempts _
              (valid_of_steps ht hhistory hstep)) _
      _ = (uniform Block).toOuterMeasure {b | candidateFin b ∈ S} * δ
            + (uniform Block).toOuterMeasure (retry earlier) *
              (cost attempts * ((n : ℝ≥0∞) / (2 ^ 62 : ℕ) * δ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
      _ ≤ (1 + (uniform Block).toOuterMeasure (retry earlier) * cost attempts) *
            ((n : ℝ≥0∞) / (2 ^ 62 : ℕ) * δ) := by
          rw [add_mul, one_mul, mul_assoc]
          exact add_le_add_left (mul_le_mul_left (uniform_candidate_le hS) _) _
      _ ≤ _ := mul_le_mul_left (step attempts) _

open Classical in
/-- **The chance of one prime.** Suppose that `next` asks only queries after its state, and
that for a candidate that is none of `earlier` it passes with probability at most `δ` if the
candidate is in a set `S` of at most `n` integers of 64 bits, and never if it is not. Then
against fresh answers the test of one prime passes with probability at most
`attempts * (n / 2 ^ 62) * δ`: each of the candidates is in `S` with probability at most
`n / 2 ^ 62`. -/
theorem chance_primeTest_le {earlier : List ℕ} {next : ℕ → Transcript → Blake3Comp Bool}
    {S : Set (Fin (2 ^ 64))} {n : ℕ} {δ : ℝ≥0∞} (hS : S.ncard ≤ n)
    (hreach : ∀ c t' x, (next c t').Reaches x → Later t' x)
    (hnext : ∀ (b : Block) (t' : Transcript), candidateOfBlock b ∉ earlier → t'.Valid →
      chance (next (candidateOfBlock b) t') [] ≤ if candidateFin b ∈ S then δ else 0) :
    ∀ (attempts : ℕ) (t : Transcript), t.Valid →
      chance (primeTest earlier next attempts t) []
        ≤ attempts * ((n : ℝ≥0∞) / (2 ^ 62 : ℕ) * δ) := by
  refine chance_primeTest_cost (fun i => i) (fun i => ?_) hS hreach hnext
  have h : (uniform Block).toOuterMeasure (retry earlier) ≤ 1 :=
    (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le
  simp only [Nat.cast_add, Nat.cast_one]
  rw [add_comm]
  exact add_le_add_left ((mul_le_mul_left h _).trans_eq (one_mul _)) _

/-- **The bound on the chance of the primes**: for each prime, the number of its candidates
times `n / 2 ^ 62`, where `n` counts the accepted integers that are left, one fewer for each
prime. -/
noncomputable def primesBound (attempts : ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 1
  | count + 1, n =>
    attempts * ((n : ℝ≥0∞) / (2 ^ 62 : ℕ) * primesBound attempts count (n - 1))

/-- **The chance of the primes.** If at most `n` integers of 64 bits are accepted and none of
`found`, then against fresh answers the test of `count` primes passes with probability at most
`primesBound attempts count n`: the primes are different, so each one that is accepted leaves
one accepted integer fewer for the next. -/
theorem chance_primesTest_le (accept : ℕ → Bool) (attempts : ℕ) :
    ∀ (count : ℕ) (found : List ℕ) (n : ℕ) (t : Transcript), t.Valid →
      {p : Fin (2 ^ 64) | accept p.val = true ∧ p.val ∉ found}.ncard ≤ n →
      chance (primesTest accept attempts count found t) [] ≤ primesBound attempts count n
  | 0, _, _, _, _, _ => by
    rw [primesTest, chance_pure]
    simp [primesBound]
  | count + 1, found, n, t, ht, hn => by
    refine chance_primeTest_le (S := {p : Fin (2 ^ 64) | accept p.val = true ∧ p.val ∉ found})
      hn (fun c t' y hy => ?_) (fun b t' hnew ht' => ?_) attempts t ht
    · by_cases hc : accept c = true
      · rw [ite_eq_left hc] at hy
        exact later_of_reaches_primesTest accept attempts count _ t' y hy
      · rw [ite_eq_right hc] at hy
        exact absurd hy (not_reaches_pure _ _)
    · by_cases hc : accept (candidateOfBlock b) = true
      · have hin : candidateFin b ∈ {p : Fin (2 ^ 64) | accept p.val = true ∧ p.val ∉ found} :=
          ⟨hc, hnew⟩
        rw [ite_eq_left hc, ite_eq_left hin]
        refine chance_primesTest_le accept attempts count _ (n - 1) t' ht' ?_
        refine (Set.ncard_le_ncard (t := {p : Fin (2 ^ 64) | accept p.val = true
          ∧ p.val ∉ found} \ {candidateFin b}) fun p hp => ?_).trans ?_
        · refine ⟨⟨hp.1, fun hmem => hp.2 (List.mem_append_left _ hmem)⟩, fun heq => ?_⟩
          exact hp.2 (List.mem_append_right _ (List.mem_singleton.mpr (congrArg Fin.val heq)))
        · rw [Set.ncard_sdiff_singleton_of_mem hin]
          exact Nat.sub_le_sub_right hn 1
      · rw [ite_eq_right hc, chance_pure]
        simp

/-! ## The primes in their set -/

/-- A state that the primes can start from: its history does not end with a step of 8 bytes. The
state of the verifier before the primes ends with the quotient of the bridge, of 3 bytes. -/
def StartsPrimes (t : Transcript) : Prop :=
  ∀ e, t.history.getLast? = some e → e.payload.length ≠ 8

/-- **A query is after one state that the primes start from.** Two valid states that the primes
can start from, with a query after both, are the same state. -/
theorem eq_of_later {t t' : Transcript} {x : blake3.Query} (ht : t.Valid) (ht' : t'.Valid)
    (hstart : StartsPrimes t) (hstart' : StartsPrimes t') (h : Later t x) (h' : Later t' x) :
    t = t' := by
  obtain ⟨more, hmore, rfl⟩ := h
  obtain ⟨more', hmore', hx⟩ := h'
  have hquery : (⟨t.context, t.history ++ more⟩ : Transcript).sampleQuery 8
      = (⟨t'.context, t'.history ++ more'⟩ : Transcript).sampleQuery 8 :=
    eq_of_heq (Sigma.mk.inj hx).2
  have hstate := (Transcript.sampleQuery_inj (valid_of_steps ht rfl hmore)
    (valid_of_steps ht' rfl hmore') (by norm_num) (by norm_num) hquery).1
  rw [Transcript.mk.injEq] at hstate
  obtain ⟨hcontext, happend⟩ := hstate
  exact transcript_eq hcontext (eq_of_append_eq_append
    (P := fun e : Transcript.Entry => e.payload.length = 8) happend hmore hmore'
    (fun e he => hstart e he) (fun e he => hstart' e he))

/-- **The three primes are all accepted.** For some valid state `t` that the primes can start
from, the log has the answers to the queries that sample three primes from `t` as the verifier
does, each within `attempts` candidates, and `accept before t` holds of each prime, where
`before` is the log before the first of its entries that is a query after `t`. The functions
`O` are any that give the answers of the log. -/
def PrimesHit (accept : blake3.Log → Transcript → ℕ → Bool) (attempts : ℕ)
    (log : blake3.Log) : Prop :=
  ∃ (t : Transcript) (O : blake3.Tables) (after : blake3.Log)
    (e : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
    t.Valid ∧ StartsPrimes t ∧ log = after ++ e :: before ∧ Later t e.1
      ∧ (∀ e' ∈ before, ¬Later t e'.1)
      ∧ (∀ e' ∈ log, O e'.1.1 e'.1.2 = e'.2)
      ∧ (∀ x ∈ (primesTest (accept before t) attempts 3 [] t).queries O, x ∈ log.keys)
      ∧ (primesTest (accept before t) attempts 3 [] t).runTables O = true

open Classical in
/-- The primes that a query touches first: the state that the primes can start from which the
query is after, if the log has no query after that state yet, with the log. There is at most
one such state. -/
noncomputable def primesStarts (log : blake3.Log) (x : blake3.Query) :
    List (blake3.Log × Transcript) :=
  if h : ∃ t : Transcript, t.Valid ∧ StartsPrimes t ∧ Later t x ∧ ∀ e ∈ log, ¬Later t e.1
  then [(log, Classical.choose h)] else []

/-- The first query after a state that is asked starts the primes of that state. -/
theorem mem_primesStarts {log : blake3.Log} {x : blake3.Query} {t : Transcript} (ht : t.Valid)
    (hstart : StartsPrimes t) (hx : Later t x) (hlog : ∀ e ∈ log, ¬Later t e.1) :
    (log, t) ∈ primesStarts log x := by
  have hex : ∃ t' : Transcript, t'.Valid ∧ StartsPrimes t' ∧ Later t' x
      ∧ ∀ e ∈ log, ¬Later t' e.1 := ⟨t, ht, hstart, hx, hlog⟩
  have hchoose : Classical.choose hex = t := by
    obtain ⟨ht', hstart', hx', -⟩ := Classical.choose_spec hex
    exact eq_of_later ht' ht hstart' hstart hx' hx
  unfold primesStarts
  split
  · exact List.mem_singleton.mpr (by rw [← hchoose])
  · next h => exact absurd hex h

/-- Turn any bound on three consecutive samples into a charge on the first
query to touch their run. -/
theorem primesHit_charged_of_chance {accept : blake3.Log → Transcript → ℕ → Bool}
    {attempts : ℕ} {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before t x, t.Valid → Later t x →
      chance (primesTest (accept before t) attempts 3 [] t) [] ≤ c before x) :
    Charged (PrimesHit accept attempts) c := by
  refine (tests_charged
    (fun p : blake3.Log × Transcript => primesTest (accept p.1 p.2) attempts 3 [] p.2)
    primesStarts (Excl := fun _ => False) (c := c) (fun _ _ h => h) ?_).mono ?_
    fun _ _ _ _ => le_rfl
  · intro log x _ _ _
    unfold primesStarts
    split
    · next h =>
      obtain ⟨ht, -, hlater, huntouched⟩ := Classical.choose_spec h
      have hchance := chance_of_untouched
        (primesTest (accept log (Classical.choose h)) attempts 3 [] (Classical.choose h)) [] log
        fun e he hreach =>
          huntouched e he (later_of_reaches_primesTest _ _ _ _ _ _ hreach)
      rw [List.nil_append] at hchance
      rw [List.map_singleton, List.sum_singleton, hchance]
      exact hc log _ x ht hlater
    · exact zero_le
  · rintro log ⟨t, O, after, e, before, ht, hstart, hlog, hx, hbefore, hagrees, hqueries, hacc⟩
    refine ⟨not_false, (before, t), ?_, ?_⟩
    · rw [hlog]
      exact mem_startedBy_append _ after e before (mem_primesStarts ht hstart hx hbefore)
    · change chance (primesTest (accept before t) attempts 3 [] t) log = 1
      rw [chance_of_agrees _ O hagrees hqueries, hacc]
      rfl

/-- **The three primes in their set, as a charge for each query.** Suppose that, for each log
and state, `accept` holds of at most four integers of 64 bits. Take a charge that is at least
`primesBound attempts 3 4` for a query after a state for which some integer is accepted. Then
the event that three primes are all accepted has that charge. -/
theorem primesHit_charged {accept : blake3.Log → Transcript → ℕ → Bool} {attempts : ℕ}
    (haccept : ∀ before t, {p : Fin (2 ^ 64) | accept before t p.val = true}.ncard ≤ 4)
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before t x, Later t x → (∃ p, accept before t p = true) →
      primesBound attempts 3 4 ≤ c before x) :
    Charged (PrimesHit accept attempts) c := by
  refine primesHit_charged_of_chance fun log t x ht hlater => ?_
  by_cases hset : ∃ p, accept log t p = true
  · refine (chance_primesTest_le _ attempts 3 [] 4 _ ht ?_).trans (hc log _ x hlater hset)
    simpa using haccept log t
  · -- No integer is accepted, so the test passes with probability 0.
    have hnone : {p : Fin (2 ^ 64) | accept log t p.val = true
        ∧ p.val ∉ ([] : List ℕ)}.ncard ≤ 0 := by
      have hempty : {p : Fin (2 ^ 64) | accept log t p.val = true
          ∧ p.val ∉ ([] : List ℕ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => hset ⟨p.val, hp.1⟩
      rw [hempty, Set.ncard_empty]
    refine (chance_primesTest_le _ attempts 3 [] 0 _ ht hnone).trans ?_
    simp [primesBound]

/-! ## The class of the primes -/

/-- **The bound for three primes of the verifier is the term of the primes**: with
`Bitz.primeAttempts` candidates for each and four accepted integers, `primesBound` is the error
of `Term.primes`. -/
theorem primesBound_eq : primesBound Bitz.primeAttempts 3 4 = bound Term.primes.error := by
  have herror : Term.primes.error
      = (Bitz.primeAttempts : ℚ≥0) * (((4 : ℕ) : ℚ≥0) / ((2 ^ 62 : ℕ) : ℚ≥0)
        * ((Bitz.primeAttempts : ℚ≥0) * (((3 : ℕ) : ℚ≥0) / ((2 ^ 62 : ℕ) : ℚ≥0)
          * ((Bitz.primeAttempts : ℚ≥0) * (((2 : ℕ) : ℚ≥0) / ((2 ^ 62 : ℕ) : ℚ≥0)))))) := by
    norm_num [Term.error, Term.primes, Bitz.primeAttempts]
  rw [herror]
  simp only [bound_mul, bound_natCast, bound_div_natCast _ (by norm_num : (2 ^ 62 : ℕ) ≠ 0)]
  simp [primesBound]

/-- **The class of the three primes**: the answers that give three primes of the verifier that
are all accepted, for a set of accepted integers that `accept` gives from the log before the
primes are touched and the state that they are sampled from. Its term is `Term.primes`. -/
def primesWay (accept : blake3.Log → Transcript → ℕ → Bool) : Way :=
  ⟨PrimesHit accept Bitz.primeAttempts, Term.primes⟩

/-- **The class of the three primes charges the queries of one stage.** Suppose that at most
four integers of 64 bits are accepted, for each log and state, and none unless the state has
the context `k`, which is not a context of the proofs of work. Then the class charges a query
of the stage with that context `Term.primes`, and any other query nothing. -/
theorem primesWay_stage {accept : blake3.Log → Transcript → ℕ → Bool}
    (haccept : ∀ before t, {p : Fin (2 ^ 64) | accept before t p.val = true}.ncard ≤ 4)
    {k : Context} (hwork : k ≠ .openingWork) (hcircuit : k ≠ .circuitWork)
    (hstage : ∀ before t p, accept before t p = true → t.context = k) :
    (primesWay accept).OfStage k := by
  refine primesHit_charged haccept fun before t x hlater ⟨p, hp⟩ => ?_
  have hk : t.context = k := hstage before t p hp
  obtain ⟨more, -, rfl⟩ := hlater
  have hstageOf := stageOf_sampleQuery (s := ⟨t.context, t.history ++ more⟩)
    (hk ▸ hwork) (hk ▸ hcircuit) before 8
  rw [stageCharge_of_stageOf (hstageOf.trans (congrArg some hk)), primesBound_eq]
  exact le_rfl

end PQZcash.Hinoki.Composition.BitzTie

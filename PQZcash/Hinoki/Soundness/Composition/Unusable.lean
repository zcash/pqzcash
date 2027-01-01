module

public import PQZcash.Hinoki.Soundness.Composition.Touched

@[expose] public section

/-!
# Samples in a row that will not do

Where the verifier needs a value of a kind, it samples, and samples again if the bytes will not
do. A sample is absorbed, so the query of the next sample is fixed by the answer to the one
before it. The model gives such a loop a limit, and refuses when the limit is met: when that
many samples in a row will not do. This file bounds the chance of that.

* `unusableTest bad len hlen n t` is the loop as a test: from the state `t`, sample `len` bytes
  at a time, and go on while the bytes will not do, which `bad` says of the state and the
  bytes. It passes if `n` samples in a row will not do.
* `StartsRun bad len s`: the state `s` is not one that a sample which will not do leaves. A
  loop of the verifier starts at such a state: after an absorbed message, or after a sample
  that would do. So a query is a sample of one loop at most (`eq_of_inRun`), though an
  adversary may ask the queries of a loop in any order.
* `chance_unusableTest_le`: against fresh answers the test passes with probability at most
  `p ^ n`, if a sample will not do with probability at most `p`.
* `UnusableRun bad len hlen n log`: the log has the answers to `n` samples in a row, from a
  valid state that starts a run, none of which will do. `unusableRun_prob_le`: a computation
  ends with such a log with probability at most `p ^ n` for each of its queries.

## What is proved

The bound, for every `bad`, every length of a sample up to 64 bytes and every computation with
a budget. The bound has no term for a later sample that is asked before an earlier one: the
test is started by the first of its queries that is asked, whichever that is, and then the log
has none of its answers. That a loop of the verifier is such a test, and the chance `p` of a
loop, are not proved here.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## The state after a sample -/

/-- The transcript after a sample whose output is `output`. -/
def withSampled (t : Transcript) (output : List UInt8) : Transcript :=
  ⟨t.context, t.history ++ [.sampled output]⟩

/-- The state that a sample of `len` bytes leaves is `withSampled` of the first `len` bytes of
the answer to its query. -/
theorem sample_snd_eq_withSampled (O : blake3.Tables) (t : Transcript) (len : ℕ)
    (hlen : len ≤ 64) :
    ((t.sample len hlen).runTables O).2
      = withSampled t (firstBytes len hlen (O .transcript (t.sampleQuery len))).toList := rfl

/-- A sample of `len` bytes gives the first `len` bytes of the answer to its query, and leaves
`withSampled` of them. -/
theorem sample_eq_withSampled (O : blake3.Tables) (t : Transcript) (len : ℕ) (hlen : len ≤ 64) :
    (t.sample len hlen).runTables O
      = (firstBytes len hlen (O .transcript (t.sampleQuery len)),
        withSampled t (firstBytes len hlen (O .transcript (t.sampleQuery len))).toList) := rfl

/-- A sample of fewer than `2 ^ 64` bytes keeps a transcript valid. -/
theorem valid_withSampled {t : Transcript} (ht : t.Valid) {output : List UInt8}
    (hshort : output.length < 2 ^ 64) : (withSampled t output).Valid := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · rw [List.mem_singleton.mp he]
    exact hshort

/-- The state after a sample fixes the state before it and the output. -/
theorem withSampled_inj {t t' : Transcript} {output output' : List UInt8}
    (h : withSampled t output = withSampled t' output') : t = t' ∧ output = output' := by
  obtain ⟨context, history⟩ := t
  obtain ⟨context', history'⟩ := t'
  simp only [withSampled, Transcript.mk.injEq] at h
  obtain ⟨hhistory, hlast⟩ := List.append_inj' h.2 rfl
  simp only [List.cons.injEq, Transcript.Entry.sampled.injEq, and_true] at hlast
  exact ⟨by rw [h.1, hhistory], hlast⟩

/-! ## The states of a run -/

/-- `AfterUnusable bad len s k t`: the state `t` is the state `s` after `k` samples of `len`
bytes, each of which will not do at the state that it is sampled from. -/
inductive AfterUnusable (bad : Transcript → List UInt8 → Bool) (len : ℕ) (s : Transcript) :
    ℕ → Transcript → Prop
  /-- No sample yet. -/
  | start : AfterUnusable bad len s 0 s
  /-- One more sample that will not do. -/
  | next {k : ℕ} {t : Transcript} (output : List UInt8) :
      AfterUnusable bad len s k t → output.length = len → bad t output = true →
      AfterUnusable bad len s (k + 1) (withSampled t output)

/-- The states of a run from a valid state are valid. -/
theorem AfterUnusable.valid {bad : Transcript → List UInt8 → Bool} {len : ℕ} (hlen : len ≤ 64)
    {s t : Transcript} {k : ℕ} (h : AfterUnusable bad len s k t) (hs : s.Valid) : t.Valid := by
  induction h with
  | start => exact hs
  | next output _ hlength _ ih => exact valid_withSampled ih (by omega)

/-- The state after `k` samples has `k` more steps. -/
theorem AfterUnusable.length_history {bad : Transcript → List UInt8 → Bool} {len : ℕ}
    {s t : Transcript} {k : ℕ} (h : AfterUnusable bad len s k t) :
    t.history.length = s.history.length + k := by
  induction h with
  | start => rfl
  | next output _ _ _ ih =>
    change (_ ++ [_]).length = _
    rw [List.length_append, ih]
    rfl

/-- **A state that starts a run**: it is not the state that a sample which will not do leaves.
The verifier starts a loop at such a state: after an absorbed message, or after a sample that
would do. -/
def StartsRun (bad : Transcript → List UInt8 → Bool) (len : ℕ) (s : Transcript) : Prop :=
  ∀ t output, output.length = len → bad t output = true → s ≠ withSampled t output

/-- A state whose history does not end with a sample starts a run. -/
theorem startsRun_of_getLast? {bad : Transcript → List UInt8 → Bool} {len : ℕ} {s : Transcript}
    (h : ∀ output, s.history.getLast? ≠ some (.sampled output)) : StartsRun bad len s := by
  rintro t output - - rfl
  exact h output (by simp [withSampled])

/-- A state after a sample that would do starts a run. -/
theorem startsRun_withSampled {bad : Transcript → List UInt8 → Bool} {len : ℕ} {t : Transcript}
    {output : List UInt8} (h : bad t output = false) :
    StartsRun bad len (withSampled t output) := by
  intro t' output' _ hbad heq
  obtain ⟨rfl, rfl⟩ := withSampled_inj heq
  rw [h] at hbad
  exact absurd hbad (by decide)

/-- **A state is in the run of one start.** Two states that start a run and reach the same
state by samples that will not do are the same. -/
theorem AfterUnusable.start_eq {bad : Transcript → List UInt8 → Bool} {len : ℕ}
    {s s' t t' : Transcript} {k k' : ℕ} (h : AfterUnusable bad len s k t)
    (h' : AfterUnusable bad len s' k' t') (heq : t = t') (hs : StartsRun bad len s)
    (hs' : StartsRun bad len s') : s = s' := by
  induction h generalizing k' t' with
  | start =>
    cases h' with
    | start => exact heq
    | next output _ hlength hbad => exact absurd heq (hs _ output hlength hbad)
  | next output _ hlength hbad ih =>
    cases h' with
    | start => exact absurd heq.symm (hs' _ output hlength hbad)
    | next output' hrest _ _ => exact ih hrest (withSampled_inj heq).1

/-! ## The test -/

/-- **The test of a run of samples that will not do**: from the state `t`, sample `len` bytes,
and go on from the state that the sample leaves if the bytes will not do there. The test passes
if `n` samples in a row will not do, and fails at the first that will. -/
def unusableTest (bad : Transcript → List UInt8 → Bool) (len : ℕ) (hlen : len ≤ 64) :
    ℕ → Transcript → Blake3Comp Bool
  | 0, _ => .pure true
  | n + 1, t =>
    .query .transcript (t.sampleQuery len) fun block =>
      if bad t (firstBytes len hlen block).toList then
        unusableTest bad len hlen n (withSampled t (firstBytes len hlen block).toList)
      else .pure false

/-- Against fixed functions, the test of one more sample: the sample will not do, and the test
of the others passes from the state that it leaves. -/
theorem runTables_unusableTest_succ (O : blake3.Tables) (bad : Transcript → List UInt8 → Bool)
    (len : ℕ) (hlen : len ≤ 64) (n : ℕ) (t : Transcript) :
    (unusableTest bad len hlen (n + 1) t).runTables O
      = (bad t (firstBytes len hlen (O .transcript (t.sampleQuery len))).toList
        && (unusableTest bad len hlen n ((t.sample len hlen).runTables O).2).runTables O) := by
  rw [sample_snd_eq_withSampled]
  change (if bad t (firstBytes len hlen (O .transcript (t.sampleQuery len))).toList then _
    else MultiOracleComp.pure false : Blake3Comp Bool).runTables O = _
  split
  · next h => rw [h, Bool.true_and]
  · next h =>
    rw [Bool.not_eq_true] at h
    rw [h, Bool.false_and]
    rfl

/-- Against fixed functions, the test of one more sample asks the sample, and then, if the
sample will not do, what the test of the others asks from the state that it leaves. -/
theorem queries_unusableTest_succ (O : blake3.Tables) (bad : Transcript → List UInt8 → Bool)
    (len : ℕ) (hlen : len ≤ 64) (n : ℕ) (t : Transcript) :
    (unusableTest bad len hlen (n + 1) t).queries O
      = ⟨.transcript, t.sampleQuery len⟩
        :: if bad t (firstBytes len hlen (O .transcript (t.sampleQuery len))).toList then
          (unusableTest bad len hlen n ((t.sample len hlen).runTables O).2).queries O
        else [] := by
  rw [sample_snd_eq_withSampled]
  change _ :: (if bad t (firstBytes len hlen (O .transcript (t.sampleQuery len))).toList then _
    else MultiOracleComp.pure false : Blake3Comp Bool).queries O = _
  split <;> rfl

/-- `x` is a query of a run of `n` samples from the state `s`: it samples `len` bytes from `s`
after fewer than `n` samples that would not do. -/
def InRun (bad : Transcript → List UInt8 → Bool) (len n : ℕ) (s : Transcript)
    (x : blake3.Query) : Prop :=
  ∃ k t, k < n ∧ AfterUnusable bad len s k t ∧ x = ⟨.transcript, t.sampleQuery len⟩

/-- A query that the test can make, from a state of a run, is a query of the run. -/
theorem inRun_of_reaches {bad : Transcript → List UInt8 → Bool} {len : ℕ} {hlen : len ≤ 64}
    {n k : ℕ} {s t : Transcript} (ht : AfterUnusable bad len s k t) {x : blake3.Query}
    (h : (unusableTest bad len hlen n t).Reaches x) : InRun bad len (k + n) s x := by
  induction n generalizing k t with
  | zero => exact absurd h (not_reaches_pure _ _)
  | succ n ih =>
    rcases reaches_query_iff.mp h with rfl | ⟨block, h⟩
    · exact ⟨k, t, by omega, ht, rfl⟩
    · by_cases hbad : bad t (firstBytes len hlen block).toList = true
      · simp only [hbad, ↓reduceIte] at h
        have hnext := ih (ht.next _ Vector.length_toList hbad) h
        rwa [Nat.add_assoc, Nat.add_comm 1 n] at hnext
      · simp only [hbad] at h
        exact absurd h (not_reaches_pure _ _)

/-- **A query is in the run of one state.** Two valid states that start a run, and whose runs
have a query in common, are the same state. -/
theorem eq_of_inRun {bad : Transcript → List UInt8 → Bool} {len : ℕ} (hlen : len ≤ 64)
    {n n' : ℕ} {s s' : Transcript} {x : blake3.Query} (hs : s.Valid) (hs' : s'.Valid)
    (hstart : StartsRun bad len s) (hstart' : StartsRun bad len s') (h : InRun bad len n s x)
    (h' : InRun bad len n' s' x) : s = s' := by
  obtain ⟨k, t, -, ht, rfl⟩ := h
  obtain ⟨k', t', -, ht', hx⟩ := h'
  have hstate := (Transcript.sampleQuery_inj (ht.valid hlen hs) (ht'.valid hlen hs')
    (by omega) (by omega) (eq_of_heq (Sigma.mk.inj hx).2)).1
  exact ht.start_eq ht' hstate hstart hstart'

/-! ## The chance of a run -/

/-- **The chance of a run.** Against fresh answers and from a valid state, `n` samples in a row
will not do with probability at most `p ^ n`, if a uniform answer gives bytes that will not do
with probability at most `p`, at every state. -/
theorem chance_unusableTest_le {bad : Transcript → List UInt8 → Bool} {len : ℕ}
    (hlen : len ≤ 64) {p : ℝ≥0∞}
    (hp : ∀ t : Transcript, (uniform Block).toOuterMeasure
      {block | bad t (firstBytes len hlen block).toList = true} ≤ p)
    (n : ℕ) {t : Transcript} (ht : t.Valid) :
    chance (unusableTest bad len hlen n t) [] ≤ p ^ n := by
  induction n generalizing t with
  | zero =>
    rw [show unusableTest bad len hlen 0 t = .pure true from rfl, chance_pure, pow_zero]
    simp
  | succ n ih =>
    -- What follows a sample does not ask it again: its states have more steps.
    have hfresh : ∀ block : Block,
        chance (unusableTest bad len hlen n (withSampled t (firstBytes len hlen block).toList))
            [⟨⟨.transcript, t.sampleQuery len⟩, block⟩]
          = chance (unusableTest bad len hlen n
            (withSampled t (firstBytes len hlen block).toList)) [] := by
      intro block
      refine chance_of_untouched _ [] _ fun e he hreach => ?_
      rw [List.mem_singleton.mp he] at hreach
      obtain ⟨k, u, -, hu, hx⟩ := inRun_of_reaches AfterUnusable.start hreach
      have hvalid : (withSampled t (firstBytes len hlen block).toList).Valid :=
        valid_withSampled ht (by rw [Vector.length_toList]; omega)
      have hstate := (Transcript.sampleQuery_inj ht (hu.valid hlen hvalid) (by omega)
        (by omega) (eq_of_heq (Sigma.mk.inj hx).2)).1
      have hlength := hu.length_history
      rw [← hstate] at hlength
      simp only [withSampled, List.length_append, List.length_singleton] at hlength
      omega
    calc chance (unusableTest bad len hlen (n + 1) t) []
        = ∑ block, uniform Block block
            * chance (if bad t (firstBytes len hlen block).toList then
                unusableTest bad len hlen n (withSampled t (firstBytes len hlen block).toList)
              else .pure false) [⟨⟨.transcript, t.sampleQuery len⟩, block⟩] :=
          chance_query (spec := blake3) .transcript (t.sampleQuery len) _ []
      _ ≤ ∑ block, {b : Block | bad t (firstBytes len hlen b).toList = true}.indicator
            (uniform Block) block * p ^ n := by
          refine Finset.sum_le_sum fun block _ => ?_
          by_cases hbad : bad t (firstBytes len hlen block).toList = true
          · rw [Set.indicator_of_mem
              (show block ∈ {b : Block | bad t (firstBytes len hlen b).toList = true} from hbad)]
            simp only [hbad, ↓reduceIte]
            rw [hfresh]
            gcongr
            exact ih (valid_withSampled ht (by rw [Vector.length_toList]; omega))
          · rw [Set.indicator_of_notMem
              (show block ∉ {b : Block | bad t (firstBytes len hlen b).toList = true} from hbad)]
            simp only [hbad, chance_pure, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul,
              le_refl]
      _ = (uniform Block).toOuterMeasure
            {block | bad t (firstBytes len hlen block).toList = true} * p ^ n := by
          rw [PMF.toOuterMeasure_apply_fintype, Finset.sum_mul]
      _ ≤ p * p ^ n := by
          gcongr
          exact hp t
      _ = p ^ (n + 1) := (pow_succ' p n).symm

/-! ## A run in a log -/

/-- **A run of samples that will not do, against fixed functions and among some queries**: from
a valid state that starts a run, `n` samples in a row will not do, and their queries are among
`asked`. -/
def UnusableAmong (bad : Transcript → List UInt8 → Bool) (len : ℕ) (hlen : len ≤ 64) (n : ℕ) :
    blake3.Tables → List blake3.Query → Prop :=
  PassedAmong (unusableTest bad len hlen n) fun s => s.Valid ∧ StartsRun bad len s

/-- **A run of samples that will not do, in a log**: the log has the answers to `n` samples in
a row from a valid state that starts a run, and none of them will do. -/
def UnusableRun (bad : Transcript → List UInt8 → Bool) (len : ℕ) (hlen : len ≤ 64) (n : ℕ) :
    blake3.Log → Prop :=
  Passed (unusableTest bad len hlen n) fun s => s.Valid ∧ StartsRun bad len s

/-- **The chance of a run of samples that will not do.** If a uniform answer gives bytes that
will not do with probability at most `p`, at every state, a computation ends with `n` such
samples in a row in its log with probability at most `p ^ n` for each of its queries. -/
theorem unusableRun_prob_le {α : Type} {bad : Transcript → List UInt8 → Bool} {len : ℕ}
    (hlen : len ≤ 64) {p : ℝ≥0∞}
    (hp : ∀ t : Transcript, (uniform Block).toOuterMeasure
      {block | bad t (firstBytes len hlen block).toList = true} ≤ p)
    (n : ℕ) {A : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | UnusableRun bad len hlen n y.2}
      ≤ ((∑ i, q i : ℕ) : ℝ≥0∞) * p ^ n :=
  passed_prob_le (unusableTest bad len hlen n) (InRun bad len n)
    (fun s _ x hx => by
      have h := inRun_of_reaches (AfterUnusable.start (s := s)) hx
      rwa [Nat.zero_add] at h)
    (fun _ _ _ hs hs' h h' => eq_of_inRun hlen hs.1 hs'.1 hs.2 hs'.2 h h')
    (fun _ hs => chance_unusableTest_le hlen hp n hs.1) hq

end PQZcash.Hinoki.Composition

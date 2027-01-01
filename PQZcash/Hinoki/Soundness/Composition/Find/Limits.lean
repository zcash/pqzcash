module

public import PQZcash.Hinoki.Soundness.Composition.Find.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Limits.Soundness

@[expose] public section

/-!
# Whether a limit is met in a log, decided

`Limits.LimitMet key log` says that one of three tests passes in the log: for some functions
that give the answers of the log and some state, the log holds the queries of the test and it
passes (`Passed`). This file decides it.

* `passed_iff`: a test that starts with a sample from its state passes in a log exactly when it
  passes against the answers of the log, from one of the states that the log samples from.
* Whether a state starts a run of samples that will not do (`StartsRun`) is decided by its
  last step (`startsRun_iff`).
* `Limits.LimitMet.decidable` is the decision of `LimitMet key log`, and `limitMetTest key log`
  the same as a `Bool` (`limitMetTest_iff`).

The decision goes through every state that the log samples from, for each of the tests.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-! ## A test that passes in a log -/

/-- **A test that passes in a log, as a search.** Suppose that a test which asks a query asks
for a sample from its state, which is valid. Then a test of the family passes in a log exactly
when the answers of the log give themselves and a test passes against them, among the queries
of the log, from one of the states that the log samples from. -/
theorem passed_iff {C : Transcript → Blake3Comp Bool} {Ok : Transcript → Prop}
    {log : blake3.Log}
    (hfirst : ∀ O s, Ok s → (C s).queries O ≠ [] → ∃ len, len < 2 ^ 64 ∧ s.Valid
      ∧ (⟨.transcript, s.sampleQuery len⟩ : blake3.Query) ∈ (C s).queries O) :
    Passed C Ok log ↔ Agrees (answersOf log) log
      ∧ ∃ s ∈ sampledStates log, Ok s ∧ (C s).queries (answersOf log) ≠ []
        ∧ (∀ x ∈ (C s).queries (answersOf log), x ∈ log.keys)
        ∧ (C s).runTables (answersOf log) = true := by
  constructor
  · rintro ⟨O, hO, s, hok, hne, hq, hrun⟩
    obtain ⟨hsameRun, hsame⟩ := run_answersOf (C s) hO hq
    obtain ⟨len, hlen, hs, hmem⟩ := hfirst O s hok hne
    exact ⟨agrees_answersOf hO, s, mem_sampledStates hs hlen (hq _ hmem), hok,
      by rw [hsame]; exact hne, by rw [hsame]; exact hq, by rw [hsameRun]; exact hrun⟩
  · rintro ⟨hO, s, -, hok, hne, hq, hrun⟩
    exact ⟨answersOf log, hO, s, hok, hne, hq, hrun⟩

/-! ## Whether a state starts a run -/

/-- Whether a step is a sample of `len` bytes that will not do after the state `t`. -/
def isBadSample (bad : Transcript → List UInt8 → Bool) (len : ℕ) (t : Transcript) :
    Transcript.Entry → Bool
  | .sampled output => decide (output.length = len) && bad t output
  | .absorbed _ => false

/-- **A state starts a run exactly when its last step is not a sample that will not do** after
the state before it. -/
theorem startsRun_iff {bad : Transcript → List UInt8 → Bool} {len : ℕ} {s : Transcript} :
    StartsRun bad len s ↔ ¬∃ e, s.history.getLast? = some e
      ∧ isBadSample bad len ⟨s.context, s.history.dropLast⟩ e = true := by
  obtain ⟨context, history⟩ := s
  constructor
  · rintro h ⟨e, hlast, hbad⟩
    cases e with
    | absorbed message => exact absurd hbad Bool.false_ne_true
    | sampled output =>
      simp only [isBadSample, Bool.and_eq_true, decide_eq_true_eq] at hbad
      refine h ⟨context, history.dropLast⟩ output hbad.left hbad.right ?_
      exact congrArg (Transcript.mk context) (List.dropLast_append_getLast? _ hlast).symm
  · intro h t output hlen hbad heq
    obtain ⟨context', history'⟩ := t
    obtain ⟨rfl, rfl⟩ := Transcript.mk.inj heq
    refine h ⟨.sampled output, by simp, ?_⟩
    simp [isBadSample, hlen, hbad]

/-- Whether a state starts a run of samples that will not do is decided by its last step. -/
instance StartsRun.decidable (bad : Transcript → List UInt8 → Bool) (len : ℕ) (s : Transcript) :
    Decidable (StartsRun bad len s) :=
  decidable_of_iff _ startsRun_iff.symm

/-! ## The three limits -/

/-- The test of a run that asks a query asks for the sample of `len` bytes from its state. -/
theorem unusableTest_first {bad : Transcript → List UInt8 → Bool} {len : ℕ} {hlen : len ≤ 64}
    {n : ℕ} (O : blake3.Tables) (s : Transcript)
    (hne : (unusableTest bad len hlen n s).queries O ≠ []) :
    (⟨.transcript, s.sampleQuery len⟩ : blake3.Query)
      ∈ (unusableTest bad len hlen n s).queries O := by
  cases n with
  | zero => exact absurd rfl hne
  | succ n => exact List.mem_cons_self

/-- Whether a log has a run of samples that will not do is decided: the run is searched from
the states that the log samples from, against the answers of the log. -/
instance UnusableRun.decidable (bad : Transcript → List UInt8 → Bool) (len : ℕ) (hlen : len ≤ 64)
    (n : ℕ) (log : blake3.Log) : Decidable (UnusableRun bad len hlen n log) :=
  decidable_of_iff _ (passed_iff (C := unusableTest bad len hlen n)
    (Ok := fun s => s.Valid ∧ StartsRun bad len s) fun O s hok hne =>
      ⟨len, by omega, hok.left, unusableTest_first O s hne⟩).symm

/-- The test of the positions that asks a query asks for the sample of 16 bytes from its
state. -/
theorem shortTest_first {modulus count n : ℕ} (O : blake3.Tables) (s : Transcript)
    (hne : (Limits.shortTest modulus count n [] s).queries O ≠ []) :
    (⟨.transcript, s.sampleQuery 16⟩ : blake3.Query)
      ∈ (Limits.shortTest modulus count n [] s).queries O := by
  by_cases hcount : count ≤ ([] : List ℕ).length
  · rw [Limits.shortTest_of_le hcount] at hne
    exact absurd rfl hne
  · cases n with
    | zero =>
      rw [Limits.shortTest_zero_of_lt (Nat.not_le.mp hcount)] at hne
      exact absurd rfl hne
    | succ n =>
      rw [Limits.shortTest_succ_of_lt (Nat.not_le.mp hcount)]
      exact List.mem_cons_self

/-- Whether a challenge met its limit in a log is decided. -/
instance Limits.ChallengeLimit.decidable (n : ℕ) (log : blake3.Log) :
    Decidable (Limits.ChallengeLimit n log) :=
  UnusableRun.decidable _ _ _ _ _

/-- Whether a prime met its limit in a log is decided. -/
instance Limits.PrimeLimit.decidable (n : ℕ) (log : blake3.Log) :
    Decidable (Limits.PrimeLimit n log) :=
  UnusableRun.decidable _ _ _ _ _

/-- Whether the positions of a level met their limit in a log is decided: the samples are
searched from the states that the log samples from, against the answers of the log. -/
instance Limits.PositionsLimit.decidable (modulus count n : ℕ) (log : blake3.Log) :
    Decidable (Limits.PositionsLimit modulus count n log) :=
  decidable_of_iff _ (passed_iff (C := Limits.shortTest modulus count n [])
    (Ok := fun s => s.Valid ∧ StartsBlock s) fun O s hok hne =>
      ⟨16, by norm_num, hok.left, shortTest_first O s hne⟩).symm

/-- **Whether a limit is met in a log is decided**: each of the three limits is, and the
policy of the key is computed. -/
instance Limits.LimitMet.decidable (key : Key) (log : blake3.Log) :
    Decidable (Limits.LimitMet key log) := by
  unfold Limits.LimitMet
  exact inferInstance

/-- **Whether a limit is met in a log, as a `Bool`.** -/
def limitMetTest (key : Key) (log : blake3.Log) : Bool := decide (Limits.LimitMet key log)

/-- The test says yes exactly when a limit is met in the log. -/
theorem limitMetTest_iff {key : Key} {log : blake3.Log} :
    limitMetTest key log = true ↔ Limits.LimitMet key log :=
  decide_eq_true_iff

end PQZcash.Hinoki.Composition

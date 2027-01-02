module

public import PQZcash.Hinoki.ZK.Game
public import PQZcash.Hinoki.ZK.Program

@[expose] public section

/-!
# Programming in place of querying

In a non-interactive proof the challenges are hashes of the transcript. A simulator draws each
challenge itself and programs the transcript oracle to return it. This file proves the step that
allows this, for an arbitrary challenger and with no protocol content.

`ProgComp.programQueries S` rewrites a challenger: wherever it would query an oracle in `S`, it
draws a uniform answer and programs it at that input. For Fiat–Shamir, `S` is the transcript
oracle and the challenger is the honest prover, so that every challenge becomes a private coin of
the challenger.

## What is proved

* `programQueries_error_bound`: in the two-phase experiment of `Program.lean`, a challenger and
  its rewriting give every event the same probability up to the probability that the rewritten
  challenger fails. It fails exactly when an input that it programs is in the cache already, a
  **prior hit**: the observer asked that input in its first phase, or the challenger itself used
  it before.
* `prior_hit_prob_le`: a fixed cache holds an input that contains an unpredictable value, such
  as a commitment root, with probability at most `δ` for each entry of that oracle, when the
  value equals any fixed one with probability at most `δ`.

## What is not here

The probability of failure is not bounded here for a challenger in general, because the bound
depends on what the programmed inputs contain. For Hinoki the first transcript input contains the
root of a salted Merkle tree and every later one contains an earlier challenge. The bound for a
challenger of that form needs the unpredictability of the root and of each challenge.
`RootGuess.lean` bounds the guess of a root, and `fsSim_fail_prob_le` of `FiatShamir.lean` bounds
the failure, for a protocol with one commitment.
-/

namespace PQZcash.Oracle

open PQZcash.Hinoki.ZK MeasureTheory
open scoped ENNReal

universe u uι ud ur

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι}

namespace ProgComp

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type u}
  (S : ι → Prop) [DecidablePred S]

/-- Replace every query to an oracle in `S` by a fresh uniform answer that is programmed at the
queried input. For Fiat–Shamir, `S` is the transcript oracle: the challenger draws each challenge
block itself and installs it at the transcript that the honest prover would hash. -/
def programQueries : ProgComp spec α → ProgComp spec α
  | .pure a => .pure a
  | .query j t k =>
    if S j then .draw (spec.range j) fun r => .program j t r (programQueries (k r))
    else .query j t fun r => programQueries (k r)
  | @ProgComp.draw _ _ _ γ _ _ k => .draw γ fun c => programQueries (k c)
  | .program j t r k => .program j t r (programQueries k)

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- **Querying is below programming, with a failure counted in full.** A score `f ≤ 1` of the run
with queries has expectation at most that of the run with programming, when a failed run scores
`1`. -/
theorem expect_run_le_programQueries (A : ProgComp spec α) (log : spec.Log)
    {f : Option (α × spec.Log) → ℝ≥0∞} (hf : ∀ o, f o ≤ 1) :
    expect (A.run log) f ≤
      expect ((A.programQueries S).run log) fun o => o.elim 1 fun y => f (some y) := by
  induction A generalizing log with
  | pure a => simp [programQueries, run]
  | query j t k ih =>
    by_cases hS : S j
    · simp only [programQueries, hS, ↓reduceIte, run]
      cases List.dlookup (⟨j, t⟩ : spec.Query) log with
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun r _ => ih r _
      | some r₀ =>
        -- A prior hit: the query returns the cached answer and the programming fails.
        dsimp only
        refine (expect_le_one fun o _ => hf o).trans ?_
        simp
    · simp only [programQueries, hS, ↓reduceIte, run]
      cases List.dlookup (⟨j, t⟩ : spec.Query) log with
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun r _ => ih r _
      | some r₀ => exact ih r₀ _
  | draw γ k ih =>
    simp only [programQueries, run]
    rw [expect_bind, expect_bind]
    exact expect_mono fun c _ => ih c _
  | program j t r k ih =>
    simp only [programQueries, run]
    cases List.dlookup (⟨j, t⟩ : spec.Query) log with
    | none => exact ih _
    | some r₀ => simpa using hf none

/-- **Programming without failure is below querying.** A score of the run with programming that
counts a failed run as `0` has expectation at most that of the same score of the run with
queries. -/
theorem expect_programQueries_le_run (A : ProgComp spec α) (log : spec.Log)
    (f : Option (α × spec.Log) → ℝ≥0∞) :
    expect ((A.programQueries S).run log) (fun o => o.elim 0 fun y => f (some y)) ≤
      expect (A.run log) f := by
  induction A generalizing log with
  | pure a => simp [programQueries, run]
  | query j t k ih =>
    by_cases hS : S j
    · simp only [programQueries, hS, ↓reduceIte, run]
      cases List.dlookup (⟨j, t⟩ : spec.Query) log with
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun r _ => ih r _
      | some r₀ => simp
    · simp only [programQueries, hS, ↓reduceIte, run]
      cases List.dlookup (⟨j, t⟩ : spec.Query) log with
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun r _ => ih r _
      | some r₀ => exact ih r₀ _
  | draw γ k ih =>
    simp only [programQueries, run]
    rw [expect_bind, expect_bind]
    exact expect_mono fun c _ => ih c _
  | program j t r k ih =>
    simp only [programQueries, run]
    cases List.dlookup (⟨j, t⟩ : spec.Query) log with
    | none => exact ih _
    | some r₀ => simp

end ProgComp

/-! ## The two-phase experiment -/

section TwoPhase

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {Aux Out β : Type u} (S : ι → Prop) [DecidablePred S]

/-- **Programming in place of querying.** Let the challenger of a two-phase experiment program a
fresh uniform answer wherever it would query an oracle in `S`. Then every event keeps its
probability up to the probability that this challenger fails, which is the probability that an
input it programs is already in the cache: a prior hit. The observer still queries.

The error term is the failure probability of the programmed challenger, and it is not estimated
here. `prior_hit_prob_le` bounds a hit in a fixed cache. `FiatShamir.lean` composes the two for a
protocol with one commitment. -/
theorem programQueries_error_bound (pre : MultiOracleComp spec Aux) (chal : ProgComp spec Out)
    (post : Out → Aux → MultiOracleComp spec β) :
    EventClose (twoPhase pre chal post) (twoPhase pre (chal.programQueries S) post)
      ((twoPhase pre (chal.programQueries S) post).toOuterMeasure {none}) := by
  -- `F U y o` is the probability of the event `U` after the challenger ended in `o`.
  let F (U : Set (Option β)) (y : Aux × spec.Log) (o : Option (Out × spec.Log)) : ℝ≥0∞ :=
    expect (ProgComp.andThen (fun out log => ((post out y.1).runRandom log).map fun z => some z.1)
      o) (U.indicator fun _ => 1)
  have key (c : ProgComp spec Out) (U : Set (Option β)) :
      (twoPhase pre c post).toOuterMeasure U =
        expect (pre.runRandom []) fun y => expect (c.run y.2) (F U y) := by
    rw [twoPhase_eq, ← expect_indicator, expect_bind]
    simp only [expect_bind, F]
  have hle (U : Set (Option β)) (y : Aux × spec.Log) (o : Option (Out × spec.Log)) :
      F U y o ≤ 1 := expect_le_one fun _ _ => indicator_one_le_one U _
  have hnone (y : Aux × spec.Log) : F {none} y none = 1 := by simp [F]
  intro T
  constructor
  · rw [key, key, key, ← expect_add]
    refine expect_mono fun y _ => ?_
    rw [← expect_add]
    refine (ProgComp.expect_run_le_programQueries S chal y.2 (hle T y)).trans
      (expect_mono fun o _ => ?_)
    cases o with
    | none => exact (hnone y).ge.trans le_add_self
    | some z => exact le_self_add
  · rw [key, key, key, ← expect_add]
    refine expect_mono fun y _ => ?_
    calc expect ((chal.programQueries S).run y.2) (F T y)
        ≤ expect ((chal.programQueries S).run y.2) fun o =>
            (o.elim 0 fun z => F T y (some z)) + F {none} y o := by
          refine expect_mono fun o _ => ?_
          cases o with
          | none => exact (hle T y none).trans ((hnone y).ge.trans le_add_self)
          | some z => exact le_self_add
      _ = _ := expect_add _ _ _
      _ ≤ _ := add_le_add (ProgComp.expect_programQueries_le_run S chal y.2 (F T y)) le_rfl

end TwoPhase

/-! ## Prior hits -/

/-- **A prior hit at an unpredictable root is rare.** Let `root ω` be a value that equals any
fixed `x` with probability at most `δ`, and let `rootOf t` be the root that an input `t` of
oracle `i` contains. Then a cache holds an input of oracle `i` with the root `root ω` with
probability at most `δ` for each entry of that oracle. -/
theorem prior_hit_prob_le [DecidableEq ι] {Ω R : Type*} (μ : PMF Ω) (root : Ω → R) (i : ι)
    (rootOf : spec.domain i → R) (δ : ℝ≥0∞) (hδ : ∀ x, μ.toOuterMeasure {ω | root ω = x} ≤ δ)
    (log : spec.Log) :
    μ.toOuterMeasure {ω | ∃ t, (⟨i, t⟩ : spec.Query) ∈ log.keys ∧ rootOf t = root ω} ≤
      log.count i * δ := by
  induction log with
  | nil => simp
  | cons e L ih =>
    obtain ⟨⟨i', x⟩, r⟩ := e
    have hcons : OracleSpec.Log.count (⟨⟨i', x⟩, r⟩ :: L) i =
        OracleSpec.Log.count L i + if i' = i then 1 else 0 := by
      simp [OracleSpec.Log.count, List.countP_cons]
    by_cases hi : i' = i
    · subst hi
      have hsub : {ω | ∃ t, (⟨i', t⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: L) ∧
          rootOf t = root ω} ⊆ {ω | root ω = rootOf x} ∪
            {ω | ∃ t, (⟨i', t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = root ω} := by
        rintro ω ⟨t, ht, hroot⟩
        have ht' : (⟨i', t⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: L.keys := ht
        rcases List.mem_cons.mp ht' with h | h
        · obtain rfl : t = x := eq_of_heq (Sigma.mk.inj h).2
          exact Or.inl hroot.symm
        · exact Or.inr ⟨t, h, hroot⟩
      calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ δ + OracleSpec.Log.count L i' * δ := add_le_add (hδ _) ih
        _ = _ := by
          rw [hcons]
          simp [add_mul, add_comm]
    · have hsub : {ω | ∃ t, (⟨i, t⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: L) ∧
          rootOf t = root ω} ⊆
            {ω | ∃ t, (⟨i, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = root ω} := by
        rintro ω ⟨t, ht, hroot⟩
        have ht' : (⟨i, t⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: L.keys := ht
        rcases List.mem_cons.mp ht' with h | h
        · exact absurd (Sigma.mk.inj h).1.symm hi
        · exact ⟨t, h, hroot⟩
      refine (measure_mono hsub).trans (ih.trans_eq ?_)
      rw [hcons]
      simp [hi]

end PQZcash.Oracle

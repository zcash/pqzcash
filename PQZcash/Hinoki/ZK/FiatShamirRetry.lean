module

public import PQZcash.Hinoki.ZK.FiatShamir

@[expose] public section

/-!
# The retry loop on one cache

A prover may discard an attempt after a public failure and try again with fresh coins, up to a cap
`c`. Only the first successful proof is published. `Retry.lean` treats this for the interactive
game, where attempts are independent. Here the attempts share the cache of the random oracles, and
the queries of a discarded attempt stay in it. This file has the loop and the lemmas on it that the
theorems for one tree (`FiatShamirHalt.lean`) and for an early opening (`FiatShamirOpen.lean`) use.

## The model

* `retryLoop ok c A` runs the challengers `A 0`, `A 1`, … on one cache, stops at the first output
  `o` with `ok o`, and returns it. After `c` failures it returns `none`, the exhaustion symbol. `ok`
  reads the output of an attempt only, so the decision to retry is a public function and is the same
  function in both worlds.

## What is proved

* `programQueries_retryLoop` programs the challenges of every attempt.
* `run_retryLoop_of_mixture` turns the programmed loop into a loop on a tuple of independent draws,
  one for each attempt.
* `retryLoop_fail_prob_le` bounds the failure of the loop at a programming step by `c` times the
  failure of one attempt, on a cache within the budget of the last attempt (`retryBudget`). The
  cache of attempt `k` holds the entries of the first phase and those that the `k` attempts before
  it left (`fsFootprint`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-- A tuple of independent mixtures is a mixture of tuples: draw the `c` parameters first. -/
theorem piLaw_bind_const {α X : Type} (μ : PMF α) (f : α → PMF X) : ∀ c : ℕ,
    (piLaw c fun _ => μ.bind f) = (piLaw c fun _ => μ).bind fun ωs => piLaw c fun k => f (ωs k)
  | 0 => by
    rw [piLaw, piLaw, PMF.pure_bind, piLaw]
  | c + 1 => by
    simp only [piLaw, piLaw_bind_const μ f c, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    refine congrArg _ (funext fun a => ?_)
    exact PMF.bind_comm _ _ _

section Loop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {Out : Type}

/-- **The retry loop.** Run the attempts in order on one cache, and return the first output that
passes the public test `ok`. Return `none` if all `c` attempts fail the test. The entries of a
discarded attempt stay in the cache. -/
def retryLoop (ok : Out → Bool) :
    (c : ℕ) → (Fin c → ProgComp spec Out) → ProgComp spec (Option Out)
  | 0, _ => ProgComp.pure none
  | c + 1, A => A 0 >>= fun o =>
      if ok o then ProgComp.pure (some o) else retryLoop ok c fun k => A k.succ

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- Programming in place of querying, in the loop, is the loop of the programmed attempts. -/
theorem programQueries_retryLoop (S : ι → Prop) [DecidablePred S] (ok : Out → Bool) :
    ∀ (c : ℕ) (A : Fin c → ProgComp spec Out),
      (retryLoop ok c A).programQueries S = retryLoop ok c fun k => (A k).programQueries S
  | 0, _ => rfl
  | c + 1, A => by
    rw [retryLoop, retryLoop, ProgComp.programQueries_bind]
    refine congrArg _ (funext fun o => ?_)
    by_cases h : ok o
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h]
      exact programQueries_retryLoop S ok c _

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- Two computations in sequence fail if the first fails, or the second does on a cache that the
first can leave. -/
theorem run_bind_fail_le {α β : Type} (A : ProgComp spec α) (f : α → ProgComp spec β)
    (L : spec.Log) {b : ℝ≥0∞}
    (h : ∀ a L', some (a, L') ∈ (A.run L).support → ((f a).run L').toOuterMeasure {none} ≤ b) :
    ((A >>= f).run L).toOuterMeasure {none} ≤ (A.run L).toOuterMeasure {none} + b := by
  calc ((A >>= f).run L).toOuterMeasure {none}
      = expect (A.run L) fun r =>
          (ProgComp.andThen (fun a L' => (f a).run L') r).toOuterMeasure {none} := by
        rw [ProgComp.run_bind, ← expect_indicator, expect_bind]
        simp only [expect_indicator]
    _ ≤ expect (A.run L) fun r =>
          ({none} : Set (Option (α × spec.Log))).indicator (fun _ => 1) r + b := by
        refine expect_mono fun r hr => ?_
        cases r with
        | none =>
          refine (toOuterMeasure_apply_le_one _ _).trans ?_
          rw [Set.indicator_of_mem (Set.mem_singleton _)]
          exact le_self_add
        | some y =>
          rw [ProgComp.andThen_some]
          exact (h y.1 y.2 hr).trans le_add_self
    _ = _ := by rw [expect_add, expect_const, expect_indicator]

/-- **The loop fails at most `c` times as often as one attempt.** Let `I k` hold for the cache
before attempt `k`: it holds at the start, and a run of attempt `k` without failure takes `I k` to
`I (k + 1)`. If each attempt fails with probability at most `b` on a cache with its invariant, the
loop fails with probability at most `c * b`. -/
theorem retryLoop_fail_prob_le (ok : Out → Bool) (b : ℝ≥0∞) :
    ∀ (c : ℕ) (A : Fin c → ProgComp spec Out) (I : ℕ → spec.Log → Prop),
      (∀ (k : Fin c) (L : spec.Log), I k L → ((A k).run L).toOuterMeasure {none} ≤ b ∧
        ∀ o L', some (o, L') ∈ ((A k).run L).support → I (k + 1) L') →
      ∀ L, I 0 L → ((retryLoop ok c A).run L).toOuterMeasure {none} ≤ c * b
  | 0, _, _, _, L, _ => by simp [retryLoop, ProgComp.run]
  | c + 1, A, I, h, L, hL => by
    have h0 := h 0 L
    simp only [Fin.val_zero] at h0
    obtain ⟨hb, hI⟩ := h0 hL
    rw [retryLoop]
    refine (run_bind_fail_le _ _ L (b := c * b) fun o L' ho => ?_).trans ?_
    · by_cases hok : ok o
      · simp [hok, ProgComp.run]
      · simp only [hok]
        refine retryLoop_fail_prob_le ok b c (fun k => A k.succ) (fun j => I (j + 1))
          (fun k L => ?_) L' (hI o L' ho)
        have := h k.succ L
        rwa [Fin.val_succ] at this
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add le_rfl hb

/-- **A loop of mixtures.** Let attempt `k` run, on every cache, like `A' x` for a draw `x` from
`ν k`. Then the loop runs like the loop of the `A' (xs k)` for independent draws `xs`. A draw is
not read before its attempt, so all may be made first. -/
theorem run_retryLoop_of_mixture {X : Type} (ok : Out → Bool) (A' : X → ProgComp spec Out) :
    ∀ (c : ℕ) (A : Fin c → ProgComp spec Out) (ν : Fin c → PMF X),
      (∀ k L, (A k).run L = (ν k).bind fun x => (A' x).run L) →
      ∀ L, (retryLoop ok c A).run L =
        (piLaw c ν).bind fun xs => (retryLoop ok c fun k => A' (xs k)).run L
  | 0, _, _, _, L => by
    rw [piLaw, PMF.pure_bind]
    rfl
  | c + 1, A, ν, h, L => by
    rw [piLaw, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, retryLoop, Fin.cons_zero, Fin.cons_succ,
      ProgComp.run_bind]
    rw [h 0 L, PMF.bind_bind]
    refine congrArg _ (funext fun x => ?_)
    refine (congrArg _ (funext fun r => ?_)).trans (PMF.bind_comm _ _ _)
    cases r with
    | none => simp
    | some y =>
      simp only [ProgComp.andThen_some]
      by_cases hok : ok y.1
      · simp only [hok, ↓reduceIte, PMF.bind_const]
      · simp only [hok]
        exact run_retryLoop_of_mixture ok A' c _ _ (fun k L => h k.succ L) y.2

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [∀ i, DecidableEq (spec.domain i)] in
/-- The entries of a reversed cache are those of the cache. -/
theorem count_reverse (L : spec.Log) (i : ι) : OracleSpec.Log.count L.reverse i = L.count i := by
  rw [OracleSpec.Log.count, OracleSpec.Log.count, List.countP_reverse]

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [∀ i, DecidableEq (spec.domain i)] in
/-- The tape has at most one entry for each block, all of the transcript oracle. -/
theorem count_tapeEntries_le {τ : ι} (ts : List (spec.domain τ)) (bs : List (spec.range τ))
    (i : ι) : OracleSpec.Log.count (tapeEntries τ ts bs) i ≤ if i = τ then bs.length else 0 := by
  rcases eq_or_ne i τ with rfl | h
  · simp only [↓reduceIte]
    refine List.countP_le_length.trans ?_
    rw [tapeEntries, List.length_map, List.length_zip]
    exact Nat.min_le_right _ _
  · simp only [h, ↓reduceIte]
    rw [count_tapeEntries_of_ne ts bs h.symm]

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [∀ i, DecidableEq (spec.domain i)] in
/-- The opened leaves are at most `m` entries, all of the leaf oracle. -/
theorem count_openedEntries_le {ℓ : ι} {Salt Row : Type} {m : ℕ}
    (enc : Salt → Row → spec.domain ℓ) (I : Finset (Fin m)) (o : (j : Fin m) → j ∈ I → Row)
    (s : Fin m → Salt) (d : Fin m → spec.range ℓ) (i : ι) :
    OracleSpec.Log.count (openedEntries enc I o s d) i ≤ if i = ℓ then m else 0 := by
  rcases eq_or_ne i ℓ with rfl | h
  · simp only [↓reduceIte]
    refine List.countP_le_length.trans ((List.length_filterMap_le _ _).trans ?_)
    rw [List.length_finRange]
  · simp only [h, ↓reduceIte]
    refine Nat.le_of_eq (List.countP_eq_zero.mpr fun e he => ?_)
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp he
    split at hj
    · obtain rfl := Option.some.inj hj
      simpa using h.symm
    · cases hj

end Loop

section Retry

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr R Out : Type} {m : ℕ} {F : FSFormat spec τ ℓ Salt Row V Tr R Out m} {Ω : Type}
  [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

/-- The entries that one attempt of the simulator adds to the cache, for each oracle: those of
the tree, `n` of the transcript oracle and at most `m` of the leaf oracle. -/
def fsFootprint (qT : ι → ℕ) (τ ℓ : ι) (m n : ℕ) (j : ι) : ℕ :=
  qT j + (if j = τ then n else 0) + (if j = ℓ then m else 0)

/-- The budget of the cache before the last of `c` attempts: the first phase and `c - 1`
attempts. -/
def retryBudget (qT : ι → ℕ) (τ ℓ : ι) (m n c : ℕ) (q₁ : ι → ℕ) (j : ι) : ℕ :=
  q₁ j + (c - 1) * fsFootprint qT τ ℓ m n j

end Retry

end PQZcash.Hinoki.ZK

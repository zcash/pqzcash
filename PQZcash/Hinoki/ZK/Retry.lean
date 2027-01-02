module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import PQZcash.Hinoki.ZK.Interactive

@[expose] public section

/-!
# A prover that retries after a public failure

A prover may restart after a public failure, with fresh private coins, up to a cap `c` of
attempts. This file lifts single-attempt simulation results to such a prover in the
**interactive** game.

## The model

One attempt is an experiment whose outcome is a `Result A V`: `done v` is a completed view and
`abort a` a public failure with its visible payload `a`. A run of `c` attempts reads the outcomes
in order and stops at the first completed one (`Retry.run`). It records the payloads of the
failures before it, or all `c` failures if every attempt fails, an explicit exhaustion. The run is
a plain function of the list of outcomes. `Retry.law c μ` is its law when the `c` outcomes are
independent with law `μ`.

What the verifier is shown is a public function of the run. Three are defined.

* `Retry.withCount`: the completed view and the number of failures before it, or exhaustion.
* `Retry.successOnly`: the completed view, or exhaustion. Failure payloads are not shown.

## Results

The error bounds are on the published law, exhaustion included. They do not bound the distance
between the two laws conditioned on success.

## What the model assumes

Attempts are independent: each draws fresh private coins and fresh verifier coins, and no state
is carried from one attempt to the next. The decision to retry is a public function of the
attempt's view, applied by both worlds. This is the interactive game.

In the random-oracle game a failed attempt leaves its queries in the oracle cache, and the next
attempt uses the same cache, so the attempts are not independent. This file says nothing about
that case. `FiatShamirTry.lean` and `FiatShamirForget.lean` treat it, for a protocol with one
commitment. `ReleaseRetries.lean` applies this file to closed copies of a random-oracle game, each
with its own oracle, which is sound for that reading only.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

namespace Retry

/-! ## Products of close laws -/

section Close

variable {α β : Type*}

/-- The mass on which `p` exceeds `q` is at most `ε` if the two are `ε`-close: the event
`{a | q a ≤ p a}` already carries all of it. -/
theorem tsum_tsub_le_of_eventClose {p q : PMF α} {ε : ℝ≥0∞} (h : EventClose p q ε) :
    ∑' a, (p a - q a) ≤ ε := by
  classical
  let S : Set α := {a | q a ≤ p a}
  -- On `S` the excess and `q` add up to `p`. Off `S` the excess is zero.
  have hsplit : q.toOuterMeasure S + ∑' a, (p a - q a) = p.toOuterMeasure S := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    by_cases ha : q a ≤ p a
    · simp only [Set.indicator, S, Set.mem_ofPred_eq, ha, ↓reduceIte, add_tsub_cancel_of_le ha]
    · simp only [Set.indicator, S, Set.mem_ofPred_eq, ha, ↓reduceIte, zero_add,
        tsub_eq_zero_of_le (le_of_not_ge ha)]
  have hS := (h S).1
  rw [← hsplit] at hS
  exact (ENNReal.add_le_add_iff_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_apply_le_one q S))).mp hS

/-- **One kernel after two close laws.** If `p` and `q` are `ε`-close, so are `p.bind f` and
`q.bind f` for every kernel `f`. -/
theorem eventClose_bind_kernel {p q : PMF α} {ε : ℝ≥0∞} (h : EventClose p q ε)
    (f : α → PMF β) : EventClose (p.bind f) (q.bind f) ε := by
  have key : ∀ {p q : PMF α}, EventClose p q ε → ∀ T : Set β,
      (p.bind f).toOuterMeasure T ≤ (q.bind f).toOuterMeasure T + ε := by
    intro p q h T
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    -- Pointwise `p a * g ≤ q a * g + (p a - q a)` for `g = (f a) T ≤ 1`, then sum.
    calc ∑' a, p a * (f a).toOuterMeasure T
        ≤ ∑' a, (q a * (f a).toOuterMeasure T + (p a - q a)) := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          calc p a * (f a).toOuterMeasure T
              ≤ (q a + (p a - q a)) * (f a).toOuterMeasure T := by gcongr; exact le_add_tsub
            _ = q a * (f a).toOuterMeasure T + (p a - q a) * (f a).toOuterMeasure T := add_mul ..
            _ ≤ q a * (f a).toOuterMeasure T + (p a - q a) * 1 := by
                gcongr; exact toOuterMeasure_apply_le_one _ _
            _ = _ := by rw [mul_one]
      _ = ∑' a, q a * (f a).toOuterMeasure T + ∑' a, (p a - q a) := ENNReal.tsum_add
      _ ≤ ∑' a, q a * (f a).toOuterMeasure T + ε := by gcongr; exact tsum_tsub_le_of_eventClose h
  exact fun T => ⟨key h T, key h.symm T⟩

/-- **An independent pair of close laws.** If `p₁, p₂` are `ε`-close and `q₁, q₂` are `δ`-close,
the independent pairs are `ε + δ`-close. Change one coordinate at a time. -/
theorem eventClose_prodLaw {p₁ p₂ : PMF α} {q₁ q₂ : PMF β} {ε δ : ℝ≥0∞}
    (hp : EventClose p₁ p₂ ε) (hq : EventClose q₁ q₂ δ) :
    EventClose (prodLaw p₁ q₁) (prodLaw p₂ q₂) (ε + δ) := by
  have h₂ : EventClose (prodLaw p₂ q₁) (prodLaw p₂ q₂) δ := by
    have := eventClose_bind p₂ (fun _ => δ) (f := fun a => q₁.map (Prod.mk a))
      (g := fun a => q₂.map (Prod.mk a)) fun a _ => hq.map _
    rwa [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at this
  exact (eventClose_bind_kernel hp _).trans h₂

/-- **Hybrid over the entries of a tuple.** If entry `i` of two independent tuples has `ε i`-close
laws, the tuples are `∑ i, ε i`-close. -/
theorem eventClose_piLaw : ∀ (n : ℕ) {μ ν : Fin n → PMF α} {ε : Fin n → ℝ≥0∞},
    (∀ i, EventClose (μ i) (ν i) (ε i)) → EventClose (piLaw n μ) (piLaw n ν) (∑ i, ε i)
  | 0, _, _, _, _ => by
    rw [piLaw, piLaw, Finset.univ_eq_empty, Finset.sum_empty]
    exact EventClose.refl _
  | n + 1, μ, ν, ε, h => by
    -- `piLaw (n + 1)` is the pair of entry `0` and the rest, mapped by `Fin.cons`.
    have hpair : ∀ μ : Fin (n + 1) → PMF α,
        piLaw (n + 1) μ = (prodLaw (μ 0) (piLaw n fun i => μ i.succ)).map
          fun p => Fin.cons p.1 p.2 := by
      intro μ
      rw [prodLaw_map]
      rfl
    rw [hpair, hpair, Fin.sum_univ_succ]
    exact (eventClose_prodLaw (h 0) (eventClose_piLaw n fun i => h i.succ)).map _

/-- Mapping each entry of an independent tuple is the tuple of the mapped entries. -/
theorem piLaw_map {γ : Type*} (f : α → γ) :
    ∀ (n : ℕ) (μ : Fin n → PMF α),
      (piLaw n μ).map (fun t i => f (t i)) = piLaw n fun i => (μ i).map f
  | 0, μ => by
    rw [piLaw, piLaw, PMF.pure_map]
    congr 1
    funext i
    exact i.elim0
  | n + 1, μ => by
    rw [piLaw, piLaw, ← piLaw_map f n, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext t i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

end Close

/-! ## Runs of attempts -/

section Run

variable {A V : Type*}

/-- What a run of attempts leaves. `done (l, v)` is a run that completed with the view `v` after
failures with payloads `l`, in order. `abort l` is an exhaustion: every attempt failed. -/
abbrev Run (A V : Type*) := Result (List A) (List A × V)

/-- Record one more failure, with payload `a`, in front of a run. -/
def consFail (a : A) : Run A V → Run A V
  | .done p => .done (a :: p.1, p.2)
  | .abort l => .abort (a :: l)

/-- The run after a first attempt with outcome `r`, followed by the run `rest` of the later
attempts. A completed first attempt ends the run, and `rest` is not used. -/
def first (r : Result A V) (rest : Run A V) :
    Run A V :=
  match r with
  | .done v => .done ([], v)
  | .abort a => consFail a rest

/-- A run of `n` attempts with outcomes `t`. It stops at the first completed attempt, giving
the failure payloads before it and the completed view. If all `n` attempts fail it gives
`abort` with the `n` payloads: an explicit exhaustion. -/
def run : (n : ℕ) → (Fin n → Result A V) → Run A V
  | 0, _ => .abort []
  | n + 1, t => first (t 0) (run n fun i => t i.succ)

/-- The run of `n + 1` attempts reads the first and then the run of the others. -/
theorem run_succ (n : ℕ) (t : Fin (n + 1) → Result A V) :
    run (n + 1) t = first (t 0) (run n fun i => t i.succ) := rfl

/-- The policy with a visible count: the completed view and the number of failures before it,
or `none` for exhaustion. Failure payloads are not shown. -/
def withCount : Run A V → Option (ℕ × V)
  | .done p => some (p.1.length, p.2)
  | .abort _ => none

/-- The success-only policy: the completed view, or `none` for exhaustion. Neither the
failures nor their number are shown. -/
def successOnly : Run A V → Option V
  | .done p => some p.2
  | .abort _ => none

/-- `successOnly` is `withCount` without the count. -/
theorem successOnly_eq (r : Run A V) :
    successOnly r = (withCount r).map Prod.snd := by
  cases r <;> rfl

/-- Forget the payload of a failure and keep only that it failed. -/
def forget : Result A V → Result Unit V
  | .done v => .done v
  | .abort _ => .abort ()

/-- One more failure in front of a run raises the count by one. -/
theorem withCount_consFail (a : A) (r : Run A V) :
    withCount (consFail a r) = (withCount r).map fun p => (p.1 + 1, p.2) := by
  cases r <;> rfl

/-- The count policy does not read failure payloads: a run and the run of the forgotten outcomes
show the same count and view. -/
theorem withCount_run_forget : ∀ (n : ℕ) (t : Fin n → Result A V),
    withCount (run n fun i => forget (t i)) = withCount (run n t)
  | 0, _ => rfl
  | n + 1, t => by
    rw [run_succ, run_succ]
    cases t 0 with
    | done v => rfl
    | abort a =>
      change withCount (consFail () _) = withCount (consFail a _)
      rw [withCount_consFail, withCount_consFail, withCount_run_forget n fun i => t i.succ]

end Run

/-! ## The law of a run -/

section Law

variable {A V : Type*}

/-- The law of a run of `n` independent attempts, each with outcome law `μ`. -/
noncomputable def law (n : ℕ) (μ : PMF (Result A V)) : PMF (Run A V) :=
  (piLaw n fun _ => μ).map (run n)

/-- With no attempt left, the run is an exhaustion with no payload. -/
theorem law_zero (μ : PMF (Result A V)) : law 0 μ = PMF.pure (.abort []) := by
  rw [law, piLaw, PMF.pure_map]
  rfl

/-- **The law of a run, one attempt at a time.** Draw the first outcome `r`, then the run of the
remaining `n` attempts, and combine them with `first r`. -/
theorem law_succ (n : ℕ) (μ : PMF (Result A V)) :
    law (n + 1) μ = μ.bind fun r => (law n μ).map (first r) := by
  rw [law, piLaw, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [law, PMF.map_comp, PMF.map_comp]
  rfl

end Law

/-! ## The retrying simulator and the lifts -/

section Lift

variable {X Wt C W A V P : Type*}

/-- Mapping each entry of an independent tuple of copies of `μ`. -/
theorem piLaw_const_map (f : W → A) (n : ℕ) (μ : PMF W) :
    (piLaw n fun _ => μ).map (fun t i => f (t i)) = piLaw n fun _ => μ.map f :=
  piLaw_map f n _

/-- Split each attempt's view by a public failure test: `abort v` if `fail v`, else `done v`. The
whole view is the payload, so the transcript policy shows every failed attempt in full. -/
def splitBy (fail : W → Bool) (v : W) : Result W W :=
  if fail v then .abort v else .done v

/-- The retrying experiment on an explicit coin tape. Attempt `i` runs `attempt` on the coins
`t i` and is classified by the public map `split`. The run stops at the first completed attempt.
This is a plain function: for a computable `attempt` and `split` it is computable. -/
def runOn (attempt : C → W) (split : W → Result A V) (c : ℕ) (t : Fin c → C) :
    Run A V :=
  run c fun i => split (attempt (t i))

/-- **The law of the retrying experiment on independent coins.** If each attempt draws its own
coins from `coins`, the published view has the law of a run of independent attempts, each with
the outcome law `(coins.map attempt).map split`. -/
theorem law_runOn (coins : PMF C) (attempt : C → W) (split : W → Result A V) (c : ℕ)
    (pub : Run A V → P) :
    (piLaw c fun _ => coins).map (fun t => pub (runOn attempt split c t)) =
      (law c ((coins.map attempt).map split)).map pub := by
  rw [law, PMF.map_comp attempt, ← piLaw_const_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- The retrying simulator. Its coins are `c` independent tapes of the single-attempt
simulator `S`. It runs `S` on each tape, classifies by `split`, stops at the first completed
attempt, and publishes by `pub`. It reads what `S` reads and nothing else. -/
noncomputable def simulator (S : Simulator X C W) (split : W → Result A V) (c : ℕ)
    (pub : Run A V → P) : Simulator X (Fin c → C) P where
  coins := piLaw c fun _ => S.coins
  run x t := pub (runOn (S.run x) split c t)

/-- The law of the retrying simulator is the law of a run of independent simulated attempts. -/
theorem simulator_law (S : Simulator X C W) (split : W → Result A V) (c : ℕ)
    (pub : Run A V → P) (x : X) :
    (simulator S split c pub).law x = (law c ((S.law x).map split)).map pub :=
  law_runOn S.coins (S.run x) split c pub

/-- The law of the retrying real experiment, from the law `real x w` of one real attempt: `c`
independent attempts, classified by `split`, published by `pub`. `law_runOn` says that a real
prover that draws fresh coins for each attempt has this law. -/
noncomputable def realLaw (real : X → Wt → PMF W) (split : W → Result A V) (c : ℕ)
    (pub : Run A V → P) (x : X) (w : Wt) : PMF P :=
  (law c ((real x w).map split)).map pub

/-- **Runs of close attempts.** If single attempts are `ε`-close, runs of `c` attempts are
`c * ε`-close. The hybrid replaces one attempt at a time (`eventClose_piLaw`). -/
theorem law_eventClose {μ ν : PMF (Result A V)} {ε : ℝ≥0∞} (h : EventClose μ ν ε) (c : ℕ) :
    EventClose (law c μ) (law c ν) (c * ε) := by
  have := (eventClose_piLaw c (μ := fun _ => μ) (ν := fun _ => ν) (ε := fun _ => ε)
    fun _ => h).map (run c)
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

end Lift

/-! ## Policies that do not show failure payloads -/

section Forget

variable {X Wt C W A V : Type*}

/-- The count policy reads only the forgotten outcomes: its law after a run of `μ` is its law
after a run of `μ.map forget`. -/
theorem law_withCount_forget (μ : PMF (Result A V)) (c : ℕ) :
    (law c μ).map withCount = (law c (μ.map forget)).map withCount := by
  rw [law, law, ← piLaw_const_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1
  funext t
  exact (withCount_run_forget c t).symm

/-- The success-only policy is the count policy followed by dropping the count. -/
theorem law_successOnly (μ : PMF (Result A V)) (c : ℕ) :
    (law c μ).map successOnly = ((law c μ).map withCount).map (Option.map Prod.snd) := by
  rw [PMF.map_comp]
  congr 1
  funext r
  exact successOnly_eq r

end Forget

end Retry

/-! ## The interactive games with retries -/

universe uPub uRest

variable {B Stmt Wit HC Hd Pins TP TV CS Ab P : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} {Out : Pub → Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]

namespace Interactive

/-- The pin check failed: the attempt stopped after the header, before any pin. -/
def noPins (v : View Hd Pins Ab Out) : Bool :=
  v.2.isNone

/-- The pin check or the late check failed: the attempt stopped after the header, or the late
check withheld the later disclosures. -/
def lateFailed : View Hd Pins Ab (fun pub => Option (Rest pub)) → Bool
  | (_, none) => true
  | (_, some (_, .done ⟨_, none⟩)) => true
  | _ => false

end Interactive

end PQZcash.Hinoki.ZK

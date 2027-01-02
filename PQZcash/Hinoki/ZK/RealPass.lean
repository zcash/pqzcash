module

public import PQZcash.Hinoki.ZK.SaltSeedOpen
public import PQZcash.Hinoki.ZK.FiatShamirOpenRun

@[expose] public section

/-!
# The real game with an early opening publishes a proof

The endpoints for the format with an early opening bound the distance between a real game
(`fsOpenRealGame`, or `fsOpenSeededGame` with derived salts) and the simulated game
`fsOpenRunGame`. Such a bound also holds between two games that never publish. This file
proves, from the bound and from the probability that one simulated attempt keeps nothing, a
lower bound on the probability that the real game hands a proof to the observer.

The observer here returns whether it got a proof: `post := fun o _ => pure o.isSome`. The
result of the game is then `some true` when a proof was published, `some false` when the `c`
attempts were used up, and `none` when the challenger failed to program an input.

## Results

* `RealPass.NoProgram`: a computation of the challenger that programs no input. Its run does
  not fail (`NoProgram.none_notMem_support_run`), so a two-phase experiment on it gives `none`
  with probability `0` (`twoPhase_none_of_noProgram`).
* `RealPass.fsOpenSeededGame_none`: the real game gives `none` with probability `0`, for every
  observer.
* `RealPass.fsOpenSimGame_exhaust_prob_le`, `RealPass.fsOpenRunGame_exhaust_prob_le`: the simulated
  game reports exhaustion with probability at most `s ^ c`, where `s` is the probability that the
  simulator of one attempt gives `none`.
* `RealPass.one_le_publish_add`: for a law on `Option Bool` that gives `none` with
  probability `0` and is within `ε` of a law that gives `some false` with probability at most
  `s`, the probability of `some true` is at least `1 - s - ε`.
* `RealPass.fsOpenSeededGame_publish_prob_ge`: the real game publishes a proof with probability at
  least `1 - s ^ c - ε`, written without a subtraction.

The value of `s` is an input here. `RealPassAttempt.lean` bounds it for the simulator of the
Recovery proof, and `RealPassMini.lean` evaluates the bound at the miniatures.
-/

namespace PQZcash.Hinoki.ZK

namespace RealPass

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Probabilities -/

section Prob

variable {α β : Type*}

/-- An event and its complement have total probability `1`. -/
theorem prob_add_compl (p : PMF α) (s : Set α) :
    p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> simp [ha]

/-- The whole space has probability `1`. -/
theorem prob_univ (p : PMF α) : p.toOuterMeasure Set.univ = 1 := by
  rw [← prob_add_compl p Set.univ, Set.compl_univ]
  simp

/-- **An event of an independent pair, from below.** If the first part is in `S` with
probability at least `a`, and for every `x` in `S` the event has probability at least `b` over
the second part, the event has probability at least `a * b`. -/
theorem mul_le_prodLaw_prob (μ : PMF α) (ν : PMF β) (T : Set (α × β)) (S : Set α)
    {a b : ℝ≥0∞} (ha : a ≤ μ.toOuterMeasure S)
    (hb : ∀ x ∈ S, b ≤ ν.toOuterMeasure {y | (x, y) ∈ T}) :
    a * b ≤ (prodLaw μ ν).toOuterMeasure T := by
  classical
  rw [prodLaw, PMF.toOuterMeasure_bind_apply]
  calc a * b ≤ μ.toOuterMeasure S * b := by gcongr
    _ = ∑' x, S.indicator μ x * b := by rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => by
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          have := hb x hx
          gcongr
          exact this
        · rw [Set.indicator_of_notMem hx, zero_mul]
          exact zero_le

/-- An event of an independent pair that has probability at least `b` over the second part,
for every first part, has probability at least `b`. -/
theorem le_prodLaw_prob_of_forall (μ : PMF α) (ν : PMF β) (T : Set (α × β)) {b : ℝ≥0∞}
    (hb : ∀ x, b ≤ ν.toOuterMeasure {y | (x, y) ∈ T}) : b ≤ (prodLaw μ ν).toOuterMeasure T := by
  have h := mul_le_prodLaw_prob μ ν T Set.univ (a := 1) (b := b) (prob_univ μ).ge
    fun x _ => hb x
  rwa [one_mul] at h

/-- An event of an independent pair that holds whenever the first part is in `S` has at least
the probability of `S`. -/
theorem le_prodLaw_prob_of_fst (μ : PMF α) (ν : PMF β) (T : Set (α × β)) (S : Set α)
    {a : ℝ≥0∞} (ha : a ≤ μ.toOuterMeasure S) (h : ∀ x ∈ S, ∀ y, (x, y) ∈ T) :
    a ≤ (prodLaw μ ν).toOuterMeasure T := by
  have h := mul_le_prodLaw_prob μ ν T S (a := a) (b := 1) ha fun x hx => by
    rw [show {y | (x, y) ∈ T} = Set.univ from Set.eq_univ_of_forall (h x hx), prob_univ]
  rwa [mul_one] at h

/-- **A law on `Option Bool` close to one that seldom gives `some false`.** Let `real` give
`none` with probability `0` and be within `ε` of `sim` on every event, and let `sim` give
`some false` with probability at most `s`. Then `real` gives `some true` with probability at
least `1 - s - ε`. -/
theorem one_le_publish_add {real sim : PMF (Option Bool)} {ε s : ℝ≥0∞}
    (h : EventClose real sim ε) (hnone : real.toOuterMeasure {none} = 0)
    (hs : sim.toOuterMeasure {some false} ≤ s) :
    1 ≤ real.toOuterMeasure {some true} + (s + ε) := by
  have hcompl : ({some true} : Set (Option Bool))ᶜ ⊆ {none} ∪ {some false} := by
    rintro (_ | _ | _) hx <;> simp_all
  have h1 : real.toOuterMeasure ({some true} : Set (Option Bool))ᶜ ≤ s + ε :=
    calc real.toOuterMeasure ({some true} : Set (Option Bool))ᶜ
        ≤ real.toOuterMeasure {none} + real.toOuterMeasure {some false} :=
          (measure_mono hcompl).trans (measure_union_le _ _)
      _ = real.toOuterMeasure {some false} := by rw [hnone, zero_add]
      _ ≤ sim.toOuterMeasure {some false} + ε := (h _).1
      _ ≤ s + ε := by gcongr
  rw [← prob_add_compl real {some true}]
  gcongr

end Prob

/-! ## Computations that program nothing -/

section NoProgram

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {α γ : Type}

/-- A computation of the challenger that programs no input: it only returns, queries and
draws. -/
def NoProgram : ProgComp spec α → Prop
  | .pure _ => True
  | .query _ _ k => ∀ r, NoProgram (k r)
  | @ProgComp.draw _ _ _ _ _ _ k => ∀ c, NoProgram (k c)
  | .program _ _ _ _ => False

/-- A lifted computation programs nothing. -/
theorem noProgram_lift (X : MultiOracleComp spec α) : NoProgram (ProgComp.lift X) := by
  induction X with
  | pure a => trivial
  | query i t k ih => exact fun r => ih r

/-- Two computations that program nothing, in sequence, program nothing. -/
theorem NoProgram.bind {A : ProgComp spec α} {f : α → ProgComp spec γ} (hA : NoProgram A)
    (hf : ∀ a, NoProgram (f a)) : NoProgram (A >>= f) := by
  induction A with
  | pure a => exact hf a
  | query i t k ih => exact fun r => ih r (hA r)
  | draw δ k ih => exact fun c => ih c (hA c)
  | program i t r k ih => exact hA.elim

/-- A loop of attempts that program nothing programs nothing. -/
theorem noProgram_retryLoop (ok : α → Bool) :
    ∀ (c : ℕ) (A : Fin c → ProgComp spec α), (∀ k, NoProgram (A k)) →
      NoProgram (retryLoop ok c A)
  | 0, _, _ => trivial
  | c + 1, A, h => (h 0).bind fun o => by
    split
    · trivial
    · exact noProgram_retryLoop ok c _ fun k => h k.succ

/-- An attempt with derived salts programs nothing: it draws a seed and queries. -/
theorem noProgram_seededTry {κ : ι} {Sd Sl : Type} [Fintype Sd] [Nonempty Sd]
    (kin : Sd → ℕ → spec.domain κ) (nb : ℕ) (expand : List (spec.range κ) → Sl)
    (A : Sl → MultiOracleComp spec α) : NoProgram (seededTry kin nb expand A) :=
  fun _ => noProgram_lift _

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- The run of a computation that programs nothing does not fail, on any cache. -/
theorem NoProgram.none_notMem_support_run {A : ProgComp spec α} (hA : NoProgram A) :
    ∀ L : spec.Log, none ∉ (A.run L).support := by
  induction A with
  | pure a =>
    intro L h
    rw [ProgComp.run, PMF.mem_support_pure_iff] at h
    cases h
  | query i t k ih =>
    intro L h
    rw [ProgComp.run] at h
    split at h
    · exact ih _ (hA _) L h
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih r (hA r) _ hr
  | draw δ k ih =>
    intro L h
    rw [ProgComp.run] at h
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ih c (hA c) L hc
  | program i t r k ih => exact hA.elim

variable {Aux Out β : Type}

/-- **A two-phase experiment whose challenger programs nothing does not fail.** It gives
`none` with probability `0`, for every observer. -/
theorem twoPhase_none_of_noProgram (pre : MultiOracleComp spec Aux) {chal : ProgComp spec Out}
    (hchal : NoProgram chal) (post : Out → Aux → MultiOracleComp spec β) :
    (twoPhase pre chal post).toOuterMeasure {none} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_singleton_right, twoPhase_eq]
  intro h
  obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨o, ho, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  cases o with
  | none => exact hchal.none_notMem_support_run _ ho
  | some z =>
    rw [ProgComp.andThen_some] at hz
    obtain ⟨u, -, hu⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    cases hu

/-- A mixture of laws that give `none` with probability `0` gives `none` with probability
`0`. -/
theorem bind_none_eq_zero {Ω : Type*} (μ : PMF Ω) (f : Ω → PMF (Option β))
    (h : ∀ ω, (f ω).toOuterMeasure {none} = 0) : (μ.bind f).toOuterMeasure {none} = 0 := by
  rw [PMF.toOuterMeasure_bind_apply]
  simp [h]

end NoProgram

/-! ## The games with an early opening -/

section Games

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ κ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω Sd Aux β : Type}
  [Fintype Salt] [Nonempty Salt] [Fintype Sd] [Nonempty Sd] [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

omit [Fintype Salt] [Nonempty Salt] in
/-- **The real game with derived salts does not fail.** Each attempt draws a seed and queries;
it programs nothing. -/
theorem fsOpenSeededGame_none (kin : Sd → ℕ → spec.domain κ) (nb : ℕ)
    (expand : List (spec.range κ) → Fin (m₁ + m₂) → Salt) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (pre : MultiOracleComp spec Aux) (post : Option Out → Aux → MultiOracleComp spec β) :
    (fsOpenSeededGame kin nb expand P S c μ good pre post).toOuterMeasure {none} = 0 :=
  bind_none_eq_zero _ _ fun _ =>
    twoPhase_none_of_noProgram pre
      (noProgram_retryLoop _ c _ fun _ => noProgram_seededTry kin nb expand _) _

omit [Fintype Sd] [Nonempty Sd] in
variable (F) in
/-- **Completeness of the retry policy, simulator with an early opening.** An observer who reports
whether it got a proof reports exhaustion with probability at most `s ^ c`, where `s` is the
probability that `sim` gives `none`. -/
theorem fsOpenSimGame_exhaust_prob_le (c : ℕ) (sim : PMF (Option V))
    (pre : MultiOracleComp spec Aux) :
    (fsOpenSimGame F c sim pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤ sim.toOuterMeasure {none} ^ c := by
  have hloop (os : Fin c → Option V) (L : spec.Log) :
      ((retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k)).run L).toOuterMeasure
          {o | ∃ r L', o = some (r, L') ∧ ∀ a, r = some a → a.isSome = false} ≤
        ∏ k, ({none} : Set (Option V)).indicator (fun _ => 1) (os k) := by
    refine retryLoop_exhaust_prob_le _ c _ _ (fun k L => ?_) L
    cases hk : os k with
    | some v =>
      refine le_of_eq_of_le ?_ zero_le
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      rintro o ho ⟨a, L', rfl, ha⟩
      obtain ⟨z, L₁, -, h₂⟩ := ProgComp.mem_support_run_bind ho
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
      simp at ha
    | none =>
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
      exact toOuterMeasure_apply_le_one _ _
  rw [fsOpenSimGame, ← expect_indicator, expect_bind, ← expect_indicator sim,
    ← expect_piLaw_prod]
  refine expect_mono fun os _ => ?_
  rw [twoPhase_eq, expect_bind]
  refine (expect_mono fun y _ => ?_).trans_eq (expect_const _ _)
  rw [expect_bind]
  refine (expect_mono (g := ({o | ∃ r L', o = some (r, L') ∧ ∀ a, r = some a → a.isSome = false} :
    Set (Option (Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) ×
      spec.Log))).indicator fun _ => 1) fun o _ => ?_).trans
        ((expect_indicator _ _).le.trans (hloop os y.2))
  cases o with
  | none => simp
  | some z =>
    rw [ProgComp.andThen_some]
    change expect (PMF.map _ (PMF.pure _)) _ ≤ _
    rw [PMF.pure_map, expect_pure]
    refine indicator_one_le_indicator_one fun hmem => ⟨z.1, z.2, rfl, fun a ha => ?_⟩
    have hb : (z.1.join.map F.output).isSome = false := by simpa using hmem
    rw [ha] at hb
    simpa using hb

omit [Fintype Sd] [Nonempty Sd] in
variable (F) in
/-- **The simulated game that runs a function reports exhaustion with probability at most
`s ^ c`**, where `s` is the fraction of the randomness of one attempt on which the simulator
`sim` returns `none`. -/
theorem fsOpenRunGame_exhaust_prob_le (c : ℕ) {R : Type} [Fintype R] [Nonempty R]
    (sim : R → Option V) (pre : MultiOracleComp spec Aux) :
    (fsOpenRunGame F c sim pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤ ((uniform R).map sim).toOuterMeasure {none} ^ c := by
  rw [← fsOpenSimGame_map_uniform]
  exact fsOpenSimGame_exhaust_prob_le F c _ pre

/-- **The real game with derived salts publishes a proof with probability at least
`1 - s ^ c - ε`.** The game is `fsOpenSeededGame`. -/
theorem fsOpenSeededGame_publish_prob_ge (kin : Sd → ℕ → spec.domain κ) (nb : ℕ)
    (expand : List (spec.range κ) → Fin (m₁ + m₂) → Salt) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (pre : MultiOracleComp spec Aux) {R : Type} [Fintype R] [Nonempty R] (sim : R → Option V)
    {ε : ℝ≥0∞}
    (h : EventClose
      (fsOpenSeededGame kin nb expand P S c μ good pre fun o _ =>
        MultiOracleComp.pure o.isSome)
      (fsOpenRunGame F c sim pre fun o _ => MultiOracleComp.pure o.isSome) ε) :
    1 ≤ (fsOpenSeededGame kin nb expand P S c μ good pre fun o _ =>
        MultiOracleComp.pure o.isSome).toOuterMeasure {some true} +
      (((uniform R).map sim).toOuterMeasure {none} ^ c + ε) :=
  one_le_publish_add h (fsOpenSeededGame_none kin nb expand P S c μ good pre _)
    (fsOpenRunGame_exhaust_prob_le F c sim pre)

end Games

end RealPass

end PQZcash.Hinoki.ZK

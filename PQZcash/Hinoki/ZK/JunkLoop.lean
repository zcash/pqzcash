module

public import PQZcash.Hinoki.ZK.ForgetLoop

@[expose] public section

/-!
# Forgetting entries that every attempt of a loop leaves behind

`FiatShamirForget.lean` removes what a failed attempt leaves in the cache, for the attempt of one
commitment tree and a fixed view. An attempt with an early opening or with a proof of work needs
more.

* The work inputs of a discarded attempt hold a 32-byte digest and not the root. For a fixed view
  these inputs are fixed, so they are not hard to find for it. They are hard to find only on average
  over the views.
* A prover that derives its salts from a secret seed leaves the entries of the derivation in the
  cache in every attempt, also in the one that it publishes.

This file proves the step for both. The scope is that of `ForgetLoop.lean`: a classical oracle,
and the failure terms of the two loops are not estimated here.

## The setting

Each attempt draws `x` from one law `ξ`, independently. The first loop runs `J x`, which leaves
entries in the cache, and then `R (π x)`. The second loop runs `R (π x)` only. So the second loop
reads `x` through `π x`, and `J x` may read all of `x`.

## The hypothesis

`JunkGuessMix ξ π J qL qK ε`: run `J x` on a cache within `qL`. A cache within `qK` that is drawn
from a law which depends on `π x` only holds an input that the run added with probability at most
`ε`, on average over `x`. `junkGuessMix_of_fibre` gives it when `J x` adds something for one value
of `π x` only, which is the case of a failed attempt.

## The result

`junk_loop_twoPhase_eventClose`: in the two-phase experiment the two loops are within the
probability that either fails at a programming step, plus `c * ε`.

## The proof

`expect_junkLoopEnd_le` and `expect_plainLoopEnd_le` are the two directions, by induction on the
attempts with the expectation over the later draws inside. In one step the entries of `J x` are
hidden, `R (π x)` runs on both caches with the coupling of `HiddenRun.lean`, and the induction
hypothesis is used on the caches that it leaves. The coupling asks for a comparison on all
related caches, and the hypothesis holds within a budget, so both scores carry the budget as a
guard that is true on every cache that a run can reach.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-- The expectation over one more independent draw: the first draw, then the others. -/
theorem expect_piLaw_succ {α : Type} (μ : PMF α) (c : ℕ) (F : (Fin (c + 1) → α) → ℝ≥0∞) :
    expect (piLaw (c + 1) fun _ => μ) F =
      expect μ fun x => expect (piLaw c fun _ => μ) fun xs => F (Fin.cons x xs) := by
  rw [piLaw, expect_bind]
  simp only [expect_map]

section JunkLoop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {Out β X Z : Type}

/-- The end of the game with the loop whose attempt `k` runs `J k` and then `R k`, from a cache:
the loop and then the last phase `K` of the observer. -/
def junkLoopEnd (ok : Out → Bool) (K : Option Out → MultiOracleComp spec β) (c : ℕ)
    (J : Fin c → ProgComp spec Unit) (R : Fin c → ProgComp spec Out) : ProgComp spec β :=
  retryLoop ok c (fun k => J k >>= fun _ => R k) >>= fun r => ProgComp.lift (K r)

/-- The end of the game with the loop whose attempt `k` runs `R k` only. -/
def plainLoopEnd (ok : Out → Bool) (K : Option Out → MultiOracleComp spec β) (c : ℕ)
    (R : Fin c → ProgComp spec Out) : ProgComp spec β :=
  retryLoop ok c R >>= fun r => ProgComp.lift (K r)

/-- The first attempt of the loop with entries left behind. -/
theorem junkLoopEnd_succ (ok : Out → Bool) (K : Option Out → MultiOracleComp spec β) {c : ℕ}
    (J : Fin (c + 1) → ProgComp spec Unit) (R : Fin (c + 1) → ProgComp spec Out) :
    junkLoopEnd ok K (c + 1) J R = J 0 >>= fun _ => R 0 >>= fun o =>
      if ok o then ProgComp.lift (K (some o))
      else junkLoopEnd ok K c (fun k => J k.succ) fun k => R k.succ := by
  rw [junkLoopEnd, retryLoop_succ_bind, ProgComp.bind_assoc]
  rfl

/-- The first attempt of the loop without them. -/
theorem plainLoopEnd_succ (ok : Out → Bool) (K : Option Out → MultiOracleComp spec β) {c : ℕ}
    (R : Fin (c + 1) → ProgComp spec Out) :
    plainLoopEnd ok K (c + 1) R = R 0 >>= fun o =>
      if ok o then ProgComp.lift (K (some o)) else plainLoopEnd ok K c fun k => R k.succ := by
  rw [plainLoopEnd, retryLoop_succ_bind]
  rfl

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- The expectation of a score after two computations in sequence. -/
theorem expect_run_bind {α γ : Type} (A : ProgComp spec α) (f : α → ProgComp spec γ)
    (L : spec.Log) (g : Option (γ × spec.Log) → ℝ≥0∞) :
    expect ((A >>= f).run L) g =
      expect (A.run L) fun o => expect (ProgComp.andThen (fun a L' => (f a).run L') o) g := by
  rw [ProgComp.run_bind, expect_bind]

/-- The same, on average over a parameter of the second computation. -/
theorem expect_mix_run_bind {α γ Y : Type} (ν : PMF Y) (A : ProgComp spec α)
    (f : Y → α → ProgComp spec γ) (L : spec.Log) (g : Option (γ × spec.Log) → ℝ≥0∞) :
    (expect ν fun y => expect ((A >>= f y).run L) g) =
      expect (A.run L) fun o => expect ν fun y =>
        expect (ProgComp.andThen (fun a L' => (f y a).run L') o) g := by
  simp only [expect_run_bind]
  exact expect_comm _

/-- The entries of `J x` are hard to find on average. Run `J x` on a cache `L` within the budget
`qL`. Draw a cache `K` within the budget `qK` from a law `B (π x)`, which reads `x` through `π x`
only. On average over `x` from `ξ`, `K` holds an input that the run added with probability at
most `ε`. -/
def JunkGuessMix (ξ : PMF X) (π : X → Z) (J : X → ProgComp spec Unit) (qL qK : ι → ℕ)
    (ε : ℝ≥0∞) : Prop :=
  ∀ L : spec.Log, (∀ j, L.count j ≤ qL j) → ∀ B : Z → PMF (Option spec.Log),
    (∀ x K, some K ∈ (B (π x)).support → ∀ j, K.count j ≤ qK j) →
    (expect ξ fun x => expect (B (π x)) fun o => o.elim 0 fun K =>
      ((J x).run L).toOuterMeasure (junkHit L K)) ≤ ε

/-- A run that fails or adds nothing has no hit. -/
theorem junkHit_pure_eq_zero (L K : spec.Log) :
    ((ProgComp.pure () : ProgComp spec Unit).run L).toOuterMeasure (junkHit L K) = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro o ho hmem
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
  obtain ⟨y, hy, x, hx, hxL, -⟩ := hmem
  obtain rfl := Option.some.inj hy
  exact hxL hx

/-- `JunkGuessMix` for entries that are left for one value `z₀` of `π x` only. It is enough that
a fixed cache holds an added input with probability at most `ε` on average over `x`. -/
theorem junkGuessMix_of_fibre {ξ : PMF X} {π : X → Z} {J : X → ProgComp spec Unit}
    {qL qK : ι → ℕ} {ε : ℝ≥0∞} (z₀ : Z)
    (hoff : ∀ x, π x ≠ z₀ → ∀ L K : spec.Log, ((J x).run L).toOuterMeasure (junkHit L K) = 0)
    (h : ∀ L K : spec.Log, (∀ j, L.count j ≤ qL j) → (∀ j, K.count j ≤ qK j) →
      (expect ξ fun x => ((J x).run L).toOuterMeasure (junkHit L K)) ≤ ε) :
    JunkGuessMix ξ π J qL qK ε := by
  intro L hL B hB
  by_cases hx₀ : ∃ x₀, π x₀ = z₀
  swap
  · refine le_of_eq_of_le (expect_eq_zero fun x _ => expect_eq_zero fun o _ => ?_) zero_le
    cases o with
    | none => rfl
    | some K => exact hoff x (fun hx => hx₀ ⟨x, hx⟩) L K
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hle : (expect ξ fun x => expect (B (π x)) fun o => o.elim 0 fun K =>
      ((J x).run L).toOuterMeasure (junkHit L K)) ≤
      expect ξ fun x => expect (B z₀) fun o => o.elim 0 fun K =>
        ((J x).run L).toOuterMeasure (junkHit L K) := by
    refine expect_mono fun x _ => ?_
    by_cases hx : π x = z₀
    · rw [hx]
    · refine le_of_eq_of_le (expect_eq_zero fun o _ => ?_) zero_le
      cases o with
      | none => rfl
      | some K => exact hoff x hx L K
  refine hle.trans ?_
  rw [expect_comm]
  refine (expect_mono fun o ho => ?_).trans_eq (expect_const (B z₀) ε)
  cases o with
  | none => simp
  | some K => exact h L K hL (hB x₀ K (hx₀ ▸ ho))

/-- The loop without entries left behind adds at most `footC` for each attempt that fails the
test, `footP` for the one that passes, and the entries of the last phase. -/
theorem plainLoopEnd_count_le {ok : Out → Bool} {K : Option Out → MultiOracleComp spec β}
    {footP footC q₃ : ι → ℕ} (hK : ∀ r, (K r).QueryBound q₃) :
    ∀ (c : ℕ) (R : Fin c → ProgComp spec Out),
      (∀ k L L' o, some (o, L') ∈ ((R k).run L).support →
        ∀ j, L'.count j ≤ L.count j + if ok o then footP j else footC j) →
      ∀ {L L' : spec.Log} {b : β}, some (b, L') ∈ ((plainLoopEnd ok K c R).run L).support →
        ∀ j, L'.count j ≤ L.count j + c * footC j + footP j + q₃ j
  | 0, _, _, L, L', b, h, j => by
    have := lift_count_le (hK none) (show some (b, L') ∈
      ((ProgComp.lift (K none)).run L).support from h) j
    omega
  | c + 1, R, hR, L, L', b, h, j => by
    rw [plainLoopEnd_succ] at h
    obtain ⟨o, L₁, h₁, h₂⟩ := ProgComp.mem_support_run_bind h
    have hc₁ := hR 0 L L₁ o h₁ j
    cases hok : ok o with
    | true =>
      simp only [hok, ↓reduceIte] at h₂ hc₁
      have hc₂ := lift_count_le (hK _) h₂ j
      omega
    | false =>
      simp only [hok, Bool.false_eq_true, ↓reduceIte] at h₂ hc₁
      have hc₂ := plainLoopEnd_count_le hK c _ (fun k => hR k.succ) h₂ j
      rw [Nat.succ_mul]
      omega

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- The hidden entries after `hk` more were added in front of `l`: a cache holds one of them if
it holds one of the old ones, or is a hit of the run that added `hk`. -/
theorem indicator_not_unasked_append_le {h l hk : spec.Log}
    (hfresh : ∀ x ∈ hk.keys, x ∉ l.keys) (K : spec.Log) :
    ({r' | ¬Unasked (hk ++ h) r'} : Set spec.Log).indicator (fun _ => (1 : ℝ≥0∞)) K ≤
      ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) K +
        (junkHit l K).indicator (fun _ => 1) (some ((), hk ++ l) : Option (Unit × spec.Log)) := by
  by_cases hb : Unasked (hk ++ h) K
  · rw [Set.indicator_of_notMem (show K ∉ {r' | ¬Unasked (hk ++ h) r'} from
      fun hmem : ¬Unasked (hk ++ h) K => hmem hb)]
    exact zero_le
  · rcases not_and_or.mp (fun H => hb (unasked_append_iff.mpr H)) with h1 | h2
    · rw [Set.indicator_of_mem (junkHit_of_not_unasked hfresh h1)]
      exact (indicator_one_le_one _ _).trans le_add_self
    · rw [Set.indicator_of_mem (show K ∈ {r' | ¬Unasked h r'} from h2)]
      exact (indicator_one_le_one _ _).trans le_self_add

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- The same for a score that is counted on a cache without hidden inputs. -/
theorem indicator_unasked_le_append {h l hk : spec.Log}
    (hfresh : ∀ x ∈ hk.keys, x ∉ l.keys) (K : spec.Log) {a : ℝ≥0∞} (ha : a ≤ 1) :
    ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => a) K ≤
      ({r' | Unasked (hk ++ h) r'} : Set spec.Log).indicator (fun _ => a) K +
        (junkHit l K).indicator (fun _ => 1) (some ((), hk ++ l) : Option (Unit × spec.Log)) := by
  by_cases hb : Unasked h K
  · by_cases hb' : Unasked hk K
    · rw [Set.indicator_of_mem (show K ∈ {r' | Unasked h r'} from hb),
        Set.indicator_of_mem (show K ∈ {r' | Unasked (hk ++ h) r'} from
          unasked_append_iff.mpr ⟨hb', hb⟩)]
      exact le_self_add
    · rw [Set.indicator_of_mem (junkHit_of_not_unasked hfresh hb')]
      exact ((indicator_const_le _ _ _).trans ha).trans le_add_self
  · rw [Set.indicator_of_notMem (show K ∉ {r' | Unasked h r'} from hb)]
    exact zero_le

variable {ok : Out → Bool} {K : Option Out → MultiOracleComp spec β}
  {foot footP footC q₃ qL qK : ι → ℕ} {ε : ℝ≥0∞} {φ : β → ℝ≥0∞} {ξ : PMF X} {π : X → Z}
  {J : X → ProgComp spec Unit} {R : Z → ProgComp spec Out}

/-- The hit term of one step is at most the `ε` of `JunkGuessMix`. `B z` is the law of the end of
the second loop after a first attempt with `π x = z`. -/
theorem junkGuessMix_hit_le (hguess : JunkGuessMix ξ π J qL qK ε) {l : spec.Log}
    (hl : ∀ j, l.count j ≤ qL j) (B : Z → PMF (Option (β × spec.Log)))
    (hB : ∀ x b r', some (b, r') ∈ (B (π x)).support → ∀ j, r'.count j ≤ qK j) :
    (expect ξ fun x => expect ((J x).run l) fun o => expect (B (π x)) fun o' =>
      o'.elim 0 fun y => (junkHit l y.2).indicator (fun _ => 1) o) ≤ ε := by
  refine le_trans (le_of_eq ?_) (hguess l hl (fun z => (B z).map (Option.map Prod.snd))
    fun x K' hK' j => ?_)
  · refine congrArg _ (funext fun x => ?_)
    rw [expect_comm, expect_map]
    refine congrArg _ (funext fun o' => ?_)
    cases o' with
    | none => simp
    | some y => exact expect_indicator _ _
  · obtain ⟨o', ho', hmap⟩ := (PMF.mem_support_map_iff _ _ _).mp hK'
    cases o' with
    | none => simp at hmap
    | some y =>
      obtain rfl : y.2 = K' := by simpa using hmap
      exact hB x y.1 y.2 ho' j

/-- The loop with entries left behind is below the loop without them, from related caches. Let
`l` be the cache `r` with hidden entries `h`. On average over the draws of the attempts, a score
`φ ≤ 1` of the result of `junkLoopEnd` on `l`, with a failure counted as `0`, is at most the same
score of `plainLoopEnd` on `r`, with a failure and a final cache that holds a hidden input
counted in full, plus `ε` for each attempt. `hl` and `hr` bound what an attempt adds. -/
theorem expect_junkLoopEnd_le (hK : ∀ r, (K r).QueryBound q₃) (hφ : ∀ b, φ b ≤ 1)
    (hl : ∀ x L L₁ L₂ o, some ((), L₁) ∈ ((J x).run L).support →
      some (o, L₂) ∈ ((R (π x)).run L₁).support → ∀ j, L₂.count j ≤ L.count j + foot j)
    (hr : ∀ x L L' o, some (o, L') ∈ ((R (π x)).run L).support →
      ∀ j, L'.count j ≤ L.count j + if ok o then footP j else footC j)
    (hguess : JunkGuessMix ξ π J qL qK ε) :
    ∀ (c : ℕ) (h l r : spec.Log), HiddenIn h l r → Unasked h r →
      (∀ j, l.count j + c * foot j ≤ qL j + foot j) →
      (∀ j, r.count j + c * footC j + footP j + q₃ j ≤ qK j) →
      (expect (piLaw c fun _ => ξ) fun xs =>
        expect ((junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run l)
          fun o => o.elim 0 fun y => φ y.1) ≤
        (expect (piLaw c fun _ => ξ) fun xs =>
          expect ((plainLoopEnd ok K c fun k => R (π (xs k))).run r)
            fun o => o.elim 1 fun y =>
              φ y.1 + ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) y.2) + c * ε
  | 0, h, l, r, hrel, hclean, _, _ => by
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact expect_mono fun xs _ => expect_run_le_asked _ hφ hrel hclean
  | c + 1, h, l, r, hrel, hclean, hlb, hrb => by
    classical
    rw [expect_piLaw_succ, expect_piLaw_succ]
    simp only [junkLoopEnd_succ, plainLoopEnd_succ, Fin.cons_zero, Fin.cons_succ]
    have hl0 : ∀ j, l.count j ≤ qL j := fun j => by
      have := hlb j
      rw [Nat.succ_mul] at this
      omega
    -- The end of the second loop after a first attempt with `π x = z`.
    let B : Z → PMF (Option (β × spec.Log)) := fun z => (piLaw c fun _ => ξ).bind fun xs =>
      (R z >>= fun o => if ok o then ProgComp.lift (K (some o))
        else plainLoopEnd ok K c fun k => R (π (xs k))).run r
    have hBcount : ∀ x b r', some (b, r') ∈ (B (π x)).support → ∀ j, r'.count j ≤ qK j := by
      intro x b r' hb j
      obtain ⟨xs, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
      obtain ⟨o, L₁, h₁, h₂⟩ := ProgComp.mem_support_run_bind hb
      have hc₁ := hr x r L₁ o h₁ j
      have hc := hrb j
      rw [Nat.succ_mul] at hc
      cases hok : ok o with
      | true =>
        simp only [hok, ↓reduceIte] at h₂ hc₁
        have hc₂ := lift_count_le (hK _) h₂ j
        omega
      | false =>
        simp only [hok, Bool.false_eq_true, ↓reduceIte] at h₂ hc₁
        have hc₂ := plainLoopEnd_count_le hK c _ (fun k => hr (xs k)) h₂ j
        omega
    -- One first draw `x`: the loop on `l` is below the loop on `r`, plus the hit of `J x`.
    have hstar : ∀ x, (expect (piLaw c fun _ => ξ) fun xs =>
        expect ((J x >>= fun _ => R (π x) >>= fun o => if ok o then ProgComp.lift (K (some o))
          else junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run l)
          fun o => o.elim 0 fun y => φ y.1) ≤
        ((expect (piLaw c fun _ => ξ) fun xs =>
          expect ((R (π x) >>= fun o => if ok o then ProgComp.lift (K (some o))
            else plainLoopEnd ok K c fun k => R (π (xs k))).run r)
            fun o => o.elim 1 fun y =>
              φ y.1 + ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) y.2) +
          c * ε) +
          expect ((J x).run l) fun o => expect (B (π x)) fun o' =>
            o'.elim 0 fun y => (junkHit l y.2).indicator (fun _ => 1) o := by
      intro x
      rw [expect_mix_run_bind]
      refine (expect_mono (g := fun o =>
        ((expect (piLaw c fun _ => ξ) fun xs =>
          expect ((R (π x) >>= fun o => if ok o then ProgComp.lift (K (some o))
            else plainLoopEnd ok K c fun k => R (π (xs k))).run r)
            fun o => o.elim 1 fun y =>
              φ y.1 + ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) y.2) +
          c * ε) + expect (B (π x)) fun o' =>
            o'.elim 0 fun y => (junkHit l y.2).indicator (fun _ => 1) o) fun o ho => ?_).trans_eq
        ?_
      swap
      · rw [expect_add, expect_const]
      cases o with
      | none => simp
      | some y =>
        obtain ⟨⟨⟩, l₂⟩ := y
        obtain ⟨hk, rfl, hfresh⟩ := exists_fresh_append_of_run ho
        simp only [ProgComp.andThen_some]
        have hrel' : HiddenIn (hk ++ h) (hk ++ l) r := hrel.append_left hk
        have hclean' : Unasked (hk ++ h) r :=
          unasked_append_iff.mpr ⟨fun x hx hmem => hfresh x hx (hrel.mem_keys hmem), hclean⟩
        -- The scores of the rest of the two loops after `R (π x)`, with the budgets as guards.
        let Gl : Set (Option (Out × spec.Log)) :=
          {o | ∀ y ∈ o, ∀ j, y.2.count j ≤ l.count j + foot j}
        let Gr : Set (Option (Out × spec.Log)) :=
          {o | ∀ y ∈ o, ∀ j, y.2.count j ≤ r.count j + if ok y.1 then footP j else footC j}
        let f : Option (Out × spec.Log) → ℝ≥0∞ := fun o₁ =>
          expect (piLaw c fun _ => ξ) fun xs =>
            expect (ProgComp.andThen (fun a L' => (if ok a then ProgComp.lift (K (some a))
              else junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run L') o₁)
              fun o => o.elim 0 fun y => φ y.1
        let g : Option (Out × spec.Log) → ℝ≥0∞ := fun o₁ =>
          (expect (piLaw c fun _ => ξ) fun xs =>
            expect (ProgComp.andThen (fun a L' => (if ok a then ProgComp.lift (K (some a))
              else plainLoopEnd ok K c fun k => R (π (xs k))).run L') o₁)
              fun o => o.elim 1 fun y => φ y.1 +
                ({r' | ¬Unasked (hk ++ h) r'} : Set spec.Log).indicator (fun _ => 1) y.2) + c * ε
        have hf1 : ∀ o₁, f o₁ ≤ 1 := fun o₁ =>
          expect_le_one fun xs _ => expect_le_one fun o _ => by
            cases o with
            | none => simp
            | some y => exact hφ y.1
        have hcoup : expect ((R (π x)).run (hk ++ l)) (Gl.indicator f) ≤
            expect ((R (π x)).run r) fun o₁ =>
              Gr.indicator g o₁ + Grᶜ.indicator (fun _ => 1) o₁ := by
          refine expect_run_le_of_hidden (fun o₁ => (indicator_const_le _ _ _).trans (hf1 o₁))
            (fun a l₃ r₃ hrel₃ hclean₃ => ?_) ?_ (fun a r₃ hr₃ => ?_) _ hrel' hclean'
          · by_cases hGr : (some (a, r₃) : Option (Out × spec.Log)) ∈ Gr
            swap
            · rw [Set.indicator_of_mem (show (some (a, r₃) : Option (Out × spec.Log)) ∈ Grᶜ from
                hGr)]
              exact ((indicator_const_le _ _ _).trans (hf1 _)).trans le_add_self
            by_cases hGl : (some (a, l₃) : Option (Out × spec.Log)) ∈ Gl
            swap
            · rw [Set.indicator_of_notMem hGl]
              exact zero_le
            rw [Set.indicator_of_mem hGl, Set.indicator_of_mem hGr]
            refine le_add_right ?_
            have hGl' : ∀ j, l₃.count j ≤ l.count j + foot j := hGl (a, l₃) rfl
            have hGr' : ∀ j, r₃.count j ≤ r.count j + if ok a then footP j else footC j :=
              hGr (a, r₃) rfl
            cases hok : ok a with
            | true =>
              simp only [f, g, ProgComp.andThen_some, hok, ↓reduceIte]
              exact le_add_right (expect_mono fun xs _ =>
                expect_run_le_asked _ hφ hrel₃ hclean₃)
            | false =>
              simp only [f, g, ProgComp.andThen_some, hok, Bool.false_eq_true, ↓reduceIte]
              simp only [hok, Bool.false_eq_true, ↓reduceIte] at hGr'
              exact expect_junkLoopEnd_le hK hφ hl hr hguess c (hk ++ h) l₃ r₃ hrel₃ hclean₃
                (fun j => by
                  have h₁ := hlb j
                  have h₂ := hGl' j
                  rw [Nat.succ_mul] at h₁
                  omega)
                (fun j => by
                  have h₁ := hrb j
                  have h₂ := hGr' j
                  rw [Nat.succ_mul] at h₁
                  omega)
          · have hmem : (none : Option (Out × spec.Log)) ∈ Gr := fun y hy => by simp at hy
            rw [Set.indicator_of_mem hmem]
            refine le_add_right (le_add_right ?_)
            simp
          · by_cases hGr : (some (a, r₃) : Option (Out × spec.Log)) ∈ Gr
            swap
            · rw [Set.indicator_of_mem (show (some (a, r₃) : Option (Out × spec.Log)) ∈ Grᶜ from
                hGr)]
              exact le_add_self
            rw [Set.indicator_of_mem hGr]
            refine le_add_right (le_add_right (one_le_expect fun xs _ => ?_))
            rw [ProgComp.andThen_some]
            refine one_le_expect_run_of_asked (h := hk ++ h) (by simp) (fun b r₄ hr₄ => ?_) _ hr₃
            change 1 ≤ φ b + _
            rw [Set.indicator_of_mem (show r₄ ∈ {r' | ¬Unasked (hk ++ h) r'} from hr₄)]
            exact le_add_self
        -- On the caches that `R (π x)` can leave the guards hold.
        have hLg : expect ((R (π x)).run (hk ++ l)) (Gl.indicator f) =
            expect ((R (π x)).run (hk ++ l)) f := by
          refine expect_congr fun o₁ ho₁ => ?_
          have hmem : o₁ ∈ Gl := fun y hy j => by
            obtain rfl := Option.mem_def.mp hy
            exact hl x l (hk ++ l) y.2 y.1 ho ho₁ j
          exact Set.indicator_of_mem hmem _
        have hRg : (expect ((R (π x)).run r) fun o₁ =>
            Gr.indicator g o₁ + Grᶜ.indicator (fun _ => 1) o₁) =
            expect ((R (π x)).run r) g := by
          refine expect_congr fun o₁ ho₁ => ?_
          have hmem : o₁ ∈ Gr := fun y hy j => by
            obtain rfl := Option.mem_def.mp hy
            exact hr x r y.2 y.1 ho₁ j
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (show o₁ ∉ Grᶜ from
            fun hc => hc hmem), add_zero]
        rw [expect_mix_run_bind]
        refine (hLg.symm.trans_le hcoup).trans (hRg.trans_le ?_)
        -- Back to the loop on `r`, and the new hidden entries against the old ones.
        change (expect ((R (π x)).run r) fun o₁ => _ + c * ε) ≤ _
        rw [expect_add, expect_const, ← expect_mix_run_bind, add_right_comm]
        refine add_le_add ?_ le_rfl
        change _ ≤ _ + expect ((piLaw c fun _ => ξ).bind _) _
        rw [expect_bind, ← expect_add]
        refine expect_mono fun xs _ => ?_
        rw [← expect_add]
        refine expect_mono fun o' _ => ?_
        cases o' with
        | none => simp
        | some y =>
          exact (add_le_add le_rfl (indicator_not_unasked_append_le hfresh y.2)).trans_eq
            (add_assoc _ _ _).symm
    refine (expect_mono fun x _ => hstar x).trans ?_
    rw [expect_add, expect_add, expect_const]
    refine (add_le_add le_rfl (junkGuessMix_hit_le hguess hl0 B hBcount)).trans_eq ?_
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- The loop without entries left behind is below the loop with them, from related caches. As
`expect_junkLoopEnd_le`, in the other direction. A score `φ ≤ 1` of the result of `plainLoopEnd`
on `r`, counted only when the run ends without a failure and without a hidden input, is at most
the score of `junkLoopEnd` on `l` with a failure counted in full, plus `ε` for each attempt. -/
theorem expect_plainLoopEnd_le (hK : ∀ r, (K r).QueryBound q₃) (hφ : ∀ b, φ b ≤ 1)
    (hl : ∀ x L L₁ L₂ o, some ((), L₁) ∈ ((J x).run L).support →
      some (o, L₂) ∈ ((R (π x)).run L₁).support → ∀ j, L₂.count j ≤ L.count j + foot j)
    (hr : ∀ x L L' o, some (o, L') ∈ ((R (π x)).run L).support →
      ∀ j, L'.count j ≤ L.count j + if ok o then footP j else footC j)
    (hguess : JunkGuessMix ξ π J qL qK ε) :
    ∀ (c : ℕ) (h l r : spec.Log), HiddenIn h l r → Unasked h r →
      (∀ j, l.count j + c * foot j ≤ qL j + foot j) →
      (∀ j, r.count j + c * footC j + footP j + q₃ j ≤ qK j) →
      (expect (piLaw c fun _ => ξ) fun xs =>
        expect ((plainLoopEnd ok K c fun k => R (π (xs k))).run r)
          fun o => o.elim 0 fun y =>
            ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) ≤
        (expect (piLaw c fun _ => ξ) fun xs =>
          expect ((junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run l)
            fun o => o.elim 1 fun y => φ y.1) + c * ε
  | 0, h, l, r, hrel, hclean, _, _ => by
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact expect_mono fun xs _ => expect_run_ge_asked _ φ hrel hclean
  | c + 1, h, l, r, hrel, hclean, hlb, hrb => by
    classical
    rw [expect_piLaw_succ, expect_piLaw_succ]
    simp only [junkLoopEnd_succ, plainLoopEnd_succ, Fin.cons_zero, Fin.cons_succ]
    have hl0 : ∀ j, l.count j ≤ qL j := fun j => by
      have := hlb j
      rw [Nat.succ_mul] at this
      omega
    let B : Z → PMF (Option (β × spec.Log)) := fun z => (piLaw c fun _ => ξ).bind fun xs =>
      (R z >>= fun o => if ok o then ProgComp.lift (K (some o))
        else plainLoopEnd ok K c fun k => R (π (xs k))).run r
    have hBcount : ∀ x b r', some (b, r') ∈ (B (π x)).support → ∀ j, r'.count j ≤ qK j := by
      intro x b r' hb j
      obtain ⟨xs, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
      obtain ⟨o, L₁, h₁, h₂⟩ := ProgComp.mem_support_run_bind hb
      have hc₁ := hr x r L₁ o h₁ j
      have hc := hrb j
      rw [Nat.succ_mul] at hc
      cases hok : ok o with
      | true =>
        simp only [hok, ↓reduceIte] at h₂ hc₁
        have hc₂ := lift_count_le (hK _) h₂ j
        omega
      | false =>
        simp only [hok, Bool.false_eq_true, ↓reduceIte] at h₂ hc₁
        have hc₂ := plainLoopEnd_count_le hK c _ (fun k => hr (xs k)) h₂ j
        omega
    have hscore : ∀ (h' : spec.Log) (o : Option (β × spec.Log)), (o.elim 0 fun y =>
        ({r' | Unasked h' r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) ≤ 1 := by
      intro h' o
      cases o with
      | none => simp
      | some y => exact (indicator_const_le _ _ _).trans (hφ y.1)
    -- One first draw `x`: the loop on `r` is below the loop on `l`, plus the hit of `J x`.
    have hstar : ∀ x, (expect (piLaw c fun _ => ξ) fun xs =>
        expect ((R (π x) >>= fun o => if ok o then ProgComp.lift (K (some o))
          else plainLoopEnd ok K c fun k => R (π (xs k))).run r)
          fun o => o.elim 0 fun y =>
            ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) ≤
        ((expect (piLaw c fun _ => ξ) fun xs =>
          expect ((J x >>= fun _ => R (π x) >>= fun o => if ok o then ProgComp.lift (K (some o))
            else junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run l)
            fun o => o.elim 1 fun y => φ y.1) + c * ε) +
          expect ((J x).run l) fun o => expect (B (π x)) fun o' =>
            o'.elim 0 fun y => (junkHit l y.2).indicator (fun _ => 1) o := by
      intro x
      rw [expect_mix_run_bind (A := J x), ← expect_const ((J x).run l) (c * ε), ← expect_add,
        ← expect_add]
      refine (expect_const ((J x).run l) _).symm.trans_le (expect_mono fun o ho => ?_)
      cases o with
      | none =>
        refine le_add_right (le_add_right ?_)
        simp only [ProgComp.andThen_none, expect_pure, Option.elim_none, expect_const]
        exact expect_le_one fun xs _ => expect_le_one fun o _ => hscore h o
      | some y =>
        obtain ⟨⟨⟩, l₂⟩ := y
        obtain ⟨hk, rfl, hfresh⟩ := exists_fresh_append_of_run ho
        simp only [ProgComp.andThen_some]
        have hrel' : HiddenIn (hk ++ h) (hk ++ l) r := hrel.append_left hk
        have hclean' : Unasked (hk ++ h) r :=
          unasked_append_iff.mpr ⟨fun x hx hmem => hfresh x hx (hrel.mem_keys hmem), hclean⟩
        let Gl : Set (Option (Out × spec.Log)) :=
          {o | ∀ y ∈ o, ∀ j, y.2.count j ≤ l.count j + foot j}
        let Gr : Set (Option (Out × spec.Log)) :=
          {o | ∀ y ∈ o, ∀ j, y.2.count j ≤ r.count j + if ok y.1 then footP j else footC j}
        let f : Option (Out × spec.Log) → ℝ≥0∞ := fun o₁ =>
          (expect (piLaw c fun _ => ξ) fun xs =>
            expect (ProgComp.andThen (fun a L' => (if ok a then ProgComp.lift (K (some a))
              else junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run L') o₁)
              fun o => o.elim 1 fun y => φ y.1) + c * ε
        let g : Option (Out × spec.Log) → ℝ≥0∞ := fun o₁ =>
          expect (piLaw c fun _ => ξ) fun xs =>
            expect (ProgComp.andThen (fun a L' => (if ok a then ProgComp.lift (K (some a))
              else plainLoopEnd ok K c fun k => R (π (xs k))).run L') o₁)
              fun o => o.elim 0 fun y =>
                ({r' | Unasked (hk ++ h) r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2
        have hg1 : ∀ o₁, g o₁ ≤ 1 := fun o₁ =>
          expect_le_one fun xs _ => expect_le_one fun o _ => hscore (hk ++ h) o
        have hcoup : expect ((R (π x)).run r) (Gr.indicator g) ≤
            expect ((R (π x)).run (hk ++ l)) fun o₁ =>
              Gl.indicator f o₁ + Glᶜ.indicator (fun _ => 1) o₁ := by
          refine expect_run_ge_of_hidden (fun a l₃ r₃ hrel₃ hclean₃ => ?_) ?_
            (fun a r₃ hr₃ => ?_) _ hrel' hclean'
          · by_cases hGr : (some (a, r₃) : Option (Out × spec.Log)) ∈ Gr
            swap
            · rw [Set.indicator_of_notMem hGr]
              exact zero_le
            by_cases hGl : (some (a, l₃) : Option (Out × spec.Log)) ∈ Gl
            swap
            · rw [Set.indicator_of_mem (show (some (a, l₃) : Option (Out × spec.Log)) ∈ Glᶜ from
                hGl)]
              exact ((indicator_const_le _ _ _).trans (hg1 _)).trans le_add_self
            rw [Set.indicator_of_mem hGl, Set.indicator_of_mem hGr]
            refine le_add_right ?_
            have hGl' : ∀ j, l₃.count j ≤ l.count j + foot j := hGl (a, l₃) rfl
            have hGr' : ∀ j, r₃.count j ≤ r.count j + if ok a then footP j else footC j :=
              hGr (a, r₃) rfl
            cases hok : ok a with
            | true =>
              simp only [f, g, ProgComp.andThen_some, hok, ↓reduceIte]
              exact le_add_right (expect_mono fun xs _ =>
                expect_run_ge_asked _ φ hrel₃ hclean₃)
            | false =>
              simp only [f, g, ProgComp.andThen_some, hok, Bool.false_eq_true, ↓reduceIte]
              simp only [hok, Bool.false_eq_true, ↓reduceIte] at hGr'
              exact expect_plainLoopEnd_le hK hφ hl hr hguess c (hk ++ h) l₃ r₃ hrel₃ hclean₃
                (fun j => by
                  have h₁ := hlb j
                  have h₂ := hGl' j
                  rw [Nat.succ_mul] at h₁
                  omega)
                (fun j => by
                  have h₁ := hrb j
                  have h₂ := hGr' j
                  rw [Nat.succ_mul] at h₁
                  omega)
          · have hmem : (none : Option (Out × spec.Log)) ∈ Gr := fun y hy => by simp at hy
            rw [Set.indicator_of_mem hmem]
            simp [g]
          · by_cases hGr : (some (a, r₃) : Option (Out × spec.Log)) ∈ Gr
            swap
            · exact Set.indicator_of_notMem hGr g
            rw [Set.indicator_of_mem hGr]
            refine expect_eq_zero fun xs _ => ?_
            rw [ProgComp.andThen_some]
            refine expect_run_eq_zero_of_asked (h := hk ++ h) rfl (fun b r₄ hr₄ => ?_) _ hr₃
            change ({r' | Unasked (hk ++ h) r'} : Set spec.Log).indicator (fun _ => φ b) r₄ = 0
            exact Set.indicator_of_notMem (fun hmem => hr₄ hmem) _
        have hRg : expect ((R (π x)).run r) (Gr.indicator g) = expect ((R (π x)).run r) g := by
          refine expect_congr fun o₁ ho₁ => ?_
          have hmem : o₁ ∈ Gr := fun y hy j => by
            obtain rfl := Option.mem_def.mp hy
            exact hr x r y.2 y.1 ho₁ j
          exact Set.indicator_of_mem hmem _
        have hLg : (expect ((R (π x)).run (hk ++ l)) fun o₁ =>
            Gl.indicator f o₁ + Glᶜ.indicator (fun _ => 1) o₁) =
            expect ((R (π x)).run (hk ++ l)) f := by
          refine expect_congr fun o₁ ho₁ => ?_
          have hmem : o₁ ∈ Gl := fun y hy j => by
            obtain rfl := Option.mem_def.mp hy
            exact hl x l (hk ++ l) y.2 y.1 ho ho₁ j
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (show o₁ ∉ Glᶜ from
            fun hc => hc hmem), add_zero]
        -- The old hidden entries against the new ones, then the coupling.
        have hsplit : (expect (piLaw c fun _ => ξ) fun xs =>
            expect ((R (π x) >>= fun o => if ok o then ProgComp.lift (K (some o))
              else plainLoopEnd ok K c fun k => R (π (xs k))).run r)
              fun o => o.elim 0 fun y =>
                ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) ≤
            expect ((R (π x)).run r) g + expect (B (π x)) fun o' => o'.elim 0 fun y =>
              (junkHit l y.2).indicator (fun _ => 1)
                (some ((), hk ++ l) : Option (Unit × spec.Log)) := by
          change _ ≤ _ + expect ((piLaw c fun _ => ξ).bind _) _
          rw [← expect_mix_run_bind, expect_bind, ← expect_add]
          refine expect_mono fun xs _ => ?_
          rw [← expect_add]
          refine expect_mono fun o' _ => ?_
          cases o' with
          | none => simp
          | some y => exact indicator_unasked_le_append hfresh y.2 (hφ y.1)
        refine hsplit.trans (add_le_add ?_ le_rfl)
        refine (hRg.symm.trans_le hcoup).trans (hLg.trans_le ?_)
        change (expect ((R (π x)).run (hk ++ l)) fun o₁ => _ + c * ε) ≤ _
        rw [expect_add, expect_const, ← expect_mix_run_bind]
    refine (expect_mono fun x _ => hstar x).trans ?_
    rw [expect_add, expect_add, expect_const]
    refine (add_le_add le_rfl (junkGuessMix_hit_le hguess hl0 B hBcount)).trans_eq ?_
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- The two loops from one cache. On a cache within the budget `q₁`, and on average over the
draws of the attempts, the result of the loop with entries left behind and the result of the
loop without them are within the probability that either fails, plus `c * ε`. `ε` is the
`JunkGuessMix` for the cache of the last attempt of the first loop and the final cache of the
second. -/
theorem junkLoopEnd_plainLoopEnd_eventClose {q₁ : ι → ℕ} {c : ℕ}
    (hK : ∀ r, (K r).QueryBound q₃)
    (hl : ∀ x L L₁ L₂ o, some ((), L₁) ∈ ((J x).run L).support →
      some (o, L₂) ∈ ((R (π x)).run L₁).support → ∀ j, L₂.count j ≤ L.count j + foot j)
    (hr : ∀ x L L' o, some (o, L') ∈ ((R (π x)).run L).support →
      ∀ j, L'.count j ≤ L.count j + if ok o then footP j else footC j)
    (hguess : JunkGuessMix ξ π J (fun j => q₁ j + (c - 1) * foot j)
      (fun j => q₁ j + c * footC j + footP j + q₃ j) ε)
    {L : spec.Log} (hL : ∀ j, L.count j ≤ q₁ j) :
    EventClose
      ((piLaw c fun _ => ξ).bind fun xs =>
        ((junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run L).map
          (Option.map Prod.fst))
      ((piLaw c fun _ => ξ).bind fun xs =>
        ((plainLoopEnd ok K c fun k => R (π (xs k))).run L).map (Option.map Prod.fst))
      (((piLaw c fun _ => ξ).bind fun xs =>
          ((junkLoopEnd ok K c (fun k => J (xs k)) fun k => R (π (xs k))).run L).map
            (Option.map Prod.fst)).toOuterMeasure {none} +
        ((piLaw c fun _ => ξ).bind fun xs =>
          ((plainLoopEnd ok K c fun k => R (π (xs k))).run L).map
            (Option.map Prod.fst)).toOuterMeasure {none} + c * ε) := by
  have hrel : HiddenIn ([] : spec.Log) L L := hiddenIn_append [] L
  have hclean : Unasked ([] : spec.Log) L := unasked_nil L
  have hlb : ∀ j, L.count j + c * foot j ≤ q₁ j + (c - 1) * foot j + foot j := fun j => by
    have := hL j
    cases c with
    | zero => omega
    | succ c =>
      rw [Nat.succ_mul, Nat.add_sub_cancel]
      omega
  have hrb : ∀ j, L.count j + c * footC j + footP j + q₃ j ≤
      q₁ j + c * footC j + footP j + q₃ j := fun j => by
    have := hL j
    omega
  intro T
  let φ : β → ℝ≥0∞ := fun b => T.indicator (fun _ => 1) (some b)
  have hφ : ∀ b, φ b ≤ 1 := fun b => indicator_one_le_one _ _
  have up := expect_junkLoopEnd_le hK hφ hl hr hguess c [] L L hrel hclean hlb hrb
  have lo := expect_plainLoopEnd_le hK hφ hl hr hguess c [] L L hrel hclean hlb hrb
  have hnil : ∀ r' : spec.Log, r' ∉ ({r' | ¬Unasked ([] : spec.Log) r'} : Set spec.Log) :=
    fun r' (hmem : ¬Unasked ([] : spec.Log) r') => hmem (unasked_nil r')
  -- The scores of the two lemmas against the indicators of `T` and of a failure.
  have h1 : ∀ o : Option (β × spec.Log), T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) ≤
      (o.elim 0 fun y => φ y.1) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · exact (indicator_one_le_one _ _).trans (by simp)
    · exact le_self_add
  have h2 : ∀ o : Option (β × spec.Log), (o.elim 1 fun y => φ y.1 +
      ({r' | ¬Unasked ([] : spec.Log) r'} : Set spec.Log).indicator (fun _ => 1) y.2) ≤
      T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · refine le_trans ?_ le_add_self
      simp
    · change φ y.1 + _ ≤ _
      rw [Set.indicator_of_notMem (hnil y.2), add_zero]
      exact le_self_add
  have h3 : ∀ o : Option (β × spec.Log), T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) ≤
      (o.elim 0 fun y => ({r' | Unasked ([] : spec.Log) r'} : Set spec.Log).indicator
        (fun _ => φ y.1) y.2) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · exact (indicator_one_le_one _ _).trans (by simp)
    · change _ ≤ ({r' | Unasked ([] : spec.Log) r'} : Set spec.Log).indicator
        (fun _ => φ y.1) y.2 + _
      rw [Set.indicator_of_mem (show y.2 ∈ {r' | Unasked ([] : spec.Log) r'} from unasked_nil _)]
      exact le_self_add
  have h4 : ∀ o : Option (β × spec.Log), (o.elim 1 fun y => φ y.1) ≤
      T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · refine le_trans ?_ le_add_self
      simp
    · exact le_self_add
  -- The probability of an event of a mixture of runs, as an expectation.
  have hmix : ∀ (A : (Fin c → X) → ProgComp spec β) (S : Set (Option β)),
      ((piLaw c fun _ => ξ).bind fun xs =>
        ((A xs).run L).map (Option.map Prod.fst)).toOuterMeasure S =
      expect (piLaw c fun _ => ξ) fun xs => expect ((A xs).run L) fun o =>
        S.indicator (fun _ => 1) (o.map Prod.fst) := by
    intro A S
    rw [← expect_indicator, expect_bind]
    simp only [expect_map]
  simp only [hmix]
  constructor
  · refine (expect_mono fun xs _ => expect_mono fun o _ => h1 o).trans ?_
    simp only [expect_add]
    refine (add_le_add up le_rfl).trans ?_
    refine (add_le_add (add_le_add
      (expect_mono fun xs _ => expect_mono fun o _ => h2 o) le_rfl) le_rfl).trans (le_of_eq ?_)
    simp only [expect_add]
    ring
  · refine (expect_mono fun xs _ => expect_mono fun o _ => h3 o).trans ?_
    simp only [expect_add]
    refine (add_le_add lo le_rfl).trans ?_
    refine (add_le_add (add_le_add
      (expect_mono fun xs _ => expect_mono fun o _ => h4 o) le_rfl) le_rfl).trans (le_of_eq ?_)
    simp only [expect_add]
    ring

variable {Aux : Type}

/-- **Forgetting the entries that every attempt leaves behind.** Each attempt draws `x` from
`ξ`. In the two-phase experiment, the loop whose attempts run `J x` and then `R (π x)` and the
loop whose attempts run `R (π x)` only are within the probability that either game fails, plus
`c * ε`. `hl` bounds what an attempt of the first loop adds to the cache by `foot`, `hr` what an
attempt of the second adds by `footP` if it passes the test and `footC` if not, and `ε` is the
`JunkGuessMix` of `J`. The failure terms are not estimated here. -/
theorem junk_loop_twoPhase_eventClose {q₁ : ι → ℕ} {c : ℕ} {pre : MultiOracleComp spec Aux}
    {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ r aux, (post r aux).QueryBound q₃)
    (hl : ∀ x L L₁ L₂ o, some ((), L₁) ∈ ((J x).run L).support →
      some (o, L₂) ∈ ((R (π x)).run L₁).support → ∀ j, L₂.count j ≤ L.count j + foot j)
    (hr : ∀ x L L' o, some (o, L') ∈ ((R (π x)).run L).support →
      ∀ j, L'.count j ≤ L.count j + if ok o then footP j else footC j)
    (hguess : JunkGuessMix ξ π J (fun j => q₁ j + (c - 1) * foot j)
      (fun j => q₁ j + c * footC j + footP j + q₃ j) ε) :
    EventClose
      ((piLaw c fun _ => ξ).bind fun xs =>
        twoPhase pre (retryLoop ok c fun k => J (xs k) >>= fun _ => R (π (xs k))) post)
      ((piLaw c fun _ => ξ).bind fun xs =>
        twoPhase pre (retryLoop ok c fun k => R (π (xs k))) post)
      (((piLaw c fun _ => ξ).bind fun xs =>
          twoPhase pre (retryLoop ok c fun k => J (xs k) >>= fun _ => R (π (xs k)))
            post).toOuterMeasure {none} +
        ((piLaw c fun _ => ξ).bind fun xs =>
          twoPhase pre (retryLoop ok c fun k => R (π (xs k))) post).toOuterMeasure {none} +
        c * ε) := by
  have h₀ : ((piLaw c fun _ => ξ).bind fun xs =>
      twoPhase pre (retryLoop ok c fun k => J (xs k) >>= fun _ => R (π (xs k))) post) =
      (pre.runRandom []).bind fun y => (piLaw c fun _ => ξ).bind fun xs =>
        ((junkLoopEnd ok (fun r => post r y.1) c (fun k => J (xs k))
          fun k => R (π (xs k))).run y.2).map (Option.map Prod.fst) := by
    simp only [twoPhase_eq_end]
    exact PMF.bind_comm _ _ _
  have h₁ : ((piLaw c fun _ => ξ).bind fun xs =>
      twoPhase pre (retryLoop ok c fun k => R (π (xs k))) post) =
      (pre.runRandom []).bind fun y => (piLaw c fun _ => ξ).bind fun xs =>
        ((plainLoopEnd ok (fun r => post r y.1) c fun k => R (π (xs k))).run y.2).map
          (Option.map Prod.fst) := by
    simp only [twoPhase_eq_end]
    exact PMF.bind_comm _ _ _
  rw [h₀, h₁]
  have h := eventClose_bind (pre.runRandom []) (fun y =>
    ((piLaw c fun _ => ξ).bind fun xs =>
        ((junkLoopEnd ok (fun r => post r y.1) c (fun k => J (xs k))
          fun k => R (π (xs k))).run y.2).map (Option.map Prod.fst)).toOuterMeasure {none} +
      ((piLaw c fun _ => ξ).bind fun xs =>
        ((plainLoopEnd ok (fun r => post r y.1) c fun k => R (π (xs k))).run y.2).map
          (Option.map Prod.fst)).toOuterMeasure {none} + c * ε)
    fun y hy => by
      obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
      exact junkLoopEnd_plainLoopEnd_eventClose (fun r => hpost r y.1) hl hr hguess
        fun j => by
          rw [hnew, List.append_nil]
          exact hcount j
  refine h.mono (le_of_eq ?_)
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end JunkLoop

end PQZcash.Hinoki.ZK

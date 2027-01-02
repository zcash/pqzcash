module

public import PQZcash.Hinoki.ZK.LeavesRetry

@[expose] public section

/-!
# The retry loop on views, and its failure

A caller retries an attempt with fresh coins, up to `c` attempts, when a public check fails, and
publishes the first proof only. A discarded attempt opens nothing. This file has the attempt of the
simulator in that loop, and bounds on its failure and on the exhaustion of the loop.
`FiatShamirForget.lean` and `FiatShamirHalt.lean` build on it.

* `fsTrySim` is the attempt of the simulator on a view: it draws the leaf digests, hashes the tree
  and programs the transcript inputs. It opens only if the view passes the public test `good`.
  `run_fsTrySim` is its law on a fixed cache.
* `fsTrySim_fail_le`: an attempt fails at a programming step no more often than `fsSim`
  (`FiatShamir.lean`).
* `fsTrySim_count_le`: the entries that an attempt adds.
* `retryLoop_exhaust_prob_le`: a loop of `c` challengers, each of which fails the test with
  probability at most `p`, runs out of attempts with probability at most `p ^ c`. The value of `p`
  is an input from the completeness analysis.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## The loop runs out of attempts -/

section Exhaust

/-- A constant factor leaves an expectation. -/
theorem expect_const_mul {α : Type*} (p : PMF α) (a : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expect p (fun x => a * f x) = a * expect p f := by
  simp only [expect, mul_left_comm _ a, ENNReal.tsum_mul_left]

/-- A constant factor on the right leaves an expectation. -/
theorem expect_mul_const {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) (a : ℝ≥0∞) :
    expect p (fun x => f x * a) = expect p f * a := by
  simp only [expect, ← mul_assoc, ENNReal.tsum_mul_right]

/-- The expectation of a product over independent draws is the power of the expectation. -/
theorem expect_piLaw_prod {α : Type} (μ : PMF α) (g : α → ℝ≥0∞) : ∀ c : ℕ,
    expect (piLaw c fun _ => μ) (fun xs => ∏ k, g (xs k)) = expect μ g ^ c
  | 0 => by simp [piLaw]
  | c + 1 => by
    rw [piLaw, expect_bind, pow_succ']
    simp only [expect_map, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, expect_const_mul,
      expect_piLaw_prod μ g c]
    exact expect_mul_const _ _ _

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {Out : Type}

/-- **The loop runs out of attempts.** Let attempt `k`, on every cache, return an output that
fails the test `ok` with probability at most `p k`. Then the loop returns no passing output with
probability at most the product of the `p k`. -/
theorem retryLoop_exhaust_prob_le (ok : Out → Bool) :
    ∀ (c : ℕ) (A : Fin c → ProgComp spec Out) (p : Fin c → ℝ≥0∞),
      (∀ k L, ((A k).run L).toOuterMeasure {o | ∃ a L', o = some (a, L') ∧ ok a = false} ≤ p k) →
      ∀ L, ((retryLoop ok c A).run L).toOuterMeasure
        {o | ∃ r L', o = some (r, L') ∧ ∀ a, r = some a → ok a = false} ≤ ∏ k, p k
  | 0, _, _, _, L => by
    rw [Fin.prod_univ_zero]
    exact toOuterMeasure_apply_le_one _ _
  | c + 1, A, p, h, L => by
    rw [retryLoop, ProgComp.run_bind, ← expect_indicator, expect_bind, Fin.prod_univ_succ]
    refine (expect_mono (g := fun r =>
      (∏ k : Fin c, p k.succ) * ({o | ∃ a L', o = some (a, L') ∧ ok a = false} :
        Set (Option (Out × spec.Log))).indicator (fun _ => 1) r) fun r _ => ?_).trans ?_
    · cases r with
      | none => simp
      | some y =>
        rw [ProgComp.andThen_some, expect_indicator]
        by_cases hok : ok y.1 = true
        · refine le_of_eq_of_le ?_ zero_le
          simp [hok, ProgComp.run]
        · have hmem : (some y : Option (Out × spec.Log)) ∈
              ({o | ∃ a L', o = some (a, L') ∧ ok a = false} : Set _) :=
            ⟨y.1, y.2, rfl, by simpa using hok⟩
          rw [Set.indicator_of_mem hmem, mul_one]
          simp only [hok]
          exact retryLoop_exhaust_prob_le ok c _ _ (fun k L => h k.succ L) y.2
    · refine (expect_const_mul _ _ _).trans_le ?_
      rw [expect_indicator, mul_comm]
      exact mul_le_mul_left (h 0 L) _

end Exhaust

section Try

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr R Out : Type} {m : ℕ} {F : FSFormat spec τ ℓ Salt Row V Tr R Out m} {Ω : Type}

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

variable (F) in
/-- The end of one attempt of the simulator: open the view if it passes the test, and return
`none` otherwise. -/
def tryTail (good : V → Bool) (d : Fin m → spec.range ℓ) (tr : Tr) (v : V) :
    ProgComp spec (Option (LeafOut spec ℓ Salt (Tr × V) m)) :=
  if good v then
    delayedOpen F.enc d (F.opened v) (F.openedRow v) >>= fun salts =>
      .pure (some (d, F.opened v, (tr, v), salts))
  else .pure none

variable (F) in
/-- **One attempt of the simulator.** Draw the leaf digests, hash the tree, and program the
transcript oracle with the coins of the view. If the view passes the public test, open it as
`fsSim` does. If not, return `none`: no leaf is programmed and no column is read. -/
def fsTrySim (good : V → Bool) (v : V) : ProgComp spec (Option (LeafOut spec ℓ Salt (Tr × V) m)) :=
  .draw (Fin m → spec.range ℓ) fun d => ProgComp.lift (F.tree d) >>= fun tr =>
    ProgComp.programAll (tapeEntries τ (F.inputs (F.root tr) v) (F.coins v))
      (tryTail F good d tr v)

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

variable (F) in
/-- The end of one attempt of the simulator on a cache. -/
noncomputable def tryOpenLaw (good : V → Bool) (v : V) (d : Fin m → spec.range ℓ) (tr : Tr)
    (L : spec.Log) : PMF (Option (Option (LeafOut spec ℓ Salt (Tr × V) m) × spec.Log)) :=
  if good v then
    (uniform (Fin m → Salt)).bind fun s =>
      (ProgComp.installAll (openedEntries F.enc (F.opened v) (F.openedRow v) s d) L).elim
        (PMF.pure none) fun L' =>
          PMF.pure (some (some (d, F.opened v, (tr, v), reveal (F.opened v) s), L'))
  else PMF.pure (some (none, L))

/-- `tryTail` on a cache. -/
theorem run_tryTail (good : V → Bool) (v : V) (d : Fin m → spec.range ℓ) (tr : Tr)
    (L : spec.Log) : (tryTail F good d tr v).run L = tryOpenLaw F good v d tr L := by
  rw [tryTail, tryOpenLaw]
  cases good v with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [run_delayedOpen_bind]
    rfl

/-- One attempt of the simulator on a cache, step by step. -/
theorem run_fsTrySim (good : V → Bool) (v : V) (L : spec.Log) :
    (fsTrySim F good v).run L = (uniform (Fin m → spec.range ℓ)).bind fun d =>
      ((F.tree d).runRandom L).bind fun z =>
        (ProgComp.installAll (tapeEntries τ (F.inputs (F.root z.1) v) (F.coins v)) z.2).elim
          (PMF.pure none) fun L₂ => tryOpenLaw F good v d z.1 L₂ := by
  rw [fsTrySim, ProgComp.run]
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.run_lift_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [ProgComp.run_programAll]
  cases ProgComp.installAll (tapeEntries τ (F.inputs (F.root z.1) v) (F.coins v)) z.2 with
  | none => rfl
  | some L₂ => exact run_tryTail good v d z.1 L₂

/-- An attempt of the simulator with the test fails no more often than `fsSim`: it programs the
same transcript inputs, and opens only if the view passes. -/
theorem fsTrySim_fail_le (good : V → Bool) (v : V) (L : spec.Log) :
    ((fsTrySim F good v).run L).toOuterMeasure {none} ≤
      ((fsSim F v).run L).toOuterMeasure {none} := by
  rw [run_fsTrySim, run_fsSim, ← expect_indicator, ← expect_indicator, expect_bind, expect_bind]
  refine expect_mono fun d _ => ?_
  rw [expect_bind, expect_bind]
  refine expect_mono fun z _ => ?_
  cases ProgComp.installAll (tapeEntries τ (F.inputs (F.root z.1) v) (F.coins v)) z.2 with
  | none =>
    simp
  | some L₂ =>
    change expect (tryOpenLaw F good v d z.1 L₂) _ ≤ expect (openLaw F v d z.1 L₂) _
    rw [tryOpenLaw, openLaw]
    cases good v with
    | false => simp [expect_pure]
    | true =>
      simp only [↓reduceIte]
      rw [expect_bind, expect_bind]
      refine expect_mono fun s _ => ?_
      cases ProgComp.installAll (openedEntries F.enc (F.opened v) (F.openedRow v) s d) L₂ <;>
        simp [expect_pure]

/-- One attempt of the simulator with the test adds at most the entries that `fsSim` adds. -/
theorem fsTrySim_count_le {qT : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (good : V → Bool)
    (v : V) {L L' : spec.Log} {out : Option (LeafOut spec ℓ Salt (Tr × V) m)}
    (h : some (out, L') ∈ ((fsTrySim F good v).run L).support) (i : ι) :
    L'.count i ≤ L.count i +
      (qT i + (if i = τ then (F.coins v).length else 0) + (if i = ℓ then m else 0)) := by
  rw [run_fsTrySim] at h
  obtain ⟨d, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨⟨tr, L₁⟩, hz, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  dsimp only at h
  obtain ⟨new, rfl, hnew⟩ := exists_append_of_mem_support (hT d) hz
  have h₁ := count_tapeEntries_le (F.inputs (F.root tr) v) (F.coins v) i
  have h₃ := hnew i
  cases h₂ : ProgComp.installAll (tapeEntries τ (F.inputs (F.root tr) v) (F.coins v))
      (new ++ L) with
  | none =>
    rw [h₂] at h
    exact absurd ((PMF.mem_support_pure_iff _ _).mp h) (by simp)
  | some L₂ =>
    rw [h₂] at h
    have h' : some (out, L') ∈ (tryOpenLaw F good v d tr L₂).support := h
    obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll h₂
    rw [tryOpenLaw] at h'
    cases hg : good v with
    | false =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte] at h'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h'))
      rw [count_append, count_append, count_reverse]
      omega
    | true =>
      simp only [hg, ↓reduceIte] at h'
      obtain ⟨s, -, h'⟩ := (PMF.mem_support_bind_iff _ _ _).mp h'
      have h₄ := count_openedEntries_le F.enc (F.opened v) (F.openedRow v) s d i
      cases h₅ : ProgComp.installAll (openedEntries F.enc (F.opened v) (F.openedRow v) s d)
          ((tapeEntries τ (F.inputs (F.root tr) v) (F.coins v)).reverse ++ (new ++ L)) with
      | none =>
        rw [h₅] at h'
        exact absurd ((PMF.mem_support_pure_iff _ _).mp h') (by simp)
      | some L₃ =>
        rw [h₅] at h'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h'))
        obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll h₅
        rw [count_append, count_append, count_append, count_reverse, count_reverse]
        omega

/-- An attempt of the simulator on a view that passes the test returns a proof, or fails. -/
theorem fsTrySim_isSome (good : V → Bool) (v : V) (hv : good v = true) {L L' : spec.Log}
    {out : Option (LeafOut spec ℓ Salt (Tr × V) m)}
    (h : some (out, L') ∈ ((fsTrySim F good v).run L).support) : out.isSome = true := by
  rw [run_fsTrySim] at h
  obtain ⟨d, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨⟨tr, L₁⟩, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  dsimp only at h
  cases h₂ : ProgComp.installAll (tapeEntries τ (F.inputs (F.root tr) v) (F.coins v)) L₁ with
  | none =>
    rw [h₂] at h
    exact absurd ((PMF.mem_support_pure_iff _ _).mp h) (by simp)
  | some L₂ =>
    rw [h₂] at h
    have h' : some (out, L') ∈ (tryOpenLaw F good v d tr L₂).support := h
    rw [tryOpenLaw] at h'
    simp only [hv, ↓reduceIte] at h'
    obtain ⟨s, -, h'⟩ := (PMF.mem_support_bind_iff _ _ _).mp h'
    cases h₅ : ProgComp.installAll (openedEntries F.enc (F.opened v) (F.openedRow v) s d) L₂ with
    | none =>
      rw [h₅] at h'
      exact absurd ((PMF.mem_support_pure_iff _ _).mp h') (by simp)
    | some L₃ =>
      rw [h₅] at h'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h'))
      rfl

end Try

end PQZcash.Hinoki.ZK

module

public import PQZcash.Hinoki.ZK.FiatShamir

@[expose] public section

/-!
# Hidden entries for a challenger that programs

`Program.lean` compares two runs of an observer whose caches differ by some hidden entries
(`expect_runRandom_le_of_hidden`, `expect_runRandom_ge_of_hidden`). This file proves the same for
a challenger, which also draws coins and programs the oracle. It has no protocol content.

## The setting

`HiddenIn h l r` says that the cache `l` is the cache `r` with the hidden entries `h` added, and
`Unasked h r` that `r` holds no hidden input. Both are from `Program.lean`. One computation
`A : ProgComp spec α` runs on `l` and on `r`.

* A query at an input that is not hidden gets the same answer in both runs.
* A query at a hidden input gets the hidden answer on `l` and a fresh one on `r`.
* Programming a hidden input fails on `l` and succeeds on `r`.

In the last two cases the cache of the run on `r` holds a hidden input from then on. So the two
runs agree until the run on `r` is no longer `Unasked`.

## What is proved

* `expect_run_le_of_hidden`: the expectation of a score `f ≤ 1` of the run on `l` is at most that
  of a score `g` of the run on `r`, when `f ≤ g` on related outcomes and `g ≥ 1` on a failed run
  and on every cache that holds a hidden input.
* `expect_run_ge_of_hidden`: the other direction, for a score `g` of the run on `r` that vanishes
  on a failed run and on every cache that holds a hidden input.
* `fresh_of_mem_support`: the entries that a run adds have inputs that the cache did not hold.
* `log_hit_prob_le`: a fixed cache holds an input with a rare property with probability at most
  the bound for one input, for each entry of that oracle. `prior_hit_prob_le` of `ROM.lean` is
  the case of a property that is an equation.

## Why a failed run on `r` scores `1`

After the run on `r` has taken a hidden input, it may fail at a later programming step, and a
failed run returns no cache. So the fact that a hidden input was taken is lost. The upper bound
therefore counts every failed run on `r` in full, and the lower bound counts it as `0`. A user of
the two theorems pays the probability that the run on `r` fails.
-/

namespace PQZcash.Oracle

open PQZcash.Hinoki.ZK MeasureTheory
open scoped ENNReal

universe u uι ud ur

/-! ## The entries that a run adds -/

namespace MultiOracleComp

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  {α : Type u}

/-- A run adds entries at new inputs only. If a run from the cache `log` ends in
`new ++ log`, no input of `new` was in `log`. -/
theorem fresh_of_mem_support {A : MultiOracleComp spec α} {log new : spec.Log} {a : α}
    (h : (a, new ++ log) ∈ (A.runRandom log).support) : ∀ x ∈ new.keys, x ∉ log.keys := by
  induction A generalizing log new with
  | pure b =>
    obtain ⟨-, hlog⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    obtain rfl : new = [] := List.append_left_eq_self.mp hlog
    simp
  | query i t k ih =>
    rw [runRandom] at h
    split at h
    · exact ih _ h
    · rename_i hnone
      obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨new', hnew'⟩ := exists_append_of_mem_support' h
      obtain rfl : new = new' ++ [⟨⟨i, t⟩, r⟩] :=
        List.append_cancel_right (hnew'.trans (by simp))
      have h' : (a, new' ++ (⟨⟨i, t⟩, r⟩ : Σ x : spec.Query, spec.range x.1) :: log) ∈
          ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).support := by
        simpa using h
      have hih := ih r h'
      intro x hx hmem
      rw [List.keys_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hih x hx (by simp [hmem])
      · obtain rfl : x = ⟨i, t⟩ := by simpa using hx
        exact List.dlookup_eq_none.mp hnone hmem

end MultiOracleComp

/-! ## Two runs of a challenger on caches that differ by hidden entries -/

section HiddenRun

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)]

/-- Every input of the cache without the hidden entries is in the cache with them. -/
theorem HiddenIn.mem_keys {h l r : spec.Log} (hrel : HiddenIn h l r) {x : spec.Query}
    (hx : x ∈ r.keys) : x ∈ l.keys := by
  have hr : (r.dlookup x).isSome = true := List.dlookup_isSome.mpr hx
  refine List.dlookup_isSome.mp ?_
  rw [hrel x]
  cases h.dlookup x with
  | some _ => rfl
  | none => simpa using hr

/-- More hidden entries in front of the cache that has them: the two caches stay related. -/
theorem HiddenIn.append_left {h l r : spec.Log} (hrel : HiddenIn h l r) (hk : spec.Log) :
    HiddenIn (hk ++ h) (hk ++ l) r := by
  intro x
  rw [List.dlookup_append, List.dlookup_append, hrel x, Option.or_assoc]

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- A cache holds none of the inputs of two lists exactly when it holds none of either. -/
theorem unasked_append_iff {hk h r : spec.Log} :
    Unasked (hk ++ h) r ↔ Unasked hk r ∧ Unasked h r := by
  simp only [Unasked, List.keys_append, List.mem_append]
  exact ⟨fun H => ⟨fun x hx => H x (Or.inl hx), fun x hx => H x (Or.inr hx)⟩,
    fun H x hx => hx.elim (H.1 x) (H.2 x)⟩

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- No input is hidden in an empty list. -/
theorem unasked_nil (r : spec.Log) : Unasked ([] : spec.Log) r := by
  intro x hx
  simp at hx

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type u}

/-- Once the cache holds a hidden input, a score that is at least `1` on such caches and on a
failed run has expectation at least `1`. A run only adds to its cache. -/
theorem one_le_expect_run_of_asked {h : spec.Log} {g : Option (α × spec.Log) → ℝ≥0∞}
    (hnone : 1 ≤ g none) (hg : ∀ a r, ¬Unasked h r → 1 ≤ g (some (a, r)))
    (A : ProgComp spec α) {r : spec.Log} (hr : ¬Unasked h r) : 1 ≤ expect (A.run r) g := by
  induction A generalizing r with
  | pure a => simpa [ProgComp.run] using hg a r hr
  | query i t k ih =>
    rw [ProgComp.run]
    cases List.dlookup (⟨i, t⟩ : spec.Query) r with
    | some u => exact ih u hr
    | none =>
      dsimp only
      rw [expect_bind]
      exact one_le_expect fun u _ => ih u (not_unasked_append hr [_])
  | draw γ k ih =>
    rw [ProgComp.run, expect_bind]
    exact one_le_expect fun c _ => ih c hr
  | program i t u k ih =>
    rw [ProgComp.run]
    cases List.dlookup (⟨i, t⟩ : spec.Query) r with
    | some _ => simpa using hnone
    | none => exact ih (not_unasked_append hr [_])

/-- Once the cache holds a hidden input, a score that vanishes on such caches and on a failed run
has expectation `0`. -/
theorem expect_run_eq_zero_of_asked {h : spec.Log} {g : Option (α × spec.Log) → ℝ≥0∞}
    (hnone : g none = 0) (hg : ∀ a r, ¬Unasked h r → g (some (a, r)) = 0)
    (A : ProgComp spec α) {r : spec.Log} (hr : ¬Unasked h r) : expect (A.run r) g = 0 := by
  induction A generalizing r with
  | pure a => simpa [ProgComp.run] using hg a r hr
  | query i t k ih =>
    rw [ProgComp.run]
    cases List.dlookup (⟨i, t⟩ : spec.Query) r with
    | some u => exact ih u hr
    | none =>
      dsimp only
      rw [expect_bind]
      exact expect_eq_zero fun u _ => ih u (not_unasked_append hr [_])
  | draw γ k ih =>
    rw [ProgComp.run, expect_bind]
    exact expect_eq_zero fun c _ => ih c hr
  | program i t u k ih =>
    rw [ProgComp.run]
    cases List.dlookup (⟨i, t⟩ : spec.Query) r with
    | some _ => simpa using hnone
    | none => exact ih (not_unasked_append hr [_])

/-- **Identical until a hidden input is taken, upper bound, for a challenger.** Run `A` on a
cache `l` and on a cache `r` that lacks the hidden entries `h`. Let `f ≤ 1` score the outcomes on
`l` and `g` those on `r`. Suppose `f ≤ g` on outcomes whose caches are still related, and `g ≥ 1`
on a failed run and once the cache holds a hidden input. Then the expectation of `f` is at most
that of `g`. The module docstring says why a failed run on `r` must score `1`. -/
theorem expect_run_le_of_hidden {h : spec.Log} {f g : Option (α × spec.Log) → ℝ≥0∞}
    (hf : ∀ o, f o ≤ 1)
    (hfg : ∀ a l r, HiddenIn h l r → Unasked h r → f (some (a, l)) ≤ g (some (a, r)))
    (hnone : 1 ≤ g none) (hg : ∀ a r, ¬Unasked h r → 1 ≤ g (some (a, r)))
    (A : ProgComp spec α) {l r : spec.Log} (hrel : HiddenIn h l r) (hclean : Unasked h r) :
    expect (A.run l) f ≤ expect (A.run r) g := by
  induction A generalizing l r with
  | pure a => simpa [ProgComp.run] using hfg a l r hrel hclean
  | query i t k ih =>
    by_cases hx : (⟨i, t⟩ : spec.Query) ∈ h.keys
    · -- A hidden input: the run on `r` adds it to its cache.
      have hnone' : r.dlookup (⟨i, t⟩ : spec.Query) = none :=
        List.dlookup_eq_none.mpr (hclean _ hx)
      refine (expect_le_one fun o _ => hf o).trans ?_
      simp only [ProgComp.run, hnone', expect_bind]
      exact one_le_expect fun u _ =>
        one_le_expect_run_of_asked hnone hg _ fun h' => h' _ hx (by simp)
    · have hsame : l.dlookup (⟨i, t⟩ : spec.Query) = r.dlookup ⟨i, t⟩ := by
        rw [hrel, List.dlookup_eq_none.mpr hx]
        rfl
      rw [ProgComp.run, ProgComp.run, hsame]
      cases r.dlookup (⟨i, t⟩ : spec.Query) with
      | some a => exact ih a hrel hclean
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun u _ => ih u (hrel.cons hx u) (hclean.cons hx u)
  | draw γ k ih =>
    rw [ProgComp.run, ProgComp.run, expect_bind, expect_bind]
    exact expect_mono fun c _ => ih c hrel hclean
  | program i t u k ih =>
    by_cases hx : (⟨i, t⟩ : spec.Query) ∈ h.keys
    · -- Programming a hidden input succeeds on `r` only, and puts it in the cache.
      have hnone' : r.dlookup (⟨i, t⟩ : spec.Query) = none :=
        List.dlookup_eq_none.mpr (hclean _ hx)
      refine (expect_le_one fun o _ => hf o).trans ?_
      simp only [ProgComp.run, hnone']
      exact one_le_expect_run_of_asked hnone hg _ fun h' => h' _ hx (by simp)
    · have hsame : l.dlookup (⟨i, t⟩ : spec.Query) = r.dlookup ⟨i, t⟩ := by
        rw [hrel, List.dlookup_eq_none.mpr hx]
        rfl
      rw [ProgComp.run, ProgComp.run, hsame]
      cases r.dlookup (⟨i, t⟩ : spec.Query) with
      | some _ => simpa using (hf none).trans hnone
      | none => exact ih (hrel.cons hx u) (hclean.cons hx u)

/-- **Identical until a hidden input is taken, lower bound, for a challenger.** As
`expect_run_le_of_hidden`, in the other direction. Suppose `g ≤ f` on outcomes whose caches are
still related, and `g = 0` on a failed run and once the cache holds a hidden input. Then the
expectation of `g` on the cache without the hidden entries is at most that of `f` on the cache
with them. -/
theorem expect_run_ge_of_hidden {h : spec.Log} {f g : Option (α × spec.Log) → ℝ≥0∞}
    (hgf : ∀ a l r, HiddenIn h l r → Unasked h r → g (some (a, r)) ≤ f (some (a, l)))
    (hnone : g none = 0) (hg : ∀ a r, ¬Unasked h r → g (some (a, r)) = 0)
    (A : ProgComp spec α) {l r : spec.Log} (hrel : HiddenIn h l r) (hclean : Unasked h r) :
    expect (A.run r) g ≤ expect (A.run l) f := by
  induction A generalizing l r with
  | pure a => simpa [ProgComp.run] using hgf a l r hrel hclean
  | query i t k ih =>
    by_cases hx : (⟨i, t⟩ : spec.Query) ∈ h.keys
    · have hnone' : r.dlookup (⟨i, t⟩ : spec.Query) = none :=
        List.dlookup_eq_none.mpr (hclean _ hx)
      refine le_of_eq_of_le ?_ zero_le
      simp only [ProgComp.run, hnone', expect_bind]
      exact expect_eq_zero fun u _ =>
        expect_run_eq_zero_of_asked hnone hg _ fun h' => h' _ hx (by simp)
    · have hsame : l.dlookup (⟨i, t⟩ : spec.Query) = r.dlookup ⟨i, t⟩ := by
        rw [hrel, List.dlookup_eq_none.mpr hx]
        rfl
      rw [ProgComp.run, ProgComp.run, hsame]
      cases r.dlookup (⟨i, t⟩ : spec.Query) with
      | some a => exact ih a hrel hclean
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun u _ => ih u (hrel.cons hx u) (hclean.cons hx u)
  | draw γ k ih =>
    rw [ProgComp.run, ProgComp.run, expect_bind, expect_bind]
    exact expect_mono fun c _ => ih c hrel hclean
  | program i t u k ih =>
    by_cases hx : (⟨i, t⟩ : spec.Query) ∈ h.keys
    · have hnone' : r.dlookup (⟨i, t⟩ : spec.Query) = none :=
        List.dlookup_eq_none.mpr (hclean _ hx)
      refine le_of_eq_of_le ?_ zero_le
      simp only [ProgComp.run, hnone']
      exact expect_run_eq_zero_of_asked hnone hg _ fun h' => h' _ hx (by simp)
    · have hsame : l.dlookup (⟨i, t⟩ : spec.Query) = r.dlookup ⟨i, t⟩ := by
        rw [hrel, List.dlookup_eq_none.mpr hx]
        rfl
      rw [ProgComp.run, ProgComp.run, hsame]
      cases r.dlookup (⟨i, t⟩ : spec.Query) with
      | some _ => simp [hnone]
      | none => exact ih (hrel.cons hx u) (hclean.cons hx u)

/-- An outcome of two computations in sequence comes from an outcome of the first and a run of
the second on the cache that the first left. -/
theorem ProgComp.mem_support_run_bind {β : Type u} {A : ProgComp spec α}
    {f : α → ProgComp spec β} {L L'' : spec.Log} {b : β}
    (h : some (b, L'') ∈ ((A >>= f).run L).support) :
    ∃ a L', some (a, L') ∈ (A.run L).support ∧ some (b, L'') ∈ ((f a).run L').support := by
  rw [ProgComp.run_bind] at h
  obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  cases o with
  | none => exact absurd ((PMF.mem_support_pure_iff _ _).mp h) (by simp)
  | some y => exact ⟨y.1, y.2, ho, h⟩

end HiddenRun

/-! ## A fixed cache against a rare property -/

/-- A fixed cache rarely holds an input with a rare property. Let `E ω t` hold with
probability at most `δ` for each fixed input `t` of oracle `i`. Then a cache holds an input `t` of
oracle `i` with `E ω t` with probability at most `δ` for each entry of that oracle. -/
theorem log_hit_prob_le {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [DecidableEq ι]
    {Ω : Type*} (μ : PMF Ω) (i : ι) (E : Ω → spec.domain i → Prop) (δ : ℝ≥0∞)
    (hδ : ∀ t, μ.toOuterMeasure {ω | E ω t} ≤ δ) (log : spec.Log) :
    μ.toOuterMeasure {ω | ∃ t, (⟨i, t⟩ : spec.Query) ∈ log.keys ∧ E ω t} ≤ log.count i * δ := by
  induction log with
  | nil => simp
  | cons e L ih =>
    obtain ⟨⟨i', x⟩, r⟩ := e
    have hcons : OracleSpec.Log.count (⟨⟨i', x⟩, r⟩ :: L) i =
        OracleSpec.Log.count L i + if i' = i then 1 else 0 := by
      simp [OracleSpec.Log.count, List.countP_cons]
    by_cases hi : i' = i
    · subst hi
      have hsub : {ω | ∃ t, (⟨i', t⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: L) ∧ E ω t} ⊆
          {ω | E ω x} ∪ {ω | ∃ t, (⟨i', t⟩ : spec.Query) ∈ L.keys ∧ E ω t} := by
        rintro ω ⟨t, ht, hE⟩
        have ht' : (⟨i', t⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: L.keys := ht
        rcases List.mem_cons.mp ht' with h | h
        · obtain rfl : t = x := eq_of_heq (Sigma.mk.inj h).2
          exact Or.inl hE
        · exact Or.inr ⟨t, h, hE⟩
      calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ δ + OracleSpec.Log.count L i' * δ := add_le_add (hδ _) ih
        _ = _ := by
          rw [hcons]
          simp [add_mul, add_comm]
    · have hsub : {ω | ∃ t, (⟨i, t⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: L) ∧ E ω t} ⊆
          {ω | ∃ t, (⟨i, t⟩ : spec.Query) ∈ L.keys ∧ E ω t} := by
        rintro ω ⟨t, ht, hE⟩
        have ht' : (⟨i, t⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: L.keys := ht
        rcases List.mem_cons.mp ht' with h | h
        · exact absurd (Sigma.mk.inj h).1.symm hi
        · exact ⟨t, h, hE⟩
      refine (measure_mono hsub).trans (ih.trans_eq ?_)
      rw [hcons]
      simp [hi]

end PQZcash.Oracle
